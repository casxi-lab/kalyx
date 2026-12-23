//! Tests of `parse_literal`, the entry point of the literals of `literal_input`:
//! the values of the examples of the contract, the two ways of writing each
//! container, the order and the places of the errors, the depth, the costs, the
//! resource bounds and the scale. The trees and the errors of reading alone are
//! tested beside the parser, in `src/syntax/literal_tests.rs`, and random
//! literals in `tests/literal_properties.rs`.

#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "the tests unwrap expected values and errors, and panic with the input that failed"
)]

use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use kalyx::context::{CancelFlag, CancelProbe, Clock, POLL_WINDOW, Storage, StorageCost};
use kalyx::number::Integer;
use kalyx::syntax::parse_literal;
use kalyx::value::{List, Map, MapKey, Record, Text, Tuple, Value, truth_from_bool};
use kalyx::{Context, Error, ErrorKind, FaultKind, LimitField, LimitId, Limits, parse};

// ---------------------------------------------------------------------------
// Values, made by the public constructors

fn context(limits: Limits) -> Context {
    Context::new(limits, CancelFlag::new())
}

/// Limits that no literal below reaches but the ones that a test lowers.
fn wide() -> Limits {
    Limits::new()
        .with_max_work(u64::MAX)
        .with_max_input_bytes(u64::MAX)
        .with_max_output_bytes(u64::MAX)
        .with_max_depth(u64::MAX)
        .with_max_nodes(u64::MAX)
        .with_max_storage_bytes(u64::MAX)
}

fn made<T>(make: impl FnOnce(&mut Context) -> kalyx::Result<T>) -> T {
    make(&mut context(wide())).unwrap()
}

/// The value of the kind `term` of the expression `text`, as `parse` reads it.
fn term(text: &str) -> Value {
    let term = made(|c| parse(text, c));
    made(|c| Value::from_term(term, c))
}

fn truth(value: bool) -> Value {
    made(|c| Value::from_truth(truth_from_bool(value), c))
}

fn string(text: &str) -> Value {
    let text = made(|c| Text::new(text, c));
    made(|c| Value::from_text(text, c))
}

fn list(values: &[Value]) -> Value {
    let list = made(|c| List::from_values(values, c));
    made(|c| Value::from_list(list, c))
}

fn tuple(values: &[Value]) -> Value {
    let tuple = made(|c| Tuple::from_values(values, c));
    made(|c| Value::from_tuple(tuple, c))
}

fn record(entries: &[(&str, Value)]) -> Value {
    let entries: Vec<(String, Value)> = entries
        .iter()
        .map(|(name, value)| ((*name).to_owned(), value.clone()))
        .collect();
    let record = made(|c| Record::from_entries(&entries, c));
    made(|c| Value::from_record(record, c))
}

fn map(entries: &[(MapKey, Value)]) -> Value {
    let map = made(|c| Map::from_entries(entries, c));
    made(|c| Value::from_map(map, c))
}

fn int(value: i64) -> MapKey {
    MapKey::Integer(Integer::from(value))
}

fn text(value: &str) -> MapKey {
    MapKey::Text(value.to_owned())
}

/// Whether two values have the same stored form and the same cost.
fn same(left: &Value, right: &Value) -> bool {
    left.storage() == right.storage() && made(|c| left.stored_eq(right, c))
}

fn display(value: &Value) -> String {
    made(|c| value.display(c))
}

// ---------------------------------------------------------------------------
// Readings

/// The temporary that a request holds while it reads a literal.
const HELD: Storage = Storage::new(2, 16);

/// What ends a request: a fault, the limit that it exceeds, or an interruption.
#[derive(Debug, PartialEq, Eq)]
enum Stop {
    Fault(FaultKind),
    Limit(LimitField),
    Cancelled,
    Expired,
}

/// What `error` is and its span, on character boundaries of `source`.
fn stop(source: &str, error: &Error) -> (Stop, usize, usize) {
    let span = error
        .span()
        .unwrap_or_else(|| panic!("{source}: {error:?} has no span"));
    let (start, end) = (span.start(), span.end());
    assert!(source.get(start..end).is_some(), "{source}: {error:?}");
    let stop = match (error.kind(), error.exceeded().map(|limit| limit.id())) {
        (ErrorKind::Fault(kind), None) => Stop::Fault(kind),
        (ErrorKind::ResourceLimit, Some(LimitId::Field(field))) => Stop::Limit(*field),
        (ErrorKind::Cancelled, None) => Stop::Cancelled,
        (ErrorKind::DeadlineExceeded, None) => Stop::Expired,
        _ => panic!("{source}: {error:?}"),
    };
    (stop, start, end)
}

/// Reads `source` in `context`, with the temporary `HELD` reserved, and checks
/// that what the request retains is the same afterwards.
fn request(source: &str, context: &mut Context) -> Result<Value, (Stop, usize, usize)> {
    let held = context.reserve(HELD).unwrap();
    let result = parse_literal(source, context);
    assert_eq!(context.retained(), HELD, "{source}");
    context.release(held);
    result.map_err(|error| stop(source, &error))
}

/// `limits` with room for `HELD` beside a value of `nodes` nodes and `bytes`
/// bytes, and no more.
fn exactly(limits: Limits, nodes: u64, bytes: u64) -> Limits {
    limits
        .with_max_nodes(nodes + HELD.nodes)
        .with_max_storage_bytes(bytes + HELD.bytes)
}

fn read(source: &str) -> Value {
    request(source, &mut context(Limits::new())).unwrap_or_else(|stop| panic!("{source}: {stop:?}"))
}

fn fails(source: &str, limits: Limits) -> (Stop, usize, usize) {
    match request(source, &mut context(limits)) {
        Ok(value) => panic!("{source}: {}", display(&value)),
        Err(stop) => stop,
    }
}

fn fault(source: &str) -> (FaultKind, usize, usize) {
    match fails(source, Limits::new()) {
        (Stop::Fault(kind), start, end) => (kind, start, end),
        other => panic!("{source}: {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// The values of literals

/// The value that a positive example of the contract has.
type Expected = fn() -> Value;

/// The positive examples of the 18 productions of the literals, with their
/// values.
const EXAMPLES: [(&str, Expected); 43] = [
    (r#"[1, "ok", true]"#, || {
        list(&[term("1"), string("ok"), truth(true)])
    }),
    (r#"map("k": 2)"#, || map(&[(text("k"), term("2"))])),
    ("1 + 2 - 3", || term("0")),
    ("x + 1", || term("x + 1")),
    ("2 * 3 / 4", || term("3/2")),
    ("x * y", || term("x*y")),
    ("-x", || term("-x")),
    ("--2", || term("2")),
    ("2^3^2", || term("512")),
    ("x^-2", || term("x^(-2)")),
    ("(1 + 2)", || term("3")),
    (r#""abc""#, || string("abc")),
    ("[1, 2]", || list(&[term("1"), term("2")])),
    ("sin(x)", || term("sin(x)")),
    ("true", || truth(true)),
    ("false", || truth(false)),
    ("0", || term("0")),
    ("42", || term("42")),
    (r#""hello""#, || string("hello")),
    (r#""tab\there\u{1}\u{1f600}""#, || {
        string("tab\there\u{1}\u{1f600}")
    }),
    ("[]", || list(&[])),
    ("[1, 2, 3]", || list(&[term("1"), term("2"), term("3")])),
    ("list(1, [2, 3])", || {
        list(&[term("1"), list(&[term("2"), term("3")])])
    }),
    ("()", || tuple(&[])),
    ("(1,)", || tuple(&[term("1")])),
    ("(1, 2)", || tuple(&[term("1"), term("2")])),
    ("tuple(1)", || tuple(&[term("1")])),
    ("{a: 1, b: 2}", || {
        record(&[("a", term("1")), ("b", term("2"))])
    }),
    ("record()", || record(&[])),
    ("record(true: 1)", || record(&[("true", term("1"))])),
    ("record(a: 1)", || record(&[("a", term("1"))])),
    (r#"record(name: "kalyx")"#, || {
        record(&[("name", string("kalyx"))])
    }),
    ("record(alpha: 1)", || record(&[("alpha", term("1"))])),
    ("record(field_1: 1)", || record(&[("field_1", term("1"))])),
    ("{}", || map(&[])),
    (r#"{true: 1, -2: "a", "k": 3}"#, || {
        map(&[
            (MapKey::Bool(true), term("1")),
            (int(-2), string("a")),
            (text("k"), term("3")),
        ])
    }),
    ("map()", || map(&[])),
    ("map(1: 2)", || map(&[(int(1), term("2"))])),
    (r#"map("k": 1)"#, || map(&[(text("k"), term("1"))])),
    ("map(-1: true)", || map(&[(int(-1), truth(true))])),
    ("map(true: 1)", || map(&[(MapKey::Bool(true), term("1"))])),
    ("map(-7: 1)", || map(&[(int(-7), term("1"))])),
    (r#"map("key": 1)"#, || map(&[(text("key"), term("1"))])),
];

#[test]
fn the_examples_of_the_contract_have_their_values() {
    for (source, expected) in EXAMPLES {
        let (value, expected) = (read(source), expected());
        assert_eq!(value.kind_name(), expected.kind_name(), "{source}");
        assert!(same(&value, &expected), "{source}: {}", display(&value));
    }
}

#[test]
fn literals_build_the_values_they_display() {
    let value = read(r#"list(5, 7, "a")"#);
    assert!(same(&value, &list(&[term("5"), term("7"), string("a")])));
    assert_eq!(value.storage(), Storage::new(4, 31));
    assert_eq!(display(&value), r#"list(5, 7, "a")"#);
    assert!(same(&read("\"aé\""), &string("aé")));
    assert!(same(&read("list()"), &list(&[])));
    assert!(same(&read(" tuple( ) "), &tuple(&[])));
    assert!(same(&read("tuple(5)"), &tuple(&[term("5")])));
    assert!(same(
        &read("list(list(1, 2), tuple(), \"\", -3/4)"),
        &list(&[
            list(&[term("1"), term("2")]),
            tuple(&[]),
            string(""),
            term("-3/4"),
        ])
    ));
    assert!(same(
        &read("list(2^3 - 1, (1 + 1)/4)"),
        &list(&[term("7"), term("1/2")])
    ));
}

// The brackets and the constructor of a container give one value, with one
// cost; a record and a map are ordered by their keys, however they are
// written.
#[test]
fn both_ways_of_writing_a_container_give_the_same_value() {
    for (brackets, constructor, shown) in [
        (
            "[1, [2, \"é\"]]",
            "list(1, list(2, \"é\"))",
            "list(1, list(2, \"é\"))",
        ),
        ("[]", "list()", "list()"),
        ("(1,)", "tuple(1)", "tuple(1)"),
        ("()", "tuple()", "tuple()"),
        ("(1, 2)", "tuple(1, 2)", "tuple(1, 2)"),
        ("{b: 2, a: 1}", "record(a: 1, b: 2)", "record(a: 1, b: 2)"),
        // The key `true` between braces is that of a map; `record(true: 1)`,
        // one of the examples, is a record.
        ("{true: 1}", "map(true: 1)", "map(true: 1)"),
        (
            r#"{"k": 3, -2: "a", true: 1}"#,
            r#"map(true: 1, -2: "a", "k": 3)"#,
            r#"map(true: 1, -2: "a", "k": 3)"#,
        ),
        ("{}", "map()", "map()"),
    ] {
        let (left, right) = (read(brackets), read(constructor));
        assert!(made(|c| left.stored_eq(&right, c)), "{brackets}");
        assert_eq!(left.storage(), right.storage(), "{brackets}");
        assert_eq!(display(&left), shown);
        assert_eq!(display(&right), shown);
    }
}

#[test]
fn names_are_truth_values_named_constants_or_symbols() {
    let value = read("[x + 1, unknown, true]");
    let expected = list(&[term("x + 1"), term("unknown"), truth(true)]);
    assert!(same(&value, &expected));
    let items = value.as_list().unwrap();
    let kinds: Vec<&str> = (0..3)
        .map(|index| made(|c| items.get(index, c)).kind_name())
        .collect();
    assert_eq!(kinds, ["term", "term", "truth"]);
    assert!(same(
        &read("[list, map]"),
        &list(&[term("list"), term("map")])
    ));
    let value = read("[pi, i, x]");
    let items = value.as_list().unwrap();
    for (index, constant, symbol) in [
        (0, Some("pi"), None),
        (1, Some("i"), None),
        (2, None, Some("x")),
    ] {
        let item = made(|c| items.get(index, c));
        let term = item.as_term().unwrap();
        assert_eq!((term.as_constant(), term.as_symbol()), (constant, symbol));
    }
}

#[test]
fn escapes_read_back_as_their_characters() {
    assert!(same(
        &read(r#""q\"b\\n\nr\rt\tc\u{1}d\u{7f}e\u{85}\u{1F600}""#),
        &string("q\"b\\n\nr\rt\tc\u{1}d\u{7f}e\u{85}😀")
    ));
    assert!(same(&read(r#""\u{0}\u{10FFFF}""#), &string("\0\u{10FFFF}")));
}

#[test]
fn the_text_of_a_string_is_never_parsed() {
    for text in [
        "1/0",
        "a;b",
        "a|b",
        "x --work 1",
        "{",
        "p then q",
        "list(",
        "\\\";b",
    ] {
        let source = format!("\"{text}\"");
        let expected = text.replace("\\\"", "\"");
        assert!(same(&read(&source), &string(&expected)), "{source}");
    }
}

// ---------------------------------------------------------------------------
// Failures

#[test]
fn a_literal_is_no_operand_or_argument_of_a_term() {
    for (source, start, end) in [
        ("[[1] + 1]", 1, 4),
        ("true + 1", 0, 4),
        ("sin(\"a\")", 4, 7),
        ("-\"a\"", 1, 4),
        ("{a: 2^(1,)}", 6, 10),
    ] {
        assert_eq!(
            fault(source),
            (FaultKind::Unsupported, start, end),
            "{source}"
        );
    }
}

#[test]
fn elements_are_built_from_left_to_right_after_the_whole_input_is_read() {
    for (source, kind, start, end) in [
        ("[1, 1/0, 2]", FaultKind::DivisionByZero, 4, 7),
        ("{a: [1, 1/0], b: 2}", FaultKind::DivisionByZero, 8, 11),
        ("[undefined]", FaultKind::OutsideDomain, 1, 10),
        ("[1/0, undefined]", FaultKind::DivisionByZero, 1, 4),
        ("[(undefined,), 1/0]", FaultKind::OutsideDomain, 2, 11),
        // The polynomial of a root has one symbol.
        ("[root(x + y, 0)]", FaultKind::UnknownSymbol, 1, 15),
        ("[croot(x + y, 0)]", FaultKind::UnknownSymbol, 1, 16),
        // An error of reading comes before any of building.
        (r#"[1/0, "a\qb"]"#, FaultKind::Syntax, 8, 10),
        ("{a: 1/0, a: 1}", FaultKind::InvalidBinding, 9, 10),
    ] {
        assert_eq!(fault(source), (kind, start, end), "{source}");
    }
    assert!(same(
        &read("[piecewise(true, 1, undefined)]"),
        &list(&[term("1")])
    ));
}

// Two rules of reading that no example shows: a comma does not stand for the
// colon of an entry, and an operation takes its node when the token after it
// is read, whatever that token is, but not when the token starts nothing that
// literals have.
#[test]
fn a_key_needs_its_colon_and_an_operation_is_complete_at_the_next_token() {
    let syntax = Stop::Fault(FaultKind::Syntax);
    assert_eq!(fails("{a, 1}", Limits::new()), (syntax, 2, 3));
    let limits = || exactly(Limits::new(), 2, 1_000);
    for start in ["[1+2", "[2^3"] {
        for next in [",", ")", "]", "}", "==", "!=", "<", "<=", ">", ">=", ""] {
            let source = format!("{start}{next}");
            assert_eq!(
                fails(&source, limits()),
                (Stop::Limit(LimitField::Nodes), 1, 4),
                "{source}"
            );
        }
        let source = format!("{start};");
        assert_eq!(
            fails(&source, limits()),
            (Stop::Fault(FaultKind::Syntax), 4, 5),
            "{source}"
        );
    }
}

// ---------------------------------------------------------------------------
// The depth

/// The nesting depth of `value` as the encoding contract counts it: a term has
/// the depth of the term, a string and a truth value have none, and a
/// container has one more than the deepest value inside, 1 when it is empty.
fn depth(value: &Value) -> u64 {
    if let Some(term) = value.as_term() {
        return term.depth();
    }
    let inside = if let Some(items) = value.as_list() {
        made(|c| items.iter(c)).collect()
    } else if let Some(items) = value.as_tuple() {
        made(|c| items.iter(c)).collect()
    } else if let Some(entries) = value.as_record() {
        made(|c| entries.values(c))
    } else if let Some(entries) = value.as_map() {
        made(|c| entries.values(c))
    } else {
        return 0;
    };
    1 + inside.iter().map(depth).max().unwrap_or(0)
}

/// `inside` within `count` lists, written with brackets.
fn nested(count: usize, inside: &str) -> String {
    format!("{}{inside}{}", "[".repeat(count), "]".repeat(count))
}

#[test]
fn the_containers_and_the_term_inside_share_max_depth() {
    // The default of max_depth is 128.
    for (count, inside, expected) in [(127, "1", 128), (125, "x/y", 128), (127, "\"a\"", 127)] {
        assert_eq!(depth(&read(&nested(count, inside))), expected);
    }
    let too_deep = |start, end| (Stop::Limit(LimitField::Depth), start, end);
    // The reading refuses the bracket that opens the level 129, before any
    // element.
    assert_eq!(fails(&nested(128, "1"), Limits::new()), too_deep(127, 128));
    assert_eq!(fails(&nested(128, ""), Limits::new()), too_deep(127, 128));
    // The deepest level of the input is 128, that of `y`, and the value would
    // have the depth 129.
    assert_eq!(
        fails(&nested(126, "x/y"), Limits::new()),
        too_deep(126, 129)
    );
    let raised = Limits::new().with_max_depth(129);
    let value = request(&nested(126, "x/y"), &mut context(raised)).unwrap();
    assert_eq!(depth(&value), 129);
}

#[test]
fn the_depth_of_a_term_is_checked_at_the_term_and_before_its_cost() {
    let shallow = |depth| Limits::new().with_max_depth(depth);
    let too_deep = |start, end| (Stop::Limit(LimitField::Depth), start, end);
    // x/y has the depth 3, and the entry of the record is at bytes 1 to 7.
    assert_eq!(fails("{a: x/y}", shallow(3)), too_deep(4, 7));
    assert_eq!(fails("[1, x/y, 2]", shallow(3)), too_deep(4, 7));
    assert!(request("{a: x/y}", &mut context(shallow(4))).is_ok());
    assert!(request("x/y", &mut context(shallow(3))).is_ok());
    // The term fits alone, but not beside its list.
    let bytes = term("x/y").storage().bytes;
    let tight = exactly(shallow(3), 100, bytes);
    assert_eq!(fails("[x/y]", tight), too_deep(1, 4));
}

#[test]
fn literals_are_bounded_by_the_parser_limits() {
    let source = "list(1)";
    let bytes = source.len() as u64;
    let fits = Limits::new().with_max_input_bytes(bytes);
    assert!(request(source, &mut context(fits)).is_ok());
    assert_eq!(
        fails(source, Limits::new().with_max_input_bytes(bytes - 1)),
        (Stop::Limit(LimitField::InputBytes), 0, 7)
    );
    let nested = "list(tuple(list(1)))";
    let fits = Limits::new().with_max_depth(4);
    assert!(request(nested, &mut context(fits)).is_ok());
    assert_eq!(
        fails(nested, Limits::new().with_max_depth(3)),
        (Stop::Limit(LimitField::Depth), 15, 16)
    );
}

// ---------------------------------------------------------------------------
// The cost

/// The steps of building a literal: the amount of bytes or of work when each
/// step is done, and the place of the step in the source.
type Steps = &'static [(u64, usize, usize)];

#[test]
fn every_growth_step_is_admitted_against_the_value_budget() {
    let source = r#"list(5, 7, "a")"#;
    assert!(request(source, &mut context(exactly(Limits::new(), 4, 31))).is_ok());
    assert_eq!(
        fails(source, exactly(Limits::new(), 3, 31)),
        (Stop::Limit(LimitField::Nodes), 0, 15)
    );
    assert_eq!(
        fails(source, exactly(Limits::new(), 4, 30)),
        (Stop::Limit(LimitField::StorageBytes), 11, 14)
    );

    // The bytes that the value has when each part is added, and the place of
    // the part: a value of any kind at its entry, a key at itself, and an
    // element of a list at itself.
    let literals: [(&str, Steps); 2] = [
        (
            r#"record(ab: "cd", e: [true])"#,
            &[
                (8, 0, 27),
                (10, 7, 9),
                (20, 7, 15),
                (21, 17, 18),
                (29, 17, 26),
                (30, 21, 25),
            ],
        ),
        (
            "{a: x, b: true}",
            &[(8, 0, 15), (9, 1, 2), (10, 1, 5), (11, 7, 8), (12, 7, 14)],
        ),
    ];
    for (source, parts) in literals {
        let (whole, _, _) = parts[parts.len() - 1];
        for bytes in 0..whole {
            let (_, start, end) = parts.iter().find(|part| part.0 > bytes).unwrap();
            assert_eq!(
                fails(source, exactly(Limits::new(), 100, bytes)),
                (Stop::Limit(LimitField::StorageBytes), *start, *end),
                "{source}: {bytes}"
            );
        }
        assert!(request(source, &mut context(exactly(Limits::new(), 100, whole))).is_ok());
    }
}

// A division is one syntax node, and in the value the power -1 of the divisor
// in a product, so a quotient can have more nodes than its syntax: `x/y` has
// three syntax nodes and the four nodes of `x*y^(-1)`. The reading then admits
// what the value exceeds.
#[test]
fn a_quotient_that_the_reading_admits_can_exceed_max_nodes_in_the_value() {
    for (source, syntax, nodes, start, end) in [
        ("[x/y]", 4, 5, 1, 4),
        ("[1, x/y/z/w]", 9, 10, 4, 11),
        ("[x/y, true]", 5, 6, 6, 10),
    ] {
        let bytes = read(source).storage().bytes;
        let limited = |nodes, bytes| request(source, &mut context(exactly(wide(), nodes, bytes)));
        assert_eq!(limited(nodes, bytes).unwrap().storage().nodes, nodes);
        // One syntax node less stops at the last of them, the list, and without
        // bytes the building stops at its first step, so the reading is done.
        let no_nodes = |start, end| (Stop::Limit(LimitField::Nodes), start, end);
        let whole = source.len();
        assert_eq!(limited(syntax - 1, bytes).unwrap_err(), no_nodes(0, whole));
        let no_bytes = (Stop::Limit(LimitField::StorageBytes), 0, whole);
        assert_eq!(limited(syntax, 0).unwrap_err(), no_bytes);
        // The nodes are checked before the bytes, so they are named when the
        // part exceeds both.
        for bytes in [bytes, bytes - 1] {
            let error = limited(syntax, bytes).unwrap_err();
            assert_eq!(error, no_nodes(start, end), "{source}: {bytes}");
        }
    }
}

#[test]
fn reading_charges_every_byte_before_it_starts() {
    for source in [
        "list(\"abc\", \"é\")",
        r#"[1, "é", [2, 3]]"#,
        r#"{true: 1, 2: "é", "c": [2, 3]}"#,
    ] {
        let mut whole = context(Limits::new());
        request(source, &mut whole).unwrap();
        let work = whole.work_used();
        assert!(work >= source.len() as u64);
        for budget in 0..work {
            let (stop, _, _) = fails(source, Limits::new().with_max_work(budget));
            assert_eq!(stop, Stop::Limit(LimitField::Work), "{source}: {budget}");
        }
        let mut exact = context(Limits::new().with_max_work(work));
        assert!(request(source, &mut exact).is_ok());
        assert_eq!(exact.work_used(), work);
    }
}

// ---------------------------------------------------------------------------
// The resource bounds of representative literals

/// A probe that counts its readings and reports cancellation from its reading
/// `at` on.
#[derive(Clone)]
struct CancelAt {
    readings: Arc<AtomicU64>,
    at: u64,
}

impl CancelProbe for CancelAt {
    fn is_cancelled(&mut self) -> bool {
        self.readings.fetch_add(1, Ordering::Relaxed) + 1 >= self.at
    }

    fn fork(&self) -> Box<dyn CancelProbe> {
        Box::new(self.clone())
    }
}

/// A clock that advances by `step` at every reading, from `now`.
#[derive(Clone)]
struct Ticks {
    now: u64,
    step: u64,
}

impl Clock for Ticks {
    fn now(&mut self) -> u64 {
        let now = self.now;
        self.now += self.step;
        now
    }

    fn fork(&self) -> Box<dyn Clock> {
        Box::new(self.clone())
    }
}

/// Reads `source` under `limits` with a probe that cancels at its reading
/// `at`; the result comes with the number of readings.
fn probed(source: &str, limits: Limits, at: u64) -> (Result<Value, (Stop, usize, usize)>, u64) {
    let readings = Arc::new(AtomicU64::new(0));
    let probe = CancelAt {
        readings: Arc::clone(&readings),
        at,
    };
    let clock = Ticks { now: 0, step: 0 };
    let mut context = Context::with_observers(limits, Box::new(clock), Box::new(probe));
    let result = request(source, &mut context);
    (result, readings.load(Ordering::Relaxed))
}

/// A representative literal, with the cost of its value, the least `max_nodes`
/// that admits its syntax nodes and its value, and its charges: how many the
/// reading makes, how many the building makes, and the work of both.
struct Representative {
    source: &'static str,
    cost: (u64, u64),
    nodes: u64,
    reading: u64,
    building: u64,
    work: u64,
}

const REPRESENTATIVES: [Representative; 8] = [
    Representative {
        source: "\"aé中😀b\"",
        cost: (1, 19),
        nodes: 1,
        reading: 3,
        building: 3,
        work: 38,
    },
    Representative {
        source: r#"[1, "é", [2, 3]]"#,
        cost: (6, 43),
        nodes: 6,
        reading: 21,
        building: 25,
        work: 101,
    },
    Representative {
        source: r#"(1, "é", [2, 3])"#,
        cost: (6, 43),
        nodes: 6,
        reading: 21,
        building: 25,
        work: 101,
    },
    Representative {
        source: r#"{a: 1, b: "é", c: [2, 3]}"#,
        cost: (6, 46),
        nodes: 12,
        reading: 36,
        building: 43,
        work: 150,
    },
    Representative {
        source: r#"{true: 1, 2: "é", "c": [2, 3]}"#,
        cost: (6, 51),
        nodes: 12,
        reading: 37,
        building: 43,
        work: 159,
    },
    Representative {
        source: "list(2^3 - 1, (1 + 1)/4)",
        cost: (3, 21),
        nodes: 11,
        reading: 34,
        building: 50,
        work: 122,
    },
    Representative {
        source: "[x + 1, sin(x), true]",
        cost: (6, 27),
        nodes: 7,
        reading: 21,
        building: 29,
        work: 96,
    },
    Representative {
        source: r#"[[], (), record(), {}, ""]"#,
        cost: (6, 48),
        nodes: 6,
        reading: 23,
        building: 24,
        work: 109,
    },
];

#[test]
fn representative_literals_have_their_costs_and_charges() {
    for literal in &REPRESENTATIVES {
        let source = literal.source;
        let mut whole = context(Limits::new());
        let value = request(source, &mut whole).unwrap();
        let (nodes, bytes) = literal.cost;
        assert_eq!(value.storage(), Storage::new(nodes, bytes), "{source}");
        assert_eq!(whole.work_used(), literal.work, "{source}");
        // The reading needs no storage, and the building of a string or a
        // container checks its cost before its first charge.
        let no_storage = Limits::new().with_max_storage_bytes(HELD.bytes);
        let (stopped, reading) = probed(source, no_storage, u64::MAX);
        let (stop, start, end) = stopped.unwrap_err();
        assert_eq!(stop, Stop::Limit(LimitField::StorageBytes), "{source}");
        assert_eq!((start, end), (0, source.len()), "{source}");
        let (_, charges) = probed(source, Limits::new(), u64::MAX);
        assert_eq!(
            (reading, charges - reading),
            (literal.reading, literal.building),
            "{source}"
        );
    }
}

#[test]
fn exact_limits_admit_a_literal_and_one_less_names_the_limit() {
    for literal in &REPRESENTATIVES {
        let source = literal.source;
        let limits = |nodes, bytes, work| exactly(Limits::new().with_max_work(work), nodes, bytes);
        let (nodes, bytes, work) = (literal.nodes, literal.cost.1, literal.work);
        let value = request(source, &mut context(limits(nodes, bytes, work))).unwrap();
        assert!(same(&value, &read(source)), "{source}");
        // The last syntax node is the literal, and the last charge finishes its
        // value, so both are at the whole source.
        for (limits, field) in [
            (limits(nodes - 1, bytes, work), LimitField::Nodes),
            (limits(nodes, bytes, work - 1), LimitField::Work),
        ] {
            let whole = (Stop::Limit(field), 0, source.len());
            assert_eq!(fails(source, limits), whole, "{source}");
        }
        let (stop, _, _) = fails(source, limits(nodes, bytes - 1, work));
        assert_eq!(stop, Stop::Limit(LimitField::StorageBytes), "{source}");
    }
    // Factoring the polynomial of a root opens one frame at a time.
    let source = "[root(x^2 - 2, 0)]";
    let frames = |count| Limits::new().with_max_frames(count);
    let value = request(source, &mut context(frames(1))).unwrap();
    assert!(same(&value, &read(source)));
    assert_eq!(
        fails(source, frames(0)),
        (Stop::Limit(LimitField::Frames), 1, 17)
    );
}

// `request` checks after every run that what the request retains is unchanged.
#[test]
fn a_literal_is_cancelled_at_every_charge() {
    for literal in &REPRESENTATIVES {
        let source = literal.source;
        let charges = literal.reading + literal.building;
        for at in 1..=charges {
            let (result, readings) = probed(source, Limits::new(), at);
            let (stop, _, _) = result.unwrap_err();
            assert_eq!(stop, Stop::Cancelled, "{source}: {at}");
            assert_eq!(readings, at, "{source}");
        }
        let (result, _) = probed(source, Limits::new(), charges + 1);
        assert!(same(&result.unwrap(), &read(source)), "{source}");
    }
}

#[test]
fn a_deadline_ends_the_reading_and_the_building() {
    let timed = |source: &str, now, step, at| {
        let clock = Ticks { now, step };
        let limits = wide();
        let mut context =
            Context::with_observers(limits, Box::new(clock), Box::new(CancelFlag::new()))
                .with_deadline(at);
        let result = request(source, &mut context);
        (result, context.work_used())
    };
    for literal in &REPRESENTATIVES {
        let source = literal.source;
        // The place is that of the first charge, as for a cancellation.
        let (_, start, end) = probed(source, Limits::new(), 1).0.unwrap_err();
        let (result, work) = timed(source, 7, 0, 7);
        let expired = (Stop::Expired, start, end);
        assert_eq!((result.unwrap_err(), work), (expired, 0));
        let (result, work) = timed(source, 6, 0, 7);
        assert!(result.is_ok());
        assert_eq!(work, literal.work, "{source}");
    }
    // The clock is read once for every window of small charges, so a deadline
    // at three quarters of the windows passes while the elements are built.
    let source = ones(1_000);
    let (_, charges) = probed(&source, wide(), u64::MAX);
    let mut reading = context(wide().with_max_storage_bytes(HELD.bytes));
    request(&source, &mut reading).unwrap_err();
    let windows = charges / u64::from(POLL_WINDOW);
    let (result, work) = timed(&source, 0, 1, windows * 3 / 4);
    let (stop, start, end) = result.unwrap_err();
    assert_eq!((stop, &source[start..end]), (Stop::Expired, "1"));
    assert!(work > reading.work_used(), "{work}");
}

// Each step is the work done when it ends, from the amounts of the table
// "Charges" of the contract, and its place, from the table "Spans". The first
// starts where the reading ends, and the last ends with the request.
#[test]
fn a_failed_charge_of_the_building_names_the_place_of_its_step() {
    let literals: [(&str, u64, Steps); 2] = [
        (
            r#"{ab: [1, "c"], d: x/y, e: true}"#,
            54,
            &[
                // The record opens, and the key `ab` is taken.
                (64, 0, 31),
                (67, 1, 3),
                // The list opens, as the value of its entry; its two elements
                // are taken, and it closes.
                (77, 1, 13),
                (87, 6, 7),
                (98, 9, 12),
                (99, 5, 13),
                // The key `d`; `x`, `y` and their quotient are built, and the
                // quotient is taken as the value of its entry.
                (101, 15, 16),
                (104, 18, 19),
                (107, 20, 21),
                (128, 18, 21),
                (149, 15, 21),
                // The key `e` and its value.
                (151, 23, 24),
                (155, 23, 30),
                // The record closes, and its constructor walks the value.
                (u64::MAX, 0, 31),
            ],
        ),
        (
            "  [ (1) ]  ",
            15,
            &[
                (25, 2, 9),
                // The element is without its parentheses.
                (35, 5, 6),
                // The list closes at itself, and is finished at the source.
                (36, 2, 9),
                (u64::MAX, 0, 11),
            ],
        ),
    ];
    for (source, reading, steps) in literals {
        let mut whole = context(Limits::new());
        request(source, &mut whole).unwrap();
        let place = |work: u64| {
            let (stop, start, end) = fails(source, Limits::new().with_max_work(work));
            assert_eq!(stop, Stop::Limit(LimitField::Work), "{source}: {work}");
            (start, end)
        };
        for work in reading..whole.work_used() {
            let (_, start, end) = steps.iter().find(|step| step.0 > work).unwrap();
            assert_eq!(place(work), (*start, *end), "{source}: {work}");
        }
        // A cancellation is reported where the work runs out at the same
        // charge, from the first token on.
        let mut by_work: Vec<_> = (0..whole.work_used()).map(place).collect();
        by_work.dedup();
        let (_, charges) = probed(source, Limits::new(), u64::MAX);
        let mut by_cancelling: Vec<_> = (1..=charges)
            .map(|at| {
                let (stop, start, end) = probed(source, Limits::new(), at).0.unwrap_err();
                assert_eq!(stop, Stop::Cancelled, "{source}: {at}");
                (start, end)
            })
            .collect();
        by_cancelling.dedup();
        assert_eq!(by_cancelling, by_work, "{source}");
    }
}

// ---------------------------------------------------------------------------
// The scale

/// Runs `check` on a thread with a stack of 2 MiB.
fn on_a_small_stack(check: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(check)
        .unwrap()
        .join()
        .unwrap();
}

/// A list of `count` ones, written with brackets.
fn ones(count: usize) -> String {
    format!("[{}]", vec!["1"; count].join(", "))
}

/// The value of `source` under wide limits, and the work of reading it.
fn worked(source: &str) -> (Value, u64) {
    let mut context = context(wide());
    let value = request(source, &mut context).unwrap();
    (value, context.work_used())
}

#[test]
fn the_work_of_nested_lists_is_linear_in_their_depth() {
    on_a_small_stack(|| {
        const DEPTH: usize = 8_191;
        let (brackets, work) = worked(&nested(DEPTH, ""));
        assert_eq!(brackets.storage(), Storage::new(8_191, 65_528));
        // 16 units for each list, and one more for the end of the input.
        assert_eq!(work, 131_057);
        let source = format!("{}{}", "list(".repeat(DEPTH), ")".repeat(DEPTH));
        let (constructors, spelled) = worked(&source);
        assert!(same(&brackets, &constructors));
        // The four bytes of the name `list` more for each.
        assert_eq!(spelled, 163_821);
        let (half, half_work) = worked(&nested(4_095, ""));
        assert!(!made(|c| brackets.stored_eq(&half, c)));
        assert!(2 * work <= 5 * half_work, "{half_work} and {work}");
    });
}

#[test]
fn deep_literals_are_read_without_native_recursion() {
    on_a_small_stack(|| {
        const DEPTH: usize = 100_000;
        let (shallow, _) = worked("list(1)");
        assert!(same(&shallow, &list(&[term("1")])));
        assert_eq!(shallow.storage(), Storage::new(2, 13));
        let source = format!("{}1{}", "list(".repeat(DEPTH), ")".repeat(DEPTH));
        let (value, _) = worked(&source);
        assert_eq!(value.storage(), Storage::new(100_001, 800_005));
        assert!(same(&value, &worked(&source).0));
        drop(value);
        // A literal that fails at its last byte, or while it is built,
        // discards what it has.
        let unclosed = &source[..source.len() - 1];
        assert_eq!(
            fails(unclosed, wide()),
            (
                Stop::Fault(FaultKind::Syntax),
                unclosed.len(),
                unclosed.len()
            )
        );
        let broken = format!("[{source}, 1/0]");
        let (stop, _, _) = fails(&broken, wide());
        assert_eq!(stop, Stop::Fault(FaultKind::DivisionByZero));
    });
}

/// A map of the keys `count - 1` down to 0, each with itself as its value.
fn reversed_map(count: u64) -> String {
    let entries: Vec<String> = (0..count)
        .rev()
        .map(|key| format!("{key}: {key}"))
        .collect();
    format!("{{{}}}", entries.join(", "))
}

// The comparisons of the keys alone are counted beside the code, in
// `src/value/collection/literal/tests.rs`.
#[test]
fn wide_literals_are_sorted_and_need_no_depth() {
    on_a_small_stack(|| {
        let source = reversed_map(2_000);
        let entries: Vec<(MapKey, Value)> = (0..2_000)
            .map(|key| (int(key), term(&key.to_string())))
            .collect();
        let (value, work) = worked(&source);
        assert!(same(&value, &map(&entries)));
        // A syntax node for each key, value and entry, and one for the map.
        assert!(request(&source, &mut context(exactly(wide(), 6_001, 1 << 20))).is_ok());
        let (stop, _, _) = fails(&source, exactly(wide(), 6_000, 1 << 20));
        assert_eq!(stop, Stop::Limit(LimitField::Nodes));
        let (_, half) = worked(&reversed_map(1_000));
        assert!(2 * work <= 5 * half, "{half} and {work}");

        let source = ones(1_000);
        let flat = |depth| Limits::new().with_max_depth(depth);
        let value = request(&source, &mut context(flat(2))).unwrap();
        assert_eq!(value.storage(), Storage::new(1_001, 5_008));
        assert_eq!(
            fails(&source, flat(1)),
            (Stop::Limit(LimitField::Depth), 0, 1)
        );
    });
}
