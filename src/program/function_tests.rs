//! Unit tests of the values of user functions and programs: their display and
//! that it reads back, their cost and depth, their equality, and deep nesting.

use std::collections::BTreeMap;

use super::decimal::{decimal_text, is_decimal};
use super::tests::{Entry, Unit, Writer, nested, on_a_small_stack, parse, under};
use super::{
    CompiledFunction, CompiledNode, CompiledProgram, FunctionDefinition, Stmt, UserFunction,
};
use crate::context::{Storage, StorageCost};
use crate::encoding::{decode_value, encode_value};
use crate::number::{Integer, Rational};
use crate::term::Term;
use crate::value::{
    IteratorValue, KIND_PROGRAM, KIND_USER_FUNCTION, List, Text, Value, check_depth,
};
use crate::{Context, ErrorKind, FaultKind, LimitField, LimitId, Limits, Truth};

use Entry::{Function, Program};

// ---------------------------------------------------------------------------
// Helpers

pub(crate) fn wide() -> Context {
    under(
        Limits::new()
            .with_max_depth(10_000_000)
            .with_max_nodes(100_000_000)
            .with_max_storage_bytes(10_000_000_000)
            .with_max_work(100_000_000_000)
            .with_max_output_bytes(1_000_000_000)
            .with_max_input_bytes(1_000_000_000)
            .with_max_integer_bits(1_000_000),
    )
}

pub(crate) fn definition(source: &str) -> CompiledFunction {
    match parse(Function, source, &mut wide()) {
        Ok(Unit::Function(unit)) => unit,
        other => panic!("{source:?}: {other:?}"),
    }
}

pub(crate) fn program(source: &str) -> CompiledProgram {
    match parse(Program, source, &mut wide()) {
        Ok(Unit::Program(unit)) => unit,
        other => panic!("{source:?}: {other:?}"),
    }
}

fn captures(entries: &[(&str, &Value)]) -> BTreeMap<String, Value> {
    let entries = entries.iter();
    entries
        .map(|(name, value)| ((*name).to_owned(), (*value).clone()))
        .collect()
}

pub(crate) fn function(source: &str, entries: &[(&str, &Value)]) -> Value {
    let c = &mut wide();
    let function = UserFunction::new(definition(source), captures(entries), c).unwrap();
    Value::from_user_function(function, c).unwrap()
}

pub(crate) fn program_value(source: &str) -> Value {
    Value::from_program(program(source), &mut wide()).unwrap()
}

fn integer(number: i64) -> Value {
    let c = &mut wide();
    let number = Rational::from(Integer::from(number));
    let term = Term::number(number, c).unwrap();
    Value::from_term(term, c).unwrap()
}

fn text(source: &str) -> Value {
    let c = &mut wide();
    Value::from_text(Text::new(source, c).unwrap(), c).unwrap()
}

fn list(items: &[Value]) -> Value {
    let c = &mut wide();
    Value::from_list(List::from_values(items, c).unwrap(), c).unwrap()
}

fn shown(value: &Value) -> String {
    value.display(&mut wide()).unwrap()
}

fn exceeded(error: &crate::Error) -> Option<LimitField> {
    match error.exceeded()?.id() {
        LimitId::Field(field) => Some(*field),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Display

#[test]
fn a_program_is_written_in_its_canonical_form() {
    for (source, expected) in [
        ("{1}", "program { 1 }"),
        ("{ 042; 1.50; 0.250 }", "program { 42; 1.5; 0.25 }"),
        ("{let a=(1+2)*3;a}", "program { let a = (1 + 2)*3; a }"),
        ("{ (1+2)+3; 1+2+3 }", "program { (1 + 2) + 3; 1 + 2 + 3 }"),
        ("{ 1-(2-3)/4 }", "program { 1 - (2 - 3)/4 }"),
        ("{ (x*y)/z; x/(y*z) }", "program { (x*y)/z; x/(y*z) }"),
        ("{ -x^2; (-x)^2; x^-2 }", "program { -x^2; (-x)^2; x^-2 }"),
        ("{ x^y^z; (x^y)^z }", "program { x^y^z; (x^y)^z }"),
        ("{ -(x*y); -x*y; --x }", "program { -(x*y); -x*y; --x }"),
        ("{ x--y; x*-y }", "program { x - -y; x*-y }"),
        ("{ f(1, x); call h() }", "program { f(1, x); call h() }"),
        (
            "{ [1,\"a\\n\"]; () }",
            "program { list(1, \"a\\n\"); tuple() }",
        ),
        (
            "{ {b: 1, a: (2,)}; {}; record() }",
            "program { record(b: 1, a: tuple(2)); map(); record() }",
        ),
        (
            "{ {true: 1, -02: 2, \"c\": 3} }",
            "program { map(true: 1, -2: 2, \"c\": 3) }",
        ),
        (
            "{ run iter-product(); run col-field(r, then) }",
            "program { run iter-product(); run col-field(r, then) }",
        ),
        (
            "{ run precision(50, nearest); call g(run col-len([1])) }",
            "program { run precision(50, nearest); call g(run col-len(list(1))) }",
        ),
        (
            "{ for k in [1] do { k }; return k }",
            "program { for k in list(1) do { k }; return k }",
        ),
        (
            "{ if and(x<1,not(defined(y)),is_real(z)) then {1} else {2} }",
            "program { if and(x < 1, not(defined(y)), is_real(z)) then { 1 } else { 2 } }",
        ),
        (
            "{ fn g(x,y)=x; fn h():={g}; 1 }",
            "program { fn g(x, y) = x; fn h() := { g }; 1 }",
        ),
        (
            "{ piecewise(x==1,2,3); derivative(x^2,x,1); substitute(x,x=1,y=2) }",
            "program { piecewise(x == 1, 2, 3); derivative(x^2, x, 1); \
             substitute(x, x = 1, y = 2) }",
        ),
        (
            "{ root(x^2-2,1); croot(x^2+1,0); pi+i; undefined }",
            "program { root(x^2 - 2, 1); croot(x^2 + 1, 0); pi + i; undefined }",
        ),
    ] {
        assert_eq!(shown(&program_value(source)), expected, "{source}");
        assert_eq!(program(expected), program(source), "{source}");
    }
}

// Each text keeps the parentheses without which it would be another unit or
// none.
#[test]
fn parentheses_stay_where_a_word_or_a_truth_value_needs_them() {
    for source in [
        "program { if (true) then { 1 } else { 2 } }",
        "program { if true then { 1 } else { 2 } }",
        "program { if (true) + 1 then { 1 } else { 2 } }",
        "program { if (false) == x then { 1 } else { 2 } }",
        "program { if x == false then { 1 } else { 2 } }",
        "program { piecewise((true) == x, 1, 2) }",
        "program { (let) + 1; (fn); (for)^2; (if)*x; (return) }",
        "program { let let = let; return return + if }",
        "program { call + run; program; do; then }",
        "program { -let; [1]; 2 }",
    ] {
        let expected = source.replace("[1]", "list(1)");
        assert_eq!(shown(&program_value(source)), expected);
        assert_eq!(program(&expected), program(source));
    }
    assert_ne!(
        program("{ if (true) then { 1 } else { 2 } }"),
        program("{ if true then { 1 } else { 2 } }")
    );
    let source = "fn g(x) = piecewise((true) == x, 1, true)";
    assert_eq!(
        shown(&function(source, &[])),
        format!("{source}; captures: []")
    );
}

#[test]
fn a_function_is_written_with_the_names_of_its_captures_and_not_their_values() {
    let [one, words] = [integer(1), text("secret")];
    let value = function("fn h(x,y):={x+a;b}", &[("b", &words), ("a", &one)]);
    assert_eq!(
        shown(&value),
        "fn h(x, y) := { x + a; b }; captures: [a, b]"
    );
    assert_eq!(
        shown(&function("fn h()=1", &[])),
        "fn h() = 1; captures: []"
    );
    let inner = list(&[value]);
    assert_eq!(
        shown(&inner),
        "list(fn h(x, y) := { x + a; b }; captures: [a, b])"
    );
}

// A control character is escaped. The three others are not control characters,
// stay as they are, and read back.
#[test]
fn the_characters_of_a_string_stay_on_one_line() {
    let source = "program { \"\u{202E}\u{2028}\u{200B}\\u{85}\" }";
    let value = program_value(source);
    assert_eq!(shown(&value), source);
    assert!(!shown(&value).chars().any(char::is_control));
    assert_eq!(program(&shown(&value)), program(source));
}

#[test]
fn a_display_needs_all_its_output() {
    for value in [
        program_value("{ let a = [1.5, \"é\"]; {1: a} }"),
        function("fn h(x) = x^2 + 1/4", &[("a", &integer(1))]),
    ] {
        let bytes = shown(&value).len() as u64;
        let limits = |bytes| Limits::new().with_max_output_bytes(bytes);
        let c = &mut under(limits(bytes));
        assert_eq!(value.display(c).unwrap().len() as u64, bytes);
        assert_eq!(c.output_used(), bytes);
        let error = value.display(&mut under(limits(bytes - 1))).unwrap_err();
        assert_eq!(exceeded(&error), Some(LimitField::OutputBytes));
    }
}

#[test]
fn a_long_decimal_is_written_with_every_digit() {
    for digits in [
        "0.5",
        "0.0000000000000000000000000000001",
        "0.0009765625",
        "123456789012345678901234567890.000000000000000000008",
    ] {
        let source = format!("program {{ {digits} }}");
        assert_eq!(shown(&program_value(&source)), source);
    }
    let long = format!("program {{ 0.{}1 }}", "0".repeat(2_000));
    assert_eq!(shown(&program_value(&long)), long);
}

// A reduced denominator belongs to a decimal when it is $2^a 5^b$, and the larger
// exponent is the number of the digits after the point.
#[test]
fn a_denominator_of_twos_and_fives_belongs_to_a_decimal() {
    let c = &mut wide();
    let power = |base: i64, exponent: usize, c: &mut Context| {
        let base = Integer::from(base);
        (0..exponent).fold(Integer::from(1_i64), |power, _| {
            power.multiply(&base, c).unwrap()
        })
    };
    let exponents = (0..12).chain([63, 64, 65, 149, 302]);
    for (twos, fives) in exponents
        .clone()
        .flat_map(|a| exponents.clone().map(move |b| (a, b)))
    {
        let denominator = power(2, twos, c).multiply(&power(5, fives, c), c).unwrap();
        let value = Rational::new(Integer::from(1_i64), denominator.clone(), c).unwrap();
        assert!(is_decimal(&value, c).unwrap(), "{twos} {fives}");
        let text = decimal_text(&value, c).unwrap();
        let digits = text.split_once('.').map_or(0, |(_, digits)| digits.len());
        assert_eq!(digits, twos.max(fives), "{text}");
        for factor in [3_i64, 7, 11, 13] {
            let factor = Integer::from(factor);
            let other = denominator.multiply(&factor, c).unwrap();
            let value = Rational::new(Integer::from(1_i64), other, c).unwrap();
            assert!(!is_decimal(&value, c).unwrap(), "{twos} {fives} {factor:?}");
        }
    }
}

// The default limits admit a program with some decimals of 1,000 digits wherever it
// goes.
#[test]
fn long_decimals_are_read_and_written_under_the_default_limits() {
    let number = format!("0.{}1", "0".repeat(1_000));
    let source = format!("program {{ [{number}, {number}, {number}, {number}, {number}] }}");
    let value = program_value(&source);
    let limits = || under(Limits::new());
    let bytes = encode_value(&value, &mut limits()).unwrap();
    let read = decode_value(&bytes, &mut limits()).unwrap();
    assert!(read.stored_eq(&value, &mut limits()).unwrap());
    assert_eq!(
        read.display(&mut limits()).unwrap().len(),
        value.display(&mut wide()).unwrap().len()
    );
}

/// The sources of `count` programs and as many definitions, made by the
/// productions of the grammar.
pub(crate) fn written_sources(seed: u64, count: usize) -> Vec<(String, String)> {
    let mut writer = Writer::new(seed);
    let mut write = |round| {
        let depth = 1 + round % 4;
        let program = writer.write(Program, depth);
        (program, writer.write(Function, depth))
    };
    (0..count).map(&mut write).collect()
}

// The text of every unit that the productions make compiles to that unit.
#[test]
fn seeded_2000_written_units_read_back_from_their_display() {
    for (source, other) in written_sources(0x5EED_0000_0306_0101, 1_000) {
        let text = shown(&program_value(&source));
        assert_eq!(program(&text), program(&source), "{source:?}: {text:?}");
        let text = shown(&function(&other, &[]));
        let text = text.strip_suffix("; captures: []").unwrap();
        assert_eq!(definition(text), definition(&other), "{other:?}: {text:?}");
    }
}

// ---------------------------------------------------------------------------
// Local functions

/// The functions that the nodes of `unit` define, in their order.
fn local_functions(nodes: &[CompiledNode]) -> Vec<&FunctionDefinition> {
    let definitions = nodes.iter().filter_map(|node| match node {
        CompiledNode::Statement(Stmt::LocalFn(definition)) => Some(definition),
        _ => None,
    });
    definitions.collect()
}

// Taken out of its unit, a local function is the one that its text defines, and
// it has the free names of its own.
#[test]
fn a_local_function_is_a_unit_of_its_own() {
    for (source, expected) in [
        (
            "{ let k = 1; fn h(u) = u + k; k }",
            &[("fn h(u) = u + k", "k")][..],
        ),
        (
            "{ [a, 2]; fn f(u) := { fn g(v) = u*v + c; g }; b }",
            &[
                ("fn g(v) = u*v + c", "c u"),
                ("fn f(u) := { fn g(v) = u*v + c; g }", "c"),
            ],
        ),
        (
            "{ for k in s do { fn h() := { call h(k) } } }",
            &[("fn h() := { call h(k) }", "k")],
        ),
    ] {
        let unit = program(source);
        let found = local_functions(&unit.nodes);
        assert_eq!(found.len(), expected.len(), "{source}");
        for (found, (text, names)) in found.into_iter().zip(expected) {
            let c = &mut wide();
            let local = CompiledFunction::from_local(found, &unit.nodes, c).unwrap();
            assert_eq!(local, definition(text), "{source}");
            assert_eq!(local.free_names(c).unwrap().join(" "), *names, "{text}");
        }
    }
}

#[test]
fn nodes_out_of_their_order_make_no_local_function() {
    let unit = program("{ fn h(u) = u + 1; h }");
    let [found] = local_functions(&unit.nodes)[..] else {
        panic!("one function");
    };
    for (root, nodes) in [(unit.nodes.len(), &unit.nodes[..]), (1, &unit.nodes[2..])] {
        let found = FunctionDefinition {
            body: found.body.at(root),
            ..found.clone()
        };
        let error = CompiledFunction::from_local(&found, nodes, &mut wide()).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Internal));
    }
}

#[test]
fn seeded_written_local_functions_read_back_from_their_display() {
    let mut count = 0;
    for (source, _) in written_sources(0x5EED_0000_0306_0103, 1_000) {
        let unit = program(&source);
        for found in local_functions(&unit.nodes) {
            let c = &mut wide();
            let local = CompiledFunction::from_local(found, &unit.nodes, c).unwrap();
            let value = UserFunction::new(local.clone(), BTreeMap::new(), c).unwrap();
            let text = value.format_display(c).unwrap();
            let text = text.strip_suffix("; captures: []").unwrap();
            assert_eq!(definition(text), local, "{text:?}");
            count += 1;
        }
    }
    assert!(count > 50, "{count}");
}

// ---------------------------------------------------------------------------
// Cost and depth

// The cost of each node is that of the table of the syntax.
#[test]
fn a_unit_costs_its_names_its_numbers_and_its_nodes() {
    for (source, nodes, bytes) in [
        // The program (1, 8), its block (1, 0), the statement (1, 0) and 1,
        // which has one bit above and one below the line.
        ("{ 1 }", 4, 8 + 5),
        // 3/2 has 2 + 2 + 3 bytes.
        ("{ 1.5 }", 4, 8 + 7),
        ("{ let abc = x }", 4, 8 + 3 + 1),
        ("{ pi; i; undefined }", 8, 8 + 2 + 1 + 9),
        ("{ x + y - z }", 7, 8 + 3 + 3),
        ("{ \"ab\" }", 4, 8 + 10),
        ("{ [] }", 4, 8 + 8),
        ("{ {ab: true} }", 5, 8 + 10 + 1),
        ("{ {12: x, \"abc\": y} }", 6, 8 + 8 + 8 + 3 + 2),
        // The word is a node of its own.
        ("{ run col-field(r, name) }", 6, 8 + 9 + 4 + 1),
        ("{ call abc(x) }", 5, 8 + 3 + 1),
        ("{ if x < y then { z } else { z } }", 12, 8 + 1 + 4),
        ("{ for abc in x do { y } }", 7, 8 + 3 + 2),
        // The local function (1 + 2, 8 + 5), its body (1, 1).
        ("{ fn abc(x, y) = x }", 6, 8 + 13 + 1),
    ] {
        let cost = program_value(source).storage();
        assert_eq!(cost, Storage::new(nodes, bytes), "{source}");
    }
    let words = text("abcd");
    let value = function("fn abc(x, y) = x", &[("ab", &words)]);
    // (3, 13) and (1, 1), and the capture (1, 12) under a name of 2 bytes.
    assert_eq!(value.storage(), Storage::new(5, 13 + 1 + 12 + 2));
}

#[test]
fn the_cost_and_the_depth_of_a_function_are_limited_exactly() {
    let inner = list(&[list(&[integer(1)])]);
    for (source, entries, depth) in [
        ("fn h(x) = x", vec![], 2),
        ("fn h(x) = x^2*3 + 1", vec![], 5),
        ("fn h(x) := { x }", vec![], 3),
        ("fn h(x) = x", vec![("a", &inner)], 3),
        ("fn h(x) := { fn g(y) := { y }; 1 }", vec![("a", &inner)], 5),
    ] {
        let value = function(source, &entries);
        assert_eq!(check_depth(&value, &mut wide()).unwrap(), depth, "{source}");
        let Storage { nodes, bytes } = value.storage();
        let build = |limits: Limits| {
            UserFunction::new(definition(source), captures(&entries), &mut under(limits))
        };
        let exact = Limits::new()
            .with_max_depth(depth)
            .with_max_nodes(nodes)
            .with_max_storage_bytes(bytes);
        assert!(build(exact).is_ok(), "{source}");
        for (limits, field) in [
            (exact.with_max_depth(depth - 1), LimitField::Depth),
            (exact.with_max_nodes(nodes - 1), LimitField::Nodes),
            (
                exact.with_max_storage_bytes(bytes - 1),
                LimitField::StorageBytes,
            ),
        ] {
            let error = build(limits).unwrap_err();
            assert_eq!(exceeded(&error), Some(field), "{source}");
        }
    }
    // A local function that is taken out of its unit has the same limits.
    let unit = program("{ fn g(y) := { y }; 1 }");
    let local = unit.nodes().iter().find_map(|node| match node {
        CompiledNode::Statement(Stmt::LocalFn(local)) => Some(local),
        _ => None,
    });
    let build = |captured: &Value, depth| {
        let c = &mut under(Limits::new().with_max_depth(depth));
        let local = CompiledFunction::from_local(local.unwrap(), unit.nodes(), &mut wide());
        UserFunction::new(local.unwrap(), captures(&[("a", captured)]), c)
    };
    let listed = list(std::slice::from_ref(&inner));
    for (captured, depth) in [(&integer(1), 3), (&inner, 3), (&listed, 4)] {
        let value = Value::from_user_function(build(captured, depth).unwrap(), &mut wide());
        assert_eq!(check_depth(&value.unwrap(), &mut wide()).unwrap(), depth);
        let error = build(captured, depth - 1).unwrap_err();
        assert_eq!(exceeded(&error), Some(LimitField::Depth));
    }
}

// A value that is captured twice is counted twice, so the sum can be larger than
// every limit, where it must not stop at the largest number.
#[test]
fn a_cost_beyond_every_limit_is_an_error() {
    let largest = Limits::new()
        .with_max_nodes(u64::MAX)
        .with_max_storage_bytes(u64::MAX)
        .with_max_depth(u64::MAX)
        .with_max_work(u64::MAX);
    let mut value = function("fn f() = 1", &[]);
    let mut layers = 0;
    let error = loop {
        let entries = captures(&[("a", &value), ("b", &value)]);
        match UserFunction::new(definition("fn f() = 1"), entries, &mut under(largest)) {
            Ok(function) => {
                value = Value::from_user_function(function, &mut under(largest)).unwrap();
            }
            Err(error) => break error,
        }
        layers += 1;
        assert!(layers < 64, "no error after {layers} layers");
    };
    assert_eq!(exceeded(&error), Some(LimitField::StorageBytes));
    assert!(layers >= 55, "{layers}");
}

#[test]
fn the_depth_is_checked_before_the_cost() {
    let inner = function("fn f() = 1", &[]);
    let limits = |depth| {
        let limits = Limits::new().with_max_depth(depth).with_max_nodes(1);
        under(limits.with_max_storage_bytes(1))
    };
    let error = |depth| {
        let entries = captures(&[("a", &inner)]);
        UserFunction::new(definition("fn g() = 1"), entries, &mut limits(depth)).unwrap_err()
    };
    assert_eq!(exceeded(&error(1)), Some(LimitField::Depth));
    assert_eq!(exceeded(&error(64)), Some(LimitField::Nodes));
}

#[test]
fn a_captured_name_is_an_identifier() {
    for name in ["", "1a", "a b", "é"] {
        let entries = captures(&[(name, &integer(1))]);
        let error = UserFunction::new(definition("fn h() = 1"), entries, &mut wide());
        let kind = error.unwrap_err().kind();
        assert_eq!(kind, ErrorKind::Fault(FaultKind::InvalidBinding), "{name}");
    }
}

// ---------------------------------------------------------------------------
// Values

#[test]
fn functions_and_programs_are_equal_by_their_stored_forms() {
    let [one, two] = [integer(1), integer(2)];
    let base = function("fn h(x) = x + a", &[("a", &one)]);
    let same = function("fn h(x)=(x+a)", &[("a", &integer(1))]);
    let c = &mut wide();
    assert!(base.stored_eq(&same, c).unwrap());
    assert_eq!(base.equal(&same, c).unwrap(), Truth::True);
    for other in [
        function("fn h(x) = x + a", &[("a", &two)]),
        function("fn h(x) = x + a", &[]),
        function("fn h(x) = x + a", &[("b", &one)]),
        function("fn h(y) = y + a", &[("a", &one)]),
        function("fn g(x) = x + a", &[("a", &one)]),
        function("fn h(x) = a + x", &[("a", &one)]),
        function("fn h(x) := { x + a }", &[("a", &one)]),
    ] {
        assert!(!base.stored_eq(&other, c).unwrap(), "{}", shown(&other));
        assert_eq!(base.equal(&other, c).unwrap(), Truth::Unknown);
    }
    let [left, right, other] = ["{1}", "program { (1) }", "{2}"].map(program_value);
    assert!(left.stored_eq(&right, c).unwrap());
    assert_eq!(left.equal(&right, c).unwrap(), Truth::True);
    assert_eq!(left.equal(&other, c).unwrap(), Truth::Unknown);
    assert_eq!(left.equal(&base, c).unwrap(), Truth::False);
}

#[test]
fn a_value_gives_its_function_or_its_program_and_has_its_kind() {
    let value = function("fn h(x) = x", &[("a", &integer(7))]);
    let inner = value.as_user_function().unwrap();
    assert_eq!(inner.definition(), &definition("fn h(x) = x"));
    let captured: Vec<(&str, String)> = inner
        .captures()
        .map(|(name, value)| (name, shown(value)))
        .collect();
    assert_eq!(captured, [("a", "7".to_owned())]);
    assert_eq!(value.kind_name(), "user-function");
    assert!(value.as_program().is_none() && value.as_iterator().is_none());

    let value = program_value("{ 1 }");
    assert_eq!(value.as_program().unwrap(), &program("{ 1 }"));
    assert_eq!(value.kind_name(), "program");
    assert!(value.as_user_function().is_none());

    for kind in [KIND_USER_FUNCTION, KIND_PROGRAM] {
        let error = Value::from_atom(kind, Truth::True, &mut wide()).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Unsupported));
    }
}

/// A function that has captured the one before it, `count` times, with a list
/// and an iterator between them now and then.
fn chain(count: usize) -> Value {
    let c = &mut wide();
    let unit = definition("fn h() = a");
    let mut value = integer(1);
    for place in 0..count {
        let captured = match place % 4 {
            1 => Value::from_list(List::from_values(&[value], c).unwrap(), c).unwrap(),
            2 => Value::from_iterator(IteratorValue::repeat(&value, c).unwrap(), c).unwrap(),
            _ => value,
        };
        let captures = BTreeMap::from([("a".to_owned(), captured)]);
        let function = UserFunction::new(unit.clone(), captures, c).unwrap();
        value = Value::from_user_function(function, c).unwrap();
    }
    value
}

#[test]
fn a_chain_of_100000_closures_is_used_and_dropped_on_a_2_mib_stack() {
    on_a_small_stack(|| {
        const COUNT: usize = 100_000;
        let (left, right) = (chain(COUNT), chain(COUNT));
        let c = &mut wide();
        assert!(left.stored_eq(&right, c).unwrap());
        assert_eq!(left.equal(&right, c).unwrap(), Truth::True);
        let levels = COUNT as u64 * 3 / 2;
        assert_eq!(check_depth(&left, c).unwrap(), levels + 1);
        assert_eq!(shown(&left), "fn h() = a; captures: [a]");
        let inside = list(&[left.clone(), right]);
        drop(left);
        drop(inside);
    });
}

#[test]
fn a_deep_body_is_measured_and_written_on_a_2_mib_stack() {
    on_a_small_stack(|| {
        const COUNT: usize = 20_000;
        let source = nested("-(1 + ", COUNT, "x", ")");
        let value = function(&format!("fn h(x) = {source}"), &[]);
        assert_eq!(shown(&value), format!("fn h(x) = {source}; captures: []"));
        let source = nested("{ for x in y do ", COUNT, "{ 1 }", " }");
        let value = program_value(&source);
        assert_eq!(shown(&value), format!("program {source}"));
    });
}
