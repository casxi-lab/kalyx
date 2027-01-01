//! Unit tests of the encodings of strings, collections and iterators: the bytes,
//! the costs and the depths of the formal specification; one encoding whatever
//! the order of construction; the inputs that are rejected; the numbers of the
//! elements that an iterator still gives; and the order in which limits are
//! reported. The bounds of the representative values, the cancellation, the deep
//! values and the random ones are tested in
//! [`collection_boundary_tests`](super::collection_boundary_tests).

use super::answer_tests::rejected_examples;
use super::boundary_tests::with_limit;
use super::pieces::Walk;
use super::positions::remaining_choices;
use super::term_boundary_tests::{TWO_ENTRIES, WRONG_MASK, computes, depth_of};
use super::term_tests::{KINDS, built, hex, root, term, value_of};
use super::tests::{
    assert_rejected, assert_same, binary64, context_with, decoded, default_context, encoded,
    exceeded_field, fault, number, stream,
};
use super::*;
use crate::context::Storage;
use crate::number::Integer;
use crate::program::function_tests::function;
use crate::syntax::parse_literal;
use crate::value::{
    EnumerationKind, IteratorForecast, IteratorStep, IteratorValue, List, Map, MapKey, Record,
    Text, Tuple, truth_from_bool,
};
use crate::{Limits, Settled, Truth};

/// Limits that no value of these tests reaches.
pub(super) fn ample() -> Limits {
    Limits::new()
        .with_max_work(1_000_000_000)
        .with_max_input_bytes(100_000_000)
        .with_max_output_bytes(100_000_000)
        .with_max_depth(10_000_000)
        .with_max_nodes(10_000_000)
        .with_max_storage_bytes(1_000_000_000)
}

pub(super) fn wide() -> Context {
    context_with(ample())
}

pub(super) fn int(n: i64) -> Value {
    number(n, 1)
}

pub(super) fn truth(value: bool) -> Value {
    Value::from_truth(truth_from_bool(value), &mut wide()).unwrap()
}

pub(super) fn text(text: &str) -> Value {
    Value::from_text(Text::new(text, &mut wide()).unwrap(), &mut wide()).unwrap()
}

pub(super) fn list(values: &[Value]) -> Value {
    let list = List::from_values(values, &mut wide()).unwrap();
    Value::from_list(list, &mut wide()).unwrap()
}

pub(super) fn tuple(values: &[Value]) -> Value {
    let tuple = Tuple::from_values(values, &mut wide()).unwrap();
    Value::from_tuple(tuple, &mut wide()).unwrap()
}

pub(super) fn record(entries: &[(&str, Value)]) -> Value {
    let named = |(name, value): &(&str, Value)| (String::from(*name), value.clone());
    let entries: Vec<_> = entries.iter().map(named).collect();
    let record = Record::from_entries(&entries, &mut wide()).unwrap();
    Value::from_record(record, &mut wide()).unwrap()
}

pub(super) fn map(entries: &[(MapKey, Value)]) -> Value {
    let map = Map::from_entries(entries, &mut wide()).unwrap();
    Value::from_map(map, &mut wide()).unwrap()
}

pub(super) fn key(text: &str) -> MapKey {
    MapKey::Text(String::from(text))
}

/// The list of these numbers.
pub(super) fn ints(numbers: &[i64]) -> Value {
    list(&numbers.iter().map(|n| int(*n)).collect::<Vec<_>>())
}

pub(super) fn valued(iterator: IteratorValue) -> Value {
    Value::from_iterator(iterator, &mut wide()).unwrap()
}

pub(super) fn elements(source: &Value) -> IteratorValue {
    IteratorValue::list(source, &mut wide()).unwrap()
}

pub(super) fn range(start: i64, end: i64, step: i64) -> IteratorValue {
    let [start, end, step] = [start, end, step].map(Integer::from);
    IteratorValue::range(start, end, step, &mut wide()).unwrap()
}

pub(super) fn counter(start: i64, step: i64) -> IteratorValue {
    IteratorValue::counter(start.into(), step.into(), &mut wide()).unwrap()
}

pub(super) fn repeat(value: &Value) -> IteratorValue {
    IteratorValue::repeat(value, &mut wide()).unwrap()
}

pub(super) fn zip(left: &IteratorValue, right: &IteratorValue) -> IteratorValue {
    left.zip(right, &mut wide()).unwrap()
}

/// The results of `function` for the values of `source`.
pub(super) fn mapped(source: &IteratorValue, function: &Value) -> IteratorValue {
    source.map(function, &mut wide()).unwrap()
}

/// The values of `source` that `function` accepts.
pub(super) fn filtered(source: &IteratorValue, function: &Value) -> IteratorValue {
    source.filter(function, &mut wide()).unwrap()
}

/// The enumeration of `kind` over `sources` at its first positions.
pub(super) fn choices(kind: EnumerationKind, sources: &[Value], k: usize) -> IteratorValue {
    let context = &mut wide();
    match kind {
        EnumerationKind::Product => IteratorValue::product(sources, context),
        EnumerationKind::Permutation => IteratorValue::permutations(&sources[0], k, context),
        EnumerationKind::Combination => IteratorValue::combinations(&sources[0], k, context),
    }
    .unwrap()
}

/// What a step of `iterator` gives, and the iterator after it.
fn step(iterator: &IteratorValue) -> (IteratorStep, IteratorValue) {
    let Settled::Value(advance) = iterator.step(&mut wide()).unwrap() else {
        panic!("a step is always settled");
    };
    (advance.outcome, advance.next)
}

pub(super) fn after(steps: usize, iterator: &IteratorValue) -> IteratorValue {
    let mut iterator = iterator.clone();
    for _ in 0..steps {
        iterator = step(&iterator).1;
    }
    iterator
}

/// The iterator that the encoding of `iterator` decodes to.
fn resumed(iterator: &IteratorValue) -> IteratorValue {
    let bytes = encode_value(&valued(iterator.clone()), &mut wide()).unwrap();
    let copy = decode_value(&bytes, &mut wide()).unwrap();
    copy.as_iterator().unwrap().clone()
}

/// How many elements are left, when that is a number.
fn left(iterator: &IteratorValue) -> Option<Integer> {
    match iterator.forecast() {
        IteratorForecast::Exact(count) => Some(count.clone()),
        IteratorForecast::Never | IteratorForecast::Unknown => None,
    }
}

/// Checks the bytes of `value`, its cost and its depth: both directions pass
/// with exactly these limits and fail with one less of any of them.
fn assert_needs(value: &Value, bytes: &str, nodes: u64, storage: u64, depth: u64) {
    let bytes = hex(bytes);
    assert_eq!(encoded(value), bytes, "{value:?}");
    assert_same(&decoded(&bytes), value);
    assert_eq!(
        value.storage(),
        Storage::new(nodes, storage),
        "{bytes:02X?}"
    );
    assert_eq!(decoded(&bytes).storage(), value.storage());
    let exact = Limits::new()
        .with_max_nodes(nodes)
        .with_max_storage_bytes(storage)
        .with_max_depth(depth);
    assert_eq!(
        encode_value(value, &mut context_with(exact)).unwrap(),
        bytes
    );
    decode_value(&bytes, &mut context_with(exact)).unwrap();
    for (field, amount) in [
        (LimitField::Nodes, nodes),
        (LimitField::StorageBytes, storage),
        (LimitField::Depth, depth),
    ] {
        if amount > 0 {
            let less = with_limit(exact, field, amount - 1);
            let result = encode_value(value, &mut context_with(less));
            assert_eq!(exceeded_field(result), field, "{bytes:02X?}");
            let result = decode_value(&bytes, &mut context_with(less));
            assert_eq!(exceeded_field(result), field, "{bytes:02X?}");
        }
    }
}

/// `body` after the version byte is rejected as no encoding of a value.
fn assert_invalid(body: &str) {
    let bytes = [vec![0x01], hex(body)].concat();
    assert_rejected(&bytes, FaultKind::InvalidEncoding);
}

const HALF: &str = "17 00 01 FF 02 FF";
const ONE: &str = "17 00 01 FF 01 FF";
const TWO: &str = "17 00 02 FF 01 FF";
const YES: &str = "23 11";

// ---------------------------------------------------------------------------
// Strings and containers

#[test]
fn strings_and_containers_have_the_bytes_costs_and_depths_of_the_specification() {
    assert_needs(&text("a\u{E9}"), "01 44 03 FF 61 C3 A9", 1, 11, 0);
    let pair = [number(1, 2), truth(true)];
    let items = format!("02 FF {HALF} {YES}");
    assert_needs(&list(&pair), &format!("01 45 {items}"), 3, 15, 2);
    assert_needs(&tuple(&pair), &format!("01 46 {items}"), 3, 15, 2);
    let sample = record(&[("a", text("x")), ("B", int(1))]);
    let bytes = format!("01 47 02 FF 01 FF 42 {ONE} 01 FF 61 44 01 FF 78");
    assert_needs(&sample, &bytes, 3, 24, 2);
    // A record may use the names that a symbol cannot have.
    let reserved = record(&[("pi", int(1))]);
    assert_needs(
        &reserved,
        &format!("01 47 01 FF 02 FF 70 69 {ONE}"),
        2,
        15,
        2,
    );

    let integer = |n: i64| MapKey::Integer(n.into());
    let keys = [
        (MapKey::Bool(false), int(1)),
        (MapKey::Bool(true), int(2)),
        (integer(-1), int(3)),
        (integer(2), int(4)),
        (key("1"), int(5)),
        (key("\u{E9}"), int(6)),
    ];
    let bytes = "01 48 06 FF 00 00 17 00 01 FF 01 FF 00 01 17 00 02 FF 01 FF \
        01 01 01 FF 17 00 03 FF 01 FF 01 00 02 FF 17 00 04 FF 01 FF \
        02 01 FF 31 17 00 05 FF 01 FF 02 02 FF C3 A9 17 00 06 FF 01 FF";
    assert_needs(&map(&keys), bytes, 7, 62, 2);
    let one = |key| map(&[(key, truth(true))]);
    let bytes = format!("01 48 01 FF 00 01 {YES}");
    assert_needs(&one(MapKey::Bool(true)), &bytes, 2, 10, 1);
    let bytes = format!("01 48 01 FF 01 00 2D 01 FF {YES}");
    assert_needs(&one(integer(300)), &bytes, 2, 22, 1);
    let bytes = format!("01 48 01 FF 02 02 FF 61 62 {YES}");
    assert_needs(&one(key("ab")), &bytes, 2, 11, 1);

    let empty = [list(&[]), tuple(&[]), record(&[]), map(&[])];
    for (value, tag) in empty.iter().zip(["45", "46", "47", "48"]) {
        assert_needs(value, &format!("01 {tag} FF"), 1, 8, 1);
    }
}

#[test]
fn keys_out_of_order_or_of_an_unknown_form_are_rejected() {
    // The baselines are accepted.
    decoded(&hex(&format!("01 47 02 FF 01 FF 42 {YES} 01 FF 61 {YES}")));
    decoded(&hex(&format!("01 48 02 FF 00 00 {YES} 01 00 FF {YES}")));
    // A text key may be a name that a symbol cannot have, here `pi`.
    decoded(&hex(&format!("01 48 01 FF 02 02 FF 70 69 {YES}")));
    for body in [
        format!("47 02 FF 01 FF 61 {YES} 01 FF 42 {YES}"),
        format!("47 02 FF 01 FF 61 {YES} 01 FF 61 {YES}"),
        format!("47 01 FF FF {YES}"),
        format!("47 01 FF 02 FF 31 61 {YES}"),
        format!("47 01 FF 02 FF C3 A9 {YES}"),
        format!("48 02 FF 01 00 FF {YES} 00 00 {YES}"),
        format!("48 02 FF 00 00 {YES} 00 00 {YES}"),
        format!("48 02 FF 02 01 FF 31 {YES} 01 00 01 FF {YES}"),
        format!("48 02 FF 01 00 02 FF {YES} 01 00 01 FF {YES}"),
        format!("48 01 FF 03 00 {YES}"),
        format!("48 01 FF 00 02 {YES}"),
        format!("48 01 FF 01 01 FF {YES}"),
        format!("48 01 FF 02 01 FF C3 {YES}"),
        // A scope is no key.
        format!("48 01 FF 4F FF {YES}"),
        String::from("44 01 FF C3"),
        String::from("44 04 FF 61 C3 A9"),
        String::from("45 01 FF 50"),
        String::from("45 01 FF"),
        format!("45 01 FF {YES} 00"),
    ] {
        assert_invalid(&body);
    }
    // The count is compared with the nodes that are left before any key is read.
    let context = &mut context_with(Limits::new().with_max_nodes(2));
    let bytes = hex(&format!("01 48 03 FF 03 {YES}"));
    assert_eq!(
        exceeded_field(decode_value(&bytes, context)),
        LimitField::Nodes
    );
}

#[test]
fn reserved_and_unassigned_tags_inside_a_value_are_told_apart() {
    for reserved in ["C0", "C1", "C2", "C3"] {
        for before in ["45 01 FF", "49 01 FF 07", "49 01 FF 00", "48 01 FF 00 00"] {
            let bytes = hex(&format!("01 {before} {reserved}"));
            assert_rejected(&bytes, FaultKind::Unsupported);
        }
    }
    // The kinds and the stages that no release has yet are unassigned.
    for tag in ["50", "60", "D0", "FF"] {
        assert_invalid(&format!("45 01 FF {tag}"));
        assert_invalid(tag);
    }
    // The tag comes before the depth and the cost.
    let tight = Limits::new().with_max_depth(1).with_max_nodes(2);
    for (tag, kind) in [
        ("C0", FaultKind::Unsupported),
        ("50", FaultKind::InvalidEncoding),
    ] {
        let bytes = hex(&format!("01 45 01 FF {tag}"));
        let result = decode_value(&bytes, &mut context_with(tight));
        assert_eq!(fault(result), kind);
    }
}

// ---------------------------------------------------------------------------
// Stages

#[test]
fn stages_have_the_bytes_costs_and_depths_of_the_specification() {
    let source = format!("45 02 FF {ONE} {TWO}");
    let cursor = |at| valued(after(at, &elements(&ints(&[1, 2]))));
    assert_needs(&cursor(0), &format!("01 49 01 FF 00 {source} FF"), 5, 44, 3);
    assert_needs(
        &cursor(1),
        &format!("01 49 01 FF 00 {source} 01 FF"),
        5,
        44,
        3,
    );
    assert_needs(
        &cursor(2),
        &format!("01 49 01 FF 00 {source} 02 FF"),
        5,
        43,
        3,
    );
    assert_needs(
        &valued(elements(&list(&[]))),
        "01 49 01 FF 00 45 FF FF",
        3,
        32,
        2,
    );

    let bytes = "01 49 01 FF 01 00 FF 00 02 FF 00 01 FF";
    assert_needs(&valued(range(0, 2, 1)), bytes, 5, 40, 1);
    let bytes = "01 49 01 FF 01 01 05 FF 00 05 FF 00 04 FF";
    assert_needs(&valued(range(-5, 5, 4)), bytes, 5, 46, 1);
    let bytes = "01 49 01 FF 01 00 05 FF 01 05 FF 01 04 FF";
    assert_needs(&valued(range(5, -5, -4)), bytes, 5, 46, 1);
    let bytes = "01 49 01 FF 01 00 02 FF 00 02 FF 00 01 FF";
    assert_needs(&valued(range(2, 2, 1)), bytes, 5, 41, 1);
    let bytes = "01 49 01 FF 01 00 07 FF 00 05 FF 00 01 FF";
    assert_needs(&valued(range(7, 5, 1)), bytes, 5, 43, 1);
    let bytes = "01 49 01 FF 02 00 FF 00 01 FF";
    assert_needs(&valued(counter(0, 1)), bytes, 4, 33, 1);
    let bytes = format!("01 49 01 FF 07 {source}");
    assert_needs(&valued(repeat(&ints(&[1, 2]))), &bytes, 5, 43, 3);

    // A value waits in the state after the first step of a zip.
    let seven = "45 01 FF 17 00 07 FF 01 FF";
    let lists = zip(&elements(&ints(&[1])), &elements(&ints(&[7])));
    let row = |left: &str, right: &str, end: &str| {
        format!("01 49 03 FF 00 45 01 FF {ONE} {left} 00 {seven} {right} 03 FF 01 FF {end}")
    };
    let state = |steps| valued(after(steps, &lists));
    assert_needs(&state(0), &row("FF", "FF", "00"), 8, 87, 4);
    let waiting = format!("01 {ONE}");
    assert_needs(&state(1), &row("01 FF", "FF", &waiting), 9, 91, 4);
    assert_needs(&state(2), &row("01 FF", "01 FF", "00"), 8, 84, 4);
    assert_needs(&state(3), &row("01 FF", "01 FF", "00"), 8, 84, 4);

    let pairs = zip(&range(0, 3, 1), &counter(0, 1));
    let nested = zip(&pairs, &repeat(&text("a")));
    let bytes = "01 49 05 FF 01 00 FF 00 03 FF 00 01 FF 02 00 FF 00 01 FF \
        03 FF 01 FF 00 07 44 01 FF 61 03 02 FF 03 FF 00";
    assert_needs(&valued(nested), bytes, 12, 124, 3);
}

#[test]
fn enumerations_have_the_bytes_costs_and_depths_of_the_specification() {
    let (three, four, five) = (
        "17 00 03 FF 01 FF",
        "17 00 04 FF 01 FF",
        "17 00 05 FF 01 FF",
    );
    let kind = EnumerationKind::Product;
    let product = choices(kind, &[ints(&[1, 2]), ints(&[3, 4, 5])], 0);
    let sources = format!("45 02 FF {ONE} {TWO} 45 03 FF {three} {four} {five}");
    let state = |end: &str| format!("01 49 01 FF 04 00 02 FF {sources} FF {end}");
    assert_needs(&valued(product.clone()), &state("FF FF 00"), 9, 104, 3);
    assert_needs(
        &valued(after(4, &product)),
        &state("01 FF 01 FF 00"),
        9,
        104,
        3,
    );
    let done = after(6, &product);
    assert_needs(&valued(done), &state("01 FF 02 FF 01"), 9, 103, 3);

    let kind = EnumerationKind::Permutation;
    let permutation = choices(kind, &[ints(&[1, 2, 3])], 2);
    let source = format!("45 03 FF {ONE} {TWO} {three}");
    let bytes = format!("01 49 01 FF 04 01 01 FF {source} 02 FF FF 01 FF 00");
    assert_needs(&valued(permutation), &bytes, 6, 74, 3);
    let kind = EnumerationKind::Combination;
    let combination = after(5, &choices(kind, &[ints(&[1, 2, 3, 4, 5])], 2));
    let source = format!("45 05 FF {ONE} {TWO} {three} {four} {five}");
    let bytes = format!("01 49 01 FF 04 02 01 FF {source} 02 FF 01 FF 03 FF 00");
    assert_needs(&valued(combination), &bytes, 8, 88, 3);

    let empty = choices(EnumerationKind::Product, &[], 0);
    assert_needs(
        &valued(empty.clone()),
        "01 49 01 FF 04 00 FF FF 00",
        2,
        25,
        1,
    );
    let done = after(1, &empty);
    assert_needs(&valued(done), "01 49 01 FF 04 00 FF FF 01", 2, 24, 1);
}

#[test]
fn states_that_no_iterator_has_are_rejected_as_no_encoding() {
    let source = format!("45 02 FF {ONE} {TWO}");
    let three = format!("45 03 FF {YES} {YES} {YES}");
    let bodies = [
        // A cursor behind the end, a source that is no list, a step of zero.
        format!("49 01 FF 00 {source} 03 FF"),
        String::from("49 01 FF 00 46 FF FF"),
        String::from("49 01 FF 01 00 FF 00 02 FF 00 FF"),
        String::from("49 01 FF 02 00 FF 00 FF"),
        // A k that does not belong to its kind, no source and two sources.
        format!("49 01 FF 04 00 01 FF 45 01 FF {YES} 01 FF FF 00"),
        format!("49 01 FF 04 01 01 FF 45 01 FF {YES} FF 00"),
        String::from("49 01 FF 04 01 FF FF 00"),
        format!("49 01 FF 04 02 02 FF {three} {three} 01 FF FF 00"),
        format!("49 01 FF 04 01 02 FF {three} {three} 01 FF FF 00"),
        format!("49 01 FF 04 00 02 FF {three} {three} 01 FF FF FF 00"),
        format!("49 01 FF 04 02 01 FF {three} FF 00"),
        format!("49 01 FF 04 02 01 FF {source} 03 FF FF 01 FF 02 FF 00"),
        // Positions behind the source, repeated, and not ascending.
        format!("49 01 FF 04 00 01 FF {source} FF 02 FF 00"),
        format!("49 01 FF 04 00 01 FF {source} FF 03 FF 00"),
        format!("49 01 FF 04 01 01 FF {three} 02 FF 01 FF 01 FF 00"),
        format!("49 01 FF 04 02 01 FF {three} 02 FF 01 FF FF 00"),
        format!("49 01 FF 04 02 01 FF {three} 02 FF 01 FF 01 FF 00"),
        format!("49 01 FF 04 01 01 FF {three} 03 FF FF 01 FF FF 00"),
        format!("49 01 FF 04 02 01 FF {three} 03 FF FF 02 FF 01 FF 00"),
        // An empty factor, done before the last positions, a third flag.
        format!("49 01 FF 04 00 02 FF {source} 45 FF FF FF FF 00"),
        format!("49 01 FF 04 00 01 FF {source} FF FF 01"),
        format!("49 01 FF 04 01 01 FF {three} 02 FF 02 FF FF 01"),
        format!("49 01 FF 04 02 01 FF {three} 02 FF FF 02 FF 01"),
        format!("49 01 FF 04 00 01 FF {source} FF 01 FF 02"),
        format!("49 01 FF 04 03 01 FF {source} FF FF 00"),
        format!("49 01 FF 04 C0 01 FF {source} FF FF 00"),
        // A function without a stage below it, an unassigned stage, and a reserved tag
        // there.
        format!("49 01 FF 05 FF {ID}"),
        format!("49 01 FF 06 FF {ID}"),
        String::from("49 01 FF 08 00 FF 00 01 FF"),
        String::from("49 01 FF C0 00 FF 00 01 FF"),
    ];
    for body in bodies {
        assert_invalid(&body);
    }
    // The last positions may be done.
    for body in [
        format!("49 01 FF 04 01 01 FF {three} 02 FF 02 FF 01 FF 01"),
        format!("49 01 FF 04 02 01 FF {three} 02 FF 01 FF 02 FF 01"),
    ] {
        let value = decoded(&hex(&format!("01 {body}")));
        let left = left(value.as_iterator().unwrap());
        assert_eq!(left, Some(Integer::from(0_u64)));
    }
}

#[test]
fn a_stage_table_is_the_post_order_of_one_tree() {
    let leaf = "02 00 FF 00 01 FF";
    let table = |rows: u8, end: &str| {
        let leaves = vec![leaf; rows as usize].join(" ");
        let count = rows + u8::from(!end.is_empty());
        format!("49 {count:02X} FF {leaves} {end}")
    };
    decoded(&hex(&format!("01 {}", table(2, "03 FF 01 FF 00"))));
    for (rows, end) in [
        (2, "03 01 FF FF 00"),
        (1, "03 FF FF 00"),
        (2, "03 01 FF 01 FF 00"),
        (3, "03 FF 01 FF 00"),
        (3, "03 FF 02 FF 00"),
        (2, "03 03 FF 01 FF 00"),
        (2, "03 FF 01 FF 02"),
        (2, ""),
    ] {
        assert_invalid(&table(rows, end));
    }
    assert_invalid("49 FF");
    // A child beyond the rows before the zip fails where it is read, and every
    // other wrong one after the value that waits, which has 11 nodes here.
    let waiting = format!("01 45 0A FF {}", [YES; 10].join(" "));
    let read = |children: &str| {
        let bytes = hex(&format!(
            "01 {}",
            table(2, &format!("03 {children} {waiting}"))
        ));
        decode_value(&bytes, &mut context_with(Limits::new().with_max_nodes(14)))
    };
    for children in ["03 FF 01 FF", "FF 03 FF"] {
        assert_eq!(fault(read(children)), FaultKind::InvalidEncoding);
    }
    for children in ["FF 01 FF", "01 FF FF", "02 FF 01 FF", "FF 02 FF"] {
        assert_eq!(exceeded_field(read(children)), LimitField::Nodes);
    }
    // The value that waits is not compared with its side, here an empty list.
    let row = format!("00 45 FF FF 00 45 FF FF 03 FF 01 FF 01 {YES}");
    decoded(&hex(&format!("01 49 03 FF {row}")));
}

/// The body of the function `fn id(x) = x`, which a stage holds without its tag.
const ID: &str = "02 FF 69 64 00 01 FF 01 FF 78 03 01 FF 78 FF";

#[test]
fn a_stage_holds_its_function_without_a_tag() {
    let id = function("fn id(x) = x", &[]);
    assert_eq!(encoded(&id), hex(&format!("01 4A {ID}")));
    // The function costs (3, 12) and has two levels.
    let bytes = format!("01 49 02 FF 01 00 FF 00 02 FF 00 01 FF 05 FF {ID}");
    assert_needs(&valued(mapped(&range(0, 2, 1), &id)), &bytes, 9, 69, 3);
    let bytes = format!("01 49 02 FF 02 00 FF 00 01 FF 06 FF {ID}");
    assert_needs(&valued(filtered(&counter(0, 1), &id)), &bytes, 8, 61, 3);

    // The captured values stand behind the body, and further rows behind them.
    let add = function("fn a(x) = k", &[("k", &ints(&[1, 2]))]);
    let inner = mapped(&repeat(&truth(true)), &add);
    let outer = zip(&filtered(&inner, &id), &counter(0, 1));
    let bytes = format!(
        "01 49 05 FF 07 {YES} \
         05 FF 01 FF 61 00 01 FF 01 FF 78 03 01 FF 6B 01 FF 01 FF 6B 45 02 FF {ONE} {TWO} \
         06 01 FF {ID} 02 00 FF 00 01 FF 03 02 FF 03 FF 00"
    );
    // The list costs (3, 19) and the function around it (3, 12).
    assert_needs(&valued(outer), &bytes, 18, 141, 6);

    // A function of any number of parameters can stand there, and is read back.
    let none = function("fn f() := { 1 }", &[]);
    let value = valued(mapped(&counter(0, 1), &none));
    assert_same(&decoded(&encoded(&value)), &value);
}

#[test]
fn a_stage_with_a_function_stands_on_the_row_before_it() {
    let leaf = "02 00 FF 00 01 FF";
    for tag in ["05", "06"] {
        let read = |source: &str, function: &str, limits: Limits| {
            let bytes = format!("01 49 03 FF {leaf} {leaf} {tag} {source} {function}");
            decode_value(&hex(&bytes), &mut context_with(limits))
        };
        // The row names the last one, and then the first one is left over.
        assert_eq!(
            fault(read("01 FF", ID, Limits::new())),
            FaultKind::InvalidEncoding
        );
        let whole = format!("49 03 FF {leaf} 05 FF {ID} {tag} 01 FF {ID}");
        decoded(&hex(&format!("01 {whole}")));
        for source in ["FF", "02 FF", "03 FF"] {
            assert_invalid(&format!("49 03 FF {leaf} 05 FF {ID} {tag} {source} {ID}"));
        }
        // A row that does not exist fails where it is read, and every other wrong one
        // after the function.
        // The table, both counts and the function have ten nodes.
        let tight = Limits::new().with_max_nodes(9);
        assert_eq!(fault(read("03 FF", ID, tight)), FaultKind::InvalidEncoding);
        for source in ["FF", "02 FF"] {
            assert_eq!(exceeded_field(read(source, ID, tight)), LimitField::Nodes);
        }
        // What stands there is the body of a function.
        for function in ["4A", "", "FF", "01 FF 66 02 FF 00 01 FF 01 FF FF"] {
            assert_invalid(&format!("49 02 FF {leaf} {tag} FF {function}"));
        }
        assert_invalid(&format!("49 02 FF {leaf} {tag} FF 4A {ID}"));
    }
}

#[test]
fn the_second_source_of_an_enumeration_is_a_list_or_fails_at_its_tag() {
    let bytes = |tag: &str| {
        let first = format!("45 01 FF {YES}");
        hex(&format!(
            "01 49 01 FF 04 00 02 FF {first} {tag} 01 FF {YES} FF FF FF 00"
        ))
    };
    let baseline = decoded(&bytes("45"));
    assert_eq!(baseline.storage(), Storage::new(6, 75));
    assert_eq!(encoded(&baseline), bytes("45"));
    let tight = Limits::new().with_max_nodes(3);
    let result = decode_value(&bytes("45"), &mut context_with(tight));
    assert_eq!(exceeded_field(result), LimitField::Nodes);
    for limits in [Limits::new(), tight] {
        let read = |tag: &str| fault(decode_value(&bytes(tag), &mut context_with(limits)));
        assert_eq!(read("46"), FaultKind::InvalidEncoding);
        assert_eq!(read("17"), FaultKind::InvalidEncoding);
        assert_eq!(read("C0"), FaultKind::Unsupported);
    }
}

// ---------------------------------------------------------------------------
// Going on after decoding

/// Checks each state of `iterator` up to its end, at most `steps` of them: it
/// comes back with the same stages, the same number of elements left and the
/// same further steps.
fn check_every_state(iterator: &IteratorValue, steps: usize) {
    let mut state = iterator.clone();
    for _ in 0..steps {
        let copy = resumed(&state);
        assert_same(&valued(copy.clone()), &valued(state.clone()));
        assert_eq!(copy.forecast(), state.forecast());
        assert_eq!(
            valued(copy.clone()).storage(),
            valued(state.clone()).storage()
        );
        let ((given, next), (expected, reached)) = (step(&copy), step(&state));
        match (&given, &expected) {
            (IteratorStep::Yield(value), IteratorStep::Yield(other)) => assert_same(value, other),
            (IteratorStep::Skip, IteratorStep::Skip) => {}
            (IteratorStep::Done, IteratorStep::Done) => return,
            other => panic!("{other:?}"),
        }
        assert_same(&valued(next), &valued(reached.clone()));
        state = reached;
    }
}

#[test]
fn decoded_iterators_go_on_like_the_encoded_ones() {
    let sources = [ints(&[1, 2]), list(&[text("a"), truth(true), int(3)])];
    let letters = elements(&sources[1]);
    let pair = function("fn pair(x) := { [x, k] }", &[("k", &sources[0])]);
    let big = function(
        "fn big(x) := { if x > m then { true } else { false } }",
        &[("m", &int(1))],
    );
    let finite = [
        letters.clone(),
        range(-5, 5, 4),
        range(5, -5, -4),
        range(7, 5, 1),
        choices(EnumerationKind::Product, &sources, 0),
        choices(EnumerationKind::Permutation, &[ints(&[1, 2, 3])], 2),
        choices(EnumerationKind::Combination, &[ints(&[1, 2, 3, 4])], 2),
        zip(&letters, &counter(0, 2)),
        zip(&repeat(&sources[0]), &letters),
        zip(&range(0, 3, 1), &range(0, 1, 1)),
        zip(&zip(&letters, &range(0, 9, 2)), &elements(&sources[0])),
        mapped(&letters, &pair),
        filtered(&range(0, 5, 1), &big),
        zip(&filtered(&range(0, 5, 1), &big), &mapped(&letters, &pair)),
        mapped(&filtered(&range(0, 4, 1), &big), &pair),
    ];
    for iterator in finite {
        check_every_state(&iterator, 64);
    }
    for endless in [
        counter(7, -3),
        repeat(&sources[1]),
        zip(&counter(0, 1), &counter(9, 9)),
        filtered(
            &mapped(&counter(0, 1), &function("fn f(x) = x - 2", &[])),
            &big,
        ),
    ] {
        check_every_state(&endless, 9);
    }
}

#[test]
fn integers_that_a_range_and_a_count_give_round_trip_as_terms_in_a_list_and_in_a_zip() {
    // Each integer with the digits of its magnitude and the storage bytes of the
    // pairs below on a range and on a count. The digits of $2^{64} = (255 + 1)^8$
    // are binomial coefficients, and so are those of $2^{128}$ with carries.
    let power = |bits| Integer::from(1_u64).shl_bits(bits);
    let wide_digits = "01 08 1C 38 46 38 1C 08 01 FF";
    let wider_digits = "01 10 78 32 25 28 78 FB A4 0F 94 40 34 39 7A 10 01 FF";
    for (integer, digits, in_range, in_count) in [
        (Integer::from(0_i64), "FF", 86, 80),
        (1_i64.into(), "01 FF", 85, 80),
        ((-1_i64).into(), "01 FF", 85, 80),
        (254_i64.into(), "FE FF", 99, 94),
        (255_i64.into(), "00 01 FF", 99, 94),
        ((-300_i64).into(), "2D 01 FF", 101, 96),
        (power(64), wide_digits, 213, 208),
        (power(128).negated(), wider_digits, 341, 336),
    ] {
        let signed = |negative: bool| format!("{:02X} {digits}", u8::from(negative));
        let node = format!("17 {} 01 FF", signed(integer.is_negative()));
        let term = format!("00 {:02X} FF {node}", hex(&node).len());
        // Both sources give 2n and then n, in steps of -n, and stand at 0; for 0
        // they give 1 and 0 and stand at -1.
        let (stride, reached, step_bytes) = if integer.is_zero() {
            (Integer::from(1_i64), "01 01 FF", String::from("01 01 FF"))
        } else {
            (integer.clone(), "00 FF", signed(!integer.is_negative()))
        };
        let start = integer.add(&stride, &mut wide()).unwrap();
        let end = integer.subtract(&stride, &mut wide()).unwrap();
        let back = stride.negated();
        let bounded = IteratorValue::range(start.clone(), end, back.clone(), &mut wide());
        let endless = IteratorValue::counter(start, back, &mut wide());
        let range_row = format!("01 {reached} {reached} {step_bytes}");
        let count_row = format!("02 {reached} {step_bytes}");
        for (source, row, nodes, storage) in [
            (bounded.unwrap(), range_row, 10, in_range),
            (endless.unwrap(), count_row, 9, in_count),
        ] {
            let (IteratorStep::Yield(given), _) = step(&after(1, &source)) else {
                panic!("the second step gives the integer");
            };
            let bytes = format!("01 45 01 FF {term}");
            assert_needs(&list(&[given]), &bytes, 2, integer.bits() + 12, 2);
            // After three steps the integer waits for the other side.
            let pairs = zip(&source, &counter(0, 1));
            let bytes = format!("01 49 03 FF {row} 02 00 01 FF 00 01 FF 03 FF 01 FF 01 {term}");
            assert_needs(&valued(after(3, &pairs)), &bytes, nodes, storage, 2);
            check_every_state(&pairs, 6);
        }
    }
}

/// All states of the enumeration from its first positions on, each decoded: the
/// number of the choices left is that of all of them without those before it.
fn check_enumeration(kind: EnumerationKind, sources: &[Value], k: usize) {
    let mut state = choices(kind, sources, k);
    let total = left(&state).unwrap().magnitude_u64().unwrap();
    for index in 0..=total {
        let copy = resumed(&state);
        assert_eq!(
            left(&copy),
            Some(Integer::from(total - index)),
            "{kind:?} {k}"
        );
        assert_same(&valued(copy.clone()), &valued(state.clone()));
        let (outcome, next) = step(&copy);
        let is_done = matches!(outcome, IteratorStep::Done);
        assert_eq!(is_done, index == total);
        state = next;
    }
}

#[test]
fn the_choices_left_of_every_small_enumeration_agree_with_the_count_and_the_steps() {
    let source = |length: usize| list(&vec![truth(true); length]);
    let lengths = 1..=4;
    for a in lengths.clone() {
        check_enumeration(EnumerationKind::Product, &[source(a)], 0);
        for b in lengths.clone() {
            check_enumeration(EnumerationKind::Product, &[source(a), source(b)], 0);
            for c in lengths.clone() {
                let sources = [source(a), source(b), source(c)];
                check_enumeration(EnumerationKind::Product, &sources, 0);
            }
        }
    }
    for n in 1..=6 {
        for k in 1..=n {
            // The arrangements of six positions are 720 at most.
            check_enumeration(EnumerationKind::Permutation, &[source(n)], k);
            check_enumeration(EnumerationKind::Combination, &[source(n)], k);
        }
    }
}

#[test]
fn the_choices_left_are_exact_beyond_a_machine_word() {
    let source = |length: usize| list(&vec![truth(true); length]);
    let large = [
        choices(EnumerationKind::Product, &vec![source(9); 25], 0),
        choices(EnumerationKind::Permutation, &[source(70)], 65),
        choices(EnumerationKind::Combination, &[source(200)], 90),
    ];
    for iterator in large {
        assert!(left(&iterator).unwrap().bits() > 64);
        for steps in [0, 1, 40] {
            let state = after(steps, &iterator);
            assert_eq!(left(&resumed(&state)), left(&state));
        }
    }
    // Far from the first choice: the next one leaves exactly one fewer.
    let count = |kind, lengths: &[usize], positions: &[usize]| {
        remaining_choices(kind, lengths, positions, &mut wide()).unwrap()
    };
    let mut at: Vec<usize> = (0..40).map(|index| index * 7).collect();
    let before = count(EnumerationKind::Combination, &[300], &at);
    at[39] += 1;
    let next = count(EnumerationKind::Combination, &[300], &at);
    assert!(before.bits() > 64);
    assert_eq!(next.increment(), before);
    let mut at: Vec<usize> = (0..70).rev().collect();
    at.swap(0, 69);
    at.truncate(65);
    let before = count(EnumerationKind::Permutation, &[70], &at);
    assert!(before.bits() > 64);
    // The last position moves from 5 to 69, the only larger one that is free.
    assert_eq!(at[64], 5);
    at[64] = 69;
    let next = count(EnumerationKind::Permutation, &[70], &at);
    assert_eq!(next.increment(), before);
}

#[test]
fn an_enumeration_over_both_storage_limits_reports_the_nodes_first() {
    let source = list(&vec![truth(true); 9]);
    let value = valued(choices(EnumerationKind::Product, &vec![source; 25], 0));
    let bytes = encoded(&value);
    let cost = value.storage();
    let read = |nodes, storage| {
        let limits = Limits::new()
            .with_max_nodes(nodes)
            .with_max_storage_bytes(storage);
        let context = &mut context_with(limits);
        (
            exceeded_field(decode_value(&bytes, context)),
            context.work_used(),
        )
    };
    let (field, work) = read(cost.nodes - 1, cost.bytes - 1);
    assert_eq!(field, LimitField::Nodes);
    let (field, least) = read(cost.nodes, 25 * 17 + 8);
    assert_eq!(field, LimitField::StorageBytes);
    // Neither of them has paid for the number of the elements.
    assert_eq!(work, least);
    let (field, counted) = read(cost.nodes, cost.bytes - 1);
    assert_eq!(field, LimitField::StorageBytes);
    assert!(counted > work);
}

#[test]
fn the_choices_left_of_a_wide_combination_take_little_work() {
    let context = &mut default_context();
    let kind = EnumerationKind::Combination;
    let left = remaining_choices(kind, &[8000], &[0, 7998], context).unwrap();
    // Those that keep 0 are two, and the others choose from 7,999 positions.
    assert_eq!(left, Integer::from(2 + 7999_u64 * 7998 / 2));
    assert!(context.work_used() <= 1000, "{}", context.work_used());

    let numbers: Vec<Value> = (0..8000).map(|_| int(1)).collect();
    let source = format!("{ONE} ").repeat(8000);
    let state = "02 FF FF 5D 1F FF 00";
    let bytes = hex(&format!(
        "01 49 01 FF 04 02 01 FF 45 5F 1F FF {source} {state}"
    ));
    let value = decode_value(&bytes, &mut default_context()).unwrap();
    assert_eq!(encode_value(&value, &mut default_context()).unwrap(), bytes);
    assert_same(
        &valued(choices(kind, &[list(&numbers)], 2)),
        &valued(resumed(&choices(kind, &[list(&numbers)], 2))),
    );
}

// ---------------------------------------------------------------------------
// What the library cannot hold, and the order of the checks

/// The body of a list with these elements.
fn list_body(elements: &[&str]) -> Vec<u8> {
    hex(&format!(
        "01 45 {:02X} FF {}",
        elements.len(),
        elements.join(" ")
    ))
}

#[test]
fn an_atom_that_the_library_cannot_hold_is_rejected_after_everything_else() {
    // A reserved name, of a symbol and in a scope; a payload with an unknown
    // shape; one that ends early; a query whose evidence establishes another
    // truth value; an algebraic number of a reducible polynomial.
    let held_by_no_value = [
        "1B 02 FF 70 69",
        "4F 01 FF 02 FF 70 69 0A",
        "00 01 FF FF",
        "00 03 FF 17 00 01",
        "0A 10 20 02 FF 00 FF",
        "10 02 FF 01 FF FF 01 01 FF 01 FF FF",
    ];
    let wide_integer = "17 00 01 01 02 FF 01 FF";
    let limits = Limits::new().with_max_integer_bits(16);
    for atom in held_by_no_value {
        let read = |elements: &[&str], limits| {
            decode_value(&list_body(elements), &mut context_with(limits))
        };
        assert_eq!(
            fault(read(&[atom], limits)),
            FaultKind::InvalidEncoding,
            "{atom}"
        );
        assert_eq!(
            fault(read(&[atom, YES], limits)),
            FaultKind::InvalidEncoding
        );
        let over = read(&[atom, wide_integer], limits);
        assert_eq!(exceeded_field(over), LimitField::IntegerBits, "{atom}");
        let reserved = read(&[atom, "C0"], limits);
        assert_eq!(fault(reserved), FaultKind::Unsupported, "{atom}");
        // What follows is charged beside it.
        let few = Limits::new().with_max_nodes(3);
        let over = read(&[atom, "45 02 FF 23 11 23 11"], few);
        assert_eq!(exceeded_field(over), LimitField::Nodes, "{atom}");
        // It can also be the source of nothing: a stage holds it.
        let bytes = hex(&format!("01 49 01 FF 07 {atom}"));
        assert_rejected(&bytes, FaultKind::InvalidEncoding);
        let bytes = hex(&format!("01 49 01 FF 07 45 02 FF {atom} C0"));
        assert_rejected(&bytes, FaultKind::Unsupported);
    }
    // What stands before the payload ends the reading, and so does a field of a
    // kind without a length, such as the mask of a scope.
    for atom in [
        "23 13",
        "17 00 02 FF 02 FF",
        "00 09 FF 17",
        "0A 13 20 01 FF 00",
        "4F 01 FF 01 FF 78 3F",
    ] {
        let result = decode_value(&list_body(&[atom, "C0"]), &mut default_context());
        assert_eq!(fault(result), FaultKind::InvalidEncoding, "{atom}");
        let bytes = hex(&format!("01 49 01 FF 07 45 02 FF {atom} C0"));
        assert_rejected(&bytes, FaultKind::InvalidEncoding);
    }
}

/// A payload of each kind of terms, functions and number fields that has a length.
/// Each can be read to its end, and no value has it.
const HELD_BY_NO_VALUE: [&str; 15] = [
    "00 05 FF 1B 02 FF 70 69",
    "01 0E FF 18 00 1C 03 FF 73 69 6E 01 FF 1B 01 FF 78",
    "02 14 FF 1B 01 FF 78 1B 01 FF 78 20 00 02 FF 01 FF 01 FF 1B 01 FF 78",
    "06 07 FF 1B 01 FF 78 22 00 FF",
    "0A 12 23 04 FF 01 22 00 FF",
    "0F 14 FF 01 FF 78 02 FF 1B 01 FF 78 22 01 FF 17 00 FF 01 FF 00 22 00",
    "15 0B FF 02 FF 01 FF FF 01 01 FF 01 FF 00",
    "16 0C FF 02 FF 01 FF FF 01 01 FF 01 FF 00 FF",
    "1C 0C FF 03 FF 73 69 6E 01 FF 17 00 FF 01 FF",
    "1D 0A FF 22 01 1B 01 FF 78 1B 01 FF 79",
    "1E 0B FF 00 02 FF 70 69 01 FF 1B 01 FF 78",
    "1F 07 FF 00 01 FF 1B 01 FF 78",
    "20 0B FF 00 01 FF 01 FF 01 FF 1B 01 FF 78",
    "21 0F FF 00 FF 01 FF 01 FF 00 01 FF 01 FF 1B 01 FF 78",
    "22 03 FF 05 22 01",
];

#[test]
fn a_payload_of_every_kind_with_a_length_is_rejected_after_what_follows_it() {
    // The rejected examples of the other kinds, without their version byte.
    let examples = rejected_examples().into_iter();
    let answers = examples.filter(|(_, _, exceeded)| exceeded.is_none());
    let answers = answers.map(|(bytes, _, _)| &bytes[3..]);
    let mut tags = [false; 256];
    for atom in HELD_BY_NO_VALUE.into_iter().chain(answers) {
        tags[usize::from(hex(atom)[0])] = true;
        let read = |next: &[&str]| {
            let elements = [&[atom][..], next].concat();
            decode_value(&list_body(&elements), &mut default_context())
        };
        assert_eq!(fault(read(&[])), FaultKind::InvalidEncoding, "{atom}");
        assert_eq!(fault(read(&[YES])), FaultKind::InvalidEncoding, "{atom}");
        assert_eq!(fault(read(&["C0"])), FaultKind::Unsupported, "{atom}");
        let over = read(&["45 FE FE FE FE FF"]);
        assert_eq!(exceeded_field(over), LimitField::Nodes, "{atom}");
    }
    for tag in 0..=u8::MAX {
        let kind = atom_kind(tag);
        let has_length = matches!(kind, Ok(AtomKind::Structured(_) | AtomKind::Answer(_)));
        assert_eq!(tags[usize::from(tag)], has_length, "{tag:02X}");
    }
}

#[test]
fn every_kind_of_atom_has_its_cost_and_its_depth_inside_a_list_and_a_stage() {
    let yes = truth(true);
    let atoms = KINDS.iter().map(|kind| built(kind, false));
    // The path of the stream has one label, which the depth of the list lets in.
    for atom in atoms.chain([number(-7, 2), binary64(0), stream(300, &[7])]) {
        let depth = depth_of(&atom) + 1;
        let [encoder_computes, decoder_computes] = computes(&atom);
        for value in [list(&[yes.clone(), atom.clone()]), valued(repeat(&atom))] {
            let (bytes, cost) = (encoded(&value), value.storage());
            let copy = decoded(&bytes);
            assert_same(&copy, &value);
            assert_eq!(copy.storage(), cost, "{atom:?}");
            let run = |encodes: bool, limits: Limits| {
                let context = &mut context_with(limits);
                if encodes {
                    encode_value(&value, context).map(drop)
                } else {
                    decode_value(&bytes, context).map(drop)
                }
            };
            for (encodes, needs_more) in [(true, encoder_computes), (false, decoder_computes)] {
                let mut exact = Limits::new().with_max_depth(depth);
                if !needs_more {
                    exact = exact
                        .with_max_nodes(cost.nodes)
                        .with_max_storage_bytes(cost.bytes);
                }
                run(encodes, exact).unwrap();
                for (field, amount) in [
                    (LimitField::Nodes, cost.nodes),
                    (LimitField::StorageBytes, cost.bytes),
                    (LimitField::Depth, depth),
                ] {
                    let result = run(encodes, with_limit(exact, field, amount - 1));
                    assert_eq!(exceeded_field(result), field, "{encodes}: {atom:?}");
                }
            }
        }
    }
}

#[test]
fn the_fields_of_an_atom_are_compared_with_the_storage_that_the_values_before_it_leave() {
    // Each atom has an integer of 101 bits behind its second node, or behind the
    // count of two terms.
    let wide = "00 10 C0 24 D1 1C D0 2B EB 40 EC 31 C4 10 FF 01 FF";
    let atoms = [
        format!("00 22 FF 1C 03 FF 73 69 6E 01 FF 1C 03 FF 73 69 6E 01 FF 17 {wide}"),
        format!("03 20 FF 01 FF 78 00 01 FF 01 FF 01 FF 01 FF 02 FF FF {wide}"),
        format!("10 02 FF 02 FF FF {wide}"),
        format!("11 02 FF 02 FF FF {wide}"),
        format!("14 30 1C FF 01 FF 78 01 FF 02 01 FF 01 FF FF {wide}"),
        format!("4E 00 01 FF 78 02 FF FF {wide}"),
    ];
    let limits = Limits::new().with_max_integer_bits(64).with_max_nodes(22);
    for atom in &atoms {
        let alone = decode_value(&hex(&format!("01 {atom}")), &mut context_with(limits));
        assert_eq!(exceeded_field(alone), LimitField::IntegerBits, "{atom}");
        // The list and the 20 values before the atom leave it one node.
        let mut elements = vec![YES; 20];
        elements.push(atom);
        let inside = decode_value(&list_body(&elements), &mut context_with(limits));
        assert_eq!(exceeded_field(inside), LimitField::Nodes, "{atom}");
    }
}

/// Checks a scope at `place`, inside a value of which one node and `held` bytes
/// come before it: its count and its cost are compared together with them, the
/// cost only when all entries have been read.
fn check_scope_at(place: &str, held: u64) {
    let limits = Limits::new();
    let read = |scope: &str, limits| {
        let bytes = hex(&format!("01 {place} {scope}"));
        decode_value(&bytes, &mut context_with(limits))
    };
    for (scope, limits, field) in [
        (WRONG_MASK, limits.with_max_nodes(2), LimitField::Nodes),
        (TWO_ENTRIES, limits.with_max_nodes(3), LimitField::Nodes),
        (
            TWO_ENTRIES,
            limits.with_max_storage_bytes(held + 11),
            LimitField::StorageBytes,
        ),
    ] {
        assert_eq!(exceeded_field(read(scope, limits)), field, "{place}");
    }
    for limits in [
        limits.with_max_nodes(3),
        limits.with_max_storage_bytes(held + 11),
    ] {
        let rejected = fault(read(WRONG_MASK, limits));
        assert_eq!(rejected, FaultKind::InvalidEncoding, "{place}");
    }
    let value = read(TWO_ENTRIES, limits).unwrap();
    assert_eq!(encoded(&value), hex(&format!("01 {place} {TWO_ENTRIES}")));
}

#[test]
fn a_scope_in_a_container_is_compared_with_what_stands_around_it() {
    for (place, held) in [
        ("45 01 FF", 8),
        ("47 01 FF 01 FF 61", 9),
        ("48 01 FF 02 01 FF 61", 9),
    ] {
        check_scope_at(place, held);
        // Nothing else of these values costs anything.
        let exact = Limits::new()
            .with_max_nodes(4)
            .with_max_storage_bytes(held + 12);
        let value = read_under(exact, &format!("{place} {TWO_ENTRIES}")).unwrap();
        assert_eq!(value.storage(), Storage::new(4, held + 12), "{place}");
    }
    // By itself the scope fits three nodes, and with two its mask is judged.
    let read = |body: &str, nodes| read_under(Limits::new().with_max_nodes(nodes), body);
    assert!(read(TWO_ENTRIES, 3).is_ok());
    assert_eq!(fault(read(WRONG_MASK, 2)), FaultKind::InvalidEncoding);
    // The list and the 20 values before the scope leave its count one node.
    let elements = format!("45 15 FF {} {WRONG_MASK}", [YES; 20].join(" "));
    assert_eq!(exceeded_field(read(&elements, 22)), LimitField::Nodes);
    assert_eq!(fault(read(&elements, 23)), FaultKind::InvalidEncoding);
    assert_eq!(fault(read(WRONG_MASK, 22)), FaultKind::InvalidEncoding);
}

#[test]
fn a_scope_in_a_stage_is_compared_with_what_stands_around_it() {
    check_scope_at("49 01 FF 07", 8);
}

#[test]
fn decoding_reports_the_first_limit_that_a_part_exceeds() {
    let limits = Limits::new().with_max_depth(1);
    let eight = limits.with_max_storage_bytes(8);
    for (bytes, limits, field) in [
        // A container compares its depth before its cost, and an atom its cost
        // before the levels around it.
        ("01 45 01 FF 45 FF", eight, LimitField::Depth),
        (
            "01 45 01 FF 17 00 01 FF 01 FF",
            eight,
            LimitField::StorageBytes,
        ),
        // The two counts use 7 nodes, and their pairs are one level too deep.
        (
            "01 49 03 FF 02 00 FF 00 01 FF 02 00 FF 00 01 FF 03 FF 01 FF 00",
            limits.with_max_nodes(7),
            LimitField::Depth,
        ),
    ] {
        let result = decode_value(&hex(bytes), &mut context_with(limits));
        assert_eq!(exceeded_field(result), field, "{bytes}");
    }
}

/// Decodes `body`, which stands after the version byte, under `limits`.
fn read_under(limits: Limits, body: &str) -> Result<Value> {
    decode_value(&hex(&format!("01 {body}")), &mut context_with(limits))
}

/// Checks that each input exceeds `field` at its amount, and that with one more
/// the reading comes to what no encoding has at that place.
fn check_refusals(field: LimitField, rows: &[(&str, u64)]) {
    for &(body, amount) in rows {
        let read = |amount| read_under(with_limit(Limits::new(), field, amount), body);
        assert_eq!(exceeded_field(read(amount)), field, "{body}");
        let later = fault(read(amount + 1));
        assert_eq!(later, FaultKind::InvalidEncoding, "{body}");
    }
}

#[test]
fn decoding_compares_a_length_or_an_integer_before_it_reads_on() {
    // Strings without their bytes, and two digits where the smaller limit needs
    // only one, so that the wrong spelling is not judged.
    let rows = [
        ("44 15 FF", 20),
        ("47 01 FF 15 FF", 20),
        ("48 01 FF 02 15 FF", 20),
        ("44 05 00 FF", 254),
        ("44 05 00", 254),
        ("4F 01 FF 15 FF", 20),
        ("45 01 FF 4F 01 FF 15 FF", 20),
        ("49 01 FF 07 4F 01 FF 15 FF", 20),
    ];
    check_refusals(LimitField::InputBytes, &rows);
    let rows = [
        ("45 05 00 FF", 255),
        ("45 05 00", 255),
        ("4F 05 00 FF", 254),
        ("4F 05 00", 254),
        ("45 01 FF 4F 05 00 FF", 255),
        ("49 01 FF 07 4F 05 00 FF", 255),
    ];
    check_refusals(LimitField::Nodes, &rows);
    // The number 510, which has 9 bits, before a code that does not exist, and as
    // a key that is also out of order.
    let rows = [
        ("17 00 05 00 FF", 7),
        ("17 00 05 00", 7),
        ("49 01 FF 02 00 00 02 FF 02", 8),
        ("49 01 FF 01 00 00 02 FF 02", 8),
        ("49 01 FF 01 00 FF 00 00 02 FF 02", 8),
        ("49 02 FF 02 00 FF 00 00 02 FF 08", 8),
        ("48 01 FF 01 00 00 02 FF C4", 8),
        ("48 02 FF 02 FF 44 FF 01 00 00 02 FF", 8),
    ];
    check_refusals(LimitField::IntegerBits, &rows);
}

#[test]
fn decoding_charges_each_part_before_it_reads_on() {
    let rows = [
        ("44 FF 00", 7),
        ("45 02 FF 44 FF C4", 15),
        ("48 01 FF 00 00 C4", 8),
        ("48 02 FF 00 00 44 FF 03", 16),
        ("49 02 FF 07 44 FF 08", 31),
        ("49 01 FF 04 00 02 FF 45 FF 46", 15),
        ("49 01 FF 04 01 02 FF 45 FF 45 FF FF 00", 23),
        ("49 01 FF 04 02 02 FF 45 FF 45 FF FF 00", 23),
        ("45 02 FF 4F FF C4", 15),
        ("45 02 FF 4F 01 FF 02 FF 70 69 0A C4", 18),
        ("49 02 FF 07 4F FF 08", 31),
    ];
    check_refusals(LimitField::StorageBytes, &rows);
    // Whether the rows are one tree is checked before the tag behind them.
    let two = "49 02 FF 01 00 FF 00 02 FF 00 01 FF 01 00 FF 00 02 FF 00 01 FF";
    let inside = format!("45 02 FF {two} C0");
    let rows = [
        // The source of a stage before the state, and the state before the cost.
        ("49 01 FF 00 45 01 FF 23 11 02 FF", 2),
        ("49 01 FF 04 00 01 FF 45 01 FF 23 11 01 FF FF 00", 2),
        ("49 01 FF 04 01 01 FF 45 01 FF 23 11 FF 00", 2),
        (two, 8),
        (inside.as_str(), 9),
    ];
    check_refusals(LimitField::Nodes, &rows);
}

/// Checks inputs of the form `[before, wrong, right, after]`: the wrong field is
/// rejected, and with the right one the input exceeds `field` at `amount`.
fn check_wrong_fields(field: LimitField, amount: u64, rows: &[[&str; 4]]) {
    let limits = with_limit(Limits::new(), field, amount);
    for [before, wrong, right, after] in rows {
        let read = |part| read_under(limits, &format!("{before} {part} {after}"));
        let rejected = fault(read(wrong));
        assert_eq!(rejected, FaultKind::InvalidEncoding, "{before} {wrong}");
        assert_eq!(exceeded_field(read(right)), field, "{before} {right}");
    }
}

#[test]
fn a_wrong_field_is_rejected_before_its_cost_and_before_what_follows_it() {
    // A key is compared with the one before it, and then charged.
    let rows = [
        ["47 02 FF 01 FF 61 44 FF 01 FF", "5A", "62", "44 FF"],
        ["48 02 FF 02 01 FF 61 44 FF 02 01 FF", "5A", "62", "44 FF"],
        ["45 02 FF 44 FF 44 01 FF", "C3", "61", ""],
    ];
    check_wrong_fields(LimitField::StorageBytes, 17, &rows);
    // The last row counts four sources, and three nodes are left.
    let rows = [
        ["49 01 FF 01 00 FF 00 02 FF 00", "FF", "01 FF", ""],
        ["49 01 FF 04", "03", "00", "04 FF"],
    ];
    check_wrong_fields(LimitField::Nodes, 4, &rows);
    // The integer 510 follows.
    let (number, count) = ("17 00 00 02 FF 01 FF", "02 00 00 02 FF 00 01 FF");
    let rows = [
        ["45 02 FF 44 01 FF", "C3", "61", number],
        ["47 01 FF 01 FF", "31", "61", number],
        ["48 01 FF 02 01 FF", "C3", "61", number],
        ["49 02 FF 00 45 FF", "01 FF", "FF", count],
        ["49 01 FF 01", "01 FF", "00 FF", "00 00 02 FF 00 01 FF"],
        ["49 02 FF 01 00 FF 00 02 FF 00", "FF", "01 FF", count],
    ];
    check_wrong_fields(LimitField::IntegerBits, 8, &rows);
    // The rows that a zip names before its depth and its cost.
    let ranges = "49 03 FF 01 00 FF 00 02 FF 00 01 FF 01 00 FF 00 02 FF 00 01 FF 03";
    let rows = ["01 FF FF", "FF FF", "01 FF 01 FF"].map(|wrong| [ranges, wrong, "FF 01 FF", "00"]);
    check_wrong_fields(LimitField::Nodes, 9, &rows);
    check_wrong_fields(LimitField::Depth, 1, &rows);
}

#[test]
fn decoding_compares_the_tag_then_the_depth_then_the_nodes_and_then_the_bytes() {
    let tight = Limits::new().with_max_storage_bytes(7).with_max_nodes(0);
    for tag in ["45", "46", "47", "48", "49"] {
        let read = |limits| exceeded_field(read_under(limits, &format!("{tag} FF")));
        assert_eq!(read(tight.with_max_depth(0)), LimitField::Depth, "{tag}");
        assert_eq!(read(tight), LimitField::Nodes, "{tag}");
        assert_eq!(read(tight.with_max_nodes(1)), LimitField::StorageBytes);
        // The count may use up the nodes that are left.
        check_refusals(LimitField::Nodes, &[(&format!("{tag} 06 FF"), 6)]);
    }
    // A value with no level left for it, after `used` bytes.
    let waiting = "49 03 FF 02 00 FF 00 01 FF 02 00 FF 00 01 FF 03 FF 01 FF 01";
    let places = [("45 01 FF", 8), ("47 01 FF 01 FF 61", 9), (waiting, 58)];
    for (place, used) in places {
        let read = |bytes, value: &str| {
            let limits = Limits::new().with_max_depth(1);
            let limits = limits.with_max_storage_bytes(bytes);
            read_under(limits, &format!("{place} {value}"))
        };
        assert_eq!(fault(read(used + 7, "C0")), FaultKind::Unsupported);
        for (bytes, value, field) in [
            (used + 7, "45 FF", LimitField::Depth),
            (used + 7, "44 FF", LimitField::StorageBytes),
            // What stands around it is charged before, and an atom before its depth.
            (used - 1, "45 FF", LimitField::StorageBytes),
            (used + 5, "17 00 01 FF 01 FF", LimitField::Depth),
        ] {
            let result = read(bytes, value);
            assert_eq!(exceeded_field(result), field, "{place} {value}");
        }
    }
}

#[test]
fn an_algebraic_number_in_a_list_takes_a_frame_in_both_directions() {
    // Encoding a real number of the complex kind isolates the roots of $x^2 - 2$
    // to find its index among all of them.
    let value = list(&[value_of("complex-algebraic", root(&[(2, 1), (0, -2)], 1))]);
    let bytes = hex("01 45 01 FF 11 02 FF 01 FF FF 01 02 FF 01 FF 01 FF");
    let limits = |frames| Limits::new().with_max_frames(frames);
    let encode = |frames| encode_value(&value, &mut context_with(limits(frames)));
    assert_eq!(exceeded_field(encode(0)), LimitField::Frames);
    assert_eq!(encode(1).unwrap(), bytes);
    assert_same(&decoded(&bytes), &value);
    // Decoding factors the polynomial of a constant before it compares the depth.
    for (frames, field) in [(0, LimitField::Frames), (32, LimitField::Depth)] {
        let limits = limits(frames).with_max_depth(1);
        let result = read_under(limits, "45 01 FF 19 02 FF 01 FF FF 01 02 FF 01 FF 01 FF");
        assert_eq!(exceeded_field(result), field);
    }
}

#[test]
fn a_payload_whose_count_cannot_be_read_counts_as_the_least_such_number() {
    // An `and` whose count has some digits and then ends, or ends in a zero.
    let count = |digits: &[u8]| [&[CONDITION_SHAPE, 0x06], digits].concat();
    let cases = [
        (count(&[0x05]), 1),
        (count(&[0x05, 0x05]), 255),
        (count(&[0x05, 0x00, 0xFF]), 255),
        (count(&[0x05, 0x05, 0x05]), 255 * 255),
    ];
    for (payload, least) in cases {
        let mut bytes = vec![0x01, 0x45, 0x01, 0xFF, 0x00, payload.len() as u8, 0xFF];
        bytes.extend(&payload);
        let read = |nodes| {
            let limits = Limits::new().with_max_nodes(nodes);
            decode_value(&bytes, &mut context_with(limits))
        };
        // The list has one node of its own.
        assert_eq!(
            fault(read(1 + least)),
            FaultKind::InvalidEncoding,
            "{payload:?}"
        );
        assert_eq!(
            exceeded_field(read(least)),
            LimitField::Nodes,
            "{payload:?}"
        );
        // The same nodes are gone for what follows.
        bytes[2] = 0x02;
        bytes.extend(hex(YES));
        let read = |nodes| {
            let limits = Limits::new().with_max_nodes(nodes);
            decode_value(&bytes, &mut context_with(limits))
        };
        let expected = fault(read(2 + least));
        assert_eq!(expected, FaultKind::InvalidEncoding, "{payload:?}");
        assert_eq!(
            exceeded_field(read(1 + least)),
            LimitField::Nodes,
            "{payload:?}"
        );
    }
}

#[test]
fn an_encoding_reports_all_fields_and_then_the_depth_the_nodes_the_bytes_and_the_output() {
    let large = number(i64::MAX, 1);
    let value = list(&[large, text("a string")]);
    let read = |limits: Limits| exceeded_field(encode_value(&value, &mut context_with(limits)));
    let least = Limits::new().with_max_output_bytes(0);
    assert_eq!(read(least), LimitField::OutputBytes);
    let least = least.with_max_storage_bytes(20);
    assert_eq!(read(least), LimitField::StorageBytes);
    let least = least.with_max_nodes(2);
    assert_eq!(read(least), LimitField::Nodes);
    let least = least.with_max_depth(1);
    assert_eq!(read(least), LimitField::Depth);
    let least = least.with_max_input_bytes(7);
    assert_eq!(read(least), LimitField::InputBytes);
    let least = least.with_max_integer_bits(62);
    assert_eq!(read(least), LimitField::IntegerBits);

    // The fields of a key, of a stage and of a value that is behind it.
    let wide_key = map(&[(MapKey::Integer(i64::MAX.into()), text("a string"))]);
    let stage = valued(counter(i64::MAX, 1));
    let tight = Limits::new().with_max_integer_bits(62).with_max_depth(0);
    for value in [wide_key, stage] {
        let result = encode_value(&value, &mut context_with(tight));
        assert_eq!(exceeded_field(result), LimitField::IntegerBits);
    }
    let named = record(&[("a_name", truth(true))]);
    let tight = Limits::new().with_max_input_bytes(5).with_max_depth(0);
    let result = encode_value(&named, &mut context_with(tight));
    assert_eq!(exceeded_field(result), LimitField::InputBytes);
}

/// $2^{64}$ as a `number`, which has 65 bits.
const WIDE_NUMBER: &str = "17 00 01 08 1C 38 46 38 1C 08 01 FF 01 FF";

#[test]
fn encoding_and_decoding_report_different_limits_of_one_value() {
    // Encoding compares all fields first; decoding meets the second list, or the
    // count of the numbers, before any number.
    let lists = format!("01 45 01 FF 45 01 FF {WIDE_NUMBER}");
    let numbers = format!("01 45 0A FF {}", [WIDE_NUMBER; 10].join(" "));
    for (bytes, field, amount) in [
        (hex(&lists), LimitField::Depth, 1),
        (hex(&numbers), LimitField::Nodes, 3),
    ] {
        let value = decoded(&bytes);
        let both = |bits| {
            let limits = Limits::new().with_max_integer_bits(bits);
            let limits = with_limit(limits, field, amount);
            let encoding = encode_value(&value, &mut context_with(limits));
            let decoding = decode_value(&bytes, &mut context_with(limits));
            [exceeded_field(encoding), exceeded_field(decoding)]
        };
        assert_eq!(both(64), [LimitField::IntegerBits, field]);
        assert_eq!(both(65), [field, field]);
    }
}

#[test]
fn encoding_compares_the_fields_in_the_order_of_the_wire() {
    let first = |body: &str| {
        let value = decoded(&hex(&format!("01 {body}")));
        let tight = Limits::new().with_max_input_bytes(4);
        let context = &mut context_with(tight.with_max_integer_bits(64));
        exceeded_field(encode_value(&value, context))
    };
    let (long, text) = ("05 FF 61 62 63 64 65", "44 05 FF 61 62 63 64 65");
    for places in [
        "45 02 FF x y",
        "47 02 FF 01 FF 42 x 01 FF 61 y",
        "48 02 FF 00 01 x 01 00 01 FF y",
        "49 03 FF 07 x 07 y 03 FF 01 FF 00",
        "49 03 FF 07 x 02 00 FF 00 01 FF 03 FF 01 FF 01 y",
        "49 01 FF 04 00 02 FF 45 01 FF x 45 01 FF y FF FF FF 00",
    ] {
        let body = |x: &str, y: &str| places.replace('x', x).replace('y', y);
        assert_eq!(first(&body(text, WIDE_NUMBER)), LimitField::InputBytes);
        assert_eq!(first(&body(WIDE_NUMBER, text)), LimitField::IntegerBits);
    }
    // A name and a key stand before their value.
    for before in ["47 01 FF", "48 01 FF 02"] {
        let body = format!("{before} {long} {WIDE_NUMBER}");
        assert_eq!(first(&body), LimitField::InputBytes, "{before}");
    }
}

#[test]
fn a_value_inside_that_has_no_encoding_is_reported_where_it_stands() {
    let context = &mut wide();
    let extension = KindDescriptor::extension("test-extension", 0x60, false).unwrap();
    let registered = Value::from_atom(extension, Truth::True, context).unwrap();
    let number_kind = resolve_constructible_tag(0x17).unwrap();
    let foreign = Value::from_atom(number_kind, Truth::True, context).unwrap();
    let long = text("a string");
    let tight = Limits::new().with_max_input_bytes(1);
    let encode = |values: &[Value]| encode_value(&list(values), &mut context_with(tight));
    let both = [registered.clone(), foreign.clone()];
    assert_eq!(fault(encode(&both)), FaultKind::Unsupported);
    let both = [foreign.clone(), registered.clone()];
    assert_eq!(fault(encode(&both)), FaultKind::InvalidEncoding);
    assert_eq!(
        fault(encode(&[registered, long.clone()])),
        FaultKind::Unsupported
    );
    assert_eq!(
        exceeded_field(encode(&[long, foreign.clone()])),
        LimitField::InputBytes
    );
    let stage = valued(repeat(&foreign));
    let result = encode_value(&stage, &mut default_context());
    assert_eq!(fault(result), FaultKind::InvalidEncoding);
}

// ---------------------------------------------------------------------------
// Depth

/// `value` inside `levels` lists.
pub(super) fn in_lists(levels: usize, value: Value) -> Value {
    let mut value = value;
    for _ in 0..levels {
        value = list(&[value]);
    }
    value
}

#[test]
fn every_literal_that_the_default_depth_admits_is_encoded_and_read_back() {
    let cases = [(127, "1", Some(391)), (125, "x/y", None)];
    for (levels, leaf, length) in cases {
        let source = format!("{}{leaf}{}", "[".repeat(levels), "]".repeat(levels));
        let value = parse_literal(&source, &mut default_context()).unwrap();
        let bytes = encode_value(&value, &mut default_context()).unwrap();
        if let Some(length) = length {
            assert_eq!(bytes.len(), length);
        }
        let copy = decode_value(&bytes, &mut default_context()).unwrap();
        assert_same(&copy, &value);
        let tight = Limits::new().with_max_depth(127);
        let result = encode_value(&value, &mut context_with(tight));
        assert_eq!(exceeded_field(result), LimitField::Depth);
    }
}

#[test]
fn a_literal_one_level_deeper_is_refused_by_the_reader_and_by_the_encoding() {
    for (levels, leaf) in [(128, "1"), (126, "x/y")] {
        let source = format!("{}{leaf}{}", "[".repeat(levels), "]".repeat(levels));
        let result = parse_literal(&source, &mut default_context());
        assert_eq!(exceeded_field(result), LimitField::Depth);
        let value = in_lists(levels, value_of("term", term(leaf)));
        let result = encode_value(&value, &mut default_context());
        assert_eq!(exceeded_field(result), LimitField::Depth);
        let bytes = encode_value(&value, &mut wide()).unwrap();
        let result = decode_value(&bytes, &mut default_context());
        assert_eq!(exceeded_field(result), LimitField::Depth);
    }
}

#[test]
fn the_reader_of_literals_is_stricter_about_an_empty_list_than_the_encoding() {
    let source = format!("{}{}", "[".repeat(128), "]".repeat(128));
    let result = parse_literal(&source, &mut default_context());
    assert_eq!(exceeded_field(result), LimitField::Depth);
    let value = in_lists(127, list(&[]));
    let bytes = encode_value(&value, &mut default_context()).unwrap();
    assert_same(
        &decode_value(&bytes, &mut default_context()).unwrap(),
        &value,
    );
}

#[test]
fn every_stage_counts_one_level_beside_the_values_in_it() {
    let inner = list(&[text("a")]);
    let source = list(std::slice::from_ref(&inner));
    let waiting = after(1, &zip(&elements(&source), &counter(0, 1)));
    let flat = function("fn f(x) = x", &[]);
    let stages = [
        (elements(&source), 3),
        (range(0, 2, 1), 1),
        (counter(0, 1), 1),
        (zip(&counter(0, 1), &repeat(&inner)), 3),
        (waiting, 4),
        (
            choices(EnumerationKind::Product, std::slice::from_ref(&source), 0),
            3,
        ),
        (repeat(&inner), 2),
        (mapped(&repeat(&inner), &flat), 3),
        (filtered(&counter(0, 1), &flat), 3),
        (mapped(&counter(0, 1), &function("fn f(x) = -(-x)", &[])), 5),
        (
            filtered(&counter(0, 1), &function("fn f(x) = x", &[("a", &source)])),
            4,
        ),
    ];
    for (stage, depth) in stages {
        let value = valued(stage);
        let bytes = encoded(&value);
        let exact = Limits::new().with_max_depth(depth);
        assert_eq!(
            encode_value(&value, &mut context_with(exact)).unwrap(),
            bytes
        );
        decode_value(&bytes, &mut context_with(exact)).unwrap();
        let less = Limits::new().with_max_depth(depth - 1);
        let result = encode_value(&value, &mut context_with(less));
        assert_eq!(exceeded_field(result), LimitField::Depth, "{value:?}");
        let result = decode_value(&bytes, &mut context_with(less));
        assert_eq!(exceeded_field(result), LimitField::Depth, "{value:?}");
    }
}

// ---------------------------------------------------------------------------
// One encoding whatever the order of construction

#[test]
fn equal_values_have_equal_bytes_however_they_were_made() {
    let context = &mut wide();
    let entries = [
        (key("c"), int(1)),
        (MapKey::Integer(3_i64.into()), text("x")),
    ];
    let keyed = |reversed: bool| {
        let mut entries = entries.to_vec();
        entries.push((MapKey::Bool(true), int(2)));
        if reversed {
            entries.reverse();
        }
        map(&entries)
    };
    let named = |reversed: bool| {
        let mut entries = vec![("a", int(1)), ("B", text("y")), ("c", keyed(reversed))];
        if reversed {
            entries.reverse();
        }
        record(&entries)
    };
    let joined = |left: Value, right: Value, context: &mut Context| {
        left.concatenate(&right, context).unwrap()
    };
    let source = |reversed| list(&[keyed(reversed), int(2), named(reversed)]);
    let halves = joined(list(&[keyed(true)]), list(&[int(2), named(true)]), context);
    let tuple_halves = joined(tuple(&[keyed(true)]), tuple(&[int(2)]), context);
    let enumerated = |reversed| {
        let kind = EnumerationKind::Combination;
        valued(after(1, &choices(kind, &[source(reversed)], 2)))
    };
    let waiting = |reversed| valued(after(1, &zip(&elements(&source(reversed)), &counter(0, 1))));
    let paired = |steps: usize, before: usize| {
        let (left, right) = (elements(&source(false)), counter(0, 1));
        valued(after(
            steps,
            &zip(&after(before, &left), &after(before, &right)),
        ))
    };
    let empty_choice = |kind| valued(choices(kind, &[ints(&[1, 2])], 0));
    let no_source = || valued(choices(EnumerationKind::Product, &[], 0));
    let pairs = [
        (
            text("a\u{E9}b"),
            joined(text("a"), text("\u{E9}b"), context),
        ),
        (source(false), source(true)),
        (source(false), halves),
        (tuple(&[keyed(false), int(2)]), tuple_halves),
        (named(false), named(true)),
        (keyed(false), keyed(true)),
        (
            valued(after(1, &elements(&source(false)))),
            valued(after(1, &elements(&source(true)))),
        ),
        (valued(after(1, &range(0, 10, 3))), valued(range(3, 10, 3))),
        (valued(after(2, &counter(0, 2))), valued(counter(4, 2))),
        (paired(2, 0), paired(0, 1)),
        (waiting(false), waiting(true)),
        (enumerated(false), enumerated(true)),
        (empty_choice(EnumerationKind::Permutation), no_source()),
        (empty_choice(EnumerationKind::Combination), no_source()),
        (valued(repeat(&keyed(false))), valued(repeat(&keyed(true)))),
    ];
    for (left, right) in pairs {
        assert!(left.stored_eq(&right, context).unwrap(), "{left:?}");
        let bytes = encoded(&left);
        assert_eq!(encoded(&right), bytes, "{left:?}");
        assert_eq!(encoded(&left), bytes);
        assert_same(&decoded(&bytes), &left);
    }
}

// ---------------------------------------------------------------------------
// Large values

#[test]
fn a_list_of_the_most_numbers_round_trips_under_the_default_limits() {
    let count = Limits::new().max_nodes - 1;
    let value = list(&vec![int(1); count as usize]);
    let bytes = encode_value(&value, &mut default_context()).unwrap();
    assert_same(
        &decode_value(&bytes, &mut default_context()).unwrap(),
        &value,
    );
    let more = list(&vec![int(1); count as usize + 1]);
    let result = encode_value(&more, &mut default_context());
    assert_eq!(exceeded_field(result), LimitField::Nodes);
}

#[test]
fn an_iterator_whose_shared_stages_double_at_each_level_ends_at_the_work_limit() {
    let unlimited = || {
        let limits = ample()
            .with_max_nodes(u64::MAX)
            .with_max_storage_bytes(u64::MAX)
            .with_max_work(u64::MAX);
        context_with(limits)
    };
    let mut iterator = counter(0, 1);
    let mut small = None;
    for level in 0..58 {
        iterator = iterator.zip(&iterator, &mut unlimited()).unwrap();
        if level == 5 {
            small = Some(iterator.clone());
        }
    }
    let value = Value::from_iterator(iterator, &mut unlimited()).unwrap();
    let context = &mut context_with(Limits::new().with_max_nodes(u64::MAX));
    let result = encode_value(&value, context);
    assert_eq!(exceeded_field(result), LimitField::Work);
    assert_eq!(context.output_used(), 0);
    // More work goes through more of the stages and lists none of them.
    let context = &mut context_with(Limits::new().with_max_work(1_000_000));
    let mut walk = Walk::new(&value, context);
    assert_eq!(exceeded_field(walk.run(context)), LimitField::Work);
    assert!(walk.pieces.is_empty());
    // Six levels are written out in full.
    let value = valued(small.unwrap());
    let mut walk = Walk::new(&value, context);
    assert!(walk.run(&mut default_context()).is_ok() && walk.pieces.len() > 127);
    let bytes = encoded(&value);
    assert_eq!(bytes[2..4], [127, 0xFF]);
    assert_same(&decoded(&bytes), &value);
}

#[test]
fn a_large_declared_count_ends_at_the_nodes() {
    for before in [
        "45",
        "46",
        "47",
        "48",
        "49",
        "49 01 FF 04 00",
        "4F",
        "45 01 FF 4F",
        "49 01 FF 07 4F",
    ] {
        let read = |count: &str| {
            let bytes = hex(&format!("01 {before} {count}"));
            decode_value(&bytes, &mut default_context())
        };
        assert_eq!(exceeded_field(read("FE FE FE FE FF")), LimitField::Nodes);
        assert_eq!(fault(read("05 FF")), FaultKind::InvalidEncoding);
    }
}
