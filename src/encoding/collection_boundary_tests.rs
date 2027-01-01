//! Resource boundaries, cancellation at every charge point, the state left by a
//! failure, deep values on a small stack and fixed-seed random values, for the
//! encodings of strings, collections and iterators.
//!
//! The representative values are one for each kind and for each stage, one that
//! holds most of them, a number inside as many lists as the default depth
//! admits, as a `number` and as a `term`, and a random stream.

use super::boundary_tests::{HELD, check_decoding, mutated, random_limits, run, with_limit};
use super::collection_tests::{
    after, ample, choices, counter, elements, filtered, in_lists, int, ints, key, list, map,
    mapped, range, record, repeat, text, truth, tuple, valued, wide, zip,
};
use super::positions::remaining_choices;
use super::term_boundary_tests::{check_entries, need};
use super::term_tests::{hex, real_root, term, value_of};
use super::tests::{
    assert_same, binary64, context_with, decoded, default_context, encoded, exceeded_field, number,
    stream,
};
use super::*;
use crate::Limits;
use crate::context::Storage;
use crate::number::Integer;
use crate::program::function_tests::{function, program_value};
use crate::syntax::parse_literal;
use crate::test_support::{Sequence, case};
use crate::value::{EnumerationKind, IteratorForecast, IteratorValue, MapKey, Stage, own_cost};

/// $2^{100}$.
fn wide_integer() -> Integer {
    Integer::from(1_u64).shl_bits(100)
}

/// The needs of a value besides its bytes: its cost, its depth, the bits of its
/// integers and the bytes of its longest string.
struct Needs {
    nodes: u64,
    storage: u64,
    depth: u64,
    bits: u64,
    longest: u64,
}

/// Checks the bytes of `value` and all six entries at the exact limits.
fn check_representative(value: &Value, bytes: &str, needs: &Needs) {
    assert_eq!(encoded(value), hex(bytes));
    let cost = Storage::new(needs.nodes, needs.storage);
    assert_eq!(value.storage(), cost);
    let [encoding, decoding] = check_entries(value);
    for found in [&encoding, &decoding] {
        assert_eq!(need(found, LimitField::Nodes), needs.nodes + HELD.nodes);
        let storage = needs.storage + HELD.bytes;
        assert_eq!(need(found, LimitField::StorageBytes), storage);
        assert_eq!(need(found, LimitField::Depth), needs.depth);
        assert_eq!(need(found, LimitField::IntegerBits), needs.bits);
        assert_eq!(need(found, LimitField::Exponent), 0);
        assert_eq!(need(found, LimitField::Frames), 0);
    }
    assert_eq!(need(&encoding, LimitField::InputBytes), needs.longest);
}

const fn needs(nodes: u64, storage: u64, depth: u64, bits: u64, longest: u64) -> Needs {
    Needs {
        nodes,
        storage,
        depth,
        bits,
        longest,
    }
}

/// The three elements 1, `é` and the list of 2 and 3.
fn mixed() -> [Value; 3] {
    [int(1), text("é"), ints(&[2, 3])]
}

// The counter and the labels are not compared with `max_integer_bits`.
#[test]
fn a_random_stream_needs_exactly_its_resources_and_is_cancelled_at_every_charge() {
    let key: String = (0..32).map(|byte| format!("{byte:02X} ")).collect();
    let bytes = format!("01 4D 01 {key}2D 01 FF 02 FF FF 07 FF");
    check_representative(&stream(300, &[0, 7]), &bytes, &needs(1, 64, 2, 0, 0));
}

#[test]
fn a_string_needs_exactly_its_resources_and_is_cancelled_at_every_charge() {
    let bytes = "01 44 0B FF 61 C3 A9 E4 B8 AD F0 9F 98 80 62";
    check_representative(&text("aé中😀b"), bytes, &needs(1, 19, 0, 0, 11));
}

#[test]
fn a_list_needs_exactly_its_resources_and_is_cancelled_at_every_charge() {
    let bytes = "01 45 03 FF 17 00 01 FF 01 FF 44 02 FF C3 A9 45 02 FF \
        17 00 02 FF 01 FF 17 00 03 FF 01 FF";
    check_representative(&list(&mixed()), bytes, &needs(6, 43, 3, 2, 2));
}

#[test]
fn a_tuple_needs_exactly_its_resources_and_is_cancelled_at_every_charge() {
    let bytes = "01 46 03 FF 17 00 01 FF 01 FF 44 02 FF C3 A9 45 02 FF \
        17 00 02 FF 01 FF 17 00 03 FF 01 FF";
    check_representative(&tuple(&mixed()), bytes, &needs(6, 43, 3, 2, 2));
}

#[test]
fn a_record_needs_exactly_its_resources_and_is_cancelled_at_every_charge() {
    let [one, accent, pair] = mixed();
    let value = record(&[("c", pair), ("B", one), ("a", accent)]);
    let bytes = "01 47 03 FF 01 FF 42 17 00 01 FF 01 FF 01 FF 61 44 02 FF C3 A9 \
        01 FF 63 45 02 FF 17 00 02 FF 01 FF 17 00 03 FF 01 FF";
    check_representative(&value, bytes, &needs(6, 46, 3, 2, 2));
}

#[test]
fn a_map_needs_exactly_its_resources_and_is_cancelled_at_every_charge() {
    let [one, accent, pair] = mixed();
    let wide_key = MapKey::Integer(wide_integer());
    let value = map(&[
        (key("c"), pair),
        (wide_key, accent),
        (MapKey::Bool(true), one),
    ]);
    let bytes = "01 48 03 FF 00 01 17 00 01 FF 01 FF \
        01 00 10 C0 24 D1 1C D0 2B EB 40 EC 31 C4 10 FF 44 02 FF C3 A9 \
        02 01 FF 63 45 02 FF 17 00 02 FF 01 FF 17 00 03 FF 01 FF";
    check_representative(&value, bytes, &needs(6, 150, 3, 101, 2));
}

#[test]
fn a_cursor_needs_exactly_its_resources_and_is_cancelled_at_every_charge() {
    let source = list(&[int(1), int(2), text("é")]);
    let value = valued(after(1, &elements(&source)));
    let bytes = "01 49 01 FF 00 45 03 FF 17 00 01 FF 01 FF 17 00 02 FF 01 FF \
        44 02 FF C3 A9 01 FF";
    check_representative(&value, bytes, &needs(6, 54, 3, 2, 2));
}

#[test]
fn a_range_needs_exactly_its_resources_and_is_cancelled_at_every_charge() {
    let end = wide_integer();
    let range = IteratorValue::range(end.clone().negated(), end, 3_i64.into(), &mut wide());
    let wide_bytes = "10 C0 24 D1 1C D0 2B EB 40 EC 31 C4 10 FF";
    let bytes = format!("01 49 01 FF 01 01 {wide_bytes} 00 {wide_bytes} 00 03 FF");
    // The distance of the ends has 102 bits and is no integer of the value.
    check_representative(&valued(range.unwrap()), &bytes, &needs(5, 253, 1, 101, 0));
}

#[test]
fn a_count_needs_exactly_its_resources_and_is_cancelled_at_every_charge() {
    let count = IteratorValue::counter(wide_integer(), (-1_i64).into(), &mut wide());
    let bytes = "01 49 01 FF 02 00 10 C0 24 D1 1C D0 2B EB 40 EC 31 C4 10 FF 01 01 FF";
    check_representative(&valued(count.unwrap()), bytes, &needs(4, 134, 1, 101, 0));
}

#[test]
fn a_zip_with_a_waiting_value_needs_exactly_its_resources_and_is_cancelled_at_every_charge() {
    let pairs = zip(&elements(&ints(&[1])), &elements(&ints(&[7])));
    let bytes = "01 49 03 FF 00 45 01 FF 17 00 01 FF 01 FF 01 FF \
        00 45 01 FF 17 00 07 FF 01 FF FF 03 FF 01 FF 01 17 00 01 FF 01 FF";
    check_representative(&valued(after(1, &pairs)), bytes, &needs(9, 91, 4, 3, 0));
}

#[test]
fn a_product_needs_exactly_its_resources_and_is_cancelled_at_every_charge() {
    let sources = [ints(&[1, 2]), ints(&[3, 4, 5])];
    let product = choices(EnumerationKind::Product, &sources, 0);
    let bytes = "01 49 01 FF 04 00 02 FF 45 02 FF 17 00 01 FF 01 FF 17 00 02 FF 01 FF \
        45 03 FF 17 00 03 FF 01 FF 17 00 04 FF 01 FF 17 00 05 FF 01 FF FF 01 FF 01 FF 00";
    check_representative(&valued(after(4, &product)), bytes, &needs(9, 104, 3, 3, 0));
}

#[test]
fn a_permutation_needs_exactly_its_resources_and_is_cancelled_at_every_charge() {
    let permutation = choices(EnumerationKind::Permutation, &[ints(&[1, 2, 3])], 2);
    let bytes = "01 49 01 FF 04 01 01 FF 45 03 FF 17 00 01 FF 01 FF 17 00 02 FF 01 FF \
        17 00 03 FF 01 FF 02 FF 01 FF FF 00";
    let value = valued(after(2, &permutation));
    check_representative(&value, bytes, &needs(6, 74, 3, 2, 0));
}

#[test]
fn a_combination_needs_exactly_its_resources_and_is_cancelled_at_every_charge() {
    let source = ints(&[1, 2, 3, 4, 5]);
    let combination = choices(EnumerationKind::Combination, &[source], 2);
    let bytes = "01 49 01 FF 04 02 01 FF 45 05 FF 17 00 01 FF 01 FF 17 00 02 FF 01 FF \
        17 00 03 FF 01 FF 17 00 04 FF 01 FF 17 00 05 FF 01 FF 02 FF 01 FF 03 FF 00";
    let value = valued(after(5, &combination));
    check_representative(&value, bytes, &needs(8, 88, 3, 3, 0));
}

#[test]
fn a_repeated_list_needs_exactly_its_resources_and_is_cancelled_at_every_charge() {
    let bytes = "01 49 01 FF 07 45 02 FF 17 00 01 FF 01 FF 17 00 02 FF 01 FF";
    let value = valued(repeat(&ints(&[1, 2])));
    check_representative(&value, bytes, &needs(5, 43, 3, 2, 0));
}

// The source costs (2, 10) without the forecast, and has two bytes of it, the stage
// (1, 16) likewise, and the function (2, 10) with its body (1, 1) and what it has
// captured, (1, 5) with its name.
#[test]
fn a_map_of_a_function_needs_exactly_its_resources_and_is_cancelled_at_every_charge() {
    let function = function("fn f(x) = a", &[("a", &int(7))]);
    let value = valued(mapped(&elements(&list(&[text("é")])), &function));
    let bytes = "01 49 02 FF 00 45 01 FF 44 02 FF C3 A9 FF \
        05 FF 01 FF 66 00 01 FF 01 FF 78 03 01 FF 61 01 FF 01 FF 61 17 00 07 FF 01 FF";
    check_representative(&value, bytes, &needs(9, 79, 3, 3, 2));
}

#[test]
fn a_filter_by_a_function_needs_exactly_its_resources_and_is_cancelled_at_every_charge() {
    let function = function("fn f(x) := { true }", &[]);
    let value = valued(filtered(&range(0, 2, 1), &function));
    let bytes = "01 49 02 FF 01 00 FF 00 02 FF 00 01 FF \
        06 FF 01 FF 66 01 01 FF 01 FF 78 01 FF 1B 0E 01 FF";
    check_representative(&value, bytes, &needs(11, 67, 4, 2, 1));
}

// The function costs (2, 10) with its name and its parameter, its body (5, 12), the
// captured number with its name (1, 8), and the captured function (4, 20).
#[test]
fn a_function_needs_exactly_its_resources_and_is_cancelled_at_every_charge() {
    let inner = function("fn g() := { \"é\" }", &[]);
    let value = function("fn f(x) = a + 2*x", &[("b", &inner), ("a", &int(7))]);
    let bytes = "01 4A 01 FF 66 00 01 FF 01 FF 78 \
        06 02 FF 00 03 01 FF 61 07 02 FF 00 00 02 FF 01 FF 03 01 FF 78 \
        02 FF 01 FF 61 17 00 07 FF 01 FF 01 FF 62 4A 01 FF 67 01 FF 01 FF 1B 0F 02 FF C3 A9 FF";
    check_representative(&value, bytes, &needs(12, 50, 4, 3, 2));
}

#[test]
fn a_program_needs_exactly_its_resources_and_is_cancelled_at_every_charge() {
    let value = program_value("{ let ab = 1.5; for k in s do { ab }; run iter-list([k]) }");
    let bytes = "01 4B 03 FF 1C 02 FF 61 62 00 03 FF 02 FF \
        1E 01 FF 6B 03 01 FF 73 01 FF 1B 03 02 FF 61 62 \
        1B 22 09 FF 69 74 65 72 2D 6C 69 73 74 01 FF 00 10 01 FF 03 01 FF 6B";
    check_representative(&value, bytes, &needs(13, 39, 4, 2, 9));
}

/// A record of the real root of $x^3 - 2$ and a term, and of the pairs of a
/// product and a repeated map after one step.
fn most_kinds() -> Value {
    let root = value_of("real-algebraic", real_root(&[(3, 1), (0, -2)], 0));
    let sum = value_of("term", term("x + 1"));
    let product = choices(
        EnumerationKind::Product,
        &[list(&[truth(true)]), ints(&[1, 2])],
        0,
    );
    let accents = repeat(&map(&[(MapKey::Integer(1_i64.into()), text("é"))]));
    let pairs = valued(after(1, &zip(&product, &accents)));
    assert_eq!(pairs.storage(), Storage::new(14, 155));
    assert_eq!(encoded(&pairs).len(), 62);
    record(&[("a", list(&[root, sum])), ("b", pairs)])
}

#[test]
fn a_value_of_most_kinds_needs_exactly_its_resources_and_is_cancelled_at_every_charge() {
    let value = most_kinds();
    let [encoding, decoding] = check_entries(&value);
    for found in [&encoding, &decoding] {
        assert_eq!(need(found, LimitField::Depth), 5);
        assert!(need(found, LimitField::Exponent) >= 3);
    }
    // Decoding isolates the root again.
    assert_eq!(need(&encoding, LimitField::Frames), 0);
    assert!(need(&decoding, LimitField::Frames) > 0);
}

/// The number 1 inside 127 lists, as the kind `number` and as the kind `term`,
/// which the reader of literals gives.
fn deepest_values() -> [Value; 2] {
    let source = format!("{}1{}", "[".repeat(127), "]".repeat(127));
    let read = parse_literal(&source, &mut default_context()).unwrap();
    [in_lists(127, int(1)), read]
}

#[test]
fn a_number_at_the_default_depth_needs_exactly_its_resources() {
    let [value, _] = deepest_values();
    let bytes = format!("01 {}17 00 01 FF 01 FF", "45 01 FF ".repeat(127));
    check_representative(&value, &bytes, &needs(128, 1021, 128, 1, 0));
}

#[test]
fn a_term_at_the_default_depth_needs_exactly_its_resources() {
    let [_, value] = deepest_values();
    let bytes = format!("01 {}00 06 FF 17 00 01 FF 01 FF", "45 01 FF ".repeat(127));
    check_representative(&value, &bytes, &needs(128, 1021, 128, 1, 6));
}

#[test]
fn every_representative_value_fills_the_output_exactly() {
    let values = [text("aé中😀b"), list(&mixed()), most_kinds()];
    for value in values.into_iter().chain(deepest_values()) {
        let length = encoded(&value).len() as u64;
        let exact = Limits::new().with_max_output_bytes(length);
        let context = &mut context_with(exact);
        assert_eq!(encode_value(&value, context).unwrap().len() as u64, length);
        assert_eq!(context.output_used(), length);
        let context = &mut context_with(with_limit(exact, LimitField::OutputBytes, length - 1));
        let result = encode_value(&value, context);
        assert_eq!(exceeded_field(result), LimitField::OutputBytes);
        assert_eq!(context.output_used(), 0);
    }
}

#[test]
fn the_default_work_does_not_encode_every_literal_or_read_every_encoding() {
    // Each element of the literal is a term, whose payload encoding reads back.
    let source = format!("[{}1]", "1,".repeat(4_999));
    let value = parse_literal(&source, &mut default_context()).unwrap();
    let result = encode_value(&value, &mut default_context());
    assert_eq!(exceeded_field(result), LimitField::Work);
    // Encoding writes the positions 0, 40, 80 and so on. Decoding also counts the
    // choices that are left, which alone takes more than the default work.
    let positions: Vec<usize> = (0..200).map(|index| index * 40).collect();
    let kind = EnumerationKind::Combination;
    let counted = remaining_choices(kind, &[8_000], &positions, &mut default_context());
    assert_eq!(exceeded_field(counted), LimitField::Work);
    let mut bytes = hex("01 49 01 FF 04 02 01 FF 45 5F 1F FF");
    bytes.extend(hex("17 00 01 FF 01 FF").repeat(8_000));
    for number in [200].iter().chain(&positions) {
        bytes.extend(Integer::from(*number as u64).to_base255_digits());
        bytes.push(0xFF);
    }
    bytes.push(0x00);
    let result = decode_value(&bytes, &mut default_context());
    assert_eq!(exceeded_field(result), LimitField::Work);
    let more = Limits::new().with_max_work(1_000_000);
    let value = decode_value(&bytes, &mut context_with(more)).unwrap();
    assert_eq!(encode_value(&value, &mut default_context()).unwrap(), bytes);
}

// ---------------------------------------------------------------------------
// Deep values

/// Runs `check` on a native stack of 2 MiB.
fn on_a_two_mebibyte_stack(check: impl FnOnce() + Send + 'static) {
    let thread = std::thread::Builder::new().stack_size(2 * 1024 * 1024);
    thread.spawn(check).unwrap().join().unwrap();
}

/// Checks that `value`, which has the depth `depth`, is encoded and decoded at
/// that depth, and that both directions refuse it at one less.
fn check_deep(value: &Value, depth: u64) {
    let at = |depth| context_with(ample().with_max_depth(depth));
    let bytes = encode_value(value, &mut at(depth)).unwrap();
    let copy = decode_value(&bytes, &mut at(depth)).unwrap();
    assert!(copy.stored_eq(value, &mut wide()).unwrap());
    drop(copy);
    let result = encode_value(value, &mut at(depth - 1));
    assert_eq!(exceeded_field(result), LimitField::Depth);
    let result = decode_value(&bytes, &mut at(depth - 1));
    assert_eq!(exceeded_field(result), LimitField::Depth);
}

#[test]
fn values_at_the_default_depth_round_trip_on_a_two_mebibyte_stack() {
    on_a_two_mebibyte_stack(|| {
        let source = format!("{}x/y{}", "[".repeat(125), "]".repeat(125));
        let quotient = parse_literal(&source, &mut default_context()).unwrap();
        let [number, one] = deepest_values();
        for value in [number, one, quotient] {
            let bytes = encode_value(&value, &mut default_context()).unwrap();
            let copy = decode_value(&bytes, &mut default_context()).unwrap();
            assert_same(&copy, &value);
        }
    });
}

#[test]
fn a_hundred_thousand_levels_round_trip_on_a_two_mebibyte_stack() {
    on_a_two_mebibyte_stack(|| {
        let mut turns = text("");
        for _ in 0..50_000 {
            turns = valued(repeat(&list(&[turns])));
        }
        check_deep(&turns, 100_000);
    });
}

#[test]
fn a_hundred_thousand_zips_round_trip_on_a_two_mebibyte_stack() {
    on_a_two_mebibyte_stack(|| {
        let side = repeat(&truth(true));
        let (mut to_the_left, mut to_the_right) = (side.clone(), side.clone());
        for _ in 0..99_999 {
            to_the_left = zip(&to_the_left, &side);
            to_the_right = zip(&side, &to_the_right);
        }
        check_deep(&valued(to_the_left), 100_000);
        check_deep(&valued(to_the_right), 100_000);
    });
}

#[test]
fn a_hundred_thousand_maps_and_filters_round_trip_on_a_two_mebibyte_stack() {
    on_a_two_mebibyte_stack(|| {
        let id = function("fn id(x) = x", &[]);
        let mut iterator = counter(0, 1);
        for _ in 0..50_000 {
            iterator = filtered(&mapped(&iterator, &id), &id);
        }
        // The function of the innermost stage has one level more than its source.
        check_deep(&valued(iterator), 100_002);

        // A function that has captured an iterator, two levels in a turn.
        let mut nested = text("");
        for _ in 0..50_000 {
            let function = function("fn f(x) = x", &[("k", &nested)]);
            nested = valued(mapped(&counter(0, 1), &function));
        }
        check_deep(&nested, 100_001);
    });
}

#[test]
fn every_container_and_every_place_of_a_stage_nests_on_a_two_mebibyte_stack() {
    on_a_two_mebibyte_stack(|| {
        // Five levels in each turn.
        let mut mixed = text("");
        for _ in 0..4_001 {
            let keyed = map(&[(MapKey::Bool(true), record(&[("a", mixed)]))]);
            mixed = valued(repeat(&list(&[tuple(&[keyed])])));
        }
        check_deep(&mixed, 20_005);

        // A waiting value and the source of a product, three levels in a turn.
        let mut nested = text("");
        for _ in 0..6_667 {
            let source = list(&[waiting(&nested)]);
            nested = valued(choices(EnumerationKind::Product, &[source], 0));
        }
        // The innermost pairs have a level of their own below them, their sides.
        check_deep(&nested, 20_002);
    });
}

/// The pairs of two counts, whose left side has given `value`. No step reaches
/// this state unless the left side gives `value`, but it can be decoded.
fn waiting(value: &Value) -> Value {
    let side = counter(0, 1);
    let stage = Stage::Zip {
        left: side.root.clone(),
        right: side.root.clone(),
        pending: Some(value.clone()),
    };
    let cost = own_cost(&stage, &IteratorForecast::Never)
        .saturating_add(side.root.cost)
        .saturating_add(side.root.cost)
        .saturating_add(value.storage());
    valued(IteratorValue::new(stage, cost, IteratorForecast::Never))
}

// ---------------------------------------------------------------------------
// Random values

/// A value without values inside.
fn random_leaf(random: &mut Sequence) -> Value {
    match random.next_in(0, 6) {
        0 | 1 => number(random.next_in(-300, 300), random.next_in(1, 9)),
        2 => text(random.pick(&["", "a", "é", "x y", "中😀"])),
        3 => truth(random.next_in(0, 1) == 0),
        4 => value_of(
            "term",
            term(random.pick(&["x + 1", "2*x*y", "3", "sin(x)"])),
        ),
        5 => binary64(random.next_in(0, i64::from(i32::MAX)) as u64),
        _ => value_of("symbol", term("x")),
    }
}

/// The list of up to `most` random values with at most `levels` levels.
fn random_items(random: &mut Sequence, levels: u64, most: i64) -> Vec<(Value, Value)> {
    let count = random.next_in(0, most);
    (0..count).map(|_| random_nested(random, levels)).collect()
}

/// A random value, and the same one from the other order of construction.
pub(super) fn random_nested(random: &mut Sequence, levels: u64) -> (Value, Value) {
    if levels == 0 {
        let leaf = random_leaf(random);
        return (leaf.clone(), leaf);
    }
    let form = random.next_in(0, 15);
    if form < 11 {
        random_form(form, random, levels - 1)
    } else {
        let leaf = random_leaf(random);
        (leaf.clone(), leaf)
    }
}

/// `items` in both orders of construction, made by `make`.
fn both(items: Vec<(Value, Value)>, make: impl Fn(&[Value]) -> Value) -> (Value, Value) {
    let (left, right): (Vec<_>, Vec<_>) = items.into_iter().unzip();
    (make(&left), make(&right))
}

fn random_key(random: &mut Sequence) -> MapKey {
    match random.next_in(0, 2) {
        0 => MapKey::Bool(random.next_in(0, 1) == 0),
        1 => MapKey::Integer(random.next_in(-400, 400).into()),
        _ => key(random.pick(&["", "a", "b", "é"])),
    }
}

/// A random value whose outermost form is the one numbered `form`: a string, the
/// four containers, and the six stages.
fn random_form(form: i64, random: &mut Sequence, levels: u64) -> (Value, Value) {
    let twice = |iterator: IteratorValue| (valued(iterator.clone()), valued(iterator));
    match form {
        0 => {
            let part = *random.pick(&["", "aé", "中", "\u{0}"]);
            let whole = format!("b{part}");
            let joined = text("b").concatenate(&text(part), &mut wide()).unwrap();
            (text(&whole), joined)
        }
        1 => both(random_items(random, levels, 4), list),
        2 => both(random_items(random, levels, 4), tuple),
        3 => {
            let items = random_items(random, levels, 4);
            let names = ["b", "a", "pi", "Z"];
            let (left, right): (Vec<_>, Vec<_>) = names
                .into_iter()
                .zip(items)
                .map(|(name, (left, right))| ((name, left), (name, right)))
                .unzip();
            let right: Vec<_> = right.into_iter().rev().collect();
            (record(&left), record(&right))
        }
        4 => {
            let mut left: Vec<(MapKey, Value)> = Vec::new();
            let mut right = Vec::new();
            for (one, other) in random_items(random, levels, 4) {
                let key = random_key(random);
                if left.iter().all(|(known, _)| *known != key) {
                    left.push((key.clone(), one));
                    right.insert(0, (key, other));
                }
            }
            (map(&left), map(&right))
        }
        5 => {
            let items = random_items(random, levels, 4);
            let steps = random.next_in(0, 5) as usize;
            both(items, |items| valued(after(steps, &elements(&list(items)))))
        }
        6 => {
            let start = random.next_in(-50, 50);
            let step = *random.pick(&[-7, -1, 1, 3]);
            let count = random.next_in(0, 9);
            let steps = random.next_in(0, count) as usize;
            let end = start + count * step;
            let direct = range(start + steps as i64 * step, end, step);
            let stepped = after(steps, &range(start, end, step));
            (valued(direct), valued(stepped))
        }
        7 => {
            let (start, step) = (random.next_in(-50, 50), *random.pick(&[-3, 1, 400]));
            let steps = random.next_in(0, 4);
            let direct = counter(start + steps * step, step);
            let stepped = after(steps as usize, &counter(start, step));
            (valued(direct), valued(stepped))
        }
        8 => {
            let (left, right) = (
                random_items(random, levels, 3),
                random_items(random, levels, 3),
            );
            let steps = random.next_in(0, 7) as usize;
            let make = |left: &[Value], right: &[Value]| {
                let sides = zip(&elements(&list(left)), &elements(&list(right)));
                valued(after(steps, &sides))
            };
            let (left, other_left): (Vec<_>, Vec<_>) = left.into_iter().unzip();
            let (right, other_right): (Vec<_>, Vec<_>) = right.into_iter().unzip();
            (make(&left, &right), make(&other_left, &other_right))
        }
        9 => {
            let kind = *random.pick(&[
                EnumerationKind::Product,
                EnumerationKind::Permutation,
                EnumerationKind::Combination,
            ]);
            let k = random.next_in(0, 3) as usize;
            let steps = random.next_in(0, 9) as usize;
            let items = random_items(random, levels, 4);
            both(items, |items| {
                let sources = [list(items), ints(&[1, 2])];
                valued(after(steps, &choices(kind, &sources, k)))
            })
        }
        _ => {
            let (left, right) = random_nested(random, levels);
            if random.next_in(0, 1) == 0 {
                (valued(repeat(&left)), valued(repeat(&right)))
            } else {
                twice(repeat(&left))
            }
        }
    }
}

#[test]
fn random_collections_round_trip_and_random_mutations_are_rejected_without_a_panic() {
    let mut random = Sequence::new(0x4B41_4C59_5843_4F4C);
    for index in 0..256 {
        let (value, same) = random_form(index % 11, &mut random, 2);
        let (other, _) = random_form(random.next_in(0, 10), &mut random, 1);
        let bytes = encoded(&value);
        let changed = mutated(&bytes, &encoded(&other), &mut random);
        let limits = random_limits(&mut random);
        case(format!("{index}: {bytes:02X?} to {changed:02X?}"), || {
            assert_same(&same, &value);
            assert_eq!(encoded(&same), bytes);
            let copy = decoded(&bytes);
            assert_same(&copy, &value);
            assert_eq!(copy.storage(), value.storage());
            check_decoding(&bytes, limits);
            check_decoding(&changed, limits);
            let tight = run(&mut context_with(limits), &|c: &mut Context| {
                encode_value(&value, c)
            });
            match tight {
                Ok(written) => assert_eq!(written, bytes),
                Err(error) => assert!(error.exceeded().is_some(), "{error}"),
            }
        });
    }
}
