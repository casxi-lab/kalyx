//! Resource boundaries, cancellation at every charge point, the state left by
//! a failure and fixed-seed random inputs for the encodings of every kind but
//! `number` and `binary64`; and the laws that the formal specification asks of
//! what its parameter stands for.
//!
//! The representative values are a term with a layer of every compound shape, a
//! sum of the largest depth, the real root of $x^3 - 2$ as a real and as a
//! complex number, the expansion of $\exp(x)$ at 0 to order 8, a polynomial of
//! three terms over $\mathbb{Q}(\sqrt 2)$, a complex enclosure, an element of a
//! cubic number field, and an assumption scope.

use super::boundary_tests::{
    HELD, check_boundaries, check_decoding, mutated, random_limits, run, with_limit,
};
use super::codes::StoredClass;
use super::term_tests::{
    KINDS, built, check_round_trip, hex, real_root, root, series_value, sized, structured_payload,
    term, value_of,
};
use super::terms::{REAL_ROOT_SHAPE, shape_byte};
use super::tests::{
    Verdict, assert_same, binary64, context_with, decoded, default_context, encoded,
    exceeded_field, fault, number,
};
use super::*;
use super::{answer_tests, numeric_tests, polynomial_tests};
use crate::algebra::{
    Factorization, MultivariateDivision, MultivariateFactorization, PartialFractions,
    RationalFunction, SquarefreeDecomposition,
};
use crate::assumptions::{Assumptions, Property};
use crate::coefficient::{NumberField, Rationals};
use crate::command::{
    ComplexBallAnswer, DivremAnswer, GcdexAnswer, MultivariatePolynomialAnswer, QueryAnswer,
    RealBallAnswer,
};
use crate::context::{Storage, StorageCost};
use crate::functions::{FunctionValue, SeriesExpansion};
use crate::multivariate::MultivariateRing;
use crate::numerical::{Precision, RoundedReal};
use crate::real_roots::{
    ComplexAlgebraic, ComplexRoots, FieldElement, RealAlgebraic, RealRoots, RootCount,
};
use crate::real_sets::{RealRelation, RealSet};
use crate::term::{Relation, TermPart};
use crate::test_support::{Sequence, case};
use crate::value::{AtomPayload, BaseScalarRing, List, find_kind};
use crate::{ErrorKind, Evidence, LimitId, Limits, Truth};

/// The fields of the limits other than the work.
const FIELDS: [LimitField; 8] = [
    LimitField::InputBytes,
    LimitField::OutputBytes,
    LimitField::Depth,
    LimitField::Nodes,
    LimitField::StorageBytes,
    LimitField::IntegerBits,
    LimitField::Exponent,
    LimitField::Frames,
];

/// A term with a layer of a sum, a product, a power, a call and a piecewise.
fn layered_term() -> Term {
    let context = &mut default_context();
    let condition = Term::property("positive", &term("x - 1/3"), context).unwrap();
    let branch = Term::piecewise(&condition, &term("x^2*sin(x + 1)"), &term("-5/7"), context);
    let summands = [branch.unwrap(), term("2*y^(-3)*exp(x)"), term("4")];
    Term::sum(&summands, context).unwrap()
}

/// Limits with `max_depth` and room for a term of that depth.
pub(super) fn roomy(max_depth: u64) -> Limits {
    Limits::new()
        .with_max_depth(max_depth)
        .with_max_work(10_000_000)
        .with_max_input_bytes(10_000_000)
        .with_max_output_bytes(10_000_000)
        .with_max_nodes(100_000)
        .with_max_storage_bytes(10_000_000)
}

/// A sum of the depth `depth`, at least 2, whose nodes alternate between sums
/// and calls.
fn deep_sum(depth: u64) -> Term {
    let context = &mut context_with(roomy(depth));
    let one = term("1");
    let mut sum = term(if depth.is_multiple_of(2) {
        "x + 1"
    } else {
        "sin(x) + 1"
    });
    while sum.depth() < depth {
        let call = Term::call("sin", &[sum], context).unwrap();
        sum = Term::sum(&[call, one.clone()], context).unwrap();
    }
    assert_eq!(sum.depth(), depth);
    sum
}

fn cube_root_of_two() -> Value {
    value_of("real-algebraic", real_root(&[(3, 1), (0, -2)], 0))
}

fn exponential_series() -> Value {
    series_value(&term("exp(x)"), Assumptions::new(), 8)
}

/// What `operation` needs: for every field the least amount with which it
/// succeeds while the caller holds [`HELD`], unless that is 0. A larger amount
/// must not turn success into failure, which the bisection relies on and
/// [`outcomes_are_monotone_in_every_limit`] checks.
fn least_needs<T>(operation: &impl Fn(&mut Context) -> Result<T>) -> Vec<(LimitField, u64)> {
    let succeeds = |field, amount| {
        let limits = with_limit(Limits::new(), field, amount);
        let context = &mut context_with(limits);
        match context.reserve(HELD) {
            Ok(held) => {
                let result = operation(context);
                context.release(held);
                result.is_ok()
            }
            Err(_) => false,
        }
    };
    let mut needs = Vec::new();
    for field in FIELDS {
        let (mut low, mut high) = (0, Limits::new().get(field));
        assert!(succeeds(field, high), "{field:?}");
        while low < high {
            let middle = low + (high - low) / 2;
            if succeeds(field, middle) {
                high = middle;
            } else {
                low = middle + 1;
            }
        }
        if low > 0 {
            needs.push((field, low));
        }
    }
    needs
}

pub(super) fn need(needs: &[(LimitField, u64)], field: LimitField) -> u64 {
    needs
        .iter()
        .find(|(name, _)| *name == field)
        .map_or(0, |(_, amount)| *amount)
}

/// Checks every entry on `value`: each needs exactly its least limits and its
/// work, fails with one less of any of them, and is cancelled at every charge.
/// Returns what encoding and decoding need.
pub(super) fn check_entries(value: &Value) -> [Vec<(LimitField, u64)>; 2] {
    let bytes = encoded(value);
    let digest = sha256(&bytes);
    let encode = |context: &mut Context| encode_value(value, context);
    let decode = |context: &mut Context| decode_value(&bytes, context);
    let needs = [least_needs(&encode), least_needs(&decode)];
    check_boundaries(&needs[0], encode);
    check_boundaries(&needs[1], decode);

    let digesting = |context: &mut Context| value_digest(value, context);
    check_boundaries(&least_needs(&digesting), digesting);
    let checking = |context: &mut Context| decode_value_with_digest(&bytes, &digest, context);
    check_boundaries(&least_needs(&checking), checking);
    let class = StoredClass::VerifiableResult;
    let storing = |context: &mut Context| encode_stored(class, value, context);
    check_boundaries(&least_needs(&storing), storing);
    let stored = storing(&mut default_context()).unwrap();
    let loading = |context: &mut Context| decode_stored(&stored, &mut Verdict::new(true), context);
    check_boundaries(&least_needs(&loading), loading);

    // Storage next to what the caller holds, and the length of the bytes.
    let cost = value.storage();
    for need_of in [&needs[0], &needs[1]] {
        assert!(need(need_of, LimitField::Nodes) >= cost.nodes + HELD.nodes);
        assert!(need(need_of, LimitField::StorageBytes) >= cost.bytes + HELD.bytes);
    }
    let length = bytes.len() as u64;
    assert_eq!(need(&needs[0], LimitField::OutputBytes), length);
    assert_eq!(need(&needs[1], LimitField::InputBytes), length);
    assert_eq!(encoded(value), bytes);
    assert_same(&decoded(&bytes), value);
    needs
}

#[test]
fn a_term_of_every_layer_needs_exactly_its_resources_and_is_cancelled_at_every_charge() {
    let term = layered_term();
    let depth = term.depth();
    let value = value_of("term", term);
    let needs = check_entries(&value);
    let cost = value.storage();
    for need_of in &needs {
        assert_eq!(need(need_of, LimitField::Depth), depth);
        assert_eq!(need(need_of, LimitField::Nodes), cost.nodes + HELD.nodes);
        assert_eq!(
            need(need_of, LimitField::StorageBytes),
            cost.bytes + HELD.bytes
        );
        assert_eq!(need(need_of, LimitField::Exponent), 3);
    }
}

#[test]
fn a_real_root_needs_exactly_its_resources_and_is_cancelled_at_every_charge() {
    let [encoding, decoding] = check_entries(&cube_root_of_two());
    // Encoding writes the fields of $x^3 - 2$; decoding factors the polynomial
    // and isolates the root, which needs wider integers and a frame.
    assert_eq!(need(&encoding, LimitField::IntegerBits), 2);
    assert_eq!(need(&encoding, LimitField::Frames), 0);
    assert!(need(&decoding, LimitField::IntegerBits) > 2);
    assert_eq!(need(&decoding, LimitField::Frames), 1);
}

#[test]
fn encoding_a_real_value_of_the_complex_kind_isolates_its_roots() {
    // The real root of $x^3 - 2$ is root 2 of all three, which encoding finds by
    // isolating them; the other entries add nothing to those of a real root.
    let value = value_of("complex-algebraic", root(&[(3, 1), (0, -2)], 2));
    let encode = |context: &mut Context| encode_value(&value, context);
    let needs = least_needs(&encode);
    check_boundaries(&needs, encode);
    assert!(need(&needs, LimitField::IntegerBits) > 2);
    assert_eq!(need(&needs, LimitField::Frames), 1);
}

#[test]
fn encoding_compares_the_bits_of_a_rational_endpoint_before_the_length_of_the_set() {
    // The endpoint 1/2 is negated before more than three bytes are written.
    let end = "02 01 FF 01 FF FF 01 01 FF 02 FF FF";
    let value = decoded(&hex(&format!("01 13 1A FF 01 FF {end} {end}")));
    for (bits, field) in [(1, LimitField::IntegerBits), (2, LimitField::InputBytes)] {
        let limits = Limits::new().with_max_input_bytes(5);
        let context = &mut context_with(limits.with_max_integer_bits(bits));
        assert_eq!(exceeded_field(encode_value(&value, context)), field);
    }
}

#[test]
fn a_series_needs_exactly_its_resources_and_is_cancelled_at_every_charge() {
    let value = exponential_series();
    let series = value.downcast_atom::<SeriesExpansion>().unwrap();
    assert_eq!(series.coefficients().map(<[_]>::len), Some(8));
    for needs in check_entries(&value) {
        assert_eq!(need(&needs, LimitField::Exponent), 8);
        assert_eq!(need(&needs, LimitField::Depth), 2);
        assert_eq!(need(&needs, LimitField::Frames), 0);
    }
}

#[test]
fn a_polynomial_over_a_number_field_needs_exactly_its_resources_and_is_cancelled_at_every_charge() {
    let value = polynomial_tests::three_terms();
    let polynomial = value.downcast_atom::<ErasedPolynomial>().unwrap();
    assert_eq!(polynomial.term_count(), 3);
    let [encoding, decoding] = check_entries(&value);
    let cost = value.storage();
    for needs in [&encoding, &decoding] {
        assert_eq!(need(needs, LimitField::Nodes), cost.nodes + HELD.nodes);
        assert_eq!(
            need(needs, LimitField::StorageBytes),
            cost.bytes + HELD.bytes
        );
        assert_eq!(need(needs, LimitField::Depth), 0);
        assert_eq!(need(needs, LimitField::Exponent), 2);
    }
    // Encoding compares the fields; decoding factors $x^2 - 2$ in a frame.
    assert_eq!(need(&encoding, LimitField::IntegerBits), 2);
    assert_eq!(need(&encoding, LimitField::InputBytes), 1);
    assert_eq!(need(&encoding, LimitField::Frames), 0);
    assert_eq!(need(&decoding, LimitField::Frames), 1);
}

#[test]
fn a_polynomial_over_a_number_field_round_trips_at_depth_zero_on_a_two_mebibyte_stack() {
    let check = || {
        let value = polynomial_tests::three_terms();
        let context = &mut context_with(Limits::new().with_max_depth(0));
        let bytes = encode_value(&value, context).unwrap();
        assert_same(&decode_value(&bytes, context).unwrap(), &value);
    };
    let thread = std::thread::Builder::new().stack_size(2 * 1024 * 1024);
    thread.spawn(check).unwrap().join().unwrap();
}

#[test]
fn an_enclosure_and_an_element_need_exactly_their_resources_and_are_cancelled_at_every_charge() {
    for (kind, frames) in [("complex-ball", 0), ("field-element", 1)] {
        let value = built(kind, false);
        let [encoding, decoding] = check_entries(&value);
        assert_eq!(need(&encoding, LimitField::Frames), 0);
        assert_eq!(need(&decoding, LimitField::Frames), frames);
        assert_eq!(need(&decoding, LimitField::Depth), 0);
    }
}

#[test]
fn a_list_of_complex_roots_needs_exactly_its_resources_and_is_cancelled_at_every_charge() {
    let [encoding, decoding] = check_entries(&answer_tests::complex_roots("x^2*(x^2 + 1)"));
    // Encoding writes the fields; decoding factors the polynomials and isolates
    // their roots.
    assert_eq!(need(&encoding, LimitField::Frames), 0);
    assert_eq!(need(&encoding, LimitField::IntegerBits), 1);
    assert_eq!(need(&decoding, LimitField::Frames), 1);
}

#[test]
fn a_difference_of_squares_needs_exactly_its_resources_and_is_cancelled_at_every_charge() {
    let [encoding, decoding] = check_entries(&answer_tests::flat_factorization("x^2 - y^2"));
    assert_eq!(need(&encoding, LimitField::Frames), 0);
    assert!(need(&decoding, LimitField::Frames) > 0);
    assert_eq!(need(&decoding, LimitField::Depth), 0);
}

#[test]
fn a_difference_of_squares_round_trips_on_a_two_mebibyte_stack() {
    let check = || check_round_trip(&answer_tests::flat_factorization("x^2 - y^2"));
    let thread = std::thread::Builder::new().stack_size(2 * 1024 * 1024);
    thread.spawn(check).unwrap().join().unwrap();
}

#[test]
fn a_scope_needs_exactly_its_resources_and_is_cancelled_at_every_charge() {
    let empty = value_of("assumption-scope", Assumptions::new());
    for (value, longest) in [(built("assumption-scope", false), 1), (empty, 0)] {
        let needs = check_entries(&value);
        let cost = value.storage();
        for need_of in &needs {
            assert_eq!(need(need_of, LimitField::Nodes), cost.nodes + HELD.nodes);
            assert_eq!(
                need(need_of, LimitField::StorageBytes),
                cost.bytes + HELD.bytes
            );
            assert_eq!(need(need_of, LimitField::Depth), 0);
            assert_eq!(need(need_of, LimitField::Frames), 0);
        }
        // Encoding compares the names and not the count.
        assert_eq!(need(&needs[0], LimitField::InputBytes), longest);
    }
}

#[test]
fn a_scope_charges_for_its_bytes_and_its_entries() {
    // Decoding charges each byte, each entry and the value; encoding the count,
    // each entry with its name, and each byte.
    for (value, length, entries) in [
        (built("assumption-scope", false), 16, 3),
        (value_of("assumption-scope", Assumptions::new()), 3, 0),
    ] {
        let context = &mut default_context();
        let bytes = encode_value(&value, context).unwrap();
        assert_eq!(bytes.len() as u64, length);
        assert_eq!(context.work_used(), 1 + 2 * entries + length);
        let context = &mut default_context();
        decode_value(&bytes, context).unwrap();
        assert_eq!(context.work_used(), length + entries + 1);
    }
}

/// The scope of two symbols of one byte, which costs $(3, 12)$.
pub(super) const TWO_ENTRIES: &str = "4F 02 FF 01 FF 61 0A 01 FF 62 0A";

/// The same with a mask that no scope has.
pub(super) const WRONG_MASK: &str = "4F 02 FF 01 FF 61 0A 01 FF 62 3F";

/// A scope of the symbol `pi`, whose name is reserved.
const RESERVED_NAME: &str = "4F 01 FF 02 FF 70 69 0A";

#[test]
fn decoding_a_scope_compares_its_cost_when_all_its_entries_have_been_read() {
    let rejected = Outcome::Settled(Err(ErrorKind::Fault(FaultKind::InvalidEncoding)));
    let limits = Limits::new();
    let exceeded = [
        // The count comes first, and is not yet the cost of the scope.
        (TWO_ENTRIES, limits.with_max_nodes(1), LimitField::Nodes),
        (WRONG_MASK, limits.with_max_nodes(1), LimitField::Nodes),
        (TWO_ENTRIES, limits.with_max_nodes(2), LimitField::Nodes),
        (
            TWO_ENTRIES,
            limits.with_max_storage_bytes(11),
            LimitField::StorageBytes,
        ),
        (
            TWO_ENTRIES,
            limits.with_max_nodes(2).with_max_storage_bytes(0),
            LimitField::Nodes,
        ),
        // A reserved name is found after the cost, and so is a byte behind the
        // scope.
        (RESERVED_NAME, limits.with_max_nodes(1), LimitField::Nodes),
        (
            RESERVED_NAME,
            limits.with_max_storage_bytes(10),
            LimitField::StorageBytes,
        ),
        (
            "4F FF 00",
            limits.with_max_storage_bytes(7),
            LimitField::StorageBytes,
        ),
        // The length of a name comes before its bytes.
        (
            "4F 01 FF 15 FF",
            limits.with_max_input_bytes(20),
            LimitField::InputBytes,
        ),
    ];
    for (body, limits, field) in exceeded {
        let result = outcome(&hex(&format!("01 {body}")), limits);
        assert_eq!(result, Outcome::Exceeded(field), "{body}");
    }
    for (body, limits) in [
        // An entry that cannot be read ends the reading before the cost.
        (WRONG_MASK, limits.with_max_nodes(2)),
        (WRONG_MASK, limits.with_max_storage_bytes(0)),
        (
            RESERVED_NAME,
            limits.with_max_nodes(2).with_max_storage_bytes(11),
        ),
        ("4F FF 00", limits.with_max_storage_bytes(8)),
        ("4F 01 FF 15 FF", limits.with_max_input_bytes(21)),
    ] {
        let result = outcome(&hex(&format!("01 {body}")), limits);
        assert_eq!(result, rejected, "{body}");
    }
    let exact = limits.with_max_nodes(3).with_max_storage_bytes(12);
    for (body, limits) in [(TWO_ENTRIES, exact), ("4F FF", limits.with_max_depth(0))] {
        let bytes = hex(&format!("01 {body}"));
        assert_eq!(outcome(&bytes, limits), Outcome::Settled(Ok(bytes)));
    }
}

#[test]
fn encoding_a_scope_compares_its_names_before_its_cost_and_never_its_count() {
    let scope = |names: &[&str]| {
        let entries: Vec<(String, u8)> =
            names.iter().map(|name| (String::from(*name), 7)).collect();
        let scope = Assumptions::from_entries(&entries, &mut default_context());
        value_of("assumption-scope", scope.unwrap())
    };
    let listed = |scope: &Value| {
        let context = &mut default_context();
        let list = List::from_values(core::slice::from_ref(scope), context).unwrap();
        Value::from_list(list, context).unwrap()
    };
    let (long, three) = (scope(&["a", "omega"]), scope(&["a", "b", "c"]));
    let no_nodes = Limits::new().with_max_nodes(0);
    for value in [long.clone(), listed(&long)] {
        for (length, field) in [(4, LimitField::InputBytes), (5, LimitField::Nodes)] {
            let context = &mut context_with(no_nodes.with_max_input_bytes(length));
            assert_eq!(exceeded_field(encode_value(&value, context)), field);
        }
    }
    for value in [three.clone(), listed(&three)] {
        let context = &mut context_with(Limits::new().with_max_input_bytes(1));
        assert_eq!(encode_value(&value, context).unwrap(), encoded(&value));
    }
}

#[test]
fn a_relation_needs_exactly_its_resources_and_is_cancelled_at_every_charge() {
    let value = built("relation", false);
    for needs in check_entries(&value) {
        assert_eq!(need(&needs, LimitField::Depth), 3);
    }
}

#[test]
fn a_sum_of_the_largest_depth_needs_exactly_its_resources() {
    let value = value_of("sum", deep_sum(12));
    for needs in check_entries(&value) {
        assert_eq!(need(&needs, LimitField::Depth), 12);
    }
}

#[test]
fn a_sum_at_the_depth_limit_round_trips_and_a_deeper_one_fails_on_a_two_mebibyte_stack() {
    let check = || {
        // The depth of the default limits, and one that a recursion over the
        // nodes would not survive on this stack.
        for depth in [Limits::new().max_depth, 20_001] {
            let context = &mut context_with(roomy(depth + 1));
            let kind = value_of("sum", term("x + 1")).descriptor();
            let value = Value::from_atom(kind, deep_sum(depth), context).unwrap();
            let deeper = Value::from_atom(kind, deep_sum(depth + 1), context).unwrap();
            let bytes = encode_value(&value, &mut context_with(roomy(depth)));
            let copy = decode_value(&bytes.unwrap(), &mut context_with(roomy(depth)));
            assert!(copy.unwrap().stored_eq(&value, context).unwrap());

            let result = encode_value(&deeper, &mut context_with(roomy(depth)));
            assert_eq!(exceeded_field(result), LimitField::Depth);
            let bytes = encode_value(&deeper, context).unwrap();
            let result = decode_value(&bytes, &mut context_with(roomy(depth)));
            assert_eq!(exceeded_field(result), LimitField::Depth);
        }
    };
    let thread = std::thread::Builder::new().stack_size(2 * 1024 * 1024);
    thread.spawn(check).unwrap().join().unwrap();
}

// ---------------------------------------------------------------------------
// The laws of the parameter of the specification

/// One encoding of each kind of this module, and inputs that are rejected
/// where they are read, by a constructor and by a condition on the value.
fn samples() -> Vec<Vec<u8>> {
    let mut samples: Vec<Vec<u8>> = KINDS
        .iter()
        .map(|kind| encoded(&built(kind, false)))
        .collect();
    samples.push(encoded(&cube_root_of_two()));
    samples.push(encoded(&value_of("term", layered_term())));
    for bytes in [
        "01 1B 02 FF 70 69",
        "01 18 05",
        "01 1F 07 FF 00 01 FF 1B 01 FF 78",
        "01 10 02 FF 01 FF FF 01 01 FF 01 FF FF",
        "01 02 14 FF 1B 01 FF 78 1B 01 FF 78 20 00 02 FF 01 FF 01 FF 1B 01 FF 78",
    ] {
        samples.push(hex(bytes));
    }
    for body in [WRONG_MASK, RESERVED_NAME] {
        samples.push(hex(&format!("01 {body}")));
    }
    samples.push(sized("01 01", &format!("{UNORDERED_SUM} {}", long_name())));
    samples
}

/// The node of $x + y$, which needs an exponent of 1 when it is built again.
const SUM: &str = "21 00 FF 01 FF 02 FF 00 01 FF 01 FF 00 01 FF 01 FF 1B 01 FF 78 1B 01 FF 79";

/// The node of $x + y$ with its cores out of order.
const UNORDERED_SUM: &str =
    "21 00 FF 01 FF 02 FF 00 01 FF 01 FF 00 01 FF 01 FF 1B 01 FF 79 1B 01 FF 78";

/// A `piecewise` with a literal condition, which becomes its first branch.
const DECIDED_PIECEWISE: &str = "1D 22 01 1B 01 FF 78 1B 01 FF 79";

/// The sine of [`DECIDED_PIECEWISE`], whose own data come back as they were.
const SINE_OF_DECIDED: &str = "1C 03 FF 73 69 6E 01 FF 1D 22 01 1B 01 FF 78 1B 01 FF 79";

/// The node of a symbol of 100 bytes, which its constructor charges at once.
fn long_name() -> String {
    format!("1B 64 FF {}", "61 ".repeat(100))
}

/// The outcome of decoding `bytes` under `limits`: the exceeded field, or the
/// encoding of the value, or the fault.
fn outcome(bytes: &[u8], limits: Limits) -> Outcome {
    match decode_value(bytes, &mut context_with(limits)) {
        Ok(value) => Outcome::Settled(Ok(encoded(&value))),
        Err(error) => match (error.kind(), error.exceeded()) {
            (ErrorKind::ResourceLimit, Some(limit)) => match limit.id() {
                LimitId::Field(field) => Outcome::Exceeded(*field),
                other => panic!("an exceeded parameter: {other:?}"),
            },
            (kind, _) => Outcome::Settled(Err(kind)),
        },
    }
}

#[derive(Debug, PartialEq)]
enum Outcome {
    Exceeded(LimitField),
    Settled(core::result::Result<Vec<u8>, ErrorKind>),
}

#[test]
fn outcomes_are_monotone_in_every_limit() {
    for bytes in samples() {
        let ample = outcome(&bytes, Limits::new());
        assert!(matches!(ample, Outcome::Settled(_)), "{bytes:02X?}");
        for field in FIELDS {
            let mut settled = false;
            for amount in (0..64).chain([100, 200, 400, 1000, 4096]) {
                let result = outcome(&bytes, with_limit(Limits::new(), field, amount));
                match result {
                    Outcome::Exceeded(exceeded) => {
                        assert!(!settled, "{field:?} {amount}: {bytes:02X?}");
                        assert_eq!(exceeded, field, "{amount}: {bytes:02X?}");
                    }
                    Outcome::Settled(_) => {
                        assert_eq!(result, ample, "{field:?} {amount}: {bytes:02X?}");
                        settled = true;
                    }
                }
            }
            assert!(settled, "{field:?}: {bytes:02X?}");
        }
    }
}

#[test]
fn the_work_that_is_left_changes_no_other_check() {
    for bytes in samples() {
        for field in FIELDS {
            let tight = with_limit(Limits::new(), field, 1);
            let expected = outcome(&bytes, tight);
            for work in [0, 1, 10, 50, 100, 500, 5_000, 1_000_000] {
                let result = outcome(&bytes, tight.with_max_work(work));
                let exhausted = Outcome::Exceeded(LimitField::Work);
                assert!(result == expected || result == exhausted, "{bytes:02X?}");
            }
            assert_eq!(outcome(&bytes, tight.with_max_work(u64::MAX)), expected);
        }
    }
}

/// The least work with which decoding `bytes`, which no limit accepts, finds
/// that under `limits`, or `None` when another limit is exceeded first. Tries
/// every amount of work up to one that is ample for the inputs here.
fn least_work_to_reject(bytes: &[u8], limits: Limits) -> Option<u64> {
    let rejected = Outcome::Settled(Err(ErrorKind::Fault(FaultKind::InvalidEncoding)));
    let mut least = None;
    for work in 0..=1_000 {
        let result = outcome(bytes, limits.with_max_work(work));
        if result == rejected {
            least = least.or(Some(work));
        } else {
            assert!(matches!(result, Outcome::Exceeded(_)), "{bytes:02X?}");
            assert_eq!(least, None, "{result:?} with {work}: {bytes:02X?}");
        }
    }
    least
}

#[test]
fn more_work_never_turns_a_rejected_term_into_an_exceeded_limit() {
    // A charge that fails uses no work, so a large one after the rejected part,
    // that of the long name, must not leave room for finding the part.
    for rejected in [UNORDERED_SUM, DECIDED_PIECEWISE, SINE_OF_DECIDED] {
        for next in [long_name(), String::from(SUM)] {
            let bytes = sized("01 01", &format!("{rejected} {next}"));
            let least = least_work_to_reject(&bytes, Limits::new());
            assert!(least > Some(bytes.len() as u64), "{bytes:02X?}");
        }
    }
}

#[test]
fn a_rejected_term_needs_the_same_work_whatever_exponent_the_next_one_needs() {
    for rejected in [DECIDED_PIECEWISE, SINE_OF_DECIDED] {
        let bytes = sized("01 01", &format!("{rejected} {SUM}"));
        let [tight, ample] = [0, 1]
            .map(|exponent| Limits::new().with_max_exponent(exponent))
            .map(|limits| least_work_to_reject(&bytes, limits));
        assert!(tight.is_some(), "{bytes:02X?}");
        assert_eq!(tight, ample, "{bytes:02X?}");
    }
}

#[test]
fn the_fields_of_a_payload_cost_and_reach_what_their_value_does() {
    for kind in KINDS {
        let value = built(kind, false);
        let cost = value.storage();
        assert!(cost.nodes >= 1 && cost.bytes >= 1);
        let bytes = encoded(&value);
        let Some((structured, payload)) = structured_payload(&bytes) else {
            continue;
        };
        let read = |limits| {
            let context = &mut context_with(limits);
            read_payload(structured, payload, Storage::ZERO, context)?
                .fields
                .map(drop)
        };
        // A number field and its elements have the depth 0.
        let depth = match kind {
            "number-field" | "field-element" => 0,
            _ => depth_of(&value),
        };
        let exact = Limits::new()
            .with_max_nodes(cost.nodes)
            .with_max_storage_bytes(cost.bytes)
            .with_max_depth(depth);
        read(exact).unwrap();
        for (field, amount) in [
            (LimitField::Nodes, cost.nodes),
            (LimitField::StorageBytes, cost.bytes),
            (LimitField::Depth, depth),
        ] {
            if amount == 0 {
                continue;
            }
            let result = read(with_limit(exact, field, amount - 1));
            assert_eq!(exceeded_field(result), field, "{kind}");
        }
    }
}

/// The cost that the payload type of `value` gives.
fn cost_of_payload(value: &Value) -> Storage {
    fn of<T: AtomPayload + StorageCost>(value: &Value) -> Option<Storage> {
        value.downcast_atom::<T>().map(StorageCost::storage)
    }
    let costs = [
        value.as_truth().map(|_| Storage::new(1, 1)),
        of::<Binary64Value>(value),
        of::<Evidence>(value),
        of::<Assumptions>(value),
        of::<Term>(value),
        of::<DivremAnswer>(value),
        of::<GcdexAnswer>(value),
        of::<FunctionValue>(value),
        of::<QueryAnswer>(value),
        of::<SeriesExpansion>(value),
        of::<RealAlgebraic>(value),
        of::<ComplexAlgebraic>(value),
        of::<Precision>(value),
        of::<RealBallAnswer>(value),
        of::<ComplexBallAnswer>(value),
        of::<RoundedReal>(value),
        of::<ErasedPolynomial>(value),
        of::<NumberField>(value),
        of::<FieldElement>(value),
        of::<ComplexRoots>(value),
        of::<Factorization>(value),
        of::<MultivariateFactorization>(value),
        of::<SquarefreeDecomposition>(value),
        of::<PartialFractions>(value),
        of::<RationalFunction>(value),
        of::<MultivariatePolynomialAnswer>(value),
        of::<MultivariateDivision>(value),
        of::<RealRoots>(value),
        of::<RealSet>(value),
        of::<RealRelation>(value),
        of::<RootCount>(value),
        of::<MultivariateRing<Rationals>>(value),
    ];
    costs.into_iter().flatten().next().unwrap()
}

/// Whether the encoder or the decoder needs more storage for `value` than it
/// has: one that factors a polynomial or isolates roots does.
pub(super) fn computes(value: &Value) -> [bool; 2] {
    let over_field = value
        .downcast_atom::<ErasedPolynomial>()
        .is_some_and(|polynomial| polynomial.base_ring() == BaseScalarRing::NumberField);
    let in_decoder = matches!(
        value.descriptor().name(),
        "real-algebraic"
            | "algebraic-constant"
            | "complex-algebraic-constant"
            | "number-field"
            | "field-element"
            | "complex-roots"
            | "factorization"
            | "multivariate-factorization"
            | "squarefree"
            | "partial-fractions"
            | "rational-function"
            | "roots"
            | "real-set"
            | "relation"
    );
    // The encoder of this kind asks which root of all roots a real one is.
    let in_encoder = value.descriptor().name() == "complex-algebraic";
    [in_encoder, in_encoder || in_decoder || over_field]
}

#[test]
fn the_encoder_the_decoder_and_the_value_model_use_one_storage_cost() {
    let mut values: Vec<Value> = KINDS.iter().map(|kind| built(kind, false)).collect();
    values.extend([number(-7, 2), binary64(0)]);
    values.extend(polynomial_tests::constants());
    values.extend(answer_tests::edges());
    for value in values {
        let (cost, bytes) = (cost_of_payload(&value), encoded(&value));
        assert_eq!(value.storage(), cost, "{value:?}");
        let exact = Limits::new()
            .with_max_nodes(cost.nodes)
            .with_max_storage_bytes(cost.bytes);
        let [encoding, decoding] = computes(&value).map(|more| match more {
            true => Limits::new(),
            false => exact,
        });
        let written = encode_value(&value, &mut context_with(encoding)).unwrap();
        assert_eq!(written, bytes);
        let copy = decode_value(&bytes, &mut context_with(decoding)).unwrap();
        assert_eq!(copy.storage(), cost, "{value:?}");
        for (field, amount) in [
            (LimitField::Nodes, cost.nodes),
            (LimitField::StorageBytes, cost.bytes),
        ] {
            let short = with_limit(encoding, field, amount - 1);
            let result = encode_value(&value, &mut context_with(short));
            assert_eq!(exceeded_field(result), field, "{value:?}");
            let short = with_limit(decoding, field, amount - 1);
            let result = decode_value(&bytes, &mut context_with(short));
            assert_eq!(exceeded_field(result), field, "{value:?}");
        }
    }
}

/// The largest depth of a term of `value`, 0 without a term.
pub(super) fn depth_of(value: &Value) -> u64 {
    let terms = if let Some(term) = value.downcast_atom::<Term>() {
        vec![term]
    } else if let Some(answer) = value.downcast_atom::<DivremAnswer>() {
        vec![answer.quotient(), answer.remainder()]
    } else if let Some(answer) = value.downcast_atom::<GcdexAnswer>() {
        vec![answer.left(), answer.right(), answer.gcd()]
    } else if let Some(function) = value.downcast_atom::<FunctionValue>() {
        vec![function.term(), function.condition()]
    } else if let Some(answer) = value.downcast_atom::<QueryAnswer>() {
        answer.condition().into_iter().collect()
    } else if let Some(series) = value.downcast_atom::<SeriesExpansion>() {
        let source = series.source();
        let mut terms = vec![source.term(), source.condition()];
        terms.extend([series.center(), series.condition()]);
        terms.extend(series.coefficients().unwrap().iter().map(|(_, term)| term));
        terms
    } else if let Some(relation) = value.downcast_atom::<RealRelation>() {
        relation.residual().into_iter().collect()
    } else {
        Vec::new()
    };
    terms.iter().map(|term| term.depth()).max().unwrap_or(0)
}

#[test]
fn validation_ends_at_the_first_part_that_no_value_has() {
    // The symbol `pi` is rejected by its constructor, and the others by the
    // comparison with the bytes.
    let exponents = Limits::new().with_max_exponent(0);
    for rejected in ["1B 02 FF 70 69", DECIDED_PIECEWISE, SINE_OF_DECIDED] {
        for limits in [Limits::new(), exponents] {
            let bytes = sized("01 01", &format!("{rejected} {SUM}"));
            let result = decode_value(&bytes, &mut context_with(limits));
            assert_eq!(fault(result), FaultKind::InvalidEncoding);
        }
        let bytes = sized("01 01", &format!("{SUM} {rejected}"));
        let result = decode_value(&bytes, &mut context_with(exponents));
        assert_eq!(exceeded_field(result), LimitField::Exponent);
    }
}

#[test]
fn a_context_with_an_open_frame_decodes_as_one_with_smaller_limits() {
    // The formal statements are about a context that holds nothing. One that
    // holds a frame and a temporary behaves as if its two storage limits were
    // smaller by what it holds.
    let bytes = encoded(&value_of(
        "real-algebraic",
        real_root(&[(2, 1), (0, -2)], 1),
    ));
    let (frame_cost, reserved) = (Storage::new(3, 40), Storage::new(2, 9));
    let held = frame_cost.saturating_add(reserved);
    let mut outcomes = [0, 0];
    for amount in 0..400 {
        for field in [LimitField::Nodes, LimitField::StorageBytes] {
            let given = match field {
                LimitField::Nodes => held.nodes,
                _ => held.bytes,
            };
            let limits = with_limit(Limits::new(), field, given + amount);
            let context = &mut context_with(limits);
            let frame = context.enter_frame().unwrap();
            context.set_frame_cost(&frame, frame_cost).unwrap();
            let temporary = context.reserve(reserved).unwrap();
            let result = decode_value(&bytes, context);
            assert_eq!(context.retained(), held);
            context.release(temporary);
            context.leave_frame(frame);

            let smaller = with_limit(Limits::new(), field, amount);
            let expected = decode_value(&bytes, &mut context_with(smaller));
            outcomes[usize::from(result.is_ok())] += 1;
            match (result, expected) {
                (Ok(value), Ok(other)) => assert_same(&value, &other),
                (Err(error), Err(other)) => assert_eq!(error.kind(), other.kind()),
                (result, expected) => panic!("{amount}: {result:?}, {expected:?}"),
            }
        }
    }
    assert!(outcomes[0] > 0 && outcomes[1] > 0);
}

// ---------------------------------------------------------------------------
// Random inputs

/// A term of at most `depth` levels of random operations, or a symbol where the
/// operation has no value.
pub(super) fn random_term(random: &mut Sequence, depth: u32) -> Term {
    let context = &mut default_context();
    let leaf = |random: &mut Sequence| {
        let name = *random.pick(&["x", "y", "z_1", "alpha"]);
        match random.next_in(0, 4) {
            0 => term("pi"),
            1 => term("i"),
            2 => {
                let value = Rational::from(random.next_in(-300, 300));
                Term::number(value, &mut default_context()).unwrap()
            }
            _ => term(name),
        }
    };
    if depth == 0 {
        return leaf(random);
    }
    let operands: Vec<Term> = (0..random.next_in(1, 3))
        .map(|_| random_term(random, depth - 1))
        .collect();
    let built = match random.next_in(0, 8) {
        0 | 1 => Term::sum(&operands, context),
        2 | 3 => Term::product(&operands, context),
        4 => operands[0].power(random.next_in(-4, 4), context),
        5 => {
            let name = *random.pick(&["sin", "exp", "log", "sqrt", "abs", "atan"]);
            Term::call(name, &operands[..1], context)
        }
        6 => {
            let condition = random_condition(random, depth - 1);
            let other = random_term(random, depth - 1);
            Term::piecewise(&condition, &operands[0], &other, context)
        }
        7 => {
            let order = Rational::from(random.next_in(1, 5));
            let order = Term::number(order, context).unwrap();
            Term::derivative(&operands[0], "x", &order, context)
        }
        _ => {
            let names = ["b", "x", "y"];
            let bindings: Vec<(&str, Term)> = names.into_iter().zip(operands.clone()).collect();
            Term::substitute(&operands[0], &bindings, context)
        }
    };
    built.unwrap_or_else(|_| leaf(random))
}

/// A condition of at most `depth` levels of random connectives.
fn random_condition(random: &mut Sequence, depth: u32) -> Term {
    let context = &mut default_context();
    let left = random_term(random, depth.min(1));
    let right = random_term(random, 0);
    if depth == 0 || random.next_in(0, 1) == 0 {
        return match random.next_in(0, 2) {
            0 => Term::comparison(Relation::Lt, &left, &right, context).unwrap(),
            1 => Term::property("nonzero", &left, context).unwrap(),
            _ => Term::defined(&left, context).unwrap(),
        };
    }
    let operands = [
        random_condition(random, depth - 1),
        random_condition(random, depth - 1),
    ];
    match random.next_in(0, 2) {
        0 => Term::and(&operands, context).unwrap(),
        1 => Term::or(&operands, context).unwrap(),
        _ => Term::not(&operands[0], context).unwrap(),
    }
}

/// A random polynomial in `x` as an expanded term, whose leading term is
/// $x^3$.
fn random_monic(random: &mut Sequence) -> Term {
    let [square, linear, constant] = random_integers(random);
    term(&format!(
        "x^3 + ({square})*x^2 + ({linear})/3*x + ({constant})"
    ))
}

fn random_integers<const N: usize>(random: &mut Sequence) -> [i64; N] {
    std::array::from_fn(|_| random.next_in(-9, 9))
}

pub(super) fn random_scope(random: &mut Sequence) -> Assumptions {
    let mut scope = Assumptions::new();
    for name in ["x", "y", "a", "k_2"] {
        let property = *random.pick(&Property::ALL);
        let holds = random.next_in(0, 1) == 0;
        if let Ok(wider) = scope.with(name, property, holds, &mut default_context()) {
            scope = wider;
        }
    }
    scope
}

/// A random value of the kind `name`, or the fixed one when the random parts
/// give a value of another kind.
fn random_value(name: &str, random: &mut Sequence) -> Value {
    let [linear, constant] = random_integers(random);
    let cubic = [(3, 1), (1, linear), (0, constant)];
    let context = &mut default_context();
    match name {
        "term" => value_of(name, random_term(random, 3)),
        "divrem" => {
            let answer = DivremAnswer::from_parts(random_monic(random), term("2*x - 1"));
            value_of(name, answer)
        }
        "gcdex" => {
            let (left, right) = (random_monic(random), term("0"));
            value_of(
                name,
                GcdexAnswer::from_parts(left, right, random_monic(random)),
            )
        }
        "function-value" => {
            let (term, condition) = (random_term(random, 2), random_condition(random, 1));
            let value = FunctionValue::new(term, condition, random_scope(random), context);
            value_of(name, value.unwrap())
        }
        "query" => {
            let (truth, evidence) = *random.pick(&[
                (Truth::True, Evidence::Proved),
                (Truth::False, Evidence::Refuted),
                (Truth::Unknown, Evidence::NumericEvidence),
            ]);
            let condition = match random.next_in(0, 1) {
                0 => None,
                _ => Some(random_condition(random, 2)),
            };
            let answer = QueryAnswer::new(truth, evidence, condition, random_scope(random));
            value_of(name, answer.unwrap())
        }
        "series" => {
            let source = *random.pick(&["exp(2*x)", "x^(-2) + y*x", "sin(x)*x", "log(x)"]);
            series_value(
                &term(source),
                Assumptions::new(),
                random.next_in(0, 3) as u64,
            )
        }
        "real-algebraic" => value_of(name, real_root(&cubic, 0)),
        "complex-algebraic" => {
            let polynomial = [(3, 1), (1, 1), (0, constant.abs() + 1)];
            value_of(name, root(&polynomial, random.next_in(0, 2) as u64))
        }
        "assumption-scope" => value_of(name, random_scope(random)),
        "polynomial" | "number-field" | "field-element" => {
            polynomial_tests::random_value(name, random)
        }
        "complex-roots"
        | "factorization"
        | "multivariate-factorization"
        | "squarefree"
        | "partial-fractions"
        | "rational-function"
        | "multivariate-polynomial"
        | "multivariate-division"
        | "roots"
        | "real-set"
        | "relation"
        | "root-count"
        | "multivariate-ring" => answer_tests::random_value(name, random),
        "precision" | "real-ball" | "complex-ball" | "rounded-real" => {
            numeric_tests::random_value(name, random)
        }
        _ => {
            let wanted = find_kind(name).unwrap().tag();
            let found = (0..8)
                .map(|_| random_term_like(wanted, random))
                .find(|term| {
                    let (part, _) = TermPart::split(term).unwrap();
                    shape_byte(&part) == wanted
                });
            found.map_or_else(|| built(name, false), |term| value_of(name, term))
        }
    }
}

/// A random term that is likely to have the shape `wanted`.
fn random_term_like(wanted: u8, random: &mut Sequence) -> Term {
    let context = &mut default_context();
    let [linear, constant] = random_integers(random);
    let cubic = [(3, 1), (1, linear), (0, constant)];
    match wanted {
        REAL_ROOT_SHAPE => Term::from_real_algebraic(&real_root(&cubic, 0), context).unwrap(),
        COMPLEX_ROOT_SHAPE => {
            let index = random.next_in(0, 1) as u64;
            let polynomial = [(3, 1), (1, 1), (0, constant.abs() + 1)];
            Term::from_complex_algebraic(&root(&polynomial, index), context).unwrap()
        }
        CONDITION_SHAPE => random_condition(random, 2),
        _ => random_term(random, 3),
    }
}

#[test]
fn random_values_of_every_kind_round_trip_and_mutations_never_panic() {
    let mut random = Sequence::new(0x4B41_4C59_5854_4552);
    let mut accepted = 0;
    for index in 0..256 {
        let name = KINDS[index % KINDS.len()];
        if name == "truth" || name == "evidence" {
            // Two codes, whose bytes the examples and the tables cover.
            check_decoding(&encoded(&built(name, false)), random_limits(&mut random));
            continue;
        }
        let value = random_value(name, &mut random);
        let other = encoded(&built(KINDS[random.index(KINDS.len())], false));
        let bytes = encoded(&value);
        let changed = mutated(&bytes, &other, &mut random);
        let limits = random_limits(&mut random);
        case(
            format!("{index}: {name} {bytes:02X?} to {changed:02X?}"),
            || {
                check_round_trip(&value);
                check_decoding(&bytes, limits);
                check_decoding(&changed, limits);
                let context = &mut context_with(limits);
                if let Ok(value) = run(context, &|c: &mut Context| decode_value(&changed, c)) {
                    accepted += 1;
                    check_round_trip(&value);
                }
            },
        );
    }
    assert!(accepted < 64, "{accepted} of 256 mutations were accepted");
}
