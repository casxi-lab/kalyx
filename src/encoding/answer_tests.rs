//! Unit tests of the encodings of the results of the algebra, the lists of
//! roots, the real sets and the relations: the examples of the component
//! contract, the rejected inputs, and the values and the fields at the edge of
//! what each kind admits. The tests for each kind in
//! [`term_tests`](super::term_tests) and those of the limits in
//! [`term_boundary_tests`](super::term_boundary_tests) cover these kinds too.

use super::algebra::FactorizationFields;
use super::answers::read_fields;
use super::root_lists::ComplexRootFields;
use super::term_tests::{check_round_trip, hex, value_of};
use super::tests::{
    assert_rejected, context_with, decoded, default_context, encoded, exceeded_field, fault,
};
use super::*;
use crate::algebra::{FACTOR_MAX_PRIMES, Factorization, factor_univariate};
use crate::coefficient::Rationals;
use crate::context::Storage;
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::real_roots::isolate_complex_roots;
use crate::test_support::Sequence;
use crate::{Limits, Settled, parse};

// ---------------------------------------------------------------------------
// Values

fn line() -> PolynomialRing<Rationals> {
    PolynomialRing::new(Rationals, "x", &mut default_context()).unwrap()
}

/// The polynomial in `x` that `source` spells.
fn expand(source: &str) -> Polynomial<Rationals> {
    let context = &mut default_context();
    let term = parse(source, context).unwrap();
    line().expand(&term, context).unwrap()
}

/// The sum or the product of the polynomials that `sources` spell, the last one
/// first when `reversed` says so.
fn combined(sources: &[&str], as_product: bool, reversed: bool) -> Polynomial<Rationals> {
    let (ring, context) = (line(), &mut default_context());
    let mut parts: Vec<Polynomial<Rationals>> = sources.iter().map(|part| expand(part)).collect();
    if reversed {
        parts.reverse();
    }
    let mut result = parts.remove(0);
    for part in parts {
        result = match as_product {
            true => ring.multiply(&result, &part, context).unwrap(),
            false => ring.add(&result, &part, context).unwrap(),
        };
    }
    result
}

fn complex_roots_of(polynomial: &Polynomial<Rationals>) -> Value {
    let roots = isolate_complex_roots(&line(), polynomial, &mut default_context());
    value_of("complex-roots", roots.unwrap())
}

pub(super) fn complex_roots(source: &str) -> Value {
    complex_roots_of(&expand(source))
}

fn settled<T>(result: Result<Settled<T>>) -> T {
    let Settled::Value(value) = result.unwrap() else {
        panic!("the search gave up");
    };
    value
}

fn factorization_of(polynomial: &Polynomial<Rationals>) -> Value {
    let factors = factor_univariate(&line(), polynomial, &mut default_context());
    value_of("factorization", settled(factors))
}

fn factorization(source: &str) -> Value {
    factorization_of(&expand(source))
}

/// A value of the kind `name` that is built in one of two orders. The value is
/// the same for both.
pub(super) fn built(name: &str, reversed: bool) -> Value {
    match name {
        "complex-roots" => complex_roots_of(&combined(
            &["x^4", "-2*x^3", "2*x^2", "-2*x", "1"],
            false,
            reversed,
        )),
        "factorization" => {
            let factors = ["3", "x - 1", "x - 1", "x^2 + 1"];
            factorization_of(&combined(&factors, true, reversed))
        }
        _ => panic!("no value of the kind {name}"),
    }
}

/// Values without the parts that the values of [`built`] have: lists and sets
/// without an entry, and polynomials that are 0 or constant.
pub(super) fn edges() -> Vec<Value> {
    vec![complex_roots("3"), factorization("0"), factorization("3")]
}

/// A random value of the kind `name`.
pub(super) fn random_value(name: &str, random: &mut Sequence) -> Value {
    let [a, b, c] = std::array::from_fn(|_| random.next_in(-5, 5));
    let positive = b.abs() + 1;
    match name {
        "complex-roots" => complex_roots(&format!("(x - {positive})*(x^2 + ({a})*x + 15 + ({c}))")),
        "factorization" => factorization(&format!("{positive}*(x + ({a}))^2*(x^2 + ({c}))")),
        _ => panic!("no value of the kind {name}"),
    }
}

// ---------------------------------------------------------------------------
// Bytes

/// The digits of `value` to the base 255 from the lowest one, and the end byte.
fn uint(mut value: u64) -> Vec<u8> {
    let mut bytes = Vec::new();
    while value > 0 {
        bytes.push((value % 255) as u8);
        value /= 255;
    }
    bytes.push(0xFF);
    bytes
}

/// An integer as a fraction over 1.
fn whole(value: i64) -> Vec<u8> {
    let sign = u8::from(value < 0);
    [&[sign][..], &uint(value.unsigned_abs()), &uint(1)].concat()
}

fn name(text: &str) -> Vec<u8> {
    [&uint(text.len() as u64)[..], text.as_bytes()].concat()
}

/// The root `index` of the monic polynomial of the degree `degree` with these
/// lower terms.
fn number(degree: u64, lower: &[(u64, i64)], index: u64) -> Vec<u8> {
    let mut bytes = [uint(degree), uint(lower.len() as u64)].concat();
    for (degree, coefficient) in lower {
        bytes.extend(uint(*degree));
        bytes.extend(whole(*coefficient));
    }
    bytes.extend(uint(index));
    bytes
}

/// The version, `head`, and the length of `fields` and the fields.
fn message(head: &[u8], fields: &[Vec<u8>]) -> Vec<u8> {
    let payload = fields.concat();
    [&[0x01], head, &uint(payload.len() as u64), &payload].concat()
}

/// A list of complex roots in `x` of these multiplicities and numbers.
fn complex_list(entries: &[(u64, Vec<u8>)]) -> Vec<u8> {
    let mut fields = vec![name("x"), uint(entries.len() as u64)];
    for (multiplicity, number) in entries {
        fields.extend([uint(*multiplicity), number.clone()]);
    }
    message(&[0x12], &fields)
}

/// A polynomial with these `(degree, coefficient)` pairs.
fn terms(pairs: &[(u64, i64)]) -> Vec<u8> {
    let mut bytes = uint(pairs.len() as u64);
    for (degree, coefficient) in pairs {
        bytes.extend(uint(*degree));
        bytes.extend(whole(*coefficient));
    }
    bytes
}

/// The factors with these multiplicities and pairs of a polynomial in `x`, in a
/// payload of the kind `tag`.
fn factor_list(tag: u8, leading: i64, factors: &[(u64, &[(u64, i64)])]) -> Vec<u8> {
    let mut fields = vec![name("x"), whole(leading), uint(factors.len() as u64)];
    for (multiplicity, pairs) in factors {
        fields.extend([uint(*multiplicity), terms(pairs)]);
    }
    message(&[tag], &fields)
}

/// Reads the fields of `bytes`, the encoding of one of the kinds of this module,
/// and does not validate them again.
fn read_only(bytes: &[u8], context: &mut Context) -> Result<()> {
    let mut reader = Reader::new(&bytes[2..]);
    let length = reader.size(LimitField::InputBytes, context)?;
    let payload = reader.take(length)?;
    match bytes[1] {
        0x07 => read_fields::<FactorizationFields>(payload, context).map(drop),
        0x12 => read_fields::<ComplexRootFields>(payload, context).map(drop),
        tag => panic!("the tag {tag:02X} is of another module"),
    }
}

/// Checks that no value has the fields of any input, although each can be read.
fn assert_rejected_last(inputs: &[(&str, Vec<u8>)]) {
    for (reason, bytes) in inputs {
        let read = read_only(bytes, &mut default_context());
        assert!(read.is_ok(), "{reason}: {read:?}");
        let result = decode_value(bytes, &mut default_context());
        assert_eq!(fault(result), FaultKind::InvalidEncoding, "{reason}");
    }
}

/// Checks that every input has a field that is rejected where it is read.
fn assert_rejected_while_reading(inputs: &[(&str, Vec<u8>)]) {
    for (reason, bytes) in inputs {
        let read = read_only(bytes, &mut default_context());
        assert_eq!(fault(read), FaultKind::InvalidEncoding, "{reason}");
        assert_rejected(bytes, FaultKind::InvalidEncoding);
    }
}

/// Checks that `bytes` encode a value and are its encoding.
fn assert_accepted(bytes: &[u8]) -> Value {
    let value = decoded(bytes);
    assert_eq!(encoded(&value), bytes);
    check_round_trip(&value);
    value
}

// ---------------------------------------------------------------------------
// The examples of the contract

/// A value, its encoding, and its cost in nodes and bytes where it does not
/// depend on isolating data.
type Example = (Value, &'static str, Option<(u64, u64)>);

fn examples() -> Vec<Example> {
    vec![
        (
            factorization("3*(x - 1)^2*(x + 1)"),
            "01 07 2C FF 01 FF 78 00 03 FF 01 FF 02 FF 02 FF 02 FF FF 01 01 FF 01 FF 01 FF 00 01 \
             FF 01 FF 01 FF 02 FF FF 00 01 FF 01 FF 01 FF 00 01 FF 01 FF",
            Some((13, 55)),
        ),
        (
            complex_roots("x^2*(x^2 + 1)"),
            "01 12 26 FF 01 FF 78 03 FF 01 FF 02 FF 01 FF FF 00 01 FF 01 FF FF 02 FF 01 FF FF FF \
             01 FF 02 FF 01 FF FF 00 01 FF 01 FF 01 FF",
            None,
        ),
    ]
}

#[test]
fn the_examples_of_the_contract_have_their_bytes_and_costs() {
    for (value, bytes, cost) in examples() {
        let bytes = hex(bytes);
        assert_eq!(encoded(&value), bytes, "{value:?}");
        check_round_trip(&value);
        let Some((nodes, storage)) = cost else {
            continue;
        };
        assert_eq!(value.storage(), Storage::new(nodes, storage), "{value:?}");
        // The fields alone reach this cost.
        let exact = Limits::new()
            .with_max_nodes(nodes)
            .with_max_storage_bytes(storage);
        read_only(&bytes, &mut context_with(exact)).unwrap();
        for (limits, field) in [
            (exact.with_max_nodes(nodes - 1), LimitField::Nodes),
            (
                exact.with_max_storage_bytes(storage - 1),
                LimitField::StorageBytes,
            ),
        ] {
            let result = read_only(&bytes, &mut context_with(limits));
            assert_eq!(exceeded_field(result), field, "{value:?}");
        }
    }
}

/// Bytes, limits that are not the default ones, and the limit that is exceeded,
/// if it is not `InvalidEncoding`.
type RejectedExample = (&'static str, Limits, Option<LimitField>);

fn rejected_examples() -> Vec<RejectedExample> {
    let defaults = Limits::new();
    let no_frame = defaults.with_max_frames(0);
    vec![
        (
            "01 07 1B FF 01 FF 78 00 01 FF 01 FF 01 FF 01 FF 02 FF FF 01 01 FF 01 FF 02 FF 00 01 \
             FF 01 FF",
            defaults,
            None,
        ),
        (
            "01 07 1B FF 01 FF 78 00 01 FF 01 FF 01 FF 01 FF 02 FF FF 01 01 FF 01 FF 02 FF 00 01 \
             FF 01 FF",
            no_frame,
            Some(LimitField::Frames),
        ),
        (
            "01 12 13 FF 01 FF 78 01 FF 01 FF 02 FF 01 FF FF 00 01 FF 01 FF 01 FF",
            defaults,
            None,
        ),
        (
            "01 12 13 FF 01 FF 78 01 FF 01 FF 02 FF 01 FF FF 00 01 FF 01 FF 01 FF",
            no_frame,
            None,
        ),
    ]
}

#[test]
fn the_rejected_examples_of_the_contract_are_rejected() {
    for (bytes, limits, exceeded) in rejected_examples() {
        let result = decode_value(&hex(bytes), &mut context_with(limits));
        match exceeded {
            Some(field) => assert_eq!(exceeded_field(result), field, "{bytes}"),
            None => assert_eq!(fault(result), FaultKind::InvalidEncoding, "{bytes}"),
        }
    }
}

#[test]
fn a_reserved_name_is_rejected_before_anything_is_factored() {
    let no_frame = Limits::new().with_max_frames(0);
    let square = number(2, &[(0, 1)], 0);
    let root = number(2, &[(0, 1)], 1);
    let inputs = |name: Vec<u8>| {
        vec![
            message(
                &[0x12],
                &[
                    name.clone(),
                    uint(2),
                    uint(1),
                    square.clone(),
                    uint(1),
                    root.clone(),
                ],
            ),
            message(
                &[0x07],
                &[
                    name.clone(),
                    whole(1),
                    uint(1),
                    uint(1),
                    terms(&[(0, 1), (2, 1)]),
                ],
            ),
        ]
    };
    for (bytes, reserved) in inputs(name("ab")).iter().zip(inputs(name("pi"))) {
        assert_accepted(bytes);
        let result = decode_value(bytes, &mut context_with(no_frame));
        assert_eq!(exceeded_field(result), LimitField::Frames, "{bytes:02X?}");
        for limits in [Limits::new(), no_frame] {
            read_only(&reserved, &mut context_with(limits)).unwrap();
            let result = decode_value(&reserved, &mut context_with(limits));
            assert_eq!(fault(result), FaultKind::InvalidEncoding, "{reserved:02X?}");
        }
    }
}

// ---------------------------------------------------------------------------
// Lists of complex roots

/// The number `index` among the roots of $x^2 + 1$.
fn unit(index: u64) -> Vec<u8> {
    number(2, &[(0, 1)], index)
}

#[test]
fn a_list_of_complex_roots_that_isolation_does_not_give_is_rejected() {
    let zero = number(1, &[], 0);
    assert_accepted(&complex_list(&[
        (1, unit(0)),
        (2, zero.clone()),
        (1, unit(1)),
    ]));
    assert_accepted(&complex_list(&[]));
    let inputs = [
        (
            "one index twice",
            complex_list(&[(1, unit(0)), (1, unit(0))]),
        ),
        (
            "an index of no root",
            complex_list(&[(1, unit(0)), (1, unit(2))]),
        ),
        (
            "roots out of order",
            complex_list(&[(1, unit(1)), (1, unit(0))]),
        ),
        (
            "polynomials out of order",
            complex_list(&[(1, zero.clone()), (1, unit(0)), (1, unit(1))]),
        ),
        (
            "two multiplicities of one polynomial",
            complex_list(&[(1, unit(0)), (2, unit(1))]),
        ),
        (
            "a rational root twice",
            complex_list(&[(1, zero.clone()), (1, zero)]),
        ),
        (
            "the reducible polynomial x^2 - 1",
            complex_list(&[(1, number(2, &[(0, -1)], 0)), (1, number(2, &[(0, -1)], 1))]),
        ),
        (
            "a root more than the polynomial has",
            complex_list(&[(1, unit(0)), (1, unit(1)), (1, unit(1))]),
        ),
    ];
    assert_rejected_last(&inputs);
    let multiplicity = complex_list(&[(0, unit(0)), (1, unit(1))]);
    assert_rejected(&multiplicity, FaultKind::InvalidEncoding);
}

#[test]
fn degrees_whose_sum_has_no_64_bits_are_those_of_no_list() {
    let degree = i64::MAX as u64;
    let wide = |constant| (1, number(degree, &[(0, constant)], 0));
    let bytes = complex_list(&[wide(1), wide(2), wide(3)]);
    let limits = Limits::new().with_max_exponent(u64::MAX);
    let result = decode_value(&bytes, &mut context_with(limits));
    assert_eq!(fault(result), FaultKind::InvalidEncoding);
}

#[test]
fn a_list_with_real_and_other_roots_of_several_polynomials_round_trips() {
    // Two nonreal roots of $x^3 - 2$ stand before the real one, and the boxes of
    // the last three have to be separated from each other.
    for source in [
        "(x^3 - 2)*(x - 1)^3",
        "(x^3 - 2)*(x^2 - 2)",
        "(x^2 + 1)*(x^2 + 101/100)",
        "(x^2 + 1)*(x^2 + x + 1)*(x + 1/2)",
        "(x^2 - 2)*(100*x^2 - 199)",
    ] {
        let value = complex_roots(source);
        check_round_trip(&value);
    }
    assert_eq!(
        encoded(&complex_roots("x^3 - 2")),
        complex_list(&[0, 1, 2].map(|index| (1, number(3, &[(0, -2)], index)))),
    );
}

#[test]
fn a_list_of_equal_real_parts_costs_the_same_on_both_sides_of_the_integer_limit() {
    let bytes = encoded(&complex_roots("(x^2 - 1000)*(x^2 + 1000)"));
    let outcomes = [95, 96, 4096].map(|bits| {
        let context = &mut context_with(Limits::new().with_max_integer_bits(bits));
        let value = decode_value(&bytes, context).unwrap();
        (value.storage(), context.work_used())
    });
    assert_eq!(outcomes, [outcomes[2]; 3]);
}

// ---------------------------------------------------------------------------
// Factorizations and square-free decompositions

const X: &[(u64, i64)] = &[(1, 1)];
const X_PLUS_1: &[(u64, i64)] = &[(0, 1), (1, 1)];

#[test]
fn a_factorization_without_a_factor_counts_the_name_of_its_variable() {
    for (source, leading) in [("0", 0), ("3", 3)] {
        for (tag, value) in [(0x07, factorization(source))] {
            assert_eq!(encoded(&value), factor_list(tag, leading, &[]));
            let number = Rational::from(leading).storage();
            let cost = Storage::new(number.nodes, number.bytes + 1);
            assert_eq!(value.storage(), cost);
            check_round_trip(&value);
        }
    }
}

#[test]
fn factors_that_are_not_canonical_or_not_irreducible_are_rejected() {
    let list = |factors| factor_list(0x07, 1, factors);
    assert_accepted(&list(&[(2, X), (1, X_PLUS_1)]));
    let inputs = [
        ("factors out of order", list(&[(1, X_PLUS_1), (2, X)])),
        ("a factor twice", list(&[(1, X), (1, X)])),
        ("the square of a factor", list(&[(1, &[(2, 1)])])),
        (
            "the product of two quadratic factors",
            list(&[(1, &[(0, 4), (4, 1)])]),
        ),
    ];
    assert_rejected_last(&inputs);
}

#[test]
fn a_factor_that_is_not_monic_or_constant_is_rejected_where_it_is_read() {
    for tag in [0x07] {
        let list = |factors| factor_list(tag, 1, factors);
        assert_rejected_while_reading(&[
            ("the multiplicity 0", list(&[(0, X)])),
            ("the leading coefficient 2", list(&[(1, &[(0, 1), (1, 2)])])),
            ("the factor 1", list(&[(1, &[(0, 1)])])),
            ("the factor 0", list(&[(1, &[])])),
            ("degrees out of order", list(&[(1, &[(1, 1), (0, 1)])])),
            ("a factor of 0", factor_list(tag, 0, &[(1, X)])),
        ]);
    }
}

#[test]
fn a_factor_whose_factorization_gives_up_is_not_known_to_be_irreducible() {
    // $x^5 - 2$ needs the fifth prime.
    let (ring, factor) = (line(), expand("x^5 - 2"));
    let built = |max_primes| {
        let (leading, context) = (Rational::from(1_i64), &mut default_context());
        let factors = std::slice::from_ref(&factor);
        Factorization::from_factors(&ring, leading, &[1], factors, max_primes, context).unwrap()
    };
    assert!(built(4).is_none());
    assert!(built(FACTOR_MAX_PRIMES).is_some());
    check_round_trip(&factorization("x^5 - 2"));
}
