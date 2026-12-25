//! Unit tests of the encodings of the erased polynomials and of the number
//! fields with their elements: the examples of the component contract and of
//! the formal specification, one encoding for each value over every coefficient
//! ring, the rejected inputs, and the order of the checks.

use std::convert::Infallible;

use super::term_tests::{check_round_trip, hex, ordered, value_of};
use super::tests::{
    assert_rejected, assert_same, context_with, decoded, default_context, encoded, exceeded_field,
    fault, rational,
};
use super::*;
use crate::algebra::factor_univariate;
use crate::coefficient::{
    CoefficientRing, Integers, NumberField, NumberFieldElement, PrimeField, Rationals, ResidueRing,
};
use crate::context::Storage;
use crate::number::Integer;
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::real_roots::FieldElement;
use crate::test_support::Sequence;
use crate::value::BaseScalarRing;
use crate::{Limits, Settled};

/// The sum of these terms of `ring`, added in this order.
fn sum_of<K>(ring: &PolynomialRing<K>, terms: &[(u64, K::Element)]) -> Polynomial<K>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let context = &mut default_context();
    let x = ring.generator(context).unwrap();
    let mut sum = ring.zero(context).unwrap();
    for (degree, coefficient) in terms {
        let power = ring.power(&x, *degree, context).unwrap();
        let coefficient = ring.constant(coefficient, context).unwrap();
        let monomial = ring.multiply(&coefficient, &power, context).unwrap();
        sum = ring.add(&sum, &monomial, context).unwrap();
    }
    sum
}

/// The ring in the variable `name` over `ring`.
fn over<K: CoefficientRing>(ring: K, name: &str) -> PolynomialRing<K> {
    PolynomialRing::new(ring, name, &mut default_context()).unwrap()
}

/// The coefficient `value` as an element of `ring`.
fn image<K: CoefficientRing>(ring: &K, value: i64) -> K::Element {
    ring.from_integer(&Integer::from(value), &mut default_context())
        .unwrap()
}

/// These `(degree, coefficient)` pairs as terms over `ring`.
fn terms_over<K: CoefficientRing>(ring: &K, pairs: &[(u64, i64)]) -> Vec<(u64, K::Element)> {
    let terms = pairs.iter();
    terms.map(|(k, c)| (*k, image(ring, *c))).collect()
}

/// The number field of the polynomial with these terms, added in this order in
/// the variable `name`.
pub(super) fn field(name: &str, pairs: &[(u64, i64)], embedding: Option<u64>) -> NumberField {
    let context = &mut default_context();
    let ring = over(Rationals, name);
    let polynomial = sum_of(&ring, &terms_over(&Rationals, pairs));
    let Settled::Value(factors) = factor_univariate(&ring, &polynomial, context).unwrap() else {
        panic!("the factorization gave up");
    };
    let [only] = factors.factors() else {
        panic!("a reducible polynomial");
    };
    match embedding {
        None => NumberField::new(only.certificate(), context),
        Some(index) => NumberField::with_embedding(only.certificate(), index, context),
    }
    .unwrap()
}

const SQUARE_ROOT_OF_TWO: [(u64, i64); 2] = [(2, 1), (0, -2)];

/// $\mathbb{Q}(\sqrt 2)$ with the embedding of the generator as $\sqrt 2$.
fn root_two() -> NumberField {
    field("x", &SQUARE_ROOT_OF_TWO, Some(1))
}

/// The element of `field` with these terms in the generator, added in this
/// order.
fn element(field: &NumberField, pairs: &[(u64, i64)]) -> NumberFieldElement {
    let remainder = sum_of(&over(Rationals, "a"), &terms_over(&Rationals, pairs));
    let context = &mut default_context();
    field.from_polynomial(&remainder, context).unwrap()
}

pub(super) fn field_value(field: NumberField) -> Value {
    value_of("number-field", field)
}

pub(super) fn element_value(field: &NumberField, pairs: &[(u64, i64)]) -> Value {
    let paired = FieldElement::new(field.clone(), element(field, pairs), &mut default_context());
    value_of("field-element", paired.unwrap())
}

fn erased(polynomial: Result<ErasedPolynomial>) -> Value {
    value_of("polynomial", polynomial.unwrap())
}

/// The polynomial over `ring` in the variable `name` with these terms, added in
/// this order; over the number field the coefficient of a term $c x^k$ is
/// $c + k a$.
pub(super) fn polynomial(ring: BaseScalarRing, name: &str, pairs: &[(u64, i64)]) -> Value {
    let context = &mut default_context();
    erased(match ring {
        BaseScalarRing::Rationals => {
            let ring = over(Rationals, name);
            let sum = sum_of(&ring, &terms_over(&Rationals, pairs));
            ErasedPolynomial::from_rationals(ring, sum, context)
        }
        BaseScalarRing::PrimeField => {
            let field = PrimeField::new(7, context).unwrap();
            let sum = sum_of(&over(field, name), &terms_over(&field, pairs));
            ErasedPolynomial::from_prime_field(over(field, name), sum, context)
        }
        BaseScalarRing::NumberField => {
            let field = root_two();
            let ring = over(field.clone(), name);
            let terms = pairs.iter();
            let terms = terms.map(|(k, c)| (*k, element(&field, &[(0, *c), (1, *k as i64)])));
            let sum = sum_of(&ring, &terms.collect::<Vec<_>>());
            ErasedPolynomial::from_number_field(ring, sum, context)
        }
        BaseScalarRing::Integers => {
            let sum = sum_of(&over(Integers, name), &terms_over(&Integers, pairs));
            ErasedPolynomial::from_integers(over(Integers, name), sum, context)
        }
        BaseScalarRing::ResidueRing => {
            let residues = ResidueRing::new(&Integer::from(6_i64), context).unwrap();
            let ring = over(residues.clone(), name);
            let sum = sum_of(&ring, &terms_over(&residues, pairs));
            ErasedPolynomial::from_residue_ring(ring, sum, context)
        }
    })
}

/// The zero polynomial and a constant one over each ring.
pub(super) fn constants() -> Vec<Value> {
    let constant = |ring| [&[][..], &[(0, 5)]].map(|pairs| polynomial(ring, "x", pairs));
    BaseScalarRing::ALL.into_iter().flat_map(constant).collect()
}

/// $(2a + 1) x^2 + (a - 3) x + 2$ over $\mathbb{Q}(\sqrt 2)$, three terms with
/// coefficients of every form.
pub(super) fn three_terms() -> Value {
    polynomial(BaseScalarRing::NumberField, "x", &[(2, 1), (1, -3), (0, 2)])
}

/// A value of the kind `name` whose terms are added in one of two orders.
pub(super) fn built(name: &str, reversed: bool) -> Value {
    match name {
        "polynomial" => {
            let terms = ordered(&[(2, 1), (1, -3), (0, 2)], reversed);
            polynomial(BaseScalarRing::NumberField, "x", &terms)
        }
        "number-field" => {
            let terms = ordered(&[(3, 1), (1, -1), (0, -1)], reversed);
            field_value(field("x", &terms, Some(2)))
        }
        "field-element" => {
            let field = field("x", &[(3, 1), (1, -1), (0, -1)], Some(0));
            let terms = ordered(&[(0, -2), (1, 3), (2, 1)], reversed);
            element_value(&field, &terms)
        }
        _ => panic!("no value of the kind {name}"),
    }
}

/// A random value of the kind `name`.
pub(super) fn random_value(name: &str, random: &mut Sequence) -> Value {
    let pairs: Vec<(u64, i64)> = (0..random.next_in(0, 4))
        .map(|_| (random.next_in(0, 40) as u64, random.next_in(-400, 400)))
        .collect();
    // $x^3 - 3 c x - 3$ is irreducible by the criterion of Eisenstein.
    let linear = -3 * random.next_in(-9, 9);
    let embedding = match random.next_in(0, 3) {
        3 => None,
        index => Some(index as u64),
    };
    let cubic = field("x", &[(3, 1), (1, linear), (0, -3)], embedding);
    match name {
        "polynomial" => {
            let ring = *random.pick(&BaseScalarRing::ALL);
            polynomial(ring, random.pick(&["x", "y_1", "gamma"]), &pairs)
        }
        "number-field" => field_value(cubic),
        "field-element" => {
            let low: Vec<(u64, i64)> = pairs.iter().map(|(k, c)| (k % 5, *c)).collect();
            element_value(&cubic, &low)
        }
        _ => panic!("no value of the kind {name}"),
    }
}

// ---------------------------------------------------------------------------
// Examples

/// Checks the bytes, the cost and the round trip of `value`.
fn check_example(value: &Value, bytes: &str, cost: (u64, u64)) {
    assert_eq!(encoded(value), hex(bytes), "{value:?}");
    assert_eq!(value.storage(), Storage::new(cost.0, cost.1), "{value:?}");
    check_round_trip(value);
}

#[test]
fn number_fields_have_the_bytes_and_the_costs_of_the_contract() {
    check_example(
        &field_value(root_two()),
        "01 15 0D FF 02 FF 01 FF FF 01 02 FF 01 FF 01 01 FF",
        (8, 35),
    );
    check_example(
        &field_value(field("x", &[(2, 1), (0, 1)], None)),
        "01 15 0B FF 02 FF 01 FF FF 00 01 FF 01 FF 00",
        (7, 29),
    );
    check_example(
        &element_value(&root_two(), &[(0, 1), (1, 1)]),
        "01 16 1C FF 02 FF 01 FF FF 01 02 FF 01 FF 01 01 FF 02 FF FF 00 01 FF 01 FF 01 FF 00 01 \
         FF 01 FF",
        (14, 58),
    );
    // The element 0 costs $(1, 4)$, and a constant names the generator once.
    check_example(
        &element_value(&root_two(), &[]),
        "01 16 0E FF 02 FF 01 FF FF 01 02 FF 01 FF 01 01 FF FF",
        (10, 43),
    );
    check_example(
        &element_value(&root_two(), &[(0, 3)]),
        "01 16 15 FF 02 FF 01 FF FF 01 02 FF 01 FF 01 01 FF 01 FF FF 00 03 FF 01 FF",
        (10, 46),
    );
}

#[test]
fn a_field_of_degree_one_has_its_generator_as_a_constant() {
    // $x - 5$, whose only embedding is 0.
    let rational = field("x", &[(1, 1), (0, -5)], Some(0));
    check_round_trip(&field_value(rational.clone()));
    check_round_trip(&element_value(&rational, &[(0, -7)]));
    check_round_trip(&element_value(&rational, &[]));
    let no_frame = &mut context_with(Limits::new().with_max_frames(0));
    decode_value(&encoded(&field_value(rational)), no_frame).unwrap();
}

#[test]
fn zero_and_constant_polynomials_charge_the_name_of_their_variable() {
    let named = |pairs: &[(u64, i64)]| polynomial(BaseScalarRing::Rationals, "abc", pairs);
    check_example(&named(&[]), "01 4E 00 03 FF 61 62 63 FF", (1, 7));
    check_example(
        &named(&[(0, 3)]),
        "01 4E 00 03 FF 61 62 63 01 FF FF 00 03 FF 01 FF",
        (1, 9),
    );
    for (ring, header, cost) in [
        (BaseScalarRing::Integers, "03", (1, 5)),
        (BaseScalarRing::PrimeField, "01 07 FF", (2, 12)),
        (BaseScalarRing::ResidueRing, "04 06 FF", (2, 12)),
        (
            BaseScalarRing::NumberField,
            "02 02 FF 01 FF FF 01 02 FF 01 FF 01 01 FF",
            (9, 40),
        ),
    ] {
        let zero = polynomial(ring, "x", &[]);
        check_example(&zero, &format!("01 4E {header} 01 FF 78 FF"), cost);
        check_round_trip(&polynomial(ring, "x", &[(0, 5)]));
    }
}

#[test]
fn every_coefficient_ring_has_one_encoding_and_round_trips() {
    let pairs = [(0, 4), (1, -2), (5, 1), (300, 11)];
    for ring in BaseScalarRing::ALL {
        let forward = polynomial(ring, "x", &pairs);
        let backward = polynomial(ring, "x", &ordered(&pairs, true));
        assert_same(&forward, &backward);
        assert_eq!(encoded(&forward), encoded(&backward));
        check_round_trip(&forward);
    }
}

#[test]
fn residues_are_written_as_the_least_nonnegative_ones() {
    // -4 is 3 modulo 7 and 2 modulo 6, and 13 is 6 modulo 7 and 1 modulo 6.
    let pairs = [(0, -4), (2, 13)];
    assert_eq!(
        encoded(&polynomial(BaseScalarRing::PrimeField, "x", &pairs)),
        hex("01 4E 01 07 FF 01 FF 78 02 FF FF 03 FF 02 FF 06 FF"),
    );
    assert_eq!(
        encoded(&polynomial(BaseScalarRing::ResidueRing, "x", &pairs)),
        hex("01 4E 04 06 FF 01 FF 78 02 FF FF 02 FF 02 FF 01 FF"),
    );
}

#[test]
fn the_residues_modulo_one_have_the_zero_polynomial_only() {
    let context = &mut default_context();
    let ring = over(
        ResidueRing::new(&Integer::from(1_i64), context).unwrap(),
        "x",
    );
    let zero = ring.zero(context).unwrap();
    let value = erased(ErasedPolynomial::from_residue_ring(ring, zero, context));
    check_example(&value, "01 4E 04 01 FF 01 FF 78 FF", (2, 10));
    let term = hex("01 4E 04 01 FF 01 FF 78 01 FF FF 01 FF");
    assert_rejected(&term, FaultKind::InvalidEncoding);
    let modulus_zero = hex("01 4E 04 FF 01 FF 78 FF");
    assert_rejected(&modulus_zero, FaultKind::InvalidEncoding);
}

#[test]
fn an_embedding_index_counts_all_roots_and_changes_the_encoding() {
    // $x^3 - 2$ has one real root, the last one of all three.
    let cubic = [(3, 1), (0, -2)];
    let mut seen = Vec::new();
    for embedding in [None, Some(0), Some(1), Some(2)] {
        let value = field_value(field("x", &cubic, embedding));
        let bytes = encoded(&value);
        let end = match embedding {
            None => vec![0x00],
            Some(0) => vec![0x01, 0xFF],
            Some(index) => vec![0x01, index as u8, 0xFF],
        };
        assert!(bytes.ends_with(&end), "{bytes:02X?}");
        assert!(!seen.contains(&bytes));
        check_round_trip(&value);
        seen.push(bytes);
    }
}

#[test]
fn the_name_of_the_generator_is_always_a_and_is_not_encoded() {
    let fields = ["x", "theta"].map(|name| field(name, &SQUARE_ROOT_OF_TWO, Some(1)));
    let [left, right] = fields.each_ref().map(|field| field_value(field.clone()));
    assert_same(&left, &right);
    assert_eq!(encoded(&left), encoded(&right));
    let [left, right] = fields.map(|field| element_value(&field, &[(1, 1)]));
    assert_eq!(encoded(&left), encoded(&right));

    let copy = decoded(&encoded(&right));
    let element = copy.downcast_atom::<FieldElement>().unwrap();
    let context = &mut default_context();
    let generator = element.field().generator(context).unwrap();
    assert_eq!(generator.degrees(), [1]);
    let text = copy.display(context).unwrap();
    assert_eq!(text, "field_element(field(-2 + x^2, 1), a)");
}

// ---------------------------------------------------------------------------
// Rejected inputs

#[test]
fn a_zero_coefficient_is_rejected_over_every_ring() {
    for bytes in [
        "01 4E 00 01 FF 78 01 FF 01 FF 00 FF 01 FF",
        "01 4E 01 07 FF 01 FF 78 01 FF 01 FF FF",
        // An element without terms, and one with the term 0.
        "01 4E 02 02 FF 01 FF FF 01 02 FF 01 FF 01 01 FF 01 FF 78 01 FF 01 FF FF",
        "01 4E 02 02 FF 01 FF FF 01 02 FF 01 FF 01 01 FF 01 FF 78 01 FF 01 FF 01 FF FF 00 FF 01 \
         FF",
        "01 4E 03 01 FF 78 01 FF 01 FF 00 FF",
        "01 4E 04 06 FF 01 FF 78 01 FF 01 FF FF",
    ] {
        assert_rejected(&hex(bytes), FaultKind::InvalidEncoding);
    }
}

#[test]
fn a_repeated_or_descending_degree_is_rejected() {
    for bytes in [
        "01 4E 03 01 FF 78 02 FF 01 FF 00 01 FF 01 FF 00 01 FF",
        "01 4E 03 01 FF 78 02 FF 02 FF 00 01 FF 01 FF 00 01 FF",
        // In a coefficient over a number field, and in an element of one.
        "01 4E 02 02 FF 01 FF FF 01 02 FF 01 FF 01 01 FF 01 FF 78 01 FF FF 02 FF 01 FF 00 01 FF \
         01 FF FF 00 01 FF 01 FF",
        "01 16 1C FF 02 FF 01 FF FF 01 02 FF 01 FF 01 01 FF 02 FF 01 FF 00 01 FF 01 FF FF 00 01 \
         FF 01 FF",
        // In a minimal polynomial.
        "01 15 11 FF 02 FF 02 FF FF 00 01 FF 01 FF FF 00 01 FF 01 FF 00",
    ] {
        assert_rejected(&hex(bytes), FaultKind::InvalidEncoding);
    }
    let ascending = "01 4E 03 01 FF 78 02 FF 01 FF 00 01 FF 02 FF 00 01 FF";
    check_round_trip(&decoded(&hex(ascending)));
}

#[test]
fn a_residue_at_or_above_its_modulus_is_rejected() {
    for ring in ["01", "04"] {
        for (residue, accepted) in [("06", true), ("07", false), ("08", false)] {
            let bytes = hex(&format!(
                "01 4E {ring} 07 FF 01 FF 78 01 FF FF {residue} FF"
            ));
            if accepted {
                check_round_trip(&decoded(&bytes));
            } else {
                assert_rejected(&bytes, FaultKind::InvalidEncoding);
            }
        }
    }
}

#[test]
fn a_ring_header_that_cannot_be_read_is_rejected() {
    // A code of no ring and the moduli 0 and 1, whatever the storage is.
    for bytes in [
        "01 4E 05 01 FF 78 FF",
        "01 4E 01 FF 01 FF 78 FF",
        "01 4E 01 01 FF 01 FF 78 FF",
    ] {
        let context = &mut context_with(Limits::new().with_max_nodes(0));
        let result = decode_value(&hex(bytes), context);
        assert_eq!(fault(result), FaultKind::InvalidEncoding, "{bytes}");
    }
    // The degree 0, a lower degree 2, a lower coefficient 0 and the embedding
    // code 2, before the minimal polynomial is factored.
    for bytes in [
        "01 4E 02 FF FF 00 01 FF 78 FF",
        "01 4E 02 02 FF 01 FF 02 FF 00 01 FF 01 FF 00 01 FF 78 FF",
        "01 4E 02 02 FF 01 FF FF 00 FF 01 FF 00 01 FF 78 FF",
        "01 4E 02 02 FF 01 FF FF 01 02 FF 01 FF 02 01 FF 78 FF",
    ] {
        let context = &mut context_with(Limits::new().with_max_frames(0));
        let result = decode_value(&hex(bytes), context);
        assert_eq!(fault(result), FaultKind::InvalidEncoding, "{bytes}");
    }
}

/// Checks that the fields of `bytes` can be read and that no value has them:
/// under less storage than they cost they exceed the limit.
fn assert_rejected_last(bytes: &str) {
    let bytes = hex(bytes);
    assert_rejected(&bytes, FaultKind::InvalidEncoding);
    let least = (1..200).find(|amount| {
        let limits = Limits::new().with_max_storage_bytes(*amount);
        match decode_value(&bytes, &mut context_with(limits)) {
            Err(error) => error.exceeded().is_none(),
            Ok(_) => panic!("a rejected input is accepted"),
        }
    });
    assert!(least > Some(8), "{least:?}: {bytes:02X?}");
}

#[test]
fn a_field_that_does_not_exist_is_rejected_last() {
    for bytes in [
        // $x^2 - 1$, $x^2$, and the embedding 2 of $x^2 - 2$ and 1 of $x$.
        "01 15 0B FF 02 FF 01 FF FF 01 01 FF 01 FF 00",
        "01 15 04 FF 02 FF FF 00",
        "01 15 0D FF 02 FF 01 FF FF 01 02 FF 01 FF 01 02 FF",
        "01 15 06 FF 01 FF FF 01 01 FF",
        "01 16 0C FF 02 FF 01 FF FF 01 01 FF 01 FF 00 FF",
        "01 16 0E FF 02 FF 01 FF FF 01 02 FF 01 FF 01 02 FF FF",
        "01 4E 02 02 FF 01 FF FF 01 01 FF 01 FF 00 01 FF 78 FF",
        "01 4E 02 02 FF 01 FF FF 01 02 FF 01 FF 01 02 FF 01 FF 78 FF",
        // The modulus 15 and 9 of a prime field.
        "01 4E 01 0F FF 01 FF 78 01 FF 01 FF 02 FF",
        "01 4E 01 09 FF 01 FF 78 FF",
    ] {
        assert_rejected_last(bytes);
    }
}

#[test]
fn a_reserved_name_of_a_variable_is_rejected_last() {
    for name in [
        "02 FF 70 69",
        "01 FF 69",
        "09 FF 75 6E 64 65 66 69 6E 65 64",
    ] {
        assert_rejected_last(&format!("01 4E 03 {name} 01 FF 03 FF 00 01 FF"));
        // Before it, a coefficient beyond its limit is reported.
        let bytes = hex(&format!("01 4E 03 {name} 01 FF 03 FF 00 09 FF"));
        let context = &mut context_with(Limits::new().with_max_integer_bits(3));
        assert_eq!(
            exceeded_field(decode_value(&bytes, context)),
            LimitField::IntegerBits
        );
    }
    let malformed = hex("01 4E 03 02 FF 31 78 FF");
    assert_rejected(&malformed, FaultKind::InvalidEncoding);
}

#[test]
fn the_rejected_inputs_of_the_contract_fail_as_it_says() {
    let invalid = |bytes: &str, limits: Limits| {
        let result = decode_value(&hex(bytes), &mut context_with(limits));
        assert_eq!(fault(result), FaultKind::InvalidEncoding, "{bytes}");
    };
    let exceeds = |bytes: &str, limits: Limits, field| {
        let result = decode_value(&hex(bytes), &mut context_with(limits));
        assert_eq!(exceeded_field(result), field, "{bytes}");
    };
    let reducible = "01 15 0B FF 02 FF 01 FF FF 01 01 FF 01 FF 00";
    invalid(reducible, Limits::new());
    exceeds(
        reducible,
        Limits::new().with_max_frames(0),
        LimitField::Frames,
    );
    invalid(
        "01 15 0D FF 02 FF 01 FF FF 01 02 FF 01 FF 01 02 FF",
        Limits::new(),
    );
    exceeds(
        "01 15 0E FF 02 FF 01 FF FF 01 02 FF 01 FF 01 9B 13 FF",
        Limits::new(),
        LimitField::Exponent,
    );
    invalid(
        "01 15 0B FF 02 FF 01 FF FF 01 02 FF 01 FF 02",
        Limits::new(),
    );
    invalid(
        "01 16 16 FF 02 FF 01 FF FF 01 02 FF 01 FF 01 01 FF 01 FF 02 FF 00 01 FF 01 FF",
        Limits::new(),
    );
    invalid(
        "01 16 14 FF 02 FF 01 FF FF 01 02 FF 01 FF 01 01 FF 01 FF FF 00 FF 04 FF",
        Limits::new().with_max_integer_bits(2),
    );
}

// ---------------------------------------------------------------------------
// The order of the checks

#[test]
fn a_modulus_is_validated_before_the_terms_are_read() {
    let bits = |bits| context_with(Limits::new().with_max_integer_bits(bits));
    // A zero coefficient modulo 7, whose test needs 6 bits.
    let zero_term = hex("01 4E 01 07 FF 01 FF 78 01 FF FF FF");
    let result = decode_value(&zero_term, &mut bits(5));
    assert_eq!(exceeded_field(result), LimitField::IntegerBits);
    let result = decode_value(&zero_term, &mut bits(6));
    assert_eq!(fault(result), FaultKind::InvalidEncoding);
    // The test of 9 needs 8 bits before it says that 9 is composite.
    let composite = hex("01 4E 01 09 FF 01 FF 78 FF");
    let result = decode_value(&composite, &mut bits(7));
    assert_eq!(exceeded_field(result), LimitField::IntegerBits);
    let result = decode_value(&composite, &mut bits(8));
    assert_eq!(fault(result), FaultKind::InvalidEncoding);
    // The prime 4,294,967,311 has 33 bits, one more than the width.
    let wide = hex("01 4E 01 10 04 06 04 01 FF 01 FF 78 FF");
    let result = decode_value(&wide, &mut bits(1 << 40));
    assert_eq!(exceeded_field(result), LimitField::IntegerBits);
}

#[test]
fn a_reader_stops_at_the_first_term_beyond_the_storage() {
    // Three terms over the integers, the last of which has the coefficient 0.
    let bytes = hex("01 4E 03 01 FF 78 03 FF FF 00 01 FF 01 FF 00 01 FF 02 FF 00 FF");
    // $1 + x$ costs $(5, 19)$.
    for (field, amount) in [(LimitField::Nodes, 5), (LimitField::StorageBytes, 19)] {
        let limits = |amount| match field {
            LimitField::Nodes => Limits::new().with_max_nodes(amount),
            _ => Limits::new().with_max_storage_bytes(amount),
        };
        let result = decode_value(&bytes, &mut context_with(limits(amount)));
        assert_eq!(fault(result), FaultKind::InvalidEncoding);
        let result = decode_value(&bytes, &mut context_with(limits(amount - 1)));
        assert_eq!(exceeded_field(result), field);
    }
    // A count beyond the nodes that are left, without its terms.
    let bytes = hex("01 4E 03 01 FF 78 09 FF");
    let result = decode_value(&bytes, &mut context_with(Limits::new().with_max_nodes(8)));
    assert_eq!(exceeded_field(result), LimitField::Nodes);
    let result = decode_value(&bytes, &mut context_with(Limits::new().with_max_nodes(9)));
    assert_eq!(fault(result), FaultKind::InvalidEncoding);
    // The coefficient of $x$ over $\mathbb{Q}(\sqrt 2)$ declares 4 terms next to
    // the 8 nodes of the field.
    let bytes = hex("01 4E 02 02 FF 01 FF FF 01 02 FF 01 FF 01 01 FF 01 FF 78 01 FF 01 FF 04 FF");
    let result = decode_value(&bytes, &mut context_with(Limits::new().with_max_nodes(11)));
    assert_eq!(exceeded_field(result), LimitField::Nodes);
}

#[test]
fn the_encoder_compares_every_field_before_the_storage_cost_and_validates_nothing() {
    // The degree 300 has a coefficient of 9 bits.
    let value = polynomial(BaseScalarRing::Integers, "x", &[(0, 1), (300, 256)]);
    let none = Limits::new().with_max_nodes(0).with_max_output_bytes(0);
    for (limits, field) in [
        (none.with_max_integer_bits(8), LimitField::IntegerBits),
        (none.with_max_exponent(299), LimitField::Exponent),
        (none.with_max_input_bytes(0), LimitField::InputBytes),
        (none, LimitField::Nodes),
        (none.with_max_nodes(9), LimitField::OutputBytes),
    ] {
        let result = encode_value(&value, &mut context_with(limits));
        assert_eq!(exceeded_field(result), field);
    }
    let value = three_terms();
    let context = &mut context_with(Limits::new().with_max_frames(0));
    let bytes = encode_value(&value, context).unwrap();
    assert_eq!(
        exceeded_field(decode_value(&bytes, context)),
        LimitField::Frames
    );
}

#[test]
fn a_length_beyond_the_input_is_no_limit_of_a_polynomial() {
    // `polynomial` writes no length, so only its name meets `max_input_bytes`.
    let value = polynomial(BaseScalarRing::Rationals, "gamma", &[(0, 1), (9, 2)]);
    let context = &mut context_with(Limits::new().with_max_input_bytes(5));
    assert_eq!(encode_value(&value, context).unwrap(), encoded(&value));
    let context = &mut context_with(Limits::new().with_max_input_bytes(4));
    let result = encode_value(&value, context);
    assert_eq!(exceeded_field(result), LimitField::InputBytes);
}

#[test]
fn coefficients_with_wide_parts_round_trip() {
    let context = &mut default_context();
    let ring = over(Rationals, "x");
    let wide = Integer::from(3_i64).shl_bits(700).increment();
    let coefficient = rational(wide.clone(), Integer::from(7_i64).shl_bits(300).increment());
    let sum = sum_of(&ring, &[(0, coefficient), (4096, Rational::from(-1_i64))]);
    check_round_trip(&erased(ErasedPolynomial::from_rationals(
        ring, sum, context,
    )));
    let residues = ResidueRing::new(&wide.clone().increment(), context).unwrap();
    let ring = over(residues, "x");
    let sum = sum_of(&ring, &[(3, wide)]);
    check_round_trip(&erased(ErasedPolynomial::from_residue_ring(
        ring, sum, context,
    )));
}
