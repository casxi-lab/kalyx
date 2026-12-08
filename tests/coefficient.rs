//! The coefficient-field trait under the property-testing tool of
//! `tests/field_properties/`, instantiated with `Rationals` and with the
//! prime fields `PrimeField` of five primes, and the rules of the trait for
//! both.
//!
//! The tool's checks are generic over its ring layer and its field layer;
//! a parent enters both through the tool's wrapper of the library traits,
//! with an adapter and a model: for `Rationals` those of
//! `tests/field_properties/rationals.rs`, a reduced fraction of two `i128`s
//! with its own GCD, and for $\mathbb F_p$ with $p$ = 2, 3, 7, 65537 and
//! 4294967291 those of `tests/field_properties/primes.rs`, residues with
//! their own inverse. The ring axioms and the field axioms are separate
//! checks, and so are the agreement with the model on small operands, the
//! polynomials over the field, the map from the integers, the
//! characteristic, zero or $p$ with $(a + b)^p = a^p + b^p$, and, on fixed
//! inputs, the work accounting and the cancellation of the operations of
//! both layers and of the arithmetic of the polynomials. Five families from
//! fixed seeds of the SplitMix64 sequence of
//! `tests/support/mod.rs` run 1,000 cases each against the model and 50
//! cases of large operands, checked by identities alone: associativity,
//! commutativity and distributivity on the ring layer, inverses and
//! canonical uniqueness on the field layer. A parent of the tests that is
//! not commutative, the rational quaternions, implements only the ring
//! layer, and the ring axioms fail on it at the commutativity of the
//! product. The rings that are not fields, $\mathbb{Z}$ and the residue
//! rings $\mathbb{Z}/n$, run the ring part of the checks through the adapters
//! of `tests/field_properties/rings.rs`, and the tests at the end of the file
//! check their result-state subtraits, their bounds and charges, the maps
//! and the witnesses of the earlier implementation's specification. The
//! maps of the integers and the rationals run the homomorphism checks of the
//! tool on 1,000 pairs from a fixed seed for each map, and its work
//! accounting and cancellation on fixed inputs, where their work is also
//! that of the operations that they name; the integers into each prime field
//! directly and through the rationals run its check of parallel paths on
//! integers from a fixed seed, multiples of the prime and integers beyond 64
//! bits. The polynomial rings $\mathbb{Q}\[x\]$ and $\mathbb F_p\[x\]$ of the
//! five primes run the ring part of the checks as coefficient rings, through
//! the adapter of `tests/field_properties/polynomial_rings.rs` over the
//! adapter of their coefficient ring, with a model of coefficient tables:
//! the three families of the ring and a family of zero tests from fixed
//! seeds, the ring axioms, the agreement with the model and the
//! characteristic, and the work accounting and cancellation of 1,000 runs
//! for each ring, the remainder alone, the monic form, the extended GCD,
//! evaluation, `same_parent` and the map of polynomials coefficient by
//! coefficient among them. The multivariate polynomial rings
//! $\mathbb{Q}\[x, y\]$ and $\mathbb F_p\[x, y\]$ of the five primes run the
//! same ring checks, accounting and cancellation through the adapter of
//! `tests/field_properties/multivariate_rings.rs` over an independent sparse
//! polynomial model, including `power`, `derivative`, `evaluate`, `substitute`
//! and `same_parent`. The algebraic number fields $\mathbb{Q}(a)$ over five
//! certified irreducible minimal polynomials run the ring and field checks,
//! five 1,000-case property families, `PolynomialRing<NumberField>` laws and
//! shared algorithms, `RationalEmbedding` homomorphisms and polynomial maps,
//! exact three-valued zero tests, and work accounting and cancellation through
//! the adapter of `tests/field_properties/number_fields.rs` over an
//! independent coordinate-vector model.

#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "the helpers of the tests unwrap their results and panic on a failed premise, as the tests do"
)]

mod field_properties;
mod support;

use std::collections::BTreeMap;
use std::convert::Infallible;

use kalyx::algebra::factor_univariate;
use kalyx::coefficient::{
    CoefficientField, CoefficientMap, CoefficientRing, ExactDivision, IntegerEmbedding,
    Integers as IntegerRing, IrreducibleCertificate, MapResult, NumberField, NumberFieldElement,
    PrimeField, PrimeResidue, RationalEmbedding, RationalReduction, Rationals, ResidueRing,
    RingInverse, RingQuotient, UnitInverse, ZeroTest,
};
use kalyx::context::{CancelFlag, Storage, StorageCost};
use kalyx::multivariate::{MonomialOrder, MultivariatePolynomial, MultivariateRing};
use kalyx::number::{Integer, Rational};
use kalyx::polynomial::{Polynomial, PolynomialBezout, PolynomialRing};
use kalyx::{
    Context, Error, ErrorKind, FaultKind, LimitField, LimitId, Limits, Result, Settled, parse,
};

use field_properties::accounting::{
    Check, Run, cancellation, element_accounting, map_accounting, polynomial_accounting,
    ring_accounting, work_accounting,
};
use field_properties::elements::{
    additive_frobenius, associativity, canonical_uniqueness, characteristic_prime,
    characteristic_zero, commutativity, commuting_paths, distributivity, field_axioms,
    field_model_agreement, homomorphism, inverses, ring_axioms, ring_model_agreement,
    zero_divisors,
};
use field_properties::multivariate_rings::{
    MultivariateOpCase, MultivariateRingAdapter, multivariate_inputs, multivariate_ops_accounting,
    multivariate_parent_accounting, multivariate_parent_pairs,
};
use field_properties::number_fields::{self, FIELD_SPECS, NumberFieldAdapter};
use field_properties::polynomial_rings::{PolynomialRingAdapter, small_rational, zero_tests};
use field_properties::primes::{self, PRIMES, PrimeAdapter};
use field_properties::rationals::{
    Fraction, INTEGERS, RATIONALS, RationalModel, accounting_elements, accounting_polynomials,
    canonical, gcd, polynomial_inputs, polynomial_ring, q, rationals, small_rationals,
};
use field_properties::rings::{
    IntegerAdapter, integer_accounting_elements, residue_accounting_elements, residue_rings,
};
use field_properties::univariate::{polynomial_laws, polynomial_model_agreement};
use field_properties::{
    Elements, Inspect, Integers, Library, Modelled, Polynomials, RingLayer, integer_of, pairs,
    polynomials, roomy, triples,
};
use support::Sequence;

// ---------------------------------------------------------------------------
// The five families from fixed seeds

#[test]
fn rationals_are_associative() {
    associativity(&RATIONALS, 0x0A55_0C1A);
}

#[test]
fn rationals_are_commutative() {
    commutativity(&RATIONALS, 0xC033_07A7);
}

#[test]
fn rationals_are_distributive() {
    distributivity(&RATIONALS, 0xD157_7B07);
}

#[test]
fn rationals_have_inverses_and_zero_has_none() {
    inverses(&RATIONALS, 0x1A7E_25E5);
}

#[test]
fn rationals_have_unique_canonical_forms() {
    canonical_uniqueness(&RATIONALS, 0xCA10_0CA1);
}

#[test]
fn the_model_reduces_like_a_field_of_fractions() {
    assert_eq!(Fraction::new(6, -4), Fraction::new(-3, 2));
    assert_eq!(Fraction::new(0, -7).to_string(), "0");
    assert_eq!(Fraction::new(-10, 5).to_string(), "-2");
    assert_eq!(gcd(-12, 18), 6);
}

// ---------------------------------------------------------------------------
// The checks of the tool on the rationals

/// Ten fixed rationals and 64 generated ones of the eight kinds of
/// `rationals`, from small integers to integers of up to 200 bits,
/// fractions of terms of up to 120 bits and dyadic fractions with
/// denominators up to $2^{130}$, with 2,000 drawn triples.
fn axiom_inputs() -> (Vec<Rational>, Vec<(usize, usize, usize)>) {
    let mut sequence = Sequence::new(0xC0EF_0001);
    let values = rationals(&mut sequence, 64);
    let triples = triples(values.len(), 2_000, &mut sequence);
    assert_eq!((values.len(), triples.len()), (74, 2_000));
    (values, triples)
}

#[test]
fn rationals_satisfy_the_ring_axioms() {
    let (values, triples) = axiom_inputs();
    ring_axioms(&RATIONALS, &values, &triples);
}

#[test]
fn rationals_satisfy_the_field_axioms() {
    let (values, triples) = axiom_inputs();
    field_axioms(&RATIONALS, &values, &triples);
    zero_divisors(&RATIONALS, &values);
}

#[test]
fn rationals_agree_with_the_small_model() {
    let mut sequence = Sequence::new(0xC0EF_0003);
    let values = small_rationals(&mut sequence, 40);
    let pairs = pairs(values.len(), 2_025, &mut sequence);
    assert_eq!((values.len(), pairs.len()), (45, 2_025));
    ring_model_agreement(&RATIONALS, &values, &pairs, &INTEGERS, 160);
    field_model_agreement(&RATIONALS, &values, &pairs);
}

#[test]
fn rational_polynomials_satisfy_the_polynomial_laws() {
    let ring = polynomial_ring();
    let mut sequence = Sequence::new(0xC0EF_0005);
    let polynomials = polynomial_inputs(&ring, &mut sequence, 40);
    let pairs = pairs(polynomials.len(), 600, &mut sequence);
    let triples = triples(polynomials.len(), 120, &mut sequence);
    assert_eq!(polynomials.len(), 41);
    assert!(polynomials.iter().all(|p| p.degree() <= Some(8)));
    polynomial_laws(&ring, &RATIONALS, &polynomials, &pairs, &triples);
}

#[test]
fn rational_polynomials_agree_with_the_coefficient_model() {
    let ring = polynomial_ring();
    let mut sequence = Sequence::new(0xC0EF_0006);
    let polynomials = polynomial_inputs(&ring, &mut sequence, 40);
    let pairs = pairs(polynomials.len(), 600, &mut sequence);
    polynomial_model_agreement(&ring, &RATIONALS, &polynomials, &pairs);
}

#[test]
fn integers_map_into_the_rationals() {
    let ring = RATIONALS.ring();
    let values: Vec<i128> = INTEGERS.iter().map(|&n| i128::from(n)).collect();
    let all = pairs(values.len(), 81, &mut Sequence::new(0));
    assert_eq!(all.len(), 81);
    homomorphism(
        &Integers,
        &RATIONALS,
        &|n: &i128, c: &mut Context| ring.from_integer(&integer_of(*n), c),
        &values,
        &all,
    );
    let from_integer = |n: &i64, c: &mut Context| ring.from_integer(&Integer::from(*n), c);
    let from =
        |n: &i64, _: &mut Context| -> Result<Rational> { Ok(Rational::from(Integer::from(*n))) };
    let new = |n: &i64, c: &mut Context| Rational::new(Integer::from(*n), Integer::from(1_i64), c);
    let literal = |n: &i64, c: &mut Context| {
        let magnitude = Rational::parse_decimal(&n.unsigned_abs().to_string(), c)?;
        if *n < 0 {
            magnitude.negate(c)
        } else {
            Ok(magnitude)
        }
    };
    commuting_paths(
        &RATIONALS,
        &INTEGERS,
        &[
            ("from_integer", &from_integer),
            ("Rational::from", &from),
            ("Rational::new", &new),
            ("Rational::parse_decimal", &literal),
        ],
    );
}

#[test]
fn rationals_have_characteristic_zero() {
    characteristic_zero(&RATIONALS, &INTEGERS);
}

/// The 68 runs of the accounting checks: 40 element operations and 28
/// polynomial operations.
fn accounting(check: Check) {
    let limits = Limits::new();
    let elements = accounting_elements();
    let ring = polynomial_ring();
    let polynomials = accounting_polynomials(&ring);
    let runs = element_accounting(check, &RATIONALS, &limits, &elements);
    assert_eq!(runs, 40);
    let factor = &elements[0].0;
    let runs = polynomial_accounting(check, &ring, &RATIONALS, &limits, factor, &polynomials);
    assert_eq!(runs, 28);
}

#[test]
fn rationals_are_charged_exactly_and_roll_back() {
    accounting(Check::Work);
}

#[test]
fn rationals_are_cancelled_at_every_charge_point() {
    accounting(Check::Cancellation);
}

// ---------------------------------------------------------------------------
// A parent that is not commutative

/// The rational quaternions $a + b i + c j + d k$, a ring with one that is
/// not commutative: $i j = k$ and $j i = -k$. It implements only the ring
/// layer of the tool, and its operations are those of `Rationals` through
/// the library trait.
struct Quaternions;

type Quaternion = [Rational; 4];

/// $\sum \pm x y$ over `terms`, each a sign and two factors.
fn signed_sum(terms: [(bool, &Rational, &Rational); 4], c: &mut Context) -> Result<Rational> {
    let mut sum = Rationals.zero(c)?;
    for (positive, x, y) in terms {
        let product = Rationals.multiply(x, y, c)?;
        sum = if positive {
            Rationals.add(&sum, &product, c)?
        } else {
            Rationals.subtract(&sum, &product, c)?
        };
    }
    Ok(sum)
}

impl Quaternions {
    fn embed(&self, real: Rational, c: &mut Context) -> Result<Quaternion> {
        Ok([
            real,
            Rationals.zero(c)?,
            Rationals.zero(c)?,
            Rationals.zero(c)?,
        ])
    }

    fn each(
        &self,
        a: &Quaternion,
        b: &Quaternion,
        c: &mut Context,
        step: fn(&Rational, &Rational, &mut Context) -> Result<Rational>,
    ) -> Result<Quaternion> {
        Ok([
            step(&a[0], &b[0], c)?,
            step(&a[1], &b[1], c)?,
            step(&a[2], &b[2], c)?,
            step(&a[3], &b[3], c)?,
        ])
    }
}

impl RingLayer for Quaternions {
    type Element = Quaternion;
    type Undecided = Infallible;

    fn zero(&self, c: &mut Context) -> Result<Quaternion> {
        let zero = Rationals.zero(c)?;
        self.embed(zero, c)
    }

    fn one(&self, c: &mut Context) -> Result<Quaternion> {
        let one = Rationals.one(c)?;
        self.embed(one, c)
    }

    fn from_integer(&self, n: &Integer, c: &mut Context) -> Result<Quaternion> {
        let real = Rationals.from_integer(n, c)?;
        self.embed(real, c)
    }

    fn negate(&self, a: &Quaternion, c: &mut Context) -> Result<Quaternion> {
        Ok([
            Rationals.negate(&a[0], c)?,
            Rationals.negate(&a[1], c)?,
            Rationals.negate(&a[2], c)?,
            Rationals.negate(&a[3], c)?,
        ])
    }

    fn add(&self, a: &Quaternion, b: &Quaternion, c: &mut Context) -> Result<Quaternion> {
        self.each(a, b, c, |x, y, c| Rationals.add(x, y, c))
    }

    fn subtract(&self, a: &Quaternion, b: &Quaternion, c: &mut Context) -> Result<Quaternion> {
        self.each(a, b, c, |x, y, c| Rationals.subtract(x, y, c))
    }

    /// The Hamilton product.
    fn multiply(&self, a: &Quaternion, b: &Quaternion, c: &mut Context) -> Result<Quaternion> {
        let [a1, b1, c1, d1] = a;
        let [a2, b2, c2, d2] = b;
        Ok([
            signed_sum(
                [
                    (true, a1, a2),
                    (false, b1, b2),
                    (false, c1, c2),
                    (false, d1, d2),
                ],
                c,
            )?,
            signed_sum(
                [
                    (true, a1, b2),
                    (true, b1, a2),
                    (true, c1, d2),
                    (false, d1, c2),
                ],
                c,
            )?,
            signed_sum(
                [
                    (true, a1, c2),
                    (false, b1, d2),
                    (true, c1, a2),
                    (true, d1, b2),
                ],
                c,
            )?,
            signed_sum(
                [
                    (true, a1, d2),
                    (true, b1, c2),
                    (false, c1, b2),
                    (true, d1, a2),
                ],
                c,
            )?,
        ])
    }

    fn zero_test(&self, a: &Quaternion, c: &mut Context) -> Result<ZeroTest<Infallible>> {
        for part in a {
            if Rationals.zero_test(part, c)? == ZeroTest::Nonzero {
                return Ok(ZeroTest::Nonzero);
            }
        }
        Ok(ZeroTest::Zero)
    }
}

/// The adapter of the quaternions: the stored form of a quaternion is that
/// of its four rational parts.
struct QuaternionAdapter;

impl Inspect for QuaternionAdapter {
    type Ring = Quaternions;

    fn ring(&self) -> &Quaternions {
        &Quaternions
    }

    fn label(&self) -> String {
        "the rational quaternions".into()
    }

    fn characteristic(&self) -> u64 {
        0
    }

    fn representation(&self, a: &Quaternion) -> String {
        format!("{a:?}")
    }

    fn canonical(&self, a: &Quaternion) -> bool {
        a.iter().all(canonical)
    }

    fn stored_zero(&self, a: &Quaternion) -> bool {
        a.iter().all(|part| part.numerator().is_zero())
    }
}

#[test]
#[should_panic(expected = "the rational quaternions: a b = b a fails")]
fn the_tool_rejects_a_noncommutative_parent() {
    let (zero, one) = (q(0, 1), q(1, 1));
    let unit = |k: usize| {
        let mut parts = [zero.clone(), zero.clone(), zero.clone(), zero.clone()];
        parts[k] = one.clone();
        parts
    };
    let elements = vec![
        unit(0),
        unit(1),
        unit(2),
        unit(3),
        [q(1, 2), q(1, 1), q(0, 1), q(-3, 1)],
        [zero.clone(), zero.clone(), zero.clone(), zero.clone()],
    ];
    let triples = triples(elements.len(), 216, &mut Sequence::new(0));
    assert_eq!(triples.len(), 216);
    ring_axioms(&QuaternionAdapter, &elements, &triples);
}

// ---------------------------------------------------------------------------
// The rules of the trait for `Rationals`

#[test]
fn rationals_decide_every_zero_test_without_a_charge() {
    let mut context = Context::new(Limits::new().with_max_work(0), CancelFlag::new());
    let q = Rationals;
    let zero = Rational::from(0_i64);
    let half = Rational::parse_decimal("0.5", &mut Context::new(Limits::new(), CancelFlag::new()))
        .unwrap();
    let answer: ZeroTest<Infallible> = q.zero_test(&zero, &mut context).unwrap();
    assert_eq!(answer, ZeroTest::Zero);
    assert_eq!(q.zero_test(&half, &mut context).unwrap(), ZeroTest::Nonzero);
    assert!(q.same_parent(&Rationals, &mut context).unwrap());
    assert_eq!(context.work_used(), 0);
}

#[test]
fn rationals_check_and_charge_new_elements() {
    let q = Rationals;
    let mut context = Context::new(Limits::new(), CancelFlag::new());
    assert_eq!(q.zero(&mut context).unwrap(), Rational::from(0_i64));
    assert_eq!(q.one(&mut context).unwrap(), Rational::from(1_i64));
    let n = Integer::from(-7_i64);
    assert_eq!(
        q.from_integer(&n, &mut context).unwrap(),
        Rational::from(n.clone())
    );
    assert_eq!(context.work_used(), 3);
    let mut narrow = Context::new(Limits::new().with_max_integer_bits(2), CancelFlag::new());
    let error = q.from_integer(&n, &mut narrow).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::ResourceLimit);
    assert_eq!(narrow.work_used(), 0);
    // The element operations charge one unit each on these one-word
    // operands, as those of `Rational` do.
    let (a, b) = (Rational::from(3_i64), Rational::from(-2_i64));
    let before = context.work_used();
    q.negate(&a, &mut context).unwrap();
    q.add(&a, &b, &mut context).unwrap();
    q.subtract(&a, &b, &mut context).unwrap();
    q.multiply(&a, &b, &mut context).unwrap();
    q.inverse(&a, &mut context).unwrap();
    q.divide(&a, &b, &mut context).unwrap();
    assert_eq!(context.work_used(), before + 6);
    // A new element has at least 1 bit, its denominator.
    let mut none = Context::new(Limits::new().with_max_integer_bits(0), CancelFlag::new());
    assert_eq!(
        q.zero(&mut none).unwrap_err().kind(),
        ErrorKind::ResourceLimit
    );
    assert_eq!(
        q.one(&mut none).unwrap_err().kind(),
        ErrorKind::ResourceLimit
    );
    let zero = Integer::from(0_i64);
    assert_eq!(
        q.from_integer(&zero, &mut none).unwrap_err().kind(),
        ErrorKind::ResourceLimit
    );
    assert_eq!(none.work_used(), 0);
    assert_eq!(q, <Rationals as Default>::default());
}

// `measure` of `Rationals` is the storage cost of a rational, one node and
// |n| + |d| + 3 bytes for n/d, the value of `StorageCost`. Its signature
// takes the parent and the element and no context, so it neither charges
// nor fails: the work used after the samples are built does not change.
#[test]
fn rationals_measure_their_elements_by_the_storage_formula() {
    let measure: fn(&Rationals, &Rational) -> Storage = <Rationals as CoefficientRing>::measure;
    let q = Rationals;
    let mut context = Context::new(Limits::new(), CancelFlag::new());
    let huge = Integer::from(u64::MAX);
    let wide = q.from_integer(&huge, &mut context).unwrap();
    let wide = q.multiply(&wide, &wide, &mut context).unwrap();
    let small = Rational::new(Integer::from(-3_i64), Integer::from(4_i64), &mut context).unwrap();
    let tiny = q.inverse(&wide, &mut context).unwrap();
    let samples = [
        (Rational::from(0_i64), Storage::new(1, 4)),
        (Rational::from(1_i64), Storage::new(1, 5)),
        (Rational::from(-1_i64), Storage::new(1, 5)),
        (small, Storage::new(1, 2 + 3 + 3)),
        (Rational::from(i64::MIN), Storage::new(1, 64 + 1 + 3)),
        (wide.clone(), Storage::new(1, 128 + 1 + 3)),
        (tiny, Storage::new(1, 1 + 128 + 3)),
    ];
    let used = context.work_used();
    for (value, expected) in &samples {
        assert_eq!(measure(&q, value), *expected, "{value}");
        assert_eq!(q.measure(value), value.storage(), "{value}");
    }
    assert_eq!(context.work_used(), used);
    let sum = q.add(&wide, &Rational::from(1_i64), &mut context).unwrap();
    assert_eq!(q.measure(&sum), sum.storage());
}

// ---------------------------------------------------------------------------
// The prime fields under the tool

/// The adapters of the five primes of the checks.
fn prime_fields() -> Vec<PrimeAdapter> {
    PRIMES.iter().map(|&p| PrimeAdapter::new(p)).collect()
}

/// `p` as a count, for a small prime.
fn count(p: u64) -> usize {
    usize::try_from(p).unwrap()
}

#[test]
fn prime_fields_are_associative() {
    for field in prime_fields() {
        associativity(&field, 0x0A55_0C1A);
    }
}

#[test]
fn prime_fields_are_commutative() {
    for field in prime_fields() {
        commutativity(&field, 0xC033_07A7);
    }
}

#[test]
fn prime_fields_are_distributive() {
    for field in prime_fields() {
        distributivity(&field, 0xD157_7B07);
    }
}

#[test]
fn prime_fields_have_inverses_and_zero_has_none() {
    for field in prime_fields() {
        inverses(&field, 0x1A7E_25E5);
    }
}

#[test]
fn prime_fields_have_unique_canonical_forms() {
    for field in prime_fields() {
        canonical_uniqueness(&field, 0xCA10_0CA1);
    }
}

/// The inputs of the axioms of $\mathbb F_p$: for $p \le 7$ every residue
/// and every triple, otherwise the seven fixed residues and 64 drawn ones
/// with 2,000 drawn triples.
fn prime_axiom_inputs(
    field: &PrimeAdapter,
    sequence: &mut Sequence,
) -> (Vec<PrimeResidue>, Vec<(usize, usize, usize)>) {
    let p = field.modulus();
    let values = primes::elements(field, &primes::residues(p, 7, 64, sequence));
    let triples = triples(values.len(), 2_000, sequence);
    let expected = if p <= 7 {
        (count(p), count(p).pow(3))
    } else {
        (71, 2_000)
    };
    assert_eq!((values.len(), triples.len()), expected);
    (values, triples)
}

#[test]
fn prime_fields_satisfy_the_ring_axioms() {
    let mut sequence = Sequence::new(0xC0EF_0201);
    for field in prime_fields() {
        let (values, triples) = prime_axiom_inputs(&field, &mut sequence);
        ring_axioms(&field, &values, &triples);
    }
}

#[test]
fn prime_fields_satisfy_the_field_axioms() {
    let mut sequence = Sequence::new(0xC0EF_0201);
    for field in prime_fields() {
        let (values, triples) = prime_axiom_inputs(&field, &mut sequence);
        field_axioms(&field, &values, &triples);
        zero_divisors(&field, &values);
    }
}

#[test]
fn prime_fields_agree_with_the_small_model() {
    let mut sequence = Sequence::new(0xC0EF_0203);
    for field in prime_fields() {
        let p = field.modulus();
        let values = primes::elements(&field, &primes::residues(p, 5, 40, &mut sequence));
        let pairs = pairs(values.len(), 2_025, &mut sequence);
        let integers = primes::integers(p);
        let size = if p <= 7 { count(p) } else { 45 };
        assert_eq!(
            (values.len(), pairs.len(), integers.len()),
            (size, size * size, 12)
        );
        ring_model_agreement(&field, &values, &pairs, &integers, 160);
        field_model_agreement(&field, &values, &pairs);
    }
}

#[test]
fn prime_field_polynomials_satisfy_the_polynomial_laws() {
    let mut sequence = Sequence::new(0xC0EF_0205);
    for field in prime_fields() {
        let ring = primes::polynomial_ring(&field);
        let polynomials = primes::polynomial_inputs(&ring, &field, &mut sequence, 40);
        let pairs = pairs(polynomials.len(), 600, &mut sequence);
        let triples = triples(polynomials.len(), 120, &mut sequence);
        assert_eq!(
            (polynomials.len(), pairs.len(), triples.len()),
            (41, 600, 120)
        );
        assert!(polynomials.iter().all(|p| p.degree() <= Some(8)));
        polynomial_laws(&ring, &field, &polynomials, &pairs, &triples);
    }
}

#[test]
fn prime_field_polynomials_agree_with_the_coefficient_model() {
    let mut sequence = Sequence::new(0xC0EF_0206);
    for field in prime_fields() {
        let ring = primes::polynomial_ring(&field);
        let polynomials = primes::polynomial_inputs(&ring, &field, &mut sequence, 40);
        let pairs = pairs(polynomials.len(), 600, &mut sequence);
        assert_eq!((polynomials.len(), pairs.len()), (41, 600));
        polynomial_model_agreement(&ring, &field, &polynomials, &pairs);
    }
}

/// Every pair of the polynomials of degree at most 3 over $\mathbb F_2$
/// and at most 2 over $\mathbb F_3$, the zero polynomial included, under
/// the polynomial laws, with 200 drawn triples, and against the model.
#[test]
fn every_small_polynomial_pair_satisfies_the_laws() {
    let mut sequence = Sequence::new(0xC0EF_0207);
    for (p, max_degree) in [(2, 3), (3, 2)] {
        let field = PrimeAdapter::new(p);
        let ring = primes::polynomial_ring(&field);
        let polynomials = primes::every_polynomial(&ring, &field, max_degree);
        let size = polynomials.len();
        let pairs = pairs(size, size * size, &mut sequence);
        let triples = triples(size, 200, &mut sequence);
        let expected = usize::try_from(p.pow(max_degree + 1)).unwrap();
        assert_eq!(
            (size, pairs.len(), triples.len()),
            (expected, expected * expected, 200)
        );
        polynomial_laws(&ring, &field, &polynomials, &pairs, &triples);
        polynomial_model_agreement(&ring, &field, &polynomials, &pairs);
    }
}

#[test]
fn integers_map_into_the_prime_fields() {
    for field in prime_fields() {
        let p = field.modulus();
        let ring = field.ring();
        let values: Vec<i128> = primes::integers(p).into_iter().map(i128::from).collect();
        let all = pairs(values.len(), 144, &mut Sequence::new(0));
        assert_eq!(all.len(), 144);
        homomorphism(
            &Integers,
            &field,
            &|n: &i128, c: &mut Context| ring.from_integer(&integer_of(*n), c),
            &values,
            &all,
        );
        let mut wide = values.clone();
        wide.push(1 << 100);
        assert_eq!(wide.len(), 13);
        let modulus = i128::from(p);
        let from_integer = |n: &i128, c: &mut Context| ring.from_integer(&integer_of(*n), c);
        let reduced =
            |n: &i128, c: &mut Context| ring.from_integer(&integer_of(n.rem_euclid(modulus)), c);
        let negated = |n: &i128, c: &mut Context| {
            let opposite = integer_of(*n).negate(c)?;
            let image = ring.from_integer(&opposite, c)?;
            ring.negate(&image, c)
        };
        commuting_paths(
            &field,
            &wide,
            &[
                ("from_integer", &from_integer),
                ("n mod p", &reduced),
                ("-(-n)", &negated),
            ],
        );
    }
}

#[test]
fn prime_fields_have_characteristic_p() {
    for field in prime_fields() {
        let integers = primes::integers(field.modulus());
        assert_eq!(integers.len(), 12);
        characteristic_prime(&field, &integers);
    }
}

#[test]
fn sums_raised_to_the_characteristic_are_sums_of_powers() {
    let mut sequence = Sequence::new(0xC0EF_0204);
    for field in prime_fields() {
        let p = field.modulus();
        let values = primes::elements(&field, &primes::residues(p, 7, 24, &mut sequence));
        let pairs = pairs(values.len(), 600, &mut sequence);
        let expected = if p <= 7 {
            (count(p), count(p) * count(p))
        } else {
            (31, 600)
        };
        assert_eq!((values.len(), pairs.len()), expected);
        additive_frobenius(&field, &values, &pairs);
    }
}

/// The 340 runs of the accounting checks: for each of the five primes, 40
/// element operations and 28 polynomial operations.
fn prime_accounting(check: Check) {
    let limits = Limits::new();
    for field in prime_fields() {
        let elements = primes::accounting_elements(&field);
        let ring = primes::polynomial_ring(&field);
        let polynomials = primes::accounting_polynomials(&ring, &field);
        let runs = element_accounting(check, &field, &limits, &elements);
        assert_eq!(runs, 40);
        let factor = &elements[0].0;
        let runs = polynomial_accounting(check, &ring, &field, &limits, factor, &polynomials);
        assert_eq!(runs, 28);
    }
}

#[test]
fn prime_fields_are_charged_exactly_and_roll_back() {
    prime_accounting(Check::Work);
}

#[test]
fn prime_fields_are_cancelled_at_every_charge_point() {
    prime_accounting(Check::Cancellation);
}

// ---------------------------------------------------------------------------
// The rules of the prime fields

const OUTSIDE_DOMAIN: ErrorKind = ErrorKind::Fault(FaultKind::OutsideDomain);

const DIVISION_BY_ZERO: ErrorKind = ErrorKind::Fault(FaultKind::DivisionByZero);

/// A fresh context with default limits.
fn fresh() -> Context {
    Context::new(Limits::new(), CancelFlag::new())
}

/// A cancelled context with `limits`.
fn cancelled(limits: Limits) -> Context {
    let flag = CancelFlag::new();
    flag.cancel();
    Context::new(limits, flag)
}

/// The kind of `error` and the identifier of the limit that it exceeded.
fn outcome(error: &Error) -> (ErrorKind, Option<LimitId>) {
    (
        error.kind(),
        error.exceeded().map(|limit| limit.id().clone()),
    )
}

/// $a^e \bmod m$ in `u128`, by binary powering, for $m \lt 2^{64}$.
fn power_modulo(a: u128, e: u128, m: u128) -> u128 {
    let (mut result, mut base, mut e) = (1 % m, a % m, e);
    while e != 0 {
        if e & 1 == 1 {
            result = result * base % m;
        }
        base = base * base % m;
        e >>= 1;
    }
    result
}

/// Whether the odd $n \ge 3$ passes the strong probable-prime test to the
/// base $a$, in `u128` arithmetic written here.
fn strong_probable_prime(n: u128, a: u128) -> bool {
    let (mut odd, mut twos) = (n - 1, 0);
    while odd % 2 == 0 {
        odd /= 2;
        twos += 1;
    }
    let mut x = power_modulo(a, odd, n);
    if x == 1 || x == n - 1 {
        return true;
    }
    for _ in 1..twos {
        x = x * x % n;
        if x == n - 1 {
            return true;
        }
    }
    false
}

/// `PrimeField::new(p)` fails with `Fault(OutsideDomain)` before any check
/// or charge: also under no bits and no work in a cancelled context.
fn assert_rejected_at_once(p: u32) {
    for mut context in [
        fresh(),
        cancelled(Limits::new().with_max_integer_bits(0).with_max_work(0)),
    ] {
        let error = PrimeField::new(p, &mut context).unwrap_err();
        assert_eq!(outcome(&error), (OUTSIDE_DOMAIN, None), "{p}");
        assert!(error.span().is_none());
        assert_eq!(context.work_used(), 0, "{p} charges nothing");
    }
}

#[test]
fn a_prime_field_rejects_the_modulus_zero() {
    assert_rejected_at_once(0);
}

#[test]
fn a_prime_field_rejects_the_modulus_one() {
    assert_rejected_at_once(1);
}

#[test]
fn a_prime_field_rejects_the_modulus_four() {
    assert_rejected_at_once(4);
}

// 3215031751 = 151 * 751 * 28351 is a strong pseudoprime to the bases 2,
// 3, 5 and 7; of the bases 2, 7 and 61 of the test, only 61 reveals it, so
// a test to fewer bases would accept it. It is rejected after the charges
// of the test, which are kept, and no field is built.
#[test]
fn a_prime_field_rejects_the_strong_pseudoprime_3215031751() {
    let n: u32 = 3_215_031_751;
    assert_eq!(151 * 751 * 28_351, u64::from(n));
    for base in [2, 3, 5, 7] {
        assert!(strong_probable_prime(u128::from(n), base), "base {base}");
    }
    assert!(!strong_probable_prime(u128::from(n), 61));
    let context = &mut fresh();
    let before = context.retained();
    let error = PrimeField::new(n, context).unwrap_err();
    assert_eq!(outcome(&error), (OUTSIDE_DOMAIN, None));
    assert!(context.work_used() > 0, "the test is charged");
    assert_eq!(context.retained(), before);
}

#[test]
fn a_prime_field_accepts_the_primes_2_3_and_4294967291() {
    // 7 and 61 are bases of the test, which skips a base equal to p: the
    // residue of such a base is 0, whose powers never reach 1 or p - 1.
    for p in [2, 3, 4_294_967_291, 7, 61, 65_537] {
        for base in [2, 7, 61] {
            if p > 2 && u128::from(p) != base {
                assert!(
                    strong_probable_prime(u128::from(p), base),
                    "{p}, base {base}"
                );
            }
        }
        let field = PrimeField::new(p, &mut fresh()).unwrap();
        assert_eq!(field.modulus(), p);
    }
    // The constructor under the accounting checks of the tool: with the
    // budget it needs it builds the field or rejects the composite, with
    // one unit less it fails for `max_work`, and a cancellation at each of
    // its charge points stops it; the context retains nothing more.
    let limits = Limits::new();
    for p in [4_294_967_291, 3_215_031_751] {
        let label = format!("PrimeField::new({p})");
        let run = |c: &mut Context| PrimeField::new(p, c);
        let show = |field: &PrimeField| format!("{field:?}");
        let canonical = |field: &PrimeField| field.modulus() == p;
        let inputs = String::new;
        let run = Run {
            label: &label,
            run: &run,
            show: &show,
            canonical: &canonical,
            inputs: &inputs,
        };
        work_accounting(&limits, &run);
        cancellation(&limits, &run);
    }
}

#[test]
fn a_prime_field_inverts_zero_to_division_by_zero_without_a_charge() {
    for p in PRIMES {
        let c = &mut roomy();
        let field = PrimeField::new(p, c).unwrap();
        let zero = field.zero(c).unwrap();
        let minus_one = field.from_integer(&Integer::from(-1_i64), c).unwrap();
        let dividends = [zero, field.one(c).unwrap(), minus_one];
        assert_eq!(minus_one.value(), p - 1);
        for mut context in [
            Context::new(Limits::new().with_max_integer_bits(1), CancelFlag::new()),
            cancelled(Limits::new()),
        ] {
            let before = context.work_used();
            let error = field.inverse(&zero, &mut context).unwrap_err();
            assert_eq!(outcome(&error), (DIVISION_BY_ZERO, None), "1 / 0 in F_{p}");
            for a in &dividends {
                let error = field.divide(a, &zero, &mut context).unwrap_err();
                assert_eq!(
                    outcome(&error),
                    (DIVISION_BY_ZERO, None),
                    "{} / 0 in F_{p}",
                    a.value()
                );
            }
            assert_eq!(
                context.work_used(),
                before,
                "a zero divisor charges nothing"
            );
        }
    }
}

/// An element operation that builds a residue of at most `bits` bits for
/// `amount` units: under one bit less it fails with `ResourceLimit` naming
/// `max_integer_bits` and charges nothing, with one unit less it fails with
/// `ResourceLimit` naming `max_work`, and with both it charges `amount`.
fn assert_admission(
    what: &str,
    bits: u64,
    amount: u64,
    run: &dyn Fn(&mut Context) -> Result<PrimeResidue>,
) {
    let limits = Limits::new().with_max_integer_bits(bits);
    let narrow = &mut Context::new(limits.with_max_integer_bits(bits - 1), CancelFlag::new());
    let error = run(narrow).unwrap_err();
    let integer_bits = Some(LimitId::Field(LimitField::IntegerBits));
    assert_eq!(
        outcome(&error),
        (ErrorKind::ResourceLimit, integer_bits),
        "{what}"
    );
    assert_eq!(
        narrow.work_used(),
        0,
        "{what}: a rejected bound charges nothing"
    );
    let short = &mut Context::new(limits.with_max_work(amount - 1), CancelFlag::new());
    let error = run(short).unwrap_err();
    let work = Some(LimitId::Field(LimitField::Work));
    assert_eq!(outcome(&error), (ErrorKind::ResourceLimit, work), "{what}");
    let exact = &mut Context::new(limits.with_max_work(amount), CancelFlag::new());
    run(exact).unwrap();
    assert_eq!(exact.work_used(), amount, "{what}");
}

#[test]
fn prime_fields_check_and_charge_new_elements() {
    for p in PRIMES {
        let c = &mut roomy();
        let field = PrimeField::new(p, c).unwrap();
        let bits = u64::from(u32::BITS - p.leading_zeros());
        let a = field.one(c).unwrap();
        let b = field.from_integer(&Integer::from(-1_i64), c).unwrap();
        let minus_one = Integer::from(-1_i64);
        let wide = Integer::from(1_u64 << 40);
        let label = |what: &str| format!("{what} in F_{p}");
        assert_admission(&label("0"), bits, 1, &|c| field.zero(c));
        assert_admission(&label("1"), bits, 1, &|c| field.one(c));
        assert_admission(&label("-1 * 1"), bits, 2, &|c| {
            field.from_integer(&minus_one, c)
        });
        assert_admission(&label("2^40 * 1"), 41, 2, &|c| field.from_integer(&wide, c));
        assert_admission(&label("-a"), bits, 1, &|c| field.negate(&a, c));
        assert_admission(&label("a + b"), bits, 1, &|c| field.add(&a, &b, c));
        assert_admission(&label("a - b"), bits, 1, &|c| field.subtract(&a, &b, c));
        assert_admission(&label("a b"), bits, 1, &|c| field.multiply(&a, &b, c));
        assert_admission(&label("1 / b"), bits, 32, &|c| field.inverse(&b, c));
        assert_admission(&label("a / b"), bits, 32, &|c| field.divide(&a, &b, c));
    }
}

// The inverse of the earlier implementation charged one unit per bit of
// p - 2 in its loop; the kernel now takes no context, and the inverse
// charges 32 units before it, the bits of p - 2 for the largest p.
#[test]
fn inverses_charge_a_fixed_amount_and_nothing_for_zero() {
    let c = &mut roomy();
    let seven = PrimeField::new(7, c).unwrap();
    let three = seven.from_integer(&Integer::from(3_i64), c).unwrap();
    let zero = seven.zero(c).unwrap();
    for work in [32, 33, 100] {
        let context = &mut Context::new(Limits::new().with_max_work(work), CancelFlag::new());
        assert_eq!(seven.inverse(&three, context).unwrap().value(), 5);
        assert_eq!(context.work_used(), 32);
    }
    let context = &mut Context::new(Limits::new().with_max_work(31), CancelFlag::new());
    let error = seven.inverse(&three, context).unwrap_err();
    let work = Some(LimitId::Field(LimitField::Work));
    assert_eq!(outcome(&error), (ErrorKind::ResourceLimit, work));
    assert!(error.span().is_none());
    assert_eq!(context.work_used(), 0);
    for mut context in [
        Context::new(Limits::new().with_max_work(0), CancelFlag::new()),
        cancelled(Limits::new().with_max_work(0)),
    ] {
        let error = seven.inverse(&zero, &mut context).unwrap_err();
        assert_eq!(outcome(&error), (DIVISION_BY_ZERO, None));
        assert!(error.span().is_none());
        assert_eq!(context.work_used(), 0);
    }
    let context = &mut cancelled(Limits::new());
    let error = seven.inverse(&three, context).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Cancelled);
    assert_eq!(context.work_used(), 0);
    let p = 4_294_967_291;
    let large = PrimeField::new(p, c).unwrap();
    for n in [1_i64, 2, -1] {
        let a = large.from_integer(&Integer::from(n), c).unwrap();
        let before = c.work_used();
        let inverse = large.inverse(&a, c).unwrap();
        let product = u128::from(a.value()) * u128::from(inverse.value()) % u128::from(p);
        assert_eq!(product, 1, "1 / {n} in F_{p}");
        assert_eq!(c.work_used() - before, 32);
    }
}

#[test]
fn prime_fields_decide_every_zero_test_without_a_charge() {
    let c = &mut roomy();
    let five = PrimeField::new(5, c).unwrap();
    let seven = PrimeField::new(7, c).unwrap();
    let zero = seven.zero(c).unwrap();
    let six = seven.from_integer(&Integer::from(-1_i64), c).unwrap();
    let context = &mut Context::new(Limits::new().with_max_work(0), CancelFlag::new());
    let answer: ZeroTest<Infallible> = seven.zero_test(&zero, context).unwrap();
    assert_eq!(answer, ZeroTest::Zero);
    assert_eq!(seven.zero_test(&six, context).unwrap(), ZeroTest::Nonzero);
    assert!(seven.same_parent(&seven, context).unwrap());
    assert!(
        seven
            .same_parent(&PrimeField::new(7, c).unwrap(), context)
            .unwrap()
    );
    assert!(!five.same_parent(&seven, context).unwrap());
    assert!(!seven.same_parent(&five, context).unwrap());
    assert_eq!(context.work_used(), 0);

    let mut sequence = Sequence::new(0xC0EF_010C);
    for p in PRIMES {
        let field = PrimeField::new(p, c).unwrap();
        let p_i64 = i64::from(p);
        let mut samples = vec![
            field.zero(c).unwrap(),
            field.one(c).unwrap(),
            field.from_integer(&Integer::from(p_i64 - 1), c).unwrap(),
        ];
        for _ in 0..20 {
            let draw = sequence.next_in(0, p_i64 - 1);
            samples.push(field.from_integer(&Integer::from(draw), c).unwrap());
        }
        let mut zeros = 0_usize;
        let mut nonzeros = 0_usize;
        for residue in &samples {
            let mut zero_ctx = Context::new(Limits::new().with_max_work(0), CancelFlag::new());
            let answer: ZeroTest<Infallible> = field.zero_test(residue, &mut zero_ctx).unwrap();
            assert_eq!(zero_ctx.work_used(), 0);
            match answer {
                ZeroTest::Zero => {
                    assert_eq!(residue.value(), 0, "F_{p}: zero residue");
                    zeros += 1;
                }
                ZeroTest::Nonzero => {
                    assert_ne!(residue.value(), 0, "F_{p}: nonzero residue");
                    nonzeros += 1;
                }
            }
        }
        assert!(zeros > 0 && nonzeros > 0, "F_{p}: observed zero & nonzero");
    }
}

// `measure` of a prime field is one node and |r| + 4 bytes for the residue
// r, the cost of the integer r. It takes no context, so it neither charges
// nor fails: the work used after the samples are built does not change.
#[test]
fn prime_fields_measure_their_elements_by_the_storage_formula() {
    let measure: fn(&PrimeField, &PrimeResidue) -> Storage =
        <PrimeField as CoefficientRing>::measure;
    let c = &mut roomy();
    let large = PrimeField::new(4_294_967_291, c).unwrap();
    let seven = PrimeField::new(7, c).unwrap();
    let image = |field: &PrimeField, n: i64, c: &mut Context| {
        field.from_integer(&Integer::from(n), c).unwrap()
    };
    let samples = [
        (large, large.zero(c).unwrap(), Storage::new(1, 4)),
        (large, large.one(c).unwrap(), Storage::new(1, 5)),
        (large, image(&large, 1 << 31, c), Storage::new(1, 32 + 4)),
        (large, image(&large, -1, c), Storage::new(1, 32 + 4)),
        (seven, image(&seven, 10, c), Storage::new(1, 2 + 4)),
        (seven, image(&seven, -1, c), Storage::new(1, 3 + 4)),
    ];
    let used = c.work_used();
    for (field, element, expected) in &samples {
        assert_eq!(measure(field, element), *expected, "{}", element.value());
    }
    assert_eq!(c.work_used(), used);
}

/// The sources of the prime fields, searched for the names of the frames
/// and temporaries of the context.
const PRIME_SOURCES: [&str; 2] = [
    include_str!("../src/coefficient/prime.rs"),
    include_str!("../src/coefficient/prime/traits.rs"),
];

// The element operations open no frame and reserve no temporary: they
// succeed under no frames and under no storage bytes and leave nothing
// retained. `from_integer` is checked under no frames only, since the
// integer division that it calls checks the storage of its result.
#[test]
fn prime_fields_hold_no_frame_or_reservation() {
    let c = &mut roomy();
    let field = PrimeField::new(4_294_967_291, c).unwrap();
    let a = field.from_integer(&Integer::from(3_i64), c).unwrap();
    let b = field.from_integer(&Integer::from(-2_i64), c).unwrap();
    let nothing = Storage::new(0, 0);
    for limits in [
        Limits::new().with_max_frames(0),
        Limits::new().with_max_storage_bytes(0),
    ] {
        let context = &mut Context::new(limits, CancelFlag::new());
        field.zero(context).unwrap();
        field.one(context).unwrap();
        field.negate(&a, context).unwrap();
        field.add(&a, &b, context).unwrap();
        field.subtract(&a, &b, context).unwrap();
        field.multiply(&a, &b, context).unwrap();
        field.inverse(&b, context).unwrap();
        field.divide(&a, &b, context).unwrap();
        field.zero_test(&a, context).unwrap();
        assert_eq!(field.measure(&a), Storage::new(1, 2 + 4));
        assert_eq!(context.retained(), nothing);
        assert_eq!(context.open_frames(), 0);
    }
    let context = &mut Context::new(Limits::new().with_max_frames(0), CancelFlag::new());
    field.from_integer(&Integer::from(-7_i64), context).unwrap();
    assert_eq!(context.retained(), nothing);
    for name in [
        "reserve",
        "release",
        "enter_frame",
        "set_frame_cost",
        "leave_frame",
    ] {
        for source in PRIME_SOURCES {
            assert!(!source.contains(name), "the prime fields name {name}");
        }
    }
}

// A residue of another field that is below the modulus is taken as a
// residue of the receiver, which the methods assume; one at or above it
// fails with `OutsideDomain` before any check or charge, so that the kernel
// of the difference never goes below zero, and `measure` reads its bits.
#[test]
fn a_residue_beyond_the_modulus_is_outside_the_domain() {
    let c = &mut roomy();
    let five = PrimeField::new(5, c).unwrap();
    let seven = PrimeField::new(7, c).unwrap();
    let three = seven.from_integer(&Integer::from(3_i64), c).unwrap();
    let six = seven.from_integer(&Integer::from(6_i64), c).unwrap();
    let one = five.one(c).unwrap();
    let context = &mut cancelled(Limits::new().with_max_integer_bits(0).with_max_work(0));
    let failures = [
        five.negate(&six, context).map(|_| ()),
        five.add(&one, &six, context).map(|_| ()),
        five.subtract(&one, &six, context).map(|_| ()),
        five.subtract(&six, &one, context).map(|_| ()),
        five.multiply(&six, &one, context).map(|_| ()),
        five.inverse(&six, context).map(|_| ()),
        five.divide(&one, &six, context).map(|_| ()),
        five.divide(&six, &one, context).map(|_| ()),
        five.zero_test(&six, context).map(|_| ()),
    ];
    for (index, result) in failures.into_iter().enumerate() {
        let error = result.unwrap_err();
        assert_eq!(outcome(&error), (OUTSIDE_DOMAIN, None), "operation {index}");
    }
    assert_eq!(context.work_used(), 0);
    assert_eq!(five.measure(&six), Storage::new(1, 3 + 4));
    let sum = five.add(&three, &one, c).unwrap();
    assert_eq!(sum.value(), 4);
}

// ---------------------------------------------------------------------------
// The integers and the residue rings

/// The integer of `n`.
fn int(n: i64) -> Integer {
    Integer::from(n)
}

/// The residue ring $\mathbb{Z}/n$.
fn residues(n: i64, c: &mut Context) -> ResidueRing {
    ResidueRing::new(&int(n), c).unwrap()
}

// Exact division in the integers gives the quotient when the divisor
// divides the dividend and the result state `Inexact` otherwise; a zero
// divisor, 0 / 0 included, fails with `DivisionByZero` before any check or
// charge, under no bits and no work.
#[test]
fn integer_exact_division_gives_a_quotient_or_inexact() {
    let c = &mut roomy();
    assert_eq!(
        IntegerRing.exact_divide(&int(12), &int(4), c).unwrap(),
        RingQuotient::Quotient(int(3))
    );
    assert_eq!(
        IntegerRing.exact_divide(&int(-12), &int(4), c).unwrap(),
        RingQuotient::Quotient(int(-3))
    );
    assert_eq!(
        IntegerRing.exact_divide(&int(12), &int(5), c).unwrap(),
        RingQuotient::Inexact
    );
    let none = &mut Context::new(
        Limits::new().with_max_integer_bits(0).with_max_work(0),
        CancelFlag::new(),
    );
    for a in [5, 0] {
        let error = IntegerRing
            .exact_divide(&int(a), &int(0), none)
            .unwrap_err();
        assert_eq!(outcome(&error), (DIVISION_BY_ZERO, None), "{a} / 0");
    }
    assert_eq!(none.work_used(), 0);
}

// The units of the integers are 1 and -1, each its own inverse; any other
// nonzero integer is not a unit, shown by its absolute value; zero fails
// with `DivisionByZero` before any check or charge.
#[test]
fn integer_unit_inverse_gives_the_inverse_or_a_non_unit() {
    let c = &mut roomy();
    for unit in [1, -1] {
        assert_eq!(
            IntegerRing.unit_inverse(&int(unit), c).unwrap(),
            RingInverse::Inverse(int(unit))
        );
    }
    for other in [6, -6] {
        assert_eq!(
            IntegerRing.unit_inverse(&int(other), c).unwrap(),
            RingInverse::NonUnit(int(6))
        );
    }
    let none = &mut Context::new(Limits::new().with_max_work(0), CancelFlag::new());
    let error = IntegerRing.unit_inverse(&int(0), none).unwrap_err();
    assert_eq!(outcome(&error), (DIVISION_BY_ZERO, None));
}

// In Z/9 the unit 2 has the inverse 5, the non-unit 3 gives its factor
// gcd(3, 9) = 3, and zero fails with `DivisionByZero`; in the zero ring Z/1
// the residue 0 is a unit with the inverse 0.
#[test]
fn residue_inverses_give_the_inverse_a_factor_or_division_by_zero() {
    let c = &mut roomy();
    let z9 = residues(9, c);
    assert_eq!(
        z9.unit_inverse(&int(2), c).unwrap(),
        RingInverse::Inverse(int(5))
    );
    assert_eq!(
        z9.unit_inverse(&int(3), c).unwrap(),
        RingInverse::NonUnit(int(3))
    );
    let none = &mut Context::new(Limits::new().with_max_work(0), CancelFlag::new());
    let error = z9.unit_inverse(&int(0), none).unwrap_err();
    assert_eq!(outcome(&error), (DIVISION_BY_ZERO, None));
    let z1 = residues(1, c);
    assert_eq!(z1.one(c).unwrap(), int(0));
    assert_eq!(
        z1.unit_inverse(&int(0), c).unwrap(),
        RingInverse::Inverse(int(0))
    );
}

// A residue ring rejects a modulus of 0 or below, and every method of Z/9
// rejects a residue at or above 9 or below 0, all with `OutsideDomain`
// before any check or charge.
#[test]
fn residue_rings_reject_non_positive_moduli_and_unreduced_residues() {
    let context = &mut cancelled(Limits::new().with_max_integer_bits(0).with_max_work(0));
    for n in [0, -3] {
        let error = ResidueRing::new(&int(n), context).unwrap_err();
        assert_eq!(outcome(&error), (OUTSIDE_DOMAIN, None), "Z/{n}");
    }
    let z9 = residues(9, &mut roomy());
    let one = int(1);
    for bad in [int(9), int(-1)] {
        let failures = [
            z9.negate(&bad, context).map(|_| ()),
            z9.add(&bad, &one, context).map(|_| ()),
            z9.add(&one, &bad, context).map(|_| ()),
            z9.subtract(&bad, &one, context).map(|_| ()),
            z9.subtract(&one, &bad, context).map(|_| ()),
            z9.multiply(&bad, &one, context).map(|_| ()),
            z9.multiply(&one, &bad, context).map(|_| ()),
            z9.zero_test(&bad, context).map(|_| ()),
            z9.unit_inverse(&bad, context).map(|_| ()),
        ];
        for (index, result) in failures.into_iter().enumerate() {
            let error = result.unwrap_err();
            assert_eq!(outcome(&error), (OUTSIDE_DOMAIN, None), "{bad}: {index}");
        }
    }
    assert_eq!(context.work_used(), 0);
}

// The storage cost of an integer element is one node and |z| + 4 bytes,
// read without a charge.
#[test]
fn integer_elements_are_measured_by_their_bits() {
    let c = &mut roomy();
    let used = c.work_used();
    for (z, bytes) in [(0, 4), (1, 5), (-12, 4 + 4), (1 << 40, 41 + 4)] {
        assert_eq!(IntegerRing.measure(&int(z)), Storage::new(1, bytes), "{z}");
    }
    assert_eq!(c.work_used(), used);
}

// The storage cost of a residue is one node and |a| + 4 bytes, the cost of
// the integer a, read without a charge.
#[test]
fn residues_are_measured_by_their_bits() {
    let c = &mut roomy();
    let z9 = residues(9, c);
    let large = ResidueRing::new(&integer_of(1_i128 << 70), c).unwrap();
    let minus_one = large.from_integer(&int(-1), c).unwrap();
    let used = c.work_used();
    assert_eq!(z9.measure(&int(0)), Storage::new(1, 4));
    assert_eq!(z9.measure(&int(8)), Storage::new(1, 4 + 4));
    assert_eq!(large.measure(&minus_one), Storage::new(1, 70 + 4));
    assert_eq!(c.work_used(), used);
}

// The zero tests of the integers and of a residue ring decide every element
// without a charge.
#[test]
fn zero_tests_of_integers_and_residues_are_exact() {
    let context = &mut Context::new(Limits::new().with_max_work(0), CancelFlag::new());
    assert_eq!(
        IntegerRing.zero_test(&int(0), context).unwrap(),
        ZeroTest::Zero
    );
    assert_eq!(
        IntegerRing.zero_test(&int(-3), context).unwrap(),
        ZeroTest::Nonzero
    );
    let z6 = residues(6, &mut roomy());
    assert_eq!(z6.zero_test(&int(0), context).unwrap(), ZeroTest::Zero);
    assert_eq!(z6.zero_test(&int(3), context).unwrap(), ZeroTest::Nonzero);
    assert_eq!(context.work_used(), 0);
}

/// The sources of the integers, the residue rings and the maps, searched
/// for the names of the frames and temporaries of the context.
const RING_SOURCES: [&str; 3] = [
    include_str!("../src/coefficient/integers.rs"),
    include_str!("../src/coefficient/residue.rs"),
    include_str!("../src/coefficient/maps.rs"),
];

// The scalar operations of the integers and the residue rings, and the maps,
// open no frame and reserve no temporary: they succeed under no frames and
// leave nothing retained.
#[test]
fn scalar_operations_and_maps_hold_no_frame_or_reservation() {
    let roomy = &mut roomy();
    let z6 = residues(6, roomy);
    let f7 = PrimeField::new(7, roomy).unwrap();
    let half = Rational::new(int(1), int(2), roomy).unwrap();
    let nothing = Storage::new(0, 0);
    let c = &mut Context::new(Limits::new().with_max_frames(0), CancelFlag::new());
    let (a, b) = (int(5), int(-3));
    IntegerRing.zero(c).unwrap();
    IntegerRing.one(c).unwrap();
    IntegerRing.from_integer(&a, c).unwrap();
    IntegerRing.negate(&a, c).unwrap();
    IntegerRing.add(&a, &b, c).unwrap();
    IntegerRing.subtract(&a, &b, c).unwrap();
    IntegerRing.multiply(&a, &b, c).unwrap();
    IntegerRing.exact_divide(&a, &b, c).unwrap();
    IntegerRing.unit_inverse(&b, c).unwrap();
    let (r, s) = (int(5), int(3));
    z6.zero(c).unwrap();
    z6.one(c).unwrap();
    z6.from_integer(&b, c).unwrap();
    z6.negate(&r, c).unwrap();
    z6.add(&r, &s, c).unwrap();
    z6.subtract(&s, &r, c).unwrap();
    z6.multiply(&r, &s, c).unwrap();
    z6.unit_inverse(&r, c).unwrap();
    z6.unit_inverse(&s, c).unwrap();
    IntegerEmbedding::new(Rationals).map(&b, c).unwrap();
    IntegerEmbedding::new(f7).map(&b, c).unwrap();
    IntegerEmbedding::new(z6.clone()).map(&b, c).unwrap();
    field_properties::ok("Q -> F_7", RationalReduction::new(f7).map(&half, c));
    assert_eq!(c.retained(), nothing);
    assert_eq!(c.open_frames(), 0);
    for name in [
        "reserve",
        "release",
        "enter_frame",
        "set_frame_cost",
        "leave_frame",
    ] {
        for source in RING_SOURCES {
            assert!(!source.contains(name), "the rings name {name}");
        }
    }
}

// Negative: the reduction of the rationals into F_7 is not defined at 1/7,
// whose denominator 7 divides, and gives the result state `NotInDomain`, not
// an error, with the work of the reduction of the denominator alone, two
// units, which the zero test does not add to: under exactly that work it
// gives `NotInDomain`, and under one unit less it fails at the reduction
// with `ResourceLimit` for the work, as any charge does. The same holds for
// -3/14 and 5/49 in F_7 and for 1/2 and 3/4 in F_2, while 1/2 and -3/4 are
// mapped to 4 and 1 in F_7 and 5/3 to 1 in F_2.
#[test]
fn reduction_outside_its_domain_is_not_in_domain() {
    let built = &mut roomy();
    let f7 = PrimeField::new(7, built).unwrap();
    let f2 = PrimeField::new(2, built).unwrap();
    for (field, n, d) in [
        (f7, 1, 7),
        (f7, -3, 14),
        (f7, 5, 49),
        (f2, 1, 2),
        (f2, 3, 4),
    ] {
        let reduction = RationalReduction::new(field);
        let a = q(n, d);
        let measured = &mut fresh();
        field.from_integer(a.denominator(), measured).unwrap();
        let work = measured.work_used();
        assert_eq!(work, 2, "the reduction of the denominator of {a}");
        let c = &mut Context::new(Limits::new().with_max_work(work), CancelFlag::new());
        let image = reduction.map(&a, c).unwrap();
        assert!(matches!(image, MapResult::NotInDomain), "{a}: {image:?}");
        assert_eq!(c.work_used(), work, "the work of {a}");
        let short = &mut Context::new(Limits::new().with_max_work(work - 1), CancelFlag::new());
        let error = reduction.map(&a, short).unwrap_err();
        assert_eq!(
            outcome(&error),
            (
                ErrorKind::ResourceLimit,
                Some(LimitId::Field(LimitField::Work))
            ),
            "{a} under {} units",
            work - 1
        );
    }
    for (field, n, d, expected) in [(f7, 1, 2, 4), (f7, -3, 4, 1), (f2, 5, 3, 1)] {
        let a = q(n, d);
        match RationalReduction::new(field).map(&a, &mut fresh()).unwrap() {
            MapResult::Mapped(image) => assert_eq!(image.value(), expected, "{a}"),
            other => panic!("{a}: {other:?}"),
        }
    }
}

/// The outcome of a witness: the text of its value, or the kind of its
/// failure with the limit that it names.
fn witness_text<T: std::fmt::Display>(result: Result<T>) -> String {
    match result {
        Ok(value) => value.to_string(),
        Err(error) => match outcome(&error) {
            (ErrorKind::ResourceLimit, Some(LimitId::Field(field))) => {
                format!("ResourceLimit({field:?})")
            }
            (kind, _) => format!("{kind:?}"),
        },
    }
}

/// A witness of the earlier implementation's specification that the
/// integers and the residue rings run: the theorem, its stated bounds
/// recomputed by the storage formulas of kalyx, its call and its expected
/// outcome, and the bits, if the theorem names them, at which it has no
/// value.
struct RingWitness {
    theorem: &'static str,
    bits: u64,
    nodes: u64,
    bytes: u64,
    call: fn(&mut Context) -> String,
    expected: &'static str,
    no_value: Option<u64>,
}

/// The ring $\mathbb{Z}/n$, built outside the context of a witness.
fn ring(n: i64) -> ResidueRing {
    ResidueRing::new(&int(n), &mut roomy()).unwrap()
}

/// The quotient $a / b$ in $\mathbb{Z}/n$ as the witnesses compose it: the
/// unit inverse of the divisor, then the product.
fn residue_quotient(
    ring: &ResidueRing,
    a: &Integer,
    b: &Integer,
    c: &mut Context,
) -> Result<Integer> {
    match ring.unit_inverse(b, c)? {
        RingInverse::Inverse(inverse) => ring.multiply(a, &inverse, c),
        other => panic!("{b} is not a unit: {other:?}"),
    }
}

/// The witnesses of the map of the integers into the rationals and of the
/// residue rings in
/// `cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:verification/Casxi/Spec/IntegerRings.lean`;
/// those of the pair check of two residue rings run in
/// `src/coefficient/tests.rs`.
const RING_WITNESSES: [RingWitness; 10] = [
    RingWitness {
        theorem: "intRationals_must_return",
        bits: 4,
        nodes: 1,
        bytes: 8,
        call: |c| {
            witness_text(match IntegerEmbedding::new(Rationals).map(&int(-12), c) {
                Ok(MapResult::Mapped(image)) => Ok(image),
                Ok(other) => panic!("the map of the integers is total: {other:?}"),
                Err(error) => Err(error),
            })
        },
        expected: "-12",
        no_value: Some(3),
    },
    RingWitness {
        theorem: "residueModulus_must_return (-3)",
        bits: 2,
        nodes: 1,
        bytes: 7,
        call: |c| witness_text(ResidueRing::new(&int(-3), c).map(|r| r.modulus().clone())),
        expected: "Fault(OutsideDomain)",
        no_value: None,
    },
    RingWitness {
        theorem: "residueModulus_must_return (7)",
        bits: 3,
        nodes: 1,
        bytes: 7,
        call: |c| witness_text(ResidueRing::new(&int(7), c).map(|r| r.modulus().clone())),
        expected: "7",
        no_value: None,
    },
    RingWitness {
        theorem: "residueOp_must_return (5 + 4)",
        bits: 3,
        nodes: 3,
        bytes: 21,
        call: |c| witness_text(ring(7).add(&int(5), &int(4), c)),
        expected: "2",
        no_value: None,
    },
    RingWitness {
        theorem: "residueOp_must_return (5 - 4)",
        bits: 3,
        nodes: 3,
        bytes: 21,
        call: |c| witness_text(ring(7).subtract(&int(5), &int(4), c)),
        expected: "1",
        no_value: None,
    },
    RingWitness {
        theorem: "residueOp_must_return (3 * 5)",
        bits: 5,
        nodes: 3,
        bytes: 21,
        call: |c| witness_text(ring(7).multiply(&int(3), &int(5), c)),
        expected: "1",
        no_value: None,
    },
    RingWitness {
        theorem: "residueNeg_must_return",
        bits: 3,
        nodes: 2,
        bytes: 13,
        call: |c| witness_text(ring(7).negate(&int(3), c)),
        expected: "4",
        no_value: Some(2),
    },
    RingWitness {
        theorem: "residueDiv_must_return (1 / 3)",
        bits: 5,
        nodes: 6,
        bytes: 42,
        call: |c| witness_text(residue_quotient(&ring(7), &int(1), &int(3), c)),
        expected: "5",
        no_value: None,
    },
    RingWitness {
        theorem: "residueDiv_must_return (3 / 0)",
        bits: 3,
        nodes: 3,
        bytes: 17,
        call: |c| witness_text(residue_quotient_by_zero(&ring(7), c)),
        expected: "Fault(DivisionByZero)",
        no_value: None,
    },
    RingWitness {
        theorem: "residueInverse_zero_witness (Z/9)",
        bits: 4,
        nodes: 2,
        bytes: 12,
        call: |c| witness_text(ring(9).unit_inverse(&int(0), c).map(|_| 0)),
        expected: "Fault(DivisionByZero)",
        no_value: None,
    },
];

/// The quotient $3 / 0$ in `ring`, composed as the witnesses compose a
/// quotient: the unit inverse of the divisor fails first.
fn residue_quotient_by_zero(ring: &ResidueRing, c: &mut Context) -> Result<Integer> {
    residue_quotient(ring, &int(3), &int(0), c)
}

/// The bounds of `witness` with every other field at 0 and `max_work` at
/// `work`.
fn tight_ring_limits(witness: &RingWitness, work: u64) -> Limits {
    Limits::new()
        .with_max_work(work)
        .with_max_input_bytes(0)
        .with_max_output_bytes(0)
        .with_max_depth(0)
        .with_max_nodes(witness.nodes)
        .with_max_storage_bytes(witness.bytes)
        .with_max_integer_bits(witness.bits)
        .with_max_exponent(0)
        .with_max_frames(0)
}

// The witnesses of the earlier implementation's specification for the map
// of the integers into the rationals and for the residue rings, each at its
// stated bounds recomputed by the storage formulas of kalyx: it returns its
// expected outcome, again with every other limit at 0 and exactly the work
// that it used, and, where the theorem names them, one bit below fails with
// the limit `max_integer_bits`.
#[test]
fn the_stated_bounds_of_the_residue_and_map_witnesses_admit_their_results() {
    for witness in &RING_WITNESSES {
        let name = witness.theorem;
        let limits = Limits::new()
            .with_max_integer_bits(witness.bits)
            .with_max_nodes(witness.nodes)
            .with_max_storage_bytes(witness.bytes);
        let context = &mut Context::new(limits, CancelFlag::new());
        assert_eq!((witness.call)(context), witness.expected, "{name}");
        let work = context.work_used();
        let tight = &mut Context::new(tight_ring_limits(witness, work), CancelFlag::new());
        assert_eq!((witness.call)(tight), witness.expected, "{name}: tight");
        assert_eq!(tight.work_used(), work, "{name}: tight work");
        if let Some(bits) = witness.no_value {
            let below = &mut Context::new(limits.with_max_integer_bits(bits), CancelFlag::new());
            assert_eq!(
                (witness.call)(below),
                "ResourceLimit(IntegerBits)",
                "{name}: {bits} bits"
            );
        }
    }
}

/// An operation that builds a value of at most `bits` bits for `amount`
/// units: under one bit less it fails with `ResourceLimit` naming
/// `max_integer_bits` and charges nothing, with one unit less it fails with
/// `ResourceLimit` naming `max_work`, and with both it charges `amount`.
fn assert_checked_and_charged<T>(
    what: &str,
    bits: u64,
    amount: u64,
    run: &dyn Fn(&mut Context) -> Result<T>,
) {
    let limits = Limits::new().with_max_integer_bits(bits);
    let narrow = &mut Context::new(limits.with_max_integer_bits(bits - 1), CancelFlag::new());
    let error = run(narrow).err().unwrap();
    let integer_bits = Some(LimitId::Field(LimitField::IntegerBits));
    assert_eq!(
        outcome(&error),
        (ErrorKind::ResourceLimit, integer_bits),
        "{what}"
    );
    assert_eq!(
        narrow.work_used(),
        0,
        "{what}: a rejected bound charges nothing"
    );
    let short = &mut Context::new(limits.with_max_work(amount - 1), CancelFlag::new());
    let error = run(short).err().unwrap();
    let work = Some(LimitId::Field(LimitField::Work));
    assert_eq!(outcome(&error), (ErrorKind::ResourceLimit, work), "{what}");
    let exact = &mut Context::new(limits.with_max_work(amount), CancelFlag::new());
    assert!(run(exact).is_ok(), "{what}");
    assert_eq!(exact.work_used(), amount, "{what}");
}

// The bounds and the charges of the contract for the new elements of the
// integers and of the residue rings Z/9 and Z/2^70: each operation checks
// its bound before any charge and charges the stated amount, and a new
// residue is admitted by its storage cost.
#[test]
fn integers_and_residue_rings_check_and_charge_new_elements() {
    let wide = Integer::from(1_u64 << 40);
    let zero = &mut Context::new(Limits::new().with_max_integer_bits(0), CancelFlag::new());
    assert_eq!(IntegerRing.zero(zero).unwrap(), int(0));
    assert_eq!(zero.work_used(), 1, "0 in Z charges one unit");
    assert_checked_and_charged("1 in Z", 1, 1, &|c| IntegerRing.one(c));
    assert_checked_and_charged("12 / 4 in Z", 4, 1, &|c| {
        IntegerRing.exact_divide(&int(12), &int(4), c)
    });
    assert_checked_and_charged("1 / 6 in Z", 3, 2, &|c| {
        IntegerRing.unit_inverse(&int(6), c)
    });
    assert_checked_and_charged("-12 * 1 in Z", 4, 1, &|c| {
        IntegerRing.from_integer(&int(-12), c)
    });
    assert_checked_and_charged("1 / -1 in Z", 1, 1, &|c| {
        IntegerRing.unit_inverse(&int(-1), c)
    });
    assert_checked_and_charged("Z/9", 4, 1, &|c| ResidueRing::new(&int(9), c));
    let z9 = ring(9);
    let (a, b) = (int(5), int(7));
    assert_checked_and_charged("0 in Z/9", 4, 1, &|c| z9.zero(c));
    assert_checked_and_charged("1 in Z/9", 4, 1, &|c| z9.one(c));
    assert_checked_and_charged("-1 * 1 in Z/9", 4, 1, &|c| z9.from_integer(&int(-1), c));
    assert_checked_and_charged("2^40 * 1 in Z/9", 41, 1, &|c| z9.from_integer(&wide, c));
    let two_words = integer_of((1_i128 << 70) + 3);
    assert_checked_and_charged("(2^70 + 3) * 1 in Z/9", 71, 2, &|c| {
        z9.from_integer(&two_words, c)
    });
    assert_checked_and_charged("1 / 2 in Z/9", 6, 17, &|c| z9.unit_inverse(&int(2), c));
    assert_checked_and_charged("-a in Z/9", 4, 1, &|c| z9.negate(&a, c));
    assert_checked_and_charged("a + b in Z/9", 4, 1, &|c| z9.add(&a, &b, c));
    assert_checked_and_charged("a - b in Z/9", 4, 1, &|c| z9.subtract(&a, &b, c));
    assert_checked_and_charged("a b in Z/9", 6, 2, &|c| z9.multiply(&a, &b, c));
    let large = ResidueRing::new(&integer_of(1_i128 << 70), &mut roomy()).unwrap();
    let big = integer_of((1_i128 << 69) + 1);
    assert_checked_and_charged("a + a in Z/2^70", 71, 2, &|c| large.add(&big, &big, c));
    assert_checked_and_charged("a a in Z/2^70", 140, 2 * 2 + 3 * 2, &|c| {
        large.multiply(&big, &big, c)
    });
    let storage = Some(LimitId::Field(LimitField::StorageBytes));
    let tight = &mut Context::new(Limits::new().with_max_storage_bytes(5), CancelFlag::new());
    let error = z9.add(&a, &b, tight).unwrap_err();
    assert_eq!(
        outcome(&error),
        (ErrorKind::ResourceLimit, storage),
        "3 needs 6 bytes"
    );
    let enough = &mut Context::new(Limits::new().with_max_storage_bytes(6), CancelFlag::new());
    assert_eq!(z9.add(&a, &b, enough).unwrap(), int(3));
}

// ---------------------------------------------------------------------------
// The integers and the residue rings under the property-testing tool

fn integer_and_residue_ring_laws(seed: u64) {
    let integers = IntegerAdapter::new();
    associativity(&integers, seed);
    commutativity(&integers, seed ^ 1);
    distributivity(&integers, seed ^ 2);
    for ring in residue_rings() {
        associativity(&ring, seed);
        commutativity(&ring, seed ^ 1);
        distributivity(&ring, seed ^ 2);
    }
}

// The ring part of the property tests: associativity, commutativity and
// distributivity from fixed seeds, 1,000 cases each against the model and
// 50 of large operands, the ring axioms on fixed inputs and the agreement
// with the model, and the characteristic, zero for Z and n for Z/n, for Z
// and for Z/n with the moduli of the tool's `rings` module. The zero ring
// is not run, as that module states.
#[test]
fn integer_and_residue_rings_satisfy_the_ring_laws() {
    integer_and_residue_ring_laws(0x2A71_0B5E);
    let mut sequence = Sequence::new(0x2A71_0B60);
    let integers = IntegerAdapter::new();
    let values: Vec<Integer> = [-7_i64, -2, -1, 0, 1, 2, 3, 12, 1 << 33]
        .iter()
        .map(|&n| int(n))
        .collect();
    let all = triples(values.len(), 2_000, &mut sequence);
    ring_axioms(&integers, &values, &all);
    let pairs_of_integers = pairs(values.len(), 81, &mut sequence);
    ring_model_agreement(
        &integers,
        &values,
        &pairs_of_integers,
        &[0, 1, -1, 7, -65_521],
        60,
    );
    characteristic_zero(&integers, &[1, -1, 7, -65_521, i64::MAX]);
    for ring in residue_rings() {
        let n = ring.modulus();
        let drawn: Vec<u64> = (0..30)
            .map(|_| u64::try_from(sequence.next_in(0, i64::try_from(n - 1).unwrap())).unwrap())
            .collect();
        let mut residues: Vec<u64> = [0, 1 % n, n - 1, n / 2].to_vec();
        residues.extend(drawn);
        let values: Vec<Integer> = residues.iter().map(|&r| Integer::from(r)).collect();
        let all = triples(values.len(), 2_000, &mut sequence);
        ring_axioms(&ring, &values, &all);
        let some = pairs(values.len(), 400, &mut sequence);
        let integers = [
            0,
            1,
            -1,
            7,
            -65_521,
            i64::try_from(n).unwrap(),
            -i64::try_from(n).unwrap(),
        ];
        ring_model_agreement(&ring, &values, &some, &integers, 120);
        characteristic_prime(&ring, &integers);
    }
}

fn ring_accounting_of_integers_and_residues(check: Check) {
    let limits = Limits::new();
    let runs = ring_accounting(
        check,
        &IntegerAdapter::new(),
        &limits,
        &integer_accounting_elements(),
    );
    assert_eq!(runs, 5 + 4 * 4 + 4);
    for ring in residue_rings() {
        let elements = residue_accounting_elements(&ring);
        let runs = ring_accounting(check, &ring, &limits, &elements);
        assert_eq!(runs, 5 + 5 * 4 + 5, "{}", ring.label());
    }
}

#[test]
fn integer_and_residue_rings_are_charged_exactly_and_roll_back() {
    ring_accounting_of_integers_and_residues(Check::Work);
}

#[test]
fn integer_and_residue_rings_are_cancelled_at_every_charge_point() {
    ring_accounting_of_integers_and_residues(Check::Cancellation);
}

// ---------------------------------------------------------------------------
// The maps under the property-testing tool

/// The seed of the inputs of the maps.
const MAP_SEED: u64 = 0x2A71_0B70;

/// The image of an element of the domain of a map, which must be mapped.
fn mapped<E>(what: &str, result: Result<MapResult<E>>) -> Result<E> {
    match result? {
        MapResult::Mapped(image) => Ok(image),
        MapResult::NotInDomain => panic!("{what}: an element of the domain is not in it"),
        _ => panic!("{what}: an outcome other than Mapped and NotInDomain"),
    }
}

/// The integers of the map checks: 0, 1 and -1, then 40 drawn from
/// `sequence`, in turn at most 16, $2^{20}$, $2^{40}$ and $2^{61}$ in
/// absolute value, so that the sums and products of two stay in `i128`.
fn map_integers(sequence: &mut Sequence) -> Vec<i128> {
    let mut integers = vec![0, 1, -1];
    for index in 0..40 {
        let bound = [16_i64, 1 << 20, 1 << 40, 1 << 61][index % 4];
        integers.push(i128::from(sequence.next_in(-bound, bound)));
    }
    integers
}

/// The rationals of the model in the domain of the reduction into
/// $\mathbb F_p$: 0 and 1, then 40 drawn with the sampler of the rationals,
/// skipping those whose denominator $p$ divides.
fn reducible(p: u64, sequence: &mut Sequence) -> Vec<Fraction> {
    let p = i128::from(p);
    let mut values = vec![Fraction::new(0, 1), Fraction::new(1, 1)];
    while values.len() < 42 {
        let value = RATIONALS.sample(sequence);
        if value.denominator % p != 0 {
            values.push(value);
        }
    }
    values
}

/// The integers of the accounting checks of the maps, with their text.
fn map_accounting_integers() -> Vec<(String, Integer)> {
    [0, -7, 12, 65_537, i128::from(u64::MAX) * 3 + 1, -(1 << 100)]
        .iter()
        .map(|&n| (n.to_string(), integer_of(n)))
        .collect()
}

/// The rationals of the accounting checks of the reduction into
/// $\mathbb F_p$, with their text: 0, $1/2$, $-3/4$, $-7/3$, $5/p$, outside
/// the domain, and a large rational of the tool.
fn map_accounting_rationals(p: u64) -> Vec<(String, Rational)> {
    let p = i64::try_from(p).unwrap();
    let mut values = vec![q(0, 1), q(1, 2), q(-3, 4), q(-7, 3), q(5, p)];
    values.push(RATIONALS.large(&mut Sequence::new(MAP_SEED ^ 2)));
    values.into_iter().map(|a| (a.to_string(), a)).collect()
}

/// Applies `check` to every edge of the homomorphism graph, 102 runs: the
/// maps of the integers into $\mathbb{Q}$, each prime field and each residue
/// ring of the tool, and the reductions of the rationals into the prime
/// fields.
fn map_accounting_of_the_edges(check: Check) {
    let limits = Limits::new();
    let integers = map_accounting_integers();
    let into_q = IntegerEmbedding::new(Rationals);
    let mut runs = map_accounting(
        check,
        &RATIONALS,
        &limits,
        &|n: &Integer, c: &mut Context| into_q.map(n, c),
        &integers,
    );
    for field in prime_fields() {
        let target = field.ring().0;
        let into = IntegerEmbedding::new(target);
        runs += map_accounting(
            check,
            &field,
            &limits,
            &|n: &Integer, c: &mut Context| into.map(n, c),
            &integers,
        );
        let reduction = RationalReduction::new(target);
        let rationals = map_accounting_rationals(field.modulus());
        runs += map_accounting(
            check,
            &field,
            &limits,
            &|a: &Rational, c: &mut Context| reduction.map(a, c),
            &rationals,
        );
    }
    for ring in residue_rings() {
        let into = IntegerEmbedding::new(ring.ring().0.clone());
        runs += map_accounting(
            check,
            &ring,
            &limits,
            &|n: &Integer, c: &mut Context| into.map(n, c),
            &integers,
        );
    }
    assert_eq!(runs, 6 + 5 * (6 + 6) + 6 * 6);
}

/// The work that `run` charges on a fresh context, where it must succeed.
fn work_of<T>(run: &dyn Fn(&mut Context) -> Result<T>) -> u64 {
    let c = &mut fresh();
    run(c).unwrap();
    c.work_used()
}

/// Checks that each map charges exactly the operations that it names, on
/// the inputs of the accounting checks: the map of the integers into a
/// target the `from_integer` of the target, and the reduction of the
/// rationals the `from_integer` of the denominator and its zero test, and
/// for a rational in the domain also the `from_integer` of the numerator,
/// the inverse of the reduced denominator and the product. The map of 12
/// into the rationals charges one unit, as `from_integer` of `Rationals`
/// does.
fn maps_charge_the_operations_that_they_name() {
    let integers = map_accounting_integers();
    let into_q = IntegerEmbedding::new(Rationals);
    for (text, n) in &integers {
        assert_eq!(
            work_of(&|c| into_q.map(n, c)),
            work_of(&|c| Rationals.from_integer(n, c)),
            "Z -> Q at {text}"
        );
    }
    assert_eq!(work_of(&|c| into_q.map(&int(12), c)), 1);
    for ring in residue_rings() {
        let target = ring.ring().0.clone();
        let into = IntegerEmbedding::new(target.clone());
        for (text, n) in &integers {
            assert_eq!(
                work_of(&|c| into.map(n, c)),
                work_of(&|c| target.from_integer(n, c)),
                "Z -> {} at {text}",
                ring.label()
            );
        }
    }
    for field in prime_fields() {
        let target = field.ring().0;
        let into = IntegerEmbedding::new(target);
        for (text, n) in &integers {
            assert_eq!(
                work_of(&|c| into.map(n, c)),
                work_of(&|c| target.from_integer(n, c)),
                "Z -> {} at {text}",
                field.label()
            );
        }
        let reduction = RationalReduction::new(target);
        for (text, a) in map_accounting_rationals(field.modulus()) {
            let named = work_of(&|c| {
                let denominator = target.from_integer(a.denominator(), c)?;
                if matches!(target.zero_test(&denominator, c)?, ZeroTest::Zero) {
                    return Ok(None);
                }
                let numerator = target.from_integer(a.numerator(), c)?;
                let inverse = target.inverse(&denominator, c)?;
                target.multiply(&numerator, &inverse, c).map(Some)
            });
            assert_eq!(
                work_of(&|c| reduction.map(&a, c)),
                named,
                "Q -> {} at {text}",
                field.label()
            );
        }
    }
}

// Every edge of the homomorphism graph is a ring homomorphism on its domain:
// the maps of the integers into the rationals, into the prime fields of the
// five primes of the tool and into the residue rings of the moduli of its
// `rings` module, and the reductions of the rationals into the five prime
// fields, on the rationals whose denominator p does not divide, map 0 and 1
// to 0 and 1 and preserve sums, differences, negations and products, with
// 1,000 pairs from a fixed seed for each map; every image is canonical. On
// fixed inputs, rationals outside the domain among them, each map is
// charged exactly, rolls back and is cancelled at every charge point, and
// its work is that of the operations that it names.
#[test]
fn every_edge_preserves_zero_one_sums_and_products() {
    let mut sequence = Sequence::new(MAP_SEED);
    let integers = map_integers(&mut sequence);
    let all = pairs(integers.len(), 1_000, &mut sequence);
    assert_eq!(all.len(), 1_000);
    let into_q = IntegerEmbedding::new(Rationals);
    homomorphism(
        &Integers,
        &RATIONALS,
        &|n: &i128, c: &mut Context| mapped("Z -> Q", into_q.map(&integer_of(*n), c)),
        &integers,
        &all,
    );
    for field in prime_fields() {
        let target = field.ring().0;
        let into = IntegerEmbedding::new(target);
        homomorphism(
            &Integers,
            &field,
            &|n: &i128, c: &mut Context| mapped("Z -> F_p", into.map(&integer_of(*n), c)),
            &integers,
            &all,
        );
        let values = reducible(field.modulus(), &mut sequence);
        let some = pairs(values.len(), 1_000, &mut sequence);
        assert_eq!(some.len(), 1_000);
        let reduction = RationalReduction::new(target);
        homomorphism(
            &RationalModel,
            &field,
            &|a: &Fraction, c: &mut Context| {
                mapped("Q -> F_p", reduction.map(&RATIONALS.element(a), c))
            },
            &values,
            &some,
        );
    }
    for ring in residue_rings() {
        let into = IntegerEmbedding::new(ring.ring().0.clone());
        homomorphism(
            &Integers,
            &ring,
            &|n: &i128, c: &mut Context| mapped("Z -> Z/n", into.map(&integer_of(*n), c)),
            &integers,
            &all,
        );
    }
    map_accounting_of_the_edges(Check::Work);
    map_accounting_of_the_edges(Check::Cancellation);
    maps_charge_the_operations_that_they_name();
}

// The two paths from the integers into each prime field of the tool agree:
// the map into the rationals followed by the reduction, and the map of the
// integers into the prime field, on the integers of the map checks from a
// fixed seed, the multiples p, -p, p^2 and 1 - p^2 of the prime and three
// integers beyond 64 bits; both images are canonical and the same.
#[test]
fn parallel_paths_from_the_integers_agree() {
    let mut sequence = Sequence::new(MAP_SEED ^ 1);
    let mut integers = map_integers(&mut sequence);
    integers.extend([1 << 100, 1 - (1 << 100), i128::from(u64::MAX) * 3]);
    let into_q = IntegerEmbedding::new(Rationals);
    for field in prime_fields() {
        let target = field.ring().0;
        let p = i128::from(field.modulus());
        let mut values = integers.clone();
        values.extend([p, -p, p * p, 1 - p * p]);
        let into = IntegerEmbedding::new(target);
        let reduction = RationalReduction::new(target);
        let direct = |n: &i128, c: &mut Context| mapped("Z -> F_p", into.map(&integer_of(*n), c));
        let through = |n: &i128, c: &mut Context| {
            let rational = mapped("Z -> Q", into_q.map(&integer_of(*n), c))?;
            mapped("Q -> F_p", reduction.map(&rational, c))
        };
        commuting_paths(
            &field,
            &values,
            &[("Z -> F_p", &direct), ("Z -> Q -> F_p", &through)],
        );
    }
}

// ---------------------------------------------------------------------------
// The polynomial rings under the property-testing tool

/// The seed of the property checks of the polynomial rings: the families of
/// every ring take it and its variants `^ 1` to `^ 3`, the inputs of the
/// axioms and of the agreement with the model `^ 4`, the pairs of the
/// accounting checks of the ring operations `^ 5`, and the pairs and points
/// of the accounting checks of the algorithms over a coefficient field
/// `^ 6`.
const POLYNOMIAL_RING_SEED: u64 = 0x9017_0B00;

/// The adapter of $\mathbb F_p\[x\]$ over the adapter `field` of
/// $\mathbb F_p$, whose samples draw their coefficients as the field does.
fn prime_polynomial_ring(
    field: &PrimeAdapter,
) -> PolynomialRingAdapter<'_, PrimeField, PrimeAdapter> {
    PolynomialRingAdapter::new(
        primes::polynomial_ring(field),
        field,
        <PrimeAdapter as Modelled>::sample,
    )
}

/// The ring part of the property checks on the polynomial ring of
/// `adapter`: associativity, commutativity, distributivity and the zero
/// test from fixed seeds, 1,000 cases each against the model of coefficient
/// tables, the first three with 50 cases of large operands; the ring axioms
/// on the 24 `inputs` with 600 triples drawn from `sequence`; and the
/// agreement with the model on 30 samples with 400 drawn pairs and on the
/// images of `integers`.
fn polynomial_ring_laws<K, A>(
    adapter: &PolynomialRingAdapter<'_, K, A>,
    inputs: &[Polynomial<K>],
    integers: &[i64],
    sequence: &mut Sequence,
) where
    K: CoefficientRing<Undecided = Infallible>,
    A: Modelled<Ring = Library<K>>,
{
    associativity(adapter, POLYNOMIAL_RING_SEED);
    commutativity(adapter, POLYNOMIAL_RING_SEED ^ 1);
    distributivity(adapter, POLYNOMIAL_RING_SEED ^ 2);
    zero_tests(adapter, POLYNOMIAL_RING_SEED ^ 3);
    let all = triples(inputs.len(), 600, sequence);
    assert_eq!((inputs.len(), all.len()), (24, 600), "{}", adapter.label());
    ring_axioms(adapter, inputs, &all);
    let samples: Vec<Polynomial<K>> = (0..30)
        .map(|_| adapter.element(&adapter.sample(sequence)))
        .collect();
    let some = pairs(samples.len(), 400, sequence);
    assert_eq!(some.len(), 400, "{}", adapter.label());
    ring_model_agreement(adapter, &samples, &some, integers, 120);
}

// The polynomial rings $\mathbb{Q}[x]$ and $\mathbb F_p[x]$, for the five
// primes of the tool, as coefficient rings under the tool: the methods of
// the trait satisfy the ring axioms and decide the zero test, against the
// model of coefficient tables over the model of the coefficient ring, in
// 1,000 cases from fixed seeds for each family and each ring; the ring
// axioms on generated polynomials of degree at most 8 and the agreement
// with the model hold on inputs from a fixed seed; and the characteristic
// is that of the coefficient ring. Every element is built through the
// operations of the ring. The samples of $\mathbb{Q}[x]$ have degree at most
// 3 and coefficients with numerators and denominators of at most 9, which
// the model of i128 fractions serves in products of three.
#[test]
fn polynomial_rings_satisfy_the_ring_axioms_under_the_tool() {
    let mut sequence = Sequence::new(POLYNOMIAL_RING_SEED ^ 4);
    let q = PolynomialRingAdapter::new(polynomial_ring(), &RATIONALS, small_rational);
    let inputs = polynomial_inputs(q.polynomial_ring(), &mut sequence, 23);
    polynomial_ring_laws(&q, &inputs, &INTEGERS, &mut sequence);
    characteristic_zero(&q, &INTEGERS);
    for field in prime_fields() {
        let fp = prime_polynomial_ring(&field);
        let inputs = primes::polynomial_inputs(fp.polynomial_ring(), &field, &mut sequence, 23);
        let integers = primes::integers(field.modulus());
        polynomial_ring_laws(&fp, &inputs, &integers, &mut sequence);
        characteristic_prime(&fp, &integers);
    }
}

/// `check` on `run`, as the tool applies it to each operation.
fn apply<T>(check: Check, limits: &Limits, run: &Run<'_, T>) {
    match check {
        Check::Work => work_accounting(limits, run),
        Check::Cancellation => cancellation(limits, run),
    }
}

/// The pairs of the accounting checks of the ring operations of a
/// polynomial ring: `fixed`, then `count` pairs drawn from the zero
/// polynomial and 39 polynomials of degree at most 3 that `sequence`
/// generates with the coefficients of `coefficient`.
fn polynomial_pairs<K, A>(
    adapter: &PolynomialRingAdapter<'_, K, A>,
    fixed: Vec<(Polynomial<K>, Polynomial<K>)>,
    count: usize,
    sequence: &mut Sequence,
    coefficient: &mut dyn FnMut(&mut Sequence) -> K::Element,
) -> Vec<(Polynomial<K>, Polynomial<K>)>
where
    K: CoefficientRing<Undecided = Infallible>,
    A: Modelled<Ring = Library<K>>,
{
    let generated = polynomials(&adapter.view(), sequence, 39, 3, coefficient);
    let drawn = pairs(generated.len(), count, sequence);
    assert_eq!(drawn.len(), count);
    let mut result = fixed;
    result.extend(
        drawn
            .into_iter()
            .map(|(i, j)| (generated[i].clone(), generated[j].clone())),
    );
    result
}

/// The ten pairs of polynomial rings over `k` of the accounting checks of
/// `same_parent`: the rings in x built twice, the rings in x and in y and
/// the rings in x and in abc in both orders, the rings in abc and in abd,
/// the rings in abc built twice, the rings in x over `k` and over `other` in
/// both orders, and the rings in y over `k` and in abc over `other`.
fn parent_pairs<K>(k: &K, other: &K) -> Vec<(PolynomialRing<K>, PolynomialRing<K>)>
where
    K: CoefficientRing<Undecided = Infallible> + Clone,
{
    let c = &mut roomy();
    let mut ring =
        |coefficients: &K, name: &str| PolynomialRing::new(coefficients.clone(), name, c).unwrap();
    let (x, y, abc) = (ring(k, "x"), ring(k, "y"), ring(k, "abc"));
    let (other_x, other_abc) = (ring(other, "x"), ring(other, "abc"));
    vec![
        (x.clone(), ring(k, "x")),
        (x.clone(), y.clone()),
        (y.clone(), x.clone()),
        (x.clone(), abc.clone()),
        (abc.clone(), x.clone()),
        (abc.clone(), ring(k, "abd")),
        (abc, ring(k, "abc")),
        (x.clone(), other_x.clone()),
        (other_x, x),
        (y, other_abc),
    ]
}

/// Applies `check` to `same_parent` of each of `parents`, through the trait.
/// Returns the number of runs.
fn parent_accounting<K>(
    check: Check,
    limits: &Limits,
    parents: &[(PolynomialRing<K>, PolynomialRing<K>)],
) -> usize
where
    K: CoefficientRing<Undecided = Infallible> + std::fmt::Debug,
{
    let show = |same: &bool| same.to_string();
    let canonical = |_: &bool| true;
    for (left, right) in parents {
        let label = format!("same_parent of {left:?} and {right:?}");
        let inputs = || format!("{left:?} {right:?}");
        let run = |c: &mut Context| CoefficientRing::same_parent(left, right, c);
        let run = Run {
            label: &label,
            run: &run,
            show: &show,
            canonical: &canonical,
            inputs: &inputs,
        };
        apply(check, limits, &run);
    }
    parents.len()
}

/// The cases of the accounting checks of the algorithms over a coefficient
/// field: `fixed`, then 46 pairs drawn as `polynomial_pairs` draws them,
/// each with a point of the coefficient field, zero for every tenth case
/// and otherwise drawn with `coefficient`.
fn algorithm_cases<K, A>(
    adapter: &PolynomialRingAdapter<'_, K, A>,
    fixed: Vec<(Polynomial<K>, Polynomial<K>)>,
    zero: &K::Element,
    sequence: &mut Sequence,
    coefficient: &mut dyn FnMut(&mut Sequence) -> K::Element,
) -> Vec<(Polynomial<K>, Polynomial<K>, K::Element)>
where
    K: CoefficientRing<Undecided = Infallible>,
    A: Modelled<Ring = Library<K>>,
{
    let pairs = polynomial_pairs(adapter, fixed, 46, sequence, coefficient);
    pairs
        .into_iter()
        .enumerate()
        .map(|(index, (a, b))| {
            let point = if index % 10 == 0 {
                zero.clone()
            } else {
                coefficient(sequence)
            };
            (a, b, point)
        })
        .collect()
}

/// Applies `check` to the algorithms over the coefficient field of
/// `adapter` on each of `cases`, two polynomials $a$ and $b$ of `ring` and
/// a point $t$: the remainder alone of $a$ by $b$, the monic form of $a$,
/// the extended GCD of $a$ and $b$, each of its three polynomials
/// canonical, and the value of $a$ at $t$, which must be canonical in the
/// coefficient field. Returns the number of runs and asserts that
/// `zero_divisors` of the remainders, those by the zero polynomial, fail
/// with `DivisionByZero`, which charges nothing.
fn algorithm_accounting<K, A>(
    check: Check,
    adapter: &A,
    ring: &PolynomialRing<K>,
    limits: &Limits,
    cases: &[(Polynomial<K>, Polynomial<K>, K::Element)],
    zero_divisors: usize,
) -> usize
where
    K: CoefficientField<Undecided = Infallible>,
    A: Inspect<Ring = Library<K>>,
{
    let view = Polynomials { ring, adapter };
    let label = format!("polynomials over {}", adapter.label());
    let show = |p: &Polynomial<K>| view.representation(p);
    let canonical = |p: &Polynomial<K>| view.canonical(p, &mut roomy());
    let show_bezout = |e: &PolynomialBezout<K>| {
        format!(
            "({}, {}, {})",
            show(e.left()),
            show(e.right()),
            show(e.gcd())
        )
    };
    let canonical_bezout =
        |e: &PolynomialBezout<K>| canonical(e.left()) && canonical(e.right()) && canonical(e.gcd());
    let show_value = |v: &K::Element| adapter.representation(v);
    let canonical_value = |v: &K::Element| adapter.canonical(v);
    let mut by_zero = 0;
    for (a, b, point) in cases {
        let (x, y, t) = (show(a), show(b), adapter.representation(point));
        let inputs = || format!("{} {} {}", show(a), show(b), adapter.representation(point));
        let remainder = ring.remainder(a, b, &mut roomy());
        let fault = ErrorKind::Fault(FaultKind::DivisionByZero);
        by_zero += usize::from(matches!(remainder, Err(error) if error.kind() == fault));
        let what = format!("{label}: ({x}) rem ({y})");
        let run = |c: &mut Context| ring.remainder(a, b, c);
        let run = Run {
            label: &what,
            run: &run,
            show: &show,
            canonical: &canonical,
            inputs: &inputs,
        };
        apply(check, limits, &run);
        let what = format!("{label}: monic({x})");
        let run = |c: &mut Context| ring.monic(a, c);
        let run = Run {
            label: &what,
            run: &run,
            show: &show,
            canonical: &canonical,
            inputs: &inputs,
        };
        apply(check, limits, &run);
        let what = format!("{label}: the extended GCD of ({x}) and ({y})");
        let run = |c: &mut Context| ring.extended_gcd(a, b, c);
        let run = Run {
            label: &what,
            run: &run,
            show: &show_bezout,
            canonical: &canonical_bezout,
            inputs: &inputs,
        };
        apply(check, limits, &run);
        let what = format!("{label}: ({x}) at {t}");
        let run = |c: &mut Context| ring.evaluate(a, point, c);
        let run = Run {
            label: &what,
            run: &run,
            show: &show_value,
            canonical: &canonical_value,
            inputs: &inputs,
        };
        apply(check, limits, &run);
    }
    assert_eq!(by_zero, zero_divisors, "{label}: divisions by zero");
    4 * cases.len()
}

/// The text of the result of a map into the ring of `target`.
fn map_outcome<K, A>(
    target: &PolynomialRingAdapter<'_, K, A>,
    result: &MapResult<Polynomial<K>>,
) -> String
where
    K: CoefficientRing<Undecided = Infallible>,
    A: Modelled<Ring = Library<K>>,
{
    match result {
        MapResult::Mapped(image) => format!("mapped to {}", target.representation(image)),
        MapResult::NotInDomain => "not in the domain".into(),
        _ => panic!("an outcome other than Mapped and NotInDomain"),
    }
}

/// Applies `check` to the map of each of `sources`, polynomials of the
/// ring of `view`, into the ring of `target` along `map`, coefficient by
/// coefficient: an image, which must be canonical, or the result state
/// `NotInDomain`. The stored form of a source is read through `view`.
/// Returns the number of runs and asserts that `outside` of them are not in
/// the domain.
fn polynomial_map_accounting<K, A, M, B>(
    check: Check,
    target: &PolynomialRingAdapter<'_, K, A>,
    limits: &Limits,
    map: &M,
    view: &Polynomials<'_, M::Source, B>,
    sources: &[Polynomial<M::Source>],
    outside: usize,
) -> usize
where
    K: CoefficientRing<Undecided = Infallible>,
    A: Modelled<Ring = Library<K>>,
    M: CoefficientMap<Target = K>,
    M::Source: CoefficientRing<Undecided = Infallible>,
    B: Inspect<Ring = Library<M::Source>>,
{
    let ring = target.polynomial_ring();
    let show = |result: &MapResult<Polynomial<K>>| map_outcome(target, result);
    let canonical = |result: &MapResult<Polynomial<K>>| match result {
        MapResult::Mapped(image) => target.canonical(image),
        _ => true,
    };
    let mut missed = 0;
    for source in sources {
        let text = view.representation(source);
        let label = format!("the map of {text} into {}", target.label());
        let inputs = || view.representation(source);
        let run = |c: &mut Context| ring.map(map, source, c);
        if matches!(run(&mut roomy()).unwrap(), MapResult::NotInDomain) {
            missed += 1;
        }
        let run = Run {
            label: &label,
            run: &run,
            show: &show,
            canonical: &canonical,
            inputs: &inputs,
        };
        apply(check, limits, &run);
    }
    assert_eq!(
        missed,
        outside,
        "outside the domain of the map into {}",
        target.label()
    );
    sources.len()
}

/// The ten polynomials over the integers of the accounting checks of the
/// maps: 0, 1, $x$, $x^2 + 9$, $7 x + 1$, $65537 x^3 - 7$,
/// $(2^{70} + 3) x^2 + x$, $12 x^5 - 2^{100}$, $2 + 4 x + 6 x^2 + 8 x^3$
/// and $(3 (2^{64} - 1) + 1) + 4294967291 x^4$, of which each target keeps
/// some terms and drops others.
fn integer_polynomials(
    view: &Polynomials<'_, IntegerRing, IntegerAdapter>,
) -> Vec<Polynomial<IntegerRing>> {
    let tables: [&[(u64, i128)]; 10] = [
        &[],
        &[(0, 1)],
        &[(1, 1)],
        &[(0, 9), (2, 1)],
        &[(0, 1), (1, 7)],
        &[(0, -7), (3, 65_537)],
        &[(1, 1), (2, (1 << 70) + 3)],
        &[(0, -(1 << 100)), (5, 12)],
        &[(0, 2), (1, 4), (2, 6), (3, 8)],
        &[(0, i128::from(u64::MAX) * 3 + 1), (4, 4_294_967_291)],
    ];
    let context = &mut roomy();
    tables
        .iter()
        .map(|table| {
            let terms: Vec<(u64, Integer)> =
                table.iter().map(|&(d, n)| (d, integer_of(n))).collect();
            view.polynomial(&terms, context)
        })
        .collect()
}

/// The ten polynomials over the rationals of the accounting checks of the
/// reduction into $\mathbb F_p$: 0, 1, $x / (p + 1) - 3$,
/// $1 / (p + 1) + p x^2$, the polynomials $1/p + x + x^2$, $1 + x/p + x^2$
/// and $1 + x + x^2/p$ with a coefficient outside the domain first, in the
/// middle and last, $5 + x/3 + x^3/2$, $5 + x/3 + x^2/7$, and
/// $x + (2^{127} - 1) / (2^{64} + 1) \cdot x^2$, whose denominator no prime
/// of the tool divides.
fn rational_polynomials(
    p: u64,
    view: &Polynomials<'_, Rationals, field_properties::rationals::RationalAdapter>,
) -> Vec<Polynomial> {
    let p = i64::try_from(p).unwrap();
    let context = &mut roomy();
    let wide = Rational::new(integer_of(i128::MAX), integer_of((1 << 64) + 1), context).unwrap();
    let tables = [
        vec![],
        vec![(0, q(1, 1))],
        vec![(0, q(-3, 1)), (1, q(1, p + 1))],
        vec![(0, q(1, p + 1)), (2, q(p, 1))],
        vec![(0, q(1, p)), (1, q(1, 1)), (2, q(1, 1))],
        vec![(0, q(1, 1)), (1, q(1, p)), (2, q(1, 1))],
        vec![(0, q(1, 1)), (1, q(1, 1)), (2, q(1, p))],
        vec![(0, q(5, 1)), (1, q(1, 3)), (3, q(1, 2))],
        vec![(0, q(5, 1)), (1, q(1, 3)), (2, q(1, 7))],
        vec![(1, q(1, 1)), (2, wide)],
    ];
    tables
        .iter()
        .map(|terms| view.polynomial(terms, context))
        .collect()
}

/// The 6,000 runs of the accounting checks of the polynomial rings, 1,000
/// for each ring. For $\mathbb{Q}\[x\]$: the ring operations of the trait on
/// 155 pairs, the four fixed pairs of the tool and 151 from a fixed seed,
/// with coefficients of up to about 256 bits among them (780 runs); the
/// remainder alone, the monic form, the extended GCD and evaluation on 50
/// cases, the four fixed pairs and 46 from another seed, each with a point
/// (200 runs); `same_parent` on 10 pairs of rings, and the map of the
/// integers on 10 polynomials of $\mathbb{Z}\[x\]$. For each
/// $\mathbb F_p\[x\]$: the ring operations on 153 pairs, the four fixed
/// pairs and 149 from the seed (770 runs), the four algorithms on 50 cases
/// as for $\mathbb{Q}\[x\]$ (200 runs), `same_parent` on 10 pairs, with the
/// field of the next prime as the other coefficient ring, the map of the
/// integers on the same 10 polynomials and the reduction of the rationals
/// on 10 polynomials of $\mathbb{Q}\[x\]$, of which 3 to 5 are outside its
/// domain. The remainders by the fixed pair with the zero divisor, and by
/// the drawn ones, fail with `DivisionByZero` before any charge.
fn polynomial_ring_accounting(check: Check) {
    /// The remainders by the zero polynomial among the 50 cases of the
    /// algorithms, for $\mathbb{Q}\[x\]$ and the five $\mathbb F_p\[x\]$.
    const ZERO_DIVISORS: [usize; 6] = [4, 19, 12, 5, 6, 4];

    let limits = Limits::new();
    let mut sequence = Sequence::new(POLYNOMIAL_RING_SEED ^ 5);
    let integer_adapter = IntegerAdapter::new();
    let zx = PolynomialRing::new(IntegerRing, "x", &mut roomy()).unwrap();
    let integer_view = Polynomials {
        ring: &zx,
        adapter: &integer_adapter,
    };
    let integer_sources = integer_polynomials(&integer_view);
    let q = PolynomialRingAdapter::new(polynomial_ring(), &RATIONALS, small_rational);
    let fixed = accounting_polynomials(q.polynomial_ring());
    let mut coefficient = |s: &mut Sequence| match s.index(16) {
        0 => RATIONALS.large(s),
        _ => field_properties::rationals::coefficient(s),
    };
    let pairs = polynomial_pairs(&q, fixed, 151, &mut sequence, &mut coefficient);
    let mut runs = ring_accounting(check, &q, &limits, &pairs);
    assert_eq!(runs, 5 + 5 * 155);
    let mut algorithms = Sequence::new(POLYNOMIAL_RING_SEED ^ 6);
    let fixed = accounting_polynomials(q.polynomial_ring());
    let zero = Rational::from(0_i64);
    let cases = algorithm_cases(&q, fixed, &zero, &mut algorithms, &mut coefficient);
    let ring = q.polynomial_ring();
    let algorithm_runs =
        algorithm_accounting(check, &RATIONALS, ring, &limits, &cases, ZERO_DIVISORS[0]);
    assert_eq!(algorithm_runs, 4 * 50);
    runs += algorithm_runs;
    runs += parent_accounting(check, &limits, &parent_pairs(&Rationals, &Rationals));
    let into_q = IntegerEmbedding::new(Rationals);
    runs += polynomial_map_accounting(
        check,
        &q,
        &limits,
        &into_q,
        &integer_view,
        &integer_sources,
        0,
    );
    assert_eq!(runs, 1_000, "{}", q.label());
    let fields = prime_fields();
    let outside = [4, 5, 4, 3, 3];
    for (index, field) in fields.iter().enumerate() {
        let target = *field.field();
        let other = *fields[(index + 1) % fields.len()].field();
        let fp = prime_polynomial_ring(field);
        let fixed = primes::accounting_polynomials(fp.polynomial_ring(), field);
        let mut coefficient = |s: &mut Sequence| field.element(&field.sample(s));
        let pairs = polynomial_pairs(&fp, fixed, 149, &mut sequence, &mut coefficient);
        let mut runs = ring_accounting(check, &fp, &limits, &pairs);
        assert_eq!(runs, 5 + 5 * 153);
        let fixed = primes::accounting_polynomials(fp.polynomial_ring(), field);
        let zero = field.element(&0);
        let cases = algorithm_cases(&fp, fixed, &zero, &mut algorithms, &mut coefficient);
        let ring = fp.polynomial_ring();
        let by_zero = ZERO_DIVISORS[index + 1];
        let algorithm_runs = algorithm_accounting(check, field, ring, &limits, &cases, by_zero);
        assert_eq!(algorithm_runs, 4 * 50);
        runs += algorithm_runs;
        runs += parent_accounting(check, &limits, &parent_pairs(&target, &other));
        let into = IntegerEmbedding::new(target);
        runs += polynomial_map_accounting(
            check,
            &fp,
            &limits,
            &into,
            &integer_view,
            &integer_sources,
            0,
        );
        let rational_view = Polynomials {
            ring: q.polynomial_ring(),
            adapter: &RATIONALS,
        };
        let rational_sources = rational_polynomials(field.modulus(), &rational_view);
        runs += polynomial_map_accounting(
            check,
            &fp,
            &limits,
            &RationalReduction::new(target),
            &rational_view,
            &rational_sources,
            outside[index],
        );
        assert_eq!(runs, 1_000, "{}", fp.label());
    }
}

// The work accounting of the polynomial rings as coefficient rings, 1,000
// runs for each of $\mathbb{Q}[x]$ and $\mathbb F_p[x]$ for the five primes of
// the tool, on fixed inputs and inputs from fixed seeds: the ring
// operations of the trait; the remainder alone, the monic form, the
// extended GCD and evaluation, with a remainder by the zero polynomial,
// which fails before any charge; `same_parent`; and the map coefficient by
// coefficient into the ring, with sources whose coefficient outside the
// domain of the map comes first, in the middle or last. Each run is charged
// exactly and rolls back as the tool checks it, and leaves
// `Context::retained()` as it found it.
#[test]
fn polynomial_rings_are_charged_exactly_and_roll_back() {
    polynomial_ring_accounting(Check::Work);
}

// The cancellation of the same 6,000 runs: a cancellation injected at each
// charge point of a run stops it there with `Cancelled`, and the run leaves
// `Context::retained()` as it found it.
#[test]
fn polynomial_rings_are_cancelled_at_every_charge_point() {
    polynomial_ring_accounting(Check::Cancellation);
}

// ---------------------------------------------------------------------------
// The multivariate polynomial rings under the property-testing tool

/// Fixed seed for the multivariate polynomial ring property and accounting tests.
const MULTIVARIATE_RING_SEED: u64 = 0x4D56_0B00;

/// Builds a multivariate ring adapter over $\mathbb{F}_p[x, y]$ with `order`.
fn prime_multivariate_ring(
    field: &PrimeAdapter,
    order: MonomialOrder,
) -> MultivariateRingAdapter<'_, PrimeField, PrimeAdapter> {
    let ring = MultivariateRing::new(*field.field(), &["x", "y"], order, &mut roomy()).unwrap();
    MultivariateRingAdapter::new(ring, field, <PrimeAdapter as Modelled>::sample)
}

/// Runs the ring-property checks on `adapter`: associativity, commutativity,
/// distributivity and zero tests (1,000 seeded cases each against the sparse
/// multivariate model, plus 50 large cases), ring axioms on 24 inputs with
/// 600 drawn triples, and model agreement on 30 samples with 400 drawn pairs.
fn multivariate_ring_laws<K, A>(
    adapter: &MultivariateRingAdapter<'_, K, A>,
    inputs: &[MultivariatePolynomial<K>],
    integers: &[i64],
    sequence: &mut Sequence,
    seed_offset: u64,
) where
    K: CoefficientRing<Undecided = Infallible>,
    A: Modelled<Ring = Library<K>>,
{
    let seed = MULTIVARIATE_RING_SEED ^ seed_offset;
    associativity(adapter, seed);
    commutativity(adapter, seed ^ 1);
    distributivity(adapter, seed ^ 2);
    zero_tests(adapter, seed ^ 3);
    let all = triples(inputs.len(), 600, sequence);
    assert_eq!((inputs.len(), all.len()), (24, 600), "{}", adapter.label());
    ring_axioms(adapter, inputs, &all);
    let samples: Vec<MultivariatePolynomial<K>> = (0..30)
        .map(|_| adapter.element(&adapter.sample(sequence)))
        .collect();
    let some = pairs(samples.len(), 400, sequence);
    assert_eq!(some.len(), 400, "{}", adapter.label());
    ring_model_agreement(adapter, &samples, &some, integers, 120);
}

// The multivariate rings $\mathbb{Q}[x, y]$ and $\mathbb{F}_p[x, y]$ for the
// five primes satisfy the ring axioms, canonical uniqueness, model agreement,
// characteristic (including additive Frobenius), and exact three-valued
// `ZeroTest` across 1,000 seeded cases each under `GradedReverseLex`, `Lex`
// and `Block { first: 1 }`.
#[test]
fn multivariate_rings_satisfy_ring_axioms_under_property_tool() {
    let orders = [
        MonomialOrder::GradedReverseLex,
        MonomialOrder::Lex,
        MonomialOrder::block(1),
    ];
    let mut sequence = Sequence::new(MULTIVARIATE_RING_SEED ^ 4);

    for (ord_idx, &order) in orders.iter().enumerate() {
        let q_ring = MultivariateRing::new(Rationals, &["x", "y"], order, &mut roomy()).unwrap();
        let q = MultivariateRingAdapter::new(q_ring, &RATIONALS, small_rational);
        let mut q_coeff = |s: &mut Sequence| RATIONALS.element(&small_rational(&RATIONALS, s));
        let inputs = multivariate_inputs(&q, &mut sequence, 23, 3, &mut q_coeff);
        multivariate_ring_laws(&q, &inputs, &INTEGERS, &mut sequence, (ord_idx as u64) << 4);
        characteristic_zero(&q, &INTEGERS);
    }

    for (prime_idx, field) in prime_fields().into_iter().enumerate() {
        let p = field.modulus();
        let integers = primes::integers(p);
        for (ord_idx, &order) in orders.iter().enumerate() {
            let fp = prime_multivariate_ring(&field, order);
            let mut fp_coeff = |s: &mut Sequence| field.element(&field.sample(s));
            let inputs = multivariate_inputs(&fp, &mut sequence, 23, 3, &mut fp_coeff);
            let offset = ((prime_idx as u64 + 1) << 8) ^ ((ord_idx as u64) << 4);
            multivariate_ring_laws(&fp, &inputs, &integers, &mut sequence, offset);
            characteristic_prime(&fp, &integers);
            if ord_idx == 0 {
                if p <= 7 {
                    let frob_inputs = multivariate_inputs(&fp, &mut sequence, 15, 2, &mut fp_coeff);
                    let frob_pairs = pairs(frob_inputs.len(), 60, &mut sequence);
                    additive_frobenius(&fp, &frob_inputs, &frob_pairs);
                } else {
                    let const_inputs: Vec<MultivariatePolynomial<PrimeField>> = (0..16)
                        .map(|_| {
                            fp.assembled(&[(
                                vec![0, 0],
                                field.element(&field.sample(&mut sequence)),
                            )])
                        })
                        .collect();
                    let frob_pairs = pairs(const_inputs.len(), 60, &mut sequence);
                    additive_frobenius(&fp, &const_inputs, &frob_pairs);
                }
            }
        }
    }
}

/// Builds 117 pairs of multivariate polynomials for `ring_accounting` (5 + 5 * 117 = 590 runs).
fn multivariate_accounting_pairs<K, A>(
    adapter: &MultivariateRingAdapter<'_, K, A>,
    zero: &K::Element,
    one: &K::Element,
    two: &K::Element,
    sequence: &mut Sequence,
    coefficient: &mut dyn FnMut(&mut Sequence) -> K::Element,
) -> Vec<(MultivariatePolynomial<K>, MultivariatePolynomial<K>)>
where
    K: CoefficientRing<Undecided = Infallible>,
    A: Modelled<Ring = Library<K>>,
{
    let zero_poly = adapter.assembled(&[]);
    let x = adapter.assembled(&[(vec![1, 0], one.clone())]);
    let y = adapter.assembled(&[(vec![0, 1], one.clone())]);
    let p1 = adapter.assembled(&[
        (vec![0, 0], two.clone()),
        (vec![1, 0], one.clone()),
        (vec![1, 1], two.clone()),
    ]);
    let p2 = adapter.assembled(&[(vec![0, 1], one.clone()), (vec![2, 0], two.clone())]);
    let c0 = adapter.assembled(&[(vec![0, 0], zero.clone())]);
    let mut result = vec![(p1, p2), (x, y), (zero_poly.clone(), c0)];
    let generated = multivariate_inputs(adapter, sequence, 30, 2, coefficient);
    let drawn = pairs(generated.len(), 114, sequence);
    assert_eq!(drawn.len(), 114);
    result.extend(
        drawn
            .into_iter()
            .map(|(i, j)| (generated[i].clone(), generated[j].clone())),
    );
    assert_eq!(result.len(), 117);
    result
}

/// Builds 100 cases for `multivariate_ops_accounting` (4 * 100 = 400 runs).
fn multivariate_op_cases<K, A>(
    adapter: &MultivariateRingAdapter<'_, K, A>,
    sequence: &mut Sequence,
    coefficient: &mut dyn FnMut(&mut Sequence) -> K::Element,
) -> Vec<MultivariateOpCase<K>>
where
    K: CoefficientRing<Undecided = Infallible>,
    A: Modelled<Ring = Library<K>>,
{
    let polys = multivariate_inputs(adapter, sequence, 99, 2, coefficient);
    assert_eq!(polys.len(), 100);
    let linear = multivariate_inputs(adapter, sequence, 20, 1, coefficient);
    polys
        .into_iter()
        .enumerate()
        .map(|(index, polynomial)| {
            let exponent = (index % 4) as u64;
            let variable = match index % 15 {
                14 => "z",
                _ if index % 2 == 0 => "x",
                _ => "y",
            }
            .to_owned();
            let point = if index % 20 == 19 {
                vec![coefficient(sequence)]
            } else {
                vec![coefficient(sequence), coefficient(sequence)]
            };
            let mut bindings = BTreeMap::new();
            match index % 4 {
                0 => {
                    bindings.insert("x".to_owned(), linear[index % linear.len()].clone());
                }
                1 => {
                    bindings.insert("x".to_owned(), linear[index % linear.len()].clone());
                    bindings.insert("y".to_owned(), linear[(index + 1) % linear.len()].clone());
                }
                2 => {
                    bindings.insert("y".to_owned(), linear[index % linear.len()].clone());
                }
                _ => {
                    if index % 16 == 15 {
                        bindings.insert("z".to_owned(), linear[0].clone());
                    }
                }
            }
            MultivariateOpCase {
                polynomial,
                exponent,
                variable,
                point,
                bindings,
            }
        })
        .collect()
}

/// Runs 1,000 work-accounting or cancellation checks for $\mathbb{Q}[x, y]$
/// and 1,000 for each $\mathbb{F}_p[x, y]$ (590 `CoefficientRing` element/zero-test
/// runs + 400 `power`/`derivative`/`evaluate`/`substitute` runs + 10 `same_parent` runs).
fn multivariate_ring_accounting(check: Check) {
    let limits = Limits::new();
    let mut sequence = Sequence::new(MULTIVARIATE_RING_SEED ^ 5);

    let q_ring = MultivariateRing::new(
        Rationals,
        &["x", "y"],
        MonomialOrder::GradedReverseLex,
        &mut roomy(),
    )
    .unwrap();
    let q = MultivariateRingAdapter::new(q_ring, &RATIONALS, small_rational);
    let mut q_coeff = |s: &mut Sequence| match s.index(16) {
        0 => RATIONALS.large(s),
        _ => field_properties::rationals::coefficient(s),
    };
    let q_pairs = multivariate_accounting_pairs(
        &q,
        &Rational::from(0_i64),
        &Rational::from(1_i64),
        &Rational::from(2_i64),
        &mut sequence,
        &mut q_coeff,
    );
    let mut runs = ring_accounting(check, &q, &limits, &q_pairs);
    assert_eq!(runs, 590);
    let q_cases = multivariate_op_cases(&q, &mut sequence, &mut q_coeff);
    runs += multivariate_ops_accounting(check, &q, &limits, &q_cases);
    assert_eq!(runs, 990);
    runs += multivariate_parent_accounting(
        check,
        &limits,
        &multivariate_parent_pairs(&Rationals, &Rationals),
    );
    assert_eq!(runs, 1_000, "{}", q.label());

    let orders = [
        MonomialOrder::GradedReverseLex,
        MonomialOrder::Lex,
        MonomialOrder::block(1),
    ];
    let fields = prime_fields();
    for (index, field) in fields.iter().enumerate() {
        let target = *field.field();
        let other = *fields[(index + 1) % fields.len()].field();
        let fp = prime_multivariate_ring(field, orders[index % orders.len()]);
        let mut fp_coeff = |s: &mut Sequence| field.element(&field.sample(s));
        let fp_pairs = multivariate_accounting_pairs(
            &fp,
            &field.element(&0),
            &field.element(&1),
            &field.element(&(2 % field.modulus())),
            &mut sequence,
            &mut fp_coeff,
        );
        let mut runs = ring_accounting(check, &fp, &limits, &fp_pairs);
        assert_eq!(runs, 590);
        let fp_cases = multivariate_op_cases(&fp, &mut sequence, &mut fp_coeff);
        runs += multivariate_ops_accounting(check, &fp, &limits, &fp_cases);
        assert_eq!(runs, 990);
        runs += multivariate_parent_accounting(
            check,
            &limits,
            &multivariate_parent_pairs(&target, &other),
        );
        assert_eq!(runs, 1_000, "{}", fp.label());
    }
}

// Work accounting (`budget - 1`, exact budget, preserved prior charges,
// unchanged inputs and `Context::retained()`) and every-charge-point
// cancellation across 1,000 seeded runs each for $\mathbb{Q}[x, y]$ and
// $\mathbb{F}_p[x, y]$ over `CoefficientRing` operations, `same_parent`,
// `power`, `derivative`, `evaluate` and `substitute`.
#[test]
fn multivariate_rings_charge_exactly_and_cancel_at_every_point() {
    multivariate_ring_accounting(Check::Work);
    multivariate_ring_accounting(Check::Cancellation);
}

// ---------------------------------------------------------------------------
// Number fields: certificate gate, element operations, limits, and storage

/// Parses and expands `expr` in `Q[var]` and certifies that it is a single
/// irreducible factor of multiplicity 1.
fn certify_irreducible(var: &str, expr: &str, context: &mut Context) -> IrreducibleCertificate {
    let ring = PolynomialRing::new(Rationals, var, context).unwrap();
    let term = parse(expr, context).unwrap();
    let poly = ring.expand(&term, context).unwrap();
    let Settled::Value(fac) = factor_univariate(&ring, &poly, context).unwrap() else {
        panic!("factor_univariate did not settle for irreducible test input");
    };
    assert_eq!(fac.factors().len(), 1);
    assert_eq!(fac.factors()[0].multiplicity(), 1);
    fac.factors()[0].certificate().clone()
}

/// Builds a [`NumberField`] from an irreducible polynomial expression `expr`
/// in variable `var`.
fn build_number_field(var: &str, expr: &str, context: &mut Context) -> NumberField {
    let cert = certify_irreducible(var, expr, context);
    NumberField::new(&cert, context).unwrap()
}

/// Parses `expr` in `Q[x]` and returns the expanded polynomial.
fn rational_poly_in_x(expr: &str, context: &mut Context) -> Polynomial {
    let ring = PolynomialRing::new(Rationals, "x", context).unwrap();
    let term = parse(expr, context).unwrap();
    ring.expand(&term, context).unwrap()
}

/// Asserts that `element` has the exact canonical sparse ascending-degree
/// polynomial representation `(expected_degrees, expected_coeffs)`.
fn assert_number_field_element(
    element: &NumberFieldElement,
    expected_degrees: &[u64],
    expected_coeffs: &[Rational],
) {
    assert_eq!(element.degrees(), expected_degrees);
    assert_eq!(element.coefficients(), expected_coeffs);
    assert_eq!(element.as_polynomial().degrees(), expected_degrees);
    assert_eq!(element.as_polynomial().coefficients(), expected_coeffs);
    assert_eq!(element.degree(), expected_degrees.last().copied());
    assert_eq!(element.is_zero(), expected_degrees.is_empty());
}

// Negative: constants, reducible polynomials, and repeated-factor
// polynomials cannot obtain a certificate for themselves from
// `factor_univariate`.
#[test]
fn non_irreducible_polynomials_cannot_produce_a_certificate_for_number_field() {
    let c = &mut roomy();
    let qx = PolynomialRing::new(Rationals, "x", c).unwrap();

    // Constant 5: 0 factors, 0 certificates.
    let constant = rational_poly_in_x("5", c);
    let Settled::Value(fac_const) = factor_univariate(&qx, &constant, c).unwrap() else {
        panic!("factor_univariate did not settle for constant");
    };
    assert!(fac_const.factors().is_empty());
    assert_eq!(fac_const.leading(), &q(5, 1));

    // Reducible x^2 - 1: splits into 2 linear factors, no degree-2 certificate.
    let reducible = rational_poly_in_x("x^2 - 1", c);
    let Settled::Value(fac_red) = factor_univariate(&qx, &reducible, c).unwrap() else {
        panic!("factor_univariate did not settle for reducible polynomial");
    };
    assert_eq!(fac_red.factors().len(), 2);
    for entry in fac_red.factors() {
        assert_eq!(entry.multiplicity(), 1);
        assert_eq!(entry.factor().degree(), Some(1));
        assert_eq!(entry.certificate().polynomial().degree(), Some(1));
    }

    // Repeated-factor (x - 1)^2: single linear factor of multiplicity 2, no
    // degree-2 certificate.
    let repeated = rational_poly_in_x("(x - 1)^2", c);
    let Settled::Value(fac_rep) = factor_univariate(&qx, &repeated, c).unwrap() else {
        panic!("factor_univariate did not settle for repeated-factor polynomial");
    };
    assert_eq!(fac_rep.factors().len(), 1);
    let only = &fac_rep.factors()[0];
    assert_eq!(only.multiplicity(), 2);
    assert_eq!(only.factor().degree(), Some(1));
    assert_eq!(only.certificate().polynomial().degree(), Some(1));
    assert_eq!(only.certificate().polynomial().degrees(), &[0, 1]);
    assert_eq!(
        only.certificate().polynomial().coefficients(),
        &[q(-1, 1), q(1, 1)]
    );
}

// Positive: number-field construction, element arithmetic, reduction
// modulo `m`, extended-GCD inversion, `NumberField::new` receiving-context
// limits, and `RationalEmbedding` across degrees 1 through 4.
#[test]
fn number_field_element_ops_reduce_modulo_m_and_invert_via_extended_gcd() {
    let c = &mut roomy();

    // 1. Degree 1: Q[x]/(x - 3/2)
    let f1 = build_number_field("x", "x - 3/2", c);
    assert_eq!(f1.degree(), 1);
    assert_eq!(f1.minimal_polynomial().degrees(), &[0, 1]);
    assert_eq!(f1.minimal_polynomial().coefficients(), &[q(-3, 2), q(1, 1)]);
    let g1 = f1.generator(c).unwrap();
    assert_number_field_element(&g1, &[0], &[q(3, 2)]);
    let x_sq = rational_poly_in_x("x^2", c);
    let g1_sq = f1.from_polynomial(&x_sq, c).unwrap();
    assert_number_field_element(&g1_sq, &[0], &[q(9, 4)]);
    let m1_poly = rational_poly_in_x("x - 3/2", c);
    let zero_from_m1 = f1.from_polynomial(&m1_poly, c).unwrap();
    assert_number_field_element(&zero_from_m1, &[], &[]);
    assert_eq!(f1.zero_test(&zero_from_m1, c).unwrap(), ZeroTest::Zero);
    assert_eq!(f1.zero_test(&g1, c).unwrap(), ZeroTest::Nonzero);
    let g1_inv = f1.inverse(&g1, c).unwrap();
    assert_number_field_element(&g1_inv, &[0], &[q(2, 3)]);
    let g1_div = f1.divide(&g1_sq, &g1, c).unwrap();
    assert_number_field_element(&g1_div, &[0], &[q(3, 2)]);
    let f1_zero = f1.zero(c).unwrap();
    let f1_one = f1.one(c).unwrap();
    let f1_five = f1.from_integer(&Integer::from(5_i64), c).unwrap();
    let f1_neg = f1.negate(&f1_five, c).unwrap();
    assert_number_field_element(&f1_zero, &[], &[]);
    assert_number_field_element(&f1_one, &[0], &[q(1, 1)]);
    assert_number_field_element(&f1_neg, &[0], &[q(-5, 1)]);
    let f1_sum = f1.add(&f1_five, &f1_neg, c).unwrap();
    assert_eq!(f1.zero_test(&f1_sum, c).unwrap(), ZeroTest::Zero);

    // 1b. Degree 1 with zero root: Q[x]/(x) reduces the generator to canonical zero.
    let f1_zero_root = build_number_field("x", "x", c);
    assert_eq!(f1_zero_root.degree(), 1);
    let gen_zero = f1_zero_root.generator(c).unwrap();
    assert_number_field_element(&gen_zero, &[], &[]);
    assert_eq!(
        f1_zero_root.zero_test(&gen_zero, c).unwrap(),
        ZeroTest::Zero
    );
    let one_zero_root = f1_zero_root.one(c).unwrap();
    let inv_one_zero_root = f1_zero_root.inverse(&one_zero_root, c).unwrap();
    assert_number_field_element(&inv_one_zero_root, &[0], &[q(1, 1)]);
    let inv_gen_err = f1_zero_root.inverse(&gen_zero, c).unwrap_err();
    assert_eq!(
        inv_gen_err.kind(),
        ErrorKind::Fault(FaultKind::DivisionByZero)
    );

    // 2. Degree 2: Q[x]/(x^2 - 2)
    let f2 = build_number_field("x", "x^2 - 2", c);
    assert_eq!(f2.degree(), 2);
    assert_eq!(f2.minimal_polynomial().degrees(), &[0, 2]);
    assert_eq!(f2.minimal_polynomial().coefficients(), &[q(-2, 1), q(1, 1)]);
    let a2 = f2.generator(c).unwrap();
    assert_number_field_element(&a2, &[1], &[q(1, 1)]);
    let a2_sq = f2.multiply(&a2, &a2, c).unwrap();
    assert_number_field_element(&a2_sq, &[0], &[q(2, 1)]);
    let one2 = f2.one(c).unwrap();
    let one_plus_a2 = f2.add(&one2, &a2, c).unwrap();
    let inv_one_plus_a2 = f2.inverse(&one_plus_a2, c).unwrap();
    assert_number_field_element(&inv_one_plus_a2, &[0, 1], &[q(-1, 1), q(1, 1)]);
    let a2_inv = f2.inverse(&a2, c).unwrap();
    assert_number_field_element(&a2_inv, &[1], &[q(1, 2)]);
    let prod2 = f2.multiply(&a2, &a2_inv, c).unwrap();
    assert_number_field_element(&prod2, &[0], &[q(1, 1)]);
    let x2 = f2
        .from_polynomial(&rational_poly_in_x("3 + 2*x", c), c)
        .unwrap();
    let quot2 = f2.divide(&x2, &one_plus_a2, c).unwrap();
    let prod_inv2 = f2.multiply(&x2, &inv_one_plus_a2, c).unwrap();
    assert_number_field_element(&quot2, &[0, 1], &[q(1, 1), q(1, 1)]);
    let diff2 = f2.subtract(&quot2, &prod_inv2, c).unwrap();
    assert_eq!(f2.zero_test(&diff2, c).unwrap(), ZeroTest::Zero);
    let reduced2 = f2
        .from_polynomial(&rational_poly_in_x("x^3 + 3*x^2 - x + 5", c), c)
        .unwrap();
    assert_number_field_element(&reduced2, &[0, 1], &[q(11, 1), q(1, 1)]);

    // 3. Degree 2: Q[x]/(x^2 + 1)
    let fi = build_number_field("x", "x^2 + 1", c);
    assert_eq!(fi.degree(), 2);
    let ai = fi.generator(c).unwrap();
    let ai_sq = fi.multiply(&ai, &ai, c).unwrap();
    assert_number_field_element(&ai_sq, &[0], &[q(-1, 1)]);
    let ai_inv = fi.inverse(&ai, c).unwrap();
    assert_number_field_element(&ai_inv, &[1], &[q(-1, 1)]);
    let one_i = fi.one(c).unwrap();
    let num_i = fi.add(&one_i, &ai, c).unwrap();
    let den_i = fi.subtract(&one_i, &ai, c).unwrap();
    let quot_i = fi.divide(&num_i, &den_i, c).unwrap();
    assert_number_field_element(&quot_i, &[1], &[q(1, 1)]);

    // 4. Degree 3: Q[x]/(x^3 - 2)
    let f3 = build_number_field("x", "x^3 - 2", c);
    assert_eq!(f3.degree(), 3);
    let a3 = f3.generator(c).unwrap();
    let a3_sq = f3.multiply(&a3, &a3, c).unwrap();
    let a3_cu = f3.multiply(&a3_sq, &a3, c).unwrap();
    assert_number_field_element(&a3_cu, &[0], &[q(2, 1)]);
    let one3 = f3.one(c).unwrap();
    let sum3 = f3.add(&f3.add(&one3, &a3, c).unwrap(), &a3_sq, c).unwrap();
    let inv3 = f3.inverse(&sum3, c).unwrap();
    assert_number_field_element(&inv3, &[0, 1], &[q(-1, 1), q(1, 1)]);
    assert!(inv3.degree().unwrap() < f3.degree());
    let check3 = f3.multiply(&sum3, &inv3, c).unwrap();
    assert_number_field_element(&check3, &[0], &[q(1, 1)]);
    let red3 = f3
        .from_polynomial(&rational_poly_in_x("x^5 + x^3 + 1", c), c)
        .unwrap();
    assert_number_field_element(&red3, &[0, 2], &[q(3, 1), q(2, 1)]);

    // 5. Degree 4: Q[x]/(x^4 + 1)
    let f4 = build_number_field("x", "x^4 + 1", c);
    assert_eq!(f4.degree(), 4);
    let a4 = f4.generator(c).unwrap();
    let a4_sq = f4.multiply(&a4, &a4, c).unwrap();
    let a4_cu = f4.multiply(&a4_sq, &a4, c).unwrap();
    let a4_4 = f4.multiply(&a4_cu, &a4, c).unwrap();
    assert_number_field_element(&a4_4, &[0], &[q(-1, 1)]);
    let a4_inv = f4.inverse(&a4, c).unwrap();
    assert_number_field_element(&a4_inv, &[3], &[q(-1, 1)]);
    let one4 = f4.one(c).unwrap();
    let one_plus_a4 = f4.add(&one4, &a4, c).unwrap();
    let inv_one_plus_a4 = f4.inverse(&one_plus_a4, c).unwrap();
    assert_number_field_element(
        &inv_one_plus_a4,
        &[0, 1, 2, 3],
        &[q(1, 2), q(-1, 2), q(1, 2), q(-1, 2)],
    );
    assert!(inv_one_plus_a4.degree().unwrap() < f4.degree());
    let check4 = f4.multiply(&one_plus_a4, &inv_one_plus_a4, c).unwrap();
    assert_number_field_element(&check4, &[0], &[q(1, 1)]);
    let one_minus_a4 = f4.subtract(&one4, &a4, c).unwrap();
    let div4 = f4.divide(&one_minus_a4, &one_plus_a4, c).unwrap();
    let mul4 = f4.multiply(&one_minus_a4, &inv_one_plus_a4, c).unwrap();
    assert_eq!(div4.degrees(), mul4.degrees());
    assert_eq!(div4.coefficients(), mul4.coefficients());

    // NumberField::new receiving-context limit checks on x^4 + 1025*x + 1
    // (irreducible mod 2; degree = 4, terms = 3, max coeff bits = 11).
    let cert_limits = certify_irreducible("x", "x^4 + 1025*x + 1", c);
    let qa = PolynomialRing::new(Rationals, "a", c).unwrap();
    let needed_storage = qa.storage(cert_limits.polynomial());
    let needed_work = 2 + cert_limits.polynomial().degrees().len() as u64 + 1;
    assert_eq!(needed_work, 6);

    let mut c_exp = Context::new(Limits::new().with_max_exponent(3), CancelFlag::new());
    let err_exp = NumberField::new(&cert_limits, &mut c_exp).unwrap_err();
    assert_eq!(
        outcome(&err_exp),
        (
            ErrorKind::ResourceLimit,
            Some(LimitId::Field(LimitField::Exponent))
        )
    );
    assert_eq!(c_exp.work_used(), 0);

    let mut c_bits = Context::new(Limits::new().with_max_integer_bits(10), CancelFlag::new());
    let err_bits = NumberField::new(&cert_limits, &mut c_bits).unwrap_err();
    assert_eq!(
        outcome(&err_bits),
        (
            ErrorKind::ResourceLimit,
            Some(LimitId::Field(LimitField::IntegerBits))
        )
    );
    assert_eq!(c_bits.work_used(), 0);

    let mut c_nodes = Context::new(
        Limits::new().with_max_nodes(needed_storage.nodes - 1),
        CancelFlag::new(),
    );
    let err_nodes = NumberField::new(&cert_limits, &mut c_nodes).unwrap_err();
    assert_eq!(
        outcome(&err_nodes),
        (
            ErrorKind::ResourceLimit,
            Some(LimitId::Field(LimitField::Nodes))
        )
    );

    let mut c_bytes = Context::new(
        Limits::new().with_max_storage_bytes(needed_storage.bytes - 1),
        CancelFlag::new(),
    );
    let err_bytes = NumberField::new(&cert_limits, &mut c_bytes).unwrap_err();
    assert_eq!(
        outcome(&err_bytes),
        (
            ErrorKind::ResourceLimit,
            Some(LimitId::Field(LimitField::StorageBytes))
        )
    );

    for budget in 0..needed_work {
        let mut c_work = Context::new(Limits::new().with_max_work(budget), CancelFlag::new());
        let err_work = NumberField::new(&cert_limits, &mut c_work).unwrap_err();
        assert_eq!(
            outcome(&err_work),
            (
                ErrorKind::ResourceLimit,
                Some(LimitId::Field(LimitField::Work))
            ),
            "work budget {budget}"
        );
    }

    let mut c_exact = Context::new(
        Limits::new()
            .with_max_exponent(4)
            .with_max_integer_bits(11)
            .with_max_nodes(needed_storage.nodes)
            .with_max_storage_bytes(needed_storage.bytes)
            .with_max_work(needed_work),
        CancelFlag::new(),
    );
    let built_exact = NumberField::new(&cert_limits, &mut c_exact).unwrap();
    assert_eq!(built_exact.degree(), 4);
    assert_eq!(c_exact.work_used(), needed_work);

    // RationalEmbedding checks: source, target, totality, homomorphism,
    // parallel-path commutativity with IntegerEmbedding, and bit-limit check.
    let embed = RationalEmbedding::new(f2.clone());
    assert_eq!(embed.source(), &Rationals);
    assert!(embed.target().same_parent(&f2, c).unwrap());

    let map_q = |r: &Rational, ctx: &mut Context| -> NumberFieldElement {
        match embed.map(r, ctx).unwrap() {
            MapResult::Mapped(image) => image,
            _ => panic!("RationalEmbedding must always return MapResult::Mapped"),
        }
    };

    let mapped_zero = map_q(&q(0, 1), c);
    let mapped_one = map_q(&q(1, 1), c);
    assert_number_field_element(&mapped_zero, &[], &[]);
    assert_number_field_element(&mapped_one, &[0], &[q(1, 1)]);

    let sample_rationals = [q(0, 1), q(1, 1), q(-3, 5), q(7, 4), q(-11, 6)];
    for lhs in &sample_rationals {
        let m_lhs = map_q(lhs, c);
        let neg_q = Rationals.negate(lhs, c).unwrap();
        let m_neg = map_q(&neg_q, c);
        let f_neg = f2.negate(&m_lhs, c).unwrap();
        assert_eq!(m_neg.degrees(), f_neg.degrees());
        assert_eq!(m_neg.coefficients(), f_neg.coefficients());

        for rhs in &sample_rationals {
            let m_rhs = map_q(rhs, c);
            let sum_q = Rationals.add(lhs, rhs, c).unwrap();
            let sub_q = Rationals.subtract(lhs, rhs, c).unwrap();
            let mul_q = Rationals.multiply(lhs, rhs, c).unwrap();

            let m_sum = map_q(&sum_q, c);
            let f_sum = f2.add(&m_lhs, &m_rhs, c).unwrap();
            assert_eq!(m_sum.degrees(), f_sum.degrees());
            assert_eq!(m_sum.coefficients(), f_sum.coefficients());

            let m_sub = map_q(&sub_q, c);
            let f_sub = f2.subtract(&m_lhs, &m_rhs, c).unwrap();
            assert_eq!(m_sub.degrees(), f_sub.degrees());
            assert_eq!(m_sub.coefficients(), f_sub.coefficients());

            let m_mul = map_q(&mul_q, c);
            let f_mul = f2.multiply(&m_lhs, &m_rhs, c).unwrap();
            assert_eq!(m_mul.degrees(), f_mul.degrees());
            assert_eq!(m_mul.coefficients(), f_mul.coefficients());
        }
    }

    let z_to_q = IntegerEmbedding::new(Rationals);
    let z_to_nf = IntegerEmbedding::new(f2.clone());
    for n in [-100_i128, -1, 0, 1, 42, 1 << 40, 1 << 100] {
        let z = integer_of(n);
        let MapResult::Mapped(direct) = z_to_nf.map(&z, c).unwrap() else {
            panic!("IntegerEmbedding into NumberField must always map");
        };
        let MapResult::Mapped(as_q) = z_to_q.map(&z, c).unwrap() else {
            panic!("IntegerEmbedding into Rationals must always map");
        };
        let via_q = map_q(&as_q, c);
        assert_eq!(direct.degrees(), via_q.degrees());
        assert_eq!(direct.coefficients(), via_q.coefficients());
    }

    for oversized in [q(1025, 1), q(1, 1025)] {
        let mut tight_bits =
            Context::new(Limits::new().with_max_integer_bits(10), CancelFlag::new());
        let err = embed.map(&oversized, &mut tight_bits).unwrap_err();
        assert_eq!(
            outcome(&err),
            (
                ErrorKind::ResourceLimit,
                Some(LimitId::Field(LimitField::IntegerBits))
            )
        );
        assert_eq!(tight_bits.work_used(), 0);
    }
}

// Negative: `inverse(0)` and `divide(a, 0)` fail with
// `Fault(DivisionByZero)` (no span) and `work_used == 0` before any limit
// check or charge, and an oversized nonzero quotient fails
// `ResourceLimit(IntegerBits)`.
#[test]
fn number_field_division_by_zero_and_bit_limits() {
    let c = &mut roomy();
    let quad = build_number_field("x", "x^2 - 2", c);
    let cubic = build_number_field("x", "x^3 - 2", c);

    for field in [&quad, &cubic] {
        let zero = field.zero(c).unwrap();
        let one = field.one(c).unwrap();
        let alpha = field.generator(c).unwrap();
        let one_plus_a = field.add(&one, &alpha, c).unwrap();
        let dividends = [&zero, &one, &alpha, &one_plus_a];

        let restricted_contexts = [
            Context::new(Limits::new().with_max_work(0), CancelFlag::new()),
            Context::new(Limits::new().with_max_integer_bits(0), CancelFlag::new()),
            Context::new(
                Limits::new().with_max_nodes(0).with_max_storage_bytes(0),
                CancelFlag::new(),
            ),
            cancelled(Limits::new()),
        ];

        for mut ctx in restricted_contexts {
            let err_inv = field.inverse(&zero, &mut ctx).unwrap_err();
            assert_eq!(outcome(&err_inv), (DIVISION_BY_ZERO, None));
            assert_eq!(err_inv.span(), None);
            assert_eq!(ctx.work_used(), 0);

            for dividend in dividends {
                let err_div = field.divide(dividend, &zero, &mut ctx).unwrap_err();
                assert_eq!(outcome(&err_div), (DIVISION_BY_ZERO, None));
                assert_eq!(err_div.span(), None);
                assert_eq!(ctx.work_used(), 0);
            }
        }
    }

    // Oversized nonzero inverse / quotient under a tight `max_integer_bits = 16`:
    // inputs fit in 11 bits (`1024 = 2^10`), while norms / quotients need >= 20 bits.
    let one = quad.one(c).unwrap();
    let a = quad.generator(c).unwrap();
    let c1024 = quad.from_integer(&Integer::from(1024_i64), c).unwrap();
    let denom_inv = quad
        .add(&one, &quad.multiply(&c1024, &a, c).unwrap(), c)
        .unwrap();
    let num_div = quad.add(&c1024, &a, c).unwrap();
    let denom_div = quad.subtract(&c1024, &a, c).unwrap();

    // Confirm both succeed under roomy limits.
    let _inv_ok = quad.inverse(&denom_inv, c).unwrap();
    let _div_ok = quad.divide(&num_div, &denom_div, c).unwrap();

    let mut tight_inv = Context::new(Limits::new().with_max_integer_bits(16), CancelFlag::new());
    let err_inv = quad.inverse(&denom_inv, &mut tight_inv).unwrap_err();
    assert_eq!(
        outcome(&err_inv),
        (
            ErrorKind::ResourceLimit,
            Some(LimitId::Field(LimitField::IntegerBits))
        )
    );
    assert_eq!(err_inv.span(), None);

    let mut tight_div = Context::new(Limits::new().with_max_integer_bits(16), CancelFlag::new());
    let err_div = quad
        .divide(&num_div, &denom_div, &mut tight_div)
        .unwrap_err();
    assert_eq!(
        outcome(&err_div),
        (
            ErrorKind::ResourceLimit,
            Some(LimitId::Field(LimitField::IntegerBits))
        )
    );
    assert_eq!(err_div.span(), None);
}

// Positive: `NumberField::measure(&e)` matches
// `PolynomialRing::new(Rationals, "a").storage(e.as_polynomial())` and the
// `docs/architecture.md#storage-bytes` polynomial formula, independent of the
// minimal polynomial's size.
#[test]
fn number_field_elements_are_measured_by_the_polynomial_storage_formula() {
    let c = &mut roomy();
    let qa = PolynomialRing::new(Rationals, "a", c).unwrap();

    let q_sqrt2 = build_number_field("x", "x^2 - 2", c);
    let q_sqrt1021 = build_number_field("x", "x^2 - 1021", c);
    let q_cbrt2 = build_number_field("x", "x^3 - 2", c);
    let q_quartic_small = build_number_field("x", "x^4 + 1", c);
    let q_quartic_large = build_number_field("x", "x^4 + 1025*x + 1", c);

    // Zero, constant 3/5, linear `a`, and linear `1 + 2*a` across all 5 fields.
    let poly_const = rational_poly_in_x("3/5", c);
    let poly_linear = rational_poly_in_x("1 + 2*x", c);
    let poly_deg2 = rational_poly_in_x("x^2", c);
    let poly_deg3 = rational_poly_in_x("3/5 + 2*x - (7/11)*x^2 + x^3", c);

    for field in [
        &q_sqrt2,
        &q_sqrt1021,
        &q_cbrt2,
        &q_quartic_small,
        &q_quartic_large,
    ] {
        let zero = field.zero(c).unwrap();
        assert_eq!(field.measure(&zero), Storage::new(1, 4));
        assert_eq!(field.measure(&zero), qa.storage(zero.as_polynomial()));

        // Constant 3/5: (1, |3| + |5| + 3 + 1) = (1, 2 + 3 + 3 + 1) = (1, 9).
        let const_elem = field.from_polynomial(&poly_const, c).unwrap();
        assert_eq!(field.measure(&const_elem), Storage::new(1, 9));
        assert_eq!(
            field.measure(&const_elem),
            qa.storage(const_elem.as_polynomial())
        );

        // Linear `a`: (1 + 2, (1 + 1 + 3) + 1 + 4) = (3, 10).
        let alpha = field.generator(c).unwrap();
        assert_eq!(field.measure(&alpha), Storage::new(3, 10));
        assert_eq!(field.measure(&alpha), qa.storage(alpha.as_polynomial()));

        // `1 + 2*a`: (1, 5) + (3, 11) + (1, 4) = (5, 20).
        let linear = field.from_polynomial(&poly_linear, c).unwrap();
        assert_eq!(field.measure(&linear), Storage::new(5, 20));
        assert_eq!(field.measure(&linear), qa.storage(linear.as_polynomial()));
    }

    // Degree-2 term `a^2` in cubic and quartic fields:
    // (1 + 4, (1 + 1 + 3) + 1 + |2| + 12) = (5, 20).
    for field in [&q_cbrt2, &q_quartic_small, &q_quartic_large] {
        let deg2 = field.from_polynomial(&poly_deg2, c).unwrap();
        assert_eq!(field.measure(&deg2), Storage::new(5, 20));
        assert_eq!(field.measure(&deg2), qa.storage(deg2.as_polynomial()));
    }

    // Degree-3 element `3/5 + 2*a - (7/11)*a^2 + a^3` in both quartic fields:
    // (1, 8) + (3, 11) + (5, 25) + (5, 20) + 3*(1, 4) = (17, 76).
    for field in [&q_quartic_small, &q_quartic_large] {
        let deg3 = field.from_polynomial(&poly_deg3, c).unwrap();
        assert_eq!(field.measure(&deg3), Storage::new(17, 76));
        assert_eq!(field.measure(&deg3), qa.storage(deg3.as_polynomial()));
    }

    // Independence from minimal-polynomial coefficient size.
    for poly in [&poly_const, &poly_linear] {
        let in_small = q_sqrt2.from_polynomial(poly, c).unwrap();
        let in_large = q_sqrt1021.from_polynomial(poly, c).unwrap();
        assert_eq!(q_sqrt2.measure(&in_small), q_sqrt1021.measure(&in_large));
    }
    for poly in [&poly_const, &poly_linear, &poly_deg2, &poly_deg3] {
        let in_small = q_quartic_small.from_polynomial(poly, c).unwrap();
        let in_large = q_quartic_large.from_polynomial(poly, c).unwrap();
        assert_eq!(
            q_quartic_small.measure(&in_small),
            q_quartic_large.measure(&in_large)
        );
    }
}

// ---------------------------------------------------------------------------
// Number fields under the property-testing tool

/// Four fixed rationals for `RationalEmbedding` work-accounting and
/// cancellation checks.
fn rational_embedding_accounting_inputs() -> Vec<(String, Rational)> {
    [q(0, 1), q(1, 1), q(-3, 4), q(7, 5)]
        .into_iter()
        .map(|value| (value.to_string(), value))
        .collect()
}

/// Applies `check` to `RationalEmbedding` into `adapter`'s number field on
/// four fixed rationals.
fn rational_embedding_accounting(check: Check, adapter: &NumberFieldAdapter, limits: &Limits) {
    let embed = RationalEmbedding::new(adapter.field().clone());
    let sources = rational_embedding_accounting_inputs();
    let runs = map_accounting(
        check,
        adapter,
        limits,
        &|a: &Rational, c: &mut Context| embed.map(a, c),
        &sources,
    );
    assert_eq!(runs, 4);
}

#[test]
fn rational_embedding_preserves_ring_operations_and_parallel_paths() {
    let mut sequence = Sequence::new(0xC0EF_0116);
    let raw_rationals = small_rationals(&mut sequence, 40);
    let values: Vec<Fraction> = raw_rationals.iter().map(|r| RATIONALS.value(r)).collect();
    let some = pairs(values.len(), 1_000, &mut sequence);
    assert_eq!(some.len(), 1_000);

    let integers: [i128; 12] = [
        0,
        1,
        -1,
        2,
        -7,
        42,
        1_024,
        -12_345,
        i128::from(i64::MAX),
        i128::from(i64::MIN),
        1 << 100,
        -(1 << 100),
    ];
    let into_q = IntegerEmbedding::new(Rationals);
    let limits = Limits::new();

    for adapter in number_fields::fields() {
        let field = adapter.field().clone();
        let embed = RationalEmbedding::new(field.clone());
        let into_nf = IntegerEmbedding::new(field);

        for r in &raw_rationals {
            let outcome = embed.map(r, &mut roomy()).unwrap();
            assert!(
                matches!(outcome, MapResult::Mapped(_)),
                "{}: RationalEmbedding must always return MapResult::Mapped",
                adapter.label()
            );
        }

        homomorphism(
            &RationalModel,
            &adapter,
            &|a: &Fraction, c: &mut Context| {
                mapped("Q -> Q(a)", embed.map(&RATIONALS.element(a), c))
            },
            &values,
            &some,
        );

        let direct =
            |n: &i128, c: &mut Context| mapped("Z -> Q(a)", into_nf.map(&integer_of(*n), c));
        let through = |n: &i128, c: &mut Context| {
            let rational = mapped("Z -> Q", into_q.map(&integer_of(*n), c))?;
            mapped("Q -> Q(a)", embed.map(&rational, c))
        };
        commuting_paths(
            &adapter,
            &integers,
            &[("Z -> Q(a)", &direct), ("Z -> Q -> Q(a)", &through)],
        );

        rational_embedding_accounting(Check::Work, &adapter, &limits);
        rational_embedding_accounting(Check::Cancellation, &adapter, &limits);
    }
}

#[test]
fn rational_embedding_maps_polynomials_and_commutes_with_evaluation() {
    let c = &mut roomy();
    let qx = PolynomialRing::new(Rationals, number_fields::VARIABLE, c).unwrap();
    let sources: Vec<Polynomial> = [
        "0",
        "1",
        "x",
        "x^2 - 2",
        "3/4*x^3 - x + 1/2",
        "x^9 + 2*x^4 - 7/3",
    ]
    .iter()
    .map(|expr| rational_poly_in_x(expr, c))
    .collect();

    let mut pair_seq = Sequence::new(0xC0EF_0105);
    let poly_pairs = pairs(sources.len(), 36, &mut pair_seq);
    assert_eq!(poly_pairs.len(), 36);
    let mut point_seq = Sequence::new(0xC0EF_0118);

    for adapter in number_fields::fields() {
        let nf_ring = number_fields::polynomial_ring(&adapter);
        let view = Polynomials {
            ring: &nf_ring,
            adapter: &adapter,
        };
        let elems = Elements(&adapter);
        let embed = RationalEmbedding::new(adapter.field().clone());

        let map_coeff = |r: &Rational, ctx: &mut Context| match embed.map(r, ctx).unwrap() {
            MapResult::Mapped(image) => image,
            _ => panic!("RationalEmbedding must always map coefficients"),
        };
        let map_poly =
            |p: &Polynomial, ctx: &mut Context| match nf_ring.map(&embed, p, ctx).unwrap() {
                MapResult::Mapped(image) => {
                    assert!(view.canonical(&image, ctx), "mapped polynomial canonical");
                    image
                }
                _ => panic!("PolynomialRing::map with RationalEmbedding must always map"),
            };

        let images: Vec<Polynomial<NumberField>> = sources.iter().map(|f| map_poly(f, c)).collect();

        for (src, img) in sources.iter().zip(&images) {
            assert_eq!(img.degree(), src.degree(), "degree preserved");
            assert_eq!(img.degrees(), src.degrees(), "term degrees preserved");
            assert_eq!(
                img.coefficients().len(),
                src.coefficients().len(),
                "term count preserved"
            );
            for (src_c, img_c) in src.coefficients().iter().zip(img.coefficients()) {
                let expected_c = map_coeff(src_c, c);
                assert_eq!(
                    adapter.representation(img_c),
                    adapter.representation(&expected_c),
                    "coefficient image preserved"
                );
            }
        }

        for &(i, j) in &poly_pairs {
            let (f, g) = (&sources[i], &sources[j]);
            let (mf, mg) = (&images[i], &images[j]);

            let sum_q = qx.add(f, g, c).unwrap();
            let sub_q = qx.subtract(f, g, c).unwrap();
            let mul_q = qx.multiply(f, g, c).unwrap();

            assert_eq!(
                view.representation(&map_poly(&sum_q, c)),
                view.representation(&view.add(mf, mg, c)),
                "map(f + g) = map(f) + map(g)"
            );
            assert_eq!(
                view.representation(&map_poly(&sub_q, c)),
                view.representation(&view.subtract(mf, mg, c)),
                "map(f - g) = map(f) - map(g)"
            );
            assert_eq!(
                view.representation(&map_poly(&mul_q, c)),
                view.representation(&view.multiply(mf, mg, c)),
                "map(f * g) = map(f) * map(g)"
            );
        }

        let mut points = vec![q(0, 1), q(1, 1), q(-3, 2)];
        for _ in 0..2 {
            points.push(q(point_seq.next_in(-9, 9), point_seq.next_in(1, 9)));
        }
        assert_eq!(points.len(), 5);

        for (src, img) in sources.iter().zip(&images) {
            for t in &points {
                let f_of_t = qx.evaluate(src, t, c).unwrap();
                let lhs = map_coeff(&f_of_t, c);
                let mapped_t = map_coeff(t, c);
                let rhs = nf_ring.evaluate(img, &mapped_t, c).unwrap();
                assert!(adapter.canonical(&rhs), "evaluated value canonical");
                assert_eq!(
                    adapter.representation(&lhs),
                    adapter.representation(&rhs),
                    "{}: phi(f({t})) = (phi f)(phi({t}))",
                    adapter.label()
                );
                assert!(elems.equal(&lhs, &rhs, c));
            }
        }
    }
}

#[test]
fn number_fields_are_associative() {
    for adapter in number_fields::fields() {
        associativity(&adapter, 0x0A55_0C1A);
    }
}

#[test]
fn number_fields_are_commutative() {
    for adapter in number_fields::fields() {
        commutativity(&adapter, 0xC033_07A7);
    }
}

#[test]
fn number_fields_are_distributive() {
    for adapter in number_fields::fields() {
        distributivity(&adapter, 0xD157_7B07);
    }
}

#[test]
fn number_fields_have_inverses_and_zero_has_none() {
    for adapter in number_fields::fields() {
        number_fields::inverses(&adapter, 0x1A7E_25E5);
    }
}

#[test]
fn number_fields_have_unique_canonical_forms() {
    for adapter in number_fields::fields() {
        number_fields::canonical_uniqueness(&adapter, 0xCA10_0CA1);
    }
}

#[test]
fn number_fields_satisfy_the_ring_and_field_axioms() {
    let mut sequence = Sequence::new(0xC0EF_0101);
    for adapter in number_fields::fields() {
        let values = number_fields::elements(&adapter, &mut sequence, 16);
        let all = triples(values.len(), 1_000, &mut sequence);
        assert_eq!((values.len(), all.len()), (23, 1_000));
        ring_axioms(&adapter, &values, &all);
        field_axioms(&adapter, &values, &all);
        zero_divisors(&adapter, &values);
    }
}

#[test]
fn number_fields_agree_with_the_coordinate_model() {
    let mut sequence = Sequence::new(0xC0EF_0102);
    let integers = [0_i64, 1, -1, 3, -1_024, i64::MAX, i64::MIN];
    for adapter in number_fields::fields() {
        let values = number_fields::elements(&adapter, &mut sequence, 20);
        let some = pairs(values.len(), 1_000, &mut sequence);
        assert_eq!(values.len(), 27);
        assert_eq!(some.len(), 27 * 27);
        ring_model_agreement(&adapter, &values, &some, &integers, 120);
        field_model_agreement(&adapter, &values, &some);
    }
}

#[test]
fn number_fields_have_characteristic_zero() {
    let integers = [
        0_i64,
        1,
        -1,
        2,
        -7,
        1_024,
        1 << 40,
        -(1 << 53),
        i64::MAX,
        i64::MIN,
    ];
    for adapter in number_fields::fields() {
        characteristic_zero(&adapter, &integers);
    }
}

#[test]
fn number_field_polynomials_satisfy_the_polynomial_laws() {
    let mut sequence = Sequence::new(0xC0EF_0106);
    for adapter in number_fields::fields() {
        let ring = number_fields::polynomial_ring(&adapter);
        let (polys, points) = number_fields::polynomial_inputs(&adapter, &mut sequence, 12, 6);
        assert_eq!(polys.len(), 13);
        assert_eq!(points.len(), 3);
        assert!(polys.iter().all(|p| p.degree() <= Some(6)));
        let some_pairs = pairs(polys.len(), 60, &mut sequence);
        let some_triples = triples(polys.len(), 12, &mut sequence);
        polynomial_laws(&ring, &adapter, &polys, &some_pairs, &some_triples);
        number_fields::polynomial_field_algorithms(&adapter, &ring, &polys, &some_pairs);

        // Evaluation is a ring homomorphism at the generated evaluation points.
        let c = &mut roomy();
        let elems = Elements(&adapter);
        let view = Polynomials {
            ring: &ring,
            adapter: &adapter,
        };
        for &(i, j) in &some_pairs[..12] {
            let (a, b) = (&polys[i], &polys[j]);
            let sum = view.add(a, b, c);
            let prod = view.multiply(a, b, c);
            for pt in &points {
                let va = ring.evaluate(a, pt, c).unwrap();
                let vb = ring.evaluate(b, pt, c).unwrap();
                let vsum = ring.evaluate(&sum, pt, c).unwrap();
                let vprod = ring.evaluate(&prod, pt, c).unwrap();
                assert_eq!(
                    adapter.representation(&vsum),
                    adapter.representation(&elems.add(&va, &vb, c)),
                    "evaluation preserves sum"
                );
                assert_eq!(
                    adapter.representation(&vprod),
                    adapter.representation(&elems.multiply(&va, &vb, c)),
                    "evaluation preserves product"
                );
            }
        }
    }
}

#[test]
fn number_field_polynomials_agree_with_the_coordinate_model() {
    let mut sequence = Sequence::new(0xC0EF_0107);
    for adapter in number_fields::fields() {
        let ring = number_fields::polynomial_ring(&adapter);
        let (polys, _points) = number_fields::polynomial_inputs(&adapter, &mut sequence, 12, 6);
        assert_eq!(polys.len(), 13);
        assert!(polys.iter().all(|p| p.degree() <= Some(6)));
        let some_pairs = pairs(polys.len(), 60, &mut sequence);
        polynomial_model_agreement(&ring, &adapter, &polys, &some_pairs);
    }
}

#[test]
fn degree_one_number_field_agrees_with_the_rationals() {
    let mut sequence = Sequence::new(0xC0EF_0108);
    let (name, expr, minimal) = FIELD_SPECS[0];
    let adapter = number_fields::build_field(name, expr, minimal);
    assert_eq!(adapter.degree(), 1);

    let c = &mut roomy();
    let field = adapter.field();
    let elems = Elements(&adapter);
    let embed = RationalEmbedding::new(field.clone());
    let generator = field.generator(c).unwrap();
    let MapResult::Mapped(embedded_three_halves) = embed.map(&q(3, 2), c).unwrap() else {
        panic!("RationalEmbedding must map 3/2");
    };
    assert_eq!(
        adapter.representation(&generator),
        adapter.representation(&embedded_three_halves)
    );
    assert!(elems.equal(&generator, &embedded_three_halves, c));

    let values = number_fields::elements(&adapter, &mut sequence, 8);
    assert_eq!(values.len(), 15);
    let as_rationals: Vec<Rational> = values
        .iter()
        .map(|elem| {
            assert!(
                elem.degree().is_none_or(|d| d == 0),
                "degree-1 field elements must be rational constants"
            );
            let r = elem
                .coefficients()
                .first()
                .cloned()
                .unwrap_or_else(|| q(0, 1));
            let MapResult::Mapped(roundtrip) = embed.map(&r, c).unwrap() else {
                panic!("RationalEmbedding must map every rational");
            };
            assert_eq!(
                adapter.representation(elem),
                adapter.representation(&roundtrip)
            );
            r
        })
        .collect();

    for (x, rx) in values.iter().zip(&as_rationals) {
        for (y, ry) in values.iter().zip(&as_rationals) {
            let MapResult::Mapped(exp_add) =
                embed.map(&Rationals.add(rx, ry, c).unwrap(), c).unwrap()
            else {
                panic!("RationalEmbedding must map sum");
            };
            assert_eq!(
                adapter.representation(&elems.add(x, y, c)),
                adapter.representation(&exp_add)
            );
            let MapResult::Mapped(exp_sub) = embed
                .map(&Rationals.subtract(rx, ry, c).unwrap(), c)
                .unwrap()
            else {
                panic!("RationalEmbedding must map difference");
            };
            assert_eq!(
                adapter.representation(&elems.subtract(x, y, c)),
                adapter.representation(&exp_sub)
            );
            let MapResult::Mapped(exp_mul) = embed
                .map(&Rationals.multiply(rx, ry, c).unwrap(), c)
                .unwrap()
            else {
                panic!("RationalEmbedding must map product");
            };
            assert_eq!(
                adapter.representation(&elems.multiply(x, y, c)),
                adapter.representation(&exp_mul)
            );
            if !y.is_zero() {
                let MapResult::Mapped(exp_div) =
                    embed.map(&Rationals.divide(rx, ry, c).unwrap(), c).unwrap()
                else {
                    panic!("RationalEmbedding must map quotient");
                };
                assert_eq!(
                    adapter.representation(&elems.divide(x, y, c)),
                    adapter.representation(&exp_div)
                );
            }
        }
    }
}

fn number_field_accounting(check: Check) {
    let limits = Limits::new();
    let all_fields = number_fields::fields();
    for (index, adapter) in all_fields.iter().enumerate() {
        let elems = number_fields::accounting_elements(adapter);
        assert_eq!(elems.len(), 3);
        let elem_runs = element_accounting(check, adapter, &limits, &elems);
        assert_eq!(elem_runs, 26);

        let ring = number_fields::polynomial_ring(adapter);
        let polys = number_fields::accounting_polynomials(&ring, adapter);
        assert_eq!(polys.len(), 2);
        let factor = &elems[0].0;
        let poly_runs = polynomial_accounting(check, &ring, adapter, &limits, factor, &polys);
        assert_eq!(poly_runs, 16);

        rational_embedding_accounting(check, adapter, &limits);

        let (name, expr, minimal) = FIELD_SPECS[index];
        let other_equal = number_fields::build_field(name, expr, minimal);
        let other_different = all_fields[(index + 1) % all_fields.len()].field();
        match check {
            Check::Work => {
                number_fields::same_parent_accounting(
                    adapter,
                    other_equal.field(),
                    other_different,
                );
            }
            Check::Cancellation => {
                number_fields::same_parent_cancellation(
                    adapter,
                    other_equal.field(),
                    other_different,
                );
            }
        }
    }
}

#[test]
fn number_fields_are_charged_exactly_and_roll_back() {
    number_field_accounting(Check::Work);
}

#[test]
fn number_fields_are_cancelled_at_every_charge_point() {
    number_field_accounting(Check::Cancellation);
}

#[test]
fn number_fields_decide_every_zero_test_without_a_charge() {
    let mut sequence = Sequence::new(0xC0EF_010B);
    for adapter in number_fields::fields() {
        let mut zeros = 0_usize;
        let mut nonzeros = 0_usize;
        for _ in 0..1_000 {
            let value = adapter.sample(&mut sequence);
            let elem = adapter.element(&value);
            let mut zero_ctx = Context::new(Limits::new().with_max_work(0), CancelFlag::new());
            let answer: ZeroTest<Infallible> =
                adapter.field().zero_test(&elem, &mut zero_ctx).unwrap();
            assert_eq!(zero_ctx.work_used(), 0);
            match answer {
                ZeroTest::Zero => {
                    assert!(
                        elem.is_zero(),
                        "{}: ZeroTest::Zero must match is_zero",
                        adapter.label()
                    );
                    zeros += 1;
                }
                ZeroTest::Nonzero => {
                    assert!(
                        !elem.is_zero(),
                        "{}: ZeroTest::Nonzero must match !is_zero",
                        adapter.label()
                    );
                    nonzeros += 1;
                }
            }
        }
        assert!(
            zeros > 0 && nonzeros > 0,
            "{}: observed {zeros} zeros and {nonzeros} nonzeros",
            adapter.label()
        );
    }
}
