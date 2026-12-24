//! The crate-internal pair check of the coefficient fields and the residue
//! rings, tested directly, since the library calls it only for the number
//! fields of `FieldElement`. The checks of the coefficient traits are in
//! `tests/coefficient.rs`.

use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use super::{
    CoefficientField, CoefficientRing, NumberField, NumberFieldElement, PrimeField, Rationals,
    ResidueRing, RingInverse, UnitInverse, require_same_parent,
};
use crate::algebra::factor_univariate;
use crate::context::{CancelFlag, CancelProbe, Clock, StorageCost};
use crate::multivariate::{MonomialOrder, MultivariateRing};
use crate::number::Integer;
use crate::parse;
use crate::polynomial::PolynomialRing;
use crate::{Context, ErrorClass, ErrorKind, FaultKind, LimitField, LimitId, Limits};

// Negative: the element 2 of F_5 and the element 2 of F_7 have the same
// residue, so only their parents tell them apart, and the pair check of the
// two parents fails with `VariableMismatch`, a fault of the input, in either
// order, under a work limit of 0 and without a charge. Each parent with
// itself passes.
#[test]
fn elements_of_different_prime_fields_fail_with_variable_mismatch() {
    let built = &mut Context::new(Limits::new(), CancelFlag::new());
    let five = PrimeField::new(5, built).unwrap();
    let seven = PrimeField::new(7, built).unwrap();
    let two = Integer::from(2_i64);
    let in_five = five.from_integer(&two, built).unwrap();
    let in_seven = seven.from_integer(&two, built).unwrap();
    assert_eq!((in_five.value(), in_seven.value()), (2, 2));
    let context = &mut Context::new(Limits::new().with_max_work(0), CancelFlag::new());
    for (left, right) in [(&five, &seven), (&seven, &five)] {
        let error = require_same_parent(left, right, context).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::VariableMismatch));
        assert_eq!(error.kind().class(), ErrorClass::Input);
        assert_eq!(error.span(), None);
        assert!(error.exceeded().is_none());
    }
    require_same_parent(&five, &five, context).unwrap();
    require_same_parent(&seven, &seven, context).unwrap();
    assert_eq!(context.work_used(), 0);
}

// Negative: the residue rings Z/6 and Z/9 are different parents, so their
// pair check fails with `VariableMismatch`, a fault of the input, in either
// order, under a work limit of 0 and without a charge, and so does that of
// Z/6 and Z/7, whose moduli have the same bits; and the quotient of a
// residue modulo 6 by the residue 0 modulo 9 fails with `VariableMismatch`,
// not `DivisionByZero`, since the pair check comes before the zero divisor.
// Each ring with itself, and with another ring of the same modulus, passes.
#[test]
fn residues_of_different_moduli_fail_with_variable_mismatch() {
    let built = &mut Context::new(Limits::new(), CancelFlag::new());
    let six = ResidueRing::new(&Integer::from(6_i64), built).unwrap();
    let nine = ResidueRing::new(&Integer::from(9_i64), built).unwrap();
    let seven = ResidueRing::new(&Integer::from(7_i64), built).unwrap();
    let context = &mut Context::new(Limits::new().with_max_work(0), CancelFlag::new());
    for (left, right) in [(&six, &nine), (&nine, &six), (&six, &seven), (&seven, &six)] {
        let error = require_same_parent(left, right, context).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::VariableMismatch));
        assert_eq!(error.kind().class(), ErrorClass::Input);
        assert_eq!(error.span(), None);
        assert!(error.exceeded().is_none());
    }
    require_same_parent(&six, &six, context).unwrap();
    require_same_parent(&nine, &nine, context).unwrap();
    let other_six = ResidueRing::new(&Integer::from(6_i64), built).unwrap();
    require_same_parent(&six, &other_six, context).unwrap();
    assert_eq!(context.work_used(), 0);
    let roomy = &mut Context::new(Limits::new(), CancelFlag::new());
    let error = tagged_quotient((6, 1), (9, 0), roomy).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::VariableMismatch));
    let error = tagged_quotient((9, 1), (9, 0), roomy).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));
}

/// The quotient of the pairs $(m, a)$ and $(n, b)$ of a modulus and a
/// residue, as the witnesses of the earlier implementation's specification
/// compose it: the residue rings of the two moduli, built in `context`, the
/// pair check of the two rings, then the unit inverse of the divisor, then
/// the product.
fn tagged_quotient(
    (m, a): (i64, i64),
    (n, b): (i64, i64),
    context: &mut Context,
) -> crate::Result<Integer> {
    let left = ResidueRing::new(&Integer::from(m), context)?;
    let right = ResidueRing::new(&Integer::from(n), context)?;
    require_same_parent(&left, &right, context)?;
    match right.unit_inverse(&Integer::from(b), context)? {
        RingInverse::Inverse(inverse) => left.multiply(&Integer::from(a), &inverse, context),
        RingInverse::NonUnit(divisor) => panic!("{b} is not a unit modulo {n}: {divisor}"),
    }
}

// The witnesses `residueTagged_mismatch_must_report` and
// `residueTagged_witness` of
// `cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:verification/Casxi/Spec/IntegerRings.lean`:
// the residue 3 modulo 5 divided by the residue 0 modulo 7 fails with
// `VariableMismatch` before the zero divisor, under the stated bounds of the
// first, 3 bits, 4 nodes and 24 bytes; the residue 1 modulo 7 divided by the
// residue 3 modulo 7 is 5.
#[test]
fn residue_witnesses_of_the_pair_check() {
    let stated = &mut Context::new(
        Limits::new()
            .with_max_integer_bits(3)
            .with_max_nodes(4)
            .with_max_storage_bytes(24),
        CancelFlag::new(),
    );
    let error = tagged_quotient((5, 3), (7, 0), stated).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::VariableMismatch));
    let roomy = &mut Context::new(Limits::new(), CancelFlag::new());
    assert_eq!(
        tagged_quotient((7, 1), (7, 3), roomy).unwrap(),
        Integer::from(5_i64)
    );
}

struct FixedClock;

impl Clock for FixedClock {
    fn now(&mut self) -> u64 {
        0
    }

    fn fork(&self) -> Box<dyn Clock> {
        Box::new(Self)
    }
}

#[derive(Clone)]
struct CountingProbe {
    polls: Arc<AtomicU64>,
    cancel_after: u64,
}

impl CountingProbe {
    fn after(cancel_after: u64) -> Self {
        Self {
            polls: Arc::new(AtomicU64::new(0)),
            cancel_after,
        }
    }

    fn never() -> Self {
        Self::after(u64::MAX)
    }

    fn polls(&self) -> u64 {
        self.polls.load(Ordering::SeqCst)
    }
}

impl CancelProbe for CountingProbe {
    fn is_cancelled(&mut self) -> bool {
        let poll = self.polls.fetch_add(1, Ordering::SeqCst) + 1;
        poll > self.cancel_after
    }

    fn fork(&self) -> Box<dyn CancelProbe> {
        Box::new(self.clone())
    }
}

// Negative: multivariate rings differing in coefficient ring, variable names
// or order, variable count, or monomial order (including `Block(0)` vs
// `GradedReverseLex`) fail `require_same_parent` in both directions with
// `Fault(VariableMismatch)`, and `same_parent` charges deterministically,
// respects `max_work`, and checks cancellation at every charge point.
#[test]
fn different_multivariate_rings_fail_with_variable_mismatch() {
    let built = &mut Context::new(Limits::new(), CancelFlag::new());
    let f5 = PrimeField::new(5, built).unwrap();
    let f7 = PrimeField::new(7, built).unwrap();

    let f5_xy_lex = MultivariateRing::new(f5, &["x", "y"], MonomialOrder::Lex, built).unwrap();
    let f7_xy_lex = MultivariateRing::new(f7, &["x", "y"], MonomialOrder::Lex, built).unwrap();

    let q_empty = MultivariateRing::new(Rationals, &[], MonomialOrder::Lex, built).unwrap();
    let q_empty_copy = MultivariateRing::new(Rationals, &[], MonomialOrder::Lex, built).unwrap();
    let q_xy_lex =
        MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::Lex, built).unwrap();
    let q_yx_lex =
        MultivariateRing::new(Rationals, &["y", "x"], MonomialOrder::Lex, built).unwrap();
    let q_xz_lex =
        MultivariateRing::new(Rationals, &["x", "z"], MonomialOrder::Lex, built).unwrap();
    let q_x_lex = MultivariateRing::new(Rationals, &["x"], MonomialOrder::Lex, built).unwrap();
    let q_xy_grlex =
        MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::GradedLex, built).unwrap();
    let q_xy_grevlex = MultivariateRing::new(
        Rationals,
        &["x", "y"],
        MonomialOrder::GradedReverseLex,
        built,
    )
    .unwrap();
    let q_xy_block0 =
        MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::block(0), built).unwrap();
    let q_xy_block1 =
        MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::block(1), built).unwrap();
    let q_xy_block2 =
        MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::block(2), built).unwrap();
    let q_ab_cde_lex =
        MultivariateRing::new(Rationals, &["ab", "cde"], MonomialOrder::Lex, built).unwrap();
    let q_ab_cde_lex_copy =
        MultivariateRing::new(Rationals, &["ab", "cde"], MonomialOrder::Lex, built).unwrap();

    // PrimeField mismatch still charges 1 + (1+1) + (1+1) = 5 deterministically in both directions.
    let c = &mut Context::new(Limits::new(), CancelFlag::new());
    for (left, right) in [(&f5_xy_lex, &f7_xy_lex), (&f7_xy_lex, &f5_xy_lex)] {
        let before = c.work_used();
        let error = require_same_parent(left, right, c).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::VariableMismatch));
        assert_eq!(error.kind().class(), ErrorClass::Input);
        assert_eq!(error.span(), None);
        assert!(error.exceeded().is_none());
        assert_eq!(c.work_used() - before, 5);
    }

    // All differing Q-ring pairs checked in both directions.
    for (left, right, expected_charge) in [
        (&q_xy_lex, &q_yx_lex, 5_u64),
        (&q_xy_lex, &q_xz_lex, 5),
        (&q_xy_lex, &q_x_lex, 3),
        (&q_xy_lex, &q_xy_grlex, 5),
        (&q_xy_grevlex, &q_xy_block0, 5),
        (&q_xy_grevlex, &q_xy_block2, 5),
        (&q_xy_block0, &q_xy_block1, 5),
        (&q_xy_lex, &q_ab_cde_lex, 5),
    ] {
        for (a, b) in [(left, right), (right, left)] {
            let before = c.work_used();
            let error = require_same_parent(a, b, c).unwrap_err();
            assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::VariableMismatch));
            assert_eq!(error.kind().class(), ErrorClass::Input);
            assert_eq!(error.span(), None);
            assert!(error.exceeded().is_none());
            assert_eq!(c.work_used() - before, expected_charge);
        }
    }

    // Separately constructed identical rings succeed in both directions with identical charges.
    let q_xy_lex_copy =
        MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::Lex, built).unwrap();
    let f5_xy_lex_copy = MultivariateRing::new(f5, &["x", "y"], MonomialOrder::Lex, built).unwrap();

    for (left, right, expected_charge) in [
        (&q_empty, &q_empty_copy, 1_u64),
        (&q_xy_lex, &q_xy_lex_copy, 5),
        (&q_xy_block0, &q_xy_block0, 5),
        (&q_ab_cde_lex, &q_ab_cde_lex_copy, 8),
    ] {
        let before_lr = c.work_used();
        require_same_parent(left, right, c).unwrap();
        let charge_lr = c.work_used() - before_lr;

        let before_rl = c.work_used();
        require_same_parent(right, left, c).unwrap();
        let charge_rl = c.work_used() - before_rl;

        assert_eq!(charge_lr, expected_charge);
        assert_eq!(charge_rl, expected_charge);
    }

    let before_lr = c.work_used();
    require_same_parent(&f5_xy_lex, &f5_xy_lex_copy, c).unwrap();
    let charge_lr = c.work_used() - before_lr;
    let before_rl = c.work_used();
    require_same_parent(&f5_xy_lex_copy, &f5_xy_lex, c).unwrap();
    assert_eq!(charge_lr, 5);
    assert_eq!(c.work_used() - before_rl, 5);

    // Work limit and cancellation at every charge point for `same_parent` / `require_same_parent`
    // (including a nested `MultivariateRing<MultivariateRing<Rationals>>` whose inner `same_parent` charges).
    let outer_left =
        MultivariateRing::new(q_ab_cde_lex.clone(), &["u"], MonomialOrder::Lex, built).unwrap();
    let outer_right =
        MultivariateRing::new(q_ab_cde_lex_copy.clone(), &["u"], MonomialOrder::Lex, built)
            .unwrap();
    // Inner `same_parent`: 1 + 3 + 4 = 8; outer: 1 + 2 = 3; total = 11 across 5 charge points.
    let probe = CountingProbe::never();
    let mut measure =
        Context::with_observers(Limits::new(), Box::new(FixedClock), Box::new(probe.clone()));
    assert!(outer_left.same_parent(&outer_right, &mut measure).unwrap());
    let needed = measure.work_used();
    let points = probe.polls();
    assert_eq!(needed, 11);
    assert_eq!(points, 5);

    for budget in 0..needed {
        let mut c_tight = Context::new(Limits::new().with_max_work(budget), CancelFlag::new());
        let error = require_same_parent(&outer_left, &outer_right, &mut c_tight).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            error.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Work)
        );
    }
    let mut c_exact = Context::new(Limits::new().with_max_work(needed), CancelFlag::new());
    require_same_parent(&outer_left, &outer_right, &mut c_exact).unwrap();
    assert_eq!(c_exact.work_used(), needed);

    let flag = CancelFlag::new();
    flag.cancel();
    let mut c_flagged = Context::new(Limits::new(), flag);
    let error = require_same_parent(&outer_left, &outer_right, &mut c_flagged).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Cancelled);
    assert_eq!(c_flagged.work_used(), 0);

    for k in 1..=points {
        let point_probe = CountingProbe::after(k - 1);
        let mut c_point = Context::with_observers(
            Limits::new(),
            Box::new(FixedClock),
            Box::new(point_probe.clone()),
        );
        let error = require_same_parent(&outer_left, &outer_right, &mut c_point).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Cancelled, "charge point {k}");
        assert_eq!(point_probe.polls(), k, "charge point {k}");
        assert!(c_point.work_used() < needed, "charge point {k}");
    }
}

#[test]
fn irreducible_certificate_is_only_constructible_via_checked_path() {
    use crate::algebra::factor_univariate;
    use crate::number::Rational;
    use crate::parse;
    use crate::polynomial::PolynomialRing;

    // From `src/coefficient/tests.rs`, `IrreducibleCertificate` cannot be built
    // directly because its `polynomial` field is private and `new_checked`
    // requires a `VerifiedIrreducible` witness whose constructor is private to
    // `crate::algebra::factorization`. The only way to obtain certificates is
    // through the checked factorization pipeline.
    let mut ctx = Context::new(Limits::new(), CancelFlag::new());
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
    let term = parse("(2*x - 1)*(x^2 + 1)*(x^3 - 2)", &mut ctx).unwrap();
    let poly = ring.expand(&term, &mut ctx).unwrap();
    let fac = factor_univariate(&ring, &poly, &mut ctx)
        .unwrap()
        .into_value()
        .unwrap();

    assert_eq!(fac.factors().len(), 3);
    for entry in fac.factors() {
        let cert: &super::IrreducibleCertificate = entry.certificate();
        assert_eq!(cert.polynomial().degrees(), entry.factor().degrees());
        assert_eq!(
            cert.polynomial().coefficients(),
            entry.factor().coefficients()
        );
        assert!(cert.polynomial().degree().unwrap() >= 1);
        assert_eq!(
            cert.polynomial().coefficients().last(),
            Some(&Rational::from(1_i64))
        );
    }
}

/// Factors an irreducible polynomial `expr` in variable `var` over $\mathbb{Q}$
/// and builds a fresh [`NumberField`] from its sole certificate.
fn build_number_field(var: &str, expr: &str, context: &mut Context) -> NumberField {
    let ring = PolynomialRing::new(Rationals, var, context).unwrap();
    let term = parse(expr, context).unwrap();
    let poly = ring.expand(&term, context).unwrap();
    let fac = factor_univariate(&ring, &poly, context)
        .unwrap()
        .into_value()
        .unwrap();
    assert_eq!(fac.factors().len(), 1);
    assert_eq!(fac.factors()[0].multiplicity(), 1);
    NumberField::new(fac.factors()[0].certificate(), context).unwrap()
}

/// Paired quotient helper mirroring [`tagged_quotient`] for [`NumberField`]:
/// verifies `require_same_parent` before calling `divide`.
fn number_field_tagged_quotient(
    (left_field, numerator): (&NumberField, &NumberFieldElement),
    (right_field, denominator): (&NumberField, &NumberFieldElement),
    context: &mut Context,
) -> crate::Result<NumberFieldElement> {
    require_same_parent(left_field, right_field, context)?;
    left_field.divide(numerator, denominator, context)
}

// Negative: `NumberField::same_parent` must compare defining
// minimal-polynomial terms deterministically without any `Arc::ptr_eq`
// shortcut. Cloned handles, self-comparisons, and separately constructed
// equal parents (including those factored from a different source variable
// name) all return `Ok(true)` with identical `work_used` and
// `CountingProbe::polls()`, respect `max_work` and every charge-point
// cancellation, and never call `Rational::compare` or fail `max_integer_bits`.
#[test]
fn cloned_and_separate_equal_number_fields_charge_identical_same_parent_work() {
    let built = &mut Context::new(Limits::new(), CancelFlag::new());

    let cases = [
        ("x", "x^2 - 2", "x", "x^2 - 2", 3_u64),
        ("x", "x^3 - 2", "x", "x^3 - 2", 3_u64),
        ("x", "x^4 + x + 1", "x", "x^4 + x + 1", 4_u64),
        ("x", "x^2 - 2", "t", "t^2 - 2", 3_u64),
        ("x", "x^4 + x + 1", "t", "t^4 + t + 1", 4_u64),
    ];

    for (var1, expr1, var2, expr2, expected_charge) in cases {
        let f1 = build_number_field(var1, expr1, built);
        let f2 = build_number_field(var2, expr2, built);
        let cloned = f1.clone();

        let expected_terms = f1.minimal_polynomial().degrees().len() as u64;
        assert_eq!(expected_charge, 1 + expected_terms);

        let pairs = [(&f1, &cloned), (&f1, &f2), (&f1, &f1), (&f2, &f1)];
        let mut observed = Vec::with_capacity(pairs.len());
        for (left, right) in pairs {
            let probe = CountingProbe::never();
            let mut ctx = Context::with_observers(
                Limits::new(),
                Box::new(FixedClock),
                Box::new(probe.clone()),
            );
            assert!(left.same_parent(right, &mut ctx).unwrap());
            observed.push((ctx.work_used(), probe.polls()));
        }

        for &(work, polls) in &observed {
            assert_eq!(work, expected_charge);
            assert_eq!(polls, expected_charge);
        }
        assert_eq!(observed[0], observed[1]);
        assert_eq!(observed[0], observed[2]);
        assert_eq!(observed[0], observed[3]);
    }

    // 3-term minimal polynomial: x^4 + x + 1 (needed = 4, points = 4).
    let quartic_1 = build_number_field("x", "x^4 + x + 1", built);
    let quartic_2 = build_number_field("t", "t^4 + t + 1", built);
    let quartic_clone = quartic_1.clone();
    let needed = 4_u64;
    let points = 4_u64;

    for rhs in [&quartic_clone, &quartic_2] {
        for budget in 0..needed {
            let mut c_tight = Context::new(Limits::new().with_max_work(budget), CancelFlag::new());
            let error = quartic_1.same_parent(rhs, &mut c_tight).unwrap_err();
            assert_eq!(error.kind(), ErrorKind::ResourceLimit);
            assert_eq!(
                error.exceeded().unwrap().id(),
                &LimitId::Field(LimitField::Work)
            );
        }

        let mut c_exact = Context::new(Limits::new().with_max_work(needed), CancelFlag::new());
        assert!(quartic_1.same_parent(rhs, &mut c_exact).unwrap());
        assert_eq!(c_exact.work_used(), needed);

        let flag = CancelFlag::new();
        flag.cancel();
        let mut c_flagged = Context::new(Limits::new(), flag);
        let error = quartic_1.same_parent(rhs, &mut c_flagged).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Cancelled);
        assert_eq!(c_flagged.work_used(), 0);

        for k in 1..=points {
            let point_probe = CountingProbe::after(k - 1);
            let mut c_point = Context::with_observers(
                Limits::new(),
                Box::new(FixedClock),
                Box::new(point_probe.clone()),
            );
            let error = quartic_1.same_parent(rhs, &mut c_point).unwrap_err();
            assert_eq!(error.kind(), ErrorKind::Cancelled, "charge point {k}");
            assert_eq!(point_probe.polls(), k, "charge point {k}");
            assert!(c_point.work_used() < needed, "charge point {k}");
        }
    }

    // Structural `Rational::eq` never calls `Rational::compare` and never fails
    // `max_integer_bits`, even with `max_integer_bits = 0` on non-dyadic
    // coefficients whose `Rational::compare` requires cross-products.
    let large_1 = build_number_field("x", "x^2 - 1021", built);
    let large_2 = build_number_field("t", "t^2 - 1021", built);
    let other_quad = build_number_field("x", "x^2 - 2", built);
    let non_dyadic_a = build_number_field("x", "x^2 - 2/3", built);
    let non_dyadic_b = build_number_field("x", "x^2 - 3/5", built);
    let mut zero_bits = Context::new(Limits::new().with_max_integer_bits(0), CancelFlag::new());
    // Confirm the constant terms themselves require cross-products under `Rational::compare`.
    let cmp_err = non_dyadic_a.minimal_polynomial().coefficients()[0]
        .compare(
            &non_dyadic_b.minimal_polynomial().coefficients()[0],
            &mut zero_bits,
        )
        .unwrap_err();
    assert_eq!(cmp_err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        cmp_err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::IntegerBits)
    );
    assert!(quartic_1.same_parent(&quartic_2, &mut zero_bits).unwrap());
    assert!(large_1.same_parent(&large_2, &mut zero_bits).unwrap());
    assert!(!large_1.same_parent(&other_quad, &mut zero_bits).unwrap());
    assert!(
        !non_dyadic_a
            .same_parent(&non_dyadic_b, &mut zero_bits)
            .unwrap()
    );
}

// Negative (FLD-R05): `require_same_parent` on distinct number
// fields fails with `Fault(VariableMismatch)` (`ErrorClass::Input`, no span,
// no exceeded limit) in both orders with symmetric deterministic work charges,
// and in a paired quotient fails `VariableMismatch` before `DivisionByZero`.
#[test]
fn elements_of_different_number_fields_fail_with_variable_mismatch() {
    let built = &mut Context::new(Limits::new(), CancelFlag::new());
    let q_sqrt2 = build_number_field("x", "x^2 - 2", built);
    let q_sqrt2_copy = build_number_field("t", "t^2 - 2", built);
    let q_sqrt3 = build_number_field("x", "x^2 - 3", built);
    let q_i = build_number_field("x", "x^2 + 1", built);
    let q_cbrt2 = build_number_field("x", "x^3 - 2", built);
    let q_cubic_1 = build_number_field("x", "x^3 + x + 1", built);
    let q_cubic_2 = build_number_field("x", "x^3 + x^2 + 1", built);
    let q_cubic_3 = build_number_field("x", "x^3 - x - 1", built);

    let mismatched_pairs = [
        // Same degree, same term count: charges 1 + term_count.
        (&q_sqrt2, &q_sqrt3, 3_u64),
        (&q_sqrt2, &q_i, 3_u64),
        (&q_cubic_1, &q_cubic_2, 4_u64),
        // Different degree: charges 1.
        (&q_sqrt2, &q_cbrt2, 1_u64),
        // Same degree, different term count: charges 1.
        (&q_cbrt2, &q_cubic_3, 1_u64),
    ];

    let c = &mut Context::new(Limits::new(), CancelFlag::new());
    for (left, right, expected_charge) in mismatched_pairs {
        for (a, b) in [(left, right), (right, left)] {
            let before = c.work_used();
            let error = require_same_parent(a, b, c).unwrap_err();
            assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::VariableMismatch));
            assert_eq!(error.kind().class(), ErrorClass::Input);
            assert_eq!(error.span(), None);
            assert!(error.exceeded().is_none());
            assert_eq!(c.work_used() - before, expected_charge);
        }
    }

    // Equal parents succeed with symmetric work charges.
    let before_lr = c.work_used();
    require_same_parent(&q_sqrt2, &q_sqrt2_copy, c).unwrap();
    let charge_lr = c.work_used() - before_lr;
    let before_rl = c.work_used();
    require_same_parent(&q_sqrt2_copy, &q_sqrt2, c).unwrap();
    let charge_rl = c.work_used() - before_rl;
    assert_eq!(charge_lr, 3);
    assert_eq!(charge_rl, 3);

    // Paired quotient: parent mismatch fails `VariableMismatch` before
    // `DivisionByZero`; same-parent division by zero fails `DivisionByZero`;
    // same-parent nonzero division succeeds.
    let a_sqrt2 = q_sqrt2.generator(built).unwrap();
    let zero_sqrt2 = q_sqrt2.zero(built).unwrap();
    let zero_sqrt3 = q_sqrt3.zero(built).unwrap();
    let two_sqrt2 = q_sqrt2.from_integer(&Integer::from(2_i64), built).unwrap();

    let roomy = &mut Context::new(Limits::new(), CancelFlag::new());
    let mismatch =
        number_field_tagged_quotient((&q_sqrt2, &a_sqrt2), (&q_sqrt3, &zero_sqrt3), roomy)
            .unwrap_err();
    assert_eq!(
        mismatch.kind(),
        ErrorKind::Fault(FaultKind::VariableMismatch)
    );
    assert_eq!(mismatch.kind().class(), ErrorClass::Input);
    assert_eq!(mismatch.span(), None);
    assert!(mismatch.exceeded().is_none());

    let div_zero =
        number_field_tagged_quotient((&q_sqrt2, &a_sqrt2), (&q_sqrt2, &zero_sqrt2), roomy)
            .unwrap_err();
    assert_eq!(div_zero.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));
    assert_eq!(div_zero.span(), None);
    assert!(div_zero.exceeded().is_none());

    let quotient =
        number_field_tagged_quotient((&q_sqrt2, &two_sqrt2), (&q_sqrt2_copy, &a_sqrt2), roomy)
            .unwrap();
    assert_eq!(quotient.degrees(), a_sqrt2.degrees());
    assert_eq!(quotient.coefficients(), a_sqrt2.coefficients());
}

/// Factors an irreducible polynomial `expr` in variable `var` over $\mathbb{Q}$
/// and builds a fresh embedded [`NumberField`] at canonical complex root index
/// `embedding`.
fn build_embedded_number_field(
    var: &str,
    expr: &str,
    embedding: u64,
    context: &mut Context,
) -> NumberField {
    let ring = PolynomialRing::new(Rationals, var, context).unwrap();
    let term = parse(expr, context).unwrap();
    let poly = ring.expand(&term, context).unwrap();
    let fac = factor_univariate(&ring, &poly, context)
        .unwrap()
        .into_value()
        .unwrap();
    assert_eq!(fac.factors().len(), 1);
    assert_eq!(fac.factors()[0].multiplicity(), 1);
    NumberField::with_embedding(fac.factors()[0].certificate(), embedding, context).unwrap()
}

// Negative (FLD-R05): two number fields sharing the exact same minimal
// polynomial but carrying different selected complex embeddings (or one
// embedded and one unembedded) MUST fail `same_parent` (`Ok(false)`) and
// `require_same_parent` (`Fault(VariableMismatch)`) deterministically without
// pointer shortcuts, and in a paired quotient fail `VariableMismatch` before
// `DivisionByZero`. Equal embedded parents (cloned or separately built) charge
// identical work and probe polls, and out-of-range embedding indices fail
// `Fault(OutsideDomain)` before charging work.
#[test]
fn different_embeddings_of_same_number_field_fail_with_variable_mismatch() {
    let built = &mut Context::new(Limits::new(), CancelFlag::new());
    let qi_none = build_number_field("x", "x^2 + 1", built);
    let qi_0 = build_embedded_number_field("x", "x^2 + 1", 0, built);
    let qi_1 = build_embedded_number_field("x", "x^2 + 1", 1, built);
    let qi_1_copy = build_embedded_number_field("t", "t^2 + 1", 1, built);
    let qi_1_clone = qi_1.clone();

    let cbrt2_0 = build_embedded_number_field("x", "x^3 - 2", 0, built);
    let cbrt2_2 = build_embedded_number_field("t", "t^3 - 2", 2, built);

    assert_eq!(qi_none.embedding(), None);
    assert_eq!(qi_0.embedding(), Some(0));
    assert_eq!(qi_1.embedding(), Some(1));
    assert_eq!(cbrt2_2.embedding(), Some(2));

    // Different embeddings (and embedded vs unembedded) of the same minimal
    // polynomial fail `require_same_parent` with `VariableMismatch` in both
    // orders, charging 1 unit deterministically.
    let c = &mut Context::new(Limits::new(), CancelFlag::new());
    for (left, right) in [
        (&qi_0, &qi_1),
        (&qi_1, &qi_0),
        (&qi_0, &qi_none),
        (&qi_none, &qi_0),
        (&cbrt2_0, &cbrt2_2),
        (&cbrt2_2, &cbrt2_0),
    ] {
        let before = c.work_used();
        let error = require_same_parent(left, right, c).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::VariableMismatch));
        assert_eq!(error.kind().class(), ErrorClass::Input);
        assert_eq!(error.span(), None);
        assert!(error.exceeded().is_none());
        assert_eq!(c.work_used() - before, 1);
    }

    // Equal embedded parents (cloned vs separately constructed in another
    // variable) incur identical work and probe polls (`1 + term_count = 3`).
    let mut observed = Vec::new();
    for (left, right) in [
        (&qi_1, &qi_1_clone),
        (&qi_1, &qi_1_copy),
        (&qi_1_copy, &qi_1),
        (&qi_1, &qi_1),
    ] {
        let probe = CountingProbe::never();
        let mut ctx =
            Context::with_observers(Limits::new(), Box::new(FixedClock), Box::new(probe.clone()));
        assert!(left.same_parent(right, &mut ctx).unwrap());
        observed.push((ctx.work_used(), probe.polls()));
    }
    for &(work, polls) in &observed {
        assert_eq!(work, 3);
        assert_eq!(polls, 3);
    }

    // Tight work limit and cancellation on different-embedding `same_parent`.
    let mut zero_work = Context::new(Limits::new().with_max_work(0), CancelFlag::new());
    let work_err = qi_0.same_parent(&qi_1, &mut zero_work).unwrap_err();
    assert_eq!(work_err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        work_err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::Work)
    );
    let cancel_flag = CancelFlag::new();
    cancel_flag.cancel();
    let mut cancelled = Context::new(Limits::new(), cancel_flag);
    assert_eq!(
        qi_0.same_parent(&qi_1, &mut cancelled).unwrap_err().kind(),
        ErrorKind::Cancelled
    );

    // Paired quotient: different embeddings of the same minimal polynomial
    // fail `VariableMismatch` BEFORE `DivisionByZero`.
    let a_0 = qi_0.generator(built).unwrap();
    let zero_1 = qi_1.zero(built).unwrap();
    let roomy = &mut Context::new(Limits::new(), CancelFlag::new());
    let mismatch =
        number_field_tagged_quotient((&qi_0, &a_0), (&qi_1, &zero_1), roomy).unwrap_err();
    assert_eq!(
        mismatch.kind(),
        ErrorKind::Fault(FaultKind::VariableMismatch)
    );
    assert_eq!(mismatch.span(), None);

    // Out-of-range embedding index fails `Fault(OutsideDomain)` before limits
    // or charges (even under `max_work = 0` and cancelled flag).
    let ring = PolynomialRing::new(Rationals, "x", built).unwrap();
    let poly = ring
        .expand(&parse("x^2 + 1", built).unwrap(), built)
        .unwrap();
    let fac = factor_univariate(&ring, &poly, built)
        .unwrap()
        .into_value()
        .unwrap();
    let cert = fac.factors()[0].certificate();
    let flag = CancelFlag::new();
    flag.cancel();
    let mut tight = Context::new(Limits::new().with_max_work(0), flag);
    let oob = NumberField::with_embedding(cert, 2, &mut tight).unwrap_err();
    assert_eq!(oob.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
    assert_eq!(oob.span(), None);
    assert_eq!(tight.work_used(), 0);

    // StorageCost admission on `NumberField::with_embedding`.
    let needed = qi_1.storage();
    assert!(needed.nodes > qi_none.storage().nodes);
    assert!(needed.bytes > qi_none.storage().bytes);
    let mut c_nodes = Context::new(
        Limits::new().with_max_nodes(needed.nodes - 1),
        CancelFlag::new(),
    );
    assert_eq!(
        NumberField::with_embedding(cert, 1, &mut c_nodes)
            .unwrap_err()
            .exceeded()
            .unwrap()
            .id(),
        &LimitId::Field(LimitField::Nodes)
    );
    let mut c_bytes = Context::new(
        Limits::new().with_max_storage_bytes(needed.bytes - 1),
        CancelFlag::new(),
    );
    assert_eq!(
        NumberField::with_embedding(cert, 1, &mut c_bytes)
            .unwrap_err()
            .exceeded()
            .unwrap()
            .id(),
        &LimitId::Field(LimitField::StorageBytes)
    );
    let mut c_exact = Context::new(
        Limits::new()
            .with_max_nodes(needed.nodes)
            .with_max_storage_bytes(needed.bytes),
        CancelFlag::new(),
    );
    let admitted = NumberField::with_embedding(cert, 1, &mut c_exact).unwrap();
    assert_eq!(admitted.embedding(), Some(1));
    assert_eq!(admitted.storage(), needed);
}
