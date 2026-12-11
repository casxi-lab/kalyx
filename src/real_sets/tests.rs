//! Crate-internal unit tests for `kalyx::real_sets`.

use std::cmp::Ordering;

use crate::coefficient::Rationals;
use crate::context::{CancelFlag, Storage};
use crate::number::Rational;
use crate::polynomial::PolynomialRing;
use crate::real_roots::RealAlgebraic;
use crate::term::{Relation, Term};
use crate::{Context, ErrorKind, FaultKind, Limits};

use super::solver::rational_between;
use super::{Endpoint, RealInterval, RealSet, solve_condition};

fn roomy_context() -> Context {
    Context::new(
        Limits::new()
            .with_max_work(u64::MAX)
            .with_max_output_bytes(u64::MAX)
            .with_max_nodes(1 << 24)
            .with_max_storage_bytes(1 << 32),
        CancelFlag::new(),
    )
}

#[test]
fn endpoint_and_interval_storage_formulas_are_exact() {
    let mut ctx = roomy_context();
    assert_eq!(Endpoint::NegativeInfinity.storage(), Storage::new(1, 4));
    assert_eq!(Endpoint::PositiveInfinity.storage(), Storage::new(1, 4));

    let two = RealAlgebraic::from_rational(&Rational::from(2_i64), &mut ctx).unwrap();
    let finite = Endpoint::Finite(two.clone());
    assert_eq!(
        finite.storage(),
        Storage::new(1, 4).saturating_add(two.storage())
    );

    let empty = RealSet::empty(&mut ctx).unwrap();
    assert_eq!(empty.storage(), Storage::new(1, 4));

    let reals = RealSet::reals(&mut ctx).unwrap();
    assert_eq!(reals.intervals()[0].storage(), Storage::new(3, 12));
    assert_eq!(reals.storage(), Storage::new(4, 16));
}

#[test]
fn rational_between_separates_close_irrationals_and_rationals() {
    let mut ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
    let x = ring.generator(&mut ctx).unwrap();
    let x2 = ring.power(&x, 2, &mut ctx).unwrap();

    // sqrt(2) and sqrt(2 + 1/100) have overlapping initial hulls.
    let c2 = ring.constant(&Rational::from(2_i64), &mut ctx).unwrap();
    let p_a = ring.subtract(&x2, &c2, &mut ctx).unwrap();
    let a = RealAlgebraic::from_root(&p_a, 1, &mut ctx).unwrap();

    let near = Rational::new(201_i64.into(), 100_i64.into(), &mut ctx).unwrap();
    let c_near = ring.constant(&near, &mut ctx).unwrap();
    let p_b = ring.subtract(&x2, &c_near, &mut ctx).unwrap();
    let b = RealAlgebraic::from_root(&p_b, 1, &mut ctx).unwrap();

    let mid = rational_between(&ring, &a, &b, &mut ctx).unwrap();
    let mid_alg = RealAlgebraic::from_rational(&mid, &mut ctx).unwrap();
    assert_eq!(a.compare(&mid_alg, &mut ctx).unwrap(), Ordering::Less);
    assert_eq!(mid_alg.compare(&b, &mut ctx).unwrap(), Ordering::Less);

    // Rational vs irrational touching hull boundary.
    let lo_rat = RealAlgebraic::from_rational(a.isolating_interval().0, &mut ctx).unwrap();
    let mid_left = rational_between(&ring, &lo_rat, &a, &mut ctx).unwrap();
    let mid_left_alg = RealAlgebraic::from_rational(&mid_left, &mut ctx).unwrap();
    assert_eq!(
        lo_rat.compare(&mid_left_alg, &mut ctx).unwrap(),
        Ordering::Less
    );
    assert_eq!(mid_left_alg.compare(&a, &mut ctx).unwrap(), Ordering::Less);

    let hi_rat = RealAlgebraic::from_rational(a.isolating_interval().1, &mut ctx).unwrap();
    let mid_right = rational_between(&ring, &a, &hi_rat, &mut ctx).unwrap();
    let mid_right_alg = RealAlgebraic::from_rational(&mid_right, &mut ctx).unwrap();
    assert_eq!(a.compare(&mid_right_alg, &mut ctx).unwrap(), Ordering::Less);
    assert_eq!(
        mid_right_alg.compare(&hi_rat, &mut ctx).unwrap(),
        Ordering::Less
    );
}

#[test]
fn non_condition_term_rejected_with_syntax_fault() {
    let mut ctx = roomy_context();
    let x = Term::symbol("x", &mut ctx).unwrap();
    let err = solve_condition(&x, "x", &mut ctx).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Syntax));
}

#[test]
fn malformed_internal_interval_reports_internal_fault_not_panic() {
    let mut ctx = roomy_context();
    let bad = RealInterval::from_validated(
        Endpoint::PositiveInfinity,
        false,
        Endpoint::NegativeInfinity,
        false,
    );
    let err = bad.check(&mut ctx).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Internal));

    let zero = RealAlgebraic::from_rational(&Rational::from(0_i64), &mut ctx).unwrap();
    let bad_set = RealSet::from_canonical(vec![
        RealInterval::from_validated(
            Endpoint::NegativeInfinity,
            false,
            Endpoint::Finite(zero.clone()),
            true,
        ),
        RealInterval::from_validated(
            Endpoint::Finite(zero),
            false,
            Endpoint::PositiveInfinity,
            false,
        ),
    ]);
    let err = bad_set.check(&mut ctx).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Internal));
}

#[test]
fn relation_storage_formula_matches_parts() {
    let mut ctx = roomy_context();
    let x = Term::symbol("x", &mut ctx).unwrap();
    let zero = Term::number(Rational::from(0_i64), &mut ctx).unwrap();
    let cond = Term::comparison(Relation::Gt, &x, &zero, &mut ctx).unwrap();
    let rel = solve_condition(&cond, "x", &mut ctx).unwrap();
    let expected = Storage::new(1, 9)
        .saturating_add(rel.solutions().storage())
        .saturating_add(rel.domain().storage());
    assert_eq!(rel.storage(), expected);
}
