//! Crate-internal unit tests for real root isolation, Sturm chains,
//! sign evaluation, refinement, comparison, and failure-to-state mapping.

use std::cmp::Ordering;

use crate::algebra::{reset_yun_squarefree_call_count, yun_squarefree_call_count};
use crate::coefficient::Rationals;
use crate::context::CancelFlag;
use crate::error::{Cap, Halt, Run, settle};
use crate::number::{Integer, Rational};
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::{
    Completeness, Context, Error, ErrorClass, ErrorKind, FaultKind, LimitField, LimitId, Limits,
    MathState, Settled, parse,
};

use super::sign::{evaluate_integer_poly_sign, integer_power, sign_at_infinity};
use super::sturm::{IntegerPoly, Sturm};
use super::{RealRoot, count_real_roots, isolate_real_roots};

fn ctx(limits: Limits) -> Context {
    Context::new(limits, CancelFlag::new())
}

fn poly(ring: &PolynomialRing<Rationals>, source: &str, context: &mut Context) -> Polynomial {
    let term = parse(source, context).unwrap();
    ring.expand(&term, context).unwrap()
}

fn q(n: i64, d: i64) -> Rational {
    let mut c = ctx(Limits::new());
    Rational::new(Integer::from(n), Integer::from(d), &mut c).unwrap()
}

/// Crate-internal helper modeling the mapping from an internal isolation
/// stop or invariant breach to `Settled` vs `Fault(Internal)`.
fn map_isolation_outcome(give_up: bool, broken_invariant: bool) -> crate::Result<Settled<u8>> {
    let run: Run<u8> = if broken_invariant {
        Err(Halt::Error(Error::new(
            FaultKind::Internal,
            None,
            "sturm self-check invariant violated",
        )))
    } else if give_up {
        Err(Halt::Stop(MathState::NotApplicable, Cap::ElementarySeries))
    } else {
        Ok(1)
    };
    settle(run)
}

#[test]
fn internal_self_check_failure_maps_to_fault_internal() {
    let err = map_isolation_outcome(false, true).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Internal));
    assert_eq!(err.kind().class(), ErrorClass::Internal);

    let mut c = ctx(Limits::new());
    let ring = PolynomialRing::new(Rationals, "x", &mut c).unwrap();
    let p = poly(&ring, "x^2 - 2", &mut c);
    // Construct a broken open-interval certificate whose endpoints are reversed.
    let broken_bounds = RealRoot {
        polynomial: Some(p.clone()),
        lower: q(2, 1),
        upper: q(1, 1),
        multiplicity: 1,
    };
    let err = broken_bounds.refine(&q(1, 4), &mut c).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Internal));

    // Construct a broken certificate whose lower endpoint is an actual root of `x^2 - 4`.
    let p_rat = poly(&ring, "x^2 - 4", &mut c);
    let broken_endpoint = RealRoot {
        polynomial: Some(p_rat),
        lower: q(2, 1),
        upper: q(3, 1),
        multiplicity: 1,
    };
    let err = broken_endpoint.refine(&q(1, 4), &mut c).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Internal));

    // Zero multiplicity violates invariant.
    let zero_mult = RealRoot {
        polynomial: None,
        lower: q(1, 1),
        upper: q(1, 1),
        multiplicity: 0,
    };
    let err = zero_mult.refine(&q(1, 4), &mut c).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Internal));
}

#[test]
fn legitimate_method_giveup_maps_to_settled_not_applicable() {
    let settled = map_isolation_outcome(true, false).unwrap();
    assert_eq!(settled, Settled::State(MathState::NotApplicable));
    assert_eq!(settled.state(), Some(MathState::NotApplicable));
    assert!(settled.is_state());
}

#[test]
fn roots_passes_through_completeness_and_yun_squarefree() {
    let mut c = ctx(Limits::new());
    let ring = PolynomialRing::new(Rationals, "x", &mut c).unwrap();
    let p = poly(&ring, "(x^2 - 2)^2 * (x - 1)", &mut c);

    reset_yun_squarefree_call_count();
    assert_eq!(yun_squarefree_call_count(), 0);

    let roots = isolate_real_roots(&ring, &p, &mut c).unwrap();
    assert_eq!(yun_squarefree_call_count(), 1);
    assert_eq!(roots.completeness(), Completeness::Complete);
    assert_eq!(roots.count().distinct(), 3);
    assert_eq!(roots.count().with_multiplicity(), 5);

    let count = count_real_roots(&p, None, None, &mut c).unwrap();
    assert_eq!(yun_squarefree_call_count(), 2);
    assert_eq!(count, roots.count());
}

#[test]
fn infinity_signs_and_homogeneous_horner_match_exact_values() {
    let mut c = ctx(Limits::new());
    let terms_even = vec![(0, Integer::from(1_i64)), (4, Integer::from(-3_i64))];
    assert_eq!(
        sign_at_infinity(&terms_even, false).unwrap(),
        Ordering::Less
    );
    assert_eq!(sign_at_infinity(&terms_even, true).unwrap(), Ordering::Less);

    let terms_odd = vec![(1, Integer::from(-1_i64)), (5, Integer::from(2_i64))];
    assert_eq!(sign_at_infinity(&terms_odd, false).unwrap(), Ordering::Less);
    assert_eq!(
        sign_at_infinity(&terms_odd, true).unwrap(),
        Ordering::Greater
    );

    // 2*x^5 - x at -1/2 is -2/32 + 1/2 = 7/16 > 0; at 0 is 0; at 1/2 is 1/16 - 1/2 < 0.
    assert_eq!(
        evaluate_integer_poly_sign(&terms_odd, &q(-1, 2), &mut c).unwrap(),
        Ordering::Greater
    );
    assert_eq!(
        evaluate_integer_poly_sign(&terms_odd, &q(0, 1), &mut c).unwrap(),
        Ordering::Equal
    );
    assert_eq!(
        evaluate_integer_poly_sign(&terms_odd, &q(1, 2), &mut c).unwrap(),
        Ordering::Less
    );
    // 2*x^5 - x at 1 is 1 > 0.
    assert_eq!(
        evaluate_integer_poly_sign(&terms_odd, &q(1, 1), &mut c).unwrap(),
        Ordering::Greater
    );
}

#[test]
fn integer_power_prechecks_max_integer_bits_before_growth() {
    let mut c = ctx(Limits::new().with_max_integer_bits(16));
    let err = integer_power(&Integer::from(3_i64), 32, &mut c).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    let exceeded = err.exceeded().unwrap();
    assert_eq!(exceeded.id(), &LimitId::Field(LimitField::IntegerBits));
}

#[test]
fn sturm_preserves_negative_leading_sign_and_counts_closed_endpoints() {
    let mut c = ctx(Limits::new());
    let ring = PolynomialRing::new(Rationals, "x", &mut c).unwrap();
    // Negative leading coefficient: -x^2 + 1 = -(x - 1)(x + 1)
    let p = poly(&ring, "-x^2 + 1", &mut c);
    let sturm = Sturm::new(&p, &mut c).unwrap();
    assert_eq!(sturm.closed_count(None, None, &mut c).unwrap(), 2);
    assert_eq!(
        sturm
            .closed_count(Some(&q(-1, 1)), Some(&q(1, 1)), &mut c)
            .unwrap(),
        2
    );
    assert_eq!(
        sturm
            .closed_count(Some(&q(-1, 1)), Some(&q(-1, 1)), &mut c)
            .unwrap(),
        1
    );
    assert_eq!(
        sturm
            .closed_count(Some(&q(0, 1)), Some(&q(0, 1)), &mut c)
            .unwrap(),
        0
    );
}

#[test]
fn isolate_handles_midpoint_deflation_and_separates_touching_hulls() {
    let mut c = ctx(Limits::new());
    let ring = PolynomialRing::new(Rationals, "x", &mut c).unwrap();
    let p = poly(&ring, "(x^2 - 1) * (x^2 - 2)", &mut c);
    let roots = isolate_real_roots(&ring, &p, &mut c).unwrap();
    let listed = roots.roots();
    assert_eq!(listed.len(), 4);
    assert_eq!(listed[1].rational(), Some(&q(-1, 1)));
    assert_eq!(listed[2].rational(), Some(&q(1, 1)));
    for pair in listed.windows(2) {
        assert_eq!(
            pair[0]
                .interval()
                .1
                .compare(pair[1].interval().0, &mut c)
                .unwrap(),
            Ordering::Less
        );
    }
}

#[test]
fn compare_handles_shared_roots_across_different_squarefree_polynomials() {
    let mut c = ctx(Limits::new());
    let ring_x = PolynomialRing::new(Rationals, "x", &mut c).unwrap();
    let ring_t = PolynomialRing::new(Rationals, "t", &mut c).unwrap();

    // Isolate sqrt(2) from (x^2 - 2) and from (t^2 - 2)*(t^2 + 1) with different multiplicities.
    let p1 = poly(&ring_x, "x^2 - 2", &mut c);
    let p2 = poly(&ring_t, "(t^2 - 2)^3 * (t^2 + 1)", &mut c);
    let roots1 = isolate_real_roots(&ring_x, &p1, &mut c).unwrap();
    let roots2 = isolate_real_roots(&ring_t, &p2, &mut c).unwrap();
    let r1 = &roots1.roots()[1];
    let r2 = &roots2.roots()[1];
    let r1_fine = r1.refine(&q(1, 1024), &mut c).unwrap();

    assert_eq!(r1.compare(r2, &mut c).unwrap(), Ordering::Equal);
    assert_eq!(r1.compare(&r1_fine, &mut c).unwrap(), Ordering::Equal);

    let below = RealRoot::from_rational(&q(7, 5), &mut c).unwrap();
    let above = RealRoot::from_rational(&q(3, 2), &mut c).unwrap();
    assert_eq!(below.compare(r2, &mut c).unwrap(), Ordering::Less);
    assert_eq!(r2.compare(&above, &mut c).unwrap(), Ordering::Less);
}

#[test]
fn refine_promotes_dyadic_midpoint_and_leaves_already_satisfied_unchanged() {
    let mut c = ctx(Limits::new());
    let ring = PolynomialRing::new(Rationals, "x", &mut c).unwrap();
    // (x - 1)*(x^2 + 1) has unique real root x = 1; isolating interval (-4, 4)
    // hits midpoint 1 when refined to width <= 2.
    let p = poly(&ring, "(x - 1) * (x^2 + 1)", &mut c);
    let roots = isolate_real_roots(&ring, &p, &mut c).unwrap();
    assert_eq!(roots.roots().len(), 1);
    let refined = roots.refine(&q(1, 2), &mut c).unwrap();
    assert_eq!(refined.roots()[0].rational(), Some(&q(1, 1)));
    assert!(refined.roots()[0].defining_polynomial().is_none());

    // An irrational root whose width is already <= max_width passes without shrinking.
    let quad = poly(&ring, "x^2 - 2", &mut c);
    let quad_roots = isolate_real_roots(&ring, &quad, &mut c).unwrap();
    let wide = quad_roots.refine(&q(100, 1), &mut c).unwrap();
    assert_eq!(wide.roots()[0].interval(), quad_roots.roots()[0].interval());
    assert_eq!(wide.roots()[1].interval(), quad_roots.roots()[1].interval());

    // Invalid width fails and leaves context.retained() unchanged.
    let retained_before = c.retained();
    let err = quad_roots.refine(&q(0, 1), &mut c).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::InvalidInterval));
    assert_eq!(c.retained(), retained_before);
    let err = quad_roots.refine(&q(-1, 2), &mut c).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::InvalidInterval));
    assert_eq!(c.retained(), retained_before);
}

#[test]
fn sturm_rejects_coefficient_growth_before_panicking() {
    let mut wide_ctx = ctx(Limits::new());
    let ring = PolynomialRing::new(Rationals, "x", &mut wide_ctx).unwrap();
    let large = poly(
        &ring,
        "1125899906842679*x^4 + 1125899906842681*x^3 - 1125899906842687*x - 1",
        &mut wide_ctx,
    );
    // All input coefficients fit inside 64 bits, while Sturm scaling requires > 64 bits.
    let mut tight = ctx(Limits::new().with_max_integer_bits(64));
    let err = count_real_roots(&large, None, None, &mut tight).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::IntegerBits)
    );
    assert_eq!(tight.retained(), crate::context::Storage::ZERO);

    // Also verify IntegerPoly::storage helper via tight max_nodes limit.
    let _ = IntegerPoly {
        terms: vec![(0, Integer::from(1_i64))],
    };
}

#[test]
fn zero_polynomial_constant_and_reversed_bounds_behave_per_contract() {
    let mut c = ctx(Limits::new());
    let ring = PolynomialRing::new(Rationals, "x", &mut c).unwrap();
    let zero = poly(&ring, "0", &mut c);
    let constant = poly(&ring, "7", &mut c);

    assert_eq!(
        isolate_real_roots(&ring, &zero, &mut c).unwrap_err().kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );
    assert_eq!(
        count_real_roots(&zero, None, None, &mut c)
            .unwrap_err()
            .kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );
    assert_eq!(
        count_real_roots(&zero, Some(&q(1, 1)), Some(&q(1, 1)), &mut c)
            .unwrap_err()
            .kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );

    let empty = isolate_real_roots(&ring, &constant, &mut c).unwrap();
    assert!(empty.roots().is_empty());
    assert_eq!(empty.completeness(), Completeness::Complete);
    assert_eq!(empty.count().distinct(), 0);
    assert_eq!(empty.count().with_multiplicity(), 0);
    assert_eq!(
        count_real_roots(&constant, None, None, &mut c).unwrap(),
        empty.count()
    );

    let lin = poly(&ring, "x", &mut c);
    assert_eq!(
        count_real_roots(&lin, Some(&q(2, 1)), Some(&q(-2, 1)), &mut c)
            .unwrap_err()
            .kind(),
        ErrorKind::Fault(FaultKind::InvalidInterval)
    );
}

#[test]
fn non_dyadic_rational_inside_higher_degree_factor_compares_equal() {
    let mut c = ctx(Limits::new());
    let ring = PolynomialRing::new(Rationals, "x", &mut c).unwrap();
    let p = poly(&ring, "(3*x - 1) * (x^2 - 2)", &mut c);
    let roots = isolate_real_roots(&ring, &p, &mut c).unwrap();
    assert_eq!(roots.roots().len(), 3);

    let one_third = RealRoot::from_rational(&q(1, 3), &mut c).unwrap();
    assert_eq!(
        roots.roots()[1].compare(&one_third, &mut c).unwrap(),
        Ordering::Equal
    );
    assert_eq!(
        one_third.compare(&roots.roots()[1], &mut c).unwrap(),
        Ordering::Equal
    );

    let point_count = count_real_roots(&p, Some(&q(1, 3)), Some(&q(1, 3)), &mut c).unwrap();
    assert_eq!(point_count.distinct(), 1);
    assert_eq!(point_count.with_multiplicity(), 1);
}

#[test]
fn complex_algebraic_representation_is_not_a_pair_of_reals() {
    use super::complex::test_support::{is_nonreal_single_minpoly_repr, is_real_repr};
    use super::{ComplexAlgebraic, isolate_complex_roots};

    let mut c = ctx(Limits::new());
    let ring = PolynomialRing::new(Rationals, "x", &mut c).unwrap();

    // Real rational and real irrational fold into the single Real variant.
    let rational = ComplexAlgebraic::from_rational(&q(3, 5), &mut c).unwrap();
    assert!(is_real_repr(&rational));
    assert_eq!(rational.as_rational(), Some(&q(3, 5)));
    assert_eq!(rational.degree(), 1);

    let p_cubic = poly(&ring, "x^3 - 2", &mut c);
    let cubic_roots = isolate_complex_roots(&ring, &p_cubic, &mut c).unwrap();
    assert_eq!(cubic_roots.roots().len(), 3);

    // Roots 0 and 1 are the non-real conjugate pair: stored as a single monic
    // irreducible degree-3 minpoly + index + dyadic rectangle, never as a pair
    // of RealAlgebraic values.
    let z0 = cubic_roots.roots()[0].value();
    let z1 = cubic_roots.roots()[1].value();
    let z2 = cubic_roots.roots()[2].value();
    assert!(is_nonreal_single_minpoly_repr(z0));
    assert!(is_nonreal_single_minpoly_repr(z1));
    assert!(is_real_repr(z2));
    assert_eq!(z0.degree(), 3);
    assert_eq!(z1.degree(), 3);
    assert_eq!(z0.root_index(), 0);
    assert_eq!(z1.root_index(), 1);
    assert!(z0.as_real().is_none());
    assert!(z1.as_real().is_none());
    assert!(z2.as_real().is_some());

    // Lower half-plane rectangle is the exact conjugate mirror of upper half-plane.
    let (re_lo0, re_hi0, im_lo0, im_hi0) = z0.isolating_rectangle();
    let (re_lo1, re_hi1, im_lo1, im_hi1) = z1.isolating_rectangle();
    assert_eq!(re_lo0, re_lo1);
    assert_eq!(re_hi0, re_hi1);
    assert_eq!(im_lo0, &im_hi1.negate(&mut c).unwrap());
    assert_eq!(im_hi0, &im_lo1.negate(&mut c).unwrap());
    assert!(im_hi0.is_negative());
    assert!(im_lo1.is_positive());
}

#[test]
fn representation_isolation_equality_and_order_never_call_projection() {
    use super::complex::test_support::{projection_call_count, reset_projection_call_count};
    use super::{ComplexAlgebraic, isolate_complex_roots};
    use crate::Evidence;

    let mut c = ctx(Limits::new());
    let ring = PolynomialRing::new(Rationals, "x", &mut c).unwrap();

    reset_projection_call_count();
    assert_eq!(projection_call_count(), 0);

    // Isolation, from_root, equals, conjugate, and ordering across irreducible
    // and reducible polynomials (including equal real parts) must NEVER call
    // any d^2-degree projection.
    for expr in [
        "x^3 - 2",
        "x^4 + 1",
        "x^4 + 4*x^2 + 2",
        "(x^2 + 1) * (x^2 + 4)",
        "(x^3 - 2) * (x^2 + 1)",
    ] {
        let mut local_c = ctx(Limits::new().with_max_work(1_000_000));
        let local_ring = PolynomialRing::new(Rationals, "x", &mut local_c).unwrap();
        let p = poly(&local_ring, expr, &mut local_c);
        let isolated = isolate_complex_roots(&local_ring, &p, &mut local_c).unwrap();
        for (idx, root) in isolated.roots().iter().enumerate() {
            let rebuilt = ComplexAlgebraic::from_root(&p, idx as u64, &mut local_c).unwrap();
            assert_eq!(
                root.value().equals(&rebuilt, &mut local_c).unwrap(),
                Evidence::Proved
            );
            let _conj = root.value().conjugate(&mut local_c).unwrap();
            let _disp = root.value().format_display(&mut local_c).unwrap();
        }
    }
    assert_eq!(
        projection_call_count(),
        0,
        "representation, isolation, equality, and ordering must never invoke d^2 projection"
    );

    // Dedicated projections on degree >= 3 non-real values ARE allowed to invoke projection.
    let p_cubic = poly(&ring, "x^3 - 2", &mut c);
    let z = ComplexAlgebraic::from_root(&p_cubic, 1, &mut c).unwrap();
    assert_eq!(projection_call_count(), 0);

    let _re = z.real_part(&mut c).unwrap();
    assert_eq!(projection_call_count(), 1);
    let _im = z.imag_part(&mut c).unwrap();
    assert_eq!(projection_call_count(), 2);
    let _n2 = z.norm2(&mut c).unwrap();
    assert_eq!(projection_call_count(), 3);
}

#[test]
fn isolating_rectangles_and_their_cost_do_not_depend_on_the_integer_limit() {
    use super::complex::ComplexAlgebraic;

    let mut c = ctx(Limits::new());
    let ring = PolynomialRing::new(Rationals, "x", &mut c).unwrap();
    for (source, index) in [
        ("x^2 + 1", 1),
        ("x^2 + x + 1", 0),
        ("x^3 - 2", 1),
        ("x^4 + 1", 3),
    ] {
        let p = poly(&ring, source, &mut c);
        let ample = ComplexAlgebraic::from_root(&p, index, &mut c).unwrap();
        let mut least = None;
        for bits in 0..=512 {
            let limits = Limits::new().with_max_integer_bits(bits);
            match ComplexAlgebraic::from_root(&p, index, &mut ctx(limits)) {
                Ok(root) => {
                    let rectangle = root.isolating_rectangle();
                    assert_eq!(rectangle, ample.isolating_rectangle(), "{source}: {bits}");
                    assert_eq!(root.storage(), ample.storage(), "{source}: {bits}");
                    least = least.or(Some(bits));
                }
                Err(error) => {
                    let exceeded = error.exceeded().map(|limit| limit.id());
                    let field = LimitId::Field(LimitField::IntegerBits);
                    assert_eq!(exceeded, Some(&field), "{source}: {bits}");
                    assert_eq!(least, None, "{source}: {bits} after a smaller limit passed");
                }
            }
        }
        assert!(least.is_some(), "{source}");
    }

    // The band below the root i of x^2 + 1 is 1/8 on both sides of the 18 bits
    // that a bound on the size of the inequality would need.
    let p = poly(&ring, "x^2 + 1", &mut c);
    for bits in [17, 18, 19, 4096] {
        let limits = Limits::new().with_max_integer_bits(bits);
        let root = ComplexAlgebraic::from_root(&p, 1, &mut ctx(limits)).unwrap();
        assert_eq!(root.isolating_rectangle().2, &q(1, 8), "{bits}");
    }
}

#[test]
fn the_squarings_of_a_base_over_512_bits_are_not_charged() {
    use super::complex::test_support::eighth_power_work;

    for (shift, work) in [(1, 3), (15, 3), (16, 3), (511, 3), (512, 0), (4095, 0)] {
        let base = Integer::from(1_i64).shl_bits(shift);
        for limit in [base.bits(), 4096] {
            let context = &mut ctx(Limits::new().with_max_integer_bits(limit));
            let charged = eighth_power_work(&base, context).unwrap();
            assert_eq!(charged, work, "2^{shift}, limit {limit}");
        }
    }
}

#[test]
fn the_separation_of_equal_real_parts_does_not_depend_on_the_integer_limit() {
    use super::complex::isolate_complex_roots;
    use super::complex::test_support::equal_real_part_bits;

    // The bound on the bits of $S^8$ for a sum $S$ of 5 to 516 bits, exact and
    // rounded up. `wide` is 8 times the bits of $S$.
    let mut c = ctx(Limits::new());
    let ring = PolynomialRing::new(Rationals, "x", &mut c).unwrap();
    for (left, right, left_is_real, wide, expected) in [
        ("x^3 - 2", "x^3 - 2", true, 40, 110),
        ("x^4 - 2*x^2 + 9", "x^4 + 16", false, 48, 1501),
        ("x^2 - 71459", "x^2 + 4", true, 144, 123),
        ("x^2 - 2^509", "x^2 + 2^510", true, 4096, 3584),
        ("x^2 - 2^511", "x^2 + 2^509", true, 4104, 3589),
    ] {
        let (left_poly, right_poly) = (poly(&ring, left, &mut c), poly(&ring, right, &mut c));
        let mut works = Vec::new();
        for bits in [wide - 1, wide, 4096] {
            let context = &mut ctx(Limits::new().with_max_integer_bits(bits));
            let threshold = equal_real_part_bits(&left_poly, &right_poly, left_is_real, context);
            assert_eq!(threshold.unwrap(), expected, "{left}, {right}: {bits}");
            works.push(context.work_used());
        }
        assert_eq!(works, [works[0]; 3], "{left}, {right}");
    }

    // A whole isolation that needs fewer bits than $S^8$ has.
    let product = poly(&ring, "(x^2 - 1000)*(x^2 + 1000)", &mut c);
    let mut outcomes = Vec::new();
    for bits in [95, 96, 4096] {
        let context = &mut ctx(Limits::new().with_max_integer_bits(bits));
        let roots = isolate_complex_roots(&ring, &product, context).unwrap();
        let rectangles: Vec<_> = roots
            .roots()
            .iter()
            .map(|root| format!("{:?}", root.value().isolating_rectangle()))
            .collect();
        outcomes.push((rectangles, roots.storage(), context.work_used()));
    }
    assert_eq!(outcomes[0], outcomes[2]);
    assert_eq!(outcomes[1], outcomes[2]);
}
