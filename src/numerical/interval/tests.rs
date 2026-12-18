//! Unit tests for `RealBall`, `ComplexBall`, `Precision`, `round_rational`,
//! and the rational helper functions.

use super::*;
use crate::context::CancelFlag;
use crate::number::Integer;
use crate::{ErrorKind, LimitId, Limits};

fn ctx() -> Context {
    Context::new(Limits::new(), CancelFlag::new())
}

fn q(n: i64, d: i64) -> Rational {
    Rational::new(Integer::from(n), Integer::from(d), &mut ctx()).unwrap()
}

fn ball(lo: Rational, hi: Rational, bits: u32) -> RealBall {
    RealBall::from_bounds(&lo, &hi, bits, &mut ctx()).unwrap()
}

fn expect_limit(error: &Error, field: LimitField) {
    assert_eq!(error.kind(), ErrorKind::ResourceLimit, "{error}");
    let exceeded = error.exceeded().expect("resource limit carries exceeded");
    assert_eq!(exceeded.id(), &LimitId::Field(field), "{error}");
}

#[test]
fn magnitude_is_the_unsigned_absolute_value() {
    let mut values = vec![i64::MIN, i64::MIN + 1, i64::MAX - 1, i64::MAX];
    for shift in 0..63 {
        for offset in [-1, 0, 1] {
            let power = (1i64 << shift) + offset;
            values.extend([power, -power]);
        }
    }
    for value in values {
        assert_eq!(magnitude(value), value.unsigned_abs(), "magnitude({value})");
    }
}

#[test]
fn round_rational_modes_relations_and_exactness() {
    let c = &mut ctx();
    let approx_pi = q(355, 113);
    let rounded = round_rational(&approx_pi, 32, Rounding::NearestEven, c).unwrap();
    assert_eq!(rounded.bits(), 32);
    assert_eq!(rounded.rounding(), Rounding::NearestEven);
    assert_eq!(
        compare(rounded.value(), &approx_pi, c).unwrap(),
        rounded.relation()
    );
    assert!(rounded.storage_cost(c).unwrap() == rounded.storage());
    assert!(rounded.to_string().contains("bits: 32; rounding: nearest"));

    let down = round_rational(&approx_pi, 8, Rounding::Down, c).unwrap();
    let up = round_rational(&approx_pi, 8, Rounding::Up, c).unwrap();
    assert_eq!(down.relation(), Ordering::Less);
    assert_eq!(up.relation(), Ordering::Greater);

    let zero = round_rational(&q(0, 1), 1, Rounding::NearestEven, c).unwrap();
    assert_eq!(zero.value(), &q(0, 1));
    assert_eq!(zero.relation(), Ordering::Equal);

    let half_tie = round_rational(&q(3, 2), 1, Rounding::NearestEven, c).unwrap();
    assert_eq!(half_tie.value(), &q(2, 1));
    assert_eq!(half_tie.relation(), Ordering::Greater);

    let neg_down = round_rational(&q(-3, 2), 1, Rounding::Down, c).unwrap();
    let neg_up = round_rational(&q(-3, 2), 1, Rounding::Up, c).unwrap();
    let neg_tz = round_rational(&q(-3, 2), 1, Rounding::TowardZero, c).unwrap();
    let neg_az = round_rational(&q(-3, 2), 1, Rounding::AwayFromZero, c).unwrap();
    assert_eq!(neg_down.value(), &q(-2, 1));
    assert_eq!(neg_up.value(), &q(-1, 1));
    assert_eq!(neg_tz.value(), &q(-1, 1));
    assert_eq!(neg_az.value(), &q(-2, 1));
}

#[test]
fn real_ball_operations_preserve_enclosure_and_properties() {
    let c = &mut ctx();
    let a = ball(q(1, 3), q(1, 2), 32);
    let b = ball(q(-2, 1), q(3, 1), 32);
    assert!(!a.is_singleton());
    assert!(!a.contains_zero());
    assert!(b.contains_zero());
    assert!(a.contains(&q(1, 3), c).unwrap());
    assert!(a.contains(&q(1, 2), c).unwrap());
    assert!(a.contains(&q(5, 12), c).unwrap());
    assert!(!a.contains(&q(0, 1), c).unwrap());
    assert!(!a.contains(&q(1, 1), c).unwrap());

    let w = a.width(c).unwrap();
    let m = a.midpoint(c).unwrap();
    let r = a.radius(c).unwrap();
    assert_eq!(r.add(&r, c).unwrap(), w);
    assert_eq!(m.subtract(&r, c).unwrap(), *a.lower());
    assert_eq!(m.add(&r, c).unwrap(), *a.upper());

    let neg = a.negate(c).unwrap();
    assert!(neg.contains(&q(-1, 3), c).unwrap());
    assert!(neg.contains(&q(-1, 2), c).unwrap());

    let sum = a.add(&b, 32, c).unwrap();
    assert!(sum.contains(&q(-5, 3), c).unwrap());
    assert!(sum.contains(&q(7, 2), c).unwrap());

    let diff = a.subtract(&b, 32, c).unwrap();
    assert!(diff.contains(&q(-8, 3), c).unwrap());
    assert!(diff.contains(&q(5, 2), c).unwrap());

    let prod = a.multiply(&b, 32, c).unwrap();
    assert!(prod.contains(&q(-1, 1), c).unwrap());
    assert!(prod.contains(&q(3, 2), c).unwrap());

    let sq = b.square(32, c).unwrap();
    assert_eq!(sq.lower(), &q(0, 1));
    assert!(sq.contains(&q(9, 1), c).unwrap());

    let abs_b = b.abs(32, c).unwrap();
    assert_eq!(abs_b.lower(), &q(0, 1));
    assert!(abs_b.contains(&q(3, 1), c).unwrap());

    let h = a.hull(&b, 32, c).unwrap();
    assert!(h.contains(&q(-2, 1), c).unwrap());
    assert!(h.contains(&q(3, 1), c).unwrap());

    let rounded = a.round(8, c).unwrap();
    assert_eq!(rounded.bits(), 8);
    assert!(rounded.contains(a.lower(), c).unwrap());
    assert!(rounded.contains(a.upper(), c).unwrap());

    let reversed = RealBall::from_bounds(&q(2, 1), &q(1, 1), 32, c).unwrap_err();
    assert_eq!(
        reversed.kind(),
        ErrorKind::Fault(FaultKind::InvalidInterval)
    );
    assert_eq!(a.storage_cost(c).unwrap(), a.storage());
    assert!(a.to_string().starts_with('['));
}

#[test]
fn real_ball_reciprocal_divide_and_pow_separate_point_zero_from_straddling_zero() {
    let c = &mut ctx();
    let zero_point = ball(q(0, 1), q(0, 1), 32);
    let straddling = ball(q(-1, 2), q(1, 2), 32);
    let half_open = ball(q(0, 1), q(1, 2), 32);
    let positive = ball(q(1, 1), q(2, 1), 32);
    let three_four = ball(q(3, 1), q(4, 1), 32);

    // Point zero returns DivisionByZero at zero work.
    let zero_ctx = &mut ctx();
    let err = zero_point.reciprocal(32, zero_ctx).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));
    assert_eq!(zero_ctx.work_used(), 0);

    let zero_ctx = &mut ctx();
    let err = positive.divide(&zero_point, 32, zero_ctx).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));
    assert_eq!(zero_ctx.work_used(), 0);

    let zero_ctx = &mut ctx();
    let err = zero_point.pow(-2, 32, zero_ctx).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));
    assert_eq!(zero_ctx.work_used(), 0);

    // Zero to the zero power is 1.
    let z0 = zero_point.pow(0, 32, c).unwrap().into_value().unwrap();
    assert_eq!(z0.lower(), &q(1, 1));
    assert_eq!(z0.upper(), &q(1, 1));

    // Non-point enclosures containing zero return Settled::State(MathState::Undecided).
    for divisor in [&straddling, &half_open] {
        assert_eq!(
            divisor.reciprocal(32, c).unwrap(),
            Settled::State(MathState::Undecided)
        );
        assert_eq!(
            positive.divide(divisor, 32, c).unwrap(),
            Settled::State(MathState::Undecided)
        );
        assert_eq!(
            divisor.pow(-3, 32, c).unwrap(),
            Settled::State(MathState::Undecided)
        );
    }

    // Nonzero intervals succeed with Settled::Value containing exact images.
    let quot = positive
        .divide(&three_four, 32, c)
        .unwrap()
        .into_value()
        .unwrap();
    assert!(quot.contains(&q(1, 4), c).unwrap());
    assert!(quot.contains(&q(2, 3), c).unwrap());

    let inv_sq = positive.pow(-2, 32, c).unwrap().into_value().unwrap();
    assert!(inv_sq.contains(&q(1, 4), c).unwrap());
    assert!(inv_sq.contains(&q(1, 1), c).unwrap());

    let cube = positive.pow(3, 32, c).unwrap().into_value().unwrap();
    assert!(cube.contains(&q(1, 1), c).unwrap());
    assert!(cube.contains(&q(8, 1), c).unwrap());
}

#[test]
fn complex_ball_operations_and_zero_divisor_states() {
    let c = &mut ctx();
    let r1 = ball(q(1, 1), q(2, 1), 32);
    let r2 = ball(q(1, 1), q(2, 1), 32);
    let z = ComplexBall::new(&r1, &r2, c).unwrap();
    assert!(!z.is_real());
    assert!(!z.contains_zero());
    assert!(!z.is_singleton());
    assert_eq!(z.storage_cost(c).unwrap(), z.storage());
    assert!(z.to_string().contains("real:"));

    let zero_c = ComplexBall::from_rational(&q(0, 1), 32, c).unwrap();
    assert!(zero_c.is_real());
    assert!(zero_c.is_singleton());
    assert!(zero_c.contains_zero());

    // Point zero -> DivisionByZero at zero work.
    let zero_ctx = &mut ctx();
    assert_eq!(
        zero_c.reciprocal(32, zero_ctx).unwrap_err().kind(),
        ErrorKind::Fault(FaultKind::DivisionByZero)
    );
    assert_eq!(zero_ctx.work_used(), 0);

    let zero_ctx = &mut ctx();
    assert_eq!(
        z.divide(&zero_c, 32, zero_ctx).unwrap_err().kind(),
        ErrorKind::Fault(FaultKind::DivisionByZero)
    );
    assert_eq!(zero_ctx.work_used(), 0);

    let zero_ctx = &mut ctx();
    assert_eq!(
        zero_c.pow(-1, 32, zero_ctx).unwrap_err().kind(),
        ErrorKind::Fault(FaultKind::DivisionByZero)
    );
    assert_eq!(zero_ctx.work_used(), 0);

    // Non-point enclosure containing zero -> Undecided.
    let straddle_r = ball(q(-1, 1), q(1, 1), 32);
    let straddle_c = ComplexBall::new(&straddle_r, &straddle_r, c).unwrap();
    assert_eq!(
        straddle_c.reciprocal(32, c).unwrap(),
        Settled::State(MathState::Undecided)
    );
    assert_eq!(
        z.divide(&straddle_c, 32, c).unwrap(),
        Settled::State(MathState::Undecided)
    );
    assert_eq!(
        straddle_c.pow(-2, 32, c).unwrap(),
        Settled::State(MathState::Undecided)
    );

    // Real part straddles zero, imaginary part bounded away from zero -> Value.
    let away = ComplexBall::new(&straddle_r, &r1, c).unwrap();
    assert!(!away.contains_zero());
    let inv_away = away.reciprocal(32, c).unwrap().into_value().unwrap();
    assert!(inv_away.imaginary().upper().is_negative());

    // Exact arithmetic on point complex numbers: (1 + i)^2 = 2i, 1/(1+i) = 1/2 - i/2.
    let one = ball(q(1, 1), q(1, 1), 32);
    let one_plus_i = ComplexBall::new(&one, &one, c).unwrap();
    let sq = one_plus_i.pow(2, 32, c).unwrap().into_value().unwrap();
    assert!(sq.real().contains(&q(0, 1), c).unwrap());
    assert!(sq.imaginary().contains(&q(2, 1), c).unwrap());
    let inv = one_plus_i.reciprocal(32, c).unwrap().into_value().unwrap();
    assert!(inv.real().contains(&q(1, 2), c).unwrap());
    assert!(inv.imaginary().contains(&q(-1, 2), c).unwrap());

    // Conjugate, negate, add, subtract, multiply, hull, round, real pow shortcut.
    let conj = one_plus_i.conjugate(c).unwrap();
    assert_eq!(conj.imaginary().lower(), &q(-1, 1));
    let neg = one_plus_i.negate(c).unwrap();
    assert_eq!(neg.real().lower(), &q(-1, 1));
    let sum = one_plus_i.add(&conj, 32, c).unwrap();
    assert!(sum.is_real());
    assert!(sum.real().contains(&q(2, 1), c).unwrap());
    let diff = one_plus_i.subtract(&conj, 32, c).unwrap();
    assert!(diff.real().contains(&q(0, 1), c).unwrap());
    assert!(diff.imaginary().contains(&q(2, 1), c).unwrap());
    let prod = one_plus_i.multiply(&conj, 32, c).unwrap();
    assert!(prod.real().contains(&q(2, 1), c).unwrap());
    assert!(prod.imaginary().contains(&q(0, 1), c).unwrap());
    let h = one_plus_i.hull(&conj, 32, c).unwrap();
    assert!(h.imaginary().contains(&q(0, 1), c).unwrap());
    let rnd = z.round(8, c).unwrap();
    assert_eq!(rnd.real().bits(), 8);
    assert_eq!(rnd.imaginary().bits(), 8);
    let real_c = ComplexBall::from_real(&r1, c).unwrap();
    let real_cube = real_c.pow(3, 32, c).unwrap().into_value().unwrap();
    assert!(real_cube.is_real());
    assert!(real_cube.real().contains(&q(8, 1), c).unwrap());
}

#[test]
fn illegal_bits_and_domain_arguments_fail_at_zero_work() {
    let a = ball(q(1, 1), q(2, 1), 32);
    let b = ball(q(3, 1), q(4, 1), 32);
    let za = ComplexBall::new(&a, &b, &mut ctx()).unwrap();
    let zb = ComplexBall::new(&b, &a, &mut ctx()).unwrap();
    let prec = Precision::new(32, Rounding::NearestEven, &mut ctx()).unwrap();

    // bits == 0 rejected at zero work everywhere.
    let zero_work_checks: Vec<Result<()>> = vec![
        {
            let c = &mut ctx();
            let err = round_rational(&q(1, 2), 0, Rounding::NearestEven, c).unwrap_err();
            assert_eq!(c.work_used(), 0);
            Err(err)
        },
        {
            let c = &mut ctx();
            let err = Precision::new(0, Rounding::NearestEven, c).unwrap_err();
            assert_eq!(c.work_used(), 0);
            Err(err)
        },
        {
            let c = &mut ctx();
            let err = RealBall::from_bounds(&q(1, 1), &q(2, 1), 0, c).unwrap_err();
            assert_eq!(c.work_used(), 0);
            Err(err)
        },
        {
            let c = &mut ctx();
            let err = a.add(&b, 0, c).unwrap_err();
            assert_eq!(c.work_used(), 0);
            Err(err)
        },
        {
            let c = &mut ctx();
            let err = a.reciprocal(0, c).unwrap_err();
            assert_eq!(c.work_used(), 0);
            Err(err)
        },
        {
            let c = &mut ctx();
            let err = a.pow(5, 0, c).unwrap_err();
            assert_eq!(c.work_used(), 0);
            Err(err)
        },
        {
            let c = &mut ctx();
            let err = za.multiply(&zb, 0, c).unwrap_err();
            assert_eq!(c.work_used(), 0);
            Err(err)
        },
        {
            let c = &mut ctx();
            let err = za.reciprocal(0, c).unwrap_err();
            assert_eq!(c.work_used(), 0);
            Err(err)
        },
        {
            let c = &mut ctx();
            let err = za.pow(5, 0, c).unwrap_err();
            assert_eq!(c.work_used(), 0);
            Err(err)
        },
    ];
    for check in zero_work_checks {
        assert_eq!(
            check.unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain)
        );
    }

    // Invalid tolerances and guard bits rejected at zero work.
    let c = &mut ctx();
    let err = prec.with_tolerances(&q(-1, 1), &q(1, 1), c).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
    assert_eq!(c.work_used(), 0);

    let c = &mut ctx();
    let err = prec.with_tolerances(&q(0, 1), &q(0, 1), c).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
    assert_eq!(c.work_used(), 0);

    let c = &mut ctx();
    let err = prec.with_guard_bits(64, 32, c).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
    assert_eq!(c.work_used(), 0);

    // Oversized rationals rejected at zero work in round_rational and round.
    let wide = Rational::power_of_two_unchecked(true, 100);
    let low_bits = &mut Context::new(Limits::new().with_max_integer_bits(64), CancelFlag::new());
    let err = round_rational(&wide, 32, Rounding::NearestEven, low_bits).unwrap_err();
    expect_limit(&err, LimitField::IntegerBits);
    assert_eq!(low_bits.work_used(), 0);

    let err = round(&wide, 32, Rounding::NearestEven, low_bits).unwrap_err();
    expect_limit(&err, LimitField::IntegerBits);
    assert_eq!(low_bits.work_used(), 0);
}

#[test]
fn precision_accepts_5000_iterations_verbatim_and_bounds_working_bits() {
    let c = &mut ctx();
    let prec = Precision::new(32, Rounding::NearestEven, c).unwrap();
    assert_eq!(prec.bits(), 32);
    assert_eq!(prec.rounding(), Rounding::NearestEven);
    assert_eq!(prec.initial_guard_bits(), 16);
    assert_eq!(prec.max_guard_bits(), 256);
    assert_eq!(prec.max_iterations(), 4_096);
    assert!(prec.to_string().contains("bits: 32; rounding: nearest"));

    // 5,000 and 10,000 are accepted verbatim without clamping to 4,096 or
    // coupling to max_nodes, even with a small max_nodes limit and retained
    // reservations.
    let high_iter = prec.with_max_iterations(5_000, c).unwrap();
    assert_eq!(high_iter.max_iterations(), 5_000);
    let very_high = prec.with_max_iterations(10_000, c).unwrap();
    assert_eq!(very_high.max_iterations(), 10_000);

    let low_nodes = &mut Context::new(Limits::new().with_max_nodes(100), CancelFlag::new());
    let held = low_nodes.reserve(Storage::new(90, 0)).unwrap();
    let default_under_low_nodes = Precision::new(32, Rounding::NearestEven, low_nodes).unwrap();
    assert_eq!(default_under_low_nodes.max_iterations(), 4_096);
    let iter_5000 = prec.with_max_iterations(5_000, low_nodes).unwrap();
    assert_eq!(iter_5000.max_iterations(), 5_000);
    let iter_10000 = prec.with_max_iterations(10_000, low_nodes).unwrap();
    assert_eq!(iter_10000.max_iterations(), 10_000);
    low_nodes.release(held);

    // Only Precision's own 3-node storage is checked against max_nodes.
    let tiny_nodes = &mut Context::new(Limits::new().with_max_nodes(2), CancelFlag::new());
    let err = prec.storage_cost(tiny_nodes).unwrap_err();
    expect_limit(&err, LimitField::Nodes);

    // Working precision exceeding max_integer_bits reports LimitField::IntegerBits.
    let low_bits = &mut Context::new(Limits::new().with_max_integer_bits(64), CancelFlag::new());
    let err = Precision::new(65, Rounding::NearestEven, low_bits).unwrap_err();
    expect_limit(&err, LimitField::IntegerBits);
    assert_eq!(low_bits.work_used(), 0);

    let err = prec.with_guard_bits(16, 40, low_bits).unwrap_err();
    expect_limit(&err, LimitField::IntegerBits);
    assert_eq!(low_bits.work_used(), 0);

    // u32 overflow in bits + max_guard_bits reports LimitField::IntegerBits.
    let huge_bits = &mut Context::new(
        Limits::new().with_max_integer_bits(u64::MAX),
        CancelFlag::new(),
    );
    let err = prec.with_guard_bits(0, u32::MAX, huge_bits).unwrap_err();
    expect_limit(&err, LimitField::IntegerBits);
    assert_eq!(err.exceeded().unwrap().allowed(), u64::from(u32::MAX));

    // Tolerances and guard bits update cleanly within limits.
    let custom_tol = prec.with_tolerances(&q(1, 100), &q(0, 1), c).unwrap();
    assert_eq!(custom_tol.absolute_tolerance(), &q(1, 100));
    assert_eq!(custom_tol.relative_tolerance(), &q(0, 1));
    let custom_guard = prec.with_guard_bits(8, 128, c).unwrap();
    assert_eq!(custom_guard.initial_guard_bits(), 8);
    assert_eq!(custom_guard.max_guard_bits(), 128);
}

#[test]
fn resource_limits_and_storage_boundaries_report_structured_fields() {
    let a = ball(q(1, 1), q(2, 1), 32);
    let za = ComplexBall::new(&a, &a, &mut ctx()).unwrap();

    // Exponent limit on RealBall::pow and ComplexBall::pow (including i64::MIN).
    let low_exp = &mut Context::new(Limits::new().with_max_exponent(10), CancelFlag::new());
    for exp in [11_i64, -11, i64::MAX, i64::MIN] {
        let err = a.pow(exp, 32, low_exp).unwrap_err();
        expect_limit(&err, LimitField::Exponent);
        let err = za.pow(exp, 32, low_exp).unwrap_err();
        expect_limit(&err, LimitField::Exponent);
    }
    assert_eq!(low_exp.work_used(), 0);

    // Storage limit checks account for retained reservations.
    let cost = a.storage();
    let tight = &mut Context::new(
        Limits::new()
            .with_max_nodes(cost.nodes)
            .with_max_storage_bytes(cost.bytes),
        CancelFlag::new(),
    );
    assert_eq!(a.storage_cost(tight).unwrap(), cost);
    let held = tight.reserve(Storage::new(1, 0)).unwrap();
    let err = a.storage_cost(tight).unwrap_err();
    expect_limit(&err, LimitField::Nodes);
    assert_eq!(err.exceeded().unwrap().scope(), Some(LimitScope::Value));
    tight.release(held);

    let held = tight.reserve(Storage::new(0, 1)).unwrap();
    let err = a.storage_cost(tight).unwrap_err();
    expect_limit(&err, LimitField::StorageBytes);
    assert_eq!(err.exceeded().unwrap().scope(), Some(LimitScope::Value));
    tight.release(held);

    // Cancellation stops operations immediately.
    let flag = CancelFlag::new();
    flag.cancel();
    let cancelled = &mut Context::new(Limits::new(), flag);
    assert_eq!(
        a.multiply(&a, 32, cancelled).unwrap_err().kind(),
        ErrorKind::Cancelled
    );
}
