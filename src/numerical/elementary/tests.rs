//! Unit tests for the elementary kernels: series enclosures against literature
//! brackets, lower-endpoint evaluation precedence, the four named zero-work
//! validation negative tests, all six undecided state sites, verbatim
//! iteration bounds, and coverage of retired migration tests.

use super::*;
use crate::context::CancelFlag;
use crate::{ErrorKind, LimitId, Limits};

/// The working precisions of the series tests.
const PRECISIONS: [u32; 4] = [8, 24, 53, 100];

fn context() -> Context {
    Context::new(Limits::new().with_max_work(50_000_000), CancelFlag::new())
}

fn q(numerator: i64, denominator: i64) -> Rational {
    Rational::new(
        Integer::from(numerator),
        Integer::from(denominator),
        &mut context(),
    )
    .unwrap()
}

fn ball(lower: Rational, upper: Rational, bits: u32) -> RealBall {
    RealBall::from_bounds(&lower, &upper, bits, &mut context()).unwrap()
}

fn cball(re: (i64, i64), im: (i64, i64), bits: u32) -> ComplexBall {
    let c = &mut context();
    let r = RealBall::from_bounds(&q(re.0, 1), &q(re.1, 1), bits, c).unwrap();
    let i = RealBall::from_bounds(&q(im.0, 1), &q(im.1, 1), bits, c).unwrap();
    ComplexBall::new(&r, &i, c).unwrap()
}

/// The decimal fraction `whole.digits` with 40 fractional digits.
fn decimal(whole: i64, digits: &str) -> Rational {
    assert_eq!(digits.len(), 40);
    let text = format!("{whole}.{digits}");
    Rational::parse_decimal(&text, &mut context()).unwrap()
}

/// The decimal bracket `[whole.digits, whole.digits + 10^-40]`.
fn bracket(whole: i64, digits: &str) -> (Rational, Rational) {
    let c = &mut context();
    let lower = decimal(whole, digits);
    let step = Rational::parse_decimal("0.0000000000000000000000000000000000000001", c).unwrap();
    let upper = lower.add(&step, c).unwrap();
    (lower, upper)
}

/// Whether `ball` contains the whole bracket `[lower, upper]`.
fn contains(ball: &RealBall, (lower, upper): &(Rational, Rational)) -> bool {
    let c = &mut context();
    !matches!(compare(ball.lower(), lower, c).unwrap(), Ordering::Greater)
        && !matches!(compare(upper, ball.upper(), c).unwrap(), Ordering::Greater)
}

/// The stop threshold `2^(-bits-4)`.
fn threshold(bits: u32) -> Rational {
    Rational::power_of_two_unchecked(false, (bits as usize) + 4)
}

fn expect_limit(error: &Error, field: LimitField) {
    assert_eq!(error.kind(), ErrorKind::ResourceLimit, "{error}");
    let exceeded = error.exceeded().expect("resource limit carries exceeded");
    assert_eq!(exceeded.id(), &LimitId::Field(field), "{error}");
}

/// The Taylor series at the reduced argument 1/2, with its nonnegative
/// remainder, encloses `exp(1/2) = 1.64872127070012814684865078781416357165377...`;
/// its tail bound is at most the threshold, and the partial sum alone lies
/// below the value.
#[test]
fn exponential_series_encloses_the_square_root_of_e() {
    let value = bracket(1, "6487212707001281468486507878141635716537");
    for bits in PRECISIONS {
        let c = &mut context();
        let x = point(&q(1, 2), bits, c).unwrap();
        let term = int(1, bits, c).unwrap();
        let initial = term.clone();
        let PartialSum { sum, tail } =
            sum_series(&mut ExpSeries { x, term }, initial, bits, 4_096, c).unwrap();
        assert!(
            !matches!(
                compare(&tail, &threshold(bits), c).unwrap(),
                Ordering::Greater
            ),
            "{bits}"
        );
        assert_eq!(
            compare(sum.lower(), &value.0, c).unwrap(),
            Ordering::Less,
            "{bits}"
        );
        let result = enclose(&sum, &tail, Remainder::Nonnegative, bits, c).unwrap();
        assert!(contains(&result, &value), "{bits}: {result:?}");
    }
}

/// The series at `z = 1/3`, doubled, with its nonnegative remainder, encloses
/// `log 2 = 0.69314718055994530941723212145817656807550...`.
#[test]
fn logarithm_series_encloses_log_two() {
    let value = bracket(0, "6931471805599453094172321214581765680755");
    for bits in PRECISIONS {
        let c = &mut context();
        let z = point(&q(1, 3), bits, c).unwrap();
        let square = z.square(bits, c).unwrap();
        let initial = int(0, bits, c).unwrap();
        let PartialSum { sum, tail } =
            sum_series(&mut LogSeries { square, term: z }, initial, bits, 4_096, c).unwrap();
        assert!(
            !matches!(
                compare(&tail, &threshold(bits), c).unwrap(),
                Ordering::Greater
            ),
            "{bits}"
        );
        let doubled = sum.multiply(&int(2, bits, c).unwrap(), bits, c).unwrap();
        let result = enclose(&doubled, &tail, Remainder::Nonnegative, bits, c).unwrap();
        assert!(contains(&result, &value), "{bits}: {result:?}");
    }
}

/// The alternating series with its symmetric remainder encloses
/// `atan(1/5) = 0.19739555984988075837004976519479029344758...` and
/// `atan(1/2) = 0.46364760900080611621425623146121440202853...`.
#[test]
fn arctangent_series_encloses_literature_values() {
    for (x, value) in [
        (
            q(1, 5),
            bracket(0, "1973955598498807583700497651947902934475"),
        ),
        (
            q(1, 2),
            bracket(0, "4636476090008061162142562314612144020285"),
        ),
    ] {
        for bits in PRECISIONS {
            let c = &mut context();
            let x = point(&x, bits, c).unwrap();
            let square = x.square(bits, c).unwrap();
            let initial = int(0, bits, c).unwrap();
            let PartialSum { sum, tail } =
                sum_series(&mut AtanSeries { square, term: x }, initial, bits, 4_096, c).unwrap();
            assert!(
                !matches!(
                    compare(&tail, &threshold(bits), c).unwrap(),
                    Ordering::Greater
                ),
                "{bits}"
            );
            let result = enclose(&sum, &tail, Remainder::Symmetric, bits, c).unwrap();
            assert!(contains(&result, &value), "{bits}: {result:?}");
        }
    }
}

/// The exponential checks and evaluates its lower endpoint first. A lower
/// endpoint above the magnitude bound is the `IntegerBits` resource error even
/// with the bound 0; a lower endpoint that reaches the cap settles to
/// `IterationLimit` whatever the upper one; after a complete lower endpoint,
/// the upper one is checked.
#[test]
fn exponential_checks_the_lower_endpoint_first() {
    let c = &mut context();
    let limit = c.limits().max_integer_bits as i64;
    let interval = |lower: i64, upper: i64, ctx: &mut Context| {
        RealBall::from_bounds(&q(lower, 1), &q(upper, 1), 64, ctx).unwrap()
    };
    let magnitude_error = |result: Result<Settled<RealBall>>| {
        let error = result.unwrap_err();
        expect_limit(&error, LimitField::IntegerBits);
    };
    for maximum in [0, 100] {
        magnitude_error(interval(limit + 1, limit + 2, c).enclose_exp(64, maximum, c));
        magnitude_error(interval(-limit - 1, 0, c).enclose_exp(64, maximum, c));
        magnitude_error(interval(0, limit + 1, c).enclose_exp(64, maximum, c));
    }
    assert_eq!(
        interval(1, limit + 1, c).enclose_exp(64, 0, c).unwrap(),
        Settled::State(MathState::IterationLimit)
    );
    magnitude_error(interval(1, limit + 1, c).enclose_exp(64, 100, c));
}

/// Named zero-work negative test for `RealBall::enclose_asin`: invalid `bits`
/// (`0` or above `max_integer_bits`) and intervals wholly outside `[-1, 1]`
/// fail before charging any work.
#[test]
fn asin_invalid_bits_and_domain_fail_at_zero_work() {
    let valid = ball(q(0, 1), q(1, 2), 32);
    let above = ball(q(2, 1), q(3, 1), 32);
    let below = ball(q(-3, 1), q(-2, 1), 32);

    let c = &mut context();
    let err = valid.enclose_asin(0, 64, c).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
    assert_eq!(c.work_used(), 0);

    let low = &mut Context::new(Limits::new().with_max_integer_bits(32), CancelFlag::new());
    let err = valid.enclose_asin(33, 64, low).unwrap_err();
    expect_limit(&err, LimitField::IntegerBits);
    assert_eq!(low.work_used(), 0);

    for outside_ball in [&above, &below] {
        for maximum in [0, 64] {
            let c = &mut context();
            let err = outside_ball.enclose_asin(32, maximum, c).unwrap_err();
            assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
            assert_eq!(c.work_used(), 0);
        }
    }
}

/// Named zero-work negative test for `RealBall::enclose_acos`: invalid `bits`
/// and intervals wholly outside `[-1, 1]` fail at zero work before computing
/// `pi`, even when `maximum == 0`.
#[test]
fn acos_invalid_bits_and_domain_fail_at_zero_work() {
    let valid = ball(q(0, 1), q(1, 2), 32);
    let above = ball(q(2, 1), q(3, 1), 32);
    let below = ball(q(-3, 1), q(-2, 1), 32);

    let c = &mut context();
    let err = valid.enclose_acos(0, 0, c).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
    assert_eq!(c.work_used(), 0);

    let low = &mut Context::new(Limits::new().with_max_integer_bits(32), CancelFlag::new());
    let err = valid.enclose_acos(33, 0, low).unwrap_err();
    expect_limit(&err, LimitField::IntegerBits);
    assert_eq!(low.work_used(), 0);

    for outside_ball in [&above, &below] {
        for maximum in [0, 64] {
            let c = &mut context();
            let err = outside_ball.enclose_acos(32, maximum, c).unwrap_err();
            assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
            assert_eq!(c.work_used(), 0);
        }
    }
}

/// Named zero-work negative test for `RealBall::{enclose_sin, enclose_cos,
/// enclose_tan}`: invalid `bits` fails at zero work before computing `2*pi`,
/// and wide intervals take the `[-1, 1]` shortcut before computing `2*pi`.
#[test]
fn trig_invalid_bits_fail_at_zero_work_and_wide_interval_skips_pi() {
    let unit = ball(q(1, 1), q(1, 1), 32);
    let zero = ball(q(0, 1), q(0, 1), 32);

    for input in [&unit, &zero] {
        let c = &mut context();
        assert_eq!(
            input.enclose_sin(0, 64, c).unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain)
        );
        assert_eq!(c.work_used(), 0);

        let c = &mut context();
        assert_eq!(
            input.enclose_cos(0, 64, c).unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain)
        );
        assert_eq!(c.work_used(), 0);

        let c = &mut context();
        assert_eq!(
            input.enclose_tan(0, 64, c).unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain)
        );
        assert_eq!(c.work_used(), 0);

        let low = &mut Context::new(Limits::new().with_max_integer_bits(32), CancelFlag::new());
        expect_limit(
            &input.enclose_sin(33, 64, low).unwrap_err(),
            LimitField::IntegerBits,
        );
        assert_eq!(low.work_used(), 0);
        expect_limit(
            &input.enclose_cos(33, 64, low).unwrap_err(),
            LimitField::IntegerBits,
        );
        assert_eq!(low.work_used(), 0);
        expect_limit(
            &input.enclose_tan(33, 64, low).unwrap_err(),
            LimitField::IntegerBits,
        );
        assert_eq!(low.work_used(), 0);
    }

    // Wide intervals skip 2*pi completely, so even maximum == 0 returns [-1, 1].
    let wide = ball(q(0, 1), q(100, 1), 32);
    let c = &mut context();
    let s = wide.enclose_sin(32, 0, c).unwrap().into_value().unwrap();
    assert_eq!((s.lower(), s.upper()), (&q(-1, 1), &q(1, 1)));
    let co = wide.enclose_cos(32, 0, c).unwrap().into_value().unwrap();
    assert_eq!((co.lower(), co.upper()), (&q(-1, 1), &q(1, 1)));
}

/// Named zero-work negative test for `ComplexBall` elementary kernels: invalid
/// `bits`, zero argument/logarithm, invalid root degree, and out-of-range
/// integer exponents fail at zero work before computing modulus or `pi`.
#[test]
fn complex_kernels_invalid_bits_and_domain_fail_at_zero_work() {
    let z = cball((1, 2), (1, 2), 32);
    let zero = cball((0, 0), (0, 0), 32);
    let neg_one = cball((-1, -1), (0, 0), 32);

    // bits == 0 rejected at zero work on every complex elementary kernel.
    type ComplexKernelOp = fn(&ComplexBall, u32, &mut Context) -> Result<()>;
    let ops: [ComplexKernelOp; 9] = [
        |v, b, ctx| v.enclose_exp(b, 64, ctx).map(|_| ()),
        |v, b, ctx| v.abs(b, ctx).map(|_| ()),
        |v, b, ctx| v.argument(b, 64, ctx).map(|_| ()),
        |v, b, ctx| v.enclose_log(b, 64, ctx).map(|_| ()),
        |v, b, ctx| v.root(2, b, 64, ctx).map(|_| ()),
        |v, b, ctx| v.enclose_sin(b, 64, ctx).map(|_| ()),
        |v, b, ctx| v.enclose_cos(b, 64, ctx).map(|_| ()),
        |v, b, ctx| v.enclose_tan(b, 64, ctx).map(|_| ()),
        |v, b, ctx| v.power(v, b, 64, ctx).map(|_| ()),
    ];
    for run in ops {
        let c = &mut context();
        let err = run(&z, 0, c).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
        assert_eq!(c.work_used(), 0);
    }

    // bits > max_integer_bits rejected at zero work on every complex kernel.
    for run in ops {
        let low = &mut Context::new(Limits::new().with_max_integer_bits(32), CancelFlag::new());
        expect_limit(&run(&z, 33, low).unwrap_err(), LimitField::IntegerBits);
        assert_eq!(low.work_used(), 0);
    }

    // Domain errors on argument(0), log(0), root(0), root(degree > max_exponent),
    // and power(0, -1) fail at zero work before modulus or pi.
    let c = &mut context();
    assert_eq!(
        zero.argument(32, 0, c).unwrap_err().kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );
    assert_eq!(c.work_used(), 0);

    let c = &mut context();
    assert_eq!(
        zero.enclose_log(32, 0, c).unwrap_err().kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );
    assert_eq!(c.work_used(), 0);

    let c = &mut context();
    assert_eq!(
        z.root(0, 32, 64, c).unwrap_err().kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );
    assert_eq!(c.work_used(), 0);

    let low_exp = &mut Context::new(Limits::new().with_max_exponent(4), CancelFlag::new());
    expect_limit(
        &z.root(5, 32, 64, low_exp).unwrap_err(),
        LimitField::Exponent,
    );
    assert_eq!(low_exp.work_used(), 0);

    let c = &mut context();
    assert_eq!(
        zero.power(&neg_one, 32, 64, c).unwrap_err().kind(),
        ErrorKind::Fault(FaultKind::DivisionByZero)
    );
    assert_eq!(c.work_used(), 0);

    let big_exp = cball((5, 5), (0, 0), 32);
    let low_exp = &mut Context::new(Limits::new().with_max_exponent(4), CancelFlag::new());
    expect_limit(
        &z.power(&big_exp, 32, 64, low_exp).unwrap_err(),
        LimitField::Exponent,
    );
    assert_eq!(low_exp.work_used(), 0);
}

/// Direct unit test of `TrigSeries` on `sum_series` against 40-digit decimal
/// brackets for `sin(1)` and `cos(1)` across all four precisions.
#[test]
fn trig_series_encloses_sine_and_cosine_literature_values() {
    let sin_one = bracket(0, "8414709848078965066525023216302989996225");
    let cos_one = bracket(0, "5403023058681397174009366074429766037323");
    for bits in PRECISIONS {
        for (cosine, expected) in [(false, &sin_one), (true, &cos_one)] {
            let c = &mut context();
            let x = int(1, bits, c).unwrap();
            let square = x.square(bits, c).unwrap();
            let max_square = square.clone();
            let term = x.clone();
            let bound_term = x.clone();
            let initial = term.clone();
            let PartialSum { sum, tail } = sum_series(
                &mut TrigSeries {
                    cosine,
                    square,
                    max_square,
                    term,
                    bound_term,
                },
                initial,
                bits,
                4_096,
                c,
            )
            .unwrap();
            assert!(
                !matches!(
                    compare(&tail, &threshold(bits), c).unwrap(),
                    Ordering::Greater
                ),
                "{bits}"
            );
            let result = enclose(&sum, &tail, Remainder::Symmetric, bits, c).unwrap();
            assert!(
                contains(&result, expected),
                "cosine={cosine} bits={bits}: {result:?}"
            );
        }
    }
}

/// Verifies all six converted undecided sites return
/// `Ok(Settled::State(MathState::Undecided))` rather than an error.
#[test]
fn all_six_undecided_sites_settle_to_math_state_undecided() {
    let c = &mut context();
    // 1. RealBall::root straddling zero
    assert_eq!(
        ball(q(-1, 1), q(1, 1), 32).root(2, 32, c).unwrap(),
        Settled::State(MathState::Undecided)
    );
    // 2. RealBall::log_run containing nonpositive and positive values
    assert_eq!(
        ball(q(-1, 1), q(1, 1), 32).enclose_log(32, 64, c).unwrap(),
        Settled::State(MathState::Undecided)
    );
    // 3. RealBall::asin_run (and acos_run) crossing [-1, 1] boundary
    assert_eq!(
        ball(q(1, 2), q(2, 1), 32).enclose_asin(32, 64, c).unwrap(),
        Settled::State(MathState::Undecided)
    );
    assert_eq!(
        ball(q(1, 2), q(2, 1), 32).enclose_acos(32, 0, c).unwrap(),
        Settled::State(MathState::Undecided)
    );
    // 4 & 5. ComplexBall::argument (and enclose_log) containing zero
    let straddle = cball((-1, 1), (-1, 1), 32);
    assert_eq!(
        straddle.argument(32, 64, c).unwrap(),
        Settled::State(MathState::Undecided)
    );
    assert_eq!(
        straddle.enclose_log(32, 0, c).unwrap(),
        Settled::State(MathState::Undecided)
    );
    // 6. ComplexBall::power with zero base and non-positive / non-real exponent
    let zero = cball((0, 0), (0, 0), 32);
    let imag_unit = cball((0, 0), (1, 1), 32);
    let neg_half = ComplexBall::from_rational(&q(-1, 2), 32, c).unwrap();
    assert_eq!(
        zero.power(&imag_unit, 32, 64, c).unwrap(),
        Settled::State(MathState::Undecided)
    );
    assert_eq!(
        zero.power(&neg_half, 32, 64, c).unwrap(),
        Settled::State(MathState::Undecided)
    );
    // Propagated undecided in tan across pi/2
    assert_eq!(
        ball(q(1, 1), q(2, 1), 32).enclose_tan(32, 64, c).unwrap(),
        Settled::State(MathState::Undecided)
    );
}

/// Covers the retired migration checks for `above` and `summer::small` across
/// negative, zero, positive, and tight bit-limit boundaries.
#[test]
fn stop_rule_and_above_cover_boundary_pairs() {
    let values = [
        q(-2, 1),
        q(-1, 2),
        q(0, 1),
        q(1, 3),
        q(1, 2),
        q(1, 1),
        q(3, 2),
    ];
    let c = &mut context();
    for x in &values {
        for bound in &values {
            let expected = matches!(compare(x, bound, c).unwrap(), Ordering::Greater);
            assert_eq!(above(x, bound, c).unwrap(), expected);
        }
    }
    for bits in [1_u32, 8, 24, 53] {
        let th = threshold(bits);
        let tiny = Rational::power_of_two_unchecked(false, (bits as usize) + 12);
        let below = th.subtract(&tiny, c).unwrap();
        let over = th.add(&tiny, c).unwrap();
        assert!(super::super::summer::small(&below, bits, c).unwrap());
        assert!(super::super::summer::small(&th, bits, c).unwrap());
        assert!(!super::super::summer::small(&over, bits, c).unwrap());
    }
    let tight = &mut Context::new(Limits::new().with_max_integer_bits(8), CancelFlag::new());
    expect_limit(
        &super::super::summer::small(&q(0, 1), 8, tight).unwrap_err(),
        LimitField::IntegerBits,
    );
}

/// Verifies that an iteration bound of 5,000 is accepted verbatim without
/// clamping to 4,096 or coupling to `max_nodes`.
#[test]
fn elementary_iteration_bound_5000_accepted_verbatim() {
    let c = &mut Context::new(
        Limits::new().with_max_nodes(100).with_max_work(50_000_000),
        CancelFlag::new(),
    );
    let half = ball(q(1, 2), q(1, 2), 32);
    let three_halves = ball(q(3, 2), q(3, 2), 32);
    assert!(RealBall::pi(32, 5_000, c).unwrap().is_value());
    assert!(half.enclose_exp(32, 5_000, c).unwrap().is_value());
    assert!(three_halves.enclose_log(32, 5_000, c).unwrap().is_value());
    assert!(half.enclose_atan(32, 5_000, c).unwrap().is_value());
    assert!(half.enclose_asin(32, 5_000, c).unwrap().is_value());
    assert!(half.enclose_acos(32, 5_000, c).unwrap().is_value());
    assert!(half.enclose_sin(32, 5_000, c).unwrap().is_value());
    assert!(half.enclose_cos(32, 5_000, c).unwrap().is_value());
}
