//! Exact rational checks of directed rounding and interval arithmetic. The
//! oracle decodes fields and rounds by significand division; the production
//! conversion instead searches ordered bit patterns. No test computes in f64.

use std::hint::black_box;

use num_rational::BigRational as BigRat;
use num_traits::{Signed, Zero};

use super::{
    Binary64, conversion, directed,
    interval::{Binary64Interval, IntervalOutcome},
    is_zero, less, next_down, next_up,
};
use crate::coefficient::ZeroTest;
use crate::context::CancelFlag;
use crate::numerical::RealBall;
use crate::test_support::binary64::{
    Datum, Exact, FixedClock, Mode, decode, exact_add, exact_div, exact_mul, exact_sqrt, exact_sub,
    from_big, is_nan_pattern, power_of_two, round, rounded, to_big,
};
use crate::test_support::{Sequence, case};
use crate::{Context, ErrorKind, FaultKind, Limits};

const SIGN: u64 = 0x8000_0000_0000_0000;
const INF: u64 = 0x7ff0_0000_0000_0000;
const MAX: u64 = INF - 1;
const ONE: u64 = 0x3ff0_0000_0000_0000;
const TWO: u64 = 0x4000_0000_0000_0000;
const THREE: u64 = 0x4008_0000_0000_0000;
const SPECIAL: &[u64] = &[
    0,
    SIGN,
    1,
    2,
    0x000f_ffff_ffff_ffff,
    0x0010_0000_0000_0000,
    0x3ca0_0000_0000_0000,
    ONE - 1,
    ONE,
    ONE + 1,
    TWO,
    THREE,
    0x7c90_0000_0000_0000,
    MAX - 1,
    MAX,
];

fn datum(bits: u64) -> Binary64 {
    Binary64::from_bits(black_box(bits))
}
fn interval(a: u64, b: u64) -> Binary64Interval {
    Binary64Interval::new(datum(a), datum(b)).unwrap()
}
fn pair(value: Binary64Interval) -> (u64, u64) {
    (value.lower().to_bits(), value.upper().to_bits())
}
fn result(outcome: IntervalOutcome) -> Binary64Interval {
    match outcome {
        IntervalOutcome::Value(value) => value,
        IntervalOutcome::Undecided => panic!("expected an interval"),
    }
}
fn context() -> Context {
    Context::new(Limits::new().with_max_work(2_000_000), CancelFlag::new())
}
fn normalized(bits: u64) -> u64 {
    if bits & !SIGN == 0 { 0 } else { bits }
}
fn rounded_pair(exact: &Exact) -> (u64, u64) {
    (
        normalized(rounded(exact, Mode::Down)),
        normalized(rounded(exact, Mode::Up)),
    )
}
fn actual_pair(actual: (Binary64, Binary64)) -> (u64, u64) {
    (
        normalized(actual.0.to_bits()),
        normalized(actual.1.to_bits()),
    )
}
fn rational(bits: u64) -> BigRat {
    match decode(bits) {
        Datum::Zero { .. } => BigRat::zero(),
        Datum::Finite(q) => q,
        _ => panic!("not finite: {bits:016x}"),
    }
}
fn rounded_rational(q: &BigRat, mode: Mode) -> u64 {
    if q.is_zero() {
        0
    } else {
        normalized(round(q, mode))
    }
}

/// The six-rounding TwoSum error computed solely by the exact oracle. This
/// distinguishes its one-step corner without consulting production TwoSum.
fn sum_reference(a: u64, b: u64) -> (u64, u64) {
    let nearest = |x: Exact| rounded(&x, Mode::Nearest);
    let s = nearest(exact_add(a, b));
    let bv = nearest(exact_sub(s, a));
    let av = nearest(exact_sub(s, bv));
    let e = nearest(exact_add(
        nearest(exact_sub(a, av)),
        nearest(exact_sub(b, bv)),
    ));
    if s & !SIGN < INF && is_nan_pattern(e) {
        (next_down(datum(s)).to_bits(), next_up(datum(s)).to_bits())
    } else {
        rounded_pair(&exact_add(a, b))
    }
}

fn finite_pattern(sequence: &mut Sequence) -> u64 {
    let sign = if sequence.index(2) == 0 { 0 } else { SIGN };
    if sequence.index(3) == 0 {
        sign | (*sequence.pick(SPECIAL) & !SIGN)
    } else {
        let exponent = sequence.next_in(0, 2046) as u64;
        let high = sequence.next_in(0, (1_i64 << 26) - 1) as u64;
        let low = sequence.next_in(0, (1_i64 << 26) - 1) as u64;
        sign | exponent << 52 | high << 26 | low
    }
}
fn ordered(a: u64, b: u64) -> (u64, u64) {
    if less(datum(a), datum(b)) {
        (a, b)
    } else {
        (b, a)
    }
}

mod examples {
    use super::*;

    #[test]
    fn ex7_interval_sum_at_a_tie() {
        assert_eq!(
            pair(interval(ONE, ONE).add(interval(0x3ca0_0000_0000_0000, 0x3ca0_0000_0000_0000))),
            (ONE, ONE + 1)
        );
    }

    #[test]
    fn ex8_direct_quotient_of_a_point_by_itself() {
        assert_eq!(
            pair(result(
                interval(THREE, THREE)
                    .divide(interval(THREE, THREE))
                    .unwrap()
            )),
            (ONE, ONE)
        );
    }

    #[test]
    fn ex9_overflow_is_an_unbounded_enclosure() {
        assert_eq!(pair(interval(MAX, MAX).add(interval(MAX, MAX))), (MAX, INF));
        assert_eq!(
            pair(result(interval(ONE, ONE).divide(interval(1, 1)).unwrap())),
            (MAX, INF)
        );
        assert_eq!(
            pair(result(interval(1, ONE).reciprocal().unwrap())),
            (ONE, INF)
        );
    }
}

mod properties {
    use super::*;

    #[test]
    fn directed_roundings_match_exact_rational_endpoints() {
        let mut sequence = Sequence::new(0xb64_0201);
        for _ in 0..2048 {
            let a = finite_pattern(&mut sequence);
            let b = finite_pattern(&mut sequence);
            case(format!("directed({a:016x}, {b:016x})"), || {
                assert_eq!(
                    actual_pair(directed::add(datum(a), datum(b))),
                    sum_reference(a, b)
                );
                assert_eq!(
                    actual_pair(directed::sub(datum(a), datum(b))),
                    sum_reference(a, b ^ SIGN)
                );
                assert_eq!(
                    actual_pair(directed::mul(datum(a), datum(b))),
                    rounded_pair(&exact_mul(a, b))
                );
                if b & !SIGN != 0 {
                    assert_eq!(
                        actual_pair(directed::div(datum(a), datum(b))),
                        rounded_pair(&exact_div(a, b))
                    );
                }
                let positive = a & !SIGN;
                assert_eq!(
                    actual_pair(directed::sqrt(datum(positive))),
                    rounded_pair(&exact_sqrt(positive))
                );
            });
        }
    }

    #[test]
    fn finite_interval_endpoints_match_independent_four_candidate_oracle() {
        let mut sequence = Sequence::new(0xb64_0202);
        for _ in 0..512 {
            let (a, b) = ordered(finite_pattern(&mut sequence), finite_pattern(&mut sequence));
            let (c, d) = ordered(finite_pattern(&mut sequence), finite_pattern(&mut sequence));
            case(
                format!("intervals [{a:016x}, {b:016x}], [{c:016x}, {d:016x}]"),
                || {
                    let x = interval(a, b);
                    let y = interval(c, d);
                    let (qa, qb, qc, qd) = (rational(a), rational(b), rational(c), rational(d));
                    assert_eq!(
                        pair(x.add(y)),
                        (sum_reference(a, c).0, sum_reference(b, d).1)
                    );
                    assert_eq!(
                        pair(x.subtract(y)),
                        (sum_reference(a, d ^ SIGN).0, sum_reference(b, c ^ SIGN).1)
                    );
                    let candidates = [&qa * &qc, &qa * &qd, &qb * &qc, &qb * &qd];
                    let lo = candidates.iter().min().unwrap();
                    let hi = candidates.iter().max().unwrap();
                    assert_eq!(
                        pair(x.multiply(y)),
                        (
                            rounded_rational(lo, Mode::Down),
                            rounded_rational(hi, Mode::Up)
                        )
                    );
                    if qc.is_positive() || qd.is_negative() {
                        let candidates = [&qa / &qc, &qa / &qd, &qb / &qc, &qb / &qd];
                        let lo = candidates.iter().min().unwrap();
                        let hi = candidates.iter().max().unwrap();
                        let quotient = result(x.divide(y).unwrap());
                        assert_eq!(
                            pair(quotient),
                            (
                                rounded_rational(lo, Mode::Down),
                                rounded_rational(hi, Mode::Up)
                            )
                        );
                        // Interior points give an independent inclusion check.
                        let middle = ((&qa + &qb) / BigRat::from_integer(2.into()))
                            / ((&qc + &qd) / BigRat::from_integer(2.into()));
                        let (l, h) = pair(quotient);
                        assert!(l == (INF | SIGN) || rational(l) <= middle);
                        assert!(h == INF || middle <= rational(h));
                    }
                    if !qa.is_negative() {
                        assert_eq!(
                            pair(result(x.sqrt().unwrap())),
                            (
                                rounded_pair(&exact_sqrt(normalized(a))).0,
                                rounded_pair(&exact_sqrt(normalized(b))).1
                            )
                        );
                    }
                },
            );
        }
    }

    #[test]
    fn explicit_conversion_uses_the_format_range_and_not_only_precision() {
        let mut sequence = Sequence::new(0xb64_0203);
        for _ in 0..128 {
            let a = finite_pattern(&mut sequence);
            let b = finite_pattern(&mut sequence);
            let value = (rational(a) + rational(b)) / BigRat::from_integer(3.into());
            let kalyx_value = from_big(&value);
            case(format!("conversion({a:016x}, {b:016x})"), || {
                let actual = conversion::from_rational(&kalyx_value, &mut context()).unwrap();
                assert_eq!(
                    actual_pair(actual),
                    (
                        rounded_rational(&value, Mode::Down),
                        rounded_rational(&value, Mode::Up)
                    )
                );
            });
        }
        for bits in SPECIAL {
            let exact = conversion::to_rational(datum(*bits), &mut context()).unwrap();
            assert_eq!(to_big(&exact), rational(*bits));
            let ball = RealBall::from_rational(&exact, 80, &mut context()).unwrap();
            let floating = Binary64Interval::from_real_ball(&ball, &mut context()).unwrap();
            assert_eq!(pair(floating), (normalized(*bits), normalized(*bits)));
            let back = floating.to_real_ball(80, &mut context()).unwrap();
            assert_eq!(back.lower(), &exact);
            assert_eq!(back.upper(), &exact);
        }
    }
}

mod boundaries {
    use super::*;

    #[test]
    fn constructor_checks_in_order_and_normalizes_zero() {
        assert_eq!(pair(interval(SIGN, 0)), (0, 0));
        assert_eq!(
            Binary64Interval::new(datum(0x7ff8_0000_0000_0000), datum(INF | SIGN))
                .unwrap_err()
                .kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain)
        );
        assert_eq!(
            Binary64Interval::new(datum(INF), datum(INF | SIGN))
                .unwrap_err()
                .kind(),
            ErrorKind::Fault(FaultKind::InvalidInterval)
        );
        assert_eq!(
            Binary64Interval::new(datum(INF), datum(INF))
                .unwrap_err()
                .kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain)
        );
        assert_eq!(
            Binary64Interval::new(datum(INF | SIGN), datum(INF | SIGN))
                .unwrap_err()
                .kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain)
        );
        assert_eq!(
            Binary64Interval::new(datum(TWO), datum(ONE))
                .unwrap_err()
                .kind(),
            ErrorKind::Fault(FaultKind::InvalidInterval)
        );
        assert_eq!(pair(interval(INF | SIGN, INF)), (INF | SIGN, INF));
    }

    #[test]
    fn domain_errors_are_distinct_from_undecided_states() {
        assert_eq!(interval(0, 0).is_zero(), ZeroTest::Zero);
        assert_eq!(interval(ONE, TWO).is_zero(), ZeroTest::Nonzero);
        assert_eq!(interval(ONE | SIGN, ONE).is_zero(), ZeroTest::Undecided(()));
        assert_eq!(
            interval(0, 0).reciprocal().unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::DivisionByZero)
        );
        assert_eq!(
            interval(ONE, ONE)
                .divide(interval(0, 0))
                .unwrap_err()
                .kind(),
            ErrorKind::Fault(FaultKind::DivisionByZero)
        );
        for divisor in [
            interval(ONE | SIGN, ONE),
            interval(0, ONE),
            interval(ONE | SIGN, 0),
        ] {
            assert!(matches!(
                divisor.reciprocal().unwrap(),
                IntervalOutcome::Undecided
            ));
            assert!(matches!(
                interval(ONE, ONE).divide(divisor).unwrap(),
                IntervalOutcome::Undecided
            ));
        }
        assert_eq!(
            interval(TWO | SIGN, ONE | SIGN).sqrt().unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain)
        );
        assert!(matches!(
            interval(ONE | SIGN, 0).sqrt().unwrap(),
            IntervalOutcome::Undecided
        ));
        assert_eq!(pair(result(interval(SIGN, SIGN).sqrt().unwrap())), (0, 0));
    }

    #[test]
    fn unbounded_sign_partitions_never_produce_nan() {
        let intervals = [
            interval(INF | SIGN, INF),
            interval(INF | SIGN, ONE | SIGN),
            interval(INF | SIGN, 0),
            interval(INF | SIGN, ONE),
            interval(ONE | SIGN, INF),
            interval(0, INF),
            interval(ONE, INF),
            interval(0, 0),
        ];
        for x in intervals {
            for y in intervals {
                case(format!("unbounded {x:?} {y:?}"), || {
                    for z in [x.add(y), x.subtract(y), x.multiply(y)] {
                        Binary64Interval::new(z.lower(), z.upper()).unwrap();
                    }
                    if y.is_zero() == ZeroTest::Nonzero {
                        let z = result(x.divide(y).unwrap());
                        Binary64Interval::new(z.lower(), z.upper()).unwrap();
                    }
                });
            }
        }
        assert_eq!(pair(interval(0, 0).multiply(interval(ONE, INF))), (0, 0));
        assert_eq!(
            pair(result(
                interval(ONE, INF).divide(interval(ONE, INF)).unwrap()
            )),
            (0, INF)
        );
        assert_eq!(
            pair(result(
                interval(INF | SIGN, ONE | SIGN)
                    .divide(interval(ONE, INF))
                    .unwrap()
            )),
            (INF | SIGN, 0)
        );
        assert_eq!(
            pair(result(
                interval(INF | SIGN, ONE | SIGN).reciprocal().unwrap()
            )),
            (ONE | SIGN, 0)
        );
        assert_eq!(pair(result(interval(0, INF).sqrt().unwrap())), (0, INF));
    }

    #[test]
    fn rational_conversions_handle_underflow_overflow_and_unbounded_sides() {
        for value in [
            power_of_two(-1075),
            -power_of_two(-1075),
            power_of_two(1024),
            -power_of_two(1024),
        ] {
            let kalyx_value = from_big(&value);
            assert_eq!(
                actual_pair(conversion::from_rational(&kalyx_value, &mut context()).unwrap()),
                (
                    rounded_rational(&value, Mode::Down),
                    rounded_rational(&value, Mode::Up)
                )
            );
        }
        assert_eq!(
            interval(ONE, INF)
                .to_real_ball(53, &mut context())
                .unwrap_err()
                .kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain)
        );
        for nonfinite in [INF, INF | SIGN, 0x7ff8_0000_0000_0000] {
            assert_eq!(
                conversion::to_rational(datum(nonfinite), &mut context())
                    .unwrap_err()
                    .kind(),
                ErrorKind::Fault(FaultKind::OutsideDomain)
            );
        }
    }
}

mod regressions {
    use super::*;

    #[test]
    fn signed_zero_residuals_move_the_endpoint_outward() {
        let a = ONE - 1;
        let b = 1;
        // The negative multiplication residual is below the subnormal range.
        assert_eq!(actual_pair(directed::mul(datum(a), datum(b))), (0, 1));
        // The negative quotient residual rounds to -0 as well.
        assert_eq!(actual_pair(directed::div(datum(1), datum(THREE))), (0, 1));
        assert_eq!(actual_pair(directed::sqrt(datum(0))), (0, 0));
    }

    #[test]
    fn twosum_finite_result_with_overflowing_intermediate_widens_one_step() {
        let a = 0xfca8_0000_0000_0000; // -3 * 2^970
        let actual = directed::add(datum(a), datum(MAX));
        assert_eq!(actual_pair(actual), sum_reference(a, MAX));
        let exact = rounded_pair(&exact_add(a, MAX));
        assert!(actual.0.to_bits() < exact.0 || exact.1 < actual.1.to_bits());
    }

    #[test]
    fn faulty_interval_operations_fail_the_exact_witnesses() {
        // Inward rounding loses the half-ulp tie.
        let faulty = interval(ONE, ONE);
        assert_ne!(
            pair(faulty),
            pair(interval(ONE, ONE).add(interval(0x3ca0_0000_0000_0000, 0x3ca0_0000_0000_0000)))
        );
        // Reading the residual by comparison with zero misses negative zero.
        let residual = super::super::primitive::fma(datum(ONE - 1), datum(1), datum(1 | SIGN));
        assert!(is_zero(residual));
        let faulty_lower = if less(residual, datum(0)) { 0 } else { 1 };
        assert_ne!(
            faulty_lower,
            directed::mul(datum(ONE - 1), datum(1)).0.to_bits()
        );
        // Multiplying by a rounded reciprocal does not preserve point / itself.
        let point = interval(THREE, THREE);
        let faulty = point.multiply(result(point.reciprocal().unwrap()));
        assert_ne!(pair(faulty), pair(result(point.divide(point).unwrap())));
        // A finite cap is not the upper bound of an overflowing quotient.
        assert_ne!(
            (MAX, MAX),
            pair(result(interval(ONE, ONE).divide(interval(1, 1)).unwrap()))
        );
        // A square-root zero must be positive before forming its residual.
        let faulty = directed::sqrt(datum(SIGN));
        assert_ne!(actual_pair(faulty), (0, 0));
    }
}

mod resources {
    use super::*;

    #[test]
    fn conversions_charge_and_propagate_request_failures() {
        let value = from_big(&power_of_two(-1075));
        let mut measured = context();
        let expected = actual_pair(conversion::from_rational(&value, &mut measured).unwrap());
        let work = measured.work_used();
        assert!(work > 0);
        for budget in [0, 1, work / 2, work - 1] {
            let mut limited = Context::new(Limits::new().with_max_work(budget), CancelFlag::new());
            assert_eq!(
                conversion::from_rational(&value, &mut limited)
                    .unwrap_err()
                    .kind(),
                ErrorKind::ResourceLimit
            );
            assert!(limited.work_used() <= budget);
        }
        for budget in [work, work + 1] {
            let mut enough = Context::new(Limits::new().with_max_work(budget), CancelFlag::new());
            assert_eq!(
                actual_pair(conversion::from_rational(&value, &mut enough).unwrap()),
                expected
            );
            assert_eq!(enough.work_used(), work);
        }
        let flag = CancelFlag::new();
        flag.cancel();
        let mut cancelled = Context::new(Limits::new(), flag);
        assert_eq!(
            conversion::from_rational(&value, &mut cancelled)
                .unwrap_err()
                .kind(),
            ErrorKind::Cancelled
        );
        let mut expired = Context::with_observers(
            Limits::new().with_max_work(2_000_000),
            Box::new(FixedClock(100)),
            Box::new(CancelFlag::new()),
        )
        .with_deadline(50);
        assert_eq!(
            conversion::from_rational(&value, &mut expired)
                .unwrap_err()
                .kind(),
            ErrorKind::DeadlineExceeded
        );
        let mut narrow = Context::new(Limits::new().with_max_integer_bits(32), CancelFlag::new());
        assert_eq!(
            conversion::to_rational(datum(1), &mut narrow)
                .unwrap_err()
                .kind(),
            ErrorKind::ResourceLimit
        );
    }
}

mod constructions {
    use super::*;

    /// Finite rational members are checked without converting them through the
    /// production binary64 conversion or rounding helpers.
    fn assert_contains(value: Binary64Interval, member: &BigRat) {
        let (lower, upper) = pair(value);
        assert!(lower == (INF | SIGN) || rational(lower) <= *member);
        assert!(upper == INF || *member <= rational(upper));
    }

    /// Squaring nonnegative rational bounds compares sqrt(member) exactly,
    /// including when member is not itself a representable binary64 value.
    fn assert_contains_sqrt(value: Binary64Interval, member: &BigRat) {
        let (lower, upper) = pair(value);
        let lower = rational(lower);
        assert!(!lower.is_negative());
        assert!(&lower * &lower <= *member);
        if upper != INF {
            let upper = rational(upper);
            assert!(!upper.is_negative());
            assert!(*member <= &upper * &upper);
        }
    }

    fn excludes_zero(lower: u64, upper: u64) -> bool {
        (lower != (INF | SIGN) && rational(lower).is_positive())
            || (upper != INF && rational(upper).is_negative())
    }

    fn nonnegative(lower: u64) -> bool {
        lower != (INF | SIGN) && !rational(lower).is_negative()
    }

    fn interior_members(lower: &BigRat, upper: &BigRat) -> [BigRat; 3] {
        [1_i32, 3, 5].map(|weight| {
            (lower * BigRat::from_integer((6 - weight).into())
                + upper * BigRat::from_integer(weight.into()))
                / BigRat::from_integer(6.into())
        })
    }

    #[test]
    fn reciprocal_endpoints_match_the_independent_rational_oracle() {
        let mut sequence = Sequence::new(0xb64_0204);
        let one = BigRat::from_integer(1.into());
        for _ in 0..256 {
            let (a, b) = ordered(finite_pattern(&mut sequence), finite_pattern(&mut sequence));
            if !excludes_zero(a, b) {
                continue;
            }
            case(format!("reciprocal [{a:016x}, {b:016x}]"), || {
                let (qa, qb) = (rational(a), rational(b));
                let reciprocal = result(interval(a, b).reciprocal().unwrap());
                assert_eq!(
                    pair(reciprocal),
                    (
                        rounded_rational(&(&one / &qb), Mode::Down),
                        rounded_rational(&(&one / &qa), Mode::Up)
                    )
                );
                for member in interior_members(&qa, &qb) {
                    assert_contains(reciprocal, &(&one / member));
                }
            });
        }
    }

    #[test]
    fn finite_operations_enclose_generated_rational_members() {
        let mut sequence = Sequence::new(0xb64_0205);
        let one = BigRat::from_integer(1.into());
        for _ in 0..128 {
            let (a, b) = ordered(finite_pattern(&mut sequence), finite_pattern(&mut sequence));
            let (c, d) = ordered(finite_pattern(&mut sequence), finite_pattern(&mut sequence));
            case(
                format!("members [{a:016x}, {b:016x}], [{c:016x}, {d:016x}]"),
                || {
                    let (x, y) = (interval(a, b), interval(c, d));
                    let xm = interior_members(&rational(a), &rational(b));
                    let ym = interior_members(&rational(c), &rational(d));
                    let sum = x.add(y);
                    let difference = x.subtract(y);
                    let product = x.multiply(y);
                    let quotient = excludes_zero(c, d).then(|| result(x.divide(y).unwrap()));
                    for left in &xm {
                        for right in &ym {
                            assert_contains(sum, &(left + right));
                            assert_contains(difference, &(left - right));
                            assert_contains(product, &(left * right));
                            if let Some(quotient) = quotient {
                                assert_contains(quotient, &(left / right));
                            }
                        }
                    }
                    if excludes_zero(a, b) {
                        let reciprocal = result(x.reciprocal().unwrap());
                        for member in &xm {
                            assert_contains(reciprocal, &(&one / member));
                        }
                    }
                    if nonnegative(a) {
                        let root = result(x.sqrt().unwrap());
                        for member in &xm {
                            assert_contains_sqrt(root, member);
                        }
                    }
                },
            );
        }
    }

    #[test]
    fn unbounded_operations_have_exact_endpoints_and_enclose_real_members() {
        let negative_infinity = INF | SIGN;
        assert_eq!(
            pair(
                interval(negative_infinity, ONE | SIGN)
                    .add(interval(negative_infinity, ONE | SIGN))
            ),
            (negative_infinity, TWO | SIGN)
        );
        assert_eq!(pair(interval(ONE, INF).add(interval(ONE, INF))), (TWO, INF));
        assert_eq!(
            pair(interval(negative_infinity, ONE | SIGN).subtract(interval(ONE, INF))),
            (negative_infinity, TWO | SIGN)
        );
        assert_eq!(
            pair(interval(ONE, INF).subtract(interval(negative_infinity, ONE | SIGN))),
            (TWO, INF)
        );
        for (a, b, c, d, lower, upper) in [
            (ONE, INF, ONE, INF, ONE, INF),
            (
                negative_infinity,
                ONE | SIGN,
                negative_infinity,
                ONE | SIGN,
                ONE,
                INF,
            ),
            (
                negative_infinity,
                ONE | SIGN,
                ONE,
                INF,
                negative_infinity,
                ONE | SIGN,
            ),
            (negative_infinity, 0, 0, INF, negative_infinity, 0),
            (negative_infinity, INF, 0, 0, 0, 0),
        ] {
            assert_eq!(
                pair(interval(a, b).multiply(interval(c, d))),
                (lower, upper)
            );
        }
        assert_eq!(
            pair(result(interval(ONE, INF).reciprocal().unwrap())),
            (0, ONE)
        );
        assert_eq!(
            pair(result(
                interval(negative_infinity, ONE | SIGN)
                    .reciprocal()
                    .unwrap()
            )),
            (ONE | SIGN, 0)
        );
        for (a, b, c, d, lower, upper) in [
            (ONE, INF, ONE, INF, 0, INF),
            (
                negative_infinity,
                ONE | SIGN,
                ONE,
                INF,
                negative_infinity,
                0,
            ),
            (
                ONE,
                INF,
                negative_infinity,
                ONE | SIGN,
                negative_infinity,
                0,
            ),
            (
                negative_infinity,
                ONE | SIGN,
                negative_infinity,
                ONE | SIGN,
                0,
                INF,
            ),
            (negative_infinity, INF, ONE, INF, negative_infinity, INF),
            (0, 0, ONE, INF, 0, 0),
        ] {
            assert_eq!(
                pair(result(interval(a, b).divide(interval(c, d)).unwrap())),
                (lower, upper)
            );
        }
        assert_eq!(pair(result(interval(0, INF).sqrt().unwrap())), (0, INF));
        assert_eq!(pair(result(interval(ONE, INF).sqrt().unwrap())), (ONE, INF));
        assert_eq!(
            pair(result(interval(0x4010_0000_0000_0000, INF).sqrt().unwrap())),
            (TWO, INF)
        );

        let intervals = [
            (negative_infinity, INF),
            (negative_infinity, ONE | SIGN),
            (negative_infinity, 0),
            (negative_infinity, ONE),
            (ONE | SIGN, INF),
            (0, INF),
            (ONE, INF),
            (0, 0),
            (ONE | SIGN, ONE),
        ];
        let half = BigRat::new(1.into(), 2.into());
        // These are reals in the unbounded input sets even when they exceed
        // the entire finite binary64 range. No f64 conversion is involved.
        let candidates = [
            -power_of_two(1100),
            BigRat::from_integer((-2).into()),
            BigRat::from_integer((-1).into()),
            -half.clone(),
            BigRat::zero(),
            half,
            BigRat::from_integer(1.into()),
            BigRat::from_integer(2.into()),
            power_of_two(1100),
        ];
        let members = |lower, upper| {
            candidates
                .iter()
                .filter(|member| {
                    (lower == negative_infinity || rational(lower) <= **member)
                        && (upper == INF || **member <= rational(upper))
                })
                .collect::<Vec<_>>()
        };
        let one = BigRat::from_integer(1.into());
        for (a, b) in intervals {
            let xm = members(a, b);
            assert!(!xm.is_empty());
            let x = interval(a, b);
            if excludes_zero(a, b) {
                let reciprocal = result(x.reciprocal().unwrap());
                for member in &xm {
                    assert_contains(reciprocal, &(&one / *member));
                }
            }
            if nonnegative(a) {
                let root = result(x.sqrt().unwrap());
                for member in &xm {
                    assert_contains_sqrt(root, member);
                }
            }
            for (c, d) in intervals {
                case(
                    format!("unbounded members [{a:016x}, {b:016x}], [{c:016x}, {d:016x}]"),
                    || {
                        let ym = members(c, d);
                        assert!(!ym.is_empty());
                        let y = interval(c, d);
                        let sum = x.add(y);
                        let difference = x.subtract(y);
                        let product = x.multiply(y);
                        let quotient = excludes_zero(c, d).then(|| result(x.divide(y).unwrap()));
                        for left in &xm {
                            for right in &ym {
                                assert_contains(sum, &(*left + *right));
                                assert_contains(difference, &(*left - *right));
                                assert_contains(product, &(*left * *right));
                                if let Some(quotient) = quotient {
                                    assert_contains(quotient, &(*left / *right));
                                }
                            }
                        }
                    },
                );
            }
        }
    }
}
