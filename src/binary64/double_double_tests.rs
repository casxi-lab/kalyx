//! Independent rational checks of double-word values, normalization, bounds,
//! completion, and the explicit enclosure conversion. No oracle uses f64.

use num_bigint::BigInt;
use num_rational::BigRational as BigRat;
use num_traits::{Signed, Zero};

use super::{Binary64, double_double::DoubleDouble};
use crate::context::CancelFlag;
use crate::test_support::binary64::{
    CountingProbe, Datum, Exact, FixedClock, Mode, decode, exact_add, exact_fma, exact_mul,
    exact_sub, power_of_two, round, rounded, to_big,
};
use crate::test_support::{Sequence, case};
use crate::{Context, ErrorKind, FaultKind, Limits};

type Pair = (u64, u64);
const SIGN: u64 = 0x8000_0000_0000_0000;
const INF: u64 = 0x7ff0_0000_0000_0000;
const MAX: u64 = INF - 1;
const ONE: u64 = 0x3ff0_0000_0000_0000;
const HALF_ULP: u64 = 0x3ca0_0000_0000_0000;

fn datum(bits: u64) -> Binary64 {
    Binary64::from_bits(std::hint::black_box(bits))
}

fn value(bits: u64) -> BigRat {
    match decode(bits) {
        Datum::Zero { .. } => BigRat::zero(),
        Datum::Finite(value) => value,
        other => panic!("nonfinite {bits:016x}: {other:?}"),
    }
}

fn pair_value(pair: Pair) -> BigRat {
    value(pair.0) + value(pair.1)
}

fn bits(value: DoubleDouble) -> Pair {
    (value.high().to_bits(), value.low().to_bits())
}

fn finite(bits: u64) -> bool {
    bits & !SIGN < INF
}

fn normalized(pair: Pair) -> bool {
    if !finite(pair.0) || !finite(pair.1) || (pair.1 & !SIGN == 0 && pair.1 != 0) {
        return false;
    }
    let exact = pair_value(pair);
    if exact.is_zero() {
        pair.0 & !SIGN == 0 && pair.1 == 0
    } else {
        round(&exact, Mode::Nearest) == pair.0
    }
}

fn input(pair: Pair) -> DoubleDouble {
    assert!(normalized(pair), "input {:016x}, {:016x}", pair.0, pair.1);
    let actual = if pair.1 == 0 {
        // Lifting retains the sign of a zero high part. A raw two-zero sum
        // is separately tested with its own IEEE zero-sign rule.
        DoubleDouble::from_binary64(datum(pair.0)).unwrap()
    } else {
        DoubleDouble::from_parts(datum(pair.0), datum(pair.1))
            .unwrap()
            .expect("a normalized input needs no overflowing renormalization")
    };
    assert_eq!(pair_value(bits(actual)), pair_value(pair));
    actual
}

fn rn(exact: Exact) -> u64 {
    rounded(&exact, Mode::Nearest)
}

/// This composition rounds exact rational intermediate answers independently
/// of the primitive/EFT implementation. Error tests additionally compare with
/// the single exact mathematical pair sum/product, rather than this graph.
fn two_sum(a: u64, b: u64) -> Option<Pair> {
    let s = rn(exact_add(a, b));
    let bv = rn(exact_sub(s, a));
    let av = rn(exact_sub(s, bv));
    let e = rn(exact_add(rn(exact_sub(a, av)), rn(exact_sub(b, bv))));
    (finite(s) && finite(e)).then_some((s, if e & !SIGN == 0 { 0 } else { e }))
}

fn checked(bits: u64) -> Option<u64> {
    finite(bits).then_some(bits)
}

fn reference_add(a: Pair, b: Pair) -> Option<Pair> {
    let (sh, sl) = two_sum(a.0, b.0)?;
    let (th, tl) = two_sum(a.1, b.1)?;
    let c = checked(rn(exact_add(sl, th)))?;
    let (vh, vl) = two_sum(sh, c)?;
    let w = checked(rn(exact_add(tl, vl)))?;
    two_sum(vh, w)
}

fn reference_multiply(a: Pair, b: Pair) -> Option<Pair> {
    let ch = checked(rn(exact_mul(a.0, b.0)))?;
    let cl1 = checked(rn(exact_fma(a.0, b.0, ch ^ SIGN)))?;
    let tl0 = checked(rn(exact_mul(a.1, b.1)))?;
    let tl1 = checked(rn(exact_fma(a.0, b.1, tl0)))?;
    let cl2 = checked(rn(exact_fma(a.1, b.0, tl1)))?;
    let cl3 = checked(rn(exact_add(cl1, cl2)))?;
    two_sum(ch, cl3)
}

fn epsilon_add() -> BigRat {
    power_of_two(-106) * BigRat::from_integer(3.into())
        + power_of_two(-159) * BigRat::from_integer(13.into())
}

fn epsilon_multiply() -> BigRat {
    power_of_two(-104)
}

fn error_within(pair: Pair, exact: &BigRat, epsilon: &BigRat) -> bool {
    (pair_value(pair) - exact).abs() <= epsilon * exact.abs()
}

fn power_bits(exponent: i64) -> u64 {
    assert!((-1074..=1023).contains(&exponent));
    if exponent < -1022 {
        1_u64 << (exponent + 1074)
    } else {
        ((exponent + 1023) as u64) << 52
    }
}

fn standard(sequence: &mut Sequence) -> Pair {
    const SPECIAL: &[u64] = &[
        0,
        1,
        2,
        0x000f_ffff_ffff_ffff,
        0x0010_0000_0000_0000,
        ONE - 1,
        ONE,
        ONE + 1,
        MAX - 1,
        MAX,
    ];
    let sign = if sequence.next_in(0, 1) == 0 { 0 } else { SIGN };
    let hi = sign
        | if sequence.next_in(0, 2) == 0 {
            SPECIAL[sequence.next_in(0, (SPECIAL.len() - 1) as i64) as usize]
        } else {
            let exponent = sequence.next_in(0, 2046) as u64;
            let fraction = sequence.next_in(0, (1_i64 << 52) - 1) as u64;
            (exponent << 52) | fraction
        };
    let field = (hi >> 52) & 0x7ff;
    let quantum = if field == 0 {
        -1074
    } else {
        field as i64 - 1075
    };
    let gap = match sequence.next_in(0, 5) {
        0 => 0,
        1 => 400,
        _ => sequence.next_in(0, 80),
    };
    let low = BigRat::from_integer(BigInt::from(sequence.next_in(0, 1_i64 << 52)))
        * power_of_two(quantum - 53 - gap);
    let low = if sequence.next_in(0, 1) == 0 {
        low
    } else {
        -low
    };
    let lo = if low.is_zero() {
        0
    } else {
        round(&low, Mode::Nearest)
    };
    let lo = if lo & !SIGN == 0 { 0 } else { lo };
    let pair = (hi, lo);
    if normalized(pair) { pair } else { (hi, 0) }
}

mod examples {
    use super::*;

    #[test]
    fn ex10_a_double_word_keeps_a_half_ulp_addend() {
        let value = input((ONE, HALF_ULP));
        assert_eq!(bits(value), (ONE, HALF_ULP));
        assert_eq!(
            pair_value(bits(value)),
            BigRat::from_integer(1.into()) + power_of_two(-53)
        );
    }

    #[test]
    fn ex11_a_double_word_product_keeps_the_fused_error() {
        let x = input((ONE + 1, 0));
        let y = input((ONE - 2, 0));
        assert_eq!(bits(x.multiply(y).unwrap()), (ONE, 0xb970_0000_0000_0000));
    }
}

mod boundaries {
    use super::*;

    #[test]
    fn constructors_reject_nonfinite_inputs_and_separate_overflow_state() {
        for pattern in [
            INF,
            INF | SIGN,
            0x7ff8_0000_0000_0000,
            0xfff0_0000_0000_0001,
        ] {
            assert_eq!(
                DoubleDouble::from_binary64(datum(pattern))
                    .unwrap_err()
                    .kind(),
                ErrorKind::Fault(FaultKind::OutsideDomain)
            );
            for (hi, lo) in [(pattern, ONE), (ONE, pattern)] {
                assert_eq!(
                    DoubleDouble::from_parts(datum(hi), datum(lo))
                        .unwrap_err()
                        .kind(),
                    ErrorKind::Fault(FaultKind::OutsideDomain)
                );
            }
        }
        assert!(
            DoubleDouble::from_parts(datum(MAX), datum(MAX))
                .unwrap()
                .is_none()
        );
        assert!(
            DoubleDouble::from_parts(datum(0xfca8_0000_0000_0000), datum(MAX))
                .unwrap()
                .is_none()
        );
    }

    #[test]
    fn normalization_is_exact_and_canonicalizes_low_zero() {
        for (raw, expected) in [
            (
                (0x4000_0000_0000_0000, 0xbcb0_0000_0000_0000),
                (ONE + 0x000f_ffff_ffff_ffff, 0),
            ),
            ((ONE, HALF_ULP), (ONE, HALF_ULP)),
            ((ONE | SIGN, HALF_ULP | SIGN), (ONE | SIGN, HALF_ULP | SIGN)),
            ((1, 1 | SIGN), (0, 0)),
            ((SIGN, 0), (0, 0)),
        ] {
            let actual = bits(
                DoubleDouble::from_parts(datum(raw.0), datum(raw.1))
                    .unwrap()
                    .unwrap(),
            );
            assert_eq!(actual, expected);
            assert_eq!(pair_value(actual), pair_value(raw));
            assert!(normalized(actual));
        }
        for pattern in [
            0,
            SIGN,
            1,
            0x000f_ffff_ffff_ffff,
            0x0010_0000_0000_0000,
            MAX,
            MAX | SIGN,
        ] {
            let actual = DoubleDouble::from_binary64(datum(pattern)).unwrap();
            assert_eq!(bits(actual), (pattern, 0));
            assert_eq!(bits(actual.negate()), (pattern ^ SIGN, 0));
            assert!(normalized(bits(actual)));
        }
    }

    #[test]
    fn completion_includes_tiny_products_zero_and_upper_boundaries() {
        let cases = [
            ((power_bits(-511), power_bits(-591)), (power_bits(-511), 0)),
            ((power_bits(-1000), 0), (power_bits(-20), 0)),
            ((1, 0), (1, 0)),
            ((0, 0), (MAX, 0)),
            ((power_bits(511), 0), (power_bits(511), 0)),
            (
                (power_bits(-458), power_bits(-511)),
                (power_bits(-458), power_bits(-511)),
            ),
        ];
        for (a, b) in cases {
            let exact = pair_value(a) * pair_value(b);
            assert!(exact.abs() <= power_of_two(1022));
            let actual = bits(input(a).multiply(input(b)).expect("full completion domain"));
            assert!(normalized(actual));
            if exact.is_zero() || exact.abs() >= power_of_two(-916) {
                assert!(error_within(actual, &exact, &epsilon_multiply()));
            }
        }
        let a = input((power_bits(1021), 0));
        assert_eq!(bits(a.add(a).unwrap()), (power_bits(1022), 0));
        let a = input((MAX - 1, 0xfc90_0000_0000_0000));
        let b = input((0x7ca8_0000_0000_0000, 0));
        assert_eq!(pair_value(bits(a)) + pair_value(bits(b)), value(MAX));
        assert!(
            a.add(b).is_none(),
            "finite exact sum outside completion may have an overflowing intermediate"
        );
        assert!(input((MAX, 0)).multiply(input((MAX, 0))).is_none());
    }
}

mod properties {
    use super::*;

    fn check_pairs(count: usize) {
        let mut sequence = Sequence::new(0xdd_2026_1027);
        let mut finite_products_in_bound_domain = 0;
        let mut products_below_floor = 0;
        for _ in 0..count {
            let a = standard(&mut sequence);
            let b = standard(&mut sequence);
            case(
                format!("DD ({:016x},{:016x}) ({:016x},{:016x})", a.0, a.1, b.0, b.1),
                || {
                    let x = input(a);
                    let y = input(b);
                    let av = pair_value(a);
                    let bv = pair_value(b);
                    assert_eq!(pair_value(bits(x.negate())), -&av);
                    assert!(normalized(bits(x.negate())));
                    for (actual, expected, exact, magnitude) in [
                        (
                            x.add(y),
                            reference_add(a, b),
                            &av + &bv,
                            av.abs() + bv.abs(),
                        ),
                        (
                            x.subtract(y),
                            reference_add(a, (b.0 ^ SIGN, if b.1 == 0 { 0 } else { b.1 ^ SIGN })),
                            &av - &bv,
                            av.abs() + bv.abs(),
                        ),
                    ] {
                        assert_eq!(actual.map(bits), expected);
                        if magnitude <= power_of_two(1022) {
                            assert!(actual.is_some());
                        }
                        if let Some(actual) = actual {
                            assert!(normalized(bits(actual)));
                            assert!(error_within(bits(actual), &exact, &epsilon_add()));
                        }
                    }
                    let exact = &av * &bv;
                    let actual = x.multiply(y);
                    assert_eq!(actual.map(bits), reference_multiply(a, b));
                    if exact.abs() <= power_of_two(1022) {
                        assert!(actual.is_some());
                    }
                    if let Some(actual) = actual {
                        assert!(normalized(bits(actual)));
                        if exact.is_zero() || exact.abs() >= power_of_two(-916) {
                            finite_products_in_bound_domain += 1;
                            assert!(error_within(bits(actual), &exact, &epsilon_multiply()));
                        } else {
                            products_below_floor += 1;
                        }
                    }
                },
            );
        }
        assert!(finite_products_in_bound_domain > 0 && products_below_floor > 0);
    }

    #[test]
    fn operations_match_exact_composition_and_original_domain_bounds() {
        check_pairs(512);
    }

    #[test]
    #[ignore = "additional complete-exponent and low-part double-word cases"]
    fn operations_match_exact_composition_and_original_domain_bounds_slow() {
        check_pairs(8192);
    }
}

mod constructions {
    use super::*;

    #[test]
    fn product_floor_and_completion_cover_uneven_exponents_and_low_parts() {
        let floor = power_of_two(-916);
        let epsilon = epsilon_multiply();
        let mut on_domain = 0;
        let mut below_domain = 0;
        for ex in [
            -1022_i64, -1000, -969, -916, -900, -600, -458, -450, -200, 0, 84, 106,
        ] {
            let ey = -916 - ex;
            for fraction in [0, 1, 0x000f_ffff_ffff_fffe, 0x000f_ffff_ffff_ffff] {
                for negative_low in [false, true] {
                    let make = |exponent: i64| {
                        let hi = power_bits(exponent) + fraction;
                        let low = power_of_two(exponent - 54);
                        let low = if negative_low { -low } else { low };
                        let raw = round(&low, Mode::Nearest);
                        let raw = if raw & !SIGN == 0 { 0 } else { raw };
                        let pair = (hi, raw);
                        if normalized(pair) { pair } else { (hi, 0) }
                    };
                    let a = make(ex);
                    let b = make(ey);
                    let exact = pair_value(a) * pair_value(b);
                    let actual = bits(input(a).multiply(input(b)).unwrap());
                    assert!(normalized(actual));
                    if exact.abs() >= floor {
                        on_domain += 1;
                        assert!(error_within(actual, &exact, &epsilon));
                    } else {
                        below_domain += 1;
                    }
                }
            }
        }
        assert!(on_domain > 0 && below_domain > 0);
        let a = input((MAX, 0));
        let b = input((power_bits(-2), 0));
        let exact = pair_value(bits(a)) * pair_value(bits(b));
        assert!(exact.abs() <= power_of_two(1022));
        let actual = bits(a.multiply(b).unwrap());
        assert!(normalized(actual));
        assert!(error_within(actual, &exact, &epsilon));
    }
}

mod regressions {
    use super::*;

    #[test]
    fn a_half_ulp_inequality_alone_does_not_mean_normalization() {
        let invalid = (0x4000_0000_0000_0000, 0xbcb0_0000_0000_0000);
        assert!(!normalized(invalid));
        assert!(normalized(bits(
            DoubleDouble::from_parts(datum(invalid.0), datum(invalid.1))
                .unwrap()
                .unwrap()
        )));
    }

    #[test]
    fn returned_high_part_rounds_the_returned_value_not_the_original_operation() {
        let a = input((ONE, HALF_ULP));
        let b = input((0x3940_0000_0000_0000, 0));
        let exact = pair_value(bits(a)) + pair_value(bits(b));
        let actual = bits(a.add(b).unwrap());
        assert_eq!(actual, (ONE, HALF_ULP));
        assert_eq!(round(&exact, Mode::Nearest), ONE + 1);
        assert!(normalized(actual));
        assert!(error_within(actual, &exact, &epsilon_add()));
    }

    #[test]
    fn admitted_cross_underflow_preserves_the_required_product_domain() {
        let pair = (0x23d0_0000_0000_0000, 0x0170_0000_0000_0000);
        assert_eq!(rn(exact_mul(pair.0, pair.1)), 0);
        assert_eq!(rn(exact_mul(pair.1, pair.1)), 0);
        let exact = pair_value(pair) * pair_value(pair);
        assert!(exact >= power_of_two(-916));
        let actual = bits(input(pair).multiply(input(pair)).unwrap());
        assert_eq!(actual, (0x07b0_0000_0000_0000, 0));
        assert!(error_within(actual, &exact, &epsilon_multiply()));
    }

    #[test]
    fn replacing_fma_with_a_product_and_sum_fails_the_bound() {
        let a = (ONE + 1, 0);
        let b = (ONE - 2, 0);
        let exact = pair_value(a) * pair_value(b);
        let rounded_product = rn(exact_mul(a.0, b.0));
        let split_error = rn(exact_add(rn(exact_mul(a.0, b.0)), rounded_product ^ SIGN));
        let faulty = two_sum(rounded_product, split_error).unwrap();
        assert_eq!(faulty, (ONE, 0));
        assert!(!error_within(faulty, &exact, &epsilon_multiply()));
        assert!(error_within(
            bits(input(a).multiply(input(b)).unwrap()),
            &exact,
            &epsilon_multiply()
        ));
    }

    #[test]
    fn obsolete_two_u_squared_addition_bound_is_rejected() {
        let a = (
            round(
                &BigRat::from_integer(9_007_199_254_740_991_i64.into()),
                Mode::Nearest,
            ),
            round(
                &-BigRat::new(9_007_199_254_740_991_i64.into(), BigInt::from(1_u8) << 54),
                Mode::Nearest,
            ),
        );
        let b = (
            round(
                &-BigRat::new(9_007_199_254_740_987_i64.into(), 2.into()),
                Mode::Nearest,
            ),
            round(
                &-BigRat::new(9_007_199_254_740_991_i64.into(), BigInt::from(1_u8) << 56),
                Mode::Nearest,
            ),
        );
        let exact = pair_value(a) + pair_value(b);
        let actual = bits(input(a).add(input(b)).unwrap());
        assert!(!error_within(
            actual,
            &exact,
            &(power_of_two(-106) * BigRat::from_integer(2.into()))
        ));
        assert!(error_within(actual, &exact, &epsilon_add()));
    }
}

mod resources {
    use super::*;

    fn context() -> Context {
        Context::new(Limits::new().with_max_work(2_000_000), CancelFlag::new())
    }

    #[test]
    fn explicit_conversion_encloses_only_the_returned_pair_value() {
        let x = input((ONE, HALF_ULP));
        let before = bits(x);
        for precision in [1, 53, 64, 128] {
            let mut request = context();
            let actual = x.to_real_ball(precision, &mut request).unwrap();
            let exact = pair_value(before);
            assert!(to_big(actual.lower()) <= exact && exact <= to_big(actual.upper()));
            if precision >= 54 {
                assert_eq!(to_big(actual.lower()), exact);
                assert_eq!(to_big(actual.upper()), exact);
            }
            assert!(request.work_used() > 0);
        }
        assert_eq!(bits(x), before);
    }

    #[test]
    fn explicit_conversion_shares_work_and_rechecks_receiving_limits() {
        let x = input((ONE, HALF_ULP));
        let before = bits(x);
        let mut measured = context();
        measured.charge(17).unwrap();
        let expected = x.to_real_ball(128, &mut measured).unwrap();
        let needed = measured.work_used();
        for budget in [17, 18, (needed + 17) / 2, needed - 1] {
            let mut limited = Context::new(Limits::new().with_max_work(budget), CancelFlag::new());
            limited.charge(17).unwrap();
            assert_eq!(
                x.to_real_ball(128, &mut limited).unwrap_err().kind(),
                ErrorKind::ResourceLimit
            );
            assert!(limited.work_used() <= budget);
        }
        for budget in [needed, needed + 1] {
            let mut enough = Context::new(Limits::new().with_max_work(budget), CancelFlag::new());
            enough.charge(17).unwrap();
            assert_eq!(x.to_real_ball(128, &mut enough).unwrap(), expected);
            assert_eq!(enough.work_used(), needed);
        }
        for limits in [
            Limits::new().with_max_integer_bits(127),
            Limits::new().with_max_nodes(2),
            Limits::new().with_max_storage_bytes(0),
        ] {
            assert_eq!(
                x.to_real_ball(128, &mut Context::new(limits, CancelFlag::new()))
                    .unwrap_err()
                    .kind(),
                ErrorKind::ResourceLimit
            );
        }
        let tiny = input((1, 0));
        assert_eq!(
            tiny.to_real_ball(
                64,
                &mut Context::new(Limits::new().with_max_integer_bits(1074), CancelFlag::new())
            )
            .unwrap_err()
            .kind(),
            ErrorKind::ResourceLimit
        );
        assert_eq!(
            x.to_real_ball(0, &mut context()).unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain)
        );
        assert_eq!(bits(x), before);
    }

    #[test]
    fn conversion_observes_pre_cancel_expiry_and_inflight_cancellation() {
        let x = input((ONE, HALF_ULP));
        for expired in [false, true] {
            let mut stopped = if expired {
                Context::with_observers(
                    Limits::new(),
                    Box::new(FixedClock(100)),
                    Box::new(CancelFlag::new()),
                )
                .with_deadline(50)
            } else {
                let flag = CancelFlag::new();
                flag.cancel();
                Context::new(Limits::new(), flag)
            };
            assert_eq!(
                x.to_real_ball(128, &mut stopped).unwrap_err().kind(),
                if expired {
                    ErrorKind::DeadlineExceeded
                } else {
                    ErrorKind::Cancelled
                }
            );
            assert_eq!(stopped.work_used(), 0);
        }
        let probe = CountingProbe::after(4);
        let mut running = Context::with_observers(
            Limits::new().with_max_work(2_000_000),
            Box::new(FixedClock(1_000)),
            Box::new(probe.clone()),
        );
        let actual = x.to_real_ball(128, &mut running);
        assert!(probe.polls() >= 5);
        assert_eq!(actual.unwrap_err().kind(), ErrorKind::Cancelled);
        assert!(running.work_used() > 0);
        assert_eq!(bits(x), (ONE, HALF_ULP));
    }
}
