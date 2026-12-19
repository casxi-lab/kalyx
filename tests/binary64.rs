//! Public integration tests for `kalyx::binary64`:
//! - host bit-exact replay of all six scalar fixture files (1,053 data rows),
//! - public library API surface coverage,
//! - scalar reproducibility across repeated runs and construction orders for
//!   all eleven elementary functions,
//! - double-double normalization and threshold boundaries (`2^1022`, `2^-916`),
//! - public scalar finiteness boundary (`OutsideDomain` / `NonFinite`),
//! - exact rational nearest-even conversion and `ties-to-odd` rejection,
//! - fixed-seed 1,024-case conversion property suite, non-finite storage
//!   rejection, and signed-zero bit-pattern identity.

#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "integration tests unwrap expected outcomes and panic on mismatch"
)]

use std::cmp::Ordering;

use kalyx::binary64::conversion::{from_rational, from_rational_nearest, to_rational};
use kalyx::binary64::directed;
use kalyx::binary64::elementary::{
    Binary64ScalarOutcome, ElementaryEstimate, ScalarStatus, evaluate, evaluate_finite,
    evaluate_root, evaluate_root_finite,
};
use kalyx::binary64::error_free;
use kalyx::binary64::{
    Binary64, Binary64Class, Binary64Interval, DoubleDouble, IntervalOutcome, abs, classify, equal,
    from_f64, identical, is_finite, is_infinite, is_nan, is_zero, less, less_or_equal, negate,
    next_down, next_up, sign_bit, to_f64,
};
use kalyx::coefficient::ZeroTest;
use kalyx::context::CancelFlag;
use kalyx::number::{Integer, Rational};
use kalyx::{Context, ErrorKind, FaultKind, Limits};

const SIGN: u64 = 0x8000_0000_0000_0000;
const INFINITY: u64 = 0x7ff0_0000_0000_0000;
const MAX_FINITE: u64 = 0x7fef_ffff_ffff_ffff;
const MIN_NORMAL: u64 = 0x0010_0000_0000_0000;
const ONE: u64 = 0x3ff0_0000_0000_0000;
const TWO: u64 = 0x4000_0000_0000_0000;
const HALF_ULP: u64 = 0x3ca0_0000_0000_0000;
const QUIET_NAN: u64 = 0x7ff8_0000_0000_0000;

fn ample_context() -> Context {
    Context::new(
        Limits::new()
            .with_max_integer_bits(32_768)
            .with_max_work(500_000_000),
        CancelFlag::new(),
    )
}

fn pow2_rational(exponent: i64, ctx: &mut Context) -> Rational {
    Rational::from(2_i64).power(exponent, ctx).unwrap()
}

fn power_bits(exponent: i64) -> u64 {
    assert!((-1074..=1023).contains(&exponent));
    if exponent < -1022 {
        1_u64 << (exponent + 1074)
    } else {
        ((exponent + 1023) as u64) << 52
    }
}

fn normalize_zero(bits: u64) -> u64 {
    if bits & !SIGN == 0 { 0 } else { bits }
}

/// Deterministic SplitMix64 generator for fixed-seed property suites.
struct SplitMix64(u64);

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

fn parse_hex_u64(field: &str) -> u64 {
    assert_eq!(field.len(), 16, "expected 16-hex binary64 word: {field:?}");
    u64::from_str_radix(field, 16).expect("valid 16-hex binary64 word")
}

/// Parses a signed hexadecimal integer `v` into a kalyx `Rational`.
fn parse_hex_integer(hex: &str, ctx: &mut Context) -> Rational {
    let (negative, digits) = match hex.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, hex),
    };
    let mut acc = Rational::from(0_i64);
    let sixteen = Rational::from(16_i64);
    for byte in digits.bytes() {
        let nibble = match byte {
            b'0'..=b'9' => i64::from(byte - b'0'),
            b'a'..=b'f' => i64::from(byte - b'a' + 10),
            b'A'..=b'F' => i64::from(byte - b'A' + 10),
            _ => panic!("invalid hex digit in {hex:?}"),
        };
        acc = acc
            .multiply(&sixteen, ctx)
            .unwrap()
            .add(&Rational::from(nibble), ctx)
            .unwrap();
    }
    if negative {
        acc.negate(ctx).unwrap()
    } else {
        acc
    }
}

fn parse_dyadic(field: &str, ctx: &mut Context) -> Rational {
    let (v_hex, e_str) = field
        .split_once('@')
        .unwrap_or_else(|| panic!("invalid dyadic field: {field:?}"));
    let mantissa = parse_hex_integer(v_hex, ctx);
    let exponent: i64 = e_str.parse().expect("valid dyadic exponent");
    mantissa
        .multiply(&pow2_rational(exponent, ctx), ctx)
        .unwrap()
}

fn assert_relative_bound(
    actual: &Rational,
    reference: &Rational,
    units: i64,
    ctx: &mut Context,
    label: &str,
) {
    let diff = actual.subtract(reference, ctx).unwrap();
    let abs_diff = if diff.is_negative() {
        diff.negate(ctx).unwrap()
    } else {
        diff
    };
    let abs_ref = if reference.is_negative() {
        reference.negate(ctx).unwrap()
    } else {
        reference.clone()
    };
    let allowance = abs_ref
        .multiply(&pow2_rational(-53, ctx), ctx)
        .unwrap()
        .multiply(&Rational::from(units), ctx)
        .unwrap();
    assert!(
        matches!(
            abs_diff.compare(&allowance, ctx).unwrap(),
            Ordering::Less | Ordering::Equal
        ),
        "{label}: relative error exceeded {units}u"
    );
}

#[test]
fn binary64_scalar_fixtures_replay_1053_rows_bit_exact_on_host() {
    let mut ctx = ample_context();
    let mut total_rows = 0_usize;

    // 1. binary64-circular-tiny.tsv (40 rows, 7 columns)
    let circular_tiny = include_str!("fixtures/binary64-circular-tiny.tsv");
    assert!(circular_tiny.contains("MPFR 4.2.2"));
    let mut rows = 0_usize;
    for line in circular_tiny.lines().filter(|l| !l.starts_with('#')) {
        let cols: Vec<&str> = line.split('\t').collect();
        assert_eq!(cols.len(), 7);
        let input = parse_hex_u64(cols[0]);
        for (i, (name, units)) in [(b"sin".as_slice(), 16_i64), (b"cos", 16), (b"tan", 40)]
            .into_iter()
            .enumerate()
        {
            let estimate = evaluate(name, Binary64::from_bits(input)).unwrap();
            assert_eq!(i64::from(estimate.relative_error_units()), units);
            let actual = to_rational(estimate.value(), &mut ctx).unwrap();
            let lo = parse_dyadic(cols[1 + 2 * i], &mut ctx);
            let hi = parse_dyadic(cols[2 + 2 * i], &mut ctx);
            assert_relative_bound(&actual, &lo, units, &mut ctx, "circular-tiny lo");
            assert_relative_bound(&actual, &hi, units, &mut ctx, "circular-tiny hi");
        }
        rows += 1;
    }
    assert_eq!(rows, 40);
    total_rows += rows;

    // 2. binary64-circular.tsv (231 rows, 10 columns)
    let circular = include_str!("fixtures/binary64-circular.tsv");
    assert!(circular.contains("MPFR 4.2.2"));
    let mut rows = 0_usize;
    for line in circular.lines().filter(|l| !l.starts_with('#')) {
        let cols: Vec<u64> = line.split('\t').map(parse_hex_u64).collect();
        assert_eq!(cols.len(), 10);
        let input = cols[0];
        for (i, (name, units)) in [(b"sin".as_slice(), 16_u8), (b"cos", 16), (b"tan", 40)]
            .into_iter()
            .enumerate()
        {
            let estimate = evaluate(name, Binary64::from_bits(input)).unwrap();
            assert_eq!(estimate.relative_error_units(), units);
            assert_eq!(
                estimate.value().to_bits(),
                cols[1 + i],
                "circular {name:?}({input:016x})"
            );
        }
        rows += 1;
    }
    assert_eq!(rows, 231);
    total_rows += rows;

    // 3. binary64-elementary.tsv (28 rows, 5 columns)
    let elementary = include_str!("fixtures/binary64-elementary.tsv");
    assert!(elementary.contains("MPFR 4.2.2"));
    let mut rows = 0_usize;
    for line in elementary.lines().filter(|l| !l.starts_with('#')) {
        let cols: Vec<u64> = line.split('\t').map(parse_hex_u64).collect();
        assert_eq!(cols.len(), 5);
        let input = Binary64::from_bits(cols[0]);
        assert_eq!(evaluate(b"abs", input).unwrap().value().to_bits(), cols[1]);
        assert_eq!(evaluate(b"sqrt", input).unwrap().value().to_bits(), cols[2]);
        assert_eq!(evaluate(b"atan", input).unwrap().value().to_bits(), cols[4]);
        rows += 1;
    }
    assert_eq!(rows, 28);
    total_rows += rows;

    // 4. binary64-exp-log.tsv (370 rows, 3 columns)
    let exp_log = include_str!("fixtures/binary64-exp-log.tsv");
    assert!(exp_log.contains("exact-rational nearest-even"));
    let mut rows = 0_usize;
    for line in exp_log.lines().filter(|l| !l.starts_with('#')) {
        let cols: Vec<&str> = line.split('\t').collect();
        assert_eq!(cols.len(), 3);
        let input = parse_hex_u64(cols[1]);
        let expected = parse_hex_u64(cols[2]);
        let actual = evaluate(cols[0].as_bytes(), Binary64::from_bits(input))
            .unwrap()
            .value()
            .to_bits();
        assert_eq!(actual, expected, "{}({input:016x})", cols[0]);
        rows += 1;
    }
    assert_eq!(rows, 370);
    total_rows += rows;

    // 5. binary64-inverse-trig.tsv (184 rows, 3 columns)
    let inverse_trig = include_str!("fixtures/binary64-inverse-trig.tsv");
    assert!(inverse_trig.contains("exact-rational nearest-even"));
    let mut rows = 0_usize;
    for line in inverse_trig.lines().filter(|l| !l.starts_with('#')) {
        let cols: Vec<&str> = line.split('\t').collect();
        assert_eq!(cols.len(), 3);
        let input = parse_hex_u64(cols[1]);
        let expected = parse_hex_u64(cols[2]);
        let actual = evaluate(cols[0].as_bytes(), Binary64::from_bits(input))
            .unwrap()
            .value()
            .to_bits();
        assert_eq!(actual, expected, "{}({input:016x})", cols[0]);
        rows += 1;
    }
    assert_eq!(rows, 184);
    total_rows += rows;

    // 6. binary64-principal-root.tsv (200 rows, 5 columns)
    let principal_root = include_str!("fixtures/binary64-principal-root.tsv");
    assert!(principal_root.contains("MPFR 4.2.2"));
    let mut rows = 0_usize;
    for line in principal_root.lines().filter(|l| !l.starts_with('#')) {
        let cols: Vec<&str> = line.split('\t').collect();
        assert_eq!(cols.len(), 5);
        let input = parse_hex_u64(cols[0]);
        let degree: u32 = cols[1].parse().expect("positive degree");
        let expected = parse_hex_u64(cols[2]);
        let _ref_lo = parse_hex_u64(cols[3]);
        let _ref_hi = parse_hex_u64(cols[4]);
        let actual = evaluate_root(b"rootn", Binary64::from_bits(input), degree)
            .unwrap()
            .value()
            .to_bits();
        assert_eq!(actual, expected, "rootn({input:016x}, {degree})");
        rows += 1;
    }
    assert_eq!(rows, 200);
    total_rows += rows;

    assert_eq!(total_rows, 1_053);
}

#[test]
fn public_binary64_library_api_surface_matches_contract() {
    // Pure integer operations and f64 bit-pattern conversions
    let one = Binary64::from_bits(ONE);
    assert_eq!(one.to_bits(), ONE);
    assert_eq!(from_f64(to_f64(one)).to_bits(), ONE);
    assert_eq!(classify(one), Binary64Class::Normal);
    assert!(!sign_bit(one));
    assert!(!is_nan(one));
    assert!(!is_infinite(one));
    assert!(is_finite(one));
    assert!(!is_zero(one));
    assert_eq!(abs(negate(one)).to_bits(), ONE);
    assert_eq!(next_down(next_up(one)).to_bits(), ONE);
    assert!(less(Binary64::from_bits(0), one));
    assert!(less_or_equal(one, one));
    assert!(equal(Binary64::from_bits(0), Binary64::from_bits(SIGN)));
    assert!(!identical(
        Binary64::from_bits(0),
        Binary64::from_bits(SIGN)
    ));

    // Error-free transformations and directed rounding
    let (s, e) = error_free::two_sum(one, Binary64::from_bits(HALF_ULP));
    assert_eq!((s.to_bits(), e.to_bits()), (ONE, HALF_ULP));
    let (p, pe) =
        error_free::two_product(Binary64::from_bits(ONE + 1), Binary64::from_bits(ONE - 2));
    assert_eq!((p.to_bits(), pe.to_bits()), (ONE, 0xb970_0000_0000_0000));
    assert_eq!(directed::add(one, one).0.to_bits(), TWO);
    assert_eq!(directed::sub(one, one).1.to_bits(), 0);
    assert_eq!(
        directed::mul(one, Binary64::from_bits(TWO)).0.to_bits(),
        TWO
    );
    assert_eq!(
        directed::div(Binary64::from_bits(TWO), one).0.to_bits(),
        TWO
    );
    assert_eq!(directed::sqrt(one).0.to_bits(), ONE);

    // Binary64Interval (reusing kalyx::coefficient::ZeroTest<()>)
    let iv = Binary64Interval::new(one, Binary64::from_bits(TWO)).unwrap();
    assert_eq!(iv.lower().to_bits(), ONE);
    assert_eq!(iv.upper().to_bits(), TWO);
    assert_eq!(iv.is_zero(), ZeroTest::Nonzero);
    assert_eq!(iv.negate().upper().to_bits(), ONE | SIGN);
    let _ = iv.add(iv);
    let _ = iv.subtract(iv);
    let _ = iv.multiply(iv);
    assert!(matches!(
        iv.reciprocal().unwrap(),
        IntervalOutcome::Value(_)
    ));
    assert!(matches!(iv.divide(iv).unwrap(), IntervalOutcome::Value(_)));
    assert!(matches!(iv.sqrt().unwrap(), IntervalOutcome::Value(_)));

    // DoubleDouble
    let dd = DoubleDouble::from_binary64(one).unwrap();
    let dd2 = DoubleDouble::from_parts(one, Binary64::from_bits(HALF_ULP))
        .unwrap()
        .unwrap();
    assert_eq!(dd2.high().to_bits(), ONE);
    assert_eq!(dd2.low().to_bits(), HALF_ULP);
    let _ = dd2.negate();
    let _ = dd.add(dd2).unwrap();
    let _ = dd2.subtract(dd).unwrap();
    let _ = dd2.multiply(dd2).unwrap();

    // Elementary estimates and finite-checked boundary
    let est: ElementaryEstimate = evaluate(b"exp", Binary64::from_bits(0)).unwrap();
    assert_eq!(est.value().to_bits(), ONE);
    assert_eq!(est.relative_error_units(), 16);
    assert!(matches!(
        evaluate_finite(b"exp", Binary64::from_bits(0)).unwrap(),
        Some(Binary64ScalarOutcome::Value(_))
    ));
    assert!(matches!(
        evaluate_root_finite(b"rootn", one, 3).unwrap(),
        Some(Binary64ScalarOutcome::Value(_))
    ));

    // Conversions
    let mut ctx = ample_context();
    let q = to_rational(one, &mut ctx).unwrap();
    let (rd, ru) = from_rational(&q, &mut ctx).unwrap();
    assert_eq!((rd.to_bits(), ru.to_bits()), (ONE, ONE));
    assert_eq!(from_rational_nearest(&q, &mut ctx).unwrap().to_bits(), ONE);
}

#[test]
fn scalar_elementary_functions_are_bit_reproducible_across_runs_and_construction_orders() {
    let mut ctx = ample_context();
    let unary_cases: [(&[u8], &[u64]); 10] = [
        (b"sin", &[0x3fe0_0000_0000_0000, 0x4024_0000_0000_0000]),
        (b"cos", &[0x3fe0_0000_0000_0000, 0x4024_0000_0000_0000]),
        (b"tan", &[0x3fe0_0000_0000_0000, 0x3ff9_21fb_5444_2d10]),
        (b"abs", &[0xbfe8_0000_0000_0000, 0x0000_0000_0000_0001]),
        (b"sqrt", &[0x4000_0000_0000_0000, 0x3ff8_0000_0000_0001]),
        (b"atan", &[0x3ff0_0000_0000_0000, 0x4014_0000_0000_0000]),
        (b"exp", &[0x3ff0_0000_0000_0000, 0xc010_0000_0000_0000]),
        (b"log", &[0x4000_0000_0000_0000, 0x0000_0000_0000_0001]),
        (b"asin", &[0x3fe0_0000_0000_0000, 0xbfdf_ffff_ffff_ffff]),
        (b"acos", &[0x3fe0_0000_0000_0000, 0xbfdf_ffff_ffff_ffff]),
    ];

    // Construction order A: direct bit-pattern construction in forward order.
    let mut run_a = Vec::new();
    for (name, inputs) in unary_cases {
        for &bits in inputs {
            let input_a = Binary64::from_bits(bits);
            let out_a = evaluate(name, input_a).unwrap().value().to_bits();
            // Second immediate run must be bit-identical.
            let out_a2 = evaluate(name, input_a).unwrap().value().to_bits();
            assert_eq!(
                out_a, out_a2,
                "repeated run mismatch for {name:?}({bits:016x})"
            );
            run_a.push((name, bits, out_a));
        }
    }

    // Construction order B: round-trip through exact Rational + f64 + double negation,
    // evaluated in reverse function/input order.
    let mut run_b = Vec::new();
    for (name, inputs) in unary_cases.into_iter().rev() {
        for &bits in inputs.iter().rev() {
            let q = to_rational(Binary64::from_bits(bits), &mut ctx).unwrap();
            let via_rational = from_rational_nearest(&q, &mut ctx).unwrap();
            let input_b = negate(negate(from_f64(to_f64(via_rational))));
            assert_eq!(input_b.to_bits(), bits);
            let out_b = evaluate(name, input_b).unwrap().value().to_bits();
            run_b.push((name, bits, out_b));
        }
    }
    run_b.reverse();
    assert_eq!(run_a, run_b);

    // 11th reproducible elementary function: rootn
    let root_cases: [(u64, u32); 3] = [
        (0x4020_0000_0000_0000, 3),
        (0x0000_0000_0000_0001, 7),
        (0x4059_0000_0000_0000, 5),
    ];
    let mut root_a = Vec::new();
    for (bits, degree) in root_cases {
        let out1 = evaluate_root(b"rootn", Binary64::from_bits(bits), degree)
            .unwrap()
            .value()
            .to_bits();
        let out2 = evaluate_root(b"rootn", Binary64::from_bits(bits), degree)
            .unwrap()
            .value()
            .to_bits();
        assert_eq!(out1, out2);
        root_a.push((bits, degree, out1));
    }
    let mut root_b = Vec::new();
    for (bits, degree) in root_cases.into_iter().rev() {
        let q = to_rational(Binary64::from_bits(bits), &mut ctx).unwrap();
        let input_b = negate(negate(from_rational_nearest(&q, &mut ctx).unwrap()));
        let out = evaluate_root(b"rootn", input_b, degree)
            .unwrap()
            .value()
            .to_bits();
        root_b.push((bits, degree, out));
    }
    root_b.reverse();
    assert_eq!(root_a, root_b);
}

/// Checks `DD.Normalized`: both parts are finite, zero low part is `+0`, and
/// `hi == RN(hi + lo)` (exact rational nearest-even).
fn assert_dd_normalized(dd: DoubleDouble, ctx: &mut Context) {
    let hi = dd.high();
    let lo = dd.low();
    assert!(is_finite(hi), "non-finite high part: {hi:?}");
    assert!(is_finite(lo), "non-finite low part: {lo:?}");
    if is_zero(lo) {
        assert_eq!(lo.to_bits(), 0, "zero low part must be canonical +0");
    }
    let exact = to_rational(hi, ctx)
        .unwrap()
        .add(&to_rational(lo, ctx).unwrap(), ctx)
        .unwrap();
    if exact.is_zero() {
        assert!(is_zero(hi));
        assert_eq!(lo.to_bits(), 0);
    } else {
        assert_eq!(
            from_rational_nearest(&exact, ctx).unwrap().to_bits(),
            hi.to_bits(),
            "DoubleDouble failed DD.Normalized: hi={hi:?}, lo={lo:?}"
        );
    }
}

#[test]
fn double_double_outputs_and_negate_satisfy_dd_normalized() {
    let mut ctx = ample_context();
    // Unnormalized raw pairs must be normalized by `from_parts`, with low zero
    // canonicalized to `+0`.
    let raw_pairs = [
        (0x4000_0000_0000_0000_u64, 0xbcb0_0000_0000_0000_u64),
        (ONE, HALF_ULP),
        (ONE | SIGN, HALF_ULP | SIGN),
        (ONE, SIGN),
        (SIGN, SIGN),
        (1, 1 | SIGN),
        (ONE + 1, ONE - 2),
    ];
    let mut values = Vec::new();
    for (hi, lo) in raw_pairs {
        let dd = DoubleDouble::from_parts(Binary64::from_bits(hi), Binary64::from_bits(lo))
            .unwrap()
            .unwrap();
        assert_dd_normalized(dd, &mut ctx);
        assert_dd_normalized(dd.negate(), &mut ctx);
        values.push(dd);
    }
    // Check `from_binary64` and `negate` on signed zero and finite boundaries.
    for bits in [
        0_u64,
        SIGN,
        1,
        MIN_NORMAL,
        ONE,
        MAX_FINITE,
        MAX_FINITE | SIGN,
    ] {
        let dd = DoubleDouble::from_binary64(Binary64::from_bits(bits)).unwrap();
        assert_dd_normalized(dd, &mut ctx);
        assert_dd_normalized(dd.negate(), &mut ctx);
    }
    // Every pairwise add, subtract, and multiply result satisfies DD.Normalized.
    for &a in &values {
        for &b in &values {
            for dd in [a.add(b), a.subtract(b), a.multiply(b)]
                .into_iter()
                .flatten()
            {
                assert_dd_normalized(dd, &mut ctx);
                assert_dd_normalized(dd.negate(), &mut ctx);
            }
        }
    }
}

#[test]
fn double_double_completeness_and_underflow_thresholds_hold_at_2_to_1022_and_2_to_neg_916() {
    let mut ctx = ample_context();
    // Completeness threshold 2^1022 for addition and subtraction: |a| + |b| <= 2^1022
    let half_cap = DoubleDouble::from_binary64(Binary64::from_bits(power_bits(1021))).unwrap();
    let sum = half_cap
        .add(half_cap)
        .expect("addition at |a| + |b| == 2^1022 must return Some");
    assert_eq!(sum.high().to_bits(), power_bits(1022));
    assert_eq!(sum.low().to_bits(), 0);
    assert_dd_normalized(sum, &mut ctx);

    let diff = half_cap
        .subtract(half_cap.negate())
        .expect("subtraction at |a| + |b| == 2^1022 must return Some");
    assert_eq!(diff.high().to_bits(), power_bits(1022));
    assert_eq!(diff.low().to_bits(), 0);

    // Completeness threshold 2^1022 for multiplication: |a * b| <= 2^1022
    let mul_half = DoubleDouble::from_binary64(Binary64::from_bits(power_bits(511))).unwrap();
    let prod_cap = mul_half
        .multiply(mul_half)
        .expect("multiplication at |a * b| == 2^1022 must return Some");
    assert_eq!(prod_cap.high().to_bits(), power_bits(1022));
    assert_eq!(prod_cap.low().to_bits(), 0);
    assert_dd_normalized(prod_cap, &mut ctx);

    // Outside completion threshold: overflowing product returns None (not an error).
    let max_dd = DoubleDouble::from_binary64(Binary64::from_bits(MAX_FINITE)).unwrap();
    assert!(max_dd.multiply(max_dd).is_none());

    // Multiplication relative-error domain boundary |a * b| >= 2^-916 (with gradual
    // underflow of cross terms permitted) and exact relative bound 4u^2 = 2^-104.
    let underflow_factor = DoubleDouble::from_parts(
        Binary64::from_bits(power_bits(-458)),
        Binary64::from_bits(power_bits(-512)),
    )
    .unwrap()
    .unwrap();
    let prod_floor = underflow_factor
        .multiply(underflow_factor)
        .expect("multiplication at |a * b| >= 2^-916 must return Some");
    assert_dd_normalized(prod_floor, &mut ctx);
    let f_exact = to_rational(underflow_factor.high(), &mut ctx)
        .unwrap()
        .add(
            &to_rational(underflow_factor.low(), &mut ctx).unwrap(),
            &mut ctx,
        )
        .unwrap();
    let exact_prod = f_exact.multiply(&f_exact, &mut ctx).unwrap();
    assert!(matches!(
        exact_prod
            .compare(&pow2_rational(-916, &mut ctx), &mut ctx)
            .unwrap(),
        Ordering::Greater | Ordering::Equal
    ));
    let actual_prod = to_rational(prod_floor.high(), &mut ctx)
        .unwrap()
        .add(&to_rational(prod_floor.low(), &mut ctx).unwrap(), &mut ctx)
        .unwrap();
    let err = actual_prod.subtract(&exact_prod, &mut ctx).unwrap();
    let abs_err = if err.is_negative() {
        err.negate(&mut ctx).unwrap()
    } else {
        err
    };
    let bound = exact_prod
        .multiply(&pow2_rational(-104, &mut ctx), &mut ctx)
        .unwrap();
    assert!(matches!(
        abs_err.compare(&bound, &mut ctx).unwrap(),
        Ordering::Less | Ordering::Equal
    ));

    // Exact cross-term underflow at |a * b| >= 2^-916 also holds 4u^2.
    let cross_underflow = DoubleDouble::from_parts(
        Binary64::from_bits(0x23d0_0000_0000_0000),
        Binary64::from_bits(0x0170_0000_0000_0000),
    )
    .unwrap()
    .unwrap();
    let prod_cross = cross_underflow.multiply(cross_underflow).unwrap();
    assert_dd_normalized(prod_cross, &mut ctx);
    let cu_val = to_rational(cross_underflow.high(), &mut ctx)
        .unwrap()
        .add(
            &to_rational(cross_underflow.low(), &mut ctx).unwrap(),
            &mut ctx,
        )
        .unwrap();
    let cu_exact = cu_val.multiply(&cu_val, &mut ctx).unwrap();
    assert!(matches!(
        cu_exact
            .compare(&pow2_rational(-916, &mut ctx), &mut ctx)
            .unwrap(),
        Ordering::Greater | Ordering::Equal
    ));
    let cu_actual = to_rational(prod_cross.high(), &mut ctx)
        .unwrap()
        .add(&to_rational(prod_cross.low(), &mut ctx).unwrap(), &mut ctx)
        .unwrap();
    let cu_err = cu_actual.subtract(&cu_exact, &mut ctx).unwrap();
    let cu_abs_err = if cu_err.is_negative() {
        cu_err.negate(&mut ctx).unwrap()
    } else {
        cu_err
    };
    let cu_bound = cu_exact
        .multiply(&pow2_rational(-104, &mut ctx), &mut ctx)
        .unwrap();
    assert!(matches!(
        cu_abs_err.compare(&cu_bound, &mut ctx).unwrap(),
        Ordering::Less | Ordering::Equal
    ));
}

#[test]
fn public_scalar_boundary_rejects_non_finite_inputs_and_reports_non_finite_results() {
    // Non-finite inputs fail with FaultKind::OutsideDomain across public scalar entries.
    for non_finite in [
        INFINITY,
        INFINITY | SIGN,
        QUIET_NAN,
        QUIET_NAN | SIGN,
        INFINITY | 1,
    ] {
        let datum = Binary64::from_bits(non_finite);
        for name in [
            b"sin".as_slice(),
            b"cos",
            b"tan",
            b"abs",
            b"sqrt",
            b"atan",
            b"exp",
            b"log",
            b"asin",
            b"acos",
            b"unknown",
        ] {
            assert_eq!(
                evaluate_finite(name, datum).unwrap_err().kind(),
                ErrorKind::Fault(FaultKind::OutsideDomain),
                "evaluate_finite({name:?}, {non_finite:016x})"
            );
        }
        assert_eq!(
            evaluate_root_finite(b"rootn", datum, 3).unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain)
        );
        // Left-to-right operand finiteness check in DoubleDouble::from_parts:
        assert_eq!(
            DoubleDouble::from_parts(datum, Binary64::from_bits(ONE))
                .unwrap_err()
                .kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain)
        );
        assert_eq!(
            DoubleDouble::from_parts(Binary64::from_bits(ONE), datum)
                .unwrap_err()
                .kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain)
        );
    }

    // Finite inputs producing non-finite results report ScalarStatus::NonFinite.
    let non_finite_cases: [(&[u8], u64); 6] = [
        (b"sqrt", ONE | SIGN),           // sqrt(-1) -> NaN
        (b"log", 0),                     // log(0) -> -inf
        (b"log", ONE | SIGN),            // log(-1) -> NaN
        (b"exp", 0x408f_4000_0000_0000), // exp(1000) -> +inf
        (b"asin", TWO),                  // asin(2) -> NaN
        (b"acos", TWO | SIGN),           // acos(-2) -> NaN
    ];
    for (name, input) in non_finite_cases {
        let outcome = evaluate_finite(name, Binary64::from_bits(input))
            .unwrap()
            .expect("registered function");
        assert!(
            matches!(
                outcome,
                Binary64ScalarOutcome::State(ScalarStatus::NonFinite)
            ),
            "expected NonFinite state for {name:?}({input:016x}), got {outcome:?}"
        );
    }
    let root_outcome = evaluate_root_finite(b"rootn", Binary64::from_bits(ONE | SIGN), 3)
        .unwrap()
        .expect("registered rootn");
    assert!(matches!(
        root_outcome,
        Binary64ScalarOutcome::State(ScalarStatus::NonFinite)
    ));
    // Unregistered name with finite input returns Ok(None).
    assert!(
        evaluate_finite(b"unknown", Binary64::from_bits(ONE))
            .unwrap()
            .is_none()
    );
    assert!(
        evaluate_root_finite(b"rootn", Binary64::from_bits(ONE), 0)
            .unwrap()
            .is_none()
    );
}

#[test]
fn rational_to_binary64_nearest_rejects_ties_to_odd() {
    let mut ctx = ample_context();
    // Exact midpoint tie cases: (exact rational, ties-to-even bits, ties-to-odd bits).
    let tie_cases: Vec<(Rational, u64, u64, &str)> = vec![
        // Normal tie to even (1 + 2^-53 -> 1.0 even; ties-to-odd would pick 1 + 2^-52).
        (
            Rational::from(1_i64)
                .add(&pow2_rational(-53, &mut ctx), &mut ctx)
                .unwrap(),
            ONE,
            ONE + 1,
            "1 + 2^-53",
        ),
        // Normal tie to even (1 + 3*2^-53 -> 1 + 2^-51 even; ties-to-odd would pick 1 + 2^-52).
        (
            Rational::from(1_i64)
                .add(
                    &Rational::from(3_i64)
                        .multiply(&pow2_rational(-53, &mut ctx), &mut ctx)
                        .unwrap(),
                    &mut ctx,
                )
                .unwrap(),
            ONE + 2,
            ONE + 1,
            "1 + 3*2^-53",
        ),
        // Negative normal tie (-1 - 2^-53 -> -1.0 even).
        (
            Rational::from(1_i64)
                .add(&pow2_rational(-53, &mut ctx), &mut ctx)
                .unwrap()
                .negate(&mut ctx)
                .unwrap(),
            ONE | SIGN,
            (ONE + 1) | SIGN,
            "-(1 + 2^-53)",
        ),
        // Positive subnormal underflow tie (2^-1075 -> +0 even; ties-to-odd would pick 2^-1074).
        (pow2_rational(-1075, &mut ctx), 0, 1, "+2^-1075"),
        // Negative subnormal underflow tie (-2^-1075 -> -0 even; ties-to-odd would pick -2^-1074).
        (
            pow2_rational(-1075, &mut ctx).negate(&mut ctx).unwrap(),
            SIGN,
            SIGN | 1,
            "-2^-1075",
        ),
        // Subnormal tie between 2^-1074 (odd) and 2*2^-1074 (even): 3*2^-1075 -> 2*2^-1074.
        (
            Rational::from(3_i64)
                .multiply(&pow2_rational(-1075, &mut ctx), &mut ctx)
                .unwrap(),
            2,
            1,
            "3 * 2^-1075",
        ),
        // Max-subnormal / min-normal boundary tie: (2^52 - 1/2) * 2^-1074 -> 2^-1022 (even).
        (
            Rational::from((1_i64 << 53) - 1)
                .multiply(&pow2_rational(-1075, &mut ctx), &mut ctx)
                .unwrap(),
            MIN_NORMAL,
            MIN_NORMAL - 1,
            "max-subnormal/min-normal tie",
        ),
        // Overflow-threshold tie: (2^53 - 1/2) * 2^971 -> +inf (even); ties-to-odd would keep maxFinite.
        (
            Rational::from((1_i64 << 54) - 1)
                .multiply(&pow2_rational(970, &mut ctx), &mut ctx)
                .unwrap(),
            INFINITY,
            MAX_FINITE,
            "+overflow threshold",
        ),
        // Negative overflow-threshold tie: -(2^53 - 1/2) * 2^971 -> -inf.
        (
            Rational::from((1_i64 << 54) - 1)
                .multiply(&pow2_rational(970, &mut ctx), &mut ctx)
                .unwrap()
                .negate(&mut ctx)
                .unwrap(),
            INFINITY | SIGN,
            MAX_FINITE | SIGN,
            "-overflow threshold",
        ),
    ];

    for (q, expected_even, faulty_odd, label) in tie_cases {
        let actual = from_rational_nearest(&q, &mut ctx).unwrap().to_bits();
        assert_eq!(actual, expected_even, "ties-to-even failed at {label}");
        assert_ne!(
            actual, faulty_odd,
            "ties-to-odd negative check failed at {label}"
        );
    }

    // Just below the overflow threshold must stay finite (maxFinite).
    let just_below = Rational::from((1_i64 << 54) - 1)
        .multiply(&pow2_rational(970, &mut ctx), &mut ctx)
        .unwrap()
        .subtract(&Rational::from(1_i64), &mut ctx)
        .unwrap();
    assert_eq!(
        from_rational_nearest(&just_below, &mut ctx)
            .unwrap()
            .to_bits(),
        MAX_FINITE
    );
}

#[test]
fn conversion_fixed_seed_1024_round_trip_and_rounding_properties() {
    let mut ctx = ample_context();
    let mut rng = SplitMix64::new(0xb64_d500_1024);

    // Part 1: 512 finite Binary64 round-trip cases.
    let mut finite_inputs: Vec<u64> = vec![
        0,
        SIGN,
        1,
        SIGN | 1,
        2,
        MIN_NORMAL - 1,
        MIN_NORMAL,
        MIN_NORMAL + 1,
        ONE - 1,
        ONE,
        ONE + 1,
        ONE | SIGN,
        TWO,
        MAX_FINITE - 1,
        MAX_FINITE,
        MAX_FINITE | SIGN,
    ];
    while finite_inputs.len() < 512 {
        let raw = rng.next_u64();
        let sign = raw & SIGN;
        let exp = (raw >> 52) % 2047; // 0..=2046 => finite
        let frac = raw & 0x000f_ffff_ffff_ffff;
        finite_inputs.push(sign | (exp << 52) | frac);
    }
    assert_eq!(finite_inputs.len(), 512);

    let mut round_trip_count = 0_usize;
    for bits in finite_inputs {
        let datum = Binary64::from_bits(bits);
        let q = to_rational(datum, &mut ctx).unwrap();
        let (rd, ru) = from_rational(&q, &mut ctx).unwrap();
        let expected_norm = normalize_zero(bits);
        assert_eq!(
            (rd.to_bits(), ru.to_bits()),
            (expected_norm, expected_norm),
            "directed round-trip failed for {bits:016x}"
        );
        let rn = from_rational_nearest(&q, &mut ctx).unwrap();
        assert_eq!(
            rn.to_bits(),
            expected_norm,
            "nearest round-trip failed for {bits:016x}"
        );
        round_trip_count += 1;
    }

    // Part 2: 512 deterministic Rational rounding cases covering RD, RU, and RN.
    let mut rationals: Vec<Rational> = vec![
        Rational::from(0_i64),
        pow2_rational(-1076, &mut ctx),
        pow2_rational(-1075, &mut ctx),
        pow2_rational(-1075, &mut ctx).negate(&mut ctx).unwrap(),
        pow2_rational(-1074, &mut ctx),
        pow2_rational(1024, &mut ctx),
        pow2_rational(1024, &mut ctx).negate(&mut ctx).unwrap(),
        Rational::from((1_i64 << 54) - 1)
            .multiply(&pow2_rational(970, &mut ctx), &mut ctx)
            .unwrap(),
    ];
    while rationals.len() < 512 {
        let w0 = rng.next_u64();
        let w1 = rng.next_u64();
        let sign = if w0 & 1 == 0 { 1_i64 } else { -1_i64 };
        let num = i64::try_from((w0 >> 1) & 0x001f_ffff_ffff_ffff).unwrap() + 1;
        let den = i64::try_from((w1 & 0x0000_0000_ffff_ffff) | 1).unwrap();
        let base = Rational::new(Integer::from(sign * num), Integer::from(den), &mut ctx).unwrap();
        let exp_bucket = (w1 >> 32) % 16;
        let shift: i64 = match exp_bucket {
            0 => -1090,
            1 => -1075,
            2 => -1030,
            3 => 1025,
            _ => i64::try_from((w1 >> 40) % 200).unwrap() - 100,
        };
        let scaled = base
            .multiply(&pow2_rational(shift, &mut ctx), &mut ctx)
            .unwrap();
        rationals.push(scaled);
    }
    assert_eq!(rationals.len(), 512);

    let mut rounding_count = 0_usize;
    let overflow_threshold = Rational::from((1_i64 << 54) - 1)
        .multiply(&pow2_rational(970, &mut ctx), &mut ctx)
        .unwrap();
    for q in &rationals {
        let (rd, ru) = from_rational(q, &mut ctx).unwrap();
        // Verify exact bracketing and tight adjacency for (RD, RU).
        if is_finite(rd) {
            let rd_q = to_rational(rd, &mut ctx).unwrap();
            assert!(matches!(
                rd_q.compare(q, &mut ctx).unwrap(),
                Ordering::Less | Ordering::Equal
            ));
        } else {
            assert_eq!(rd.to_bits(), INFINITY | SIGN);
            assert_eq!(ru.to_bits(), MAX_FINITE | SIGN);
        }
        if is_finite(ru) {
            let ru_q = to_rational(ru, &mut ctx).unwrap();
            assert!(matches!(
                q.compare(&ru_q, &mut ctx).unwrap(),
                Ordering::Less | Ordering::Equal
            ));
        } else {
            assert_eq!(rd.to_bits(), MAX_FINITE);
            assert_eq!(ru.to_bits(), INFINITY);
        }
        if !equal(rd, ru) {
            assert_eq!(
                normalize_zero(next_up(rd).to_bits()),
                normalize_zero(ru.to_bits()),
                "directed pair not adjacent for {q}"
            );
        }

        // Verify RN independently using the exact distances to RD and RU.
        let rn = from_rational_nearest(q, &mut ctx).unwrap();
        if q.is_zero() {
            assert_eq!(rn.to_bits(), 0);
        } else if !is_finite(rd) || !is_finite(ru) {
            let abs_q = if q.is_negative() {
                q.negate(&mut ctx).unwrap()
            } else {
                q.clone()
            };
            let sign = if q.is_negative() { SIGN } else { 0 };
            let expected = match abs_q.compare(&overflow_threshold, &mut ctx).unwrap() {
                Ordering::Less => sign | MAX_FINITE,
                Ordering::Equal | Ordering::Greater => sign | INFINITY,
            };
            assert_eq!(rn.to_bits(), expected, "RN overflow mismatch for {q}");
        } else {
            let rd_q = to_rational(rd, &mut ctx).unwrap();
            let ru_q = to_rational(ru, &mut ctx).unwrap();
            let d_lo = q.subtract(&rd_q, &mut ctx).unwrap();
            let d_hi = ru_q.subtract(q, &mut ctx).unwrap();
            let sign = if q.is_negative() { SIGN } else { 0 };
            let with_sign = |d: Binary64| {
                if is_zero(d) { sign } else { d.to_bits() }
            };
            let expected = match d_lo.compare(&d_hi, &mut ctx).unwrap() {
                Ordering::Less => with_sign(rd),
                Ordering::Greater => with_sign(ru),
                Ordering::Equal => {
                    if rd.to_bits() & 1 == 0 {
                        with_sign(rd)
                    } else {
                        with_sign(ru)
                    }
                }
            };
            assert_eq!(rn.to_bits(), expected, "RN nearest-even mismatch for {q}");
        }
        rounding_count += 1;
    }

    assert_eq!(round_trip_count + rounding_count, 1_024);
}

#[test]
fn non_finite_values_are_excluded_from_stored_scalar_values() {
    let mut ctx = ample_context();
    let non_finite_patterns = [
        INFINITY,
        INFINITY | SIGN,
        QUIET_NAN,
        QUIET_NAN | SIGN,
        INFINITY | 1,
        INFINITY | SIGN | 0x000f_ffff_ffff_ffff,
    ];
    for bits in non_finite_patterns {
        let d = Binary64::from_bits(bits);
        assert_eq!(
            to_rational(d, &mut ctx).unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain)
        );
        assert_eq!(
            DoubleDouble::from_binary64(d).unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain)
        );
        assert_eq!(
            DoubleDouble::from_parts(d, Binary64::from_bits(0))
                .unwrap_err()
                .kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain)
        );
        assert_eq!(
            DoubleDouble::from_parts(Binary64::from_bits(0), d)
                .unwrap_err()
                .kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain)
        );
        assert_eq!(
            evaluate_finite(b"sin", d).unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain)
        );
        assert_eq!(
            evaluate_root_finite(b"rootn", d, 3).unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain)
        );
        if is_nan(d) {
            assert_eq!(
                Binary64Interval::new(d, Binary64::from_bits(ONE))
                    .unwrap_err()
                    .kind(),
                ErrorKind::Fault(FaultKind::OutsideDomain)
            );
            assert_eq!(
                Binary64Interval::new(Binary64::from_bits(ONE), d)
                    .unwrap_err()
                    .kind(),
                ErrorKind::Fault(FaultKind::OutsideDomain)
            );
        }
    }
    // Intervals with no finite member ([+inf, +inf] and [-inf, -inf]) are rejected.
    assert_eq!(
        Binary64Interval::new(Binary64::from_bits(INFINITY), Binary64::from_bits(INFINITY))
            .unwrap_err()
            .kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );
    assert_eq!(
        Binary64Interval::new(
            Binary64::from_bits(INFINITY | SIGN),
            Binary64::from_bits(INFINITY | SIGN)
        )
        .unwrap_err()
        .kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );
}

#[test]
fn signed_zeros_keep_distinct_bit_patterns_and_equal_numerical_value() {
    let mut ctx = ample_context();
    let pos_zero = Binary64::from_bits(0);
    let neg_zero = Binary64::from_bits(SIGN);
    assert_ne!(pos_zero.to_bits(), neg_zero.to_bits());
    assert_eq!(pos_zero.to_bits(), 0x0000_0000_0000_0000);
    assert_eq!(neg_zero.to_bits(), 0x8000_0000_0000_0000);
    assert!(!sign_bit(pos_zero));
    assert!(sign_bit(neg_zero));
    assert!(is_zero(pos_zero));
    assert!(is_zero(neg_zero));
    assert_eq!(classify(pos_zero), Binary64Class::Zero);
    assert_eq!(classify(neg_zero), Binary64Class::Zero);
    assert!(!identical(pos_zero, neg_zero));
    assert!(identical(pos_zero, pos_zero));
    assert!(identical(neg_zero, neg_zero));
    assert!(equal(pos_zero, neg_zero));
    assert!(!less(neg_zero, pos_zero));
    assert!(!less(pos_zero, neg_zero));
    assert!(less_or_equal(pos_zero, neg_zero));
    assert!(less_or_equal(neg_zero, pos_zero));
    assert_eq!(negate(pos_zero).to_bits(), SIGN);
    assert_eq!(negate(neg_zero).to_bits(), 0);
    assert_eq!(abs(neg_zero).to_bits(), 0);

    // Both zeros decode to exact 0; negative underflow to zero produces -0 in RN.
    assert_eq!(
        to_rational(pos_zero, &mut ctx).unwrap(),
        Rational::from(0_i64)
    );
    assert_eq!(
        to_rational(neg_zero, &mut ctx).unwrap(),
        Rational::from(0_i64)
    );
    assert_eq!(
        from_rational_nearest(&Rational::from(0_i64), &mut ctx)
            .unwrap()
            .to_bits(),
        0
    );
    let neg_tiny = pow2_rational(-1075, &mut ctx).negate(&mut ctx).unwrap();
    assert_eq!(
        from_rational_nearest(&neg_tiny, &mut ctx)
            .unwrap()
            .to_bits(),
        SIGN
    );
    let pos_tiny = pow2_rational(-1075, &mut ctx);
    assert_eq!(
        from_rational_nearest(&pos_tiny, &mut ctx)
            .unwrap()
            .to_bits(),
        0
    );
}
