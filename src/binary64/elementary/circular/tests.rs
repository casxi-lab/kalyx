//! Acceptance tests for circular scalar kernels (sin, cos, tan) and
//! reciprocal-pi range reduction.

use num_bigint::BigInt;
use num_rational::BigRational as BigRat;
use num_traits::{One, Signed, Zero};

use super::TWO_OVER_PI;
use crate::binary64::elementary::evaluate;
use crate::binary64::{Binary64, is_nan};
use crate::context::CancelFlag;
use crate::numerical::RealBall;
use crate::test_support::binary64::{Datum, decode, from_big, power_of_two, to_big};
use crate::{Context, Limits};

const SIGN: u64 = 1 << 63;
const ONE: u64 = 0x3ff0_0000_0000_0000;
const INF: u64 = 0x7ff0_0000_0000_0000;
const TINY: u64 = 0x3e40_0000_0000_0000;
const FUNCTIONS: [(&[u8], u8); 3] = [(b"sin", 16), (b"cos", 16), (b"tan", 40)];

fn actual(name: &[u8], bits: u64, target: u8) -> u64 {
    let estimate = evaluate(name, Binary64::from_bits(bits)).unwrap();
    assert_eq!(estimate.relative_error_units(), target);
    estimate.value().to_bits()
}

fn rational(raw: u64) -> BigRat {
    match decode(raw) {
        Datum::Finite(value) => value,
        Datum::Zero { .. } => BigRat::zero(),
        _ => panic!("expected finite datum {raw:016x}"),
    }
}

fn assert_bound(value: &BigRat, reference: &BigRat, units: u8) {
    let relative = BigRat::from_integer(units.into()) * power_of_two(-53);
    assert!((value - reference).abs() <= relative * reference.abs());
}

#[test]
fn circular_slots_propagate_nonfinite_and_both_zero_signs() {
    for (name, units) in FUNCTIONS {
        for input in [INF, SIGN | INF, INF | 1, SIGN | INF | 42] {
            assert!(is_nan(Binary64::from_bits(actual(name, input, units))));
        }
        for zero in [0, SIGN] {
            assert_eq!(
                actual(name, zero, units),
                if name == b"cos" { ONE } else { zero }
            );
        }
    }
}

#[test]
fn circular_sequence_bits_and_reference_endpoints_cover_reduction_boundaries() {
    let fixture = include_str!("../../../../tests/fixtures/binary64-circular.tsv");
    let mut rows = 0;
    for line in fixture.lines().filter(|l| !l.starts_with('#')) {
        let fields: Vec<_> = line
            .split('\t')
            .map(|v| u64::from_str_radix(v, 16).unwrap())
            .collect();
        assert_eq!(fields.len(), 10);
        for (i, (name, units)) in FUNCTIONS.into_iter().enumerate() {
            let output = actual(name, fields[0], units);
            assert_eq!(output, fields[1 + i], "{name:?}, {:016x}", fields[0]);
            let negative = actual(name, fields[0] | SIGN, units);
            assert_eq!(
                negative,
                if name == b"cos" {
                    output
                } else {
                    output ^ SIGN
                }
            );
            if fields[0] > TINY {
                let lower = rational(fields[4 + 2 * i]);
                let upper = rational(fields[5 + 2 * i]);
                assert!(lower <= upper);
                assert_bound(&rational(output), &lower, units);
                assert_bound(&rational(output), &upper, units);
            }
        }
        rows += 1;
    }
    assert_eq!(rows, 231);
}

#[test]
fn circular_tiny_results_meet_bounds_on_256_bit_dyadic_references() {
    let mut rows = 0;
    for line in include_str!("../../../../tests/fixtures/binary64-circular-tiny.tsv")
        .lines()
        .filter(|l| !l.starts_with('#'))
    {
        let mut fields = line.split('\t');
        let input = u64::from_str_radix(fields.next().unwrap(), 16).unwrap();
        assert!(input <= TINY);
        for (name, units) in FUNCTIONS {
            let value = rational(actual(name, input, units));
            for _ in 0..2 {
                let (n, e) = fields.next().unwrap().split_once('@').unwrap();
                let reference =
                    BigRat::from_integer(BigInt::parse_bytes(n.as_bytes(), 16).unwrap())
                        * power_of_two(e.parse().unwrap());
                assert_bound(&value, &reference, units);
            }
        }
        assert!(fields.next().is_none());
        rows += 1;
    }
    assert_eq!(rows, 40);
}

#[test]
fn circular_returns_meet_independent_real_ball_reference() {
    let mut ctx = Context::new(
        Limits::new()
            .with_max_work(100_000_000)
            .with_max_integer_bits(32_768),
        CancelFlag::new(),
    );
    for bits in [
        0x3fd0_0000_0000_0000,
        0x3fe0_0000_0000_0001,
        0x3ff9_21fb_5444_2d18,
        0x4009_21fb_5444_2d18,
        0x4012_d97c_7f33_21d2,
        0x4030_0000_0000_0000,
    ] {
        let x = from_big(&rational(bits));
        let point = RealBall::from_rational(&x, 192, &mut ctx).unwrap();
        for (name, units) in FUNCTIONS {
            let reference = match name {
                b"sin" => point.enclose_sin(192, 256, &mut ctx),
                b"cos" => point.enclose_cos(192, 256, &mut ctx),
                _ => point.enclose_tan(192, 256, &mut ctx),
            }
            .unwrap()
            .into_value()
            .unwrap();
            let y = rational(actual(name, bits, units));
            assert_bound(&y, &to_big(reference.lower()), units);
            assert_bound(&y, &to_big(reference.upper()), units);
        }
    }
}

fn table() -> BigInt {
    TWO_OVER_PI
        .iter()
        .rev()
        .fold(BigInt::zero(), |acc, &word| (acc << 64) + word)
}

/// Integer interval for 2^1632 * atan(1/b), using the alternating series.
fn scaled_atan(b: u32, scale: &BigInt) -> (BigInt, BigInt) {
    let mut power = BigInt::from(b);
    let mut sum = BigInt::zero();
    let mut j = 0_u32;
    loop {
        let term = scale / (&power * (2 * j + 1));
        if term.is_zero() {
            let error = BigInt::from(j + 1);
            return (&sum - &error, sum + error);
        }
        if j & 1 == 0 {
            sum += term;
        } else {
            sum -= term;
        }
        power *= b * b;
        j += 1;
    }
}

#[test]
fn reciprocal_pi_table_is_between_exact_machin_series_bounds() {
    let scale = BigInt::one() << 1632;
    let (a, b) = scaled_atan(5, &scale);
    let (c, d) = scaled_atan(239, &scale);
    let pi_lo = 16 * a - 4 * d;
    let pi_hi = 16 * b - 4 * c;
    let unit: BigInt = scale << 1601;
    let table = table();
    assert!(&table * pi_hi < unit);
    assert!((table + 1) * pi_lo > unit);
}

#[test]
fn all_exponent_bands_separate_quadrants_and_the_nearest_multiple_of_half_pi() {
    let c = table();
    let max = BigInt::from((1_u64 << 53) - 1);
    for exponent in -53..=971 {
        let d = BigInt::one() << ((1599 - exponent) as usize);
        let (mut a, mut b) = (c.clone(), d.clone());
        let (mut pp, mut p) = (BigInt::zero(), BigInt::one());
        let (mut qq, mut q) = (BigInt::one(), BigInt::zero());
        while q <= 2 * &max {
            assert!(!b.is_zero());
            let quotient = &a / &b;
            (pp, p) = (p.clone(), &quotient * &p + pp);
            (qq, q) = (q.clone(), &quotient * &q + qq);
            (a, b) = (b.clone(), a % b);
        }
        assert_eq!((&p * qq - pp * &q).abs(), BigInt::one());
        let loss = &max * ((&c * &q - p * &d).abs() + &q);
        assert!(((&d - loss) << 72) > d * q, "exponent {exponent}");
    }
}
