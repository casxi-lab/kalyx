//! Differential tests of dyadic rounding and comparison against general
//! integer division and exact cross-multiplication.

use super::*;
use crate::Limits;
use crate::context::CancelFlag;
use crate::number::Integer;

fn context() -> Context {
    Context::new(Limits::new(), CancelFlag::new())
}

const MODES: [Rounding; 5] = [
    Rounding::NearestEven,
    Rounding::Down,
    Rounding::Up,
    Rounding::TowardZero,
    Rounding::AwayFromZero,
];

/// Reference rounding that uses general integer division without the
/// power-of-two bit-shift fast path.
fn round_general(
    q: &Rational,
    bits: u32,
    mode: Rounding,
    context: &mut Context,
) -> Result<Rational> {
    precision_bits(bits, context)?;
    validate_rational(q, context)?;
    if q.is_zero() {
        return Ok(Rational::from(0_i64));
    }
    let absolute = q.abs_unchecked();
    let floor = floor_log2(&absolute, context)?;
    let exponent = floor - (bits as i64 - 1);
    let shift = magnitude(exponent) as usize;
    let (numerator, denominator) = if exponent < 0 {
        (
            absolute.numerator().shl_bits(shift),
            absolute.denominator().clone(),
        )
    } else {
        (
            absolute.numerator().clone(),
            absolute.denominator().shl_bits(shift),
        )
    };
    let (mut significand, remainder) = numerator.div_rem_general(&denominator)?;
    let up = if remainder.is_zero() {
        false
    } else {
        match mode {
            Rounding::NearestEven => {
                let twice = remainder.shl_bits(1);
                match twice.cmp(&denominator) {
                    Ordering::Greater => true,
                    Ordering::Equal => significand.is_odd(),
                    Ordering::Less => false,
                }
            }
            Rounding::Down => q.is_negative(),
            Rounding::Up => q.is_positive(),
            Rounding::TowardZero => false,
            Rounding::AwayFromZero => true,
        }
    };
    if up {
        significand = significand.increment();
    }
    if q.is_negative() {
        significand = significand.negated();
    }
    let result = if exponent >= 0 {
        Rational::from(significand.shl_bits(shift))
    } else {
        Rational::dyadic_unchecked(significand, shift as u64)
    };
    Ok(result)
}

#[test]
fn shifted_rounding_matches_general_division() {
    let mut state = 0x0D1A_D1C5_u64;
    let mut next = || {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        state >> 11
    };
    for _ in 0..3000 {
        let mut numerator = Integer::from(next() % 100_000);
        for _ in 0..next() % 3 {
            let shifted = numerator.shl_bits(53);
            numerator = shifted.add(&Integer::from(next()), &mut context()).unwrap();
        }
        if next().is_multiple_of(2) {
            numerator = numerator.negated();
        }
        let exponent = [0u64, 1, 5, 31, 64, 97, 200][(next() % 7) as usize];
        let value = Rational::dyadic_unchecked(numerator, exponent);
        let bits = [1u32, 2, 3, 24, 53, 64, 113][(next() % 7) as usize];
        for mode in MODES {
            let shifted = round(&value, bits, mode, &mut context()).unwrap();
            let divided = round_general(&value, bits, mode, &mut context()).unwrap();
            assert_eq!(
                (shifted.numerator(), shifted.denominator()),
                (divided.numerator(), divided.denominator()),
                "{value} at {bits} bits, {mode}"
            );
            assert!(shifted.denominator().is_positive());
            let reduced = Rational::new(
                shifted.numerator().clone(),
                shifted.denominator().clone(),
                &mut context(),
            )
            .unwrap();
            assert_eq!(shifted, reduced);
        }
    }
}

#[test]
fn canonical_and_compare_agree_with_general_reduction() {
    let ctx = &mut context();
    for (numerator, denominator) in [(6i64, 8i64), (-10, 4), (0, 16), (7, 1), (9, 12), (-5, 3)] {
        let rational =
            Rational::new(Integer::from(numerator), Integer::from(denominator), ctx).unwrap();
        let value = canonical(&rational, ctx).unwrap();
        assert_eq!(
            (value.numerator(), value.denominator()),
            (rational.numerator(), rational.denominator())
        );
        assert!(value.denominator().is_positive());
    }
    let pairs = [
        (1i64, 2i64),
        (3, 8),
        (-3, 8),
        (5, 1),
        (0, 1),
        (2, 3),
        (-7, 5),
    ];
    let values: Vec<Rational> = pairs
        .iter()
        .map(|&(n, d)| Rational::new(Integer::from(n), Integer::from(d), ctx).unwrap())
        .collect();
    for (i, a) in values.iter().enumerate() {
        for (j, b) in values.iter().enumerate() {
            let (na, da) = pairs[i];
            let (nb, db) = pairs[j];
            let expected =
                (i128::from(na) * i128::from(db)).cmp(&(i128::from(nb) * i128::from(da)));
            assert_eq!(compare(a, b, ctx).unwrap(), expected);
        }
    }
}
