//! Explicit conversions between binary64 values/enclosures and exact rationals
//! or rational enclosures.
//!
//! Every comparison is exact. Rational-to-format rounding searches the ordered
//! finite positive bit patterns using exact integer and rational arithmetic,
//! with zero floating-point operations or platform text conversions, covering
//! subnormals, normal values, midpoint ties, and overflow thresholds uniformly.

use std::cmp::Ordering;

use super::double_double::DoubleDouble;
use super::interval::Binary64Interval;
use super::{Binary64, INFINITY, MAGNITUDE, MIN_NORMAL, SIGN, is_finite, sign_bit};
use crate::number::{Integer, Rational};
use crate::numerical::{RealBall, canonical, compare};
use crate::{Context, Error, FaultKind, LimitField, Result};

const MAX_FINITE: u64 = INFINITY - 1;
const FRACTION: u64 = 0x000f_ffff_ffff_ffff;

/// Decodes a finite datum exactly, checking `max_integer_bits` before the
/// integer shift and charging work before allocation. Both signed zeros decode
/// to zero.
pub fn to_rational(value: Binary64, context: &mut Context) -> Result<Rational> {
    context.charge(1)?;
    if !is_finite(value) {
        return Err(Error::new(
            FaultKind::OutsideDomain,
            None,
            "non-finite binary64 value has no rational value",
        ));
    }
    let field = (value.bits >> 52) & 0x7ff;
    let fraction = value.bits & FRACTION;
    let (significand, exponent) = if field == 0 {
        (fraction, -1074_i64)
    } else {
        (fraction | (1_u64 << 52), field as i64 - 1075)
    };
    if significand == 0 {
        return Ok(Rational::from(0_i64));
    }
    let bits = u64::from(64 - significand.leading_zeros());
    let required = if exponent >= 0 {
        bits + exponent as u64
    } else {
        bits.max(
            exponent
                .unsigned_abs()
                .saturating_sub(u64::from(significand.trailing_zeros()))
                + 1,
        )
    };
    context.check(LimitField::IntegerBits, required)?;
    context.charge(required.saturating_add(1))?;
    let integer = Integer::from(significand);
    let rational = if exponent >= 0 {
        Rational::from(integer.shl_bits(exponent as usize))
    } else {
        Rational::dyadic_unchecked(integer, exponent.unsigned_abs())
    };
    Ok(if sign_bit(value) {
        rational.negated_unchecked()
    } else {
        rational
    })
}

/// Finds the largest nonnegative finite pattern `lower <= MAX_FINITE` with
/// `to_rational(lower) <= magnitude`, returning `(lower, exact_match)`.
fn bracket_positive_magnitude(magnitude: &Rational, context: &mut Context) -> Result<(u64, bool)> {
    let mut lower = 0_u64;
    let mut upper = MAX_FINITE;
    while lower < upper {
        let middle = lower + (upper - lower).div_ceil(2);
        let candidate = to_rational(Binary64 { bits: middle }, context)?;
        match compare(&candidate, magnitude, context)? {
            Ordering::Greater => upper = middle - 1,
            Ordering::Less | Ordering::Equal => lower = middle,
        }
    }
    let floor = to_rational(Binary64 { bits: lower }, context)?;
    let exact = compare(&floor, magnitude, context)? == Ordering::Equal;
    Ok((lower, exact))
}

/// The two outward directed roundings `(RD, RU)` of a rational to the binary64
/// format, with zero endpoints normalized to `+0`. Every search iteration
/// charges through exact decoding and comparison before narrowing the candidate
/// range.
pub fn from_rational(value: &Rational, context: &mut Context) -> Result<(Binary64, Binary64)> {
    let value = canonical(value, context)?;
    if value.is_zero() {
        return Ok((Binary64 { bits: 0 }, Binary64 { bits: 0 }));
    }
    let negative = value.is_negative();
    let magnitude = value.abs_unchecked();
    let (lower, exact) = bracket_positive_magnitude(&magnitude, context)?;
    let ceiling = if exact {
        lower
    } else if lower == MAX_FINITE {
        INFINITY
    } else {
        lower + 1
    };
    let (down, up) = if negative {
        (ceiling | SIGN, lower | SIGN)
    } else {
        (lower, ceiling)
    };
    // A directed result can be -0; interval endpoints store +0 instead.
    Ok((
        Binary64 {
            bits: if down & MAGNITUDE == 0 { 0 } else { down },
        },
        Binary64 {
            bits: if up & MAGNITUDE == 0 { 0 } else { up },
        },
    ))
}

/// Rounds an exact rational to the nearest binary64 datum with ties to even
/// (`RN`).
///
/// Exact zero returns `+0`; nonzero values that underflow to zero preserve
/// their own sign (`-0` for negative underflow, `+0` for positive underflow);
/// values at or above the overflow threshold `(2^53 - 1/2) * 2^971` return the
/// infinity of their sign.
pub fn from_rational_nearest(value: &Rational, context: &mut Context) -> Result<Binary64> {
    let value = canonical(value, context)?;
    if value.is_zero() {
        return Ok(Binary64 { bits: 0 });
    }
    let negative = value.is_negative();
    let sign = if negative { SIGN } else { 0 };
    let magnitude = value.abs_unchecked();
    let (lower, exact) = bracket_positive_magnitude(&magnitude, context)?;
    if exact {
        return Ok(Binary64 { bits: sign | lower });
    }
    // `lower` and `lower + 1` (or `2^1024` when `lower == MAX_FINITE`) are
    // adjacent representable values whose exact midpoint is
    // `(2 * sig + 1) * 2^(exp - 1)`, already in lowest terms because the
    // numerator is odd.
    let (sig, exp) = if lower < MIN_NORMAL {
        (lower, -1074_i64)
    } else {
        (
            (1_u64 << 52) | (lower & FRACTION),
            ((lower >> 52) as i64) - 1075,
        )
    };
    let mid_sig = (sig << 1) | 1;
    let mid_exp = exp - 1;
    let sig_bits = u64::from(64 - mid_sig.leading_zeros());
    let required = if mid_exp >= 0 {
        sig_bits + mid_exp as u64
    } else {
        sig_bits.max(mid_exp.unsigned_abs() + 1)
    };
    context.check(LimitField::IntegerBits, required)?;
    context.charge(required.saturating_add(1))?;
    let midpoint = if mid_exp >= 0 {
        Rational::from(Integer::from(mid_sig).shl_bits(mid_exp as usize))
    } else {
        Rational::dyadic_unchecked(Integer::from(mid_sig), mid_exp.unsigned_abs())
    };
    let upper_bits = if lower == MAX_FINITE {
        INFINITY
    } else {
        lower + 1
    };
    let chosen = match compare(&magnitude, &midpoint, context)? {
        Ordering::Less => lower,
        Ordering::Greater => upper_bits,
        Ordering::Equal => {
            if lower & 1 == 0 {
                lower
            } else {
                upper_bits
            }
        }
    };
    Ok(Binary64 {
        bits: sign | chosen,
    })
}

impl Binary64Interval {
    /// Encloses a crate-internal [`RealBall`] by exact directed rounding of
    /// each endpoint.
    #[cfg_attr(
        not(test),
        expect(
            dead_code,
            reason = "RealBall bridge remains crate-internal until the numerical evaluation entry exposes RealBall"
        )
    )]
    pub(crate) fn from_real_ball(value: &RealBall, context: &mut Context) -> Result<Self> {
        value.storage_cost(context)?;
        let lower = from_rational(value.lower(), context)?.0;
        let upper = from_rational(value.upper(), context)?.1;
        Self::new(lower, upper)
    }

    /// Converts bounded endpoints exactly before outward rounding to the
    /// requested rational precision. Unbounded sides cannot enter a finite
    /// rational enclosure.
    #[cfg_attr(
        not(test),
        expect(
            dead_code,
            reason = "RealBall bridge remains crate-internal until the numerical evaluation entry exposes RealBall"
        )
    )]
    pub(crate) fn to_real_ball(self, bits: u32, context: &mut Context) -> Result<RealBall> {
        context.charge(1)?;
        if !is_finite(self.lower()) || !is_finite(self.upper()) {
            return Err(Error::new(
                FaultKind::OutsideDomain,
                None,
                "unbounded binary64 interval has no finite rational enclosure",
            ));
        }
        let lower = to_rational(self.lower(), context)?;
        let upper = to_rational(self.upper(), context)?;
        RealBall::from_bounds(&lower, &upper, bits, context)
    }
}

impl DoubleDouble {
    /// Explicitly encloses this approximation's exact pair value in a
    /// crate-internal [`RealBall`]. It does not certify the original operation
    /// that produced the approximation. Exact rational decoding, addition, and
    /// outward rounding share the request context.
    #[cfg_attr(
        not(test),
        expect(
            dead_code,
            reason = "RealBall bridge remains crate-internal until the numerical evaluation entry exposes RealBall"
        )
    )]
    pub(crate) fn to_real_ball(self, bits: u32, context: &mut Context) -> Result<RealBall> {
        let hi = to_rational(self.high(), context)?;
        let lo = to_rational(self.low(), context)?;
        let value = hi.add(&lo, context)?;
        RealBall::from_rational(&value, bits, context)
    }
}
