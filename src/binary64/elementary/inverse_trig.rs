//! Fixed-operation principal arcsine and arccosine estimates.

use super::super::MIN_NORMAL;
use super::{Binary64, HALF_PI, ONE, abs, atan, negate, primitive, sign_bit};

const PI: Binary64 = Binary64 {
    bits: 0x4009_21fb_5444_2d18,
};
const QUIET_NAN: Binary64 = Binary64 {
    bits: 0x7ff8_0000_0000_0000,
};

/// Principal arcsine. Reduce the magnitude by the half-angle identity and
/// restore the sign after doubling the angle.
pub(super) fn asin(argument: Binary64) -> Binary64 {
    let x = abs(argument);
    if x.bits > ONE.bits {
        return QUIET_NAN; // Includes both infinities and every NaN.
    }
    if x.bits <= 0x3e40_0000_0000_0000 {
        return argument; // |x| <= 2^-27, including signed zeros and subnormals.
    }
    let magnitude = if x.bits == ONE.bits {
        HALF_PI
    } else {
        // The single rounding of 1 - x*x preserves the residual near one.
        let radicand = primitive::fma(negate(x), x, ONE);
        let denominator = primitive::add(ONE, primitive::sqrt(radicand));
        let angle = atan(primitive::div(x, denominator));
        primitive::add(angle, angle)
    };
    if sign_bit(argument) {
        negate(magnitude)
    } else {
        magnitude
    }
}

/// Principal arccosine. Compute the acute angle directly on [0, 1] to avoid
/// cancellation near one. Reflect it into the second quadrant for x < 0.
pub(super) fn acos(argument: Binary64) -> Binary64 {
    let x = abs(argument);
    if x.bits > ONE.bits {
        return QUIET_NAN;
    }
    if x.bits < MIN_NORMAL {
        return HALF_PI;
    }
    if x.bits == ONE.bits {
        return if sign_bit(argument) {
            PI
        } else {
            Binary64::from_bits(0)
        };
    }
    let ratio = primitive::div(primitive::sub(ONE, x), primitive::add(ONE, x));
    let angle = atan(primitive::sqrt(ratio));
    let acute = primitive::add(angle, angle);
    if sign_bit(argument) {
        primitive::sub(PI, acute)
    } else {
        acute
    }
}
