//! Scalar estimates of a principal root with an explicitly supplied degree.

use super::super::normalize::normalize_positive;
use super::super::{Binary64, abs, is_nan, primitive, sign_bit};
use super::exp_log::{exp, log, scale_power_of_two};
use super::{ElementaryEstimate, ONE};

const LOG_TWO: Binary64 = Binary64 {
    bits: 0x3fe6_2e42_fefa_39ef,
};
const INFINITY: u64 = 0x7ff0_0000_0000_0000;
const NAN: Binary64 = Binary64 {
    bits: 0x7ff8_0000_0000_0000,
};

/// Exact binary64 encoding for every 32-bit unsigned integer.
fn integer(value: u32) -> Binary64 {
    if value == 0 {
        return Binary64::from_bits(0);
    }
    let exponent = 31 - value.leading_zeros();
    let fraction = u64::from(value ^ (1 << exponent)) << (52 - exponent);
    Binary64::from_bits((u64::from(1023 + exponent) << 52) | fraction)
}

pub(super) fn estimate(argument: Binary64, degree: u32) -> Option<ElementaryEstimate> {
    match degree {
        0 => None,
        1 => Some(ElementaryEstimate {
            value: argument,
            relative_error_units: 0,
        }),
        2 => Some(ElementaryEstimate {
            value: primitive::sqrt(argument),
            relative_error_units: 1,
        }),
        _ => Some(ElementaryEstimate {
            value: principal_root(argument, degree),
            relative_error_units: 32,
        }),
    }
}

/// For degree >= 3 the positive finite result is always normal.
fn principal_root(argument: Binary64, degree: u32) -> Binary64 {
    let magnitude = abs(argument).bits;
    if is_nan(argument) {
        return argument;
    }
    if magnitude == 0 {
        return if degree % 2 == 1 {
            argument
        } else {
            Binary64::from_bits(0)
        };
    }
    if sign_bit(argument) {
        return NAN;
    }
    if magnitude == INFINITY || argument.bits == ONE.bits {
        return argument;
    }
    let (mantissa, exponent) = normalize_positive(argument);
    let divisor = i64::from(degree);
    let quotient = i64::from(exponent).div_euclid(divisor);
    let remainder = i64::from(exponent).rem_euclid(divisor) as u32;
    let n = integer(degree);
    let weight = primitive::div(integer(remainder), n);
    let reduced = primitive::fma(weight, LOG_TWO, primitive::div(log(mantissa), n));
    scale_power_of_two(exp(reduced), quotient as i32)
}
