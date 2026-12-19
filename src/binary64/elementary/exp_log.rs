//! Fixed-operation exponential and natural logarithm estimates.

use super::super::normalize::normalize_positive;
use super::super::{Binary64, abs, is_nan, primitive, sign_bit};

const SIGN: u64 = 0x8000_0000_0000_0000;
const FRACTION: u64 = 0x000f_ffff_ffff_ffff;
const INFINITY: u64 = 0x7ff0_0000_0000_0000;
const ONE: Binary64 = Binary64 {
    bits: 0x3ff0_0000_0000_0000,
};
const TWO: Binary64 = Binary64 {
    bits: 0x4000_0000_0000_0000,
};
const LN2_HI: Binary64 = Binary64 {
    bits: 0x3fe6_2e42_0000_0000,
};
const LN2_LO: Binary64 = Binary64 {
    bits: 0x3e9f_df47_3de6_af28,
};
const INV_LN2: Binary64 = Binary64 {
    bits: 0x3ff7_1547_652b_82fe,
};
const SQRT2_SPLIT: u64 = 0x3ff6_a09e_667f_3bcd;
const LAST_FINITE_EXP_INPUT: u64 = 0x4086_2e42_fefa_39ef;
const FIRST_ZERO_EXP_INPUT: u64 = 0xc087_4910_d52d_3052;

// Nearest-even values of 1/k! for k = 0, ..., 18.
const EXP_COEFFICIENTS: [u64; 19] = [
    0x3ff0_0000_0000_0000,
    0x3ff0_0000_0000_0000,
    0x3fe0_0000_0000_0000,
    0x3fc5_5555_5555_5555,
    0x3fa5_5555_5555_5555,
    0x3f81_1111_1111_1111,
    0x3f56_c16c_16c1_6c17,
    0x3f2a_01a0_1a01_a01a,
    0x3efa_01a0_1a01_a01a,
    0x3ec7_1de3_a556_c734,
    0x3e92_7e4f_b778_9f5c,
    0x3e5a_e645_67f5_44e4,
    0x3e21_eed8_eff8_d898,
    0x3de6_1246_13a8_6d09,
    0x3da9_3974_a8c0_7c9d,
    0x3d6a_e7f3_e733_b81f,
    0x3d2a_e7f3_e733_b81f,
    0x3ce9_52c7_7030_ad4a,
    0x3ca6_8278_63b9_7d97,
];

// Nearest-even values of 1/(2k+1) for k = 0, ..., 11.
const LOG_COEFFICIENTS: [u64; 12] = [
    0x3ff0_0000_0000_0000,
    0x3fd5_5555_5555_5555,
    0x3fc9_9999_9999_999a,
    0x3fc2_4924_9249_2492,
    0x3fbc_71c7_1c71_c71c,
    0x3fb7_45d1_745d_1746,
    0x3fb3_b13b_13b1_3b14,
    0x3fb1_1111_1111_1111,
    0x3fae_1e1e_1e1e_1e1e,
    0x3faa_f286_bca1_af28,
    0x3fa8_6186_1861_8618,
    0x3fa6_42c8_590b_2164,
];

/// Encodes an integer of magnitude at most 1075 exactly, without a float cast.
fn small_integer(value: i32) -> Binary64 {
    if value == 0 {
        return Binary64::from_bits(0);
    }
    let negative = value < 0;
    let mut significand = if negative {
        (-value) as u64
    } else {
        value as u64
    };
    let mut exponent = 1075_u64;
    while significand < (1_u64 << 52) {
        significand <<= 1;
        exponent -= 1;
    }
    Binary64::from_bits(
        (if negative { SIGN } else { 0 }) | (exponent << 52) | (significand & FRACTION),
    )
}

/// Rounds a finite datum of magnitude below 2048 to an integer, ties to even.
fn nearest_small_integer(value: Binary64) -> i32 {
    let magnitude = abs(value).bits;
    if magnitude < 0x3fe0_0000_0000_0000 {
        return 0;
    }
    // The caller bounds the exponent field to 1022..=1033, so 42 <= shift <= 53.
    let shift = 1075 - (magnitude >> 52);
    let significand = (1_u64 << 52) | (magnitude & FRACTION);
    let result = round_shift(significand, shift as u32) as i32;
    if sign_bit(value) { -result } else { result }
}

/// Rounds a positive significand divided by 2^shift, for 1 <= shift <= 53.
fn round_shift(significand: u64, shift: u32) -> u64 {
    let truncated = significand >> shift;
    let remainder = significand & ((1_u64 << shift) - 1);
    let midpoint = 1_u64 << (shift - 1);
    if remainder > midpoint || (remainder == midpoint && truncated & 1 != 0) {
        truncated + 1
    } else {
        truncated
    }
}

/// Scales a positive normal datum by an exact power of two. Subnormal results
/// are rounded directly from its integer significand, with no double rounding.
pub(super) fn scale_power_of_two(value: Binary64, power: i32) -> Binary64 {
    let exponent = (value.bits >> 52) as i32 + power;
    let fraction = value.bits & FRACTION;
    if exponent >= 2047 {
        return Binary64::from_bits(INFINITY);
    }
    if exponent > 0 {
        return Binary64::from_bits(((exponent as u64) << 52) | fraction);
    }
    let shift = (1 - exponent) as u32;
    if shift > 53 {
        return Binary64::from_bits(0);
    }
    // A carry to bit 52 is exactly the encoding of the smallest normal datum.
    Binary64::from_bits(round_shift((1_u64 << 52) | fraction, shift))
}

pub(super) fn exp(argument: Binary64) -> Binary64 {
    if is_nan(argument) {
        return argument;
    }
    if !sign_bit(argument) && argument.bits > LAST_FINITE_EXP_INPUT {
        return Binary64::from_bits(INFINITY);
    }
    if sign_bit(argument) && argument.bits >= FIRST_ZERO_EXP_INPUT {
        return Binary64::from_bits(0);
    }
    let k = nearest_small_integer(primitive::mul(argument, INV_LN2));
    let negative_k = small_integer(-k);
    let reduced = primitive::fma(
        negative_k,
        LN2_LO,
        primitive::fma(negative_k, LN2_HI, argument),
    );
    let mut index = EXP_COEFFICIENTS.len() - 1;
    let mut polynomial = Binary64::from_bits(EXP_COEFFICIENTS[index]);
    while index > 0 {
        index -= 1;
        polynomial = primitive::fma(
            polynomial,
            reduced,
            Binary64::from_bits(EXP_COEFFICIENTS[index]),
        );
    }
    scale_power_of_two(polynomial, k)
}

pub(super) fn log(argument: Binary64) -> Binary64 {
    if is_nan(argument) {
        return argument;
    }
    let magnitude = abs(argument).bits;
    if magnitude == 0 {
        return Binary64::from_bits(SIGN | INFINITY);
    }
    if sign_bit(argument) {
        return Binary64::from_bits(0x7ff8_0000_0000_0000);
    }
    if magnitude == INFINITY {
        return argument;
    }
    if argument.bits == ONE.bits {
        return Binary64::from_bits(0);
    }
    let (mut mantissa, mut exponent) = normalize_positive(argument);
    if mantissa.bits >= SQRT2_SPLIT {
        mantissa = Binary64::from_bits(mantissa.bits - (1_u64 << 52));
        exponent += 1;
    }
    let s = primitive::div(primitive::sub(mantissa, ONE), primitive::add(mantissa, ONE));
    let square = primitive::mul(s, s);
    let mut index = LOG_COEFFICIENTS.len() - 1;
    let mut polynomial = Binary64::from_bits(LOG_COEFFICIENTS[index]);
    while index > 0 {
        index -= 1;
        polynomial = primitive::fma(
            polynomial,
            square,
            Binary64::from_bits(LOG_COEFFICIENTS[index]),
        );
    }
    let reduced_log = primitive::mul(primitive::mul(TWO, s), polynomial);
    let k = small_integer(exponent);
    primitive::fma(k, LN2_HI, primitive::fma(k, LN2_LO, reduced_log))
}
