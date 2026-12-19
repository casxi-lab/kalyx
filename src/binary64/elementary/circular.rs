//! Fixed-point quadrant reduction and fixed-order sine, cosine, and tangent
//! kernels.

use super::super::{Binary64, abs, is_nan, negate, primitive, sign_bit};
use super::{HALF_PI, ONE};

// Little-endian limbs of floor(2^1600 * 2/pi). The range-reduction tests
// verify the table, quadrant selection, and separation from a zero residual.
const TWO_OVER_PI: [u64; 25] = [
    0x60e2_7bc0_8c6b_47c4,
    0x0606_1556_ca73_a8c9,
    0x8dff_d880_4d73_2731,
    0x6599_855f_14a0_6840,
    0xa9e3_9161_5ee6_1b08,
    0xf0cf_bc20_9af4_361d,
    0x5603_3046_fc7b_6bab,
    0x6bfb_5fb1_1f8d_5d08,
    0x3d07_39f7_8a52_92ea,
    0x7527_bac7_ebe5_f17b,
    0x4f46_3f66_9e5f_ea2d,
    0x6d36_7ecf_27cb_09b7,
    0xef2f_118b_5a0a_6d1f,
    0x1ff8_97ff_de05_980f,
    0x9c84_5f8b_bdf9_283b,
    0x3991_d639_8353_39f4,
    0xe99c_7026_b45f_7e41,
    0xe882_35f5_2ebb_4484,
    0xfe1d_eb1c_b129_a73e,
    0x0649_2eea_09d1_921c,
    0xb724_6e3a_424d_d2e0,
    0xfe51_63ab_debb_c561,
    0xdb62_9599_3c43_9041,
    0xfc27_57d1_f534_ddc0,
    0xa2f9_836e_4e44_1529,
];
const SIN: [u64; 10] = [
    0x3ff0_0000_0000_0000,
    0xbfc5_5555_5555_5555,
    0x3f81_1111_1111_1111,
    0xbf2a_01a0_1a01_a01a,
    0x3ec7_1de3_a556_c734,
    0xbe5a_e645_67f5_44e4,
    0x3de6_1246_13a8_6d09,
    0xbd6a_e7f3_e733_b81f,
    0x3ce9_52c7_7030_ad4a,
    0xbc62_f49b_4681_4157,
];
const COS: [u64; 11] = [
    0x3ff0_0000_0000_0000,
    0xbfe0_0000_0000_0000,
    0x3fa5_5555_5555_5555,
    0xbf56_c16c_16c1_6c17,
    0x3efa_01a0_1a01_a01a,
    0xbe92_7e4f_b778_9f5c,
    0x3e21_eed8_eff8_d898,
    0xbda9_3974_a8c0_7c9d,
    0x3d2a_e7f3_e733_b81f,
    0xbca6_8278_63b9_7d97,
    0x3c1e_542b_a402_0225,
];

/// Returns the 64 product bits starting at `start`, filling above the top with zero.
fn word(product: &[u64; 26], start: usize) -> u64 {
    let index = start / 64;
    let offset = start % 64;
    let low = product[index] >> offset;
    if offset == 0 || index + 1 == product.len() {
        low
    } else {
        low | (product[index + 1] << (64 - offset))
    }
}

/// Rounds magnitude / 2^128 to nearest, ties to even.
fn fraction(magnitude: u128) -> Binary64 {
    if magnitude == 0 {
        return Binary64::from_bits(0);
    }
    let zeros = magnitude.leading_zeros();
    let aligned = magnitude << zeros;
    let significand = (aligned >> 75) as u64;
    let tail = aligned & ((1_u128 << 75) - 1);
    let half = 1_u128 << 74;
    let rounded = significand + u64::from(tail > half || (tail == half && significand & 1 != 0));
    Binary64::from_bits(((1021 - u64::from(zeros)) << 52) + rounded)
}

/// The input is positive and finite. For magnitudes above one half, retain the
/// quadrant and the first 128 fractional product bits using one fixed limb pass.
fn reduce(x: Binary64) -> (u8, Binary64) {
    if x.bits <= 0x3fe0_0000_0000_0000 {
        return (0, x);
    }
    let significand = (1_u64 << 52) | (x.bits & 0x000f_ffff_ffff_ffff);
    let mut product = [0_u64; 26];
    let mut carry = 0_u128;
    let mut i = 0;
    while i < TWO_OVER_PI.len() {
        let wide = u128::from(significand) * u128::from(TWO_OVER_PI[i]) + carry;
        product[i] = wide as u64;
        carry = wide >> 64;
        i += 1;
    }
    product[i] = carry as u64;
    let start = 2675 - (x.bits >> 52) as usize;
    let integer = word(&product, start) as u8 & 3;
    let high = word(&product, start - 64);
    let low = word(&product, start - 128);
    let bits = (u128::from(high) << 64) | u128::from(low);
    let above_half = high >> 63 != 0;
    let magnitude = fraction(if above_half { !bits } else { bits });
    let residual = primitive::mul(magnitude, HALF_PI);
    if above_half {
        ((integer + 1) & 3, negate(residual))
    } else {
        (integer, residual)
    }
}

fn polynomial(square: Binary64, coefficients: &[u64]) -> Binary64 {
    let mut i = coefficients.len() - 1;
    let mut value = Binary64::from_bits(coefficients[i]);
    while i != 0 {
        i -= 1;
        value = primitive::fma(value, square, Binary64::from_bits(coefficients[i]));
    }
    value
}

pub(super) fn sin_cos(argument: Binary64) -> (Binary64, Binary64) {
    if is_nan(argument) {
        return (argument, argument);
    }
    let x = abs(argument);
    if x.bits == 0x7ff0_0000_0000_0000 {
        let nan = Binary64::from_bits(0x7ff8_0000_0000_0000);
        return (nan, nan);
    }
    if x.bits <= 0x3e40_0000_0000_0000 {
        return (argument, ONE);
    }
    let (quadrant, angle) = reduce(x);
    let square = primitive::mul(angle, angle);
    let s = primitive::mul(angle, polynomial(square, &SIN));
    let c = polynomial(square, &COS);
    let (sine, cosine) = match quadrant {
        0 => (s, c),
        1 => (c, negate(s)),
        2 => (negate(s), negate(c)),
        _ => (negate(c), s),
    };
    (
        if sign_bit(argument) {
            negate(sine)
        } else {
            sine
        },
        cosine,
    )
}

pub(super) fn tangent(argument: Binary64) -> Binary64 {
    let (sine, cosine) = sin_cos(argument);
    primitive::div(sine, cosine)
}

#[cfg(test)]
mod tests;
