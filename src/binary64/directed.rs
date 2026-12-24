//! Outward rounding from rounding to nearest, without changing the hardware
//! rounding direction. The operands of these helpers are endpoints of valid
//! intervals: neither is NaN, multiplication excludes zero times infinity,
//! division excludes a zero divisor and two infinities, and square root takes
//! a nonnegative operand whose zero is positive.
//!
//! The helpers reach the operations of the primitive module and `two_sum` only
//! through the six private functions at the top of this file. Each of these is
//! one call with the same operands in the same order, and holds no other code,
//! so that a proof target can cut its boundary at this file.

use super::{
    Binary64, error_free::two_sum, is_finite, is_infinite, is_zero, negate, next_down, next_up,
    primitive, sign_bit,
};

/// Calls `primitive::add`: the rounding to nearest of `a + b`.
fn nearest_add(a: Binary64, b: Binary64) -> Binary64 {
    primitive::add(a, b)
}

/// Calls `primitive::mul`: the rounding to nearest of `a * b`.
fn nearest_mul(a: Binary64, b: Binary64) -> Binary64 {
    primitive::mul(a, b)
}

/// Calls `primitive::div`: the rounding to nearest of `a / b`.
fn nearest_div(a: Binary64, b: Binary64) -> Binary64 {
    primitive::div(a, b)
}

/// Calls `primitive::sqrt`: the rounding to nearest of the square root of `a`.
fn nearest_sqrt(a: Binary64) -> Binary64 {
    primitive::sqrt(a)
}

/// Calls `primitive::fma`: the rounding to nearest of `a * b + c`, with one
/// rounding.
fn nearest_fma(a: Binary64, b: Binary64, c: Binary64) -> Binary64 {
    primitive::fma(a, b, c)
}

/// Calls `two_sum`: the rounding to nearest of `a + b` and its error.
fn sum_and_error(a: Binary64, b: Binary64) -> (Binary64, Binary64) {
    two_sum(a, b)
}

/// The two directed roundings when finite operands overflow the nearest
/// rounding. Exactly one endpoint is infinite.
fn overflow(value: Binary64) -> (Binary64, Binary64) {
    if sign_bit(value) {
        (value, next_up(value))
    } else {
        (next_down(value), value)
    }
}

/// Moves only the endpoints whose oriented error is negative. Reading the
/// sign bit, including that of negative zero, is essential under underflow.
fn residuals(value: Binary64, down: Binary64, up: Binary64) -> (Binary64, Binary64) {
    (
        if sign_bit(down) {
            next_down(value)
        } else {
            value
        },
        if sign_bit(up) { next_up(value) } else { value },
    )
}

/// Directed sum. The non-finite-error corner of TwoSum widens each endpoint
/// by one neighbour; every other finite sum gives the exact directed pair.
pub fn add(a: Binary64, b: Binary64) -> (Binary64, Binary64) {
    if !is_finite(a) || !is_finite(b) {
        let value = nearest_add(a, b);
        return (value, value);
    }
    let (value, error) = sum_and_error(a, b);
    if is_infinite(value) {
        return overflow(value);
    }
    if !is_finite(error) {
        return (next_down(value), next_up(value));
    }
    (
        if sign_bit(error) {
            next_down(value)
        } else {
            value
        },
        if !sign_bit(error) && !is_zero(error) {
            next_up(value)
        } else {
            value
        },
    )
}

/// Directed difference, with the same one-step corner as a sum.
pub fn sub(a: Binary64, b: Binary64) -> (Binary64, Binary64) {
    add(a, negate(b))
}

/// Directed product. The two fused residuals are oppositely oriented; an
/// exact zero residual has positive sign, even for a negative zero product.
pub fn mul(a: Binary64, b: Binary64) -> (Binary64, Binary64) {
    let value = nearest_mul(a, b);
    if !is_finite(a) || !is_finite(b) {
        return (value, value);
    }
    if is_infinite(value) {
        return overflow(value);
    }
    residuals(
        value,
        nearest_fma(a, b, negate(value)),
        nearest_fma(negate(a), b, value),
    )
}

/// Directed quotient, formed directly rather than through a rounded
/// reciprocal. A negative divisor is changed to a positive one exactly.
pub fn div(a: Binary64, b: Binary64) -> (Binary64, Binary64) {
    let (a, b) = if sign_bit(b) {
        (negate(a), negate(b))
    } else {
        (a, b)
    };
    let value = nearest_div(a, b);
    if !is_finite(a) || !is_finite(b) {
        return (value, value);
    }
    if is_infinite(value) {
        return overflow(value);
    }
    residuals(
        value,
        nearest_fma(negate(value), b, a),
        nearest_fma(value, b, negate(a)),
    )
}

/// Directed square root. Interval endpoints normalize a zero operand to +0,
/// which makes an exact zero residual have positive sign in both orientations.
pub fn sqrt(a: Binary64) -> (Binary64, Binary64) {
    let value = nearest_sqrt(a);
    if !is_finite(a) {
        return (value, value);
    }
    residuals(
        value,
        nearest_fma(negate(value), value, a),
        nearest_fma(value, value, negate(a)),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_support::binary64::{
        Mode, exact_add, exact_div, exact_mul, exact_sqrt, exact_sub, rounded,
    };
    use std::hint::black_box;

    const MIN_SUBNORMAL: u64 = 0x0000_0000_0000_0001;
    const ONE: u64 = 0x3ff0_0000_0000_0000;
    const MAX_FINITE: u64 = 0x7fef_ffff_ffff_ffff;
    const NEG_MAX_FINITE: u64 = 0xffef_ffff_ffff_ffff;
    const INFINITY: u64 = 0x7ff0_0000_0000_0000;
    const NEG_INFINITY: u64 = 0xfff0_0000_0000_0000;

    fn datum(bits: u64) -> Binary64 {
        Binary64::from_bits(black_box(bits))
    }

    fn bits_of(pair: (Binary64, Binary64)) -> (u64, u64) {
        (pair.0.to_bits(), pair.1.to_bits())
    }

    #[test]
    fn directed_add_and_sub_match_oracle_including_overflow_and_twosum_corner() {
        let cases = [
            (ONE, 0x3ca0_0000_0000_0000),            // 1 + 2^-53 (tie)
            (ONE, 0x3ca8_0000_0000_0000),            // 1 + 3*2^-54
            (MAX_FINITE, 0x7c90_0000_0000_0000),     // positive overflow
            (NEG_MAX_FINITE, 0xfc90_0000_0000_0000), // negative overflow
            (INFINITY, ONE),
            (NEG_INFINITY, ONE),
        ];
        for (a, b) in cases {
            let exact = exact_add(a, b);
            assert_eq!(
                bits_of(add(datum(a), datum(b))),
                (rounded(&exact, Mode::Down), rounded(&exact, Mode::Up)),
                "directed::add({a:016x}, {b:016x})"
            );
            let exact_diff = exact_sub(a, b);
            assert_eq!(
                bits_of(sub(datum(a), datum(b))),
                (
                    rounded(&exact_diff, Mode::Down),
                    rounded(&exact_diff, Mode::Up)
                ),
                "directed::sub({a:016x}, {b:016x})"
            );
        }
        // TwoSum non-finite error corner: widens one step outward around s.
        let (a, b) = (0xfca8_0000_0000_0000, MAX_FINITE);
        assert_eq!(
            bits_of(add(datum(a), datum(b))),
            (0x7fef_ffff_ffff_fffd, MAX_FINITE)
        );
    }

    #[test]
    fn directed_mul_handles_negative_zero_residuals_overflow_and_infinity() {
        let cases = [
            (0x3fef_ffff_ffff_ffff, MIN_SUBNORMAL), // residual rounds to -0
            (0x1e60_0000_0000_0000, 0x1e50_0000_0000_0000), // 2^-1075 underflow
            (MAX_FINITE, 0x4000_0000_0000_0000),    // positive overflow
            (NEG_MAX_FINITE, 0x4000_0000_0000_0000), // negative overflow
            (INFINITY, ONE),
            (NEG_INFINITY, ONE),
        ];
        for (a, b) in cases {
            let exact = exact_mul(a, b);
            assert_eq!(
                bits_of(mul(datum(a), datum(b))),
                (rounded(&exact, Mode::Down), rounded(&exact, Mode::Up)),
                "directed::mul({a:016x}, {b:016x})"
            );
        }
    }

    #[test]
    fn directed_div_and_sqrt_match_oracle_with_negative_divisor_and_specials() {
        let div_cases = [
            (ONE, 0x4008_0000_0000_0000),                   // 1 / 3
            (ONE, 0xc008_0000_0000_0000),                   // 1 / -3 (negative divisor)
            (0x4008_0000_0000_0000, 0x4008_0000_0000_0000), // 3 / 3 = 1 exact
            (MAX_FINITE, 0x3fe0_0000_0000_0000),            // overflow
            (MIN_SUBNORMAL, 0x4000_0000_0000_0000),         // 2^-1075 underflow
            (ONE, INFINITY),
            (INFINITY, ONE),
        ];
        for (a, b) in div_cases {
            let exact = exact_div(a, b);
            assert_eq!(
                bits_of(div(datum(a), datum(b))),
                (rounded(&exact, Mode::Down), rounded(&exact, Mode::Up)),
                "directed::div({a:016x}, {b:016x})"
            );
        }

        let sqrt_cases = [
            0_u64,
            MIN_SUBNORMAL,
            ONE,
            0x4000_0000_0000_0000, // 2
            0x4010_0000_0000_0000, // 4
            MAX_FINITE,
            INFINITY,
        ];
        for a in sqrt_cases {
            let exact = exact_sqrt(a);
            assert_eq!(
                bits_of(sqrt(datum(a))),
                (rounded(&exact, Mode::Down), rounded(&exact, Mode::Up)),
                "directed::sqrt({a:016x})"
            );
        }
    }
}
