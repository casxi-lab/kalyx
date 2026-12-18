//! Binary64 data as IEEE 754 bit patterns and integer operations on them.
//!
//! A datum is held as its 64-bit pattern in [`Binary64`]. Every operation of
//! the path on `f64` values lives in [`primitive`]. Everything in this file is
//! pure integer code on the bits: classification, sign bit, negation, absolute
//! value, neighbours, comparisons, and value identity. The error-free
//! transformations of [`error_free`], the directed-rounding helpers of
//! [`directed`], and the positive finite normalization of [`normalize`] build
//! on [`Binary64`] and [`primitive`]. The rules are stated in
//! `docs/components/binary64/contract.md`.
//!
//! Scalar operations take their operands by value and no request context. A NaN
//! is distinguished only as NaN: no function reads its sign or payload, and a
//! NaN returned by a scalar function may have any NaN bit pattern.
#![cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the binary64 path is crate-internal until its callers use it"
    )
)]

pub(crate) mod directed;
pub(crate) mod error_free;
pub(crate) mod normalize;
pub(crate) mod primitive;
#[cfg(test)]
mod tests;

use std::fmt;

/// Bit 63, the sign bit.
const SIGN: u64 = 0x8000_0000_0000_0000;
/// The low 63 bits: the exponent and fraction fields.
const MAGNITUDE: u64 = 0x7fff_ffff_ffff_ffff;
/// The magnitude of the infinities; larger magnitudes are NaN.
const INFINITY: u64 = 0x7ff0_0000_0000_0000;
/// The magnitude of the smallest normal value, 2^-1022; smaller nonzero
/// magnitudes are subnormal.
const MIN_NORMAL: u64 = 0x0010_0000_0000_0000;

/// A binary64 datum, held as its IEEE 754 bit pattern: the sign in bit 63, an
/// 11-bit exponent field and a 52-bit fraction field.
///
/// The type has no equality and no order: equal patterns are neither the
/// numerical equality of `equal`, under which -0 = +0, nor the identity of
/// `identical`, under which every NaN is identical to every other.
#[derive(Clone, Copy)]
pub(crate) struct Binary64 {
    bits: u64,
}

impl Binary64 {
    /// The datum with the bit pattern `bits`.
    pub(crate) fn from_bits(bits: u64) -> Self {
        Binary64 { bits }
    }

    /// The bit pattern of the datum.
    pub(crate) fn to_bits(self) -> u64 {
        self.bits
    }
}

/// Shows the bit pattern as 16 hexadecimal digits.
impl fmt::Debug for Binary64 {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "{:016x}", self.bits)
    }
}

/// The class of a datum.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Binary64Class {
    /// +0 or -0.
    Zero,
    /// A nonzero value below 2^-1022 in magnitude: exponent field 0.
    Subnormal,
    /// Exponent field 1 to 2046.
    Normal,
    /// +inf or -inf: exponent field 2047 and fraction 0.
    Infinite,
    /// Exponent field 2047 and a nonzero fraction.
    Nan,
}

/// The class of `a`, from its magnitude bits.
pub(crate) fn classify(a: Binary64) -> Binary64Class {
    let magnitude = a.bits & MAGNITUDE;
    if magnitude == 0 {
        Binary64Class::Zero
    } else if magnitude < MIN_NORMAL {
        Binary64Class::Subnormal
    } else if magnitude < INFINITY {
        Binary64Class::Normal
    } else if magnitude == INFINITY {
        Binary64Class::Infinite
    } else {
        Binary64Class::Nan
    }
}

/// Whether the sign bit of `a` is set. For a NaN the bit carries no meaning.
pub(crate) fn sign_bit(a: Binary64) -> bool {
    a.bits & SIGN != 0
}

/// Whether `a` is NaN.
pub(crate) fn is_nan(a: Binary64) -> bool {
    a.bits & MAGNITUDE > INFINITY
}

/// Whether `a` is +inf or -inf.
pub(crate) fn is_infinite(a: Binary64) -> bool {
    a.bits & MAGNITUDE == INFINITY
}

/// Whether `a` is a zero or a finite nonzero value.
pub(crate) fn is_finite(a: Binary64) -> bool {
    a.bits & MAGNITUDE < INFINITY
}

/// Whether `a` is +0 or -0.
pub(crate) fn is_zero(a: Binary64) -> bool {
    a.bits & MAGNITUDE == 0
}

/// The negation of `a`: bit 63 flipped, exact for every datum, NaN included.
pub(crate) fn negate(a: Binary64) -> Binary64 {
    Binary64 {
        bits: a.bits ^ SIGN,
    }
}

/// The absolute value of `a`: bit 63 cleared, exact for every datum, NaN
/// included.
pub(crate) fn abs(a: Binary64) -> Binary64 {
    Binary64 {
        bits: a.bits & MAGNITUDE,
    }
}

/// The successor of `a`, the least datum above it. Both zeros give 2^-1074,
/// the largest finite value gives +inf, and +inf is its own successor; the
/// pattern of a nonzero finite datum steps by one, away from zero for a clear
/// sign bit and toward zero for a set one, so the successor of -2^-1074 is -0.
/// A NaN is returned unchanged.
pub(crate) fn next_up(a: Binary64) -> Binary64 {
    if is_nan(a) || a.bits == INFINITY {
        return a;
    }
    if is_zero(a) {
        return Binary64 { bits: 1 };
    }
    if sign_bit(a) {
        Binary64 { bits: a.bits - 1 }
    } else {
        Binary64 { bits: a.bits + 1 }
    }
}

/// The predecessor of `a`, the greatest datum below it: the negation of the
/// successor of the negation. Both zeros give -2^-1074, the least finite
/// value gives -inf, and -inf is its own predecessor. A NaN is returned
/// unchanged.
pub(crate) fn next_down(a: Binary64) -> Binary64 {
    negate(next_up(negate(a)))
}

/// Whether `a < b` numerically. False when either is NaN; -0 and +0 are
/// equal, so neither is less than the other.
pub(crate) fn less(a: Binary64, b: Binary64) -> bool {
    if is_nan(a) || is_nan(b) {
        return false;
    }
    let negative_a = sign_bit(a);
    let negative_b = sign_bit(b);
    let magnitude_a = a.bits & MAGNITUDE;
    let magnitude_b = b.bits & MAGNITUDE;
    if !negative_a && !negative_b {
        magnitude_a < magnitude_b
    } else if negative_a && negative_b {
        magnitude_b < magnitude_a
    } else if negative_a {
        !(magnitude_a == 0 && magnitude_b == 0)
    } else {
        false
    }
}

/// Whether `a <= b` numerically. False when either is NaN; -0 and +0 are
/// equal.
pub(crate) fn less_or_equal(a: Binary64, b: Binary64) -> bool {
    if is_nan(a) || is_nan(b) {
        return false;
    }
    let negative_a = sign_bit(a);
    let negative_b = sign_bit(b);
    let magnitude_a = a.bits & MAGNITUDE;
    let magnitude_b = b.bits & MAGNITUDE;
    if !negative_a && !negative_b {
        magnitude_a <= magnitude_b
    } else if negative_a && negative_b {
        magnitude_b <= magnitude_a
    } else if negative_a {
        true
    } else {
        magnitude_a == 0 && magnitude_b == 0
    }
}

/// Whether `a = b` numerically. False when either is NaN; -0 and +0 are
/// equal.
pub(crate) fn equal(a: Binary64, b: Binary64) -> bool {
    if is_nan(a) || is_nan(b) {
        return false;
    }
    (a.bits & MAGNITUDE == 0 && b.bits & MAGNITUDE == 0) || a.bits == b.bits
}

/// Whether `a` and `b` are the same datum: equal patterns, with every NaN
/// identical to every other. +0 and -0 are different data.
pub(crate) fn identical(a: Binary64, b: Binary64) -> bool {
    (is_nan(a) && is_nan(b)) || a.bits == b.bits
}
