//! Binary64 data as IEEE 754 bit patterns, integer bit operations, error-free
//! transformations, outward-rounded directed arithmetic and intervals,
//! normalized double-double arithmetic, reproducible elementary functions, and
//! exact rational conversions.
//!
//! A datum is held as its 64-bit pattern in [`Binary64`]. Every operation of
//! the path on `f64` values lives in the crate-internal `primitive` module.
//! Everything in this file is pure integer code on the bits: classification,
//! sign bit, negation, absolute value, neighbours, comparisons, and value
//! identity. The error-free transformations of [`error_free`], the
//! directed-rounding helpers of [`directed`], the outward-rounded enclosures of
//! [`interval`], the double-word approximations of [`double_double`], the
//! reproducible scalar kernels of [`elementary`], and the exact rational
//! conversions of [`conversion`] build on [`Binary64`] and `primitive`. The
//! rules are stated in `docs/components/binary64/contract.md`.
//!
//! Scalar operations take their operands by value and no request context. The
//! sign and payload of a NaN affect only the answer of `sign_bit` and the bits
//! of a NaN that is returned or shown; a returned NaN may have any NaN pattern.

pub mod conversion;
pub mod directed;
pub mod double_double;
pub mod elementary;
pub mod error_free;
pub mod interval;
pub(crate) mod normalize;
pub(crate) mod primitive;

pub use double_double::DoubleDouble;
pub use interval::{Binary64Interval, IntervalOutcome};
pub use primitive::{from_f64, to_f64};

#[cfg(test)]
mod conversion_resource_tests;
#[cfg(test)]
mod double_double_tests;
#[cfg(test)]
mod elementary_exp_log_tests;
#[cfg(test)]
mod elementary_inverse_trig_tests;
#[cfg(test)]
mod elementary_root_tests;
#[cfg(test)]
mod elementary_tests;
#[cfg(test)]
mod interval_tests;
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
pub struct Binary64 {
    bits: u64,
}

impl Binary64 {
    /// The datum with the bit pattern `bits`.
    pub fn from_bits(bits: u64) -> Self {
        Binary64 { bits }
    }

    /// The bit pattern of the datum.
    pub fn to_bits(self) -> u64 {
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
#[non_exhaustive]
pub enum Binary64Class {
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
pub fn classify(a: Binary64) -> Binary64Class {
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
pub fn sign_bit(a: Binary64) -> bool {
    a.bits & SIGN != 0
}

/// Whether `a` is NaN.
pub fn is_nan(a: Binary64) -> bool {
    a.bits & MAGNITUDE > INFINITY
}

/// Whether `a` is +inf or -inf.
pub fn is_infinite(a: Binary64) -> bool {
    a.bits & MAGNITUDE == INFINITY
}

/// Whether `a` is a zero or a finite nonzero value.
pub fn is_finite(a: Binary64) -> bool {
    a.bits & MAGNITUDE < INFINITY
}

/// Whether `a` is +0 or -0.
pub fn is_zero(a: Binary64) -> bool {
    a.bits & MAGNITUDE == 0
}

/// The negation of `a`: bit 63 flipped, exact for every datum, NaN included.
pub fn negate(a: Binary64) -> Binary64 {
    Binary64 {
        bits: a.bits ^ SIGN,
    }
}

/// The absolute value of `a`: bit 63 cleared, exact for every datum, NaN
/// included.
pub fn abs(a: Binary64) -> Binary64 {
    Binary64 {
        bits: a.bits & MAGNITUDE,
    }
}

/// The successor of `a`, the least datum above it. Both zeros give 2^-1074,
/// the largest finite value gives +inf, and +inf is its own successor; the
/// pattern of a nonzero finite datum steps by one, away from zero for a clear
/// sign bit and toward zero for a set one, so the successor of -2^-1074 is -0.
/// A NaN is returned unchanged.
pub fn next_up(a: Binary64) -> Binary64 {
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
pub fn next_down(a: Binary64) -> Binary64 {
    negate(next_up(negate(a)))
}

/// Whether `a < b` numerically. False when either is NaN; -0 and +0 are
/// equal, so neither is less than the other.
pub fn less(a: Binary64, b: Binary64) -> bool {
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
pub fn less_or_equal(a: Binary64, b: Binary64) -> bool {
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
pub fn equal(a: Binary64, b: Binary64) -> bool {
    if is_nan(a) || is_nan(b) {
        return false;
    }
    (a.bits & MAGNITUDE == 0 && b.bits & MAGNITUDE == 0) || a.bits == b.bits
}

/// Whether `a` and `b` are the same datum: equal patterns, with every NaN
/// identical to every other. +0 and -0 are different data.
pub fn identical(a: Binary64, b: Binary64) -> bool {
    (is_nan(a) && is_nan(b)) || a.bits == b.bits
}
