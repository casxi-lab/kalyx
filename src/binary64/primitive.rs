//! The primitive module of the binary64 path: the only code of the library
//! that operates on `f64` values.
//!
//! The arithmetic functions take and return `Binary64` only and are each one
//! operation of the hardware, rounded to nearest with ties to even in the
//! default floating-point environment, which no code reads or writes. The
//! symbol check of `cargo xtask check` verifies that compiled library artifacts
//! lower `sqrt` and `mul_add` to hardware instructions without referencing
//! `libm` or library `fma` symbols. Proof targets cut this module, so its
//! functions enter proofs as external declarations over `Binary64`.
#![allow(
    clippy::float_arithmetic,
    reason = "the primitive module of the binary64 contract (docs/components/binary64/contract.md) is the only code that computes with f64"
)]

use super::Binary64;

/// The datum of an `f64` value, by its bit pattern.
pub(crate) fn from_f64(value: f64) -> Binary64 {
    Binary64 {
        bits: value.to_bits(),
    }
}

/// The `f64` value of a datum, by its bit pattern.
pub(crate) fn to_f64(a: Binary64) -> f64 {
    f64::from_bits(a.bits)
}

/// The rounding to nearest of `a + b`.
pub(crate) fn add(a: Binary64, b: Binary64) -> Binary64 {
    Binary64 {
        bits: (f64::from_bits(a.bits) + f64::from_bits(b.bits)).to_bits(),
    }
}

/// The rounding to nearest of `a - b`.
pub(crate) fn sub(a: Binary64, b: Binary64) -> Binary64 {
    Binary64 {
        bits: (f64::from_bits(a.bits) - f64::from_bits(b.bits)).to_bits(),
    }
}

/// The rounding to nearest of `a * b`.
pub(crate) fn mul(a: Binary64, b: Binary64) -> Binary64 {
    Binary64 {
        bits: (f64::from_bits(a.bits) * f64::from_bits(b.bits)).to_bits(),
    }
}

/// The rounding to nearest of `a / b`.
pub(crate) fn div(a: Binary64, b: Binary64) -> Binary64 {
    Binary64 {
        bits: (f64::from_bits(a.bits) / f64::from_bits(b.bits)).to_bits(),
    }
}

/// The rounding to nearest of the square root of `a`.
pub(crate) fn sqrt(a: Binary64) -> Binary64 {
    Binary64 {
        bits: f64::from_bits(a.bits).sqrt().to_bits(),
    }
}

/// The fused multiply-add: the rounding to nearest of `a * b + c`, with one
/// rounding.
#[allow(
    clippy::disallowed_methods,
    reason = "the fused multiply-add of the binary64 contract; the only call of mul_add"
)]
pub(crate) fn fma(a: Binary64, b: Binary64, c: Binary64) -> Binary64 {
    Binary64 {
        bits: f64::from_bits(a.bits)
            .mul_add(f64::from_bits(b.bits), f64::from_bits(c.bits))
            .to_bits(),
    }
}
