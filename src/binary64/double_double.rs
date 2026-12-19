//! Standard normalized double-word approximations built from binary64
//! error-free transformations.
//!
//! Accurate addition follows Joldes, Muller, and Popescu (2017), Algorithm 6
//! (relative error bound `3u^2 + 13u^3`, `u = 2^-53`); multiplication follows
//! Joldes, Muller, and Popescu (2017), Algorithm 12 with the corrected
//! analysis of Muller and Rideau (2022), Algorithm 8 (relative error bound
//! `4u^2`). Every normalization site uses [`super::error_free::two_sum`] in
//! its fixed operation order, preserving `hi = RN(hi + lo)` with zero low
//! parts canonicalized to `+0`.

use super::{Binary64, error_free, is_finite, is_zero, negate, primitive};
use crate::{Error, FaultKind, Result};

const ZERO: Binary64 = Binary64 { bits: 0 };

/// A finite standard double-word number: its exact value is `hi + lo`, and
/// rounding that value to nearest gives `hi`. A zero low part is always `+0`.
/// Private fields ensure callers use a checked lift or exact normalization.
#[derive(Clone, Copy, Debug)]
pub struct DoubleDouble {
    hi: Binary64,
    lo: Binary64,
}

fn finite(value: Binary64) -> Option<Binary64> {
    if is_finite(value) { Some(value) } else { None }
}

#[expect(
    clippy::question_mark,
    reason = "explicit Option control flow preserves the Aeneas proof path"
)]
fn normalize(hi: Binary64, lo: Binary64) -> Option<DoubleDouble> {
    let (hi, lo) = error_free::two_sum(hi, lo);
    let hi = match finite(hi) {
        Some(value) => value,
        None => return None,
    };
    let lo = match finite(lo) {
        Some(value) => value,
        None => return None,
    };
    Some(DoubleDouble {
        hi,
        lo: if is_zero(lo) { ZERO } else { lo },
    })
}

impl DoubleDouble {
    /// Lifts a finite datum exactly; nonfinite input is an input-domain error.
    pub fn from_binary64(value: Binary64) -> Result<Self> {
        if !is_finite(value) {
            return Err(nonfinite_input());
        }
        Ok(Self {
            hi: value,
            lo: ZERO,
        })
    }

    /// Normalizes two finite parts without changing their exact sum. `None`
    /// means an intermediate of TwoSum is nonfinite, including its
    /// finite-sum/nonfinite-residual corner. It is a result state, not an
    /// input-domain error.
    pub fn from_parts(hi: Binary64, lo: Binary64) -> Result<Option<Self>> {
        if !is_finite(hi) || !is_finite(lo) {
            return Err(nonfinite_input());
        }
        Ok(normalize(hi, lo))
    }

    /// Returns the high binary64 component.
    pub fn high(self) -> Binary64 {
        self.hi
    }

    /// Returns the low binary64 component.
    pub fn low(self) -> Binary64 {
        self.lo
    }

    /// Exact negation preserves normalization; low zero stays canonical `+0`.
    pub fn negate(self) -> Self {
        Self {
            hi: negate(self.hi),
            lo: if is_zero(self.lo) {
                ZERO
            } else {
                negate(self.lo)
            },
        }
    }

    /// Accurate addition, with relative error bound `3u^2 + 13u^3` (`u = 2^-53`)
    /// and completeness threshold `|a| + |b| <= 2^1022`. Every primitive/EFT
    /// result is checked for finiteness. Scalars take no request context and
    /// allocate no storage.
    #[allow(
        clippy::should_implement_trait,
        reason = "explicit named arithmetic method matches the binary64 contract without overloading +"
    )]
    #[expect(
        clippy::question_mark,
        reason = "explicit Option control flow preserves the Aeneas proof path"
    )]
    pub fn add(self, other: Self) -> Option<Self> {
        let s = match normalize(self.hi, other.hi) {
            Some(value) => value,
            None => return None,
        };
        let t = match normalize(self.lo, other.lo) {
            Some(value) => value,
            None => return None,
        };
        let c = match finite(primitive::add(s.lo, t.hi)) {
            Some(value) => value,
            None => return None,
        };
        let v = match normalize(s.hi, c) {
            Some(value) => value,
            None => return None,
        };
        let w = match finite(primitive::add(t.lo, v.lo)) {
            Some(value) => value,
            None => return None,
        };
        normalize(v.hi, w)
    }

    /// Subtraction has the same relative error bound and completion domain as
    /// addition.
    pub fn subtract(self, other: Self) -> Option<Self> {
        self.add(other.negate())
    }

    /// Accurate FMA multiplication, with relative error bound `4u^2`
    /// (`u = 2^-53`) on `a * b = 0` or `|a * b| >= 2^-916` and completeness
    /// threshold `|a * b| <= 2^1022`. Smaller nonzero products are still
    /// computed without that relative-error bound.
    #[expect(
        clippy::question_mark,
        reason = "explicit Option control flow preserves the Aeneas proof path"
    )]
    pub fn multiply(self, other: Self) -> Option<Self> {
        let (ch, cl1) = error_free::two_product(self.hi, other.hi);
        let ch = match finite(ch) {
            Some(value) => value,
            None => return None,
        };
        let cl1 = match finite(cl1) {
            Some(value) => value,
            None => return None,
        };
        let tl0 = match finite(primitive::mul(self.lo, other.lo)) {
            Some(value) => value,
            None => return None,
        };
        let tl1 = match finite(primitive::fma(self.hi, other.lo, tl0)) {
            Some(value) => value,
            None => return None,
        };
        let cl2 = match finite(primitive::fma(self.lo, other.hi, tl1)) {
            Some(value) => value,
            None => return None,
        };
        let cl3 = match finite(primitive::add(cl1, cl2)) {
            Some(value) => value,
            None => return None,
        };
        normalize(ch, cl3)
    }
}

fn nonfinite_input() -> Error {
    Error::new(
        FaultKind::OutsideDomain,
        None,
        "double-double parts must be finite",
    )
}
