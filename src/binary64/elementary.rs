//! Reproducible scalar elementary function estimates over binary64 primitives.
//!
//! Dispatches the eleven reproducible scalar functions (`sin`, `cos`, `tan`,
//! `abs`, `sqrt`, `atan`, `exp`, `log`, `asin`, `acos`, `rootn`) by reading
//! the function registry's binary64 slot (`crate::registry::lookup` and
//! `crate::registry::items`) and executing fixed operation sequences over
//! [`super::primitive`]. Every evaluation is bit-reproducible on supported
//! 64-bit hosts without calling platform math library transcendental functions.

use super::{Binary64, abs, is_finite, is_nan, negate, primitive, sign_bit};
use crate::registry::{self, FunctionBinary64};
use crate::{Error, FaultKind, Result};

mod circular;
mod exp_log;
mod inverse_trig;
mod principal_root;

const ONE: Binary64 = Binary64 {
    bits: 0x3ff0_0000_0000_0000,
};
const HALF_PI: Binary64 = Binary64 {
    bits: 0x3ff9_21fb_5444_2d18,
};
const QUARTER_PI: Binary64 = Binary64 {
    bits: 0x3fe9_21fb_5444_2d18,
};

/// Fixed nearest-even encodings of (-1)^k / (2k + 1) for k from 0 to 24.
const ATAN_COEFFICIENTS: [u64; 25] = [
    0x3ff0_0000_0000_0000,
    0xbfd5_5555_5555_5555,
    0x3fc9_9999_9999_999a,
    0xbfc2_4924_9249_2492,
    0x3fbc_71c7_1c71_c71c,
    0xbfb7_45d1_745d_1746,
    0x3fb3_b13b_13b1_3b14,
    0xbfb1_1111_1111_1111,
    0x3fae_1e1e_1e1e_1e1e,
    0xbfaa_f286_bca1_af28,
    0x3fa8_6186_1861_8618,
    0xbfa6_42c8_590b_2164,
    0x3fa4_7ae1_47ae_147b,
    0xbfa2_f684_bda1_2f68,
    0x3fa1_a7b9_611a_7b96,
    0xbfa0_8421_0842_1084,
    0x3f9f_07c1_f07c_1f08,
    0xbf9d_41d4_1d41_d41d,
    0x3f9b_acf9_14c1_bad0,
    0xbf9a_41a4_1a41_a41a,
    0x3f98_f9c1_8f9c_18fa,
    0xbf97_d05f_417d_05f4,
    0x3f96_c16c_16c1_6c17,
    0xbf95_c988_2b93_1057,
    0x3f94_e5e0_a72f_0539,
];

/// An estimated binary64 datum and its relative error target in units of
/// `2^-53`.
#[derive(Clone, Copy, Debug)]
pub struct ElementaryEstimate {
    value: Binary64,
    relative_error_units: u8,
}

impl ElementaryEstimate {
    /// Returns the estimated binary64 datum.
    pub fn value(self) -> Binary64 {
        self.value
    }

    /// Returns the relative error target in units of `2^-53`.
    pub fn relative_error_units(self) -> u8 {
        self.relative_error_units
    }
}

/// Result state when a finite-checked public scalar evaluation produces a
/// non-finite datum from finite inputs.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum ScalarStatus {
    /// Finite inputs produced NaN or signed infinity; no non-finite bit
    /// pattern is returned.
    NonFinite,
}

/// Outcome of a finite-checked public scalar elementary evaluation.
#[derive(Clone, Copy, Debug)]
#[non_exhaustive]
pub enum Binary64ScalarOutcome {
    /// Finite inputs produced a finite estimate.
    Value(ElementaryEstimate),
    /// Finite inputs produced a non-finite result reported as a state.
    State(ScalarStatus),
}

/// Evaluates a unary scalar elementary kernel through the function registry's
/// binary64 slot (`sin`, `cos`, `tan`, `abs`, `sqrt`, `atan`, `exp`, `log`,
/// `asin`, `acos`). Returns `None` for `rootn` or any unrecognized name.
pub fn evaluate(name: &[u8], argument: Binary64) -> Option<ElementaryEstimate> {
    let id = registry::lookup(name)?;
    let (value, relative_error_units) = match registry::items(id).binary64 {
        FunctionBinary64::Sine => (circular::sin_cos(argument).0, 16),
        FunctionBinary64::Cosine => (circular::sin_cos(argument).1, 16),
        FunctionBinary64::Tangent => (circular::tangent(argument), 40),
        FunctionBinary64::AbsoluteValue => (abs(argument), 0),
        FunctionBinary64::SquareRoot => (primitive::sqrt(argument), 1),
        FunctionBinary64::Arctangent => (atan(argument), 12),
        FunctionBinary64::Exponential => (exp_log::exp(argument), 16),
        FunctionBinary64::Logarithm => (exp_log::log(argument), 16),
        FunctionBinary64::Arcsine => (inverse_trig::asin(argument), 16),
        FunctionBinary64::Arccosine => (inverse_trig::acos(argument), 18),
        FunctionBinary64::PrincipalRoot | FunctionBinary64::Empty => return None,
    };
    #[cfg(test)]
    binary64_registry_counters::record(id);
    Some(ElementaryEstimate {
        value,
        relative_error_units,
    })
}

/// Evaluates the principal root kernel (`rootn`) for a positive integer degree
/// through the function registry's binary64 slot. Returns `None` if `name`
/// does not resolve to `PrincipalRoot` or if `degree == 0`.
pub fn evaluate_root(name: &[u8], argument: Binary64, degree: u32) -> Option<ElementaryEstimate> {
    let id = registry::lookup(name)?;
    match registry::items(id).binary64 {
        FunctionBinary64::PrincipalRoot => {
            let estimate = principal_root::estimate(argument, degree)?;
            #[cfg(test)]
            binary64_registry_counters::record(id);
            Some(estimate)
        }
        FunctionBinary64::Empty
        | FunctionBinary64::Sine
        | FunctionBinary64::Cosine
        | FunctionBinary64::Tangent
        | FunctionBinary64::Arcsine
        | FunctionBinary64::Arccosine
        | FunctionBinary64::Arctangent
        | FunctionBinary64::Exponential
        | FunctionBinary64::Logarithm
        | FunctionBinary64::SquareRoot
        | FunctionBinary64::AbsoluteValue => None,
    }
}

/// Public finite-checked wrapper around [`evaluate`].
///
/// Rejects any non-finite `argument` (NaN or signed infinity) with
/// `FaultKind::OutsideDomain`. When finite inputs produce a non-finite result,
/// returns `Ok(Some(Binary64ScalarOutcome::State(ScalarStatus::NonFinite)))`
/// without exposing a non-finite bit pattern.
pub fn evaluate_finite(name: &[u8], argument: Binary64) -> Result<Option<Binary64ScalarOutcome>> {
    if !is_finite(argument) {
        return Err(Error::new(
            FaultKind::OutsideDomain,
            None,
            "binary64 scalar input must be finite",
        ));
    }
    Ok(evaluate(name, argument).map(|estimate| {
        if is_finite(estimate.value) {
            Binary64ScalarOutcome::Value(estimate)
        } else {
            Binary64ScalarOutcome::State(ScalarStatus::NonFinite)
        }
    }))
}

/// Public finite-checked wrapper around [`evaluate_root`].
///
/// Rejects any non-finite `argument` (NaN or signed infinity) with
/// `FaultKind::OutsideDomain`. When finite inputs produce a non-finite result,
/// returns `Ok(Some(Binary64ScalarOutcome::State(ScalarStatus::NonFinite)))`
/// without exposing a non-finite bit pattern.
pub fn evaluate_root_finite(
    name: &[u8],
    argument: Binary64,
    degree: u32,
) -> Result<Option<Binary64ScalarOutcome>> {
    if !is_finite(argument) {
        return Err(Error::new(
            FaultKind::OutsideDomain,
            None,
            "binary64 scalar input must be finite",
        ));
    }
    Ok(evaluate_root(name, argument, degree).map(|estimate| {
        if is_finite(estimate.value) {
            Binary64ScalarOutcome::Value(estimate)
        } else {
            Binary64ScalarOutcome::State(ScalarStatus::NonFinite)
        }
    }))
}

fn atan(a: Binary64) -> Binary64 {
    if is_nan(a) {
        return a;
    }
    let x = abs(a);
    // Magnitude bit patterns are ordered in the same way as nonnegative reals.
    if x.bits <= 0x3e40_0000_0000_0000 {
        return a; // |a| <= 2^-27, including both signed zeros
    }
    let value = if x.bits >= 0x4350_0000_0000_0000 {
        HALF_PI // |a| >= 2^54, including infinity
    } else if x.bits <= 0x3fe0_0000_0000_0000 {
        atan_reduced(x)
    } else if x.bits < 0x4000_0000_0000_0000 {
        let reduced = primitive::div(primitive::sub(x, ONE), primitive::add(x, ONE));
        primitive::add(QUARTER_PI, atan_reduced(reduced))
    } else {
        primitive::sub(HALF_PI, atan_reduced(primitive::div(ONE, x)))
    };
    if sign_bit(a) { negate(value) } else { value }
}

/// Evaluates t times a fixed Horner polynomial in t^2 on |t| <= 1/2.
fn atan_reduced(t: Binary64) -> Binary64 {
    let square = primitive::mul(t, t);
    let mut k = ATAN_COEFFICIENTS.len() - 1;
    let mut polynomial = Binary64::from_bits(ATAN_COEFFICIENTS[k]);
    while k > 0 {
        k -= 1;
        polynomial = primitive::fma(
            polynomial,
            square,
            Binary64::from_bits(ATAN_COEFFICIENTS[k]),
        );
    }
    primitive::mul(t, polynomial)
}

#[cfg(test)]
mod binary64_registry_counters {
    use std::cell::RefCell;

    use crate::registry::FunctionId;

    thread_local! {
        static SLOTS: RefCell<[u64; 11]> = const { RefCell::new([0; 11]) };
    }

    const fn slot_index(id: FunctionId) -> usize {
        match id {
            FunctionId::Sin => 0,
            FunctionId::Cos => 1,
            FunctionId::Tan => 2,
            FunctionId::Asin => 3,
            FunctionId::Acos => 4,
            FunctionId::Atan => 5,
            FunctionId::Exp => 6,
            FunctionId::Log => 7,
            FunctionId::Sqrt => 8,
            FunctionId::Rootn => 9,
            FunctionId::Abs => 10,
        }
    }

    pub(super) fn record(id: FunctionId) {
        let idx = slot_index(id);
        SLOTS.with(|slots| {
            let mut counts = slots.borrow_mut();
            counts[idx] = counts[idx].saturating_add(1);
        });
    }

    pub(super) fn reset() {
        SLOTS.with(|slots| {
            *slots.borrow_mut() = [0; 11];
        });
    }

    pub(super) fn counts() -> [u64; 11] {
        SLOTS.with(|slots| *slots.borrow())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn registry_binary64_slot_drives_all_eleven_reproducible_functions() {
        binary64_registry_counters::reset();
        let half = Binary64::from_bits(0x3fe0_0000_0000_0000); // 0.5
        let unary_names: [&[u8]; 10] = [
            b"sin", b"cos", b"tan", b"asin", b"acos", b"atan", b"exp", b"log", b"sqrt", b"abs",
        ];
        for name in unary_names {
            let est = evaluate(name, half).expect("registered unary binary64 entry");
            assert!(is_finite(est.value()));
            assert!(evaluate_root(name, half, 3).is_none());
        }
        assert!(evaluate(b"rootn", half).is_none());
        let root_est = evaluate_root(b"rootn", half, 3).expect("registered rootn binary64 entry");
        assert!(is_finite(root_est.value()));
        assert!(evaluate_root(b"rootn", half, 0).is_none());
        assert!(evaluate(b"unknown", half).is_none());
        assert!(evaluate_root(b"unknown", half, 3).is_none());
        assert_eq!(binary64_registry_counters::counts(), [1; 11]);
    }
}
