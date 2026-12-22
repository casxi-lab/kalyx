//! The fixed bytes of the encoding: the version, the terminator of a varint,
//! the classes of stored values and the codes of the shared result types.
//!
//! Each shared result type has a range of 16 codes of its own, so a code of
//! one type is never read as a code of another. A code is never renumbered or
//! reused, and an unassigned code is `Fault(InvalidEncoding)`.

use super::invalid;
use crate::{Completeness, Evidence, Guarantee, MathState, Result, Truth};

/// The version byte, the first byte of every encoding.
pub(super) const VERSION: u8 = 0x01;

/// The byte that ends a varint, whose digits are `0x00..=0xFE`.
pub(super) const TERMINATOR: u8 = 0xFF;

/// The class of a stored value, which says how far a receiver trusts it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum StoredClass {
    /// Plain data.
    Data,
    /// A result that the receiver verifies again.
    VerifiableResult,
    /// A result that is too expensive to verify and stays unverified.
    ExpensiveResult,
}

impl StoredClass {
    /// The class byte.
    pub(super) const fn code(self) -> u8 {
        match self {
            Self::Data => 0xD0,
            Self::VerifiableResult => 0xD1,
            Self::ExpensiveResult => 0xD2,
        }
    }
}

/// The class of the class byte `code`.
pub(super) fn stored_class_from_code(code: u8) -> Result<StoredClass> {
    match code {
        0xD0 => Ok(StoredClass::Data),
        0xD1 => Ok(StoredClass::VerifiableResult),
        0xD2 => Ok(StoredClass::ExpensiveResult),
        _ => Err(invalid("unassigned stored-value class byte")),
    }
}

/// The code of a mathematical state, in `0x00..=0x0F`.
pub(super) const fn math_state_code(state: MathState) -> u8 {
    match state {
        MathState::NotConverged => 0x00,
        MathState::Unevaluated => 0x01,
        MathState::NotApplicable => 0x02,
        MathState::Undecided => 0x03,
        MathState::IterationLimit => 0x04,
    }
}

/// The mathematical state of `code`.
pub(super) fn math_state_from_code(code: u8) -> Result<MathState> {
    match code {
        0x00 => Ok(MathState::NotConverged),
        0x01 => Ok(MathState::Unevaluated),
        0x02 => Ok(MathState::NotApplicable),
        0x03 => Ok(MathState::Undecided),
        0x04 => Ok(MathState::IterationLimit),
        _ => Err(invalid("unassigned code of a mathematical state")),
    }
}

/// The code of a truth value, in `0x10..=0x1F`.
pub(super) const fn truth_code(truth: Truth) -> u8 {
    match truth {
        Truth::False => 0x10,
        Truth::True => 0x11,
        Truth::Unknown => 0x12,
    }
}

/// The truth value of `code`.
pub(super) fn truth_from_code(code: u8) -> Result<Truth> {
    match code {
        0x10 => Ok(Truth::False),
        0x11 => Ok(Truth::True),
        0x12 => Ok(Truth::Unknown),
        _ => Err(invalid("unassigned code of a truth value")),
    }
}

/// The code of an evidence, in `0x20..=0x2F`.
pub(super) const fn evidence_code(evidence: Evidence) -> u8 {
    match evidence {
        Evidence::Proved => 0x20,
        Evidence::Refuted => 0x21,
        Evidence::NumericEvidence => 0x22,
        Evidence::Unknown => 0x23,
    }
}

/// The evidence of `code`.
pub(super) fn evidence_from_code(code: u8) -> Result<Evidence> {
    match code {
        0x20 => Ok(Evidence::Proved),
        0x21 => Ok(Evidence::Refuted),
        0x22 => Ok(Evidence::NumericEvidence),
        0x23 => Ok(Evidence::Unknown),
        _ => Err(invalid("unassigned code of an evidence")),
    }
}

/// The code of a completeness, in `0x30..=0x3F`.
pub(super) const fn completeness_code(completeness: Completeness) -> u8 {
    match completeness {
        Completeness::Complete => 0x30,
        Completeness::PartialWithResidual => 0x31,
        Completeness::Unsolved => 0x32,
    }
}

/// The completeness of `code`.
pub(super) fn completeness_from_code(code: u8) -> Result<Completeness> {
    match code {
        0x30 => Ok(Completeness::Complete),
        0x31 => Ok(Completeness::PartialWithResidual),
        0x32 => Ok(Completeness::Unsolved),
        _ => Err(invalid("unassigned code of a completeness")),
    }
}

/// The code of a guarantee, in `0x40..=0x4F`.
pub(super) const fn guarantee_code(guarantee: Guarantee) -> u8 {
    match guarantee {
        Guarantee::Exact => 0x40,
        Guarantee::Certified => 0x41,
        Guarantee::Estimated => 0x42,
        Guarantee::Heuristic => 0x43,
    }
}

/// The guarantee of `code`.
pub(super) fn guarantee_from_code(code: u8) -> Result<Guarantee> {
    match code {
        0x40 => Ok(Guarantee::Exact),
        0x41 => Ok(Guarantee::Certified),
        0x42 => Ok(Guarantee::Estimated),
        0x43 => Ok(Guarantee::Heuristic),
        _ => Err(invalid("unassigned code of a guarantee")),
    }
}
