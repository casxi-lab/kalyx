//! The fixed bytes of the encoding: the version, the terminator of a varint,
//! the classes of stored values and the codes of the shared result types.
//!
//! Each shared result type has a range of 16 codes of its own, so a code of
//! one type is never read as a code of another. A code is never renumbered or
//! reused, and an unassigned code is `Fault(InvalidEncoding)`. The codes of
//! the fields of numerical values, which only these fields use, come after them,
//! and last the bytes that only the maps and the iterators use.

use std::cmp::Ordering;

use super::invalid;
use crate::numerical::{NumericMethod, Rounding};
use crate::random::RandomAlgorithm;
use crate::value::EnumerationKind;
use crate::{Completeness, Evidence, Guarantee, MathState, Result, Truth};

/// The version byte, the first byte of every encoding.
pub(super) const VERSION: u8 = 0x01;

/// The byte that ends a varint, whose digits are `0x00..=0xFE`.
pub(super) const TERMINATOR: u8 = 0xFF;

/// The tag of the kind `list`, the only one that can stand for a source.
pub(super) const LIST_TAG: u8 = 0x45;

/// The tag of a map key that is a truth value.
pub(super) const BOOL_KEY: u8 = 0x00;
/// The tag of a map key that is an integer.
pub(super) const INTEGER_KEY: u8 = 0x01;
/// The tag of a map key that is a string.
pub(super) const TEXT_KEY: u8 = 0x02;

/// The tag of a stage over the elements of a list.
pub(super) const CURSOR_STAGE: u8 = 0x00;
/// The tag of a stage over the integers up to an end.
pub(super) const RANGE_STAGE: u8 = 0x01;
/// The tag of a stage over integers without end.
pub(super) const COUNT_STAGE: u8 = 0x02;
/// The tag of a stage over the pairs of two stages.
pub(super) const ZIP_STAGE: u8 = 0x03;
/// The tag of a stage over the choices of positions.
pub(super) const ENUMERATION_STAGE: u8 = 0x04;
/// The tag of a stage over the results of a function.
pub(super) const MAP_STAGE: u8 = 0x05;
/// The tag of a stage over the values that a function accepts.
pub(super) const FILTER_STAGE: u8 = 0x06;
/// The tag of a stage that gives one value again and again.
pub(super) const REPEAT_STAGE: u8 = 0x07;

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
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "no payload holds a mathematical state; the unit tests check the codes"
    )
)]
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
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "no payload holds a mathematical state; the unit tests check the codes"
    )
)]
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

/// The code of a rounding mode.
pub(super) const fn rounding_code(rounding: Rounding) -> u8 {
    match rounding {
        Rounding::NearestEven => 0x00,
        Rounding::Up => 0x01,
        Rounding::Down => 0x02,
        Rounding::TowardZero => 0x03,
        Rounding::AwayFromZero => 0x04,
    }
}

/// The rounding mode of `code`.
pub(super) fn rounding_from_code(code: u8) -> Result<Rounding> {
    match code {
        0x00 => Ok(Rounding::NearestEven),
        0x01 => Ok(Rounding::Up),
        0x02 => Ok(Rounding::Down),
        0x03 => Ok(Rounding::TowardZero),
        0x04 => Ok(Rounding::AwayFromZero),
        _ => Err(invalid("unassigned code of a rounding mode")),
    }
}

/// The code of the generator of a random stream.
pub(super) const fn algorithm_code(algorithm: RandomAlgorithm) -> u8 {
    match algorithm {
        RandomAlgorithm::ChaCha20 => 0x01,
    }
}

/// The generator of `code`.
pub(super) fn algorithm_from_code(code: u8) -> Result<RandomAlgorithm> {
    match code {
        0x01 => Ok(RandomAlgorithm::ChaCha20),
        _ => Err(invalid("unassigned code of a random generator")),
    }
}

/// The code of the relation of a rounded value to its exact value.
pub(super) const fn ordering_code(relation: Ordering) -> u8 {
    match relation {
        Ordering::Less => 0x00,
        Ordering::Equal => 0x01,
        Ordering::Greater => 0x02,
    }
}

/// The relation of a rounded value to its exact value of `code`.
pub(super) fn ordering_from_code(code: u8) -> Result<Ordering> {
    match code {
        0x00 => Ok(Ordering::Less),
        0x01 => Ok(Ordering::Equal),
        0x02 => Ok(Ordering::Greater),
        _ => Err(invalid("unassigned code of the relation to an exact value")),
    }
}

/// The code of a numerical method.
pub(super) const fn method_code(method: NumericMethod) -> u8 {
    match method {
        NumericMethod::Ball => 0x00,
        NumericMethod::Interval => 0x01,
        NumericMethod::Evaluation => 0x02,
        NumericMethod::IntegerRoot => 0x03,
        NumericMethod::MachinSeries => 0x04,
        NumericMethod::ExpSeries => 0x05,
        NumericMethod::LogSeries => 0x06,
        NumericMethod::AtanSeries => 0x07,
        NumericMethod::AsinAtan => 0x08,
        NumericMethod::AcosAtan => 0x09,
        NumericMethod::TrigSeries => 0x0A,
        NumericMethod::TanQuotient => 0x0B,
        NumericMethod::ComplexExp => 0x0C,
        NumericMethod::ComplexArg => 0x0D,
        NumericMethod::ComplexLog => 0x0E,
        NumericMethod::ComplexRoot => 0x0F,
        NumericMethod::ComplexTrig => 0x10,
        NumericMethod::ComplexTan => 0x11,
        NumericMethod::ComplexPower => 0x12,
    }
}

/// The numerical method of `code`.
pub(super) fn method_from_code(code: u8) -> Result<NumericMethod> {
    match code {
        0x00 => Ok(NumericMethod::Ball),
        0x01 => Ok(NumericMethod::Interval),
        0x02 => Ok(NumericMethod::Evaluation),
        0x03 => Ok(NumericMethod::IntegerRoot),
        0x04 => Ok(NumericMethod::MachinSeries),
        0x05 => Ok(NumericMethod::ExpSeries),
        0x06 => Ok(NumericMethod::LogSeries),
        0x07 => Ok(NumericMethod::AtanSeries),
        0x08 => Ok(NumericMethod::AsinAtan),
        0x09 => Ok(NumericMethod::AcosAtan),
        0x0A => Ok(NumericMethod::TrigSeries),
        0x0B => Ok(NumericMethod::TanQuotient),
        0x0C => Ok(NumericMethod::ComplexExp),
        0x0D => Ok(NumericMethod::ComplexArg),
        0x0E => Ok(NumericMethod::ComplexLog),
        0x0F => Ok(NumericMethod::ComplexRoot),
        0x10 => Ok(NumericMethod::ComplexTrig),
        0x11 => Ok(NumericMethod::ComplexTan),
        0x12 => Ok(NumericMethod::ComplexPower),
        _ => Err(invalid("unassigned code of a numerical method")),
    }
}

/// The truth value of the byte `code`, 0 for `false` and 1 for `true`: a map
/// key, or whether something follows or has ended in a stage.
pub(super) fn flag_from_code(code: u8) -> Result<bool> {
    match code {
        0x00 => Ok(false),
        0x01 => Ok(true),
        _ => Err(invalid("a flag is neither 0x00 nor 0x01")),
    }
}

/// The code of what an enumeration chooses.
pub(super) const fn enumeration_code(kind: EnumerationKind) -> u8 {
    match kind {
        EnumerationKind::Product => 0x00,
        EnumerationKind::Permutation => 0x01,
        EnumerationKind::Combination => 0x02,
    }
}

/// What an enumeration of `code` chooses.
pub(super) fn enumeration_from_code(code: u8) -> Result<EnumerationKind> {
    match code {
        0x00 => Ok(EnumerationKind::Product),
        0x01 => Ok(EnumerationKind::Permutation),
        0x02 => Ok(EnumerationKind::Combination),
        _ => Err(invalid("unassigned code of an enumeration")),
    }
}
