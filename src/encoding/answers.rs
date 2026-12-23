//! The results of the algebra, the lists of roots, the real sets and the
//! relations: the kinds whose payload begins with its length and holds no term
//! but the residual of a relation.
//!
//! The fields of each kind implement [`AnswerFields`], and this module chooses
//! among them. The encoder reads what it wrote once, so both sides make the same
//! checks in the same order.

use crate::value::{KindDescriptor, Value};
use crate::{Context, LimitField, LimitScope, Result};

use super::algebra::{FactorizationFields, FractionFields, QuotientFields, SquarefreeFields};
use super::fields::{AnswerFields, CostMeter, FieldReader};
use super::multivariate::{DivisionFields, FlatFactorFields, FlatPolynomialFields};
use super::payload::{LEAST_COST, settled};
use super::reader::Reader;
use super::root_lists::{ComplexRootFields, RealRootFields};
use super::sets::SetFields;
use super::writer::Writer;

/// One of the results of the algebra, the lists of roots, the sets and the
/// relations.
#[derive(Clone, Copy)]
pub(super) enum AnswerKind {
    Squarefree,
    RealRoots,
    Factorization,
    PartialFractions,
    RationalFunction,
    FlatPolynomial,
    Division,
    FlatFactorization,
    ComplexRoots,
    RealSet,
}

// ---------------------------------------------------------------------------
// Writing

/// The payload of `value` after its length, or `None` when the value is not of
/// the kind `kind`, after the checks that a receiver makes while it reads the
/// payload.
///
/// # Errors
///
/// `ResourceLimit` for a payload longer than `max_input_bytes` and for the first
/// check of the reading that fails, and the request failures of the charges:
/// those of taking the value apart, of the writer and of the reading, and one
/// work unit per byte.
pub(super) fn write_answer(
    kind: AnswerKind,
    value: &Value,
    context: &mut Context,
) -> Result<Option<Vec<u8>>> {
    match kind {
        AnswerKind::Squarefree => payload_of::<SquarefreeFields>(value, context),
        AnswerKind::RealRoots => payload_of::<RealRootFields>(value, context),
        AnswerKind::Factorization => payload_of::<FactorizationFields>(value, context),
        AnswerKind::PartialFractions => payload_of::<FractionFields>(value, context),
        AnswerKind::RationalFunction => payload_of::<QuotientFields>(value, context),
        AnswerKind::FlatPolynomial => payload_of::<FlatPolynomialFields>(value, context),
        AnswerKind::Division => payload_of::<DivisionFields>(value, context),
        AnswerKind::FlatFactorization => payload_of::<FlatFactorFields>(value, context),
        AnswerKind::ComplexRoots => payload_of::<ComplexRootFields>(value, context),
        AnswerKind::RealSet => payload_of::<SetFields>(value, context),
    }
}

/// The payload of a value whose answer has the fields `F`.
fn payload_of<F: AnswerFields>(value: &Value, context: &mut Context) -> Result<Option<Vec<u8>>> {
    let Some(answer) = value.downcast_atom::<F::Answer>() else {
        return Ok(None);
    };
    let mut writer = Writer::payload();
    F::write(answer, &mut writer, context)?;
    let payload = writer.into_bytes();
    context.charge(payload.len() as u64)?;
    read_fields::<F>(&payload, context)?;
    Ok(Some(payload))
}

// ---------------------------------------------------------------------------
// Reading

/// Reads what follows the tag of `kind` and builds the value, or `None` when the
/// fields can be read and the library has no such value.
///
/// # Errors
///
/// `Fault(InvalidEncoding)` for fields that no value has whatever the limits
/// are; `ResourceLimit` for a field, the cost or the validation above a limit;
/// `Fault(Internal)` for a broken invariant; and the request failures of the
/// charges.
pub(super) fn read_answer(
    kind: AnswerKind,
    descriptor: KindDescriptor,
    reader: &mut Reader<'_>,
    context: &mut Context,
) -> Result<Option<Value>> {
    let length = reader.size(LimitField::InputBytes, context)?;
    let payload = reader.take(length)?;
    match kind {
        AnswerKind::Squarefree => read_value::<SquarefreeFields>(payload, descriptor, context),
        AnswerKind::RealRoots => read_value::<RealRootFields>(payload, descriptor, context),
        AnswerKind::Factorization => {
            read_value::<FactorizationFields>(payload, descriptor, context)
        }
        AnswerKind::PartialFractions => read_value::<FractionFields>(payload, descriptor, context),
        AnswerKind::RationalFunction => read_value::<QuotientFields>(payload, descriptor, context),
        AnswerKind::FlatPolynomial => {
            read_value::<FlatPolynomialFields>(payload, descriptor, context)
        }
        AnswerKind::Division => read_value::<DivisionFields>(payload, descriptor, context),
        AnswerKind::FlatFactorization => {
            read_value::<FlatFactorFields>(payload, descriptor, context)
        }
        AnswerKind::ComplexRoots => read_value::<ComplexRootFields>(payload, descriptor, context),
        AnswerKind::RealSet => read_value::<SetFields>(payload, descriptor, context),
    }
}

/// The value of the kind `descriptor` whose payload with the fields `F` is
/// `payload`.
fn read_value<F: AnswerFields>(
    payload: &[u8],
    descriptor: KindDescriptor,
    context: &mut Context,
) -> Result<Option<Value>> {
    let fields = read_fields::<F>(payload, context)?;
    match settled(fields.join(context))? {
        Some(Some(answer)) => Ok(Some(Value::from_atom(descriptor, answer, context)?)),
        Some(None) | None => Ok(None),
    }
}

/// The fields `F` of `payload`, which the caller charged, one unit per byte.
pub(super) fn read_fields<F: AnswerFields>(payload: &[u8], context: &mut Context) -> Result<F> {
    let mut state = started(payload, context)?;
    let fields = F::read(&mut state, context)?;
    state.reader.finish()?;
    Ok(fields)
}

/// The start of reading `payload`, after the check of the least cost.
pub(super) fn started<'a>(payload: &'a [u8], context: &Context) -> Result<FieldReader<'a>> {
    context.check_storage(LEAST_COST, LimitScope::Value)?;
    Ok(FieldReader {
        reader: Reader::new(payload),
        meter: CostMeter::comparing(),
    })
}
