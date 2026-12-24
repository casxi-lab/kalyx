//! The results of the algebra, the lists of roots, the real sets and the
//! relations: the kinds whose payload begins with its length and holds no term
//! but the residual of a relation.
//!
//! The fields of each kind implement [`AnswerFields`], and this module chooses
//! among them. The encoder reads what it wrote once, so both sides make the same
//! checks in the same order.
//!
//! A relation has functions of its own, since its completeness stands in front
//! of the length and its residual is compared with the payload.

use crate::context::Storage;
use crate::real_sets::RealRelation;
use crate::value::{AtomPayload, KindDescriptor, Value};
use crate::{Completeness, Context, LimitField, Result};

use super::algebra::{FactorizationFields, FractionFields, QuotientFields, SquarefreeFields};
use super::codes::{completeness_code, completeness_from_code};
use super::fields::{AnswerFields, AtomRead, FieldReader, Standing};
use super::multivariate::{DivisionFields, FlatFactorFields, FlatPolynomialFields, RingFields};
use super::payload::{settled, started};
use super::reader::Reader;
use super::root_lists::{ComplexRootFields, CountFields, RealRootFields};
use super::sets::{SetFields, join_relation, read_relation, write_relation};
use super::writer::Writer;

/// One of the results of the algebra, the lists of roots, the sets and the
/// relations.
#[derive(Clone, Copy)]
pub(super) enum AnswerKind {
    Squarefree,
    RealRoots,
    RootCount,
    Factorization,
    PartialFractions,
    RationalFunction,
    Ring,
    FlatPolynomial,
    Division,
    FlatFactorization,
    ComplexRoots,
    RealSet,
    Relation,
}

// ---------------------------------------------------------------------------
// Writing

/// The payload of `value` after its length and its depth, or `None` when the
/// value is not of the kind `kind`, after the checks that a receiver makes while it reads the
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
) -> Result<Option<(Vec<u8>, u64)>> {
    match kind {
        AnswerKind::Squarefree => payload_of::<SquarefreeFields>(value, context),
        AnswerKind::RealRoots => payload_of::<RealRootFields>(value, context),
        AnswerKind::RootCount => payload_of::<CountFields>(value, context),
        AnswerKind::Factorization => payload_of::<FactorizationFields>(value, context),
        AnswerKind::PartialFractions => payload_of::<FractionFields>(value, context),
        AnswerKind::RationalFunction => payload_of::<QuotientFields>(value, context),
        AnswerKind::Ring => payload_of::<RingFields>(value, context),
        AnswerKind::FlatPolynomial => payload_of::<FlatPolynomialFields>(value, context),
        AnswerKind::Division => payload_of::<DivisionFields>(value, context),
        AnswerKind::FlatFactorization => payload_of::<FlatFactorFields>(value, context),
        AnswerKind::ComplexRoots => payload_of::<ComplexRootFields>(value, context),
        AnswerKind::RealSet => payload_of::<SetFields>(value, context),
        AnswerKind::Relation => relation_payload(value, context),
    }
}

/// The payload of a value whose answer has the fields `F`, which hold no term.
fn payload_of<F: AnswerFields>(
    value: &Value,
    context: &mut Context,
) -> Result<Option<(Vec<u8>, u64)>> {
    let Some(answer) = value.downcast_atom::<F::Answer>() else {
        return Ok(None);
    };
    let mut writer = Writer::payload();
    F::write(answer, &mut writer, context)?;
    let payload = writer.into_bytes();
    context.charge(payload.len() as u64)?;
    read_fields::<F>(&payload, context)?;
    Ok(Some((payload, 0)))
}

/// The payload of a value that is a relation.
fn relation_payload(value: &Value, context: &mut Context) -> Result<Option<(Vec<u8>, u64)>> {
    let Some(relation) = value.downcast_atom::<RealRelation>() else {
        return Ok(None);
    };
    let mut writer = Writer::payload();
    write_relation(relation, &mut writer, context)?;
    let payload = writer.into_bytes();
    context.charge(payload.len() as u64)?;
    let mut state = started(&payload, Storage::ZERO, context)?;
    read_relation(&mut state, context)?;
    let depth = state.depth;
    Ok(Some((payload, depth)))
}

/// The codes that `value` writes in front of the length: the completeness of a
/// relation.
pub(super) fn answer_codes(value: &Value) -> Vec<u8> {
    match value.downcast_atom::<RealRelation>() {
        Some(relation) => vec![completeness_code(relation.completeness())],
        None => Vec::new(),
    }
}

// ---------------------------------------------------------------------------
// Reading

/// Reads what follows the tag of `kind` and builds the value, or rejects it when
/// the library has no value with this payload.
///
/// # Errors
///
/// `Fault(InvalidEncoding)` for what stands before the payload, and as
/// [`Standing::readable`] for a payload that cannot be read; `ResourceLimit`
/// for a field, the cost or the validation above a limit; `Fault(Internal)` for
/// a broken invariant; and the request failures of the charges.
pub(super) fn read_answer(
    kind: AnswerKind,
    descriptor: KindDescriptor,
    standing: Standing,
    reader: &mut Reader<'_>,
    context: &mut Context,
) -> Result<AtomRead> {
    let completeness = match kind {
        AnswerKind::Relation => completeness_from_code(reader.byte()?)?,
        _ => Completeness::Complete,
    };
    let length = reader.size(LimitField::InputBytes, context)?;
    let payload = reader.take(length)?;
    match kind {
        AnswerKind::Squarefree => {
            read_value::<SquarefreeFields>(payload, descriptor, standing, context)
        }
        AnswerKind::RealRoots => {
            read_value::<RealRootFields>(payload, descriptor, standing, context)
        }
        AnswerKind::RootCount => read_value::<CountFields>(payload, descriptor, standing, context),
        AnswerKind::Factorization => {
            read_value::<FactorizationFields>(payload, descriptor, standing, context)
        }
        AnswerKind::PartialFractions => {
            read_value::<FractionFields>(payload, descriptor, standing, context)
        }
        AnswerKind::RationalFunction => {
            read_value::<QuotientFields>(payload, descriptor, standing, context)
        }
        AnswerKind::Ring => read_value::<RingFields>(payload, descriptor, standing, context),
        AnswerKind::FlatPolynomial => {
            read_value::<FlatPolynomialFields>(payload, descriptor, standing, context)
        }
        AnswerKind::Division => {
            read_value::<DivisionFields>(payload, descriptor, standing, context)
        }
        AnswerKind::FlatFactorization => {
            read_value::<FlatFactorFields>(payload, descriptor, standing, context)
        }
        AnswerKind::ComplexRoots => {
            read_value::<ComplexRootFields>(payload, descriptor, standing, context)
        }
        AnswerKind::RealSet => read_value::<SetFields>(payload, descriptor, standing, context),
        AnswerKind::Relation => {
            read_relation_value(completeness, payload, descriptor, standing, context)
        }
    }
}

/// The value of the kind `descriptor` whose payload with the fields `F` is
/// `payload`.
fn read_value<F: AnswerFields>(
    payload: &[u8],
    descriptor: KindDescriptor,
    standing: Standing,
    context: &mut Context,
) -> Result<AtomRead> {
    let mut state = started(payload, standing.held(), context)?;
    let read = read_whole::<F>(&mut state, context);
    let read = state.finished(read)?;
    let rejected = AtomRead::rejected(read.cost, read.depth);
    let Some(fields) = standing.readable(read.fields)? else {
        return Ok(rejected);
    };
    match settled(fields.join(context))? {
        Some(Some(answer)) => {
            standing.admit(answer.atom_storage(), context)?;
            let value = Value::from_atom(descriptor, answer, context)?;
            Ok(AtomRead::of(value, read.depth))
        }
        Some(None) | None => Ok(rejected),
    }
}

/// The fields `F` of `payload`, which the caller charged, one unit per byte.
pub(super) fn read_fields<F: AnswerFields>(payload: &[u8], context: &mut Context) -> Result<F> {
    read_whole::<F>(&mut started(payload, Storage::ZERO, context)?, context)
}

/// Reads the fields `F`, which end the payload of `state`.
fn read_whole<F: AnswerFields>(state: &mut FieldReader<'_>, context: &mut Context) -> Result<F> {
    let fields = F::read(state, context)?;
    state.reader.finish()?;
    Ok(fields)
}

/// The relation with this `completeness` whose payload is `payload`.
fn read_relation_value(
    completeness: Completeness,
    payload: &[u8],
    descriptor: KindDescriptor,
    standing: Standing,
    context: &mut Context,
) -> Result<AtomRead> {
    let mut state = started(payload, standing.held(), context)?;
    let read = read_relation(&mut state, context);
    let read = state.finished(read)?;
    let rejected = AtomRead::rejected(read.cost, read.depth);
    let Some(fields) = standing.readable(read.fields)? else {
        return Ok(rejected);
    };
    let joined = join_relation(&fields, completeness, payload, context);
    let Some(Some(relation)) = settled(joined)? else {
        return Ok(rejected);
    };
    let is_consistent = is_consistent(&relation);
    standing.admit(relation.atom_storage(), context)?;
    let value = Value::from_atom(descriptor, relation, context)?;
    let mut read = AtomRead::of(value, read.depth);
    if !is_consistent {
        read.value = None;
    }
    Ok(read)
}

/// Whether the completeness of `relation` agrees with its other fields: it is
/// `Complete` exactly without a residual, and `Unsolved` only without a known
/// solution.
fn is_consistent(relation: &RealRelation) -> bool {
    match relation.completeness() {
        Completeness::Complete => relation.residual().is_none(),
        Completeness::PartialWithResidual => relation.residual().is_some(),
        Completeness::Unsolved => relation.residual().is_some() && relation.solutions().is_empty(),
    }
}
