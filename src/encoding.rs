//! Canonical binary encoding of values: one byte string per value, a strict
//! decoder, stored-value framing and content digests.
//!
//! An encoded value is the version byte, the wire tag of the value kind and
//! the payload of the kind. The decoder accepts exactly the bytes that the
//! encoder writes, so a value has one spelling and equal values have equal
//! digests. It reads the version and the tag before it looks at any limit,
//! then checks the length of the input, charges one work unit per input byte,
//! and only then reads the payload through the checked constructors of the
//! value model, so a decoded value costs what a constructed one does.
//!
//! The encoder checks a value against the limits before it writes, bounds its
//! buffer by the output that is left, and charges the whole encoding as output
//! before it returns it: a failure returns no bytes and charges no output.
//!
//! A decoded term is one that the constructors of the terms return, and a
//! decoded algebraic number one whose polynomial was found irreducible and
//! whose root was isolated: the decoder never trusts what it reads. A numerical
//! value takes its fields as they are, without rounding them again, and is kept
//! only when a constructor could have given it.
//!
//! The encoding covers the kinds `number` and `binary64`, the terms and their
//! shapes, the results made of terms, the algebraic numbers, the number fields
//! and their elements, the numerical values, `polynomial`, `truth` and
//! `evidence`; every other registered kind fails with
//! [`FaultKind::Unsupported`] in both directions.
//! The byte format, the table that maps the formal specification to these
//! functions, and the error mapping are stated in the component contract,
//! `docs/components/encoding/contract.md`.

#![cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "crate-internal until the public encoding entries of release 0.3 call it; remove this attribute with them"
    )
)]

mod algebra;
#[cfg(test)]
mod answer_tests;
mod answers;
#[cfg(test)]
mod boundary_tests;
mod codes;
mod fields;
mod multivariate;
#[cfg(test)]
mod numeric_tests;
mod numerics;
mod payload;
#[cfg(test)]
mod polynomial_tests;
mod polynomials;
mod reader;
mod results;
mod root_lists;
mod sets;
#[cfg(test)]
mod term_boundary_tests;
#[cfg(test)]
mod term_tests;
mod terms;
#[cfg(test)]
mod tests;
mod writer;

use crate::context::StorageCost;
use crate::digest::sha256;
use crate::number::Rational;
use crate::term::Term;
use crate::value::{
    Binary64Value, ErasedPolynomial, KIND_BINARY64, KindDescriptor, Value,
    resolve_constructible_tag,
};
use crate::{Context, Error, FaultKind, LimitField, LimitScope, Result};

use answers::{AnswerKind, answer_codes, read_answer, write_answer};
use codes::{
    StoredClass, VERSION, evidence_code, evidence_from_code, stored_class_from_code, truth_code,
    truth_from_code,
};
use numerics::{NumericKind, read_numeric, write_numeric};
use payload::{StructuredKind, read_payload, rebuild, write_payload};
use polynomials::{check_polynomial, read_polynomial, write_polynomial};
use reader::Reader;
use results::{LeafKind, join_structured, read_leaf_value, split_structured, write_leaf};
use terms::{
    CALL_SHAPE, COMPLEX_ROOT_SHAPE, CONDITION_SHAPE, FORMAL_SHAPE, NAMED_SHAPE, NUMBER_SHAPE,
    PIECEWISE_SHAPE, POWER_SHAPE, PRODUCT_SHAPE, REAL_ROOT_SHAPE, SUM_SHAPE, SYMBOL_SHAPE,
};
use writer::Writer;

/// The wire tag of the kind `binary64`.
const BINARY64_TAG: u8 = KIND_BINARY64.tag();

/// The check that a receiver runs on the value of a stored verifiable result
/// before it trusts it.
pub(crate) trait ResultVerifier {
    /// Whether `value` passes the check of the receiver.
    ///
    /// # Errors
    ///
    /// The errors of the check itself, such as a request failure, which end
    /// the decoding as they are.
    fn verify(&mut self, value: &Value, context: &mut Context) -> Result<bool>;
}

/// The value kinds that the encoding covers.
#[derive(Clone, Copy)]
enum CoveredKind {
    Number,
    Binary64,
    /// The other kinds whose payload has no length.
    Leaf(LeafKind),
    /// The numerical values, whose payload has no length either.
    Numeric(NumericKind),
    /// The erased polynomials, whose cost is compared while they are read.
    Polynomial,
    /// The kinds made of terms and the number fields, whose payload begins with
    /// its length.
    Structured(StructuredKind),
    /// The other kinds whose payload begins with its length.
    Answer(AnswerKind),
}

/// The content of a value that passed the checks of the encoder.
enum Payload<'a> {
    Number(&'a Rational),
    Binary64(u64),
    /// The bytes after the tag of a kind without a length.
    Leaf(Vec<u8>),
    /// A polynomial whose fields meet their limits.
    Polynomial(&'a ErasedPolynomial),
    /// The codes before the length, which only some kinds have, and the bytes
    /// after it.
    Structured(Vec<u8>, Vec<u8>),
}

/// The fault of bytes, or of a value, outside the canonical encoding.
fn invalid(message: &str) -> Error {
    Error::new(FaultKind::InvalidEncoding, None, message)
}

// ---------------------------------------------------------------------------
// Encoding

/// The canonical encoding of `value`: the version byte, the tag and the
/// payload.
///
/// Checks `value` against `max_integer_bits`, `max_depth`, `max_nodes` and
/// `max_storage_bytes`, then writes it, charging one work unit per machine
/// word of each integer before converting it, and last charges every byte as
/// output.
///
/// # Errors
///
/// `Fault(Unsupported)` for a kind that the encoding does not cover;
/// `Fault(InvalidEncoding)` for a value whose payload is not of its kind;
/// `ResourceLimit` naming the exceeded field; and the request failures of the
/// charges.
pub(crate) fn encode_value(value: &Value, context: &mut Context) -> Result<Vec<u8>> {
    write_encoding(None, value, context)?.finish(context)
}

/// The canonical encoding of `value` stored as `class`: the version byte, the
/// class byte, the tag and the payload.
///
/// # Errors
///
/// As [`encode_value`].
pub(crate) fn encode_stored(
    class: StoredClass,
    value: &Value,
    context: &mut Context,
) -> Result<Vec<u8>> {
    write_encoding(Some(class), value, context)?.finish(context)
}

/// The content digest of `value`: the SHA-256 digest of its canonical
/// encoding.
///
/// Checks and charges as [`encode_value`], except that it charges one work
/// unit per encoded byte and no output, since it returns none of them. The
/// encoding must still fit in the output that is left.
///
/// # Errors
///
/// As [`encode_value`].
pub(crate) fn value_digest(value: &Value, context: &mut Context) -> Result<[u8; 32]> {
    let bytes = write_encoding(None, value, context)?.into_bytes();
    context.charge(bytes.len() as u64)?;
    Ok(sha256(&bytes))
}

/// The encoding of `value`, stored as `class` when there is one, not yet
/// charged as output.
fn write_encoding(
    class: Option<StoredClass>,
    value: &Value,
    context: &mut Context,
) -> Result<Writer> {
    let tag = value.descriptor().tag();
    let payload = admitted_payload(value, context)?;
    let mut writer = Writer::new();
    writer.byte(VERSION, context)?;
    if let Some(class) = class {
        writer.byte(class.code(), context)?;
    }
    writer.byte(tag, context)?;
    write_content(&payload, &mut writer, context)?;
    Ok(writer)
}

/// The kind that the encoding covers under the tag of `kind`.
fn covered_kind(kind: KindDescriptor) -> Result<CoveredKind> {
    match kind.tag() {
        0x00 => Ok(CoveredKind::Structured(StructuredKind::AnyShape)),
        0x01 => Ok(CoveredKind::Structured(StructuredKind::Divrem)),
        0x02 => Ok(CoveredKind::Structured(StructuredKind::Gcdex)),
        0x03 => Ok(CoveredKind::Answer(AnswerKind::Squarefree)),
        0x04 => Ok(CoveredKind::Answer(AnswerKind::RealRoots)),
        0x05 => Ok(CoveredKind::Answer(AnswerKind::RootCount)),
        0x06 => Ok(CoveredKind::Structured(StructuredKind::FunctionValue)),
        0x07 => Ok(CoveredKind::Answer(AnswerKind::Factorization)),
        0x08 => Ok(CoveredKind::Answer(AnswerKind::PartialFractions)),
        0x09 => Ok(CoveredKind::Answer(AnswerKind::RationalFunction)),
        0x0A => Ok(CoveredKind::Structured(StructuredKind::Query)),
        0x0B => Ok(CoveredKind::Answer(AnswerKind::Ring)),
        0x0C => Ok(CoveredKind::Answer(AnswerKind::FlatPolynomial)),
        0x0D => Ok(CoveredKind::Answer(AnswerKind::Division)),
        0x0E => Ok(CoveredKind::Answer(AnswerKind::FlatFactorization)),
        0x0F => Ok(CoveredKind::Structured(StructuredKind::Series)),
        0x10 => Ok(CoveredKind::Leaf(LeafKind::RealNumber)),
        0x11 => Ok(CoveredKind::Leaf(LeafKind::ComplexNumber)),
        0x12 => Ok(CoveredKind::Answer(AnswerKind::ComplexRoots)),
        0x13 => Ok(CoveredKind::Answer(AnswerKind::RealSet)),
        0x14 => Ok(CoveredKind::Answer(AnswerKind::Relation)),
        0x15 => Ok(CoveredKind::Structured(StructuredKind::NumberField)),
        0x16 => Ok(CoveredKind::Structured(StructuredKind::FieldElement)),
        NUMBER_SHAPE => Ok(CoveredKind::Number),
        shape @ (NAMED_SHAPE | REAL_ROOT_SHAPE | COMPLEX_ROOT_SHAPE | SYMBOL_SHAPE) => {
            Ok(CoveredKind::Leaf(LeafKind::LeafShape(shape)))
        }
        shape @ (CALL_SHAPE | PIECEWISE_SHAPE | FORMAL_SHAPE | POWER_SHAPE | PRODUCT_SHAPE
        | SUM_SHAPE | CONDITION_SHAPE) => {
            Ok(CoveredKind::Structured(StructuredKind::OneShape(shape)))
        }
        0x23 => Ok(CoveredKind::Leaf(LeafKind::TruthCode)),
        0x24 => Ok(CoveredKind::Leaf(LeafKind::EvidenceCode)),
        0x40 => Ok(CoveredKind::Numeric(NumericKind::Precision)),
        0x41 => Ok(CoveredKind::Numeric(NumericKind::RealBall)),
        0x42 => Ok(CoveredKind::Numeric(NumericKind::ComplexBall)),
        0x43 => Ok(CoveredKind::Numeric(NumericKind::RoundedReal)),
        BINARY64_TAG => Ok(CoveredKind::Binary64),
        0x4E => Ok(CoveredKind::Polynomial),
        _ => Err(Error::new(
            FaultKind::Unsupported,
            None,
            "the encoding does not cover this value kind yet",
        )),
    }
}

/// The content of `value` after the checks that the decoder will make, in the
/// order in which it makes them, so that what is encoded under some limits is
/// decoded under them too, as far as `max_input_bytes`, `max_work` and the
/// limits of validating the value again allow. Charges nothing for a `number`
/// and a `binary64`, and one unit per term for a `polynomial`; for the other
/// kinds, the charges of writing the payload and one unit per byte for reading
/// it once.
fn admitted_payload<'a>(value: &'a Value, context: &mut Context) -> Result<Payload<'a>> {
    let payload = match covered_kind(value.descriptor())? {
        CoveredKind::Number => Payload::Number(admitted_number(value, context)?),
        CoveredKind::Binary64 => match value.as_binary64() {
            Some(scalar) => Payload::Binary64(scalar.to_bits()),
            None => return Err(foreign_payload()),
        },
        CoveredKind::Leaf(kind) => match write_leaf(kind, value, context)? {
            Some(bytes) => Payload::Leaf(bytes),
            None => return Err(foreign_payload()),
        },
        CoveredKind::Numeric(kind) => match write_numeric(kind, value, context)? {
            Some(bytes) => Payload::Leaf(bytes),
            None => return Err(foreign_payload()),
        },
        CoveredKind::Polynomial => match value.downcast_atom::<ErasedPolynomial>() {
            Some(polynomial) => {
                check_polynomial(polynomial, context)?;
                Payload::Polynomial(polynomial)
            }
            None => return Err(foreign_payload()),
        },
        CoveredKind::Structured(kind) => {
            let Some((fields, terms)) = split_structured(kind, value) else {
                return Err(foreign_payload());
            };
            let codes = match kind {
                StructuredKind::Query => {
                    vec![truth_code(fields.truth), evidence_code(fields.evidence)]
                }
                _ => Vec::new(),
            };
            match write_payload(kind, &fields, terms, context)? {
                Some(bytes) => Payload::Structured(codes, bytes),
                None => return Err(foreign_payload()),
            }
        }
        CoveredKind::Answer(kind) => match write_answer(kind, value, context)? {
            Some(bytes) => Payload::Structured(answer_codes(value), bytes),
            None => return Err(foreign_payload()),
        },
    };
    context.check_storage(value.storage(), LimitScope::Value)?;
    Ok(payload)
}

/// The rational of a value of the kind `number`, after the checks of its bits
/// and its depth.
fn admitted_number<'a>(value: &'a Value, context: &Context) -> Result<&'a Rational> {
    let term = match value.downcast_atom::<Term>() {
        Some(term) => term,
        None => return Err(foreign_payload()),
    };
    let number = match term.as_number() {
        Some(number) => number,
        None => return Err(foreign_payload()),
    };
    context.check(LimitField::IntegerBits, number.numerator().bits())?;
    context.check(LimitField::IntegerBits, number.denominator().bits())?;
    context.check(LimitField::Depth, term.depth())?;
    Ok(number)
}

/// The fault of a value whose payload is not of its kind, which
/// `Value::from_atom` does not rule out.
fn foreign_payload() -> Error {
    invalid("the payload of the value is not of its kind")
}

/// Writes what follows the tag.
fn write_content(payload: &Payload<'_>, writer: &mut Writer, context: &mut Context) -> Result<()> {
    match payload {
        Payload::Number(number) => writer.rational(number, context),
        Payload::Binary64(bits) => writer.u64_big_endian(*bits, context),
        Payload::Leaf(bytes) => writer.append(bytes, context),
        Payload::Polynomial(polynomial) => write_polynomial(polynomial, writer, context),
        Payload::Structured(codes, bytes) => {
            writer.append(codes, context)?;
            writer.size(bytes.len() as u64, context)?;
            writer.append(bytes, context)
        }
    }
}

// ---------------------------------------------------------------------------
// Decoding

/// The value whose canonical encoding is `bytes`.
///
/// Reads the version and the tag, which no limit affects; then checks the
/// length of `bytes` against `max_input_bytes` and charges one work unit per
/// byte; then reads the payload, checking each declared amount before it
/// builds anything of that size; and last rejects bytes after the payload.
///
/// # Errors
///
/// `Fault(InvalidEncoding)` for bytes that are not the canonical encoding of
/// a value; `Fault(Unsupported)` for a reserved tag and for a registered kind
/// that the encoding does not cover; `ResourceLimit` naming the exceeded
/// field; and the request failures of the charges.
pub(crate) fn decode_value(bytes: &[u8], context: &mut Context) -> Result<Value> {
    let mut reader = Reader::new(bytes);
    read_version(&mut reader)?;
    read_value(reader, context)
}

/// [`decode_value`], and then the check that the digest of `bytes` is
/// `expected`, for one more work unit per byte.
///
/// # Errors
///
/// As [`decode_value`], and `Fault(VerificationFailure)` for canonical bytes
/// with another digest.
pub(crate) fn decode_value_with_digest(
    bytes: &[u8],
    expected: &[u8; 32],
    context: &mut Context,
) -> Result<Value> {
    let value = decode_value(bytes, context)?;
    context.charge(bytes.len() as u64)?;
    if sha256(bytes) != *expected {
        return Err(verification_failure(
            "the encoded value does not have the expected digest",
        ));
    }
    Ok(value)
}

/// The class and the value of the stored value whose canonical encoding is
/// `bytes`. A verifiable result is returned only after `verifier` accepted
/// its value; the other classes do not reach `verifier`.
///
/// Reads the class byte between the version and the tag and otherwise checks
/// and charges as [`decode_value`]; `verifier` runs last.
///
/// # Errors
///
/// As [`decode_value`]; `Fault(VerificationFailure)` when `verifier` rejects
/// the value; and the errors of `verifier`.
pub(crate) fn decode_stored<V: ResultVerifier>(
    bytes: &[u8],
    verifier: &mut V,
    context: &mut Context,
) -> Result<(StoredClass, Value)> {
    let mut reader = Reader::new(bytes);
    read_version(&mut reader)?;
    let class = stored_class_from_code(reader.byte()?)?;
    let value = read_value(reader, context)?;
    let accepted = match class {
        StoredClass::Data | StoredClass::ExpensiveResult => true,
        StoredClass::VerifiableResult => verifier.verify(&value, context)?,
    };
    if accepted {
        Ok((class, value))
    } else {
        Err(verification_failure(
            "the stored result failed the verification of the receiver",
        ))
    }
}

/// Reads the version byte.
fn read_version(reader: &mut Reader<'_>) -> Result<()> {
    if reader.byte()? == VERSION {
        Ok(())
    } else {
        Err(invalid("unknown version of the value encoding"))
    }
}

/// Reads the tag and the payload, which end the input of `reader`.
fn read_value(mut reader: Reader<'_>, context: &mut Context) -> Result<Value> {
    let kind = resolve_constructible_tag(reader.byte()?)?;
    let covered = covered_kind(kind)?;
    let length = reader.input_length();
    context.check(LimitField::InputBytes, length)?;
    context.charge(length)?;
    let value = match covered {
        CoveredKind::Number => {
            let number = reader.rational(context)?;
            let term = Term::number(number, context)?;
            Some(Value::from_atom(kind, term, context)?)
        }
        CoveredKind::Binary64 => {
            let bits = reader.u64_big_endian()?;
            let scalar = Binary64Value::from_bits(bits, context)?;
            Some(Value::from_binary64(scalar, context)?)
        }
        CoveredKind::Leaf(leaf) => read_leaf_value(leaf, kind, &mut reader, context)?,
        CoveredKind::Numeric(numeric) => read_numeric(numeric, kind, &mut reader, context)?,
        CoveredKind::Polynomial => {
            let fields = read_polynomial(&mut reader, context)?;
            reader.finish()?;
            let polynomial = accepted(fields.join(context)?)?;
            return Value::from_atom(kind, polynomial, context);
        }
        CoveredKind::Structured(structured) => {
            return read_structured(structured, kind, reader, context);
        }
        CoveredKind::Answer(answer) => read_answer(answer, kind, &mut reader, context)?,
    };
    reader.finish()?;
    accepted(value)
}

/// Reads a payload that begins with its length, which ends the input of
/// `reader`: the fields and their limits, the validation of the terms, the
/// bytes after the payload, and last the conditions on the value.
fn read_structured(
    structured: StructuredKind,
    kind: KindDescriptor,
    mut reader: Reader<'_>,
    context: &mut Context,
) -> Result<Value> {
    let decision = match structured {
        StructuredKind::Query => Some((
            truth_from_code(reader.byte()?)?,
            evidence_from_code(reader.byte()?)?,
        )),
        _ => None,
    };
    let length = reader.size(LimitField::InputBytes, context)?;
    let payload = reader.take(length)?;
    let read = read_payload(structured, payload, context)?;
    let terms = rebuild(&read.nodes, payload, context)?;
    let mut fields = read.fields;
    fields.validate(context)?;
    reader.finish()?;
    if let Some((truth, evidence)) = decision {
        fields.truth = truth;
        fields.evidence = evidence;
    }
    accepted(match terms {
        Some(terms) => join_structured(structured, kind, fields, &terms, context)?,
        None => None,
    })
}

/// The value that was read, or the fault of fields that can be read and that no
/// value of the library has.
fn accepted<T>(value: Option<T>) -> Result<T> {
    match value {
        Some(value) => Ok(value),
        None => Err(invalid(
            "the payload is not the canonical payload of a value of its kind",
        )),
    }
}

/// The fault of canonical bytes that fail a check of the receiver.
fn verification_failure(message: &str) -> Error {
    Error::new(FaultKind::VerificationFailure, None, message)
}
