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
//! The encoding covers the kinds `number` and `binary64`; every other
//! registered kind fails with [`FaultKind::Unsupported`] in both directions.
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

#[cfg(test)]
mod boundary_tests;
mod codes;
mod reader;
#[cfg(test)]
mod tests;
mod writer;

use crate::context::StorageCost;
use crate::digest::sha256;
use crate::number::Rational;
use crate::term::Term;
use crate::value::{
    Binary64Value, KIND_BINARY64, KindDescriptor, Value, resolve_constructible_tag,
};
use crate::{Context, Error, FaultKind, LimitField, LimitScope, Result};

use codes::{StoredClass, VERSION, stored_class_from_code};
use reader::Reader;
use writer::Writer;

/// The wire tag of the kind `number`.
const NUMBER_TAG: u8 = 0x17;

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
}

/// The content of a value that passed the checks of the encoder.
enum Payload<'a> {
    Number(&'a Rational),
    Binary64(u64),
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
    let payload = admitted_payload(value, context)?;
    let mut writer = Writer::new();
    writer.byte(VERSION, context)?;
    if let Some(class) = class {
        writer.byte(class.code(), context)?;
    }
    write_payload(&payload, &mut writer, context)?;
    Ok(writer)
}

/// The kind that the encoding covers under the tag of `kind`.
fn covered_kind(kind: KindDescriptor) -> Result<CoveredKind> {
    match kind.tag() {
        NUMBER_TAG => Ok(CoveredKind::Number),
        BINARY64_TAG => Ok(CoveredKind::Binary64),
        _ => Err(Error::new(
            FaultKind::Unsupported,
            None,
            "the encoding does not cover this value kind yet",
        )),
    }
}

/// The content of `value` after the checks that the decoder will make, in the
/// order in which it makes them, so that what is encoded under some limits is
/// decoded under them too, as far as `max_input_bytes` and `max_work` allow.
/// Charges nothing.
fn admitted_payload<'a>(value: &'a Value, context: &Context) -> Result<Payload<'a>> {
    let payload = match covered_kind(value.descriptor())? {
        CoveredKind::Number => Payload::Number(admitted_number(value, context)?),
        CoveredKind::Binary64 => match value.as_binary64() {
            Some(scalar) => Payload::Binary64(scalar.to_bits()),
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

/// Writes the tag and the payload.
fn write_payload(payload: &Payload<'_>, writer: &mut Writer, context: &mut Context) -> Result<()> {
    match payload {
        Payload::Number(number) => {
            writer.byte(NUMBER_TAG, context)?;
            writer.rational(number, context)
        }
        Payload::Binary64(bits) => {
            writer.byte(BINARY64_TAG, context)?;
            writer.u64_big_endian(*bits, context)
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
            Value::from_atom(kind, term, context)?
        }
        CoveredKind::Binary64 => {
            let bits = reader.u64_big_endian()?;
            let scalar = Binary64Value::from_bits(bits, context)?;
            Value::from_binary64(scalar, context)?
        }
    };
    reader.finish()?;
    Ok(value)
}

/// The fault of canonical bytes that fail a check of the receiver.
fn verification_failure(message: &str) -> Error {
    Error::new(FaultKind::VerificationFailure, None, message)
}
