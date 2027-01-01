//! Canonical binary encoding of values: one byte string per value, a strict
//! decoder, the content digest of a value, and the key under which a host can
//! store the result of a request. The framing of stored values is not public.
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
//! A collection, an iterator or a function with the values that it has captured
//! is read part by part, with an explicit stack,
//! and each part is checked as it is read; the encoder first walks the value,
//! which checks its fields and lists what to write, then checks the depth and
//! the storage cost of the whole, and only then writes.
//!
//! The encoding covers every kind of the library; a kind that a caller has
//! registered fails with [`FaultKind::Unsupported`]. The byte format, the table
//! that maps the formal specification to these functions, and the error mapping
//! are stated in the component contract, `docs/components/encoding/contract.md`.

mod algebra;
#[cfg(test)]
mod answer_tests;
mod answers;
#[cfg(test)]
mod boundary_tests;
mod cache_key;
#[cfg(test)]
mod cache_key_tests;
mod codes;
#[cfg(test)]
mod collection_boundary_tests;
#[cfg(test)]
mod collection_tests;
mod containers;
mod fields;
mod keys;
mod multivariate;
#[cfg(test)]
mod numeric_tests;
mod numerics;
mod payload;
mod pieces;
#[cfg(test)]
mod polynomial_tests;
mod polynomials;
mod positions;
#[cfg(test)]
mod program_tests;
mod programs;
mod reader;
mod results;
mod root_lists;
#[cfg(test)]
mod round_trip_tests;
#[cfg(test)]
mod seed_tests;
mod sets;
mod stages;
mod streams;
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
use crate::random::RandomStream;
use crate::term::Term;
use crate::value::{
    AtomPayload, Binary64Value, ErasedPolynomial, KIND_BINARY64, KIND_RANDOM_STREAM,
    KindDescriptor, Value, resolve_constructible_tag,
};
use crate::{Context, Error, FaultKind, LimitField, LimitScope, Result};

pub use cache_key::{
    CacheKey, CacheKeyInput, CalledFunction, ENGINE_VERSION, EngineVersion, EnvironmentAnchor,
    EvaluationMode, ExternalDependency, VariableBinding, compute_cache_key,
};

use answers::{AnswerKind, answer_codes, read_answer, write_answer};
use codes::{
    LIST_TAG, StoredClass, VERSION, evidence_code, evidence_from_code, stored_class_from_code,
    truth_code, truth_from_code,
};
use containers::read_nested;
use fields::{AtomRead, Standing};
use numerics::{NumericKind, read_numeric, write_numeric};
use payload::{StructuredKind, read_payload, rebuild, write_payload};
use pieces::{Piece, list_pieces, write_pieces};
use polynomials::{check_polynomial, read_polynomial, write_polynomial};
use reader::Reader;
use results::{LeafKind, join_structured, read_leaf_value, split_structured, write_leaf};
use streams::{read_stream, write_stream};
use terms::{
    CALL_SHAPE, COMPLEX_ROOT_SHAPE, CONDITION_SHAPE, FORMAL_SHAPE, NAMED_SHAPE, NUMBER_SHAPE,
    PIECEWISE_SHAPE, POWER_SHAPE, PRODUCT_SHAPE, REAL_ROOT_SHAPE, SUM_SHAPE, SYMBOL_SHAPE,
};
use writer::Writer;

/// The wire tag of the kind `binary64`.
const BINARY64_TAG: u8 = KIND_BINARY64.tag();

/// The wire tag of the kind `random-stream`.
const STREAM_TAG: u8 = KIND_RANDOM_STREAM.tag();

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
    /// A string.
    Text,
    /// A kind whose values hold other values, or a program, whose syntax is read
    /// and written like that of a function.
    Nesting(NestingKind),
    /// Any other kind.
    Atom(AtomKind),
}

/// The kinds whose values hold other values, and the programs.
#[derive(Clone, Copy)]
enum NestingKind {
    List,
    Tuple,
    Record,
    Map,
    Iterator,
    Function,
    Program,
}

/// The kinds whose values hold no other value.
#[derive(Clone, Copy)]
enum AtomKind {
    Number,
    Binary64,
    /// The random streams, whose path counts against `max_depth`.
    Stream,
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
/// Checks the fields, the depth and the storage cost of `value` against their
/// limits, in the order that the component contract states for each kind, charging
/// one work unit per machine word of each integer before converting it, and last
/// charges every byte as output.
///
/// # Errors
///
/// `Fault(Unsupported)` for a kind that the encoding does not cover;
/// `Fault(InvalidEncoding)` for a value whose payload is not of its kind;
/// `ResourceLimit` naming the exceeded field; and the request failures of the
/// charges.
pub fn encode_value(value: &Value, context: &mut Context) -> Result<Vec<u8>> {
    write_encoding(None, value, context)?.finish(context)
}

/// The canonical encoding of `value` stored as `class`: the version byte, the
/// class byte, the tag and the payload.
///
/// # Errors
///
/// As [`encode_value`].
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "no public entry writes or reads stored values yet"
    )
)]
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
/// ```
/// use kalyx::context::CancelFlag;
/// use kalyx::encoding::{encode_value, value_digest};
/// use kalyx::value::{Value, truth_from_bool};
/// use kalyx::{Context, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let value = Value::from_truth(truth_from_bool(true), &mut context)?;
/// let digest = value_digest(&value, &mut context)?;
/// assert_eq!(context.output_used(), 0);
///
/// // Equal values have equal encodings, and so equal digests.
/// let same = Value::from_truth(truth_from_bool(true), &mut context)?;
/// assert_eq!(value_digest(&same, &mut context)?, digest);
/// assert_eq!(encode_value(&value, &mut context)?, [0x01, 0x23, 0x11]);
/// # Ok::<(), kalyx::Error>(())
/// ```
///
/// # Errors
///
/// As [`encode_value`].
pub fn value_digest(value: &Value, context: &mut Context) -> Result<[u8; 32]> {
    Ok(sha256(&unreturned_encoding(value, context)?))
}

/// The canonical encoding of `value` for a caller that does not return it as
/// bytes: one work unit per encoded byte is charged, and no output. Otherwise as
/// [`encode_value`], and the encoding must still fit in the output that is left.
///
/// # Errors
///
/// As [`encode_value`].
pub(crate) fn unreturned_encoding(value: &Value, context: &mut Context) -> Result<Vec<u8>> {
    let bytes = write_encoding(None, value, context)?.into_bytes();
    // `usize` is 64 bits wide on every target of the library.
    context.charge(bytes.len() as u64)?;
    Ok(bytes)
}

/// The encoding of `value`, stored as `class` when there is one, not yet
/// charged as output.
fn write_encoding(
    class: Option<StoredClass>,
    value: &Value,
    context: &mut Context,
) -> Result<Writer> {
    let tag = value.descriptor().tag();
    let pieces = match covered_kind(value.descriptor())? {
        CoveredKind::Atom(atom) => vec![Piece::Atom(tag, admitted_payload(atom, value, context)?)],
        CoveredKind::Text | CoveredKind::Nesting(_) => list_pieces(value, context)?,
    };
    let mut writer = Writer::new();
    writer.byte(VERSION, context)?;
    if let Some(class) = class {
        writer.byte(class.code(), context)?;
    }
    write_pieces(&pieces, &mut writer, context)?;
    Ok(writer)
}

/// The kind that the encoding covers under the tag of `kind`.
fn covered_kind(kind: KindDescriptor) -> Result<CoveredKind> {
    match kind.tag() {
        0x44 => Ok(CoveredKind::Text),
        LIST_TAG => Ok(CoveredKind::Nesting(NestingKind::List)),
        0x46 => Ok(CoveredKind::Nesting(NestingKind::Tuple)),
        0x47 => Ok(CoveredKind::Nesting(NestingKind::Record)),
        0x48 => Ok(CoveredKind::Nesting(NestingKind::Map)),
        0x49 => Ok(CoveredKind::Nesting(NestingKind::Iterator)),
        0x4A => Ok(CoveredKind::Nesting(NestingKind::Function)),
        0x4B => Ok(CoveredKind::Nesting(NestingKind::Program)),
        tag => Ok(CoveredKind::Atom(atom_kind(tag)?)),
    }
}

/// The kind without values inside that the encoding covers under `tag`.
fn atom_kind(tag: u8) -> Result<AtomKind> {
    match tag {
        0x00 => Ok(AtomKind::Structured(StructuredKind::AnyShape)),
        0x01 => Ok(AtomKind::Structured(StructuredKind::Divrem)),
        0x02 => Ok(AtomKind::Structured(StructuredKind::Gcdex)),
        0x03 => Ok(AtomKind::Answer(AnswerKind::Squarefree)),
        0x04 => Ok(AtomKind::Answer(AnswerKind::RealRoots)),
        0x05 => Ok(AtomKind::Answer(AnswerKind::RootCount)),
        0x06 => Ok(AtomKind::Structured(StructuredKind::FunctionValue)),
        0x07 => Ok(AtomKind::Answer(AnswerKind::Factorization)),
        0x08 => Ok(AtomKind::Answer(AnswerKind::PartialFractions)),
        0x09 => Ok(AtomKind::Answer(AnswerKind::RationalFunction)),
        0x0A => Ok(AtomKind::Structured(StructuredKind::Query)),
        0x0B => Ok(AtomKind::Answer(AnswerKind::Ring)),
        0x0C => Ok(AtomKind::Answer(AnswerKind::FlatPolynomial)),
        0x0D => Ok(AtomKind::Answer(AnswerKind::Division)),
        0x0E => Ok(AtomKind::Answer(AnswerKind::FlatFactorization)),
        0x0F => Ok(AtomKind::Structured(StructuredKind::Series)),
        0x10 => Ok(AtomKind::Leaf(LeafKind::RealNumber)),
        0x11 => Ok(AtomKind::Leaf(LeafKind::ComplexNumber)),
        0x12 => Ok(AtomKind::Answer(AnswerKind::ComplexRoots)),
        0x13 => Ok(AtomKind::Answer(AnswerKind::RealSet)),
        0x14 => Ok(AtomKind::Answer(AnswerKind::Relation)),
        0x15 => Ok(AtomKind::Structured(StructuredKind::NumberField)),
        0x16 => Ok(AtomKind::Structured(StructuredKind::FieldElement)),
        NUMBER_SHAPE => Ok(AtomKind::Number),
        shape @ (NAMED_SHAPE | REAL_ROOT_SHAPE | COMPLEX_ROOT_SHAPE | SYMBOL_SHAPE) => {
            Ok(AtomKind::Leaf(LeafKind::LeafShape(shape)))
        }
        shape @ (CALL_SHAPE | PIECEWISE_SHAPE | FORMAL_SHAPE | POWER_SHAPE | PRODUCT_SHAPE
        | SUM_SHAPE | CONDITION_SHAPE) => Ok(AtomKind::Structured(StructuredKind::OneShape(shape))),
        0x23 => Ok(AtomKind::Leaf(LeafKind::TruthCode)),
        0x24 => Ok(AtomKind::Leaf(LeafKind::EvidenceCode)),
        0x40 => Ok(AtomKind::Numeric(NumericKind::Precision)),
        0x41 => Ok(AtomKind::Numeric(NumericKind::RealBall)),
        0x42 => Ok(AtomKind::Numeric(NumericKind::ComplexBall)),
        0x43 => Ok(AtomKind::Numeric(NumericKind::RoundedReal)),
        BINARY64_TAG => Ok(AtomKind::Binary64),
        STREAM_TAG => Ok(AtomKind::Stream),
        0x4E => Ok(AtomKind::Polynomial),
        0x4F => Ok(AtomKind::Leaf(LeafKind::Scope)),
        _ => Err(Error::new(
            FaultKind::Unsupported,
            None,
            "the encoding does not cover this value kind",
        )),
    }
}

/// The content of `value`, a whole value of the kind `atom`, after the checks
/// that the decoder will make, in the order in which it makes them, so that
/// what is encoded under some limits is decoded under them too, as far as
/// `max_input_bytes`, `max_work` and the limits of validating the value again
/// allow. Charges as [`checked_payload`].
fn admitted_payload<'a>(
    atom: AtomKind,
    value: &'a Value,
    context: &mut Context,
) -> Result<Payload<'a>> {
    let (payload, depth) = checked_payload(atom, value, true, context)?;
    context.check(LimitField::Depth, depth)?;
    context.check_storage(value.storage(), LimitScope::Value)?;
    Ok(payload)
}

/// The content of `value` of the kind `atom` and its depth, 0 without a term,
/// after the checks of its fields. The depth and the storage cost are left to
/// the caller; a payload with a length is checked against both by itself while
/// it is read again. `is_whole` says that no other value stands around `value`.
///
/// Charges nothing for a `number`, a `binary64`, a `truth` and an `evidence`,
/// one unit per term that is written for a `polynomial`, also for those of its
/// ring and its coefficients, and the charges of writing the payload for an
/// `assumption-scope` and a `random-stream`; for the other kinds, these charges
/// and one unit per byte for reading it once.
fn checked_payload<'a>(
    atom: AtomKind,
    value: &'a Value,
    is_whole: bool,
    context: &mut Context,
) -> Result<(Payload<'a>, u64)> {
    match atom {
        AtomKind::Number => Ok((Payload::Number(checked_number(value, context)?), 1)),
        AtomKind::Binary64 => match value.as_binary64() {
            Some(scalar) => Ok((Payload::Binary64(scalar.to_bits()), 0)),
            None => Err(foreign_payload()),
        },
        AtomKind::Stream => match value.downcast_atom::<RandomStream>() {
            Some(stream) => Ok((Payload::Leaf(write_stream(stream, context)?), 0)),
            None => Err(foreign_payload()),
        },
        AtomKind::Leaf(kind) => match write_leaf(kind, value, is_whole, context)? {
            Some(bytes) => Ok((Payload::Leaf(bytes), kind.depth())),
            None => Err(foreign_payload()),
        },
        AtomKind::Numeric(kind) => match write_numeric(kind, value, context)? {
            Some(bytes) => Ok((Payload::Leaf(bytes), 0)),
            None => Err(foreign_payload()),
        },
        AtomKind::Polynomial => match value.downcast_atom::<ErasedPolynomial>() {
            Some(polynomial) => {
                check_polynomial(polynomial, context)?;
                Ok((Payload::Polynomial(polynomial), 0))
            }
            None => Err(foreign_payload()),
        },
        AtomKind::Structured(kind) => {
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
                Some((bytes, depth)) => Ok((Payload::Structured(codes, bytes), depth)),
                None => Err(foreign_payload()),
            }
        }
        AtomKind::Answer(kind) => match write_answer(kind, value, context)? {
            Some((bytes, depth)) => Ok((Payload::Structured(answer_codes(value), bytes), depth)),
            None => Err(foreign_payload()),
        },
    }
}

/// The rational of a value of the kind `number`, after the checks of its bits.
fn checked_number<'a>(value: &'a Value, context: &Context) -> Result<&'a Rational> {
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
/// a value; `Fault(Unsupported)` for a reserved tag; `ResourceLimit` naming the
/// exceeded field; and the request failures of the charges.
pub fn decode_value(bytes: &[u8], context: &mut Context) -> Result<Value> {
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
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "awaits a caller that holds the digest of an encoding"
    )
)]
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
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "no public entry writes or reads stored values yet"
    )
)]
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
    match covered {
        CoveredKind::Atom(atom) => {
            let read = read_atom(atom, kind, Standing::Alone, &mut reader, context)?;
            reader.finish()?;
            accepted(read.value)
        }
        CoveredKind::Text | CoveredKind::Nesting(_) => {
            accepted(read_nested(covered, reader, context)?)
        }
    }
}

/// Reads the payload of a value of the kind `atom`, whose tag was read. A value
/// that stands alone ends the input of `reader`, which some kinds check before
/// they build the value. Inside another value, the storage cost is compared
/// together with that of what was read before; the depth is only compared by
/// itself, and the caller adds the levels around the value.
///
/// # Errors
///
/// `Fault(InvalidEncoding)` for a payload that cannot be read, apart from one
/// with a length inside another value, as [`Standing::readable`] says;
/// `ResourceLimit` for a field, the depth, the validation or the storage cost;
/// `Fault(Internal)` for a broken invariant; and the request failures of the
/// charges.
fn read_atom(
    atom: AtomKind,
    kind: KindDescriptor,
    standing: Standing,
    reader: &mut Reader<'_>,
    context: &mut Context,
) -> Result<AtomRead> {
    match atom {
        AtomKind::Number => {
            let number = reader.rational(context)?;
            standing.admit(number.storage(), context)?;
            let term = Term::number(number, context)?;
            Ok(AtomRead::of(Value::from_atom(kind, term, context)?, 1))
        }
        AtomKind::Binary64 => {
            let bits = reader.u64_big_endian()?;
            let scalar = Binary64Value::from_bits(bits, context)?;
            standing.admit(scalar.atom_storage(), context)?;
            Ok(AtomRead::of(Value::from_binary64(scalar, context)?, 0))
        }
        AtomKind::Stream => {
            let stream = read_stream(standing, reader, context)?;
            Ok(AtomRead::of(Value::from_random_stream(stream, context)?, 0))
        }
        AtomKind::Leaf(leaf) => read_leaf_value(leaf, kind, standing, reader, context),
        AtomKind::Numeric(numeric) => read_numeric(numeric, kind, standing, reader, context),
        AtomKind::Polynomial => {
            let fields = read_polynomial(standing.held(), reader, context)?;
            standing.finish(reader)?;
            match fields.join(context)? {
                Some(polynomial) => {
                    let value = Value::from_atom(kind, polynomial, context)?;
                    Ok(AtomRead::of(value, 0))
                }
                None => Ok(AtomRead::rejected(fields.cost, 0)),
            }
        }
        AtomKind::Structured(structured) => {
            read_structured(structured, kind, standing, reader, context)
        }
        AtomKind::Answer(answer) => read_answer(answer, kind, standing, reader, context),
    }
}

/// Reads a payload that begins with its length: the fields and their limits,
/// the validation of the terms, the bytes after the payload of a value that
/// stands alone, and last the conditions on the value.
fn read_structured(
    structured: StructuredKind,
    kind: KindDescriptor,
    standing: Standing,
    reader: &mut Reader<'_>,
    context: &mut Context,
) -> Result<AtomRead> {
    let decision = match structured {
        StructuredKind::Query => Some((
            truth_from_code(reader.byte()?)?,
            evidence_from_code(reader.byte()?)?,
        )),
        _ => None,
    };
    let length = reader.size(LimitField::InputBytes, context)?;
    let payload = reader.take(length)?;
    let read = read_payload(structured, payload, standing.held(), context)?;
    let rejected = AtomRead::rejected(read.cost, read.depth);
    let Some(parts) = standing.readable(read.fields)? else {
        return Ok(rejected);
    };
    let terms = rebuild(&parts.nodes, payload, context)?;
    let mut fields = parts.fields;
    fields.validate(context)?;
    standing.finish(reader)?;
    if let Some((truth, evidence)) = decision {
        fields.truth = truth;
        fields.evidence = evidence;
    }
    let value = match terms {
        Some(terms) => join_structured(structured, kind, fields, &terms, context)?,
        None => None,
    };
    Ok(match value {
        Some(value) => AtomRead::of(value, read.depth),
        None => rejected,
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
