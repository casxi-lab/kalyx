//! The numerical values: the settings of an evaluation, the two enclosures and
//! a rounded value.
//!
//! The decoder takes the fields as they are written, since the constructors of
//! the library round or need more bits than the fields have, and
//! [`NumericAtom::is_acceptable`] then says whether the library has the value.
//! The encoder writes the fields and reads them once, so both sides make the
//! same checks in the same order.

use crate::command::{ComplexBallAnswer, RealBallAnswer};
use crate::context::Storage;
use crate::numerical::{ComplexBall, Precision, RealBall, RoundedReal};
use crate::value::{AtomPayload, KindDescriptor, Value};
use crate::{Context, Guarantee, LimitField, Result};

use super::codes::{
    guarantee_code, guarantee_from_code, method_code, method_from_code, ordering_code,
    ordering_from_code, rounding_code, rounding_from_code,
};
use super::fields::{AtomRead, Standing};
use super::invalid;
use super::reader::Reader;
use super::writer::Writer;

/// The machine width of the bits, the guards and the bits of a ball.
const BITS_WIDTH: u64 = u32::MAX as u64;

/// A kind of numerical values.
#[derive(Clone, Copy)]
pub(super) enum NumericKind {
    Precision,
    RealBall,
    ComplexBall,
    RoundedReal,
}

/// A numerical value as its fields say it, which the library may not have.
enum NumericAtom {
    Settings(Precision),
    Real(RealBallAnswer),
    Complex(ComplexBallAnswer),
    Rounded(RoundedReal),
}

impl NumericAtom {
    /// Whether the library has this value: the conditions of its constructors
    /// that are not checked while the fields are read.
    fn is_acceptable(&self) -> bool {
        match self {
            Self::Settings(precision) => precision.is_admissible(),
            Self::Real(answer) => answer.ball().is_rounded(),
            Self::Complex(answer) => {
                answer.ball().real().is_rounded() && answer.ball().imaginary().is_rounded()
            }
            Self::Rounded(rounded) => rounded.is_attainable(),
        }
    }

    /// The storage cost of the value.
    fn storage(&self) -> Storage {
        match self {
            Self::Settings(precision) => precision.atom_storage(),
            Self::Real(answer) => answer.atom_storage(),
            Self::Complex(answer) => answer.atom_storage(),
            Self::Rounded(rounded) => rounded.atom_storage(),
        }
    }

    /// The value of the kind `descriptor`, after the check of its storage cost.
    fn into_value(self, descriptor: KindDescriptor, context: &mut Context) -> Result<Value> {
        match self {
            Self::Settings(precision) => Value::from_atom(descriptor, precision, context),
            Self::Real(answer) => Value::from_atom(descriptor, answer, context),
            Self::Complex(answer) => Value::from_atom(descriptor, answer, context),
            Self::Rounded(rounded) => Value::from_atom(descriptor, rounded, context),
        }
    }
}

// ---------------------------------------------------------------------------
// Writing

/// The payload of `value`, or `None` when it is not of the kind `kind`. Makes
/// the checks that a receiver makes while it reads the fields; the storage cost
/// is left to the caller.
///
/// # Errors
///
/// `ResourceLimit` for a field above its limit, and the request failures of the
/// charges.
pub(super) fn write_numeric(
    kind: NumericKind,
    value: &Value,
    context: &mut Context,
) -> Result<Option<Vec<u8>>> {
    let mut writer = Writer::scratch();
    if !write_atom(kind, value, &mut writer, context)? {
        return Ok(None);
    }
    let payload = writer.into_bytes();
    context.charge(payload.len() as u64)?;
    let atom = read_atom(kind, &mut Reader::new(&payload), context)?;
    if atom.is_acceptable() {
        Ok(Some(payload))
    } else {
        Ok(None)
    }
}

/// Writes the fields of `value`; `false`, with nothing written, when it is not
/// of the kind `kind`.
fn write_atom(
    kind: NumericKind,
    value: &Value,
    writer: &mut Writer,
    context: &mut Context,
) -> Result<bool> {
    match kind {
        NumericKind::Precision => match value.downcast_atom::<Precision>() {
            Some(precision) => write_precision(precision, writer, context)?,
            None => return Ok(false),
        },
        NumericKind::RealBall => match value.downcast_atom::<RealBallAnswer>() {
            Some(answer) => write_real_ball(answer, writer, context)?,
            None => return Ok(false),
        },
        NumericKind::ComplexBall => match value.downcast_atom::<ComplexBallAnswer>() {
            Some(answer) => write_complex_ball(answer, writer, context)?,
            None => return Ok(false),
        },
        NumericKind::RoundedReal => match value.downcast_atom::<RoundedReal>() {
            Some(rounded) => write_rounded_real(rounded, writer, context)?,
            None => return Ok(false),
        },
    }
    Ok(true)
}

/// Writes the seven fields of the settings of an evaluation.
fn write_precision(
    precision: &Precision,
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    writer.size(u64::from(precision.bits()), context)?;
    writer.byte(rounding_code(precision.rounding()), context)?;
    writer.rational(precision.absolute_tolerance(), context)?;
    writer.rational(precision.relative_tolerance(), context)?;
    writer.size(u64::from(precision.initial_guard_bits()), context)?;
    writer.size(u64::from(precision.max_guard_bits()), context)?;
    writer.size(precision.max_iterations() as u64, context)
}

/// Writes the endpoints, the metadata and the bits of a real enclosure.
fn write_real_ball(
    answer: &RealBallAnswer,
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    let ball = answer.ball();
    writer.rational(ball.lower(), context)?;
    writer.rational(ball.upper(), context)?;
    writer.byte(guarantee_code(answer.guarantee()), context)?;
    writer.size(u64::from(answer.bits()), context)?;
    writer.size(u64::from(answer.working_bits()), context)?;
    writer.size(u64::from(ball.bits()), context)?;
    writer.byte(method_code(answer.method()), context)
}

/// Writes the endpoints, the metadata and the bits of a complex enclosure, the
/// real part before the imaginary one.
fn write_complex_ball(
    answer: &ComplexBallAnswer,
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    let (real, imaginary) = (answer.ball().real(), answer.ball().imaginary());
    writer.rational(real.lower(), context)?;
    writer.rational(real.upper(), context)?;
    writer.rational(imaginary.lower(), context)?;
    writer.rational(imaginary.upper(), context)?;
    writer.byte(guarantee_code(answer.guarantee()), context)?;
    writer.size(u64::from(answer.bits()), context)?;
    writer.size(u64::from(answer.working_bits()), context)?;
    writer.size(u64::from(real.bits()), context)?;
    writer.size(u64::from(imaginary.bits()), context)?;
    writer.byte(method_code(answer.method()), context)
}

/// Writes the value, the rounding mode, the bits and the relation of a rounded
/// value.
fn write_rounded_real(
    rounded: &RoundedReal,
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    writer.rational(rounded.value(), context)?;
    writer.byte(rounding_code(rounded.rounding()), context)?;
    writer.size(u64::from(rounded.bits()), context)?;
    writer.byte(ordering_code(rounded.relation()), context)
}

// ---------------------------------------------------------------------------
// Reading

/// Reads the payload of `kind` and builds its value, or rejects it when the
/// fields can be read and the library has no such value. The storage cost is checked
/// in both cases.
///
/// # Errors
///
/// `Fault(InvalidEncoding)` for fields that no value has whatever the limits
/// are; `ResourceLimit` for a field or the storage cost above its limit; and
/// the request failures of the charges.
pub(super) fn read_numeric(
    kind: NumericKind,
    descriptor: KindDescriptor,
    standing: Standing,
    reader: &mut Reader<'_>,
    context: &mut Context,
) -> Result<AtomRead> {
    let atom = read_atom(kind, reader, context)?;
    let acceptable = atom.is_acceptable();
    standing.admit(atom.storage(), context)?;
    let mut read = AtomRead::of(atom.into_value(descriptor, context)?, 0);
    if !acceptable {
        read.value = None;
    }
    Ok(read)
}

/// Reads the fields of `kind`.
fn read_atom(
    kind: NumericKind,
    reader: &mut Reader<'_>,
    context: &mut Context,
) -> Result<NumericAtom> {
    match kind {
        NumericKind::Precision => read_precision(reader, context),
        NumericKind::RealBall => read_real_ball(reader, context),
        NumericKind::ComplexBall => read_complex_ball(reader, context),
        NumericKind::RoundedReal => read_rounded_real(reader, context),
    }
}

/// Reads the seven fields of the settings of an evaluation. The maximum guard
/// counts on top of the bits, and the initial one has only its machine width.
fn read_precision(reader: &mut Reader<'_>, context: &mut Context) -> Result<NumericAtom> {
    let bits = read_positive_bits(reader, context)?;
    let rounding = rounding_from_code(reader.byte()?)?;
    let absolute = reader.rational(context)?;
    let relative = reader.rational(context)?;
    let field = LimitField::IntegerBits;
    let initial = reader.amount(BITS_WIDTH, 0, field, BITS_WIDTH, context)?;
    // Not negative, since the bits met the same limit.
    let room = bits_limit(context).saturating_sub(u64::from(bits));
    let maximum = reader.amount(room, u64::from(bits), field, BITS_WIDTH, context)?;
    let iterations = reader.amount(u64::MAX, 0, field, u64::MAX, context)?;
    Ok(NumericAtom::Settings(Precision::from_fields(
        bits,
        rounding,
        absolute,
        relative,
        (initial as u32, maximum as u32),
        iterations as usize,
    )))
}

/// Reads the endpoints, the metadata and the bits of a real enclosure.
fn read_real_ball(reader: &mut Reader<'_>, context: &mut Context) -> Result<NumericAtom> {
    let lower = reader.rational(context)?;
    let upper = reader.rational(context)?;
    check_interval(lower.at_most_scratch(&upper, context)?)?;
    let (guarantee, bits, working) = read_metadata(reader, context)?;
    let ball_bits = read_bits(reader, context)?;
    let method = method_from_code(reader.byte()?)?;
    let ball = RealBall::from_fields(lower, upper, ball_bits);
    Ok(NumericAtom::Real(RealBallAnswer::new(
        ball, guarantee, bits, working, method,
    )))
}

/// Reads the endpoints of both parts, of which the order is checked when all
/// four have been read, then the metadata and the bits of a complex enclosure.
fn read_complex_ball(reader: &mut Reader<'_>, context: &mut Context) -> Result<NumericAtom> {
    let real_lower = reader.rational(context)?;
    let real_upper = reader.rational(context)?;
    let imaginary_lower = reader.rational(context)?;
    let imaginary_upper = reader.rational(context)?;
    check_interval(real_lower.at_most_scratch(&real_upper, context)?)?;
    check_interval(imaginary_lower.at_most_scratch(&imaginary_upper, context)?)?;
    let (guarantee, bits, working) = read_metadata(reader, context)?;
    let real_bits = read_bits(reader, context)?;
    let imaginary_bits = read_bits(reader, context)?;
    let method = method_from_code(reader.byte()?)?;
    let ball = ComplexBall::from_fields(
        RealBall::from_fields(real_lower, real_upper, real_bits),
        RealBall::from_fields(imaginary_lower, imaginary_upper, imaginary_bits),
    );
    Ok(NumericAtom::Complex(ComplexBallAnswer::new(
        ball, guarantee, bits, working, method,
    )))
}

/// Reads the value, the rounding mode, the bits and the relation of a rounded
/// value.
fn read_rounded_real(reader: &mut Reader<'_>, context: &mut Context) -> Result<NumericAtom> {
    let value = reader.rational(context)?;
    let rounding = rounding_from_code(reader.byte()?)?;
    let bits = read_positive_bits(reader, context)?;
    let relation = ordering_from_code(reader.byte()?)?;
    Ok(NumericAtom::Rounded(RoundedReal::from_fields(
        value, bits, rounding, relation,
    )))
}

/// Reads the guarantee, the requested bits and the working bits of an
/// enclosure; the last are at least the requested ones.
fn read_metadata(reader: &mut Reader<'_>, context: &mut Context) -> Result<(Guarantee, u32, u32)> {
    let guarantee = guarantee_from_code(reader.byte()?)?;
    let bits = read_positive_bits(reader, context)?;
    let working = read_bits(reader, context)?;
    if working < bits {
        return Err(invalid("the working bits are below the requested bits"));
    }
    Ok((guarantee, bits, working))
}

/// Reads bits that `max_integer_bits` and their machine width limit.
fn read_bits(reader: &mut Reader<'_>, context: &Context) -> Result<u32> {
    let bits = reader.bounded_size(LimitField::IntegerBits, BITS_WIDTH, context)?;
    Ok(bits as u32)
}

/// As [`read_bits`], for bits that are at least 1.
fn read_positive_bits(reader: &mut Reader<'_>, context: &Context) -> Result<u32> {
    let bits = read_bits(reader, context)?;
    if bits == 0 {
        return Err(invalid("a precision of 0 bits"));
    }
    Ok(bits)
}

/// The smaller of `max_integer_bits` and the machine width of the bits.
fn bits_limit(context: &Context) -> u64 {
    let given = context.limits().max_integer_bits;
    if given < BITS_WIDTH {
        given
    } else {
        BITS_WIDTH
    }
}

/// Rejects endpoints that are not in order.
fn check_interval(ordered: bool) -> Result<()> {
    if ordered {
        Ok(())
    } else {
        Err(invalid("the lower endpoint is above the upper one"))
    }
}
