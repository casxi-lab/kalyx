//! The operations of the command entry on the encoding of a value:
//! `encode-value`, `decode-value` and `value-digest`.
//!
//! Each operand is read through `super::operands`, as `literal` and `col-len`
//! read theirs, and the bytes themselves are written and read by
//! `crate::encoding`. Bytes appear in text as lowercase hexadecimal digits, two
//! for each byte, and a text that is written in any other way is rejected, so
//! an encoding has one text as it has one byte string.

use crate::encoding::{decode_value, unreturned_encoding, value_digest};
use crate::value::{Text, Value};
use crate::{Context, Error, FaultKind, Result, Settled};

use super::operands::{self, Reading, Table};
use super::values::answer_of;
use super::{Answer, Request};

/// The digits of a byte in text.
const DIGITS: &[u8; 16] = b"0123456789abcdef";

/// `encode-value`: the canonical encoding of a value, as hexadecimal digits in
/// an [`Answer::Text`].
pub(super) fn encode(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let value = operands::read_literal_input(name, table, &request.input, false, context)?;
    let digits = unreturned_encoding(&value, context).and_then(|bytes| text_of(&bytes, context));
    Ok(Settled::Value(Answer::Text(operands::in_operand(
        digits, name, 0,
    )?)))
}

/// `decode-value`: the value whose canonical encoding a string writes as
/// hexadecimal digits.
pub(super) fn decode(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let digits = operands::read_literal_input(name, table, &request.input, true, context)?;
    let answer = bytes_of(&digits, context)
        .and_then(|bytes| decode_value(&bytes, context))
        .and_then(|value| answer_of(value, context));
    Ok(Settled::Value(operands::in_operand(answer, name, 0)?))
}

/// `value-digest`: the SHA-256 digest of the canonical encoding of a value, as
/// 64 hexadecimal digits in an [`Answer::Text`].
pub(super) fn digest(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let value = operands::read_literal_input(name, table, &request.input, false, context)?;
    let digits = value_digest(&value, context).and_then(|digest| text_of(&digest, context));
    Ok(Settled::Value(Answer::Text(operands::in_operand(
        digits, name, 0,
    )?)))
}

/// The string of the hexadecimal digits of `bytes`, for one work unit per digit
/// before they are written and the charges of the string itself.
fn text_of(bytes: &[u8], context: &mut Context) -> Result<Value> {
    // `usize` is 64 bits wide on every target of the library.
    context.charge((bytes.len() as u64).saturating_mul(2))?;
    let mut digits = String::with_capacity(bytes.len().saturating_mul(2));
    for byte in bytes {
        for digit in [byte >> 4, byte & 0x0F] {
            digits.push(char::from(DIGITS[usize::from(digit)]));
        }
    }
    let text = Text::new(&digits, context)?;
    Value::from_text(text, context)
}

/// The bytes that the string `value` writes as hexadecimal digits, for one work
/// unit per digit before any is read.
///
/// # Errors
///
/// `Fault(Unsupported)` for a value of another kind, and
/// `Fault(InvalidEncoding)` for an odd number of digits or for a character that
/// is not a digit or a letter from `a` to `f`.
fn bytes_of(value: &Value, context: &mut Context) -> Result<Vec<u8>> {
    let Some(text) = value.as_text() else {
        return Err(Error::new(
            FaultKind::Unsupported,
            None,
            "an encoding is read from a string of hexadecimal digits",
        ));
    };
    let digits = text.as_str().as_bytes();
    // `usize` is 64 bits wide on every target of the library.
    context.charge(digits.len() as u64)?;
    let (pairs, rest) = digits.as_chunks::<2>();
    if !rest.is_empty() {
        return Err(not_digits());
    }
    pairs
        .iter()
        .map(|&[high, low]| Ok((digit_of(high)? << 4) | digit_of(low)?))
        .collect()
}

/// The value of the hexadecimal digit `byte`.
fn digit_of(byte: u8) -> Result<u8> {
    match byte {
        b'0'..=b'9' => Ok(byte - b'0'),
        b'a'..=b'f' => Ok(byte - b'a' + 10),
        _ => Err(not_digits()),
    }
}

/// The fault of a string that does not write bytes.
fn not_digits() -> Error {
    Error::new(
        FaultKind::InvalidEncoding,
        None,
        "the string is not an even number of lowercase hexadecimal digits",
    )
}
