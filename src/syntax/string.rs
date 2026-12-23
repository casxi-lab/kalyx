//! String literals: the characters between two `"`, and their escapes.
//!
//! A string literal is one token, so nothing in it is read as syntax. Every
//! character stands for itself, without normalization, except the quote, the
//! backslash and the control characters, which are written as escapes: `\"`,
//! `\\`, `\n`, `\r`, `\t`, and `\u{...}` with the one to six hexadecimal
//! digits of a Unicode scalar value. The lexer finds the end of the token and
//! rejects a malformed one at its first malformed character; the parser then
//! reads the characters of the token again to decode them.

use crate::{Error, FaultKind, Result};

use super::tree::SyntaxRange;

/// The most hexadecimal digits of a `\u{...}` escape.
const MAX_DIGITS: usize = 6;

/// A character of a string literal: its value, and the position after the
/// character or the escape that it is written as.
#[derive(Clone, Copy)]
struct SyntaxCharacter {
    value: char,
    end: usize,
}

/// The end of the string literal whose opening quote is at byte `open` of
/// `source`: the position after its closing quote.
///
/// # Errors
///
/// `Fault(Syntax)` at the first malformed place: the range of a control
/// character; the range of an escape, up to the first character that it does
/// not admit; or, when the closing quote is missing, the range from the
/// opening quote to the end of the source.
pub(super) fn string_end(source: &str, open: usize) -> Result<usize> {
    let mut index = open + 1;
    while let Some(character) = character_at(source, open, index)? {
        index = character.end;
    }
    Ok(index + 1)
}

/// The text that the string literal over `range` of `source` stands for.
///
/// # Errors
///
/// As [`string_end`], which has read the literal before.
pub(super) fn string_text(source: &str, range: SyntaxRange) -> Result<String> {
    let mut text = String::new();
    let mut index = range.start + 1;
    while let Some(character) = character_at(source, range.start, index)? {
        text.push(character.value);
        index = character.end;
    }
    Ok(text)
}

/// The character at byte `at` of the string literal opened at `open`, or
/// `None` at its closing quote.
fn character_at(source: &str, open: usize, at: usize) -> Result<Option<SyntaxCharacter>> {
    let value = match char_at(source, at) {
        Some(value) => value,
        None => return Err(unterminated(source, open)),
    };
    let end = at + value.len_utf8();
    if value == '"' {
        Ok(None)
    } else if value == '\\' {
        let character = escape_at(source, open, at)?;
        Ok(Some(character))
    } else if value.is_control() {
        Err(malformed(
            SyntaxRange::new(at, end),
            "a control character in a string is written as an escape",
        ))
    } else {
        Ok(Some(SyntaxCharacter { value, end }))
    }
}

/// The character of the escape whose backslash is at byte `at` of the string
/// literal opened at `open`.
fn escape_at(source: &str, open: usize, at: usize) -> Result<SyntaxCharacter> {
    let kind = match char_at(source, at + 1) {
        Some(kind) => kind,
        None => return Err(unterminated(source, open)),
    };
    let end = at + 1 + kind.len_utf8();
    let value = match kind {
        '"' => '"',
        '\\' => '\\',
        'n' => '\n',
        'r' => '\r',
        't' => '\t',
        'u' => return code_point_at(source, at),
        _ => {
            return Err(malformed(
                SyntaxRange::new(at, end),
                "an unknown escape in a string",
            ));
        }
    };
    Ok(SyntaxCharacter { value, end })
}

/// The character of the `\u{...}` escape whose backslash is at byte `at`.
fn code_point_at(source: &str, at: usize) -> Result<SyntaxCharacter> {
    let bytes = source.as_bytes();
    let brace = at + 2;
    if !matches!(bytes.get(brace), Some(b'{')) {
        return Err(malformed(
            SyntaxRange::new(at, brace),
            "a `\\u` escape without its `{`",
        ));
    }
    let first = brace + 1;
    let (digits, value) = hexadecimal(bytes, first);
    let last = first + digits;
    if digits == 0 || !matches!(bytes.get(last), Some(b'}')) {
        let end = match char_at(source, last) {
            Some(found) => last + found.len_utf8(),
            None => last,
        };
        return Err(malformed(
            SyntaxRange::new(at, end),
            "a `\\u{...}` escape has one to six hexadecimal digits",
        ));
    }
    let end = last + 1;
    match char::from_u32(value) {
        Some(value) => Ok(SyntaxCharacter { value, end }),
        None => Err(malformed(
            SyntaxRange::new(at, end),
            "a `\\u{...}` escape names no Unicode scalar value",
        )),
    }
}

/// The number of hexadecimal digits from `first` on, at most [`MAX_DIGITS`],
/// and their value.
fn hexadecimal(bytes: &[u8], first: usize) -> (usize, u32) {
    let mut digits = 0;
    let mut value: u32 = 0;
    while let Some(digit) = digit_at(bytes, first, digits) {
        value = value * 16 + digit;
        digits += 1;
    }
    (digits, value)
}

/// The value of digit `position` of the hexadecimal digits from `first` on, or
/// `None` where they end.
fn digit_at(bytes: &[u8], first: usize, position: usize) -> Option<u32> {
    if position == MAX_DIGITS {
        return None;
    }
    match bytes.get(first + position) {
        Some(byte) => char::from(*byte).to_digit(16),
        None => None,
    }
}

/// The character that starts at byte `at` of `source`, or `None` at its end.
fn char_at(source: &str, at: usize) -> Option<char> {
    match source.get(at..) {
        Some(rest) => rest.chars().next(),
        None => None,
    }
}

/// The syntax error of the string literal opened at `open` that the end of
/// the source leaves open.
fn unterminated(source: &str, open: usize) -> Error {
    malformed(
        SyntaxRange::new(open, source.len()),
        "a string without its closing quote",
    )
}

/// A syntax error at `range`.
fn malformed(range: SyntaxRange, message: &str) -> Error {
    Error::new(FaultKind::Syntax, range.span(), message)
}
