//! Character positions of strings over their UTF-8 bytes.
//!
//! A string counts Unicode scalar values. Every byte whose two high bits are
//! not `10` starts a character, so the functions below find positions by an
//! index loop over the bytes of `str::as_bytes`, charging one unit for every
//! byte they scan, and take substrings by `str` range indexing at the offsets
//! they find. They are written in the code shapes that the proof tools
//! translate; the step of `str::chars` has no model in the tools' library.

use crate::{Context, Result};

/// Whether `byte` starts a character of a UTF-8 encoding: its two high bits
/// are not `10`, which marks a continuation byte.
fn starts_character(byte: u8) -> bool {
    byte & 0xC0 != 0x80
}

/// The number of characters of `text`, charging one unit for every byte.
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the length and slice operations of release 0.3 call it"
    )
)]
pub(super) fn char_count(text: &str, context: &mut Context) -> Result<usize> {
    let bytes = text.as_bytes();
    let mut count = 0;
    let mut index = 0;
    while index < bytes.len() {
        context.charge(1)?;
        if starts_character(bytes[index]) {
            count += 1;
        }
        index += 1;
    }
    Ok(count)
}

/// The byte offset at which character `position` of `text` starts, or the
/// length of `text` when it has no such character, charging one unit for
/// every byte scanned.
pub(super) fn char_offset(text: &str, position: usize, context: &mut Context) -> Result<usize> {
    let bytes = text.as_bytes();
    let mut seen = 0;
    let mut index = 0;
    while index < bytes.len() {
        context.charge(1)?;
        if starts_character(bytes[index]) {
            if seen == position {
                return Ok(index);
            }
            seen += 1;
        }
        index += 1;
    }
    Ok(bytes.len())
}

/// The characters of `text` from position `lo` up to but excluding position
/// `hi`, as a new string; the caller has checked that `lo <= hi` and that
/// `hi` is at most the number of characters. The copy itself is not charged:
/// the caller charges its cost first.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the slice operation of release 0.3 calls it")
)]
pub(super) fn text_slice(
    text: &str,
    lo: usize,
    hi: usize,
    context: &mut Context,
) -> Result<String> {
    let start = char_offset(text, lo, context)?;
    let end = char_offset(text, hi, context)?;
    Ok(text[start..end].to_owned())
}

/// The concatenation of two strings, charged one unit for every byte of the
/// result before it is built. The sum of the two lengths cannot overflow,
/// since each is at most `isize::MAX`.
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the concatenation operation of release 0.3 calls it"
    )
)]
pub(super) fn concat_text(a: &str, b: &str, context: &mut Context) -> Result<String> {
    let length = a.len() + b.len();
    context.charge(length as u64)?;
    let mut text = String::with_capacity(length);
    text.push_str(a);
    text.push_str(b);
    Ok(text)
}
