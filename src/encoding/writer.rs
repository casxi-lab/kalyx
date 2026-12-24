//! The writer of the wire primitives.
//!
//! A [`Writer`] collects one encoding in a buffer of its own and gives it out
//! only after the whole of it was charged as output, so a failure leaves no
//! partial output. The buffer never grows beyond the output that is left. A
//! payload whose length comes before it is collected first, in a writer whose
//! bytes are not output: [`Writer::payload`] and [`Writer::scratch`].

use super::codes::TERMINATOR;
use super::reader::{is_identifier, not_an_identifier};
use crate::number::{Integer, Rational, words};
use crate::{Context, LimitField, Result};

/// The encoding written so far.
pub(super) struct Writer {
    bytes: Vec<u8>,
    room: WriterRoom,
}

/// What limits the bytes of a writer.
#[derive(Clone, Copy)]
enum WriterRoom {
    /// The output that is left.
    Output,
    /// `max_input_bytes`, which the length of a payload must meet.
    Payload,
    /// Nothing but the value, whose storage cost bounds the size of its bytes.
    Unbounded,
}

impl Writer {
    /// An empty encoding.
    pub(super) const fn new() -> Self {
        Self::with_room(WriterRoom::Output)
    }

    /// An empty payload whose length `max_input_bytes` limits.
    pub(super) const fn payload() -> Self {
        Self::with_room(WriterRoom::Payload)
    }

    /// An empty payload without a limit of its own.
    pub(super) const fn scratch() -> Self {
        Self::with_room(WriterRoom::Unbounded)
    }

    /// An empty writer with this room.
    const fn with_room(room: WriterRoom) -> Self {
        Self {
            bytes: Vec::new(),
            room,
        }
    }

    /// Charges the encoding as output and returns it.
    ///
    /// # Errors
    ///
    /// As [`Context::charge_output`]; a failure charges nothing.
    pub(super) fn finish(self, context: &mut Context) -> Result<Vec<u8>> {
        context.charge_output(self.bytes.len() as u64)?;
        Ok(self.bytes)
    }

    /// The encoding, not charged as output: for a caller that does not return
    /// it.
    pub(super) fn into_bytes(self) -> Vec<u8> {
        self.bytes
    }

    /// Checks that `more` more bytes fit: an encoding in `max_output_bytes`
    /// together with the output charged so far, and a payload in
    /// `max_input_bytes`.
    fn check_room(&self, more: u64, context: &Context) -> Result<()> {
        let written = (self.bytes.len() as u64).saturating_add(more);
        match self.room {
            WriterRoom::Output => {
                let total = context.output_used().saturating_add(written);
                context.check(LimitField::OutputBytes, total)
            }
            WriterRoom::Payload => context.check(LimitField::InputBytes, written),
            WriterRoom::Unbounded => Ok(()),
        }
    }

    /// Appends `more` after checking that there is room for it.
    ///
    /// # Errors
    ///
    /// `ResourceLimit` naming the limit of the writer when it does not fit.
    pub(super) fn append(&mut self, more: &[u8], context: &Context) -> Result<()> {
        self.check_room(more.len() as u64, context)?;
        self.bytes.extend_from_slice(more);
        Ok(())
    }

    /// One byte.
    ///
    /// # Errors
    ///
    /// As [`append`](Writer::append).
    pub(super) fn byte(&mut self, byte: u8, context: &Context) -> Result<()> {
        self.append(&[byte], context)
    }

    /// A size, a count or an exponent, as a varint.
    ///
    /// # Errors
    ///
    /// As [`natural`](Writer::natural).
    pub(super) fn size(&mut self, value: u64, context: &mut Context) -> Result<()> {
        self.natural(&Integer::from(value), context)
    }

    /// The magnitude of `value` as a varint: its base-255 digits, least
    /// significant first, and the terminator. Checks that there is room for
    /// the least bytes that the bits of `value` need, then charges one unit
    /// per machine word of `value`, and only then converts it. The caller
    /// checked its bits.
    ///
    /// # Errors
    ///
    /// As [`byte`](Writer::byte), and the request failures of the charge.
    pub(super) fn natural(&mut self, value: &Integer, context: &mut Context) -> Result<()> {
        let bits = value.bits();
        self.check_room(least_digits(bits) + 1, context)?;
        context.charge(words(bits))?;
        self.append(&value.to_base255_digits(), context)?;
        self.byte(TERMINATOR, context)
    }

    /// An integer: the sign byte, `0x01` for a negative number and `0x00`
    /// otherwise, and the magnitude.
    ///
    /// # Errors
    ///
    /// As [`natural`](Writer::natural).
    pub(super) fn integer(&mut self, value: &Integer, context: &mut Context) -> Result<()> {
        self.byte(u8::from(value.is_negative()), context)?;
        self.natural(value, context)
    }

    /// A rational: the numerator and the denominator.
    ///
    /// # Errors
    ///
    /// As [`natural`](Writer::natural).
    pub(super) fn rational(&mut self, value: &Rational, context: &mut Context) -> Result<()> {
        self.integer(value.numerator(), context)?;
        self.natural(value.denominator(), context)
    }

    /// An exponent: the sign byte and the magnitude.
    ///
    /// # Errors
    ///
    /// As [`natural`](Writer::natural).
    pub(super) fn exponent(&mut self, value: i64, context: &mut Context) -> Result<()> {
        self.integer(&Integer::from(value), context)
    }

    /// The eight bytes of `value`, the most significant first.
    ///
    /// # Errors
    ///
    /// As [`byte`](Writer::byte).
    pub(super) fn u64_big_endian(&mut self, value: u64, context: &Context) -> Result<()> {
        self.append(&value.to_be_bytes(), context)
    }

    /// An identifier: its length in bytes and its bytes.
    ///
    /// # Errors
    ///
    /// As [`natural`](Writer::natural), and `Fault(InvalidEncoding)` for a
    /// name that does not have the form of an identifier.
    pub(super) fn identifier(&mut self, name: &str, context: &mut Context) -> Result<()> {
        if !is_identifier(name.as_bytes()) {
            return Err(not_an_identifier());
        }
        self.text(name, context)
    }

    /// A string: its length in bytes and its bytes.
    ///
    /// # Errors
    ///
    /// As [`natural`](Writer::natural).
    pub(super) fn text(&mut self, text: &str, context: &mut Context) -> Result<()> {
        self.size(text.len() as u64, context)?;
        self.append(text.as_bytes(), context)
    }
}

/// The least digits of a number of `bits` bits: $\lceil b / 8 \rceil$, since a
/// digit holds less than 8 bits.
const fn least_digits(bits: u64) -> u64 {
    bits.div_ceil(8)
}
