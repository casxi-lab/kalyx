//! The writer of the wire primitives.
//!
//! A [`Writer`] collects one encoding in a buffer of its own and gives it out
//! only after the whole of it was charged as output, so a failure leaves no
//! partial output. The buffer never grows beyond the output that is left.

use super::codes::TERMINATOR;
use super::reader::{is_identifier, not_an_identifier};
use crate::number::{Integer, Rational, words};
use crate::{Context, LimitField, Result};

/// The encoding written so far.
pub(super) struct Writer {
    bytes: Vec<u8>,
}

impl Writer {
    /// An empty encoding.
    pub(super) const fn new() -> Self {
        Self { bytes: Vec::new() }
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

    /// Appends `more` after checking that the encoding still fits in
    /// `max_output_bytes` together with the output charged so far.
    fn append(&mut self, more: &[u8], context: &Context) -> Result<()> {
        let written = (self.bytes.len() as u64).saturating_add(more.len() as u64);
        let total = context.output_used().saturating_add(written);
        context.check(LimitField::OutputBytes, total)?;
        self.bytes.extend_from_slice(more);
        Ok(())
    }

    /// One byte.
    ///
    /// # Errors
    ///
    /// `ResourceLimit` with `LimitField::OutputBytes` when it does not fit.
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
    /// significant first, and the terminator. Charges one unit per machine
    /// word of `value` before the conversion. The caller checked its bits.
    ///
    /// # Errors
    ///
    /// As [`byte`](Writer::byte), and the request failures of the charge.
    pub(super) fn natural(&mut self, value: &Integer, context: &mut Context) -> Result<()> {
        context.charge(words(value.bits()))?;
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
        self.size(name.len() as u64, context)?;
        self.append(name.as_bytes(), context)
    }
}
