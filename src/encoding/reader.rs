//! The strict reader of the wire primitives.
//!
//! A [`Reader`] walks the bytes of one encoding, which its caller charged
//! before reading a payload. Every primitive has one spelling, and any other
//! one is `Fault(InvalidEncoding)`: a varint with a zero as its last digit, a
//! negative zero, a fraction that is not in lowest terms. A primitive whose
//! size the input declares checks it against its limit before it allocates or
//! skips anything of that size: at most as many digits are read as the limit
//! can need.

use super::codes::TERMINATOR;
use super::invalid;
use crate::number::{Integer, Rational};
use crate::term::{continues_name, starts_name};
use crate::{Context, Error, LimitField, Result};

/// The radix of a varint.
const RADIX: u64 = 255;

/// The digits of a varint at the start of some bytes.
enum DigitScan {
    /// This many digits, followed by the terminator.
    Ended(usize),
    /// The bytes end before the terminator.
    Truncated,
    /// More digits than the cap.
    BeyondCap,
}

/// A cursor over the bytes of one encoding.
pub(super) struct Reader<'a> {
    bytes: &'a [u8],
    // Invariant: position <= bytes.len().
    position: usize,
}

impl<'a> Reader<'a> {
    /// A reader at the start of `bytes`.
    pub(super) const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, position: 0 }
    }

    /// The length of the whole input, read or not.
    pub(super) const fn input_length(&self) -> u64 {
        self.bytes.len() as u64
    }

    /// The end of the encoding.
    ///
    /// # Errors
    ///
    /// `Fault(InvalidEncoding)` when bytes are left.
    pub(super) fn finish(&self) -> Result<()> {
        if self.position == self.bytes.len() {
            Ok(())
        } else {
            Err(invalid("bytes after the end of the encoded value"))
        }
    }

    /// One byte.
    ///
    /// # Errors
    ///
    /// `Fault(InvalidEncoding)` at the end of the input.
    pub(super) fn byte(&mut self) -> Result<u8> {
        if self.position < self.bytes.len() {
            let byte = self.bytes[self.position];
            self.position += 1;
            Ok(byte)
        } else {
            Err(truncated())
        }
    }

    /// The next `length` bytes.
    ///
    /// # Errors
    ///
    /// `Fault(InvalidEncoding)` when fewer are left.
    pub(super) fn take(&mut self, length: u64) -> Result<&'a [u8]> {
        let left = self.bytes.len() - self.position;
        if length > left as u64 {
            return Err(truncated());
        }
        let start = self.position;
        self.position = start + length as usize;
        Ok(&self.bytes[start..self.position])
    }

    /// The digits of a varint of at most `cap` digits, least significant
    /// first. More digits exceed `field`, whose limit no number of `cap + 1`
    /// digits meets.
    fn digits(&mut self, cap: u64, field: LimitField, context: &Context) -> Result<&'a [u8]> {
        let rest = &self.bytes[self.position..];
        let length = match scan_digits(rest, cap) {
            DigitScan::Ended(length) => length,
            DigitScan::Truncated => return Err(truncated()),
            DigitScan::BeyondCap => {
                // The amount is unknown, since reading stopped: this check
                // reports it as unbounded and always fails.
                context.check_bound_at(field, None, None)?;
                return Err(invalid("a varint has too many digits"));
            }
        };
        if length > 0 && rest[length - 1] == 0 {
            return Err(invalid("a varint ends in a zero digit"));
        }
        self.position += length + 1;
        Ok(&rest[..length])
    }

    /// A size, a count or an exponent that `field` limits.
    ///
    /// # Errors
    ///
    /// `Fault(InvalidEncoding)` for a truncated or non-canonical varint, and
    /// `ResourceLimit` naming `field` for a number above its limit.
    pub(super) fn size(&mut self, field: LimitField, context: &Context) -> Result<u64> {
        let limit = context.limits().get(field);
        let digits = self.digits(digit_count(limit), field, context)?;
        let value = digits_value(digits);
        if value <= u128::from(limit) {
            return Ok(value as u64);
        }
        // The value is above the limit, so this check always fails.
        context.check_bound_at(field, narrow(value), None)?;
        Err(invalid("a size is above its limit"))
    }

    /// A natural number of at most `max_integer_bits` bits.
    ///
    /// # Errors
    ///
    /// `Fault(InvalidEncoding)` for a truncated or non-canonical varint, and
    /// `ResourceLimit` with `LimitField::IntegerBits` for a larger number.
    pub(super) fn natural(&mut self, context: &Context) -> Result<Integer> {
        let cap = digit_cap(context.limits().max_integer_bits);
        let digits = self.digits(cap, LimitField::IntegerBits, context)?;
        let value = match Integer::from_base255_digits(digits) {
            Some(value) => value,
            None => return Err(invalid("a varint has a digit outside its radix")),
        };
        context.check(LimitField::IntegerBits, value.bits())?;
        Ok(value)
    }

    /// An integer: a sign byte and the magnitude.
    ///
    /// # Errors
    ///
    /// As [`natural`](Reader::natural), and `Fault(InvalidEncoding)` for a
    /// sign byte other than `0x00` and `0x01` and for a negative zero.
    pub(super) fn integer(&mut self, context: &Context) -> Result<Integer> {
        let sign = self.byte()?;
        if sign > 1 {
            return Err(invalid("a sign byte is neither 0x00 nor 0x01"));
        }
        let magnitude = self.natural(context)?;
        if sign == 0 {
            return Ok(magnitude);
        }
        if magnitude.is_zero() {
            return Err(invalid("a zero has a negative sign"));
        }
        Ok(magnitude.negated())
    }

    /// A rational in lowest terms: the numerator and the denominator.
    ///
    /// # Errors
    ///
    /// As [`integer`](Reader::integer); `Fault(InvalidEncoding)` for a zero
    /// denominator and for parts with a common factor; and the request
    /// failures of the charge of the reduction.
    pub(super) fn rational(&mut self, context: &mut Context) -> Result<Rational> {
        let numerator = self.integer(context)?;
        let denominator = self.natural(context)?;
        if denominator.is_zero() {
            return Err(invalid("a fraction has a zero denominator"));
        }
        let bits = denominator.bits();
        let value = Rational::new(numerator, denominator, context)?;
        // A common factor is at least 2, so cancelling it takes at least one
        // bit off the denominator.
        if value.denominator().bits() != bits {
            return Err(invalid("a fraction is not in lowest terms"));
        }
        Ok(value)
    }

    /// Eight bytes, the most significant first.
    ///
    /// # Errors
    ///
    /// `Fault(InvalidEncoding)` when fewer are left.
    pub(super) fn u64_big_endian(&mut self) -> Result<u64> {
        Ok(big_endian_value(self.take(8)?))
    }

    /// An identifier: its length in bytes, which `max_input_bytes` limits, and
    /// its bytes.
    ///
    /// Only the form of the name is checked; whether a name of this form is
    /// reserved is up to the kind that holds it.
    ///
    /// # Errors
    ///
    /// As [`size`](Reader::size), and `Fault(InvalidEncoding)` for bytes that
    /// do not have the form of an identifier.
    pub(super) fn identifier(&mut self, context: &Context) -> Result<&'a str> {
        let length = self.size(LimitField::InputBytes, context)?;
        let bytes = self.take(length)?;
        if !is_identifier(bytes) {
            return Err(not_an_identifier());
        }
        match std::str::from_utf8(bytes) {
            Ok(name) => Ok(name),
            Err(_) => Err(not_an_identifier()),
        }
    }
}

/// The fault of an input that ends too early.
fn truncated() -> Error {
    invalid("the encoded value is truncated")
}

/// The fault of a name that is not an identifier.
pub(super) fn not_an_identifier() -> Error {
    invalid("a name is not a letter or `_` followed by letters, digits and `_`")
}

/// Scans the digits at the start of `bytes` up to the terminator, and stops
/// at the first digit beyond `cap`.
fn scan_digits(bytes: &[u8], cap: u64) -> DigitScan {
    let mut index = 0;
    while index < bytes.len() {
        if bytes[index] == TERMINATOR {
            return DigitScan::Ended(index);
        }
        if index as u64 >= cap {
            return DigitScan::BeyondCap;
        }
        index += 1;
    }
    DigitScan::Truncated
}

/// The most digits of a number of `bits` bits: $\lceil b / 7 \rceil$, since a
/// digit holds more than 7 bits.
const fn digit_cap(bits: u64) -> u64 {
    bits.div_ceil(7)
}

/// The number of digits of `value`, at most 9; zero has none.
fn digit_count(value: u64) -> u64 {
    let mut rest = value;
    let mut count = 0;
    while rest > 0 {
        rest /= RADIX;
        count += 1;
    }
    count
}

/// The number of at most 9 `digits`, least significant first.
fn digits_value(digits: &[u8]) -> u128 {
    let mut value: u128 = 0;
    let mut index = digits.len();
    while index > 0 {
        index -= 1;
        value = value * u128::from(RADIX) + u128::from(digits[index]);
    }
    value
}

/// `value` as a `u64`, or `None` when it does not fit.
fn narrow(value: u128) -> Option<u64> {
    if value <= u128::from(u64::MAX) {
        Some(value as u64)
    } else {
        None
    }
}

/// The number of at most 8 `bytes`, most significant first.
fn big_endian_value(bytes: &[u8]) -> u64 {
    let mut value: u64 = 0;
    let mut index = 0;
    while index < bytes.len() {
        value = (value << 8) | u64::from(bytes[index]);
        index += 1;
    }
    value
}

/// Whether `name` has the form of an identifier, an ASCII letter or `_`
/// followed by ASCII letters, digits and `_`: the rule of the symbol names,
/// without that of the reserved names.
pub(super) fn is_identifier(name: &[u8]) -> bool {
    if name.is_empty() || !starts_name(name[0]) {
        return false;
    }
    let mut index = 1;
    while index < name.len() {
        if !continues_name(name[index]) {
            return false;
        }
        index += 1;
    }
    true
}
