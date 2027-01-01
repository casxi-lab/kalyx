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
use crate::term::{EXPONENT_WIDTH, continues_name, starts_name};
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
#[derive(Clone, Copy)]
pub(super) struct Reader<'a> {
    bytes: &'a [u8],
    // Invariant: position <= bytes.len().
    position: usize,
    /// The most nodes that a count has said there are, with those before it.
    declared: u64,
}

impl<'a> Reader<'a> {
    /// A reader at the start of `bytes`.
    pub(super) const fn new(bytes: &'a [u8]) -> Self {
        Self {
            bytes,
            position: 0,
            declared: 0,
        }
    }

    /// The whole input, read or not.
    pub(super) const fn input(&self) -> &'a [u8] {
        self.bytes
    }

    /// The number of bytes read so far.
    pub(super) const fn position(&self) -> usize {
        self.position
    }

    /// The least nodes that the counts read so far leave room for, with the
    /// `used` nodes of each. A count that cannot be read counts as the least
    /// number with as many digits as it has.
    pub(super) const fn declared_nodes(&self) -> u64 {
        self.declared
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
    /// first. More digits exceed the smaller of `field` and `width`, which no
    /// number of `cap + 1` digits meets.
    fn digits(
        &mut self,
        cap: u64,
        field: LimitField,
        width: u64,
        context: &Context,
    ) -> Result<&'a [u8]> {
        let rest = &self.bytes[self.position..];
        let length = match scan_digits(rest, cap) {
            DigitScan::Ended(length) => length,
            DigitScan::Truncated => return Err(truncated()),
            DigitScan::BeyondCap => {
                // The amount is unknown, since reading stopped: this check
                // reports it as unbounded and always fails.
                context.check_width_at(field, width, None, None)?;
                return Err(invalid("a varint has too many digits"));
            }
        };
        self.pass_digits(length)
    }

    /// The next `length` digits, which the terminator follows.
    fn pass_digits(&mut self, length: usize) -> Result<&'a [u8]> {
        let rest = &self.bytes[self.position..];
        if length > 0 && rest[length - 1] == 0 {
            return Err(invalid("a varint ends in a zero digit"));
        }
        self.position += length + 1;
        Ok(&rest[..length])
    }

    /// A position, or another number that the parts of the value read before
    /// bound by `most`.
    ///
    /// # Errors
    ///
    /// `Fault(InvalidEncoding)` for a truncated or non-canonical varint and for
    /// a number above `most`, whatever the limits are.
    pub(super) fn index(&mut self, most: u64) -> Result<u64> {
        let length = match scan_digits(&self.bytes[self.position..], digit_count(most)) {
            DigitScan::Ended(length) => length,
            DigitScan::Truncated => return Err(truncated()),
            DigitScan::BeyondCap => return Err(beyond_its_bound()),
        };
        let value = digits_value(self.pass_digits(length)?);
        if value > u128::from(most) {
            return Err(beyond_its_bound());
        }
        Ok(value as u64)
    }

    /// A size or a count that `field` limits.
    ///
    /// # Errors
    ///
    /// `Fault(InvalidEncoding)` for a truncated or non-canonical varint, and
    /// `ResourceLimit` naming `field` for a number above its limit.
    pub(super) fn size(&mut self, field: LimitField, context: &Context) -> Result<u64> {
        self.bounded_size(field, u64::MAX, context)
    }

    /// A size that both `field` and the machine width `width` limit.
    ///
    /// # Errors
    ///
    /// As [`size`](Reader::size), for a number above the smaller of the two.
    pub(super) fn bounded_size(
        &mut self,
        field: LimitField,
        width: u64,
        context: &Context,
    ) -> Result<u64> {
        let given = context.limits().get(field);
        let limit = if width < given { width } else { given };
        self.amount(limit, 0, field, width, context)
    }

    /// A count of items that cost at least one node each: at most the nodes
    /// that `max_nodes` leaves besides the open frames, the temporaries and
    /// `used` nodes of the value.
    ///
    /// # Errors
    ///
    /// As [`size`](Reader::size), for `LimitField::Nodes`.
    pub(super) fn count(&mut self, used: u64, context: &Context) -> Result<usize> {
        let held = context.retained().nodes.saturating_add(used);
        let left = context.limits().max_nodes.saturating_sub(held);
        let digits = written_digits(&self.bytes[self.position..], digit_count(left));
        self.declare(used.saturating_add(least_with_digits(digits)));
        let count = self.amount(left, used, LimitField::Nodes, u64::MAX, context)?;
        self.declare(used.saturating_add(count));
        Ok(count as usize)
    }

    /// Notes that the value has at least `nodes` nodes.
    fn declare(&mut self, nodes: u64) {
        if nodes > self.declared {
            self.declared = nodes;
        }
    }

    /// An amount of at most `limit`. A larger one, with the `used` that comes
    /// on top of it, exceeds the smaller of `field` and `width`.
    ///
    /// # Errors
    ///
    /// As [`size`](Reader::size), for a number above `limit`.
    pub(super) fn amount(
        &mut self,
        limit: u64,
        used: u64,
        field: LimitField,
        width: u64,
        context: &Context,
    ) -> Result<u64> {
        let digits = self.digits(digit_count(limit), field, width, context)?;
        let value = digits_value(digits);
        if value <= u128::from(limit) {
            return Ok(value as u64);
        }
        // The sum is above the limit of the field, so this check always fails.
        let total = narrow(value.saturating_add(u128::from(used)));
        context.check_width_at(field, width, total, None)?;
        Err(invalid("an amount is above its limit"))
    }

    /// A degree or the index of a root, which `max_exponent` and the largest
    /// `i64` limit.
    ///
    /// # Errors
    ///
    /// As [`bounded_size`](Reader::bounded_size), for `LimitField::Exponent`.
    pub(super) fn degree(&mut self, context: &Context) -> Result<u64> {
        self.bounded_size(LimitField::Exponent, EXPONENT_WIDTH, context)
    }

    /// An exponent: a sign byte and its magnitude, which `max_exponent` and
    /// `width`, at most the largest `i64`, limit.
    ///
    /// # Errors
    ///
    /// As [`integer`](Reader::integer) for the sign, and as
    /// [`bounded_size`](Reader::bounded_size) for the magnitude.
    pub(super) fn exponent(&mut self, width: u64, context: &Context) -> Result<i64> {
        let negative = self.sign()?;
        let magnitude = self.bounded_size(LimitField::Exponent, width, context)?;
        check_sign(negative, magnitude == 0)?;
        // At most the largest i64, so the cast and the negation are exact.
        let magnitude = magnitude as i64;
        Ok(if negative { -magnitude } else { magnitude })
    }

    /// A natural number of at most `max_integer_bits` bits.
    ///
    /// # Errors
    ///
    /// `Fault(InvalidEncoding)` for a truncated or non-canonical varint, and
    /// `ResourceLimit` with `LimitField::IntegerBits` for a larger number.
    pub(super) fn natural(&mut self, context: &Context) -> Result<Integer> {
        self.bounded_natural(u64::MAX, context)
    }

    /// A natural number whose bits both `max_integer_bits` and `width` limit.
    ///
    /// # Errors
    ///
    /// As [`natural`](Reader::natural), for the smaller of the two.
    pub(super) fn bounded_natural(&mut self, width: u64, context: &Context) -> Result<Integer> {
        let field = LimitField::IntegerBits;
        let given = context.limits().max_integer_bits;
        let cap = digit_cap(if width < given { width } else { given });
        let digits = self.digits(cap, field, width, context)?;
        let value = match Integer::from_base255_digits(digits) {
            Some(value) => value,
            None => return Err(invalid("a varint has a digit outside its radix")),
        };
        context.check_width_at(field, width, Some(value.bits()), None)?;
        Ok(value)
    }

    /// An integer: a sign byte and the magnitude.
    ///
    /// # Errors
    ///
    /// As [`natural`](Reader::natural), and `Fault(InvalidEncoding)` for a
    /// sign byte other than `0x00` and `0x01` and for a negative zero.
    pub(super) fn integer(&mut self, context: &Context) -> Result<Integer> {
        let negative = self.sign()?;
        let magnitude = self.natural(context)?;
        check_sign(negative, magnitude.is_zero())?;
        if negative {
            Ok(magnitude.negated())
        } else {
            Ok(magnitude)
        }
    }

    /// A sign byte: whether it is that of a negative number.
    fn sign(&mut self) -> Result<bool> {
        match self.byte()? {
            0x00 => Ok(false),
            0x01 => Ok(true),
            _ => Err(invalid("a sign byte is neither 0x00 nor 0x01")),
        }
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
        self.fraction(numerator, context)
    }

    /// A coefficient of a polynomial: a rational that is not 0.
    ///
    /// # Errors
    ///
    /// As [`rational`](Reader::rational), and `Fault(InvalidEncoding)` for the
    /// numerator 0, before the denominator is read.
    pub(super) fn coefficient(&mut self, context: &mut Context) -> Result<Rational> {
        let numerator = self.integer(context)?;
        if numerator.is_zero() {
            return Err(invalid("a coefficient of a polynomial is 0"));
        }
        self.fraction(numerator, context)
    }

    /// The rational with `numerator`, whose denominator is read here.
    fn fraction(&mut self, numerator: Integer, context: &mut Context) -> Result<Rational> {
        let denominator = self.natural(context)?;
        reduced(numerator, denominator, context)
    }

    /// Eight bytes, the most significant first.
    ///
    /// # Errors
    ///
    /// `Fault(InvalidEncoding)` when fewer are left.
    pub(super) fn u64_big_endian(&mut self) -> Result<u64> {
        Ok(big_endian_value(self.take(8)?))
    }

    /// A string: its length in bytes, which `max_input_bytes` limits, and its
    /// UTF-8 bytes.
    ///
    /// # Errors
    ///
    /// As [`size`](Reader::size), and `Fault(InvalidEncoding)` for bytes that
    /// are not UTF-8.
    pub(super) fn text(&mut self, context: &Context) -> Result<&'a str> {
        let length = self.size(LimitField::InputBytes, context)?;
        match std::str::from_utf8(self.take(length)?) {
            Ok(text) => Ok(text),
            Err(_) => Err(invalid("a string is not UTF-8")),
        }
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

/// The rational `numerator` over `denominator`, which is not negative.
///
/// # Errors
///
/// `Fault(InvalidEncoding)` for a zero denominator and for parts with a common
/// factor; and the request failures of the charge of the reduction.
pub(super) fn reduced(
    numerator: Integer,
    denominator: Integer,
    context: &mut Context,
) -> Result<Rational> {
    if denominator.is_zero() {
        return Err(invalid("a fraction has a zero denominator"));
    }
    let bits = denominator.bits();
    let value = Rational::new(numerator, denominator, context)?;
    // A common factor is at least 2, so cancelling it takes at least one bit off
    // the denominator.
    if value.denominator().bits() != bits {
        return Err(invalid("a fraction is not in lowest terms"));
    }
    Ok(value)
}

/// The fault of an input that ends too early.
fn truncated() -> Error {
    invalid("the encoded value is truncated")
}

/// The fault of a number that the parts read before it rule out.
fn beyond_its_bound() -> Error {
    invalid("a position is beyond the parts that it counts")
}

/// Rejects a zero with the sign byte of a negative number.
fn check_sign(negative: bool, zero: bool) -> Result<()> {
    if negative && zero {
        Err(invalid("a zero has a negative sign"))
    } else {
        Ok(())
    }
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

/// The number of digits at the start of `bytes`, at most `cap`, whether or not
/// a terminator follows them.
fn written_digits(bytes: &[u8], cap: u64) -> u64 {
    let mut count = 0;
    while count < cap && (count as usize) < bytes.len() && bytes[count as usize] != TERMINATOR {
        count += 1;
    }
    count
}

/// The least number with `digits` digits, at most 9; 0 has none.
fn least_with_digits(digits: u64) -> u64 {
    if digits == 0 {
        return 0;
    }
    let mut least = 1;
    let mut index = 1;
    while index < digits {
        least *= RADIX;
        index += 1;
    }
    least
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
