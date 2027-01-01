//! The numbers of compiled units as decimals, which is how a source writes
//! them: a number without a sign whose reduced denominator has no prime factor
//! but 2 and 5.

use crate::number::{Integer, Rational};
use crate::{Context, Error, FaultKind, LimitField, Result};

/// Whether $10^k$ is a multiple of `denominator`, which is positive, for
/// `places` as $k$.
fn is_enough(places: u64, denominator: &Integer, context: &mut Context) -> Result<bool> {
    let power = Integer::pow10_scratch(places, context)?;
    let (_, rest) = power.div_rem_scratch(denominator, context)?;
    Ok(rest.is_zero())
}

/// Whether `value` is a decimal. If it is, its digits after the point are no
/// more than the bits of its denominator: of $2^a 5^b$ these are more than $a$
/// and more than $b$.
///
/// # Errors
///
/// The request failures of the charges.
pub(crate) fn is_decimal(value: &Rational, context: &mut Context) -> Result<bool> {
    if value.is_integer() {
        return Ok(true);
    }
    is_enough(value.denominator().bits(), value.denominator(), context)
}

/// The shortest decimal that is `value`, which is not negative.
///
/// # Errors
///
/// `ResourceLimit` naming `max_integer_bits` for a numerator or a denominator
/// of more bits; `Fault(Internal)` for a number that is not a decimal, which no
/// compiled unit holds; and the request failures of the charges.
pub(super) fn decimal_text(value: &Rational, context: &mut Context) -> Result<String> {
    let (numerator, denominator) = (value.numerator(), value.denominator());
    context.check(LimitField::IntegerBits, numerator.bits())?;
    context.check(LimitField::IntegerBits, denominator.bits())?;
    if value.is_integer() {
        return numerator.to_decimal_scratch(context);
    }
    if !is_decimal(value, context)? {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "a compiled unit holds a number that is not a decimal",
        ));
    }
    // Invariant: `high` digits are enough, and `low` digits are not.
    let (mut low, mut high) = (0, denominator.bits());
    while high - low > 1 {
        let middle = low + (high - low) / 2;
        if is_enough(middle, denominator, context)? {
            high = middle;
        } else {
            low = middle;
        }
    }
    let power = Integer::pow10_scratch(high, context)?;
    let (factor, _) = power.div_rem_scratch(denominator, context)?;
    let digits = numerator.mul_scratch(&factor, context)?;
    let digits = digits.to_decimal_scratch(context)?;
    // The bits of the denominator, and so the digits, fit in memory.
    let places = high as usize;
    let missing = (places + 1).saturating_sub(digits.len());
    let mut text = "0".repeat(missing);
    text.push_str(&digits);
    text.insert(text.len() - places, '.');
    Ok(text)
}
