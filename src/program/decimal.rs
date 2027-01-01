//! The numbers of compiled units as decimals, which is how a source writes
//! them: a number without a sign whose reduced denominator has no prime factor
//! but 2 and 5.

use crate::number::{Integer, Rational};
use crate::{Context, Error, FaultKind, LimitField, Result};

/// $\lfloor 2^{64} / \log_2 5 \rfloor$.
const BITS_TO_FIVES: u64 = 7_944_580_245_325_990_804;

/// The least $k$ for which $10^k$ is a multiple of `denominator`, which is
/// positive, and the quotient; `None` if there is none.
///
/// A denominator $2^a 5^b$ ends in $a$ zero bits, and the bits before them are
/// those of $5^b$, whose number $n$ no other power of 5 has: $b$ is the integer
/// from $(n - 1) / \log_2 5$ up to $n / \log_2 5$. So $k$, the larger of $a$ and
/// $b$, follows from the two numbers of bits, and one division tells whether the
/// denominator has this form. Charges the power of ten and the division.
fn scale(denominator: &Integer, context: &mut Context) -> Result<Option<(u64, Integer)>> {
    let bits = denominator.significant_bits();
    let twos = denominator.bits().saturating_sub(bits);
    let fives = match bits {
        0 | 1 => 0,
        // The integer part of $(n - 1) / \log_2 5$ is $b - 1$, and the fraction is more
        // than 1/2, of which the constant takes off less than $n / 2^{64}$.
        _ => {
            let product = u128::from(bits - 1) * u128::from(BITS_TO_FIVES);
            (product >> 64) as u64 + 1
        }
    };
    let places = twos.max(fives);
    let power = Integer::pow10_scratch(places, context)?;
    let (factor, rest) = power.div_rem_scratch(denominator, context)?;
    Ok(rest.is_zero().then_some((places, factor)))
}

/// Whether `value` is a decimal.
///
/// # Errors
///
/// The request failures of the charges.
pub(crate) fn is_decimal(value: &Rational, context: &mut Context) -> Result<bool> {
    if value.is_integer() {
        return Ok(true);
    }
    Ok(scale(value.denominator(), context)?.is_some())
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
    let Some((places, factor)) = scale(denominator, context)? else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "a compiled unit holds a number that is not a decimal",
        ));
    };
    let digits = numerator.mul_scratch(&factor, context)?;
    let digits = digits.to_decimal_scratch(context)?;
    // The bits of the denominator, and so the digits, fit in memory.
    let places = places as usize;
    let missing = (places + 1).saturating_sub(digits.len());
    let mut text = "0".repeat(missing);
    text.push_str(&digits);
    text.insert(text.len() - places, '.');
    Ok(text)
}
