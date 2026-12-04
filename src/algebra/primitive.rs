//! Shared helpers for checking polynomials and converting to primitive integer
//! polynomials.

use std::cmp::Ordering;

use crate::coefficient::{ExactDivision, Integers, RingQuotient};
use crate::number::{self, Integer};
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::{Context, Error, FaultKind, LimitField, LimitScope, Result};

/// The maximum degree supported by `Polynomial`: the maximum `i64`.
const DEGREE_WIDTH: u64 = i64::MAX as u64;

/// Sparse integer polynomial terms `(degree, coefficient)` in strictly
/// increasing degree with nonzero coefficients.
pub(crate) type IntegerPolyTerms = Vec<(u64, Integer)>;

/// Result of normalizing an integer polynomial to primitive form with positive
/// leading coefficient.
pub(crate) struct NormalizedIntegerPoly {
    pub(crate) sign: i8,
    pub(crate) content: Integer,
    pub(crate) terms: IntegerPolyTerms,
}

/// A nonzero polynomial over $\mathbb{Z}$ extracted from a rational
/// polynomial $p(x) = \frac{s \cdot c_{\mathrm{num}}}{c_{\mathrm{den}}} P(x)$,
/// where $P(x)$ is primitive with positive leading coefficient.
pub(crate) struct PrimitiveIntegerPoly {
    /// Sign of the original polynomial's leading coefficient: `1` or `-1`.
    pub(crate) sign: i8,
    /// Positive numerator of the rational content.
    pub(crate) content_num: Integer,
    /// Positive denominator LCM of the rational coefficients.
    pub(crate) content_den: Integer,
    /// Nonzero terms of $P(x)$ in strictly increasing degree; leading
    /// coefficient is positive and the GCD of all coefficients is `1`.
    pub(crate) terms: IntegerPolyTerms,
}

/// Builds an `Internal` fault error with `message`.
pub(crate) fn internal(message: &str) -> Error {
    Error::new(FaultKind::Internal, None, message)
}

/// Checks `polynomial` in `ring` against `max_exponent`, the width of `i64`,
/// and `check_storage` at scope `Value`. Charges nothing.
pub(crate) fn check_polynomial(
    ring: &PolynomialRing<crate::coefficient::Rationals>,
    polynomial: &Polynomial<crate::coefficient::Rationals>,
    context: &Context,
) -> Result<()> {
    if let Some(degree) = polynomial.degree() {
        context.check_width_at(LimitField::Exponent, DEGREE_WIDTH, Some(degree), None)?;
    }
    context.check_storage(ring.storage(polynomial), LimitScope::Value)
}

/// Extracts the primitive integer polynomial and rational content of a nonzero
/// polynomial over $\mathbb{Q}$, calling `exact_divide` for exact integer
/// divisions over [`Integers`].
pub(crate) fn to_primitive_integer_poly<F>(
    polynomial: &Polynomial<crate::coefficient::Rationals>,
    mut exact_divide: F,
    context: &mut Context,
) -> Result<PrimitiveIntegerPoly>
where
    F: FnMut(&Integer, &Integer, &mut Context) -> Result<RingQuotient<Integer>>,
{
    let degrees = polynomial.degrees();
    let coefficients = polynomial.coefficients();
    if coefficients.is_empty() {
        return Err(internal("primitive extraction called on zero polynomial"));
    }

    let mut content_den = coefficients[0].denominator().clone();
    let mut index = 1;
    while index < coefficients.len() {
        context.charge(1)?;
        content_den = number::lcm(&content_den, coefficients[index].denominator(), context)?;
        index += 1;
    }

    let mut scaled = Vec::with_capacity(coefficients.len());
    index = 0;
    while index < coefficients.len() {
        context.charge(1)?;
        let coeff = &coefficients[index];
        let multiplier = match exact_divide(&content_den, coeff.denominator(), context)? {
            RingQuotient::Quotient(q) => q,
            RingQuotient::Inexact => {
                return Err(internal("coefficient denominator does not divide lcm"));
            }
        };
        let scaled_coeff = coeff.numerator().multiply(&multiplier, context)?;
        scaled.push((degrees[index], scaled_coeff));
        index += 1;
    }

    let normalized = make_primitive_terms(scaled, exact_divide, context)?;
    Ok(PrimitiveIntegerPoly {
        sign: normalized.sign,
        content_num: normalized.content,
        content_den,
        terms: normalized.terms,
    })
}

/// Normalizes a nonzero integer polynomial `terms` (strictly increasing degree)
/// to primitive form with positive leading coefficient.
pub(crate) fn make_primitive_terms<F>(
    terms: IntegerPolyTerms,
    mut exact_divide: F,
    context: &mut Context,
) -> Result<NormalizedIntegerPoly>
where
    F: FnMut(&Integer, &Integer, &mut Context) -> Result<RingQuotient<Integer>>,
{
    if terms.is_empty() {
        return Err(internal("primitive normalization called on zero terms"));
    }
    let mut content = terms[0].1.absolute(context)?;
    let mut index = 1;
    while index < terms.len() {
        context.charge(1)?;
        content = number::gcd(&content, &terms[index].1, context)?;
        index += 1;
    }
    let leading_is_neg = match terms.last() {
        Some((_, lc)) => lc.is_negative(),
        None => return Err(internal("missing leading term")),
    };
    let sign = if leading_is_neg { -1_i8 } else { 1_i8 };
    let divisor = if leading_is_neg {
        content.negate(context)?
    } else {
        content.clone()
    };

    let mut primitive = Vec::with_capacity(terms.len());
    for (degree, coeff) in terms {
        context.charge(1)?;
        let reduced = match exact_divide(&coeff, &divisor, context)? {
            RingQuotient::Quotient(q) => q,
            RingQuotient::Inexact => {
                return Err(internal("content does not divide integer coefficient"));
            }
        };
        primitive.push((degree, reduced));
    }
    Ok(NormalizedIntegerPoly {
        sign,
        content,
        terms: primitive,
    })
}

/// Computes `base^exponent` over `Integer` by binary exponentiation, checking
/// bit bounds and charging work at each multiplication.
pub(crate) fn integer_power(
    base: &Integer,
    exponent: u64,
    context: &mut Context,
) -> Result<Integer> {
    if exponent == 0 {
        context.check(LimitField::IntegerBits, 1)?;
        context.charge(1)?;
        return Ok(Integer::from(1_i64));
    }
    if base.is_zero() {
        context.check(LimitField::IntegerBits, 0)?;
        context.charge(1)?;
        return Ok(Integer::from(0_i64));
    }
    if exponent == 1 {
        context.check(LimitField::IntegerBits, base.bits())?;
        context.charge(1)?;
        return Ok(base.clone());
    }
    // Pre-check bit growth for |base|^exponent: a lower bound of (|base| - 1) * exponent + 1
    // rejects extreme exponents before allocating intermediate squares, while
    // `Integer::multiply` checks the exact operand bit sums at every step.
    if base.bits() > 1 {
        let lower_bits = base.bits().saturating_sub(1).checked_mul(exponent);
        if let Some(bits) = lower_bits {
            context.check(LimitField::IntegerBits, bits.saturating_add(1))?;
        } else {
            context.check_bound_at(LimitField::IntegerBits, None, None)?;
        }
    }

    let mut result = Integer::from(1_i64);
    let mut square = base.clone();
    let mut exp = exponent;
    while exp > 0 {
        context.charge(1)?;
        if exp & 1 != 0 {
            result = result.multiply(&square, context)?;
        }
        exp >>= 1;
        if exp > 0 {
            square = square.multiply(&square, context)?;
        }
    }
    Ok(result)
}

/// Direct call to `Integers::exact_divide` when no foundation wrapper is used.
pub(crate) fn direct_exact_divide(
    a: &Integer,
    b: &Integer,
    context: &mut Context,
) -> Result<RingQuotient<Integer>> {
    Integers.exact_divide(a, b, context)
}

/// Computes `(left_scale * left) - (right_scale * x^shift * right)` for sparse
/// integer polynomials in strictly increasing degree.
///
/// When `left_scale` is `None`, the coefficients of `left` are kept unscaled.
pub(crate) fn subtract_shifted_scaled(
    left: &[(u64, Integer)],
    left_scale: Option<&Integer>,
    right: &[(u64, Integer)],
    shift: u64,
    right_scale: &Integer,
    context: &mut Context,
) -> Result<Vec<(u64, Integer)>> {
    let mut result = Vec::with_capacity(left.len().saturating_add(right.len()));
    let mut l_idx = 0;
    let mut r_idx = 0;

    while l_idx < left.len() || r_idx < right.len() {
        context.charge(1)?;
        match (left.get(l_idx), right.get(r_idx)) {
            (Some(&(l_deg, ref l_coeff)), Some(&(r_deg, ref r_coeff))) => {
                let shifted_deg = match shift.checked_add(r_deg) {
                    Some(deg) => deg,
                    None => return Err(internal("shifted degree overflow in polynomial step")),
                };
                match l_deg.cmp(&shifted_deg) {
                    Ordering::Less => {
                        let term = scale_int(l_coeff, left_scale, context)?;
                        if !term.is_zero() {
                            result.push((l_deg, term));
                        }
                        l_idx += 1;
                    }
                    Ordering::Greater => {
                        let prod = right_scale.multiply(r_coeff, context)?;
                        let neg = prod.negate(context)?;
                        if !neg.is_zero() {
                            result.push((shifted_deg, neg));
                        }
                        r_idx += 1;
                    }
                    Ordering::Equal => {
                        let lhs = scale_int(l_coeff, left_scale, context)?;
                        let rhs = right_scale.multiply(r_coeff, context)?;
                        let diff = lhs.subtract(&rhs, context)?;
                        if !diff.is_zero() {
                            result.push((l_deg, diff));
                        }
                        l_idx += 1;
                        r_idx += 1;
                    }
                }
            }
            (Some(&(l_deg, ref l_coeff)), None) => {
                let term = scale_int(l_coeff, left_scale, context)?;
                if !term.is_zero() {
                    result.push((l_deg, term));
                }
                l_idx += 1;
            }
            (None, Some(&(r_deg, ref r_coeff))) => {
                let shifted_deg = match shift.checked_add(r_deg) {
                    Some(deg) => deg,
                    None => return Err(internal("shifted degree overflow in polynomial step")),
                };
                let prod = right_scale.multiply(r_coeff, context)?;
                let neg = prod.negate(context)?;
                if !neg.is_zero() {
                    result.push((shifted_deg, neg));
                }
                r_idx += 1;
            }
            (None, None) => return Err(internal("polynomial step cursor out of bounds")),
        }
    }

    Ok(result)
}

/// Scales `value` by `scale` when present, otherwise clones `value`.
fn scale_int(value: &Integer, scale: Option<&Integer>, context: &mut Context) -> Result<Integer> {
    match scale {
        Some(factor) => value.multiply(factor, context),
        None => Ok(value.clone()),
    }
}
