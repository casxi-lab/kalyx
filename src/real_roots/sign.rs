//! Exact homogeneous integer Horner sign evaluation for univariate
//! polynomials over $\mathbb{Z}$ and $\mathbb{Q}$.

use std::cmp::Ordering;

use crate::coefficient::Rationals;
use crate::number::{Integer, Rational};
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::{Context, Error, FaultKind, LimitField, Result};

/// Evaluates the sign of a sparse integer polynomial `terms` (strictly
/// increasing degree, nonzero coefficients) at `point` $= p/q$ with $q > 0$,
/// using homogeneous Horner evaluation so $q^{\deg P} P(p/q)$ avoids rational
/// normalization while pre-checking `max_integer_bits` before every growth step.
pub(super) fn evaluate_integer_poly_sign(
    terms: &[(u64, Integer)],
    point: &Rational,
    context: &mut Context,
) -> Result<Ordering> {
    let point_bits = point.numerator().bits().max(point.denominator().bits());
    context.check(LimitField::IntegerBits, point_bits)?;
    context.charge(1)?;

    let Some(&(prev_init, ref lead_coeff)) = terms.last() else {
        return Ok(Ordering::Equal);
    };

    if point.is_zero() {
        return Ok(if terms[0].0 == 0 {
            integer_sign(&terms[0].1)
        } else {
            Ordering::Equal
        });
    }

    let a = point.numerator();
    let b = point.denominator();
    let mut prev_deg = prev_init;
    context.check(LimitField::IntegerBits, lead_coeff.bits())?;
    let mut num = lead_coeff.clone();
    let mut den = Integer::from(1_i64);

    // Walk remaining nonzero terms from second-highest degree down to lowest.
    let mut idx = terms.len() - 1;
    while idx > 0 {
        idx -= 1;
        context.charge(1)?;
        let (deg, ref coeff) = terms[idx];
        context.check(LimitField::IntegerBits, coeff.bits())?;
        let gap = prev_deg - deg;
        let a_pow = integer_power(a, gap, context)?;
        let b_pow = integer_power(b, gap, context)?;
        num = num.multiply(&a_pow, context)?;
        den = den.multiply(&b_pow, context)?;
        let contrib = coeff.multiply(&den, context)?;
        num = num.add(&contrib, context)?;
        prev_deg = deg;
    }

    let sign = integer_sign(&num);
    if prev_deg == 0 || sign == Ordering::Equal {
        return Ok(sign);
    }
    if prev_deg & 1 == 1 && a.is_negative() {
        Ok(sign.reverse())
    } else {
        Ok(sign)
    }
}

/// Evaluates the sign of `polynomial` over $\mathbb{Q}[x]$ at `point`.
///
/// Uses homogeneous integer Horner evaluation directly when all coefficients
/// are integers, and falls back to exact evaluation in `PolynomialRing`
/// otherwise.
pub(super) fn evaluate_rational_poly_sign(
    polynomial: &Polynomial<Rationals>,
    point: &Rational,
    context: &mut Context,
) -> Result<Ordering> {
    let degrees = polynomial.degrees();
    let coefficients = polynomial.coefficients();
    let mut all_integers = true;
    let mut idx = 0;
    while idx < coefficients.len() {
        context.charge(1)?;
        let c = &coefficients[idx];
        let bits = c.numerator().bits().max(c.denominator().bits());
        context.check(LimitField::IntegerBits, bits)?;
        if !c.is_integer() {
            all_integers = false;
        }
        idx += 1;
    }

    if all_integers {
        let mut int_terms = Vec::with_capacity(degrees.len());
        let mut i = 0;
        while i < degrees.len() {
            int_terms.push((degrees[i], coefficients[i].numerator().clone()));
            i += 1;
        }
        return evaluate_integer_poly_sign(&int_terms, point, context);
    }

    let ring = PolynomialRing::new(Rationals, "x", context)?;
    let value = ring.evaluate(polynomial, point, context)?;
    Ok(integer_sign(value.numerator()))
}

/// Sign of a nonzero integer polynomial at $+\infty$ (`positive_infinity = true`)
/// or $-\infty$ (`positive_infinity = false`).
pub(super) fn sign_at_infinity(
    terms: &[(u64, Integer)],
    positive_infinity: bool,
) -> Result<Ordering> {
    let Some(&(degree, ref leading)) = terms.last() else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "zero polynomial has no sign at infinity",
        ));
    };
    let lead_sign = integer_sign(leading);
    if positive_infinity || degree & 1 == 0 {
        Ok(lead_sign)
    } else {
        Ok(lead_sign.reverse())
    }
}

/// Sign of an [`Integer`] as an [`Ordering`] against zero.
pub(super) fn integer_sign(value: &Integer) -> Ordering {
    if value.is_zero() {
        Ordering::Equal
    } else if value.is_positive() {
        Ordering::Greater
    } else {
        Ordering::Less
    }
}

/// Computes `base^exponent` over [`Integer`] iteratively, pre-checking
/// `max_integer_bits` before growth and charging each step.
pub(super) fn integer_power(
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
    let one = Integer::from(1_i64);
    let neg_one = Integer::from(-1_i64);
    if base == &one {
        context.check(LimitField::IntegerBits, 1)?;
        context.charge(1)?;
        return Ok(one);
    }
    if base == &neg_one {
        context.check(LimitField::IntegerBits, 1)?;
        context.charge(1)?;
        return Ok(if exponent & 1 == 0 { one } else { neg_one });
    }
    if exponent == 1 {
        context.check(LimitField::IntegerBits, base.bits())?;
        context.charge(1)?;
        return Ok(base.clone());
    }

    // Lower bound on the bit length of |base|^exponent before allocating squares.
    let lower_bits = base
        .bits()
        .saturating_sub(1)
        .checked_mul(exponent)
        .and_then(|bits| bits.checked_add(1));
    context.check_bound_at(LimitField::IntegerBits, lower_bits, None)?;

    let mut result = one;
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
