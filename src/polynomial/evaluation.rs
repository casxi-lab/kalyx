//! Evaluation of a polynomial of $K\[x\]$ at an element of its coefficient
//! ring $K$, once for every coefficient ring.
//!
//! The value of $\sum_i c_i x^{d_i}$ at $c$ is $\sum_i c_i c^{d_i}$, formed
//! by the operations of the coefficient ring only: `zero`, `one`,
//! `multiply` and `add`, with no zero test, since no polynomial is built.
//! The sum starts from the zero of the ring, and each term adds the product
//! of its coefficient and the power $c^{d_i}$, which is the one of the ring
//! for $d_i = 0$, also for $c = 0$, and otherwise is formed by repeated
//! squaring from $c$, as the powers of polynomials are. Each term and each
//! bit of an exponent below its highest one charges one unit, and each
//! coefficient operation charges what the coefficient ring charges for it.

use crate::coefficient::CoefficientRing;
use crate::{Context, Result};

use super::arithmetic::{STEP_CHARGE, highest_bit};
use super::terms::{PolynomialTerms, internal};
use super::{Polynomial, PolynomialRing};

/// The value of `polynomial` at `value`: the zero of the coefficient ring,
/// and then for each term in increasing degree one unit and
/// [`add_term`].
pub(super) fn evaluate<K>(
    ring: &PolynomialRing<K>,
    polynomial: &Polynomial<K>,
    value: &K::Element,
    context: &mut Context,
) -> Result<K::Element>
where
    K: CoefficientRing,
{
    let zero = ring.coefficients.zero(context)?;
    sum_of_terms(ring, &polynomial.terms, value, zero, context)
}

/// The sum `total` plus the value of each term of `terms` at `value`, in
/// increasing degree; each term charges one unit.
fn sum_of_terms<K>(
    ring: &PolynomialRing<K>,
    terms: &PolynomialTerms<K::Element>,
    value: &K::Element,
    total: K::Element,
    context: &mut Context,
) -> Result<K::Element>
where
    K: CoefficientRing,
{
    let mut total = total;
    let mut index = 0;
    while index < terms.len() {
        context.charge(STEP_CHARGE)?;
        total = add_term(ring, terms, index, value, &total, context)?;
        index += 1;
    }
    Ok(total)
}

/// `total` plus the value $e c^d$ at `value` $= c$ of the term $e x^d$ at
/// `index` of `terms`: the power [`element_power`], the product of $e$ and
/// the power, and the sum, in this order.
fn add_term<K>(
    ring: &PolynomialRing<K>,
    terms: &PolynomialTerms<K::Element>,
    index: usize,
    value: &K::Element,
    total: &K::Element,
    context: &mut Context,
) -> Result<K::Element>
where
    K: CoefficientRing,
{
    let (degree, coefficient) = match terms.term(index) {
        Some(term) => term,
        None => return Err(internal("an evaluated term past the last term")),
    };
    let power = element_power(&ring.coefficients, value, degree, context)?;
    let product = ring.coefficients.multiply(coefficient, &power, context)?;
    ring.coefficients.add(total, &product, context)
}

/// The power $c^k$ of the element `value` $= c$ of `coefficients`: the one
/// of the ring for $k = 0$, also for $c = 0$; otherwise [`raise_element`].
fn element_power<K>(
    coefficients: &K,
    value: &K::Element,
    exponent: u64,
    context: &mut Context,
) -> Result<K::Element>
where
    K: CoefficientRing,
{
    if exponent == 0 {
        return coefficients.one(context);
    }
    raise_element(coefficients, value, exponent, context)
}

/// $c^k$ for $k \ge 1$ by repeated squaring: from $c$, each bit of $k$ below
/// its highest one, from the top, charges one unit, squares the power and,
/// when the bit is set, multiplies it by $c$.
fn raise_element<K>(
    coefficients: &K,
    value: &K::Element,
    exponent: u64,
    context: &mut Context,
) -> Result<K::Element>
where
    K: CoefficientRing,
{
    let mut bit = highest_bit(exponent) / 2;
    let mut power = value.clone();
    while bit > 0 {
        context.charge(STEP_CHARGE)?;
        power = coefficients.multiply(&power, &power, context)?;
        if exponent & bit != 0 {
            power = coefficients.multiply(&power, value, context)?;
        }
        bit /= 2;
    }
    Ok(power)
}
