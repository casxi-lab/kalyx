//! Sparse Horner composition of univariate polynomials over $\mathbb{Q}$.

use crate::coefficient::Rationals;
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::{Context, Result};

use super::primitive::check_polynomial;

/// Evaluates the polynomial composition `outer(inner)`, returning a polynomial
/// in `inner_ring`.
///
/// Uses a sparse Horner scheme descending through the nonzero terms of `outer`
/// with `inner_ring`'s `power`, `multiply`, `constant`, and `add` operations.
///
/// # Errors
///
/// Returns `ResourceLimit` when request limits (`max_work`, `max_integer_bits`,
/// `max_exponent`, `max_nodes`, `max_storage_bytes`) are exceeded, and
/// `Cancelled` or `DeadlineExceeded` on request interruption.
pub fn compose(
    outer_ring: &PolynomialRing<Rationals>,
    outer: &Polynomial<Rationals>,
    inner_ring: &PolynomialRing<Rationals>,
    inner: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<Polynomial<Rationals>> {
    check_polynomial(outer_ring, outer, context)?;
    check_polynomial(inner_ring, inner, context)?;

    let degrees = outer.degrees();
    let coeffs = outer.coefficients();
    if coeffs.is_empty() {
        return inner_ring.zero(context);
    }

    let last = coeffs.len() - 1;
    let mut acc = inner_ring.constant(&coeffs[last], context)?;
    let mut prev_deg = degrees[last];

    let mut index = last;
    while index > 0 {
        index -= 1;
        context.charge(1)?;
        let deg = degrees[index];
        let gap = prev_deg - deg;
        let inner_pow = inner_ring.power(inner, gap, context)?;
        let scaled = inner_ring.multiply(&acc, &inner_pow, context)?;
        let term = inner_ring.constant(&coeffs[index], context)?;
        acc = inner_ring.add(&scaled, &term, context)?;
        prev_deg = deg;
    }

    if prev_deg > 0 {
        context.charge(1)?;
        let inner_pow = inner_ring.power(inner, prev_deg, context)?;
        acc = inner_ring.multiply(&acc, &inner_pow, context)?;
    }

    Ok(acc)
}
