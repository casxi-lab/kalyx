//! Subresultant resultant and discriminant of univariate polynomials over $\mathbb{Q}$.

use crate::coefficient::{ExactDivision, Integers, Rationals, RingQuotient};
use crate::number::{Integer, Rational};
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::{Context, Result};

use super::primitive::{
    check_polynomial, direct_exact_divide, integer_power, internal, subtract_shifted_scaled,
    to_primitive_integer_poly,
};

/// Computes the resultant $\mathrm{res}(\mathrm{left}, \mathrm{right}) \in \mathbb{Q}$
/// in `ring` using the Collins / Brown–Traub subresultant polynomial remainder
/// sequence over $\mathbb{Z}[x]$.
///
/// Follows the Sylvester matrix convention: $\mathrm{res}(0, g) = \mathrm{res}(f, 0) = 0$,
/// $\mathrm{res}(a, b) = 1$ for nonzero constants $a, b$, $\mathrm{res}(a, g) = a^{\deg g}$
/// for a nonzero constant $a$, $\mathrm{res}(f, b) = b^{\deg f}$ for a nonzero constant
/// $b$, and $\mathrm{res}(f, g) = (-1)^{\deg f \cdot \deg g} \mathrm{res}(g, f)$.
///
/// # Errors
///
/// Returns `ResourceLimit` when `max_work`, `max_integer_bits`, `max_exponent`,
/// `max_nodes`, or `max_storage_bytes` is exceeded, and `Cancelled` or
/// `DeadlineExceeded` on request interruption.
pub fn subresultant_resultant(
    ring: &PolynomialRing<Rationals>,
    left: &Polynomial<Rationals>,
    right: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<Rational> {
    check_polynomial(ring, left, context)?;
    check_polynomial(ring, right, context)?;

    let (Some(m), Some(n)) = (left.degree(), right.degree()) else {
        context.charge(1)?;
        return Ok(Rational::from(0_i64));
    };

    if m == 0 && n == 0 {
        context.charge(1)?;
        return Ok(Rational::from(1_i64));
    }
    if m == 0 {
        let c = constant_coeff(left)?;
        let n_i64 = degree_as_i64(n)?;
        return c.power(n_i64, context);
    }
    if n == 0 {
        let c = constant_coeff(right)?;
        let m_i64 = degree_as_i64(m)?;
        return c.power(m_i64, context);
    }

    let left_prim = to_primitive_integer_poly(left, direct_exact_divide, context)?;
    let right_prim = to_primitive_integer_poly(right, direct_exact_divide, context)?;

    let (a_terms, b_terms, swap_sign) = if m >= n {
        (left_prim.terms, right_prim.terms, 1_i8)
    } else {
        let sign = if (m & 1) == 1 && (n & 1) == 1 {
            -1_i8
        } else {
            1_i8
        };
        (right_prim.terms, left_prim.terms, sign)
    };

    let mut res_z = subresultant_prs(a_terms, b_terms, context)?;
    if res_z.is_zero() {
        return Ok(Rational::from(0_i64));
    }
    if swap_sign < 0 {
        res_z = res_z.negate(context)?;
    }

    let c_left = signed_content(
        left_prim.sign,
        left_prim.content_num,
        left_prim.content_den,
        context,
    )?;
    let c_right = signed_content(
        right_prim.sign,
        right_prim.content_num,
        right_prim.content_den,
        context,
    )?;

    let scale_left = c_left.power(degree_as_i64(n)?, context)?;
    let scale_right = c_right.power(degree_as_i64(m)?, context)?;
    let scale = scale_left.multiply(&scale_right, context)?;
    Rational::from(res_z).multiply(&scale, context)
}

/// Computes the discriminant $\Delta(f)$ of `polynomial` in `ring`:
///
/// - $0$ if $\deg f \le 0$ (including the zero polynomial);
/// - $1$ if $\deg f = 1$;
/// - $(-1)^{n(n-1)/2} \mathrm{res}(f, f') / \mathrm{lc}(f)$ for $n = \deg f \ge 2$.
///
/// # Errors
///
/// Returns `ResourceLimit` when request limits are exceeded, and `Cancelled`
/// or `DeadlineExceeded` on request interruption.
pub fn discriminant(
    ring: &PolynomialRing<Rationals>,
    polynomial: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<Rational> {
    check_polynomial(ring, polynomial, context)?;

    let degree = match polynomial.degree() {
        Some(d) if d >= 1 => d,
        _ => {
            context.charge(1)?;
            return Ok(Rational::from(0_i64));
        }
    };
    if degree == 1 {
        context.charge(1)?;
        return Ok(Rational::from(1_i64));
    }

    let deriv = ring.derivative(polynomial, context)?;
    let res = subresultant_resultant(ring, polynomial, &deriv, context)?;
    let lc = match polynomial.coefficients().last() {
        Some(c) => c,
        None => {
            return Err(internal(
                "positive-degree polynomial has no leading coefficient",
            ));
        }
    };
    let scaled = res.divide(lc, context)?;
    let sign_flip = degree % 4 == 2 || degree % 4 == 3;
    if sign_flip {
        scaled.negate(context)
    } else {
        Ok(scaled)
    }
}

/// Returns the constant coefficient of a degree-0 polynomial.
fn constant_coeff(poly: &Polynomial<Rationals>) -> Result<&Rational> {
    match poly.coefficients().first() {
        Some(c) => Ok(c),
        None => Err(internal("degree-0 polynomial has no coefficient")),
    }
}

/// Converts a checked polynomial degree to `i64`.
fn degree_as_i64(degree: u64) -> Result<i64> {
    i64::try_from(degree).map_err(|_| internal("polynomial degree exceeds i64::MAX"))
}

/// Constructs the signed rational content `sign * num / den`.
fn signed_content(sign: i8, num: Integer, den: Integer, context: &mut Context) -> Result<Rational> {
    let signed_num = if sign < 0 { num.negate(context)? } else { num };
    Rational::new(signed_num, den, context)
}

/// Executes the Collins / Brown–Traub subresultant PRS on primitive integer
/// polynomials `a` and `b` with $\deg a \ge \deg b \ge 1$.
fn subresultant_prs(
    mut a: Vec<(u64, Integer)>,
    mut b: Vec<(u64, Integer)>,
    context: &mut Context,
) -> Result<Integer> {
    let mut g = Integer::from(1_i64);
    let mut h = Integer::from(1_i64);
    let mut sign: i8 = 1;

    loop {
        let d_a = poly_deg(&a)?;
        let d_b = poly_deg(&b)?;
        if d_b == 0 {
            break;
        }
        let delta = d_a - d_b;
        if (d_a & 1) == 1 && (d_b & 1) == 1 {
            sign = -sign;
        }
        context.charge(1)?;

        let r = pseudo_remainder(&a, &b, context)?;
        if r.is_empty() {
            return Ok(Integer::from(0_i64));
        }

        let h_pow = integer_power(&h, delta, context)?;
        let beta = g.multiply(&h_pow, context)?;
        let b_next = exact_scale_divide(r, &beta, context)?;

        let g_new = poly_lc(&b)?.clone();
        let h_new = if delta == 0 {
            h
        } else if delta == 1 {
            g_new.clone()
        } else {
            let num = integer_power(&g_new, delta, context)?;
            let den = integer_power(&h, delta - 1, context)?;
            exact_divide_int(&num, &den, context)?
        };

        a = b;
        b = b_next;
        g = g_new;
        h = h_new;
    }

    let d_a = poly_deg(&a)?;
    let b_const = poly_lc(&b)?;
    let num = integer_power(b_const, d_a, context)?;
    let mut res = if d_a <= 1 {
        num
    } else {
        let den = integer_power(&h, d_a - 1, context)?;
        exact_divide_int(&num, &den, context)?
    };

    if sign < 0 {
        res = res.negate(context)?;
    }
    Ok(res)
}

/// Computes the exact pseudo-remainder $R$ satisfying
/// $\mathrm{lc}(b)^{\deg a - \deg b + 1} a = q b + R$ with $\deg R < \deg b$.
fn pseudo_remainder(
    a: &[(u64, Integer)],
    b: &[(u64, Integer)],
    context: &mut Context,
) -> Result<Vec<(u64, Integer)>> {
    let d_a = poly_deg(a)?;
    let d_b = poly_deg(b)?;
    let b_lc = poly_lc(b)?;
    let delta = d_a - d_b;

    let mut rem = a.to_vec();
    let mut steps: u64 = 0;

    while let Some(&(rem_deg, ref rem_lc)) = rem.last() {
        if rem_deg < d_b {
            break;
        }
        context.charge(1)?;
        let shift = rem_deg - d_b;
        let next_rem = subtract_shifted_scaled(&rem, Some(b_lc), b, shift, rem_lc, context)?;
        if let Some(&(next_deg, _)) = next_rem.last()
            && next_deg >= rem_deg
        {
            return Err(internal("pseudo-division step did not lower degree"));
        }
        rem = next_rem;
        steps += 1;
    }

    let needed_steps = delta.saturating_add(1);
    if !rem.is_empty() && steps < needed_steps {
        let missing = needed_steps - steps;
        let factor = integer_power(b_lc, missing, context)?;
        for (_, coeff) in &mut rem {
            context.charge(1)?;
            *coeff = coeff.multiply(&factor, context)?;
        }
    }

    Ok(rem)
}

/// Divides every coefficient of `terms` by `divisor` using `Integers::exact_divide`.
fn exact_scale_divide(
    terms: Vec<(u64, Integer)>,
    divisor: &Integer,
    context: &mut Context,
) -> Result<Vec<(u64, Integer)>> {
    let mut result = Vec::with_capacity(terms.len());
    for (degree, coeff) in terms {
        context.charge(1)?;
        let reduced = exact_divide_int(&coeff, divisor, context)?;
        result.push((degree, reduced));
    }
    Ok(result)
}

/// Exact division in $\mathbb{Z}$, returning `Internal` if `b` does not divide `a`.
fn exact_divide_int(a: &Integer, b: &Integer, context: &mut Context) -> Result<Integer> {
    match Integers.exact_divide(a, b, context)? {
        RingQuotient::Quotient(q) => Ok(q),
        RingQuotient::Inexact => Err(internal("subresultant division was not exact")),
    }
}

/// Degree of a nonempty sparse integer polynomial.
fn poly_deg(terms: &[(u64, Integer)]) -> Result<u64> {
    match terms.last() {
        Some((d, _)) => Ok(*d),
        None => Err(internal("unexpected zero integer polynomial")),
    }
}

/// Leading coefficient of a nonempty sparse integer polynomial.
fn poly_lc(terms: &[(u64, Integer)]) -> Result<&Integer> {
    match terms.last() {
        Some((_, c)) => Ok(c),
        None => Err(internal("unexpected zero integer polynomial")),
    }
}
