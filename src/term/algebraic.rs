//! Embedding canonical real and complex algebraic numbers into canonical terms.
//!
//! Follows the five-rule embedding of the term core contract:
//!
//! 1. degree 1 (a rational $q$) embeds as the number term $q$;
//! 2. degree 2 ($m = x^2 + p x + r$ with $a = -p/2$ and $\Delta = p^2/4 - r$)
//!    embeds as the closed form $a - \sqrt{\Delta}$ (index 0) or
//!    $a + \sqrt{\Delta}$ (index 1), where $\sqrt{\Delta} = i \sqrt{-\Delta}$
//!    for $\Delta < 0$;
//! 3. degree $n \ge 3$ with a monic irreducible binomial $m = x^n - q$ embeds
//!    for real roots as $-\mathrm{rootn}(q, n)$ (even $n$, $q > 0$, index 0),
//!    $\mathrm{rootn}(q, n)$ ($q > 0$, other real root), or
//!    $-\mathrm{rootn}(-q, n)$ (odd $n$, $q < 0$, index 0), and for the
//!    non-real principal root ($q < 0$, index $n - 1$) as $\mathrm{rootn}(q, n)$;
//! 4. every other real algebraic number embeds as a rank-1 real algebraic
//!    constant carrying the dense ascending-degree coefficients of $m$ and its
//!    0-based ascending real-root index;
//! 5. every other non-real complex algebraic number embeds as a rank-1 complex
//!    algebraic constant carrying the dense ascending-degree coefficients of
//!    $m$ and its 0-based ascending `(Re, Im)` all-root index.
//!
//! Therefore no canonical term ever holds an algebraic constant for an
//! algebraic number that has a closed-form representation under rules 1 to 3.
//! Every function in this module stays inside the provable subset of Rust: no
//! closures, at most one loop per function, and no `?` or `return` before a
//! loop.

use crate::context::Storage;
use crate::number::Rational;
use crate::real_roots::{ComplexAlgebraic, RealAlgebraic};
use crate::{Context, LimitScope, Result};

use super::Term;
use super::call;
use super::exponent;
use super::node::{self, internal, is_one};
use super::sum;

/// Embeds a canonical [`RealAlgebraic`] number into a canonical [`Term`].
pub(super) fn from_real_algebraic(value: &RealAlgebraic, context: &mut Context) -> Result<Term> {
    if let Some(rational) = value.as_rational() {
        return node::number(rational.clone(), context);
    }
    let minpoly = match value.irrational_minpoly() {
        Some(poly) => poly,
        None => {
            return Err(internal(
                "irrational real algebraic without minimal polynomial",
            ));
        }
    };
    let degree = match minpoly.degree() {
        Some(d) if d >= 2 => d,
        _ => return Err(internal("irrational real algebraic with degree below 2")),
    };
    let index = value.root_index() as u64;
    let degrees = minpoly.degrees();
    let coeffs = minpoly.coefficients();
    if degree == 2 {
        return embed_quadratic(degrees, coeffs, index, false, context);
    }
    if is_monic_binomial(degree, degrees, coeffs) {
        return embed_binomial(degree, &coeffs[0], index, context);
    }
    embed_constant(degree, degrees, coeffs, index, false, context)
}

/// Embeds a canonical [`ComplexAlgebraic`] number into a canonical [`Term`].
pub(super) fn from_complex_algebraic(
    value: &ComplexAlgebraic,
    context: &mut Context,
) -> Result<Term> {
    if let Some(real) = value.as_real() {
        return from_real_algebraic(real, context);
    }
    let minpoly = match value.nonreal_minpoly() {
        Some(poly) => poly,
        None => {
            return Err(internal(
                "non-real complex algebraic without minimal polynomial",
            ));
        }
    };
    let degree = match minpoly.degree() {
        Some(d) if d >= 2 => d,
        _ => {
            return Err(internal("non-real complex algebraic with degree below 2"));
        }
    };
    let index = value.root_index() as u64;
    let degrees = minpoly.degrees();
    let coeffs = minpoly.coefficients();
    if degree == 2 {
        return embed_quadratic(degrees, coeffs, index, true, context);
    }
    if is_monic_binomial(degree, degrees, coeffs) && coeffs[0].is_positive() && index == degree - 1
    {
        return embed_complex_binomial(degree, &coeffs[0], context);
    }
    embed_constant(degree, degrees, coeffs, index, true, context)
}

/// Rule 2: embeds a root of an irreducible monic quadratic $x^2 + p x + r$ as
/// $a \pm \sqrt{\Delta}$ where $a = -p/2$ and $\Delta = p^2/4 - r$ ($\Delta > 0$
/// when `complex` is false, $\Delta < 0$ when `complex` is true, in which case
/// `sqrt(delta)` normalizes to $i \sqrt{-\Delta}$).
fn embed_quadratic(
    degrees: &[u64],
    coeffs: &[Rational],
    index: u64,
    complex: bool,
    context: &mut Context,
) -> Result<Term> {
    if index > 1 {
        return Err(internal("quadratic algebraic root index out of range"));
    }
    let (r, p, leading_is_one) = extract_quadratic(degrees, coeffs);
    if !leading_is_one {
        return Err(internal("quadratic minimal polynomial is not monic"));
    }
    let two = Rational::from(2_i64);
    let four = Rational::from(4_i64);
    let neg_p = p.negate(context)?;
    let a = neg_p.divide(&two, context)?;
    let p_sq = p.multiply(&p, context)?;
    let quarter_p_sq = p_sq.divide(&four, context)?;
    let delta = quarter_p_sq.subtract(&r, context)?;
    if complex {
        if !delta.is_negative() {
            return Err(internal("non-real quadratic has non-negative discriminant"));
        }
    } else if !delta.is_positive() {
        return Err(internal("real quadratic has non-positive discriminant"));
    }
    let delta_term = node::number(delta, context)?;
    let root = call::call("sqrt", std::slice::from_ref(&delta_term), context)?;
    add_scaled_root(a, index == 0, root, context)
}

/// Extracts $(r, p, \text{leading\_is\_one})$ from a sparse quadratic
/// polynomial $c_2 x^2 + p x + r$.
fn extract_quadratic(degrees: &[u64], coeffs: &[Rational]) -> (Rational, Rational, bool) {
    let mut r = Rational::from(0_i64);
    let mut p = Rational::from(0_i64);
    let mut leading_is_one = false;
    let mut i = 0;
    while i < degrees.len() && i < coeffs.len() {
        match degrees[i] {
            0 => r = coeffs[i].clone(),
            1 => p = coeffs[i].clone(),
            2 => leading_is_one = is_one(&coeffs[i]),
            _ => {}
        }
        i += 1;
    }
    (r, p, leading_is_one)
}

/// Builds $a - \mathrm{root}$ when `negative` is true and $a + \mathrm{root}$
/// otherwise, omitting $a$ when $a = 0$.
fn add_scaled_root(a: Rational, negative: bool, root: Term, context: &mut Context) -> Result<Term> {
    let signed = if negative {
        root.negate(context)?
    } else {
        root
    };
    if a.is_zero() {
        return Ok(signed);
    }
    let a_term = node::number(a, context)?;
    sum::sum(&[a_term, signed], context)
}

/// Whether the sparse polynomial is a monic binomial $x^n + c_0$ with
/// $n \ge 3$ and $c_0 \ne 0$.
fn is_monic_binomial(degree: u64, degrees: &[u64], coeffs: &[Rational]) -> bool {
    degrees.len() == 2
        && coeffs.len() == 2
        && degrees[0] == 0
        && degrees[1] == degree
        && !coeffs[0].is_zero()
        && is_one(&coeffs[1])
}

/// Rule 3: embeds a real root of an irreducible monic binomial
/// $x^n + c_0 = x^n - q$ ($n \ge 3$, $q = -c_0 \ne 0$) as
/// $\pm \mathrm{rootn}(q, n)$ for $q > 0$ or $-\mathrm{rootn}(-q, n)$ for
/// $q < 0$ and odd $n$.
fn embed_binomial(
    degree: u64,
    constant_term: &Rational,
    index: u64,
    context: &mut Context,
) -> Result<Term> {
    exponent::check_unsigned(degree, context)?;
    let q = constant_term.negate(context)?;
    let n_term = node::number(Rational::from(degree as i64), context)?;
    if q.is_positive() {
        let q_term = node::number(q, context)?;
        let root = call::call("rootn", &[q_term, n_term], context)?;
        if degree.is_multiple_of(2) {
            if index == 0 {
                root.negate(context)
            } else if index == 1 {
                Ok(root)
            } else {
                Err(internal("even binomial real root index out of range"))
            }
        } else if index == 0 {
            Ok(root)
        } else {
            Err(internal("odd binomial real root index out of range"))
        }
    } else if q.is_negative() {
        if degree.is_multiple_of(2) || index != 0 {
            return Err(internal("negative binomial real root invariant broken"));
        }
        let positive_q = q.negate(context)?;
        let q_term = node::number(positive_q, context)?;
        let root = call::call("rootn", &[q_term, n_term], context)?;
        root.negate(context)
    } else {
        Err(internal(
            "binomial minimal polynomial has zero constant term",
        ))
    }
}

/// Rule 3 (complex principal binomial): embeds the principal root
/// (`index == n - 1`) of an irreducible monic binomial $x^n + c_0 = x^n - q$
/// with $n \ge 3$ and $q = -c_0 < 0$ as `rootn(q, n)`.
fn embed_complex_binomial(
    degree: u64,
    constant_term: &Rational,
    context: &mut Context,
) -> Result<Term> {
    exponent::check_unsigned(degree, context)?;
    let q = constant_term.negate(context)?;
    if !q.is_negative() {
        return Err(internal(
            "complex binomial principal root requires negative q",
        ));
    }
    let q_term = node::number(q, context)?;
    let n_term = node::number(Rational::from(degree as i64), context)?;
    call::call("rootn", &[q_term, n_term], context)
}

/// Rules 4 and 5: embeds an algebraic number of degree $d \ge 3$ without a
/// closed form as a rank-1 real (`complex == false`) or complex
/// (`complex == true`) algebraic constant node.
fn embed_constant(
    degree: u64,
    degrees: &[u64],
    coeffs: &[Rational],
    index: u64,
    complex: bool,
    context: &mut Context,
) -> Result<Term> {
    exponent::check_unsigned(degree, context)?;
    if index >= degree {
        return Err(internal("algebraic root index reaches degree"));
    }
    let count = match degree.checked_add(1) {
        Some(count) => count,
        None => return Err(internal("minimal polynomial length overflow")),
    };
    // Lower bound on the node storage bytes before allocating the dense vector:
    // head bytes (4 for `root`, 5 for `croot`), at least 4 bytes for index, and
    // at least 8 bytes (rb >= 4 plus 4) per coefficient entry.
    let fixed_bytes = if complex { 9_u64 } else { 8_u64 };
    let lower_bytes = count.saturating_mul(8).saturating_add(fixed_bytes);
    context.check_storage(Storage::new(1, lower_bytes), LimitScope::Value)?;
    let dense = dense_coefficients(count as usize, degrees, coeffs, context)?;
    check_dense_invariants(&dense)?;
    if complex {
        node::make_complex_algebraic_constant(dense, index, context)
    } else {
        node::make_real_algebraic_constant(dense, index, context)
    }
}

/// Expands sparse `(degrees, coeffs)` into dense ascending-degree coefficients
/// of length `count`, charging one unit per coefficient position.
fn dense_coefficients(
    count: usize,
    degrees: &[u64],
    coeffs: &[Rational],
    context: &mut Context,
) -> Result<Vec<Rational>> {
    let mut dense = Vec::with_capacity(count);
    let mut sparse = 0;
    let mut deg = 0_usize;
    while deg < count {
        context.charge(1)?;
        if sparse < degrees.len() && sparse < coeffs.len() && degrees[sparse] == deg as u64 {
            dense.push(coeffs[sparse].clone());
            sparse += 1;
        } else {
            dense.push(Rational::from(0_i64));
        }
        deg += 1;
    }
    Ok(dense)
}

/// Verifies that `dense` has degree at least 3, nonzero constant term and
/// leading coefficient 1.
fn check_dense_invariants(dense: &[Rational]) -> Result<()> {
    if dense.len() < 4 {
        return Err(internal("real algebraic constant degree is below 3"));
    }
    if dense[0].is_zero() {
        return Err(internal("real algebraic constant polynomial vanishes at 0"));
    }
    if !is_one(&dense[dense.len() - 1]) {
        return Err(internal("real algebraic constant polynomial is not monic"));
    }
    Ok(())
}
