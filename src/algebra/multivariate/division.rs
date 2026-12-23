//! Ordered multivariate polynomial division with remainder, exact division,
//! and monic normalization over $\mathbb{Q}[x_1, \dots, x_n]$.

use std::cmp::Ordering;

use crate::algebra::primitive::internal;
use crate::coefficient::{CoefficientField, CoefficientRing, Rationals};
use crate::context::Storage;
use crate::multivariate::{MultivariatePolynomial, MultivariateRing};
use crate::number::Rational;
use crate::{Context, Error, FaultKind, LimitField, LimitScope, Result};

use super::display::{format_multivariate_polynomial, write_piece};

/// Result of ordered multivariate polynomial division in
/// $\mathbb{Q}[x_1, \dots, x_n]$:
/// $$f = \sum_{i} q_i d_i + r,$$
/// where `quotients` holds the $q_i$ in caller divisor order and no term of
/// `remainder` $r$ is divisible by the leading monomial of any divisor $d_i$
/// under the ring's monomial order.
///
/// Like [`MultivariatePolynomial`], this type keeps its fields private and
/// omits `PartialEq`, `Eq`, `PartialOrd`, `Ord`, and `Hash` so arbitrarily
/// large polynomials are never compared without charging a [`Context`].
///
/// ```compile_fail,E0369
/// use kalyx::algebra::multivariate_divide;
/// use kalyx::coefficient::Rationals;
/// use kalyx::context::CancelFlag;
/// use kalyx::multivariate::{MonomialOrder, MultivariateRing};
/// use kalyx::{Context, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let ring = MultivariateRing::new(Rationals, &["x"], MonomialOrder::Lex, &mut context).unwrap();
/// let x = ring.generator(0, &mut context).unwrap();
/// let div = multivariate_divide(&ring, &x, &[x.clone()], &mut context).unwrap();
/// let _same = div == div.clone();
/// ```
///
/// ```compile_fail,E0451
/// use kalyx::algebra::MultivariateDivision;
/// use kalyx::coefficient::Rationals;
/// use kalyx::context::CancelFlag;
/// use kalyx::multivariate::{MonomialOrder, MultivariateRing};
/// use kalyx::{Context, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let ring = MultivariateRing::new(Rationals, &["x"], MonomialOrder::Lex, &mut context).unwrap();
/// let zero = ring.zero(&mut context).unwrap();
/// let _div = MultivariateDivision {
///     ring,
///     quotients: Vec::new(),
///     remainder: zero,
/// };
/// ```
#[derive(Clone, Debug)]
pub struct MultivariateDivision {
    ring: MultivariateRing<Rationals>,
    quotients: Vec<MultivariatePolynomial<Rationals>>,
    remainder: MultivariatePolynomial<Rationals>,
}

impl MultivariateDivision {
    /// The division in `ring` with these quotients and this remainder. The
    /// divisors are not part of the value, so whether a term of the remainder is
    /// divisible by the leading monomial of one of them is left to the caller.
    pub(crate) const fn from_parts(
        ring: MultivariateRing<Rationals>,
        quotients: Vec<MultivariatePolynomial<Rationals>>,
        remainder: MultivariatePolynomial<Rationals>,
    ) -> Self {
        Self {
            ring,
            quotients,
            remainder,
        }
    }

    /// The multivariate ring in which the division was computed.
    #[must_use]
    pub const fn ring(&self) -> &MultivariateRing<Rationals> {
        &self.ring
    }

    /// The quotients $q_1, \dots, q_s$ in the order of the caller's divisor
    /// slice.
    #[must_use]
    pub fn quotients(&self) -> &[MultivariatePolynomial<Rationals>] {
        &self.quotients
    }

    /// The remainder $r$, no term of which is divisible by any divisor's
    /// leading monomial under the ring's monomial order.
    #[must_use]
    pub const fn remainder(&self) -> &MultivariatePolynomial<Rationals> {
        &self.remainder
    }

    /// Formats the division result as single-line printable ASCII:
    /// `"quotients: [<q_1>; <q_2>]; remainder: <r>"` (or
    /// `"quotients: []; remainder: <r>"` when there are no divisors).
    ///
    /// Every byte is charged via [`Context::charge_output`] before being
    /// written so exceeding `max_output_bytes` or `max_work`, or hitting
    /// cancellation or a deadline, fails with no partial output.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit` when `max_output_bytes`, `max_work`, or
    /// `max_integer_bits` is exceeded, `Fault(OutsideDomain)` if an internal
    /// polynomial dimension does not match the ring, and `Cancelled` or
    /// `DeadlineExceeded` on request interruption.
    pub fn format_display(&self, context: &mut Context) -> Result<String> {
        let mut out = String::new();
        write_piece(&mut out, "quotients: [", context)?;
        for (idx, quotient) in self.quotients.iter().enumerate() {
            if idx > 0 {
                write_piece(&mut out, "; ", context)?;
            }
            let q_text = format_multivariate_polynomial(&self.ring, quotient, context)?;
            out.push_str(&q_text);
        }
        write_piece(&mut out, "]; remainder: ", context)?;
        let r_text = format_multivariate_polynomial(&self.ring, &self.remainder, context)?;
        out.push_str(&r_text);
        Ok(out)
    }
}

/// Validates that every term of `poly` has exponent vector length matching
/// `ring.variables().len()`, that total degree and coefficient bit lengths fit
/// within `context` limits, and that `poly` fits within storage limits.
pub(crate) fn validate_poly(
    ring: &MultivariateRing<Rationals>,
    poly: &MultivariatePolynomial<Rationals>,
    context: &Context,
) -> Result<()> {
    let n_vars = ring.variables().len();
    for exp in poly.monomials() {
        if exp.len() != n_vars {
            return Err(Error::new(
                FaultKind::OutsideDomain,
                None,
                "polynomial exponent vector length does not match ring variables",
            ));
        }
    }
    if let Some(degree) = poly.total_degree() {
        context.check_width_at(
            LimitField::Exponent,
            u64::from(u32::MAX),
            Some(u64::from(degree)),
            None,
        )?;
    }
    for coeff in poly.coefficients() {
        let bits = coeff.numerator().bits().max(coeff.denominator().bits());
        context.check(LimitField::IntegerBits, bits)?;
    }
    context.check_storage(ring.storage(poly), LimitScope::Value)
}

/// Returns `true` iff `divisor_exp` divides `target_exp` componentwise.
pub(crate) fn monomial_divides(divisor_exp: &[u32], target_exp: &[u32]) -> bool {
    if divisor_exp.len() != target_exp.len() {
        return false;
    }
    for (idx, &d) in divisor_exp.iter().enumerate() {
        if d > target_exp[idx] {
            return false;
        }
    }
    true
}

/// Performs iterative ordered multivariate polynomial division of `dividend`
/// by `divisors` in `ring` under `ring.order()`.
///
/// The result depends on both `ring.order()` and the caller's ordering of
/// `divisors`: at each step the first divisor whose leading monomial divides
/// the current leading monomial of the working dividend cancels that term; if
/// none divides it, the leading term moves into the remainder.
///
/// # Errors
///
/// Returns `Fault(OutsideDomain)` when the exponent vector length of
/// `dividend` or any divisor differs from `ring.variables().len()`;
/// `Fault(DivisionByZero)` when any divisor is zero; `ResourceLimit` when
/// work, integer bit, exponent, node, or storage byte limits are exceeded; and
/// `Cancelled` or `DeadlineExceeded` on request interruption.
pub fn multivariate_divide(
    ring: &MultivariateRing<Rationals>,
    dividend: &MultivariatePolynomial<Rationals>,
    divisors: &[MultivariatePolynomial<Rationals>],
    context: &mut Context,
) -> Result<MultivariateDivision> {
    validate_poly(ring, dividend, context)?;
    for divisor in divisors {
        validate_poly(ring, divisor, context)?;
    }

    for divisor in divisors {
        if divisor.is_zero() {
            return Err(Error::new(
                FaultKind::DivisionByZero,
                None,
                "zero multivariate divisor",
            ));
        }
    }

    let mark = context.mark();
    let result = multivariate_divide_inner(ring, dividend, divisors, context);
    if result.is_err() {
        context.restore(mark);
    }
    result
}

/// Inner implementation of [`multivariate_divide`] after validation.
fn multivariate_divide_inner(
    ring: &MultivariateRing<Rationals>,
    dividend: &MultivariatePolynomial<Rationals>,
    divisors: &[MultivariatePolynomial<Rationals>],
    context: &mut Context,
) -> Result<MultivariateDivision> {
    if divisors.is_empty() {
        context.charge(1)?;
        let remainder = dividend.clone();
        check_division_storage(ring, &[], &remainder, context)?;
        return Ok(MultivariateDivision {
            ring: ring.clone(),
            quotients: Vec::new(),
            remainder,
        });
    }

    let n_vars = ring.variables().len();
    let mut divisor_lts: Vec<(&[u32], &Rational)> = Vec::with_capacity(divisors.len());
    for divisor in divisors {
        match divisor.leading_term() {
            Some(lt) => divisor_lts.push(lt),
            None => return Err(internal("nonzero divisor has no leading term")),
        }
    }

    let mut quotients: Vec<MultivariatePolynomial<Rationals>> = Vec::with_capacity(divisors.len());
    for _ in divisors {
        quotients.push(ring.zero(context)?);
    }
    let mut remainder = ring.zero(context)?;
    let mut working = dividend.clone();
    let mut q_exp = vec![0_u32; n_vars];

    while let Some((lt_exp, lt_coeff)) = working.leading_term() {
        context.charge(1)?;
        let lt_exp_owned = lt_exp.to_vec();
        let lt_coeff_owned = lt_coeff.clone();

        let mut divided = false;
        for (div_idx, &(d_exp, d_coeff)) in divisor_lts.iter().enumerate() {
            context.charge(1)?;
            if !monomial_divides(d_exp, &lt_exp_owned) {
                continue;
            }
            for k in 0..n_vars {
                q_exp[k] = lt_exp_owned[k] - d_exp[k];
            }
            let q_coeff = Rationals.divide(&lt_coeff_owned, d_coeff, context)?;
            let q_term = ring.from_terms(&[(&q_exp, q_coeff)], context)?;
            quotients[div_idx] = ring.add(&quotients[div_idx], &q_term, context)?;
            let product = ring.multiply(&q_term, &divisors[div_idx], context)?;
            let next = ring.subtract(&working, &product, context)?;
            if let Some((next_exp, _)) = next.leading_term()
                && ring.order().compare_exponents(next_exp, &lt_exp_owned) != Ordering::Less
            {
                return Err(internal(
                    "multivariate division step did not strictly decrease leading monomial",
                ));
            }
            working = next;
            divided = true;
            break;
        }

        if !divided {
            let lt_poly = ring.from_terms(&[(&lt_exp_owned, lt_coeff_owned)], context)?;
            remainder = ring.add(&remainder, &lt_poly, context)?;
            let next = ring.subtract(&working, &lt_poly, context)?;
            if let Some((next_exp, _)) = next.leading_term()
                && ring.order().compare_exponents(next_exp, &lt_exp_owned) != Ordering::Less
            {
                return Err(internal(
                    "multivariate remainder step did not strictly decrease leading monomial",
                ));
            }
            working = next;
        }
    }

    check_division_storage(ring, &quotients, &remainder, context)?;
    Ok(MultivariateDivision {
        ring: ring.clone(),
        quotients,
        remainder,
    })
}

/// Checks aggregate storage across the variables of the ring, all quotients and
/// the remainder at `LimitScope::Value`.
fn check_division_storage(
    ring: &MultivariateRing<Rationals>,
    quotients: &[MultivariatePolynomial<Rationals>],
    remainder: &MultivariatePolynomial<Rationals>,
    context: &Context,
) -> Result<()> {
    let rem_storage = ring.storage(remainder);
    let mut nodes: Option<u64> = Some(rem_storage.nodes);
    let mut bytes: Option<u64> = Some(rem_storage.bytes);
    for variable in ring.variables() {
        nodes = nodes.and_then(|n| n.checked_add(1));
        bytes = bytes.and_then(|b| b.checked_add(variable.len() as u64));
    }
    for quotient in quotients {
        let q_storage = ring.storage(quotient);
        nodes = nodes.and_then(|n| n.checked_add(q_storage.nodes));
        bytes = bytes.and_then(|b| b.checked_add(q_storage.bytes));
    }
    match (nodes, bytes) {
        (Some(n), Some(b)) => context.check_storage(Storage::new(n, b), LimitScope::Value),
        (None, _) => context.check_bound_at(LimitField::Nodes, None, None),
        (Some(n), None) => {
            context.check_storage(Storage::new(n, 0), LimitScope::Value)?;
            context.check_bound_at(LimitField::StorageBytes, None, None)
        }
    }
}

/// Fast early-exit exact division of `dividend` by `divisor` in `ring`
/// ($\mathbb{Q}[x_1, \dots, x_n]$).
///
/// Returns `Ok(Some(q))` iff `dividend == q * divisor`, or `Ok(None)` as soon
/// as a working leading monomial is not divisible by `lt(divisor)`.
pub(crate) fn exact_divide(
    ring: &MultivariateRing<Rationals>,
    dividend: &MultivariatePolynomial<Rationals>,
    divisor: &MultivariatePolynomial<Rationals>,
    context: &mut Context,
) -> Result<Option<MultivariatePolynomial<Rationals>>> {
    validate_poly(ring, dividend, context)?;
    validate_poly(ring, divisor, context)?;

    if divisor.is_zero() {
        return Err(Error::new(
            FaultKind::DivisionByZero,
            None,
            "zero multivariate divisor",
        ));
    }
    if dividend.is_zero() {
        context.charge(1)?;
        return Ok(Some(ring.zero(context)?));
    }

    let mark = context.mark();
    let result = exact_divide_inner(ring, dividend, divisor, context);
    if result.is_err() {
        context.restore(mark);
    }
    result
}

/// Inner implementation of [`exact_divide`] after validation.
fn exact_divide_inner(
    ring: &MultivariateRing<Rationals>,
    dividend: &MultivariatePolynomial<Rationals>,
    divisor: &MultivariatePolynomial<Rationals>,
    context: &mut Context,
) -> Result<Option<MultivariatePolynomial<Rationals>>> {
    let (d_exp, d_coeff) = match divisor.leading_term() {
        Some(lt) => lt,
        None => return Err(internal("nonzero divisor has no leading term")),
    };
    let n_vars = ring.variables().len();
    let mut div_max = vec![0_u32; n_vars];
    for exp in dividend.monomials() {
        for (slot, &e) in div_max.iter_mut().zip(exp.iter()) {
            if e > *slot {
                *slot = e;
            }
        }
    }
    let mut d_max = vec![0_u32; n_vars];
    for exp in divisor.monomials() {
        for (slot, &e) in d_max.iter_mut().zip(exp.iter()) {
            if e > *slot {
                *slot = e;
            }
        }
    }
    let mut q_max = vec![0_u32; n_vars];
    for k in 0..n_vars {
        let Some(diff) = div_max[k].checked_sub(d_max[k]) else {
            return Ok(None);
        };
        q_max[k] = diff;
    }
    let Some(q_total_max) = dividend
        .total_degree()
        .unwrap_or(0)
        .checked_sub(divisor.total_degree().unwrap_or(0))
    else {
        return Ok(None);
    };
    let mut quotient = ring.zero(context)?;
    let mut working = dividend.clone();
    let mut q_exp = vec![0_u32; n_vars];

    while let Some((lt_exp, lt_coeff)) = working.leading_term() {
        context.charge(1)?;
        if !monomial_divides(d_exp, lt_exp) {
            return Ok(None);
        }
        let lt_exp_owned = lt_exp.to_vec();
        let mut q_total = 0_u64;
        for k in 0..n_vars {
            let diff = lt_exp_owned[k] - d_exp[k];
            if diff > q_max[k] {
                return Ok(None);
            }
            q_exp[k] = diff;
            q_total = q_total.saturating_add(u64::from(diff));
        }
        if q_total > u64::from(q_total_max) {
            return Ok(None);
        }
        let q_coeff = Rationals.divide(lt_coeff, d_coeff, context)?;
        let q_term = ring.from_terms(&[(&q_exp, q_coeff)], context)?;
        quotient = ring.add(&quotient, &q_term, context)?;
        let product = ring.multiply(&q_term, divisor, context)?;
        let next = ring.subtract(&working, &product, context)?;
        if let Some((next_exp, _)) = next.leading_term()
            && ring.order().compare_exponents(next_exp, &lt_exp_owned) != Ordering::Less
        {
            return Err(internal(
                "exact multivariate division step did not strictly decrease leading monomial",
            ));
        }
        working = next;
    }

    context.check_storage(ring.storage(&quotient), LimitScope::Value)?;
    Ok(Some(quotient))
}

/// Normalizes `poly` to monic form under `ring.order()` (returning `0` for
/// `0`).
pub(crate) fn monic(
    ring: &MultivariateRing<Rationals>,
    poly: &MultivariatePolynomial<Rationals>,
    context: &mut Context,
) -> Result<MultivariatePolynomial<Rationals>> {
    #[cfg(test)]
    let () = super::multivariate_counters::record_monomial_order();

    validate_poly(ring, poly, context)?;
    if poly.is_zero() {
        context.charge(1)?;
        return ring.zero(context);
    }

    let (_, lc) = match poly.leading_term() {
        Some(lt) => lt,
        None => {
            return Err(internal(
                "nonzero multivariate polynomial has no leading term",
            ));
        }
    };
    let one = Rational::from(1_i64);
    if lc == &one {
        context.charge(1)?;
        return Ok(poly.clone());
    }

    let inv = Rationals.inverse(lc, context)?;
    let mut scaled_terms: Vec<(&[u32], Rational)> = Vec::with_capacity(poly.monomials().len());
    for (exp, coeff) in poly.terms() {
        context.charge(1)?;
        let scaled = Rationals.multiply(coeff, &inv, context)?;
        scaled_terms.push((exp, scaled));
    }
    ring.from_terms(&scaled_terms, context)
}
