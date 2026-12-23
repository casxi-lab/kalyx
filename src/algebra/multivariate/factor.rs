//! Complete multivariate polynomial factorization over $\mathbb{Q}[x_1, \dots, x_n]$
//! via monomial content extraction, recursive variable-by-variable square-free
//! decomposition, univariate delegation, half-degree Kronecker substitution with
//! full-base fallback, iterative subset recombination, and mandatory
//! recomposition self-checking.

use std::cmp::Ordering;
use std::collections::BTreeMap;

use crate::algebra::factorization::{
    FACTOR_MAX_PRIME_MODULUS, FACTOR_MAX_PRIMES, Factorization, bit_length, check_rational_bits,
    compare_canonical_polynomial, factor_univariate_with_limits, rational_polys_equal,
};
use crate::algebra::gcd::multimodular_gcd;
use crate::algebra::primitive::internal;
use crate::coefficient::Rationals;
use crate::context::{Storage, StorageCost};
use crate::multivariate::{MultivariatePolynomial, MultivariateRing};
use crate::number::Rational;
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::{Context, Error, FaultKind, LimitField, LimitScope, MathState, Result, Settled};

use super::display::write_piece;
use super::division::validate_poly;
use super::gcd::{build_univariate_poly, with_frame};
use super::{
    exact_divide, format_multivariate_polynomial, format_multivariate_ring, monic, multivariate_gcd,
};

/// Maximum degree width supported by univariate `Polynomial`.
const UNIVARIATE_DEGREE_WIDTH: u64 = i64::MAX as u64;

/// One monic irreducible multivariate factor and its positive multiplicity in a
/// [`MultivariateFactorization`].
///
/// Like [`MultivariatePolynomial`], this type keeps its fields private and
/// omits `PartialEq`, `Eq`, `PartialOrd`, `Ord`, and `Hash` so arbitrarily
/// large polynomials are never compared without charging a [`Context`].
///
/// ```compile_fail,E0369
/// use kalyx::algebra::factor_multivariate;
/// use kalyx::coefficient::Rationals;
/// use kalyx::context::CancelFlag;
/// use kalyx::multivariate::{MonomialOrder, MultivariateRing};
/// use kalyx::{Context, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let ring = MultivariateRing::new(Rationals, &["x"], MonomialOrder::Lex, &mut context).unwrap();
/// let x = ring.generator(0, &mut context).unwrap();
/// let fac = factor_multivariate(&ring, &x, &mut context).unwrap();
/// let entry = &fac.factors()[0];
/// let _same = entry == &entry.clone();
/// ```
///
/// ```compile_fail,E0451
/// use kalyx::algebra::MultivariateFactor;
/// use kalyx::coefficient::Rationals;
/// use kalyx::context::CancelFlag;
/// use kalyx::multivariate::{MonomialOrder, MultivariateRing};
/// use kalyx::{Context, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let ring = MultivariateRing::new(Rationals, &["x"], MonomialOrder::Lex, &mut context).unwrap();
/// let x = ring.generator(0, &mut context).unwrap();
/// let _entry = MultivariateFactor {
///     factor: x,
///     multiplicity: 1,
/// };
/// ```
#[derive(Clone, Debug)]
pub struct MultivariateFactor {
    factor: MultivariatePolynomial<Rationals>,
    multiplicity: u64,
}

impl MultivariateFactor {
    /// The monic irreducible multivariate polynomial of total degree at least
    /// `1` under the parent factorization's ring order.
    #[must_use]
    pub const fn factor(&self) -> &MultivariatePolynomial<Rationals> {
        &self.factor
    }

    /// The positive multiplicity of this factor.
    #[must_use]
    pub const fn multiplicity(&self) -> u64 {
        self.multiplicity
    }

    #[cfg(test)]
    pub(super) const fn new_for_test(
        factor: MultivariatePolynomial<Rationals>,
        multiplicity: u64,
    ) -> Self {
        Self {
            factor,
            multiplicity,
        }
    }
}

/// Complete factorization of a multivariate polynomial $f \in \mathbb{Q}[x_1, \dots, x_n]$:
/// $$f = c \prod_{i} f_i^{m_i},$$
/// where $c$ is the leading rational coefficient under the ring's
/// [`MonomialOrder`](crate::multivariate::MonomialOrder) (`0` for the zero
/// polynomial, the constant value for nonzero constants), and the $f_i$ are
/// distinct monic irreducible polynomials of total degree at least `1` ordered
/// by ascending total degree and then lexicographically on terms in strictly
/// descending ring monomial order.
///
/// Like [`MultivariatePolynomial`], this type keeps its fields private and
/// omits `PartialEq`, `Eq`, `PartialOrd`, `Ord`, and `Hash` so arbitrarily
/// large polynomials are never compared without charging a [`Context`].
///
/// ```compile_fail,E0369
/// use kalyx::algebra::factor_multivariate;
/// use kalyx::coefficient::Rationals;
/// use kalyx::context::CancelFlag;
/// use kalyx::multivariate::{MonomialOrder, MultivariateRing};
/// use kalyx::{Context, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let ring = MultivariateRing::new(Rationals, &["x"], MonomialOrder::Lex, &mut context).unwrap();
/// let x = ring.generator(0, &mut context).unwrap();
/// let fac = factor_multivariate(&ring, &x, &mut context).unwrap();
/// let _same = fac == fac.clone();
/// ```
///
/// ```compile_fail,E0451
/// use kalyx::algebra::MultivariateFactorization;
/// use kalyx::coefficient::Rationals;
/// use kalyx::context::CancelFlag;
/// use kalyx::multivariate::{MonomialOrder, MultivariateRing};
/// use kalyx::number::Rational;
/// use kalyx::{Context, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let ring = MultivariateRing::new(Rationals, &["x"], MonomialOrder::Lex, &mut context).unwrap();
/// let _fac = MultivariateFactorization {
///     ring,
///     leading: Rational::from(1_i64),
///     factors: Vec::new(),
/// };
/// ```
#[derive(Clone, Debug)]
pub struct MultivariateFactorization {
    ring: MultivariateRing<Rationals>,
    leading: Rational,
    factors: Vec<MultivariateFactor>,
}

impl MultivariateFactorization {
    /// The factorization in `ring` with the constant `leading` and `factors`,
    /// monic polynomials of total degree at least 1, each with one of the
    /// `multiplicities`, all at least 1, or `None` when there is none: the
    /// factors are not in strictly ascending canonical order or one of them is
    /// reducible. A factorization that gives up after `max_primes` primes does
    /// not show that a factor is irreducible.
    ///
    /// # Errors
    ///
    /// Those of [`factor_multivariate`].
    pub(crate) fn from_factors(
        ring: MultivariateRing<Rationals>,
        leading: Rational,
        multiplicities: &[u64],
        factors: Vec<MultivariatePolynomial<Rationals>>,
        max_primes: u64,
        context: &mut Context,
    ) -> Result<Option<Self>> {
        let mut entries: Vec<MultivariateFactor> = Vec::with_capacity(factors.len());
        for (factor, &multiplicity) in factors.into_iter().zip(multiplicities) {
            if let Some(last) = entries.last()
                && compare_canonical_multivariate(&ring, &last.factor, &factor, context)?
                    != Ordering::Less
            {
                return Ok(None);
            }
            let settled = factor_multivariate_with_limits(&ring, &factor, max_primes, context)?;
            let is_irreducible = match settled {
                Settled::Value(only) => {
                    matches!(only.factors(), [only] if only.multiplicity == 1)
                }
                Settled::State(_) => false,
            };
            if !is_irreducible {
                return Ok(None);
            }
            entries.push(MultivariateFactor {
                factor,
                multiplicity,
            });
        }
        Ok(Some(Self {
            ring,
            leading,
            factors: entries,
        }))
    }

    /// The multivariate polynomial ring in which this factorization was
    /// computed.
    #[must_use]
    pub const fn ring(&self) -> &MultivariateRing<Rationals> {
        &self.ring
    }

    /// The extracted leading rational coefficient under
    /// [`ring().order()`](MultivariateRing::order) (`0` for the zero
    /// polynomial, the constant value for a nonzero constant).
    #[must_use]
    pub const fn leading(&self) -> &Rational {
        &self.leading
    }

    /// The distinct monic irreducible factors in canonical order.
    #[must_use]
    pub fn factors(&self) -> &[MultivariateFactor] {
        &self.factors
    }

    /// Multiplies [`leading`](MultivariateFactorization::leading) by each
    /// factor raised to its multiplicity inside [`ring`](Self::ring),
    /// reconstructing the original polynomial.
    ///
    /// Guards temporary storage with [`Context::mark`] / [`Context::restore`]
    /// on error so failed calls leave `Context::retained()` unchanged.
    ///
    /// # Errors
    ///
    /// Returns `Fault(OutsideDomain)` if an internal factor dimension does not
    /// match the ring; `ResourceLimit` when work, integer bit, exponent, node,
    /// or storage byte limits are exceeded; and `Cancelled` or
    /// `DeadlineExceeded` on request interruption.
    pub fn recompose(&self, context: &mut Context) -> Result<MultivariatePolynomial<Rationals>> {
        let mark = context.mark();
        let result = self.recompose_inner(context);
        if result.is_err() {
            context.restore(mark);
        }
        result
    }

    /// Inner implementation of [`Self::recompose`] under a `Context::mark` guard.
    fn recompose_inner(&self, context: &mut Context) -> Result<MultivariatePolynomial<Rationals>> {
        check_rational_bits(&self.leading, context)?;
        context.charge(1)?;
        let mut acc = self.ring.constant(&self.leading, context)?;
        for entry in &self.factors {
            validate_poly(&self.ring, entry.factor(), context)?;
        }
        if self.factors.is_empty() || self.leading.is_zero() {
            return Ok(acc);
        }
        for entry in &self.factors {
            let pow = self
                .ring
                .power(entry.factor(), entry.multiplicity(), context)?;
            acc = self.ring.multiply(&acc, &pow, context)?;
        }
        Ok(acc)
    }

    /// Formats the factorization as single-line printable ASCII:
    ///
    /// - when `factors` is empty:
    ///   `"ring: <ring>; coefficient: <leading>; factors: none"`;
    /// - when nonempty:
    ///   `"ring: <ring>; coefficient: <leading>; factors: (<f_1>)^<m_1>, (<f_2>)^<m_2>, ..."`.
    ///
    /// Every fixed delimiter and formatted piece charges its exact byte count
    /// via [`Context::charge_output`] before being written, so exceeding
    /// `max_output_bytes` or `max_work`, or hitting cancellation or a deadline,
    /// fails with no partial output.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit` when `max_output_bytes`, `max_work`, or
    /// `max_integer_bits` is exceeded, `Fault(OutsideDomain)` if an internal
    /// factor dimension does not match the ring, and `Cancelled` or
    /// `DeadlineExceeded` on request interruption.
    pub fn format_display(&self, context: &mut Context) -> Result<String> {
        let mut out = String::new();
        write_piece(&mut out, "ring: ", context)?;
        let ring_text = format_multivariate_ring(&self.ring, context)?;
        out.push_str(&ring_text);
        write_piece(&mut out, "; coefficient: ", context)?;
        check_rational_bits(&self.leading, context)?;
        let lead_text = self.leading.to_string();
        write_piece(&mut out, &lead_text, context)?;
        if self.factors.is_empty() {
            write_piece(&mut out, "; factors: none", context)?;
            return Ok(out);
        }
        write_piece(&mut out, "; factors: ", context)?;
        for (idx, entry) in self.factors.iter().enumerate() {
            if idx > 0 {
                write_piece(&mut out, ", ", context)?;
            }
            write_piece(&mut out, "(", context)?;
            let factor_text = format_multivariate_polynomial(&self.ring, entry.factor(), context)?;
            out.push_str(&factor_text);
            write_piece(&mut out, ")^", context)?;
            let mult_text = entry.multiplicity().to_string();
            write_piece(&mut out, &mult_text, context)?;
        }
        Ok(out)
    }
}

/// Computes the complete factorization of `polynomial` in `ring`
/// ($\mathbb{Q}[x_1, \dots, x_n]$) into its leading rational coefficient and
/// distinct monic irreducible factors with positive multiplicities.
///
/// The pipeline validates the input, extracts monomial content, performs
/// recursive variable-by-variable square-free decomposition via
/// [`multivariate_gcd`], delegates single-variable factors directly to
/// [`factor_univariate`](crate::algebra::factor_univariate), factors
/// genuinely multivariate square-free components via half-degree Kronecker
/// substitution (with full-base fallback when the half-degree image vanishes)
/// and iterative subset recombination with exact trial division, canonically
/// orders the monic factors, and verifies exact recomposition equality before
/// returning.
///
/// # Errors
///
/// Returns `Fault(OutsideDomain)` when any term's exponent vector length
/// differs from `ring.variables().len()`; `ResourceLimit` when `max_work`,
/// `max_integer_bits`, `max_exponent`, `max_frames`, `max_nodes`, or
/// `max_storage_bytes` is exceeded; `Cancelled` or `DeadlineExceeded` on
/// request interruption; and `Fault(Internal)` if a mathematical self-check
/// fails or univariate factorization does not settle.
pub fn factor_multivariate(
    ring: &MultivariateRing<Rationals>,
    polynomial: &MultivariatePolynomial<Rationals>,
    context: &mut Context,
) -> Result<MultivariateFactorization> {
    #[cfg(test)]
    {
        super::multivariate_counters::record_factor_multivariate();
        super::multivariate_counters::record_multivariate_ring();
        super::multivariate_counters::record_monomial_order();
    }

    match factor_multivariate_with_limits(ring, polynomial, FACTOR_MAX_PRIMES, context)? {
        Settled::Value(factorization) => Ok(factorization),
        Settled::State(_) => Err(unsettled_univariate()),
    }
}

/// Crate-internal entry point of [`factor_multivariate`] with an explicit cap
/// on the primes of each univariate factorization. A univariate factorization
/// that gives up is the state it settled on here, and not a fault.
pub(crate) fn factor_multivariate_with_limits(
    ring: &MultivariateRing<Rationals>,
    polynomial: &MultivariatePolynomial<Rationals>,
    max_primes: u64,
    context: &mut Context,
) -> Result<Settled<MultivariateFactorization>> {
    let mark = context.mark();
    let mut collected = CollectedFactors {
        factors: Vec::new(),
        max_primes,
        abandoned: None,
    };
    let result = factor_multivariate_inner(ring, polynomial, &mut collected, context);
    if result.is_err() {
        context.restore(mark);
    }
    match (result, collected.abandoned) {
        (Err(_), Some(state)) => Ok(Settled::State(state)),
        (result, _) => result.map(Settled::Value),
    }
}

/// The monic irreducible factors found so far with their multiplicities, and
/// the univariate factorizations that find them.
struct CollectedFactors {
    factors: Vec<(MultivariatePolynomial<Rationals>, u64)>,
    max_primes: u64,
    abandoned: Option<MathState>,
}

impl CollectedFactors {
    /// Factors `polynomial` with at most `max_primes` primes. When that gives
    /// up, records the state in `abandoned` and fails, which ends the whole
    /// multivariate factorization.
    fn factor_univariate(
        &mut self,
        ring: &PolynomialRing<Rationals>,
        polynomial: &Polynomial<Rationals>,
        context: &mut Context,
    ) -> Result<Factorization> {
        match factor_univariate_with_limits(
            ring,
            polynomial,
            self.max_primes,
            FACTOR_MAX_PRIME_MODULUS,
            context,
        )? {
            Settled::Value(factorization) => Ok(factorization),
            Settled::State(state) => {
                self.abandoned = Some(state);
                Err(unsettled_univariate())
            }
        }
    }
}

/// The fault of the public entry point for a univariate factorization that
/// gave up.
fn unsettled_univariate() -> Error {
    internal("univariate factorization did not settle during multivariate factorization")
}

/// Inner implementation of [`factor_multivariate`] under a `Context::mark` guard.
fn factor_multivariate_inner(
    ring: &MultivariateRing<Rationals>,
    polynomial: &MultivariatePolynomial<Rationals>,
    collected: &mut CollectedFactors,
    context: &mut Context,
) -> Result<MultivariateFactorization> {
    validate_poly(ring, polynomial, context)?;

    if polynomial.is_zero() {
        let leading = Rational::from(0_i64);
        check_rational_bits(&leading, context)?;
        context.charge(1)?;
        return finalize_factorization(ring, polynomial, leading, Vec::new(), context);
    }

    let leading = match polynomial.leading_term() {
        Some((_, lc)) => lc.clone(),
        None => {
            return Err(internal(
                "nonzero multivariate polynomial has no leading term",
            ));
        }
    };
    check_rational_bits(&leading, context)?;

    if polynomial.total_degree() == Some(0) {
        context.charge(1)?;
        return finalize_factorization(ring, polynomial, leading, Vec::new(), context);
    }

    let monic_poly = monic(ring, polynomial, context)?;

    // Step A: extract monomial content.
    let remainder = extract_monomial_content(ring, &monic_poly, &mut collected.factors, context)?;

    // Step B: recursive variable-by-variable square-free decomposition.
    if remainder.total_degree().unwrap_or(0) >= 1 {
        let mut sqf_components: Vec<(MultivariatePolynomial<Rationals>, u64)> = Vec::new();
        squarefree_decompose_multivariate(ring, &remainder, &mut sqf_components, context)?;

        // Step C: factor each square-free component.
        for (comp, mult) in sqf_components {
            factor_component(ring, &comp, mult, collected, context)?;
        }
    }

    // Step D: canonical sort, merge equal monic factors, recompose self-check, and storage check.
    let mut factors = std::mem::take(&mut collected.factors);
    sort_canonical_factors(ring, &mut factors, context)?;
    let merged = merge_sorted_factors(factors)?;
    finalize_factorization(ring, polynomial, leading, merged, context)
}

/// Verifies aggregate storage and exact recomposition equality before returning
/// a [`MultivariateFactorization`].
pub(crate) fn finalize_factorization(
    ring: &MultivariateRing<Rationals>,
    original: &MultivariatePolynomial<Rationals>,
    leading: Rational,
    factors: Vec<MultivariateFactor>,
    context: &mut Context,
) -> Result<MultivariateFactorization> {
    check_factorization_storage(ring, &leading, &factors, context)?;
    let candidate = MultivariateFactorization {
        ring: ring.clone(),
        leading,
        factors,
    };
    let recomposed = candidate.recompose(context)?;
    if !multivariate_polys_equal(&recomposed, original) {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "multivariate factorization recomposition did not match input",
        ));
    }
    Ok(candidate)
}

/// Extracts the greatest common monomial factor $\prod_i x_i^{e_i}$ from a
/// nonzero monic polynomial, pushing `(x_i, e_i)` for each $e_i > 0$ and
/// returning the shifted monic cofactor.
fn extract_monomial_content(
    ring: &MultivariateRing<Rationals>,
    poly: &MultivariatePolynomial<Rationals>,
    out: &mut Vec<(MultivariatePolynomial<Rationals>, u64)>,
    context: &mut Context,
) -> Result<MultivariatePolynomial<Rationals>> {
    let n_vars = ring.variables().len();
    let mut min_exp = match poly.monomials().first() {
        Some(first) => first.clone(),
        None => return Ok(poly.clone()),
    };
    for exp in poly.monomials().iter().skip(1) {
        context.charge(1)?;
        for (slot, &e) in min_exp.iter_mut().zip(exp.iter()) {
            if e < *slot {
                *slot = e;
            }
        }
    }

    let mut has_content = false;
    for (var_idx, &power) in min_exp.iter().enumerate().take(n_vars) {
        if power > 0 {
            has_content = true;
            let generator = ring.generator(var_idx, context)?;
            out.push((generator, u64::from(power)));
        }
    }

    if !has_content {
        return Ok(poly.clone());
    }

    let mut shifted_exps: Vec<Vec<u32>> = Vec::with_capacity(poly.monomials().len());
    let mut coeffs: Vec<Rational> = Vec::with_capacity(poly.coefficients().len());
    for (exp, coeff) in poly.terms() {
        context.charge(1)?;
        let mut next_exp = Vec::with_capacity(n_vars);
        for k in 0..n_vars {
            next_exp.push(exp[k] - min_exp[k]);
        }
        shifted_exps.push(next_exp);
        coeffs.push(coeff.clone());
    }
    let term_refs: Vec<(&[u32], Rational)> = shifted_exps
        .iter()
        .zip(coeffs)
        .map(|(e, c)| (e.as_slice(), c))
        .collect();
    ring.from_terms(&term_refs, context)
}

/// Recursively decomposes `poly` into square-free components `(component, mult)`
/// by splitting out content independent of the first active variable and running
/// Musser's square-free decomposition in that variable.
///
/// Single-active-variable polynomials are emitted directly as `(monic(poly), 1)`
/// so [`factor_univariate_with_limits`] performs their square-free and complete
/// factorization in one pass.
fn squarefree_decompose_multivariate(
    ring: &MultivariateRing<Rationals>,
    poly: &MultivariatePolynomial<Rationals>,
    out: &mut Vec<(MultivariatePolynomial<Rationals>, u64)>,
    context: &mut Context,
) -> Result<()> {
    with_frame(context, |context| {
        if poly.is_zero() || poly.total_degree().unwrap_or(0) == 0 {
            return Ok(());
        }

        let n_vars = ring.variables().len();
        let active = active_variables(poly, n_vars);
        if active.is_empty() {
            return Ok(());
        }
        if active.len() == 1 {
            out.push((monic(ring, poly, context)?, 1));
            return Ok(());
        }

        let var_idx = active[0];
        let content = content_independent_of_var(ring, poly, var_idx, context)?;
        let prim = if content.total_degree().unwrap_or(0) >= 1 {
            squarefree_decompose_multivariate(ring, &content, out, context)?;
            let Some(quot) = exact_divide(ring, poly, &content, context)? else {
                return Err(internal(
                    "multivariate content does not divide polynomial during square-free decomposition",
                ));
            };
            monic(ring, &quot, context)?
        } else {
            monic(ring, poly, context)?
        };

        // Musser square-free decomposition of `prim` in `ring.variables()[var_idx]`.
        let deriv = ring.derivative(&prim, &ring.variables()[var_idx], context)?;
        let mut g = multivariate_gcd(ring, &prim, &deriv, context)?;
        let Some(mut w) = exact_divide(ring, &prim, &g, context)? else {
            return Err(internal(
                "derivative gcd does not divide polynomial during square-free decomposition",
            ));
        };

        let mut mult = 1_u64;
        while w.total_degree().unwrap_or(0) >= 1 {
            context.charge(1)?;
            let y = multivariate_gcd(ring, &w, &g, context)?;
            let Some(z) = exact_divide(ring, &w, &y, context)? else {
                return Err(internal("square-free step gcd does not divide cofactor"));
            };
            if z.total_degree().unwrap_or(0) >= 1 {
                out.push((monic(ring, &z, context)?, mult));
            }
            w = y;
            let Some(next_g) = exact_divide(ring, &g, &w, context)? else {
                return Err(internal(
                    "square-free step cofactor does not divide derivative gcd",
                ));
            };
            g = next_g;
            mult = mult
                .checked_add(1)
                .ok_or_else(|| internal("square-free multiplicity overflow"))?;
        }

        if g.total_degree().unwrap_or(0) >= 1 {
            return Err(internal(
                "square-free decomposition left non-constant remainder",
            ));
        }
        Ok(())
    })
}

/// Computes the monic GCD of all coefficients of `poly` when viewed as a
/// polynomial in `ring.variables()[var_idx]` over the remaining variables.
fn content_independent_of_var(
    ring: &MultivariateRing<Rationals>,
    poly: &MultivariatePolynomial<Rationals>,
    var_idx: usize,
    context: &mut Context,
) -> Result<MultivariatePolynomial<Rationals>> {
    let mut groups: BTreeMap<u32, Vec<(Vec<u32>, Rational)>> = BTreeMap::new();
    for (exp, coeff) in poly.terms() {
        context.charge(1)?;
        let power = exp[var_idx];
        let mut rest_exp = exp.to_vec();
        rest_exp[var_idx] = 0;
        groups
            .entry(power)
            .or_default()
            .push((rest_exp, coeff.clone()));
    }

    let mut content: Option<MultivariatePolynomial<Rationals>> = None;
    for (_, terms) in groups {
        let term_refs: Vec<(&[u32], Rational)> = terms
            .iter()
            .map(|(e, c)| (e.as_slice(), c.clone()))
            .collect();
        let coeff_poly = ring.from_terms(&term_refs, context)?;
        content = match content {
            None => Some(monic(ring, &coeff_poly, context)?),
            Some(prev) => {
                let next = multivariate_gcd(ring, &prev, &coeff_poly, context)?;
                if next.total_degree().unwrap_or(0) == 0 {
                    return ring.one(context);
                }
                Some(next)
            }
        };
    }

    match content {
        Some(c) => Ok(c),
        None => ring.one(context),
    }
}

/// Factors one component `(comp, mult)` into monic irreducible factors in `ring`.
fn factor_component(
    ring: &MultivariateRing<Rationals>,
    comp: &MultivariatePolynomial<Rationals>,
    mult: u64,
    out: &mut CollectedFactors,
    context: &mut Context,
) -> Result<()> {
    let total_deg = comp.total_degree().unwrap_or(0);
    if total_deg == 0 {
        return Ok(());
    }
    if total_deg == 1 {
        out.factors.push((monic(ring, comp, context)?, mult));
        return Ok(());
    }

    let n_vars = ring.variables().len();
    let active = active_variables(comp, n_vars);
    if active.len() == 1 {
        return factor_single_variable(ring, comp, active[0], mult, out, context);
    }

    // Peel any single-variable content in each active variable before Kronecker.
    let work = strip_univariate_contents(ring, comp, mult, out, context)?;
    let work_deg = work.total_degree().unwrap_or(0);
    if work_deg == 0 {
        return Ok(());
    }
    if work_deg == 1 {
        out.factors.push((monic(ring, &work, context)?, mult));
        return Ok(());
    }
    let work_active = active_variables(&work, n_vars);
    if work_active.len() == 1 {
        return factor_single_variable(ring, &work, work_active[0], mult, out, context);
    }

    factor_kronecker(ring, &work, &work_active, mult, out, context)
}

/// Factors a polynomial that depends on a single variable `var_idx` by
/// delegating to [`factor_univariate_with_limits`] and lifting its monic
/// irreducible factors back into `ring`.
fn factor_single_variable(
    ring: &MultivariateRing<Rationals>,
    poly: &MultivariatePolynomial<Rationals>,
    var_idx: usize,
    mult: u64,
    out: &mut CollectedFactors,
    context: &mut Context,
) -> Result<()> {
    let u_ring = PolynomialRing::new(Rationals, &ring.variables()[var_idx], context)?;
    let mut u_terms: Vec<(u64, Rational)> = Vec::with_capacity(poly.monomials().len());
    for (exp, coeff) in poly.terms() {
        context.charge(1)?;
        u_terms.push((u64::from(exp[var_idx]), coeff.clone()));
    }
    u_terms.sort_by_key(|(deg, _)| *deg);
    let u_poly = build_univariate_poly(&u_ring, &u_terms, context)?;
    factor_univariate_and_lift(ring, &u_ring, &u_poly, var_idx, mult, out, context)
}

/// Factors `u_poly` in `u_ring` via [`factor_univariate_with_limits`] and
/// lifts every irreducible factor into `ring` along variable `var_idx`.
fn factor_univariate_and_lift(
    ring: &MultivariateRing<Rationals>,
    u_ring: &PolynomialRing<Rationals>,
    u_poly: &Polynomial<Rationals>,
    var_idx: usize,
    mult: u64,
    out: &mut CollectedFactors,
    context: &mut Context,
) -> Result<()> {
    let fac = out.factor_univariate(u_ring, u_poly, context)?;

    for entry in fac.factors() {
        let lifted = lift_univariate_to_ring(ring, entry.factor(), var_idx, context)?;
        let monic_lifted = monic(ring, &lifted, context)?;
        let combined_mult = mult
            .checked_mul(entry.multiplicity())
            .ok_or_else(|| internal("factor multiplicity overflow"))?;
        out.factors.push((monic_lifted, combined_mult));
    }
    Ok(())
}

/// Lifts a univariate `Polynomial<Rationals>` into `ring` along variable
/// `var_idx`.
fn lift_univariate_to_ring(
    ring: &MultivariateRing<Rationals>,
    u_poly: &Polynomial<Rationals>,
    var_idx: usize,
    context: &mut Context,
) -> Result<MultivariatePolynomial<Rationals>> {
    let n_vars = ring.variables().len();
    let mut exps: Vec<Vec<u32>> = Vec::with_capacity(u_poly.degrees().len());
    let mut coeffs: Vec<Rational> = Vec::with_capacity(u_poly.coefficients().len());
    for (&deg, coeff) in u_poly.degrees().iter().zip(u_poly.coefficients().iter()) {
        context.charge(1)?;
        let deg_u32 = u32::try_from(deg)
            .map_err(|_| internal("univariate factor degree exceeds u32 range"))?;
        let mut exp = vec![0_u32; n_vars];
        exp[var_idx] = deg_u32;
        exps.push(exp);
        coeffs.push(coeff.clone());
    }
    let term_refs: Vec<(&[u32], Rational)> = exps
        .iter()
        .zip(coeffs)
        .map(|(e, c)| (e.as_slice(), c))
        .collect();
    ring.from_terms(&term_refs, context)
}

/// Strips any single-variable polynomial divisor in each active variable of
/// `comp` via univariate [`multimodular_gcd`], factors each stripped univariate
/// content via [`factor_univariate_with_limits`], and returns the remaining
/// monic cofactor.
fn strip_univariate_contents(
    ring: &MultivariateRing<Rationals>,
    comp: &MultivariatePolynomial<Rationals>,
    mult: u64,
    out: &mut CollectedFactors,
    context: &mut Context,
) -> Result<MultivariatePolynomial<Rationals>> {
    let n_vars = ring.variables().len();
    let mut work = comp.clone();
    let initial_active = active_variables(&work, n_vars);
    let mut current_active = initial_active.clone();

    for var_idx in initial_active {
        if work.total_degree().unwrap_or(0) <= 1 {
            break;
        }
        if current_active.len() <= 1 {
            break;
        }
        if !current_active.contains(&var_idx) {
            continue;
        }

        let u_ring = PolynomialRing::new(Rationals, &ring.variables()[var_idx], context)?;
        let mut groups: BTreeMap<Vec<u32>, Vec<(u64, Rational)>> = BTreeMap::new();
        for (exp, coeff) in work.terms() {
            context.charge(1)?;
            let mut key = exp.to_vec();
            let deg = u64::from(key[var_idx]);
            key[var_idx] = 0;
            groups.entry(key).or_default().push((deg, coeff.clone()));
        }

        let mut content_u: Option<Polynomial<Rationals>> = None;
        for (_, mut terms) in groups {
            terms.sort_by_key(|(deg, _)| *deg);
            let poly_u = build_univariate_poly(&u_ring, &terms, context)?;
            content_u = match content_u {
                None => Some(u_ring.monic(&poly_u, context)?),
                Some(prev) => {
                    let g = multimodular_gcd(&u_ring, &prev, &poly_u, context)?;
                    if g.degree().unwrap_or(0) == 0 {
                        content_u = Some(g);
                        break;
                    }
                    Some(g)
                }
            };
        }

        let Some(g_u) = content_u else {
            continue;
        };
        if g_u.degree().unwrap_or(0) == 0 {
            continue;
        }

        let g_mv = lift_univariate_to_ring(ring, &g_u, var_idx, context)?;
        factor_univariate_and_lift(ring, &u_ring, &g_u, var_idx, mult, out, context)?;
        let Some(next_work) = exact_divide(ring, &work, &g_mv, context)? else {
            return Err(internal(
                "univariate content does not divide multivariate polynomial",
            ));
        };
        work = monic(ring, &next_work, context)?;
        current_active = active_variables(&work, n_vars);
    }

    Ok(work)
}

/// Factors a genuinely multivariate square-free polynomial `work` (at least two
/// active variables, total degree at least 2, no single-variable divisors) via
/// half-degree Kronecker substitution with full-base fallback and iterative
/// subset recombination.
fn factor_kronecker(
    ring: &MultivariateRing<Rationals>,
    work: &MultivariatePolynomial<Rationals>,
    active: &[usize],
    mult: u64,
    out: &mut CollectedFactors,
    context: &mut Context,
) -> Result<()> {
    let n_vars = ring.variables().len();
    let total_deg = work.total_degree().unwrap_or(0);
    let mut ordered_vars: Vec<(usize, u32)> = active
        .iter()
        .map(|&v| (v, partial_degree(work, v)))
        .collect();
    // Descending partial degree, ties broken by ascending variable index.
    ordered_vars.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));

    let t_ring = PolynomialRing::new(Rationals, "t", context)?;

    // Attempt half-degree Kronecker map first; fall back to full injective bases if F(t) == 0.
    let (half_degree, bases, weights, f_t) = {
        let (half_bases, half_weights, half_f_t) =
            build_kronecker_image(work, &ordered_vars, total_deg, true, &t_ring, context)?;
        if half_f_t.is_zero() {
            let (full_bases, full_weights, full_f_t) =
                build_kronecker_image(work, &ordered_vars, total_deg, false, &t_ring, context)?;
            if full_f_t.is_zero() {
                return Err(internal(
                    "full-base Kronecker image of nonzero polynomial vanished",
                ));
            }
            (false, full_bases, full_weights, full_f_t)
        } else {
            (true, half_bases, half_weights, half_f_t)
        }
    };

    // In half-degree mode, a nonzero constant image proves `work` is irreducible:
    // any proper factor of total degree <= floor(D/2) maps injectively to degree >= 1.
    if half_degree && f_t.degree() == Some(0) {
        out.factors.push((monic(ring, work, context)?, mult));
        return Ok(());
    }

    let u_fac = out.factor_univariate(&t_ring, &f_t, context)?;

    // Expand univariate factors with multiplicity into a flat canonically sorted list.
    let mut remaining: Vec<Polynomial<Rationals>> = Vec::new();
    for entry in u_fac.factors() {
        for _ in 0..entry.multiplicity() {
            context.charge(1)?;
            remaining.push(entry.factor().clone());
        }
    }
    sort_univariate_factors(&mut remaining, context)?;

    let mut cofactor = monic(ring, work, context)?;
    let mut cofactor_total_deg = total_deg;
    let mut cofactor_degs = ordered_partial_degrees(&cofactor, &ordered_vars);
    let mut half_bound = cofactor_total_deg / 2;
    let mut max_t_deg = compute_max_t_deg(
        half_degree,
        &weights,
        &cofactor_degs,
        half_bound,
        &remaining,
    );

    let mut subset_size = 1_usize;
    loop {
        let stop = if half_degree {
            if subset_size > remaining.len() {
                true
            } else {
                let min_sum = remaining[..subset_size]
                    .iter()
                    .map(|p| p.degree().unwrap_or(0))
                    .fold(0_u64, u64::saturating_add);
                min_sum > max_t_deg
            }
        } else {
            subset_size.saturating_mul(2) > remaining.len()
        };
        if stop {
            break;
        }

        let max_cand_total_deg = if half_degree {
            half_bound
        } else {
            cofactor_total_deg.saturating_sub(1)
        };

        let mut found_divisor = false;
        let mut selection = first_combination(&remaining, subset_size, max_t_deg, context)?;

        while let Some(mut sel) = selection {
            context.charge(1)?;
            let mut sum_deg = 0_u64;
            for &idx in &sel {
                sum_deg = sum_deg.saturating_add(remaining[idx].degree().unwrap_or(0));
            }

            if sum_deg >= 1 && sum_deg <= max_t_deg {
                let mut prod = remaining[sel[0]].clone();
                for &idx in sel.iter().skip(1) {
                    prod = t_ring.multiply(&prod, &remaining[idx], context)?;
                }

                if let Some(cand) = decode_kronecker(
                    ring,
                    &prod,
                    n_vars,
                    &ordered_vars,
                    &bases,
                    &cofactor_degs,
                    max_cand_total_deg,
                    context,
                )? && let Some(next_cofactor) = exact_divide(ring, &cofactor, &cand, context)?
                {
                    out.factors.push((monic(ring, &cand, context)?, mult));

                    // Remove chosen indices from `remaining`.
                    let mut next_remaining = Vec::with_capacity(remaining.len() - sel.len());
                    let mut sel_pos = 0_usize;
                    for (idx, poly) in remaining.into_iter().enumerate() {
                        if sel_pos < sel.len() && sel[sel_pos] == idx {
                            sel_pos += 1;
                        } else {
                            next_remaining.push(poly);
                        }
                    }
                    remaining = next_remaining;

                    cofactor = monic(ring, &next_cofactor, context)?;
                    let next_total_deg = cofactor.total_degree().unwrap_or(0);
                    if next_total_deg == 0 {
                        return Ok(());
                    }
                    if next_total_deg == 1 {
                        out.factors.push((cofactor, mult));
                        return Ok(());
                    }
                    let next_active = active_variables(&cofactor, n_vars);
                    if next_active.len() == 1 {
                        return factor_single_variable(
                            ring,
                            &cofactor,
                            next_active[0],
                            mult,
                            out,
                            context,
                        );
                    }

                    cofactor_total_deg = next_total_deg;
                    cofactor_degs = ordered_partial_degrees(&cofactor, &ordered_vars);
                    half_bound = cofactor_total_deg / 2;
                    max_t_deg = compute_max_t_deg(
                        half_degree,
                        &weights,
                        &cofactor_degs,
                        half_bound,
                        &remaining,
                    );
                    found_divisor = true;
                    break;
                }
            }

            if next_combination(&remaining, &mut sel, max_t_deg, context)? {
                selection = Some(sel);
            } else {
                selection = None;
            }
        }

        if !found_divisor {
            subset_size = subset_size
                .checked_add(1)
                .ok_or_else(|| internal("subset size overflow in multivariate recombination"))?;
        }
    }

    if cofactor.total_degree().unwrap_or(0) >= 1 {
        out.factors.push((monic(ring, &cofactor, context)?, mult));
    }
    Ok(())
}

/// Computes mixed-radix bases, weights, pre-checks the maximum mapped $t$-exponent
/// against `LimitField::Exponent`, and constructs the univariate image $F(t)$.
fn build_kronecker_image(
    poly: &MultivariatePolynomial<Rationals>,
    ordered_vars: &[(usize, u32)],
    total_deg: u32,
    half_degree: bool,
    t_ring: &PolynomialRing<Rationals>,
    context: &mut Context,
) -> Result<(Vec<u64>, Vec<u64>, Polynomial<Rationals>)> {
    let m = ordered_vars.len();
    let half_deg = total_deg / 2;
    let mut bases = Vec::with_capacity(m);
    for &(_, deg) in ordered_vars {
        let cap = if half_degree { deg.min(half_deg) } else { deg };
        bases.push(u64::from(cap).saturating_add(1));
    }

    let mut weights = Vec::with_capacity(m);
    let mut weight = 1_u64;
    for (idx, &base) in bases.iter().enumerate() {
        weights.push(weight);
        if idx + 1 < m {
            match weight.checked_mul(base) {
                Some(next) => weight = next,
                None => {
                    context.check_width_at(
                        LimitField::Exponent,
                        UNIVARIATE_DEGREE_WIDTH,
                        None,
                        None,
                    )?;
                    return Err(internal("exponent overflow check unexpectedly succeeded"));
                }
            }
        }
    }

    // Pre-check max mapped t-exponent across all terms BEFORE building F(t).
    let mut max_t_exp = 0_u64;
    for exp in poly.monomials() {
        context.charge(1)?;
        let mut t_exp = 0_u64;
        for (pos, &(var_idx, _)) in ordered_vars.iter().enumerate() {
            let Some(next) = u64::from(exp[var_idx])
                .checked_mul(weights[pos])
                .and_then(|term| t_exp.checked_add(term))
            else {
                context.check_width_at(
                    LimitField::Exponent,
                    UNIVARIATE_DEGREE_WIDTH,
                    None,
                    None,
                )?;
                return Err(internal("exponent overflow check unexpectedly succeeded"));
            };
            t_exp = next;
        }
        if t_exp > max_t_exp {
            max_t_exp = t_exp;
        }
    }
    context.check_width_at(
        LimitField::Exponent,
        UNIVARIATE_DEGREE_WIDTH,
        Some(max_t_exp),
        None,
    )?;

    // Build F(t), combining colliding terms in half-degree mode.
    let mut mapped: BTreeMap<u64, Rational> = BTreeMap::new();
    for (exp, coeff) in poly.terms() {
        context.charge(1)?;
        let mut t_exp = 0_u64;
        for (pos, &(var_idx, _)) in ordered_vars.iter().enumerate() {
            t_exp += u64::from(exp[var_idx]) * weights[pos];
        }
        if let Some(existing) = mapped.get_mut(&t_exp) {
            *existing = existing.add(coeff, context)?;
        } else {
            mapped.insert(t_exp, coeff.clone());
        }
    }

    let mut terms: Vec<(u64, Rational)> = Vec::with_capacity(mapped.len());
    for (deg, coeff) in mapped {
        if !coeff.is_zero() {
            terms.push((deg, coeff));
        }
    }
    let f_t = build_univariate_poly(t_ring, &terms, context)?;
    Ok((bases, weights, f_t))
}

/// Decodes a univariate polynomial $U(t)$ in mixed-radix base `bases` into a
/// candidate multivariate polynomial in `ring`, returning `Ok(None)` if any
/// decoded exponent exceeds `cofactor_degs` or if total degree is `0` or
/// exceeds `max_cand_total_deg`.
#[allow(
    clippy::too_many_arguments,
    reason = "explicit immutable Kronecker decoding parameters avoid redundant allocation"
)]
fn decode_kronecker(
    ring: &MultivariateRing<Rationals>,
    u_poly: &Polynomial<Rationals>,
    n_vars: usize,
    ordered_vars: &[(usize, u32)],
    bases: &[u64],
    cofactor_degs: &[u32],
    max_cand_total_deg: u32,
    context: &mut Context,
) -> Result<Option<MultivariatePolynomial<Rationals>>> {
    if u_poly.is_zero() || u_poly.degree() == Some(0) {
        return Ok(None);
    }

    let mut exps: Vec<Vec<u32>> = Vec::with_capacity(u_poly.degrees().len());
    let mut coeffs: Vec<Rational> = Vec::with_capacity(u_poly.coefficients().len());
    let mut cand_total_deg = 0_u32;

    for (&deg, coeff) in u_poly.degrees().iter().zip(u_poly.coefficients().iter()) {
        context.charge(1)?;
        let mut rem = deg;
        let mut exp = vec![0_u32; n_vars];
        let mut term_total = 0_u32;

        for (pos, &(var_idx, _)) in ordered_vars.iter().enumerate() {
            let digit = if pos + 1 < bases.len() {
                let d = rem % bases[pos];
                rem /= bases[pos];
                d
            } else {
                rem
            };
            if digit > u64::from(cofactor_degs[pos]) {
                return Ok(None);
            }
            let Ok(digit_u32) = u32::try_from(digit) else {
                return Ok(None);
            };
            let Some(next_total) = term_total.checked_add(digit_u32) else {
                return Ok(None);
            };
            if next_total > max_cand_total_deg {
                return Ok(None);
            }
            exp[var_idx] = digit_u32;
            term_total = next_total;
        }

        if term_total > cand_total_deg {
            cand_total_deg = term_total;
        }
        exps.push(exp);
        coeffs.push(coeff.clone());
    }

    if cand_total_deg == 0 {
        return Ok(None);
    }

    let term_refs: Vec<(&[u32], Rational)> = exps
        .iter()
        .zip(coeffs)
        .map(|(e, c)| (e.as_slice(), c))
        .collect();
    let cand = ring.from_terms(&term_refs, context)?;
    Ok(Some(cand))
}

/// Computes the upper bound on $\deg_t(\phi(\text{cand}))$ for candidate
/// divisors of the current cofactor.
fn compute_max_t_deg(
    half_degree: bool,
    weights: &[u64],
    cofactor_degs: &[u32],
    half_bound: u32,
    remaining: &[Polynomial<Rationals>],
) -> u64 {
    if half_degree {
        // Exact greedy maximum of sum(e_i * W_i) for 0 <= e_i <= min(d_i, half_bound)
        // and sum(e_i) <= half_bound, leveraging strictly increasing W_0 < ... < W_{m-1}.
        let mut rem = half_bound;
        let mut total = 0_u64;
        let mut idx = weights.len();
        while idx > 0 && rem > 0 {
            idx -= 1;
            let take = cofactor_degs[idx].min(rem);
            total = total.saturating_add(u64::from(take).saturating_mul(weights[idx]));
            rem -= take;
        }
        total
    } else {
        remaining
            .iter()
            .map(|p| p.degree().unwrap_or(0))
            .fold(0_u64, u64::saturating_add)
            .saturating_sub(1)
    }
}

/// Builds the lexicographically first combination of size `s` from `remaining`
/// (sorted by ascending degree) whose degree sum does not exceed `max_t_deg`.
fn first_combination(
    remaining: &[Polynomial<Rationals>],
    s: usize,
    max_t_deg: u64,
    context: &mut Context,
) -> Result<Option<Vec<usize>>> {
    if s == 0 || s > remaining.len() {
        return Ok(None);
    }
    let mut sel = Vec::with_capacity(s);
    let mut deg_sum = 0_u64;
    for (idx, poly) in remaining.iter().enumerate().take(s) {
        context.charge(1)?;
        deg_sum = deg_sum.saturating_add(poly.degree().unwrap_or(0));
        sel.push(idx);
    }
    if deg_sum > max_t_deg {
        return Ok(None);
    }
    Ok(Some(sel))
}

/// Advances `sel` in place to the next unique multiset combination from
/// `remaining` (sorted by ascending degree then canonical order) with degree
/// sum at most `max_t_deg`.
fn next_combination(
    remaining: &[Polynomial<Rationals>],
    sel: &mut [usize],
    max_t_deg: u64,
    context: &mut Context,
) -> Result<bool> {
    let n = remaining.len();
    let s = sel.len();
    let mut k = s;
    while k > 0 {
        k -= 1;
        context.charge(1)?;
        let limit = n - (s - k);
        let mut next_i = sel[k] + 1;
        while next_i <= limit && rational_polys_equal(&remaining[next_i], &remaining[sel[k]]) {
            context.charge(1)?;
            next_i += 1;
        }
        if next_i > limit {
            continue;
        }

        let mut deg_sum = 0_u64;
        for &idx in &sel[..k] {
            deg_sum = deg_sum.saturating_add(remaining[idx].degree().unwrap_or(0));
        }
        let tail_len = s - k;
        for offset in 0..tail_len {
            deg_sum = deg_sum.saturating_add(remaining[next_i + offset].degree().unwrap_or(0));
        }
        if deg_sum > max_t_deg {
            // Remaining degrees are non-decreasing, so no larger index at slot `k` can fit.
            continue;
        }

        for offset in 0..tail_len {
            sel[k + offset] = next_i + offset;
        }
        return Ok(true);
    }
    Ok(false)
}

/// Sorts univariate polynomials in ascending degree then canonical polynomial
/// order using deterministic fallible insertion sort.
fn sort_univariate_factors(
    factors: &mut [Polynomial<Rationals>],
    context: &mut Context,
) -> Result<()> {
    let mut idx = 1_usize;
    while idx < factors.len() {
        let mut pos = idx;
        while pos > 0 {
            let ord = compare_canonical_polynomial(&factors[pos - 1], &factors[pos], context)?;
            if ord == Ordering::Greater {
                factors.swap(pos - 1, pos);
                pos -= 1;
            } else {
                break;
            }
        }
        idx += 1;
    }
    Ok(())
}

/// Canonical total order on `MultivariatePolynomial<Rationals>` in `ring`:
/// ascending total degree, then lexicographic comparison of terms in strictly
/// descending `ring.order()` (monomial under `ring.order().compare_exponents`,
/// then exact rational coefficient; shorter term list precedes longer).
fn compare_canonical_multivariate(
    ring: &MultivariateRing<Rationals>,
    left: &MultivariatePolynomial<Rationals>,
    right: &MultivariatePolynomial<Rationals>,
    context: &mut Context,
) -> Result<Ordering> {
    context.charge(1)?;
    let deg_ord = left.total_degree().cmp(&right.total_degree());
    if deg_ord != Ordering::Equal {
        return Ok(deg_ord);
    }

    let order = ring.order();
    let mut left_iter = left.terms().rev();
    let mut right_iter = right.terms().rev();
    loop {
        context.charge(1)?;
        match (left_iter.next(), right_iter.next()) {
            (Some((l_exp, l_coeff)), Some((r_exp, r_coeff))) => {
                let exp_ord = order.compare_exponents(l_exp, r_exp);
                if exp_ord != Ordering::Equal {
                    return Ok(exp_ord);
                }
                let coeff_ord = l_coeff.compare(r_coeff, context)?;
                if coeff_ord != Ordering::Equal {
                    return Ok(coeff_ord);
                }
            }
            (None, Some(_)) => return Ok(Ordering::Less),
            (Some(_), None) => return Ok(Ordering::Greater),
            (None, None) => return Ok(Ordering::Equal),
        }
    }
}

/// Sorts `(factor, multiplicity)` pairs into canonical order via deterministic
/// fallible insertion sort.
fn sort_canonical_factors(
    ring: &MultivariateRing<Rationals>,
    factors: &mut [(MultivariatePolynomial<Rationals>, u64)],
    context: &mut Context,
) -> Result<()> {
    let mut idx = 1_usize;
    while idx < factors.len() {
        let mut pos = idx;
        while pos > 0 {
            let ord = compare_canonical_multivariate(
                ring,
                &factors[pos - 1].0,
                &factors[pos].0,
                context,
            )?;
            if ord == Ordering::Greater {
                factors.swap(pos - 1, pos);
                pos -= 1;
            } else {
                break;
            }
        }
        idx += 1;
    }
    Ok(())
}

/// Merges adjacent equal monic factors by summing their multiplicities.
fn merge_sorted_factors(
    factors: Vec<(MultivariatePolynomial<Rationals>, u64)>,
) -> Result<Vec<MultivariateFactor>> {
    let mut merged: Vec<MultivariateFactor> = Vec::with_capacity(factors.len());
    for (factor, mult) in factors {
        if mult == 0 {
            return Err(internal("factor multiplicity must be positive"));
        }
        if let Some(last) = merged.last_mut()
            && multivariate_polys_equal(&last.factor, &factor)
        {
            last.multiplicity = last
                .multiplicity
                .checked_add(mult)
                .ok_or_else(|| internal("factor multiplicity overflow"))?;
        } else {
            merged.push(MultivariateFactor {
                factor,
                multiplicity: mult,
            });
        }
    }
    Ok(merged)
}

/// Structural equality on canonical `MultivariatePolynomial<Rationals>`.
fn multivariate_polys_equal(
    left: &MultivariatePolynomial<Rationals>,
    right: &MultivariatePolynomial<Rationals>,
) -> bool {
    left.monomials() == right.monomials() && left.coefficients() == right.coefficients()
}

/// Returns the ascending indices of variables appearing with degree $\ge 1$ in
/// `poly`.
fn active_variables(poly: &MultivariatePolynomial<Rationals>, n_vars: usize) -> Vec<usize> {
    let mut active = vec![false; n_vars];
    for exp in poly.monomials() {
        for (idx, &e) in exp.iter().enumerate() {
            if e > 0 {
                active[idx] = true;
            }
        }
    }
    active
        .into_iter()
        .enumerate()
        .filter_map(|(idx, used)| used.then_some(idx))
        .collect()
}

/// Returns the partial degree of `poly` in variable `var_idx`.
fn partial_degree(poly: &MultivariatePolynomial<Rationals>, var_idx: usize) -> u32 {
    poly.monomials()
        .iter()
        .map(|exp| exp[var_idx])
        .max()
        .unwrap_or(0)
}

/// Returns the partial degrees of `poly` in the order of `ordered_vars`.
fn ordered_partial_degrees(
    poly: &MultivariatePolynomial<Rationals>,
    ordered_vars: &[(usize, u32)],
) -> Vec<u32> {
    ordered_vars
        .iter()
        .map(|&(var_idx, _)| partial_degree(poly, var_idx))
        .collect()
}

/// Checks aggregate value storage across `ring`, `leading`, and all `factors`
/// at `LimitScope::Value` using checked `u64` arithmetic.
fn check_factorization_storage(
    ring: &MultivariateRing<Rationals>,
    leading: &Rational,
    factors: &[MultivariateFactor],
    context: &Context,
) -> Result<()> {
    let lead_storage = leading.storage();
    let mut nodes: Option<u64> = Some(lead_storage.nodes);
    let mut bytes: Option<u64> = Some(lead_storage.bytes);

    for var in ring.variables() {
        nodes = nodes.and_then(|n| n.checked_add(1));
        bytes = bytes.and_then(|b| b.checked_add(var.len() as u64));
    }

    for entry in factors {
        let factor_storage = ring.storage(entry.factor());
        let mult_bytes = bit_length(entry.multiplicity()).saturating_add(4);
        nodes = nodes
            .and_then(|n| n.checked_add(factor_storage.nodes))
            .and_then(|n| n.checked_add(1));
        bytes = bytes
            .and_then(|b| b.checked_add(factor_storage.bytes))
            .and_then(|b| b.checked_add(mult_bytes));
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
