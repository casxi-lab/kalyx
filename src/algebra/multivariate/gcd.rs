//! Multimodular greatest common divisor of multivariate polynomials over
//! $\mathbb{Q}[x_1, \dots, x_n]$ using deterministic ascending primes,
//! recursive evaluation and Newton interpolation over $\mathbb{F}_p$,
//! Chinese remaindering, symmetric lifting, and exact integer trial division.

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::convert::Infallible;

use crate::algebra::gcd::{
    DirectFoundations, GcdFoundations, multimodular_gcd_with_limit_and_foundations,
};
use crate::algebra::primes::AscendingPrimes;
use crate::algebra::primitive::internal;
use crate::coefficient::{
    CoefficientRing, ExactDivision, Integers, MapResult, PrimeField, PrimeResidue,
    RationalReduction, Rationals, RingQuotient,
};
use crate::multivariate::{MultivariatePolynomial, MultivariateRing};
use crate::number::{self, Congruence, CrtResult, Integer, Rational};
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::{Context, Error, LimitAmount, LimitExceeded, LimitField, LimitId, Result};

use super::division::{monic, monomial_divides, validate_poly};

/// Maximum number of candidate primes tested in ascending order by
/// [`multivariate_gcd`] before failing with `ResourceLimit(Work)`.
pub const MULTIVARIATE_GCD_MAX_PRIMES: u64 = 512;

/// Maximum prime modulus permitted by [`multivariate_gcd`] before failing with
/// `ResourceLimit(Work)`.
pub const MULTIVARIATE_GCD_MAX_PRIME_MODULUS: u32 = 65_537;

/// Sparse multivariate polynomial in `n_vars` variables with nonzero
/// coefficients in strictly increasing lexicographic exponent order.
#[derive(Clone, Debug)]
struct SparsePoly<C> {
    n_vars: usize,
    terms: Vec<(Vec<u32>, C)>,
}

type ZPoly = SparsePoly<Integer>;
type FpPoly = SparsePoly<u32>;

/// Accumulated Chinese remainder state for the candidate multivariate GCD
/// scaled by $L = \gcd(\mathrm{lc}_{\mathrm{lex}}(\bar{A}),
/// \mathrm{lc}_{\mathrm{lex}}(\bar{B}))$.
struct MultivariateCrtState {
    leading_monomial: Vec<u32>,
    modulus: Integer,
    residues: Vec<(Vec<u32>, Integer)>,
}

impl<C> SparsePoly<C> {
    fn zero(n_vars: usize) -> Self {
        Self {
            n_vars,
            terms: Vec::new(),
        }
    }

    fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    fn is_constant(&self) -> bool {
        self.terms.len() == 1 && self.terms[0].0.iter().all(|&e| e == 0)
    }

    fn leading_monomial(&self) -> Option<&[u32]> {
        self.terms.last().map(|(exp, _)| exp.as_slice())
    }

    fn deg_x0(&self) -> u32 {
        self.terms
            .last()
            .and_then(|(exp, _)| exp.first().copied())
            .unwrap_or(0)
    }

    fn deg_last(&self) -> u32 {
        if self.n_vars == 0 {
            return 0;
        }
        let last = self.n_vars - 1;
        self.terms
            .iter()
            .map(|(exp, _)| exp[last])
            .max()
            .unwrap_or(0)
    }

    fn total_degree(&self) -> u64 {
        self.terms
            .iter()
            .map(|(exp, _)| {
                exp.iter()
                    .fold(0_u64, |acc, &e| acc.saturating_add(u64::from(e)))
            })
            .max()
            .unwrap_or(0)
    }

    fn max_degrees(&self) -> Vec<u32> {
        let mut degs = vec![0_u32; self.n_vars];
        for (exp, _) in &self.terms {
            for (d, &e) in degs.iter_mut().zip(exp.iter()) {
                if e > *d {
                    *d = e;
                }
            }
        }
        degs
    }
}

impl<C: Clone> SparsePoly<C> {
    /// Groups a lex-sorted polynomial by `exp[0]` into `(e0, coeff_poly)`.
    fn split_x0(&self) -> Vec<(u32, Self)> {
        let m = self.n_vars;
        let mut groups = Vec::new();
        let mut idx = 0;
        while idx < self.terms.len() {
            let e0 = self.terms[idx].0[0];
            let mut group_terms = Vec::new();
            while idx < self.terms.len() && self.terms[idx].0[0] == e0 {
                group_terms.push((self.terms[idx].0[1..].to_vec(), self.terms[idx].1.clone()));
                idx += 1;
            }
            groups.push((
                e0,
                Self {
                    n_vars: m - 1,
                    terms: group_terms,
                },
            ));
        }
        groups
    }

    /// Leading coefficient in $x_0$ as an $(m - 1)$-variable polynomial.
    fn lc_x0(&self) -> Self {
        let m = self.n_vars;
        let Some((last_exp, _)) = self.terms.last() else {
            return Self::zero(m - 1);
        };
        let top_e0 = last_exp[0];
        let mut start = self.terms.len();
        while start > 0 && self.terms[start - 1].0[0] == top_e0 {
            start -= 1;
        }
        let terms = self.terms[start..]
            .iter()
            .map(|(exp, c)| (exp[1..].to_vec(), c.clone()))
            .collect();
        Self {
            n_vars: m - 1,
            terms,
        }
    }

    /// Embeds an $(m - 1)$-variable polynomial into $m$ variables by inserting
    /// exponent `0` at index `0` (when `front` is `true`) or at the end.
    fn embed_zero(&self, front: bool) -> Self {
        let terms = self
            .terms
            .iter()
            .map(|(exp, c)| {
                let mut full = Vec::with_capacity(self.n_vars + 1);
                if front {
                    full.push(0);
                    full.extend_from_slice(exp);
                } else {
                    full.extend_from_slice(exp);
                    full.push(0);
                }
                (full, c.clone())
            })
            .collect();
        Self {
            n_vars: self.n_vars + 1,
            terms,
        }
    }
}

/// Runs `f` inside a tracked [`Context::enter_frame`] / `leave_frame` pair.
pub(super) fn with_frame<T>(
    context: &mut Context,
    f: impl FnOnce(&mut Context) -> Result<T>,
) -> Result<T> {
    let frame = context.enter_frame()?;
    let result = f(context);
    context.leave_frame(frame);
    result
}

impl ZPoly {
    fn one(n_vars: usize) -> Self {
        Self {
            n_vars,
            terms: vec![(vec![0_u32; n_vars], Integer::from(1_i64))],
        }
    }

    fn leading_term(&self) -> Result<(&[u32], &Integer)> {
        match self.terms.last() {
            Some((exp, coeff)) => Ok((exp.as_slice(), coeff)),
            None => Err(internal(
                "zero integer multivariate polynomial has no leading term",
            )),
        }
    }
}

impl FpPoly {
    fn one(n_vars: usize) -> Self {
        Self {
            n_vars,
            terms: vec![(vec![0_u32; n_vars], 1)],
        }
    }
}

/// Computes the monic greatest common divisor of `left` and `right` in `ring`
/// ($\mathbb{Q}[x_1, \dots, x_n]$) under `ring.order()` using a deterministic
/// multimodular evaluation-and-interpolation algorithm.
///
/// Edge cases: $\gcd(0, 0) = 0$, $\gcd(f, 0) = \mathrm{monic}(f)$,
/// $\gcd(0, g) = \mathrm{monic}(g)$, and the GCD with any nonzero constant is
/// `1`. This algorithm never calls univariate or multivariate factorization.
///
/// # Errors
///
/// Returns `Fault(OutsideDomain)` when the exponent vector length of `left` or
/// `right` differs from `ring.variables().len()`; `ResourceLimit` when
/// `max_work`, `max_integer_bits`, `max_exponent`, `max_frames`, `max_nodes`,
/// or `max_storage_bytes` is exceeded (including exhausting
/// [`MULTIVARIATE_GCD_MAX_PRIMES`] or [`MULTIVARIATE_GCD_MAX_PRIME_MODULUS`]);
/// and `Cancelled` or `DeadlineExceeded` on request interruption.
pub fn multivariate_gcd(
    ring: &MultivariateRing<Rationals>,
    left: &MultivariatePolynomial<Rationals>,
    right: &MultivariatePolynomial<Rationals>,
    context: &mut Context,
) -> Result<MultivariatePolynomial<Rationals>> {
    multivariate_gcd_with_limits(
        ring,
        left,
        right,
        MULTIVARIATE_GCD_MAX_PRIMES,
        MULTIVARIATE_GCD_MAX_PRIME_MODULUS,
        context,
    )
}

/// Crate-internal entry point for [`multivariate_gcd`] with explicit prime and
/// modulus caps.
pub(crate) fn multivariate_gcd_with_limits(
    ring: &MultivariateRing<Rationals>,
    left: &MultivariatePolynomial<Rationals>,
    right: &MultivariatePolynomial<Rationals>,
    max_primes: u64,
    max_prime_modulus: u32,
    context: &mut Context,
) -> Result<MultivariatePolynomial<Rationals>> {
    validate_poly(ring, left, context)?;
    validate_poly(ring, right, context)?;

    #[cfg(test)]
    {
        super::multivariate_counters::record_multivariate_ring();
        super::multivariate_counters::record_monomial_order();
    }

    let mark = context.mark();
    let result = multivariate_gcd_inner(ring, left, right, max_primes, max_prime_modulus, context);
    if result.is_err() {
        context.restore(mark);
    }
    result
}

/// Inner implementation of [`multivariate_gcd`] after validation.
fn multivariate_gcd_inner(
    ring: &MultivariateRing<Rationals>,
    left: &MultivariatePolynomial<Rationals>,
    right: &MultivariatePolynomial<Rationals>,
    max_primes: u64,
    max_prime_modulus: u32,
    context: &mut Context,
) -> Result<MultivariatePolynomial<Rationals>> {
    if left.is_zero() && right.is_zero() {
        context.charge(1)?;
        return ring.zero(context);
    }
    if right.is_zero() {
        return monic(ring, left, context);
    }
    if left.is_zero() {
        return monic(ring, right, context);
    }

    let n_vars = ring.variables().len();
    if n_vars == 0 || left.total_degree() == Some(0) || right.total_degree() == Some(0) {
        context.charge(1)?;
        return ring.one(context);
    }

    let (common_monomial, left_max, right_max) =
        analyze_variable_degrees(n_vars, left, right, context)?;

    let mut active_vars = Vec::new();
    let mut only_left_vars = Vec::new();
    let mut only_right_vars = Vec::new();
    for v in 0..n_vars {
        let dl = left_max[v] - common_monomial[v];
        let dr = right_max[v] - common_monomial[v];
        match (dl > 0, dr > 0) {
            (true, true) => active_vars.push(v),
            (true, false) => only_left_vars.push(v),
            (false, true) => only_right_vars.push(v),
            (false, false) => {}
        }
    }

    if active_vars.is_empty() {
        return ring.from_terms(&[(&common_monomial, Rational::from(1_i64))], context);
    }

    let left_z = rational_poly_to_primitive_zpoly(left, &common_monomial, context)?;
    let right_z = rational_poly_to_primitive_zpoly(right, &common_monomial, context)?;

    let mut pieces = Vec::new();
    split_passive_variables(&left_z, &active_vars, &only_left_vars, &mut pieces, context)?;
    split_passive_variables(
        &right_z,
        &active_vars,
        &only_right_vars,
        &mut pieces,
        context,
    )?;

    if pieces.iter().any(SparsePoly::is_constant) {
        return ring.from_terms(&[(&common_monomial, Rational::from(1_i64))], context);
    }

    pieces.sort_by(|a, b| {
        a.total_degree()
            .cmp(&b.total_degree())
            .then_with(|| a.terms.len().cmp(&b.terms.len()))
            .then_with(|| a.terms.cmp(&b.terms))
    });

    let active_gcd = if active_vars.len() == 1 {
        fold_univariate_zpolys(&pieces, max_primes, context)?
    } else {
        let Some(first) = pieces.first() else {
            return Err(internal(
                "empty multivariate piece list in multivariate_gcd",
            ));
        };
        let mut acc = first.clone();
        for piece in pieces.iter().skip(1) {
            if acc.is_constant() {
                acc = ZPoly::one(acc.n_vars);
                break;
            }
            acc = zpoly_gcd(&acc, piece, max_primes, max_prime_modulus, context)?;
        }
        acc
    };

    zpoly_to_multivariate_monic(ring, &active_gcd, &active_vars, &common_monomial, context)
}

/// Computes per-variable `(min, max)` exponents of `poly`.
fn variable_min_max(
    n_vars: usize,
    poly: &MultivariatePolynomial<Rationals>,
    context: &mut Context,
) -> Result<(Vec<u32>, Vec<u32>)> {
    let mut min_e = vec![u32::MAX; n_vars];
    let mut max_e = vec![0_u32; n_vars];
    for exp in poly.monomials() {
        context.charge(1)?;
        for v in 0..n_vars {
            min_e[v] = min_e[v].min(exp[v]);
            max_e[v] = max_e[v].max(exp[v]);
        }
    }
    Ok((min_e, max_e))
}

/// Computes `common[v] = min(min_v(left), min_v(right))` and per-variable
/// maximum exponents of `left` and `right`.
fn analyze_variable_degrees(
    n_vars: usize,
    left: &MultivariatePolynomial<Rationals>,
    right: &MultivariatePolynomial<Rationals>,
    context: &mut Context,
) -> Result<(Vec<u32>, Vec<u32>, Vec<u32>)> {
    let (left_min, left_max) = variable_min_max(n_vars, left, context)?;
    let (right_min, right_max) = variable_min_max(n_vars, right, context)?;
    let common = (0..n_vars).map(|v| left_min[v].min(right_min[v])).collect();
    Ok((common, left_max, right_max))
}

/// Clears rational denominators of `poly`, shifts exponents down by `shift`,
/// sorts in strictly increasing lex order, and normalizes to a primitive
/// integer polynomial with positive lex leading coefficient.
fn rational_poly_to_primitive_zpoly(
    poly: &MultivariatePolynomial<Rationals>,
    shift: &[u32],
    context: &mut Context,
) -> Result<ZPoly> {
    let coeffs = poly.coefficients();
    let monos = poly.monomials();
    if coeffs.is_empty() {
        return Err(internal(
            "primitive extraction on zero multivariate polynomial",
        ));
    }
    let n_vars = shift.len();

    let mut raw = clear_denominators_to_z(coeffs, context)?;
    let mut shifted = Vec::with_capacity(raw.len());
    for (idx, int_coeff) in raw.drain(..).enumerate() {
        let mut exp = Vec::with_capacity(n_vars);
        for v in 0..n_vars {
            match monos[idx][v].checked_sub(shift[v]) {
                Some(e) => exp.push(e),
                None => return Err(internal("monomial shift exceeded term exponent")),
            }
        }
        shifted.push((exp, int_coeff));
    }

    shifted.sort_by(|a, b| a.0.cmp(&b.0));
    zpoly_primitive(n_vars, shifted, context)
}

/// Clears denominators of a nonempty slice of rationals via LCM and exact
/// division.
fn clear_denominators_to_z(coeffs: &[Rational], context: &mut Context) -> Result<Vec<Integer>> {
    let mut lcm_den = coeffs[0].denominator().clone();
    for coeff in coeffs.iter().skip(1) {
        context.charge(1)?;
        lcm_den = number::lcm(&lcm_den, coeff.denominator(), context)?;
    }

    let mut out = Vec::with_capacity(coeffs.len());
    for coeff in coeffs {
        context.charge(1)?;
        let RingQuotient::Quotient(mult) =
            Integers.exact_divide(&lcm_den, coeff.denominator(), context)?
        else {
            return Err(internal("rational denominator does not divide lcm"));
        };
        out.push(coeff.numerator().multiply(&mult, context)?);
    }
    Ok(out)
}

/// Splits `poly` by the exponent tuples of `passive_vars`, projecting each
/// slice onto `active_vars` as a primitive `ZPoly`.
fn split_passive_variables(
    poly: &ZPoly,
    active_vars: &[usize],
    passive_vars: &[usize],
    out: &mut Vec<ZPoly>,
    context: &mut Context,
) -> Result<()> {
    let m = active_vars.len();
    if passive_vars.is_empty() {
        let mut projected = Vec::with_capacity(poly.terms.len());
        for (exp, coeff) in &poly.terms {
            context.charge(1)?;
            let active_exp: Vec<u32> = active_vars.iter().map(|&v| exp[v]).collect();
            projected.push((active_exp, coeff.clone()));
        }
        projected.sort_by(|a, b| a.0.cmp(&b.0));
        out.push(zpoly_primitive(m, projected, context)?);
        return Ok(());
    }

    let mut groups: BTreeMap<Vec<u32>, Vec<(Vec<u32>, Integer)>> = BTreeMap::new();
    for (exp, coeff) in &poly.terms {
        context.charge(1)?;
        let passive_key: Vec<u32> = passive_vars.iter().map(|&v| exp[v]).collect();
        let active_exp: Vec<u32> = active_vars.iter().map(|&v| exp[v]).collect();
        groups
            .entry(passive_key)
            .or_default()
            .push((active_exp, coeff.clone()));
    }

    for (_, mut terms) in groups {
        terms.sort_by(|a, b| a.0.cmp(&b.0));
        out.push(zpoly_primitive(m, terms, context)?);
    }
    Ok(())
}

/// Builds a univariate `Polynomial<K>` from strictly increasing `(degree, coeff)`
/// terms via sparse Horner evaluation.
pub(super) fn build_univariate_poly<K: CoefficientRing<Undecided = Infallible>>(
    ring: &PolynomialRing<K>,
    terms: &[(u64, K::Element)],
    context: &mut Context,
) -> Result<Polynomial<K>> {
    if terms.is_empty() {
        return ring.zero(context);
    }
    let last_idx = terms.len() - 1;
    let (top_deg, ref top_coeff) = terms[last_idx];
    let mut acc = ring.constant(top_coeff, context)?;
    if terms.len() == 1 {
        if top_deg == 0 {
            return Ok(acc);
        }
        let x = ring.generator(context)?;
        let x_pow = if top_deg == 1 {
            x
        } else {
            ring.power(&x, top_deg, context)?
        };
        return ring.multiply(&acc, &x_pow, context);
    }

    let x = ring.generator(context)?;
    let mut prev_deg = top_deg;
    let mut idx = last_idx;
    while idx > 0 {
        idx -= 1;
        context.charge(1)?;
        let (deg, ref coeff) = terms[idx];
        let gap = prev_deg - deg;
        let x_gap = if gap == 1 {
            x.clone()
        } else {
            ring.power(&x, gap, context)?
        };
        acc = ring.multiply(&acc, &x_gap, context)?;
        let term = ring.constant(coeff, context)?;
        acc = ring.add(&acc, &term, context)?;
        prev_deg = deg;
    }

    if prev_deg > 0 {
        let x_gap = if prev_deg == 1 {
            x
        } else {
            ring.power(&x, prev_deg, context)?
        };
        acc = ring.multiply(&acc, &x_gap, context)?;
    }
    Ok(acc)
}

/// Foundation wrapper forwarding univariate multimodular GCD calls to
/// [`DirectFoundations`] while accurately recording foundation counters under
/// test builds.
struct TrackedUnivariateFoundations;

impl GcdFoundations for TrackedUnivariateFoundations {
    fn exact_divide_integer(
        &self,
        ring: &Integers,
        a: &Integer,
        b: &Integer,
        context: &mut Context,
    ) -> Result<RingQuotient<Integer>> {
        DirectFoundations.exact_divide_integer(ring, a, b, context)
    }

    fn crt(&self, congruences: &[Congruence], context: &mut Context) -> Result<CrtResult> {
        #[cfg(test)]
        let () = super::multivariate_counters::record_crt();
        DirectFoundations.crt(congruences, context)
    }

    fn map_rational_poly(
        &self,
        ring: &PolynomialRing<PrimeField>,
        map: &RationalReduction,
        poly: &Polynomial<Rationals>,
        context: &mut Context,
    ) -> Result<MapResult<Polynomial<PrimeField>>> {
        #[cfg(test)]
        let () = super::multivariate_counters::record_prime_field();
        DirectFoundations.map_rational_poly(ring, map, poly, context)
    }

    fn prime_field_gcd(
        &self,
        ring: &PolynomialRing<PrimeField>,
        left: &Polynomial<PrimeField>,
        right: &Polynomial<PrimeField>,
        context: &mut Context,
    ) -> Result<Polynomial<PrimeField>> {
        DirectFoundations.prime_field_gcd(ring, left, right, context)
    }
}

/// Folds 1-variable primitive `ZPoly`s using univariate multimodular GCD with
/// `max_primes` forwarded.
fn fold_univariate_zpolys(
    pieces: &[ZPoly],
    max_primes: u64,
    context: &mut Context,
) -> Result<ZPoly> {
    let Some(first) = pieces.first() else {
        return Err(internal("empty univariate piece list in multivariate_gcd"));
    };
    if pieces.len() == 1 {
        return Ok(first.clone());
    }

    let uni_ring = PolynomialRing::new(Rationals, "x", context)?;
    let mut acc = zpoly_to_univariate(&uni_ring, first, context)?;
    for piece in pieces.iter().skip(1) {
        if acc.degree() == Some(0) {
            return Ok(ZPoly::one(1));
        }
        let next = zpoly_to_univariate(&uni_ring, piece, context)?;
        acc = multimodular_gcd_with_limit_and_foundations(
            &uni_ring,
            &acc,
            &next,
            max_primes,
            &TrackedUnivariateFoundations,
            context,
        )?;
    }

    univariate_to_primitive_zpoly(&acc, context)
}

/// Converts a 1-variable `ZPoly` to `Polynomial<Rationals>`.
fn zpoly_to_univariate(
    uni_ring: &PolynomialRing<Rationals>,
    poly: &ZPoly,
    context: &mut Context,
) -> Result<Polynomial<Rationals>> {
    let mut terms = Vec::with_capacity(poly.terms.len());
    for (exp, coeff) in &poly.terms {
        terms.push((u64::from(exp[0]), Rationals.from_integer(coeff, context)?));
    }
    build_univariate_poly(uni_ring, &terms, context)
}

/// Converts a nonzero `Polynomial<Rationals>` to a 1-variable primitive `ZPoly`.
fn univariate_to_primitive_zpoly(
    poly: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<ZPoly> {
    let coeffs = poly.coefficients();
    let degs = poly.degrees();
    if coeffs.is_empty() {
        return Err(internal("univariate GCD of nonzero polynomials is zero"));
    }

    let cleared = clear_denominators_to_z(coeffs, context)?;
    let mut terms = Vec::with_capacity(cleared.len());
    for (idx, int_coeff) in cleared.into_iter().enumerate() {
        let Ok(deg_u32) = u32::try_from(degs[idx]) else {
            return Err(internal("univariate GCD degree exceeded u32"));
        };
        terms.push((vec![deg_u32], int_coeff));
    }

    zpoly_primitive(1, terms, context)
}

/// Lifts a primitive `ZPoly` in `active_vars` back into `ring`, multiplying by
/// `common_monomial` and normalizing to monic form under `ring.order()`.
fn zpoly_to_multivariate_monic(
    ring: &MultivariateRing<Rationals>,
    zpoly: &ZPoly,
    active_vars: &[usize],
    common_monomial: &[u32],
    context: &mut Context,
) -> Result<MultivariatePolynomial<Rationals>> {
    let mut owned_exps = Vec::with_capacity(zpoly.terms.len());
    let mut rationals = Vec::with_capacity(zpoly.terms.len());

    for (exp, coeff) in &zpoly.terms {
        context.charge(1)?;
        let mut full_exp = common_monomial.to_vec();
        for (pos, &v) in active_vars.iter().enumerate() {
            full_exp[v] = match full_exp[v].checked_add(exp[pos]) {
                Some(sum) => sum,
                None => return Err(internal("reconstructed exponent overflowed u32")),
            };
        }
        owned_exps.push(full_exp);
        rationals.push(Rationals.from_integer(coeff, context)?);
    }

    let term_refs: Vec<(&[u32], Rational)> = owned_exps
        .iter()
        .zip(rationals)
        .map(|(e, r)| (e.as_slice(), r))
        .collect();
    let poly = ring.from_terms(&term_refs, context)?;
    monic(ring, &poly, context)
}

// ---------------------------------------------------------------------------
// Primitive Z[x_0, ..., x_{m-1}] multivariate GCD (Brown's multimodular)

/// Normalizes nonzero lex-sorted integer terms to a primitive `ZPoly` with
/// positive lex leading coefficient.
fn zpoly_primitive(
    n_vars: usize,
    terms: Vec<(Vec<u32>, Integer)>,
    context: &mut Context,
) -> Result<ZPoly> {
    if terms.is_empty() {
        return Err(internal(
            "primitive normalization on zero integer polynomial",
        ));
    }
    let one = Integer::from(1_i64);
    let mut content = terms[0].1.absolute(context)?;
    for (_, coeff) in terms.iter().skip(1) {
        context.charge(1)?;
        if content == one {
            break;
        }
        content = number::gcd(&content, coeff, context)?;
    }

    let leading_is_neg = match terms.last() {
        Some((_, lc)) => lc.is_negative(),
        None => return Err(internal("missing leading term in zpoly_primitive")),
    };
    let divisor = if leading_is_neg {
        content.negate(context)?
    } else {
        content
    };
    if divisor == one {
        return Ok(ZPoly { n_vars, terms });
    }

    let mut out = Vec::with_capacity(terms.len());
    for (exp, coeff) in terms {
        context.charge(1)?;
        let reduced = match Integers.exact_divide(&coeff, &divisor, context)? {
            RingQuotient::Quotient(q) => q,
            RingQuotient::Inexact => {
                return Err(internal(
                    "integer content did not divide polynomial coefficient",
                ));
            }
        };
        out.push((exp, reduced));
    }
    Ok(ZPoly { n_vars, terms: out })
}

/// Computes the primitive integer multivariate GCD of two nonzero primitive
/// `ZPoly`s in `m` variables.
fn zpoly_gcd(
    left: &ZPoly,
    right: &ZPoly,
    max_primes: u64,
    max_prime_modulus: u32,
    context: &mut Context,
) -> Result<ZPoly> {
    with_frame(context, |ctx| {
        let m = left.n_vars;
        if m == 0 || left.is_constant() || right.is_constant() {
            return Ok(ZPoly::one(m));
        }
        if m == 1 {
            return fold_univariate_zpolys(&[left.clone(), right.clone()], max_primes, ctx);
        }

        let (cont_a, a_bar) = zpoly_content_and_pp_x0(left, max_primes, max_prime_modulus, ctx)?;
        let (cont_b, b_bar) = zpoly_content_and_pp_x0(right, max_primes, max_prime_modulus, ctx)?;
        let cont_g = if cont_a.is_constant() || cont_b.is_constant() {
            ZPoly::one(m - 1)
        } else {
            zpoly_gcd(&cont_a, &cont_b, max_primes, max_prime_modulus, ctx)?
        };

        if a_bar.deg_x0() == 0 || b_bar.deg_x0() == 0 {
            return Ok(cont_g.embed_zero(true));
        }

        let g_bar = zpoly_gcd_primitive_x0(&a_bar, &b_bar, max_primes, max_prime_modulus, ctx)?;
        if cont_g.is_constant() {
            Ok(g_bar)
        } else {
            sparse_multiply(&ZDomain, &cont_g.embed_zero(true), &g_bar, ctx)
        }
    })
}

/// Splits `poly` into `(cont_{x_0}(poly), pp_{x_0}(poly))`.
fn zpoly_content_and_pp_x0(
    poly: &ZPoly,
    max_primes: u64,
    max_prime_modulus: u32,
    context: &mut Context,
) -> Result<(ZPoly, ZPoly)> {
    let m = poly.n_vars;
    let groups = poly.split_x0();
    if groups.iter().any(|(_, g)| g.is_constant()) {
        return Ok((ZPoly::one(m - 1), poly.clone()));
    }

    let mut prim_groups = Vec::with_capacity(groups.len());
    for (_, coeff_poly) in &groups {
        prim_groups.push(zpoly_primitive(m - 1, coeff_poly.terms.clone(), context)?);
    }
    prim_groups.sort_by(|a, b| {
        a.total_degree()
            .cmp(&b.total_degree())
            .then_with(|| a.terms.len().cmp(&b.terms.len()))
    });

    let Some(first_group) = prim_groups.first() else {
        return Err(internal(
            "nonzero polynomial has empty x_0 coefficient groups",
        ));
    };
    let mut cont = first_group.clone();
    for group in prim_groups.iter().skip(1) {
        if cont.is_constant() {
            return Ok((ZPoly::one(m - 1), poly.clone()));
        }
        cont = zpoly_gcd(&cont, group, max_primes, max_prime_modulus, context)?;
    }
    if cont.is_constant() {
        return Ok((ZPoly::one(m - 1), poly.clone()));
    }

    let mut pp_terms = Vec::with_capacity(poly.terms.len());
    for (e0, coeff_poly) in groups {
        let Some(quot) = sparse_exact_divide(&ZDomain, &coeff_poly, &cont, context)? else {
            return Err(internal("content in x_0 did not divide coefficient group"));
        };
        for (tail_exp, coeff) in quot.terms {
            let mut full_exp = Vec::with_capacity(m);
            full_exp.push(e0);
            full_exp.extend_from_slice(&tail_exp);
            pp_terms.push((full_exp, coeff));
        }
    }
    Ok((cont, zpoly_primitive(m, pp_terms, context)?))
}

/// Multimodular CRT loop for two nonzero `ZPoly`s primitive in $x_0$ over
/// $m \ge 2$ variables.
fn zpoly_gcd_primitive_x0(
    a_bar: &ZPoly,
    b_bar: &ZPoly,
    max_primes: u64,
    max_prime_modulus: u32,
    context: &mut Context,
) -> Result<ZPoly> {
    let m = a_bar.n_vars;
    let (a_lm, a_lc) = a_bar.leading_term()?;
    let (b_lm, b_lc) = b_bar.leading_term()?;
    let leading_gcd = number::gcd(a_lc, b_lc, context)?;

    let mut primes = AscendingPrimes::new();
    let mut primes_tried: u64 = 0;
    let mut crt_state: Option<MultivariateCrtState> = None;

    loop {
        primes_tried = primes_tried.saturating_add(1);
        if primes_tried > max_primes {
            return Err(Error::resource_limit(
                LimitExceeded::new(
                    LimitId::Field(LimitField::Work),
                    None,
                    max_primes,
                    LimitAmount::Required(primes_tried),
                ),
                None,
            ));
        }

        let Some(prime) = primes.next_prime() else {
            return Err(internal("exhausted 32-bit prime sequence"));
        };
        if prime > max_prime_modulus {
            return Err(Error::resource_limit(
                LimitExceeded::new(
                    LimitId::Field(LimitField::Work),
                    None,
                    u64::from(max_prime_modulus),
                    LimitAmount::Required(u64::from(prime)),
                ),
                None,
            ));
        }
        context.charge(1)?;

        let prime_int = Integer::from(u64::from(prime));
        if matches!(
            Integers.exact_divide(a_lc, &prime_int, context)?,
            RingQuotient::Quotient(_)
        ) || matches!(
            Integers.exact_divide(b_lc, &prime_int, context)?,
            RingQuotient::Quotient(_)
        ) {
            continue;
        }

        #[cfg(test)]
        let () = super::multivariate_counters::record_prime_field();
        let field = PrimeField::new(prime, context)?;
        let fp_ring = PolynomialRing::new(field, "x", context)?;

        let a_p = fp_reduce_zpoly(a_bar, field, context)?;
        let b_p = fp_reduce_zpoly(b_bar, field, context)?;
        if a_p.leading_monomial() != Some(a_lm) || b_p.leading_monomial() != Some(b_lm) {
            continue;
        }

        let Some(g_p) = pgcd_mod_p(&a_p, &b_p, field, &fp_ring, context)? else {
            continue;
        };
        let Some(gp_lm) = g_p.leading_monomial().map(<[u32]>::to_vec) else {
            return Err(internal(
                "prime-field multivariate GCD of nonzero inputs is zero",
            ));
        };
        if gp_lm.iter().all(|&e| e == 0) {
            return Ok(ZPoly::one(m));
        }

        if let Some(state) = &crt_state
            && gp_lm > state.leading_monomial
        {
            continue;
        }

        let scaled_gp = fp_scale_by_integer(&g_p, &leading_gcd, field, context)?;
        let next_state = update_multivariate_crt(crt_state, gp_lm, &prime_int, scaled_gp, context)?;

        let candidate = lift_symmetric_primitive_zpoly(m, &next_state, context)?;
        if sparse_exact_divide(&ZDomain, a_bar, &candidate, context)?.is_some()
            && sparse_exact_divide(&ZDomain, b_bar, &candidate, context)?.is_some()
        {
            return Ok(candidate);
        }

        crt_state = Some(next_state);
    }
}

/// Scales a monic $\mathbb{F}_p$ polynomial by `leading_gcd mod p` into
/// integer residues in $[1, p)$.
fn fp_scale_by_integer(
    g_p: &FpPoly,
    leading_gcd: &Integer,
    field: PrimeField,
    context: &mut Context,
) -> Result<Vec<(Vec<u32>, Integer)>> {
    let l_mod_p = field.from_integer(leading_gcd, context)?.value();
    let p = field.modulus();
    let mut scaled = Vec::with_capacity(g_p.terms.len());
    for (exp, coeff) in &g_p.terms {
        context.charge(1)?;
        let prod = fp_mul(*coeff, l_mod_p, p);
        if prod != 0 {
            scaled.push((exp.clone(), Integer::from(u64::from(prod))));
        }
    }
    Ok(scaled)
}

/// Updates or resets the multivariate CRT state through [`number::crt`].
fn update_multivariate_crt(
    current: Option<MultivariateCrtState>,
    gp_lm: Vec<u32>,
    prime_int: &Integer,
    scaled_gp: Vec<(Vec<u32>, Integer)>,
    context: &mut Context,
) -> Result<MultivariateCrtState> {
    let base_state = match current {
        Some(state) if gp_lm == state.leading_monomial => state,
        _ => MultivariateCrtState {
            leading_monomial: gp_lm,
            modulus: Integer::from(1_i64),
            residues: Vec::new(),
        },
    };

    let mut merged_residues =
        Vec::with_capacity(base_state.residues.len().saturating_add(scaled_gp.len()));
    let mut merged_modulus = base_state.modulus.multiply(prime_int, context)?;
    let zero = Integer::from(0_i64);
    let mut i = 0;
    let mut j = 0;

    while i < base_state.residues.len() || j < scaled_gp.len() {
        context.charge(1)?;
        let (exp, left_res, right_res) = match (base_state.residues.get(i), scaled_gp.get(j)) {
            (Some((le, lr)), Some((re, rr))) => match le.cmp(re) {
                Ordering::Less => {
                    i += 1;
                    (le, lr, &zero)
                }
                Ordering::Greater => {
                    j += 1;
                    (re, &zero, rr)
                }
                Ordering::Equal => {
                    i += 1;
                    j += 1;
                    (le, lr, rr)
                }
            },
            (Some((le, lr)), None) => {
                i += 1;
                (le, lr, &zero)
            }
            (None, Some((re, rr))) => {
                j += 1;
                (re, &zero, rr)
            }
            (None, None) => return Err(internal("multivariate CRT merge cursor out of bounds")),
        };

        let c_prev = Congruence::new(left_res, &base_state.modulus, context)?;
        let c_next = Congruence::new(right_res, prime_int, context)?;
        #[cfg(test)]
        let () = super::multivariate_counters::record_crt();
        match number::crt(&[c_prev, c_next], context)? {
            CrtResult::Solution(sol) => {
                merged_modulus = sol.modulus().clone();
                if !sol.residue().is_zero() {
                    merged_residues.push((exp.clone(), sol.residue().clone()));
                }
            }
            CrtResult::Inconsistent => {
                return Err(internal("CRT returned inconsistent for coprime moduli"));
            }
        }
    }

    Ok(MultivariateCrtState {
        leading_monomial: base_state.leading_monomial,
        modulus: merged_modulus,
        residues: merged_residues,
    })
}

/// Symmetrically lifts CRT residues into $(-M/2, M/2]$ and extracts the
/// primitive `ZPoly` with positive lex leading coefficient.
fn lift_symmetric_primitive_zpoly(
    n_vars: usize,
    state: &MultivariateCrtState,
    context: &mut Context,
) -> Result<ZPoly> {
    let half_m = state
        .modulus
        .divide_with_remainder(&Integer::from(2_i64), context)?
        .quotient()
        .clone();

    let mut lifted = Vec::with_capacity(state.residues.len());
    for (exp, residue) in &state.residues {
        context.charge(1)?;
        let sym = if residue > &half_m {
            residue.subtract(&state.modulus, context)?
        } else {
            residue.clone()
        };
        if !sym.is_zero() {
            lifted.push((exp.clone(), sym));
        }
    }
    zpoly_primitive(n_vars, lifted, context)
}

/// Coefficient domain operations shared by sparse multiplication and exact
/// division over $\mathbb{Z}$ and $\mathbb{F}_p$.
trait SparseDomain {
    type Coeff: Clone;

    fn is_zero(&self, c: &Self::Coeff) -> bool;
    fn add(&self, a: &Self::Coeff, b: &Self::Coeff, ctx: &mut Context) -> Result<Self::Coeff>;
    fn sub(&self, a: &Self::Coeff, b: &Self::Coeff, ctx: &mut Context) -> Result<Self::Coeff>;
    fn neg(&self, a: &Self::Coeff, ctx: &mut Context) -> Result<Self::Coeff>;
    fn mul(&self, a: &Self::Coeff, b: &Self::Coeff, ctx: &mut Context) -> Result<Self::Coeff>;
    fn exact_div(
        &self,
        a: &Self::Coeff,
        b: &Self::Coeff,
        ctx: &mut Context,
    ) -> Result<Option<Self::Coeff>>;
    fn check_exponent_width(&self) -> bool;
}

struct ZDomain;

impl SparseDomain for ZDomain {
    type Coeff = Integer;

    fn is_zero(&self, c: &Integer) -> bool {
        c.is_zero()
    }

    fn add(&self, a: &Integer, b: &Integer, ctx: &mut Context) -> Result<Integer> {
        a.add(b, ctx)
    }

    fn sub(&self, a: &Integer, b: &Integer, ctx: &mut Context) -> Result<Integer> {
        a.subtract(b, ctx)
    }

    fn neg(&self, a: &Integer, ctx: &mut Context) -> Result<Integer> {
        a.negate(ctx)
    }

    fn mul(&self, a: &Integer, b: &Integer, ctx: &mut Context) -> Result<Integer> {
        a.multiply(b, ctx)
    }

    fn exact_div(&self, a: &Integer, b: &Integer, ctx: &mut Context) -> Result<Option<Integer>> {
        match Integers.exact_divide(a, b, ctx)? {
            RingQuotient::Quotient(q) => Ok(Some(q)),
            RingQuotient::Inexact => Ok(None),
        }
    }

    fn check_exponent_width(&self) -> bool {
        true
    }
}

struct FpDomain(u32);

impl SparseDomain for FpDomain {
    type Coeff = u32;

    fn is_zero(&self, c: &u32) -> bool {
        *c == 0
    }

    fn add(&self, a: &u32, b: &u32, _ctx: &mut Context) -> Result<u32> {
        Ok(fp_add(*a, *b, self.0))
    }

    fn sub(&self, a: &u32, b: &u32, _ctx: &mut Context) -> Result<u32> {
        Ok(fp_sub(*a, *b, self.0))
    }

    fn neg(&self, a: &u32, _ctx: &mut Context) -> Result<u32> {
        Ok(fp_neg(*a, self.0))
    }

    fn mul(&self, a: &u32, b: &u32, _ctx: &mut Context) -> Result<u32> {
        Ok(fp_mul(*a, *b, self.0))
    }

    fn exact_div(&self, a: &u32, b: &u32, _ctx: &mut Context) -> Result<Option<u32>> {
        Ok(Some(fp_mul(*a, fp_inv(*b, self.0), self.0)))
    }

    fn check_exponent_width(&self) -> bool {
        false
    }
}

/// Exact lex-order multivariate division over `domain`.
fn sparse_exact_divide<D: SparseDomain>(
    domain: &D,
    dividend: &SparsePoly<D::Coeff>,
    divisor: &SparsePoly<D::Coeff>,
    context: &mut Context,
) -> Result<Option<SparsePoly<D::Coeff>>> {
    if divisor.is_zero() {
        return Err(internal("exact division by zero multivariate polynomial"));
    }
    if dividend.is_zero() {
        return Ok(Some(SparsePoly::zero(dividend.n_vars)));
    }
    if divisor.is_constant() {
        let d_const = &divisor.terms[0].1;
        let mut terms = Vec::with_capacity(dividend.terms.len());
        for (exp, c) in &dividend.terms {
            context.charge(1)?;
            let Some(q) = domain.exact_div(c, d_const, context)? else {
                return Ok(None);
            };
            terms.push((exp.clone(), q));
        }
        return Ok(Some(SparsePoly {
            n_vars: dividend.n_vars,
            terms,
        }));
    }

    let n_vars = dividend.n_vars;
    let div_max = dividend.max_degrees();
    let d_max = divisor.max_degrees();
    let mut q_max = vec![0_u32; n_vars];
    for v in 0..n_vars {
        let Some(diff) = div_max[v].checked_sub(d_max[v]) else {
            return Ok(None);
        };
        q_max[v] = diff;
    }
    let Some(q_total_max) = dividend.total_degree().checked_sub(divisor.total_degree()) else {
        return Ok(None);
    };

    let Some((d_lt_exp, d_lt_coeff)) = divisor.terms.last() else {
        return Err(internal("nonzero sparse polynomial has no leading term"));
    };
    let mut rem: BTreeMap<Vec<u32>, D::Coeff> = dividend.terms.iter().cloned().collect();
    let mut quotient_desc = Vec::new();
    let d_tail = &divisor.terms[..divisor.terms.len() - 1];

    while let Some((rem_lt_exp, rem_lt_coeff)) = rem.pop_last() {
        context.charge(1)?;
        if !monomial_divides(d_lt_exp, &rem_lt_exp) {
            return Ok(None);
        }
        let Some(q_coeff) = domain.exact_div(&rem_lt_coeff, d_lt_coeff, context)? else {
            return Ok(None);
        };
        let mut q_exp = Vec::with_capacity(n_vars);
        let mut q_total = 0_u64;
        for v in 0..n_vars {
            let diff = rem_lt_exp[v] - d_lt_exp[v];
            if diff > q_max[v] {
                return Ok(None);
            }
            q_exp.push(diff);
            q_total = q_total.saturating_add(u64::from(diff));
        }
        if q_total > q_total_max {
            return Ok(None);
        }

        for (d_exp, d_coeff) in d_tail {
            context.charge(1)?;
            let mut target_exp = Vec::with_capacity(n_vars);
            for v in 0..n_vars {
                match q_exp[v].checked_add(d_exp[v]) {
                    Some(sum) => target_exp.push(sum),
                    None => return Err(internal("exponent overflow in sparse_exact_divide")),
                }
            }
            let prod = domain.mul(&q_coeff, d_coeff, context)?;
            if let Some(existing) = rem.remove(&target_exp) {
                let updated = domain.sub(&existing, &prod, context)?;
                if !domain.is_zero(&updated) {
                    rem.insert(target_exp, updated);
                }
            } else {
                rem.insert(target_exp, domain.neg(&prod, context)?);
            }
        }
        quotient_desc.push((q_exp, q_coeff));
    }

    quotient_desc.reverse();
    Ok(Some(SparsePoly {
        n_vars,
        terms: quotient_desc,
    }))
}

/// Multiplies two `SparsePoly`s over `domain`.
fn sparse_multiply<D: SparseDomain>(
    domain: &D,
    a: &SparsePoly<D::Coeff>,
    b: &SparsePoly<D::Coeff>,
    context: &mut Context,
) -> Result<SparsePoly<D::Coeff>> {
    let n_vars = a.n_vars;
    if a.is_zero() || b.is_zero() {
        return Ok(SparsePoly::zero(n_vars));
    }

    let mut acc: BTreeMap<Vec<u32>, D::Coeff> = BTreeMap::new();
    for (ae, ac) in &a.terms {
        for (be, bc) in &b.terms {
            context.charge(1)?;
            let mut exp = Vec::with_capacity(n_vars);
            let mut total_deg = 0_u64;
            for v in 0..n_vars {
                let sum_u64 = u64::from(ae[v]) + u64::from(be[v]);
                let Ok(sum) = u32::try_from(sum_u64) else {
                    context.check_width_at(
                        LimitField::Exponent,
                        u64::from(u32::MAX),
                        Some(sum_u64),
                        None,
                    )?;
                    return Err(internal("exponent overflow in sparse_multiply"));
                };
                exp.push(sum);
                total_deg = total_deg.saturating_add(sum_u64);
            }
            if domain.check_exponent_width() {
                context.check_width_at(
                    LimitField::Exponent,
                    u64::from(u32::MAX),
                    Some(total_deg),
                    None,
                )?;
            }
            let prod = domain.mul(ac, bc, context)?;
            if let Some(existing) = acc.remove(&exp) {
                let sum = domain.add(&existing, &prod, context)?;
                if !domain.is_zero(&sum) {
                    acc.insert(exp, sum);
                }
            } else if !domain.is_zero(&prod) {
                acc.insert(exp, prod);
            }
        }
    }
    Ok(SparsePoly {
        n_vars,
        terms: acc.into_iter().collect(),
    })
}

// ---------------------------------------------------------------------------
// Prime-field F_p[x_0, ..., x_{m-1}] recursive evaluation & interpolation GCD

#[inline]
const fn fp_add(a: u32, b: u32, p: u32) -> u32 {
    ((a as u64 + b as u64) % (p as u64)) as u32
}

#[inline]
const fn fp_sub(a: u32, b: u32, p: u32) -> u32 {
    ((a as u64 + p as u64 - b as u64) % (p as u64)) as u32
}

#[inline]
const fn fp_mul(a: u32, b: u32, p: u32) -> u32 {
    ((a as u64 * b as u64) % (p as u64)) as u32
}

#[inline]
const fn fp_neg(a: u32, p: u32) -> u32 {
    if a == 0 { 0 } else { p - a }
}

const fn fp_pow(mut base: u32, mut exp: u32, p: u32) -> u32 {
    let mut acc = 1_u32;
    while exp > 0 {
        if exp & 1 != 0 {
            acc = fp_mul(acc, base, p);
        }
        exp >>= 1;
        if exp > 0 {
            base = fp_mul(base, base, p);
        }
    }
    acc
}

const fn fp_inv(a: u32, p: u32) -> u32 {
    fp_pow(a, p - 2, p)
}

/// Reduces a `ZPoly` modulo `field`.
fn fp_reduce_zpoly(poly: &ZPoly, field: PrimeField, context: &mut Context) -> Result<FpPoly> {
    let mut terms = Vec::with_capacity(poly.terms.len());
    for (exp, coeff) in &poly.terms {
        context.charge(1)?;
        let res = field.from_integer(coeff, context)?.value();
        if res != 0 {
            terms.push((exp.clone(), res));
        }
    }
    Ok(FpPoly {
        n_vars: poly.n_vars,
        terms,
    })
}

/// Normalizes a nonzero `FpPoly` to monic form under lex order.
fn fp_monic_lex(poly: &FpPoly, p: u32, context: &mut Context) -> Result<FpPoly> {
    let Some(&(_, lc)) = poly.terms.last() else {
        return Ok(poly.clone());
    };
    if lc == 1 {
        return Ok(poly.clone());
    }
    let inv = fp_inv(lc, p);
    let mut terms = Vec::with_capacity(poly.terms.len());
    for (exp, c) in &poly.terms {
        context.charge(1)?;
        terms.push((exp.clone(), fp_mul(*c, inv, p)));
    }
    Ok(FpPoly {
        n_vars: poly.n_vars,
        terms,
    })
}

/// Computes the monic lex-order GCD of `a` and `b` in
/// $\mathbb{F}_p[x_0, \dots, x_{m-1}]$, returning `Ok(None)` if `p` lacks
/// enough good evaluation points.
fn pgcd_mod_p(
    a: &FpPoly,
    b: &FpPoly,
    field: PrimeField,
    fp_ring: &PolynomialRing<PrimeField>,
    context: &mut Context,
) -> Result<Option<FpPoly>> {
    with_frame(context, |ctx| {
        let m = a.n_vars;
        let p = field.modulus();
        if a.is_zero() && b.is_zero() {
            return Ok(Some(FpPoly::zero(m)));
        }
        if b.is_zero() {
            return Ok(Some(fp_monic_lex(a, p, ctx)?));
        }
        if a.is_zero() {
            return Ok(Some(fp_monic_lex(b, p, ctx)?));
        }
        if m == 0 || a.is_constant() || b.is_constant() {
            return Ok(Some(FpPoly::one(m)));
        }
        if m == 1 {
            return Ok(Some(fp_univariate_gcd(a, b, field, fp_ring, ctx)?));
        }

        let Some((cont_a, a_prim)) = fp_content_and_pp_x0(a, field, fp_ring, ctx)? else {
            return Ok(None);
        };
        let Some((cont_b, b_prim)) = fp_content_and_pp_x0(b, field, fp_ring, ctx)? else {
            return Ok(None);
        };
        let cont_g = if cont_a.is_constant() || cont_b.is_constant() {
            FpPoly::one(m - 1)
        } else {
            match pgcd_mod_p(&cont_a, &cont_b, field, fp_ring, ctx)? {
                Some(g) => g,
                None => return Ok(None),
            }
        };

        if a_prim.deg_x0() == 0 || b_prim.deg_x0() == 0 {
            return Ok(Some(fp_monic_lex(&cont_g.embed_zero(true), p, ctx)?));
        }

        let Some(g_prim) = pgcd_mod_p_primitive(&a_prim, &b_prim, field, fp_ring, ctx)? else {
            return Ok(None);
        };
        if cont_g.is_constant() {
            Ok(Some(fp_monic_lex(&g_prim, p, ctx)?))
        } else {
            let prod = sparse_multiply(&FpDomain(p), &cont_g.embed_zero(true), &g_prim, ctx)?;
            Ok(Some(fp_monic_lex(&prod, p, ctx)?))
        }
    })
}

/// Computes the monic GCD of two nonzero primitive-in-$x_0$ polynomials in
/// $\mathbb{F}_p[x_0, \dots, x_{m-1}]$ ($m \ge 2$) by evaluating $x_{m-1}$ at
/// $a = 0, 1, \dots, p - 1$ and reconstructing via incremental Newton
/// interpolation with early termination and exact $\mathbb{F}_p$ trial
/// division.
fn pgcd_mod_p_primitive(
    a_p: &FpPoly,
    b_p: &FpPoly,
    field: PrimeField,
    fp_ring: &PolynomialRing<PrimeField>,
    context: &mut Context,
) -> Result<Option<FpPoly>> {
    let m = a_p.n_vars;
    let p = field.modulus();
    let deg_a_last = a_p.deg_last();
    let deg_b_last = b_p.deg_last();
    if deg_a_last == 0 && deg_b_last == 0 {
        let a_drop = fp_eval_last(a_p, 0, p, context)?;
        let b_drop = fp_eval_last(b_p, 0, p, context)?;
        let Some(g_drop) = pgcd_mod_p(&a_drop, &b_drop, field, fp_ring, context)? else {
            return Ok(None);
        };
        return Ok(Some(g_drop.embed_zero(false)));
    }

    let Some(gamma_p) = pgcd_mod_p(&a_p.lc_x0(), &b_p.lc_x0(), field, fp_ring, context)? else {
        return Ok(None);
    };
    let deg_a_x0 = a_p.deg_x0();
    let deg_b_x0 = b_p.deg_x0();
    let bound = deg_a_last
        .min(deg_b_last)
        .saturating_add(gamma_p.deg_last());
    let gamma_is_const = gamma_p.is_constant();

    let mut best_deg_x0: Option<u32> = None;
    let mut newton_poly = FpPoly::zero(m);
    let mut mod_poly: Vec<u32> = Vec::new();
    let mut n_points: u32 = 0;

    for a in 0..p {
        context.charge(1)?;
        let gamma_a = fp_eval_last(&gamma_p, a, p, context)?;
        if gamma_a.is_zero() {
            continue;
        }
        let a_eval = fp_eval_last(a_p, a, p, context)?;
        if a_eval.is_zero() || a_eval.deg_x0() < deg_a_x0 {
            continue;
        }
        let b_eval = fp_eval_last(b_p, a, p, context)?;
        if b_eval.is_zero() || b_eval.deg_x0() < deg_b_x0 {
            continue;
        }

        let Some(g_a) = pgcd_mod_p(&a_eval, &b_eval, field, fp_ring, context)? else {
            return Ok(None);
        };
        let d_a = g_a.deg_x0();
        if d_a == 0 {
            return Ok(Some(FpPoly::one(m)));
        }
        if let Some(best) = best_deg_x0
            && d_a > best
        {
            continue;
        }

        let Some(scale) = sparse_exact_divide(&FpDomain(p), &gamma_a, &g_a.lc_x0(), context)?
        else {
            continue;
        };
        let h_a = fp_mul_non_main(&g_a, &scale, p, context)?;

        let mut test_now = false;
        if best_deg_x0.is_none_or(|best| d_a < best) {
            best_deg_x0 = Some(d_a);
            newton_poly = h_a.embed_zero(false);
            mod_poly = vec![fp_neg(a, p), 1];
            n_points = 1;
            test_now = n_points > bound;
        } else {
            let current_val = fp_eval_last(&newton_poly, a, p, context)?;
            let diff = fp_merge_add(&h_a, &current_val, true, p, context)?;
            if diff.is_zero() {
                test_now = true;
            } else {
                let m_at_a = eval_univariate_fp(&mod_poly, a, p, context)?;
                if m_at_a == 0 {
                    return Err(internal(
                        "duplicate evaluation point in Newton interpolation",
                    ));
                }
                let inv_m = fp_inv(m_at_a, p);
                newton_poly = fp_add_scaled_univariate_last(
                    &newton_poly,
                    &diff,
                    inv_m,
                    &mod_poly,
                    p,
                    context,
                )?;
            }
            mod_poly = mul_univariate_linear_fp(&mod_poly, a, p, context)?;
            n_points = n_points.saturating_add(1);
            if n_points > bound {
                test_now = true;
            }
        }

        if test_now {
            let candidate = if gamma_is_const {
                fp_monic_lex(&newton_poly, p, context)?
            } else {
                let Some((_, pp)) = fp_content_and_pp_x0(&newton_poly, field, fp_ring, context)?
                else {
                    return Ok(None);
                };
                fp_monic_lex(&pp, p, context)?
            };
            if sparse_exact_divide(&FpDomain(p), a_p, &candidate, context)?.is_some()
                && sparse_exact_divide(&FpDomain(p), b_p, &candidate, context)?.is_some()
            {
                return Ok(Some(candidate));
            }
        }
    }

    Ok(None)
}

/// Base case ($m = 1$): computes the monic univariate GCD in
/// `PolynomialRing<PrimeField>`.
fn fp_univariate_gcd(
    a: &FpPoly,
    b: &FpPoly,
    field: PrimeField,
    fp_ring: &PolynomialRing<PrimeField>,
    context: &mut Context,
) -> Result<FpPoly> {
    let mut a_terms: Vec<(u64, PrimeResidue)> = Vec::with_capacity(a.terms.len());
    for (exp, c) in &a.terms {
        a_terms.push((
            u64::from(exp[0]),
            field.from_integer(&Integer::from(u64::from(*c)), context)?,
        ));
    }
    let mut b_terms: Vec<(u64, PrimeResidue)> = Vec::with_capacity(b.terms.len());
    for (exp, c) in &b.terms {
        b_terms.push((
            u64::from(exp[0]),
            field.from_integer(&Integer::from(u64::from(*c)), context)?,
        ));
    }

    let pa = build_univariate_poly(fp_ring, &a_terms, context)?;
    let pb = build_univariate_poly(fp_ring, &b_terms, context)?;
    let g = fp_ring.gcd(&pa, &pb, context)?;

    let mut terms = Vec::with_capacity(g.degrees().len());
    for (&deg, coeff) in g.degrees().iter().zip(g.coefficients().iter()) {
        let Ok(deg_u32) = u32::try_from(deg) else {
            return Err(internal("prime-field univariate GCD degree exceeded u32"));
        };
        terms.push((vec![deg_u32], coeff.value()));
    }
    Ok(FpPoly { n_vars: 1, terms })
}

/// Splits a nonzero `FpPoly` ($m \ge 2$) into `(cont_{x_0}(poly), pp_{x_0}(poly))`.
fn fp_content_and_pp_x0(
    poly: &FpPoly,
    field: PrimeField,
    fp_ring: &PolynomialRing<PrimeField>,
    context: &mut Context,
) -> Result<Option<(FpPoly, FpPoly)>> {
    let m = poly.n_vars;
    let p = field.modulus();
    let groups = poly.split_x0();
    if groups.iter().any(|(_, g)| g.is_constant()) {
        return Ok(Some((FpPoly::one(m - 1), poly.clone())));
    }

    let mut sorted_coeffs: Vec<&FpPoly> = groups.iter().map(|(_, g)| g).collect();
    sorted_coeffs.sort_by_key(|g| g.terms.len());

    let Some(first_coeff) = sorted_coeffs.first() else {
        return Err(internal("nonzero FpPoly has empty x_0 coefficient groups"));
    };
    let mut cont = fp_monic_lex(first_coeff, p, context)?;
    for coeff_poly in sorted_coeffs.iter().skip(1) {
        if cont.is_constant() {
            return Ok(Some((FpPoly::one(m - 1), poly.clone())));
        }
        let Some(next) = pgcd_mod_p(&cont, coeff_poly, field, fp_ring, context)? else {
            return Ok(None);
        };
        cont = next;
    }
    if cont.is_constant() {
        return Ok(Some((FpPoly::one(m - 1), poly.clone())));
    }

    let mut pp_terms = Vec::with_capacity(poly.terms.len());
    for (e0, coeff_poly) in groups {
        let Some(quot) = sparse_exact_divide(&FpDomain(p), &coeff_poly, &cont, context)? else {
            return Err(internal("prime-field x_0 content did not divide group"));
        };
        for (tail_exp, c) in quot.terms {
            let mut full_exp = Vec::with_capacity(m);
            full_exp.push(e0);
            full_exp.extend_from_slice(&tail_exp);
            pp_terms.push((full_exp, c));
        }
    }
    Ok(Some((
        cont,
        FpPoly {
            n_vars: m,
            terms: pp_terms,
        },
    )))
}

/// Evaluates the last variable $x_{m-1}$ of `poly` at `a` in a single linear
/// pass, preserving strictly increasing lex order in $m - 1$ variables.
fn fp_eval_last(poly: &FpPoly, a: u32, p: u32, context: &mut Context) -> Result<FpPoly> {
    let m = poly.n_vars;
    if m == 0 || poly.is_zero() {
        return Ok(FpPoly::zero(m.saturating_sub(1)));
    }
    let prefix_len = m - 1;
    let mut out_terms = Vec::new();
    let mut idx = 0;

    while idx < poly.terms.len() {
        let prefix = &poly.terms[idx].0[..prefix_len];
        let mut end = idx + 1;
        while end < poly.terms.len() && poly.terms[end].0[..prefix_len] == *prefix {
            end += 1;
        }
        context.charge((end - idx) as u64)?;

        let value = if a == 0 {
            if poly.terms[idx].0[prefix_len] == 0 {
                poly.terms[idx].1
            } else {
                0
            }
        } else {
            let mut acc = poly.terms[end - 1].1;
            let mut prev_e = poly.terms[end - 1].0[prefix_len];
            let mut k = end - 1;
            while k > idx {
                k -= 1;
                let e = poly.terms[k].0[prefix_len];
                let gap = prev_e - e;
                let factor = if gap == 1 { a } else { fp_pow(a, gap, p) };
                acc = fp_add(fp_mul(acc, factor, p), poly.terms[k].1, p);
                prev_e = e;
            }
            if prev_e > 0 {
                let factor = if prev_e == 1 { a } else { fp_pow(a, prev_e, p) };
                acc = fp_mul(acc, factor, p);
            }
            acc
        };

        if value != 0 {
            out_terms.push((prefix.to_vec(), value));
        }
        idx = end;
    }

    Ok(FpPoly {
        n_vars: prefix_len,
        terms: out_terms,
    })
}

/// Computes `a + b` (when `subtract == false`) or `a - b` (when `subtract == true`)
/// for two lex-sorted `FpPoly`s.
fn fp_merge_add(
    a: &FpPoly,
    b: &FpPoly,
    subtract: bool,
    p: u32,
    context: &mut Context,
) -> Result<FpPoly> {
    let mut out = Vec::with_capacity(a.terms.len().saturating_add(b.terms.len()));
    let mut i = 0;
    let mut j = 0;

    while i < a.terms.len() || j < b.terms.len() {
        context.charge(1)?;
        match (a.terms.get(i), b.terms.get(j)) {
            (Some((ae, ac)), Some((be, bc))) => match ae.cmp(be) {
                Ordering::Less => {
                    out.push((ae.clone(), *ac));
                    i += 1;
                }
                Ordering::Greater => {
                    out.push((be.clone(), if subtract { fp_neg(*bc, p) } else { *bc }));
                    j += 1;
                }
                Ordering::Equal => {
                    let combined = if subtract {
                        fp_sub(*ac, *bc, p)
                    } else {
                        fp_add(*ac, *bc, p)
                    };
                    if combined != 0 {
                        out.push((ae.clone(), combined));
                    }
                    i += 1;
                    j += 1;
                }
            },
            (Some((ae, ac)), None) => {
                out.push((ae.clone(), *ac));
                i += 1;
            }
            (None, Some((be, bc))) => {
                out.push((be.clone(), if subtract { fp_neg(*bc, p) } else { *bc }));
                j += 1;
            }
            (None, None) => break,
        }
    }

    Ok(FpPoly {
        n_vars: a.n_vars,
        terms: out,
    })
}

/// Computes `acc + (inv_m * diff(x_0..x_{m-2})) * mod_poly(x_{m-1})` in lex order.
fn fp_add_scaled_univariate_last(
    acc: &FpPoly,
    diff: &FpPoly,
    inv_m: u32,
    mod_poly: &[u32],
    p: u32,
    context: &mut Context,
) -> Result<FpPoly> {
    let m = acc.n_vars;
    context.charge(mod_poly.len() as u64)?;
    let mut nonzero_mod: Vec<(u32, u32)> = Vec::new();
    for (deg, &mc) in mod_poly.iter().enumerate() {
        if mc != 0 {
            let Ok(deg_u32) = u32::try_from(deg) else {
                return Err(internal("Newton interpolation degree exceeded u32"));
            };
            nonzero_mod.push((deg_u32, mc));
        }
    }
    let mut delta_terms = Vec::new();
    for (prefix, c) in &diff.terms {
        let scaled = fp_mul(*c, inv_m, p);
        for &(deg_u32, mc) in &nonzero_mod {
            context.charge(1)?;
            let coeff = fp_mul(scaled, mc, p);
            if coeff != 0 {
                let mut exp = Vec::with_capacity(m);
                exp.extend_from_slice(prefix);
                exp.push(deg_u32);
                delta_terms.push((exp, coeff));
            }
        }
    }
    let delta = FpPoly {
        n_vars: m,
        terms: delta_terms,
    };
    fp_merge_add(acc, &delta, false, p, context)
}

fn eval_univariate_fp(coeffs: &[u32], a: u32, p: u32, context: &mut Context) -> Result<u32> {
    context.charge(coeffs.len() as u64)?;
    Ok(coeffs
        .iter()
        .rev()
        .fold(0_u32, |acc, &c| fp_add(fp_mul(acc, a, p), c, p)))
}

fn mul_univariate_linear_fp(
    coeffs: &[u32],
    a: u32,
    p: u32,
    context: &mut Context,
) -> Result<Vec<u32>> {
    context.charge(coeffs.len() as u64)?;
    let neg_a = fp_neg(a, p);
    let mut out = vec![0_u32; coeffs.len() + 1];
    for (idx, &c) in coeffs.iter().enumerate() {
        out[idx] = fp_add(out[idx], fp_mul(c, neg_a, p), p);
        out[idx + 1] = fp_add(out[idx + 1], c, p);
    }
    Ok(out)
}

/// Multiplies `a(x_0, ..., x_{k-1})` by `scale(x_1, ..., x_{k-1})` over
/// $\mathbb{F}_p$.
fn fp_mul_non_main(a: &FpPoly, scale: &FpPoly, p: u32, context: &mut Context) -> Result<FpPoly> {
    if scale.is_constant() {
        let factor = scale.terms[0].1;
        if factor == 1 {
            return Ok(a.clone());
        }
        let mut terms = Vec::with_capacity(a.terms.len());
        for (exp, c) in &a.terms {
            context.charge(1)?;
            terms.push((exp.clone(), fp_mul(*c, factor, p)));
        }
        return Ok(FpPoly {
            n_vars: a.n_vars,
            terms,
        });
    }
    sparse_multiply(&FpDomain(p), a, &scale.embed_zero(true), context)
}
