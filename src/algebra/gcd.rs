//! Multimodular GCD of univariate polynomials over $\mathbb{Q}$.

use std::cmp::Ordering;

use crate::coefficient::{
    CoefficientRing, ExactDivision, Integers, MapResult, PrimeField, RationalReduction, Rationals,
    RingQuotient,
};
use crate::number::{self, Congruence, CrtResult, Integer, Rational};
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::{Context, Error, LimitAmount, LimitExceeded, LimitField, LimitId, Result};

use super::primes::AscendingPrimes;
use super::primitive::{
    check_polynomial, internal, make_primitive_terms, subtract_shifted_scaled,
    to_primitive_integer_poly,
};

/// Maximum number of primes tested by [`multimodular_gcd`] before failing
/// with `ResourceLimit(Work)`.
pub const MULTIMODULAR_GCD_MAX_PRIMES: u64 = 512;

/// Foundation operations called by [`multimodular_gcd`].
///
/// Instrumenting these four boundaries allows tests to verify that the
/// algorithm passes through exact integer division, Chinese remaindering,
/// rational-to-prime-field reduction, and prime-field polynomial GCD.
pub(crate) trait GcdFoundations {
    /// Exact division in $\mathbb{Z}$.
    fn exact_divide_integer(
        &self,
        ring: &Integers,
        a: &Integer,
        b: &Integer,
        context: &mut Context,
    ) -> Result<RingQuotient<Integer>>;

    /// Chinese remainder combination of congruences.
    fn crt(&self, congruences: &[Congruence], context: &mut Context) -> Result<CrtResult>;

    /// Partial reduction $\mathbb{Q}[x] \to \mathbb{F}_p[x]$.
    fn map_rational_poly(
        &self,
        ring: &PolynomialRing<PrimeField>,
        map: &RationalReduction,
        poly: &Polynomial<Rationals>,
        context: &mut Context,
    ) -> Result<MapResult<Polynomial<PrimeField>>>;

    /// Univariate GCD in $\mathbb{F}_p[x]$.
    fn prime_field_gcd(
        &self,
        ring: &PolynomialRing<PrimeField>,
        left: &Polynomial<PrimeField>,
        right: &Polynomial<PrimeField>,
        context: &mut Context,
    ) -> Result<Polynomial<PrimeField>>;
}

/// Production implementation delegating directly to the library foundations.
pub(crate) struct DirectFoundations;

impl GcdFoundations for DirectFoundations {
    fn exact_divide_integer(
        &self,
        ring: &Integers,
        a: &Integer,
        b: &Integer,
        context: &mut Context,
    ) -> Result<RingQuotient<Integer>> {
        ring.exact_divide(a, b, context)
    }

    fn crt(&self, congruences: &[Congruence], context: &mut Context) -> Result<CrtResult> {
        number::crt(congruences, context)
    }

    fn map_rational_poly(
        &self,
        ring: &PolynomialRing<PrimeField>,
        map: &RationalReduction,
        poly: &Polynomial<Rationals>,
        context: &mut Context,
    ) -> Result<MapResult<Polynomial<PrimeField>>> {
        ring.map(map, poly, context)
    }

    fn prime_field_gcd(
        &self,
        ring: &PolynomialRing<PrimeField>,
        left: &Polynomial<PrimeField>,
        right: &Polynomial<PrimeField>,
        context: &mut Context,
    ) -> Result<Polynomial<PrimeField>> {
        ring.gcd(left, right, context)
    }
}

/// Accumulated Chinese remainder state for the candidate GCD scaled by
/// $L = \gcd(\mathrm{lc}(f_{\mathbb{Z}}), \mathrm{lc}(g_{\mathbb{Z}}))$.
struct CrtState {
    degree: u64,
    modulus: Integer,
    /// Nonzero residues in $[1, \mathrm{modulus})$ in strictly increasing degree.
    residues: Vec<(u64, Integer)>,
}

/// Computes the monic greatest common divisor of `left` and `right` in `ring`
/// ($\mathbb{Q}[x]$) using a deterministic multimodular algorithm with CRT
/// combination, symmetric lifting, and exact integer trial division.
///
/// The prime sequence ascends deterministically from `2` and is bounded by
/// [`MULTIMODULAR_GCD_MAX_PRIMES`].
///
/// # Errors
///
/// Returns `ResourceLimit` with `LimitField::Work` if `max_work` is exhausted
/// or more than [`MULTIMODULAR_GCD_MAX_PRIMES`] primes are required;
/// `ResourceLimit` with `LimitField::IntegerBits`, `LimitField::Exponent`,
/// `LimitField::Nodes`, or `LimitField::StorageBytes` when intermediate or
/// result limits are exceeded; and `Cancelled` or `DeadlineExceeded` on
/// request interruption.
pub fn multimodular_gcd(
    ring: &PolynomialRing<Rationals>,
    left: &Polynomial<Rationals>,
    right: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<Polynomial<Rationals>> {
    multimodular_gcd_with_limit_and_foundations(
        ring,
        left,
        right,
        MULTIMODULAR_GCD_MAX_PRIMES,
        &DirectFoundations,
        context,
    )
}

/// Runs multimodular GCD with an explicit prime cap `max_primes` and
/// foundation hooks `foundations`.
pub(crate) fn multimodular_gcd_with_limit_and_foundations<F: GcdFoundations>(
    ring: &PolynomialRing<Rationals>,
    left: &Polynomial<Rationals>,
    right: &Polynomial<Rationals>,
    max_primes: u64,
    foundations: &F,
    context: &mut Context,
) -> Result<Polynomial<Rationals>> {
    check_polynomial(ring, left, context)?;
    check_polynomial(ring, right, context)?;

    if right.is_zero() {
        return ring.monic(left, context);
    }
    if left.is_zero() {
        return ring.monic(right, context);
    }
    if left.degree() == Some(0) || right.degree() == Some(0) {
        return ring.one(context);
    }

    let left_prim = to_primitive_integer_poly(
        left,
        |a, b, ctx| foundations.exact_divide_integer(&Integers, a, b, ctx),
        context,
    )?;
    let right_prim = to_primitive_integer_poly(
        right,
        |a, b, ctx| foundations.exact_divide_integer(&Integers, a, b, ctx),
        context,
    )?;

    let lc_left = leading_coeff(&left_prim.terms)?;
    let lc_right = leading_coeff(&right_prim.terms)?;
    let leading_gcd = number::gcd(lc_left, lc_right, context)?;

    let mut primes = AscendingPrimes::new();
    let mut primes_tried: u64 = 0;
    let mut crt_state: Option<CrtState> = None;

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

        let prime = match primes.next_prime() {
            Some(p) => p,
            None => return Err(internal("exhausted 32-bit prime sequence")),
        };
        context.charge(1)?;

        let prime_int = Integer::from(u64::from(prime));
        if matches!(
            foundations.exact_divide_integer(&Integers, &leading_gcd, &prime_int, context)?,
            RingQuotient::Quotient(_)
        ) {
            continue;
        }

        let field = PrimeField::new(prime, context)?;
        let reduction = RationalReduction::new(field);
        let fp_ring = PolynomialRing::new(field, ring.variable(), context)?;

        let left_p = match foundations.map_rational_poly(&fp_ring, &reduction, left, context)? {
            MapResult::Mapped(poly) => poly,
            MapResult::NotInDomain => continue,
        };
        let right_p = match foundations.map_rational_poly(&fp_ring, &reduction, right, context)? {
            MapResult::Mapped(poly) => poly,
            MapResult::NotInDomain => continue,
        };

        if left_p.degree() != left.degree() || right_p.degree() != right.degree() {
            continue;
        }

        let g_p = foundations.prime_field_gcd(&fp_ring, &left_p, &right_p, context)?;
        let gp_deg = match g_p.degree() {
            Some(d) => d,
            None => return Err(internal("prime-field GCD of nonzero polynomials is zero")),
        };
        if gp_deg == 0 {
            return ring.one(context);
        }

        if let Some(state) = &crt_state
            && gp_deg > state.degree
        {
            continue;
        }

        let scaled_gp = scale_mod_prime(field, &g_p, &leading_gcd, context)?;
        let next_state = update_crt_state(
            crt_state,
            gp_deg,
            &prime_int,
            scaled_gp,
            foundations,
            context,
        )?;

        let candidate_z = lift_symmetric_primitive(&next_state, foundations, context)?;
        let divides_left =
            exact_divide_int_poly(&left_prim.terms, &candidate_z, foundations, context)?;
        let divides_right = if divides_left {
            exact_divide_int_poly(&right_prim.terms, &candidate_z, foundations, context)?
        } else {
            false
        };

        if divides_left && divides_right {
            return build_monic_rational_poly(ring, &candidate_z, context);
        }

        crt_state = Some(next_state);
    }
}

/// Returns the leading coefficient of a nonempty sparse integer polynomial.
fn leading_coeff(terms: &[(u64, Integer)]) -> Result<&Integer> {
    match terms.last() {
        Some((_, coeff)) => Ok(coeff),
        None => Err(internal("integer polynomial has no leading term")),
    }
}

/// Scales the monic prime-field polynomial `g_p` by `leading_gcd mod p` and
/// returns its nonzero integer residues in `[1, p)` in strictly increasing
/// degree.
fn scale_mod_prime(
    field: PrimeField,
    g_p: &Polynomial<PrimeField>,
    leading_gcd: &Integer,
    context: &mut Context,
) -> Result<Vec<(u64, Integer)>> {
    let l_mod_p = field.from_integer(leading_gcd, context)?;
    let degrees = g_p.degrees();
    let coeffs = g_p.coefficients();
    let mut scaled = Vec::with_capacity(coeffs.len());
    let mut index = 0;
    while index < coeffs.len() {
        context.charge(1)?;
        let prod = field.multiply(&coeffs[index], &l_mod_p, context)?;
        if prod.value() != 0 {
            scaled.push((degrees[index], Integer::from(u64::from(prod.value()))));
        }
        index += 1;
    }
    Ok(scaled)
}

/// Initializes or updates the CRT state with a new modular image `scaled_gp`
/// modulo `prime_int` of degree `gp_deg`.
fn update_crt_state<F: GcdFoundations>(
    current: Option<CrtState>,
    gp_deg: u64,
    prime_int: &Integer,
    scaled_gp: Vec<(u64, Integer)>,
    foundations: &F,
    context: &mut Context,
) -> Result<CrtState> {
    match current {
        None => Ok(CrtState {
            degree: gp_deg,
            modulus: prime_int.clone(),
            residues: scaled_gp,
        }),
        Some(state) if gp_deg < state.degree => Ok(CrtState {
            degree: gp_deg,
            modulus: prime_int.clone(),
            residues: scaled_gp,
        }),
        Some(state) => merge_crt_state(state, prime_int, scaled_gp, foundations, context),
    }
}

/// Merges an existing [`CrtState`] with a same-degree image modulo `prime_int`.
fn merge_crt_state<F: GcdFoundations>(
    state: CrtState,
    prime_int: &Integer,
    scaled_gp: Vec<(u64, Integer)>,
    foundations: &F,
    context: &mut Context,
) -> Result<CrtState> {
    let mut merged_residues =
        Vec::with_capacity(state.residues.len().saturating_add(scaled_gp.len()));
    let mut merged_modulus = state.modulus.multiply(prime_int, context)?;
    let zero = Integer::from(0_i64);
    let mut left_idx = 0;
    let mut right_idx = 0;

    while left_idx < state.residues.len() || right_idx < scaled_gp.len() {
        context.charge(1)?;
        let (degree, left_res, right_res) =
            match (state.residues.get(left_idx), scaled_gp.get(right_idx)) {
                (Some((ld, lr)), Some((rd, rr))) => match ld.cmp(rd) {
                    Ordering::Less => {
                        left_idx += 1;
                        (*ld, lr, &zero)
                    }
                    Ordering::Greater => {
                        right_idx += 1;
                        (*rd, &zero, rr)
                    }
                    Ordering::Equal => {
                        left_idx += 1;
                        right_idx += 1;
                        (*ld, lr, rr)
                    }
                },
                (Some((ld, lr)), None) => {
                    left_idx += 1;
                    (*ld, lr, &zero)
                }
                (None, Some((rd, rr))) => {
                    right_idx += 1;
                    (*rd, &zero, rr)
                }
                (None, None) => return Err(internal("CRT merge cursor out of bounds")),
            };

        let c_prev = Congruence::new(left_res, &state.modulus, context)?;
        let c_next = Congruence::new(right_res, prime_int, context)?;
        match foundations.crt(&[c_prev, c_next], context)? {
            CrtResult::Solution(sol) => {
                merged_modulus = sol.modulus().clone();
                if !sol.residue().is_zero() {
                    merged_residues.push((degree, sol.residue().clone()));
                }
            }
            CrtResult::Inconsistent => {
                return Err(internal("CRT returned inconsistent for distinct primes"));
            }
        }
    }

    Ok(CrtState {
        degree: state.degree,
        modulus: merged_modulus,
        residues: merged_residues,
    })
}

/// Lifts the CRT residues into the symmetric range $(-M/2, M/2]$ and extracts
/// the primitive integer polynomial with positive leading coefficient.
fn lift_symmetric_primitive<F: GcdFoundations>(
    state: &CrtState,
    foundations: &F,
    context: &mut Context,
) -> Result<Vec<(u64, Integer)>> {
    let two = Integer::from(2_i64);
    let half_m = state
        .modulus
        .divide_with_remainder(&two, context)?
        .quotient()
        .clone();

    let mut lifted = Vec::with_capacity(state.residues.len());
    for &(degree, ref residue) in &state.residues {
        context.charge(1)?;
        let sym = if residue > &half_m {
            residue.subtract(&state.modulus, context)?
        } else {
            residue.clone()
        };
        if !sym.is_zero() {
            lifted.push((degree, sym));
        }
    }

    let normalized = make_primitive_terms(
        lifted,
        |a, b, ctx| foundations.exact_divide_integer(&Integers, a, b, ctx),
        context,
    )?;
    Ok(normalized.terms)
}

/// Returns `true` iff `divisor` divides `dividend` exactly in $\mathbb{Z}[x]$.
fn exact_divide_int_poly<F: GcdFoundations>(
    dividend: &[(u64, Integer)],
    divisor: &[(u64, Integer)],
    foundations: &F,
    context: &mut Context,
) -> Result<bool> {
    let (div_deg, div_lc) = match divisor.last() {
        Some((d, c)) => (*d, c),
        None => return Err(internal("trial division by zero integer polynomial")),
    };
    let divd_deg = match dividend.last() {
        Some((d, _)) => *d,
        None => return Ok(true),
    };
    if divd_deg < div_deg {
        return Ok(false);
    }

    let mut rem = dividend.to_vec();
    while let Some(&(rem_deg, ref rem_lc)) = rem.last() {
        if rem_deg < div_deg {
            return Ok(false);
        }
        context.charge(1)?;
        let q_coeff = match foundations.exact_divide_integer(&Integers, rem_lc, div_lc, context)? {
            RingQuotient::Quotient(q) => q,
            RingQuotient::Inexact => return Ok(false),
        };
        let shift = rem_deg - div_deg;
        let next_rem = subtract_shifted_scaled(&rem, None, divisor, shift, &q_coeff, context)?;
        if let Some(&(next_deg, _)) = next_rem.last()
            && next_deg >= rem_deg
        {
            return Err(internal("integer trial division step did not lower degree"));
        }
        rem = next_rem;
    }

    Ok(true)
}

/// Converts a nonempty integer polynomial into its monic `Polynomial<Rationals>`
/// in `ring` using a sparse Horner scheme, checking result limits and storage.
fn build_monic_rational_poly(
    ring: &PolynomialRing<Rationals>,
    terms: &[(u64, Integer)],
    context: &mut Context,
) -> Result<Polynomial<Rationals>> {
    if terms.is_empty() {
        return ring.zero(context);
    }
    let last_idx = terms.len() - 1;
    let (top_deg, lc) = (&terms[last_idx].0, &terms[last_idx].1);
    if terms.len() == 1 {
        if *top_deg == 0 {
            return ring.one(context);
        }
        let x = ring.generator(context)?;
        return ring.power(&x, *top_deg, context);
    }

    let x = ring.generator(context)?;
    let mut acc = ring.one(context)?;
    let mut prev_deg = *top_deg;
    let mut index = last_idx;
    while index > 0 {
        index -= 1;
        context.charge(1)?;
        let (deg, ref coeff) = terms[index];
        let gap = prev_deg - deg;
        let x_gap = if gap == 1 {
            x.clone()
        } else {
            ring.power(&x, gap, context)?
        };
        acc = ring.multiply(&acc, &x_gap, context)?;
        let rational = Rational::new(coeff.clone(), lc.clone(), context)?;
        let term = ring.constant(&rational, context)?;
        acc = ring.add(&acc, &term, context)?;
        prev_deg = deg;
    }

    if prev_deg > 0 {
        context.charge(1)?;
        let x_gap = if prev_deg == 1 {
            x
        } else {
            ring.power(&x, prev_deg, context)?
        };
        acc = ring.multiply(&acc, &x_gap, context)?;
    }

    Ok(acc)
}
