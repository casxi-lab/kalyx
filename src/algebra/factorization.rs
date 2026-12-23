//! Complete univariate polynomial factorization over $\mathbb{Q}$ using Yun
//! square-free decomposition, deterministic ascending good-prime selection,
//! Berlekamp factorization over $\mathbb{F}_p[x]$ via the Gauss–Jordan
//! [`elimination`](crate::elimination) skeleton, linear Hensel lifting over
//! [`ResidueRing`](crate::coefficient::ResidueRing) ($\mathbb{Z}/p^k$),
//! deterministic subset recombination, recomposition self-checking, independent
//! irreducibility verification up to degree `5`, and checked
//! [`IrreducibleCertificate`] minting.

mod berlekamp;
mod hensel;
mod irreducible;
mod recombine;
#[cfg(test)]
mod tests;

use std::boxed::Box;
use std::cmp::Ordering;
use std::fmt::Write as _;

use crate::coefficient::{
    ExactDivision, Integers, IrreducibleCertificate, PrimeField, Rationals, RingQuotient,
};
use crate::context::{Storage, StorageCost};
use crate::number::{Integer, Rational};
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::term::Term;
use crate::{
    Context, Error, FaultKind, LimitAmount, LimitExceeded, LimitField, LimitId, LimitScope,
    MathState, Result, Settled,
};

use super::primes::AscendingPrimes;
use super::primitive::{check_polynomial, direct_exact_divide, to_primitive_integer_poly};
use super::squarefree::yun_squarefree;

use berlekamp::berlekamp_factor_mod_p;
use hensel::{hensel_lift, landau_mignotte_bound, reduce_int_terms_to_fp};
use irreducible::{IndependentIrreducibility, verify_irreducible_up_to_five};
use recombine::recombine_factors;

/// Maximum number of candidate primes tested in ascending order when selecting
/// a good modular reduction or performing degree-5 Rabin irreducibility checks.
pub const FACTOR_MAX_PRIMES: u64 = 512;

/// Maximum prime modulus permitted for Berlekamp factorization over
/// $\mathbb{F}_p[x]$, keeping its $O(p)$ splitting loop strictly bounded.
pub const FACTOR_MAX_PRIME_MODULUS: u32 = 65_537;

/// Maximum factor degree checked by the independent irreducibility verifier
/// after factorization and recomposition self-checking.
pub const INDEPENDENT_IRREDUCIBILITY_MAX_DEGREE: u64 = 5;

/// Number of good primes compared before selecting the reduction with fewest
/// modular factors.
const MAX_GOOD_PRIMES_COMPARED: usize = 3;

#[cfg(test)]
pub(crate) mod foundation_counters {
    use std::cell::Cell;

    /// Snapshot of thread-local call counts for univariate factorization hooks.
    #[allow(
        dead_code,
        reason = "test-only snapshot struct consumed across unit test suites"
    )]
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub(crate) struct FoundationCounters {
        pub prime_field: u64,
        pub elimination: u64,
        pub residue_ring: u64,
        pub factor_univariate: u64,
    }

    thread_local! {
        static PRIME_FIELD_CALLS: Cell<u64> = const { Cell::new(0) };
        static ELIMINATION_CALLS: Cell<u64> = const { Cell::new(0) };
        static RESIDUE_RING_CALLS: Cell<u64> = const { Cell::new(0) };
        static FACTOR_UNIVARIATE_CALLS: Cell<u64> = const { Cell::new(0) };
    }

    pub(super) fn record_prime_field() {
        PRIME_FIELD_CALLS.with(|c| c.set(c.get().saturating_add(1)));
    }

    pub(super) fn record_elimination() {
        ELIMINATION_CALLS.with(|c| c.set(c.get().saturating_add(1)));
    }

    pub(super) fn record_residue_ring() {
        RESIDUE_RING_CALLS.with(|c| c.set(c.get().saturating_add(1)));
    }

    pub(super) fn record_factor_univariate() {
        FACTOR_UNIVARIATE_CALLS.with(|c| c.set(c.get().saturating_add(1)));
    }

    pub(crate) fn counts() -> (u64, u64, u64) {
        (
            PRIME_FIELD_CALLS.with(Cell::get),
            ELIMINATION_CALLS.with(Cell::get),
            RESIDUE_RING_CALLS.with(Cell::get),
        )
    }

    #[allow(
        dead_code,
        reason = "test-only snapshot accessor consumed across unit test suites"
    )]
    pub(crate) fn snapshot() -> FoundationCounters {
        FoundationCounters {
            prime_field: PRIME_FIELD_CALLS.with(Cell::get),
            elimination: ELIMINATION_CALLS.with(Cell::get),
            residue_ring: RESIDUE_RING_CALLS.with(Cell::get),
            factor_univariate: FACTOR_UNIVARIATE_CALLS.with(Cell::get),
        }
    }

    pub(crate) fn reset() {
        PRIME_FIELD_CALLS.with(|c| c.set(0));
        ELIMINATION_CALLS.with(|c| c.set(0));
        RESIDUE_RING_CALLS.with(|c| c.set(0));
        FACTOR_UNIVARIATE_CALLS.with(|c| c.set(0));
    }
}

/// Crate-internal witness token proving that a factor passed the checked
/// factorization, recomposition, and degree $\le 5$ independent irreducibility
/// verification pipeline.
///
/// Its field is private to this module so only the verified finalization step
/// of [`factor_univariate`] can mint one.
pub(crate) struct VerifiedIrreducible {
    _sealed: (),
}

impl VerifiedIrreducible {
    const fn mint() -> Self {
        Self { _sealed: () }
    }
}

/// Crate-internal classification of complete-factorization failures:
///
/// - [`FactorizationFailure::SelfCheck`] denotes a broken mathematical
///   invariant or self-check and maps to `Err(FaultKind::Internal)`.
/// - [`FactorizationFailure::MethodAbandoned`] denotes a bounded verification
///   or search method legitimately giving up and maps to
///   `Ok(Settled::State(MathState::NotApplicable))`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FactorizationFailure {
    /// A mathematical self-check failed (Berlekamp product, Hensel congruence,
    /// recomposition equality, or independent irreducibility rejection).
    SelfCheck(&'static str),
    /// A bounded verification method legitimately abandoned without a witness.
    MethodAbandoned(&'static str),
}

impl FactorizationFailure {
    /// Maps this failure onto the settled/error boundary:
    /// `SelfCheck` -> `Err(FaultKind::Internal)` and
    /// `MethodAbandoned` -> `Ok(Settled::State(MathState::NotApplicable))`.
    pub(crate) fn into_settled<T>(self) -> Result<Settled<T>> {
        match self {
            Self::SelfCheck(message) => Err(Error::new(FaultKind::Internal, None, message)),
            Self::MethodAbandoned(_) => Ok(Settled::State(MathState::NotApplicable)),
        }
    }

    /// Builds an internal fault for a failed mathematical self-check.
    pub(crate) fn self_check_error(message: &'static str) -> Error {
        Error::new(FaultKind::Internal, None, message)
    }
}

/// One verified monic irreducible factor and its positive multiplicity in a
/// [`Factorization`].
///
/// Like [`Polynomial`], this type omits `PartialEq`, `Eq`, `Ord`, and `Hash`
/// so arbitrarily large polynomials are never compared without charging a
/// [`Context`]. Its verified [`IrreducibleCertificate`] can be passed to
/// [`NumberField::new`](crate::coefficient::NumberField::new):
///
/// ```
/// use kalyx::algebra::factor_univariate;
/// use kalyx::coefficient::{NumberField, Rationals};
/// use kalyx::context::CancelFlag;
/// use kalyx::polynomial::PolynomialRing;
/// use kalyx::{Context, Limits, Settled, parse};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let ring = PolynomialRing::new(Rationals, "x", &mut context)?;
/// let p = ring.expand(&parse("x^2 + 1", &mut context)?, &mut context)?;
/// match factor_univariate(&ring, &p, &mut context)? {
///     Settled::Value(fac) => {
///         let field = NumberField::new(fac.factors()[0].certificate(), &mut context)?;
///         assert_eq!(field.degree(), 2);
///     }
///     _ => unreachable!("x^2 + 1 factors cleanly"),
/// }
/// # Ok::<(), kalyx::Error>(())
/// ```
#[derive(Clone, Debug)]
pub struct IrreducibleFactor {
    certificate: IrreducibleCertificate,
    multiplicity: u64,
}

impl IrreducibleFactor {
    /// The verified monic irreducible polynomial of degree at least `1`.
    #[must_use]
    pub const fn factor(&self) -> &Polynomial<Rationals> {
        self.certificate.polynomial()
    }

    /// The positive multiplicity of this factor.
    #[must_use]
    pub const fn multiplicity(&self) -> u64 {
        self.multiplicity
    }

    /// The verified irreducibility certificate of this factor, for
    /// constructing a [`NumberField`](crate::coefficient::NumberField).
    #[must_use]
    pub const fn certificate(&self) -> &IrreducibleCertificate {
        &self.certificate
    }
}

/// The complete factorization of a univariate polynomial $f \in \mathbb{Q}[x]$:
/// $$f(x) = c \prod_{i} p_i(x)^{m_i},$$
/// where $c$ is the leading rational coefficient (`0` for the zero polynomial,
/// the constant value for nonzero constants), and the $p_i$ are distinct monic
/// irreducible polynomials of degree $\ge 1$ ordered by ascending degree and
/// then canonical polynomial order.
///
/// Like [`Polynomial`], this type does not implement `PartialEq`, `Eq`, `Ord`,
/// or `Hash` so arbitrarily large factorizations are never compared without
/// charging a [`Context`].
#[derive(Clone, Debug)]
pub struct Factorization {
    variable: Box<str>,
    leading: Rational,
    factors: Vec<IrreducibleFactor>,
}

impl Factorization {
    /// The factorization in `ring` with the constant `leading` and `factors`,
    /// monic polynomials of degree at least 1, each with one of the
    /// `multiplicities`, all at least 1, or `None` when there is none: the
    /// factors are not in strictly ascending canonical order or one of them is
    /// reducible. Every factor is factored with at most `max_primes` primes,
    /// which gives its certificate.
    ///
    /// # Errors
    ///
    /// Those of [`factor_univariate`].
    pub(crate) fn from_factors(
        ring: &PolynomialRing<Rationals>,
        leading: Rational,
        multiplicities: &[u64],
        factors: &[Polynomial<Rationals>],
        max_primes: u64,
        context: &mut Context,
    ) -> Result<Option<Self>> {
        let mut certified: Vec<IrreducibleFactor> = Vec::with_capacity(factors.len());
        for (factor, &multiplicity) in factors.iter().zip(multiplicities) {
            if let Some(last) = certified.last()
                && compare_canonical_polynomial(last.factor(), factor, context)? != Ordering::Less
            {
                return Ok(None);
            }
            let Some(only) = irreducible_factorization(ring, factor, max_primes, context)? else {
                return Ok(None);
            };
            certified.extend(only.factors.into_iter().map(|entry| IrreducibleFactor {
                multiplicity,
                ..entry
            }));
        }
        Ok(Some(Self {
            variable: Box::from(ring.variable()),
            leading,
            factors: certified,
        }))
    }

    /// The variable name of the polynomial ring in which this factorization
    /// was computed.
    #[must_use]
    pub fn variable(&self) -> &str {
        &self.variable
    }

    /// The extracted leading rational coefficient (`0` for the zero
    /// polynomial, the constant value for a nonzero constant).
    #[must_use]
    pub const fn leading(&self) -> &Rational {
        &self.leading
    }

    /// The distinct monic irreducible factors ordered by ascending degree and
    /// then canonical polynomial order.
    #[must_use]
    pub fn factors(&self) -> &[IrreducibleFactor] {
        &self.factors
    }

    /// Multiplies [`leading`](Factorization::leading) by each factor raised to
    /// its multiplicity inside `ring`, reconstructing the original polynomial.
    ///
    /// # Errors
    ///
    /// Returns `Fault(VariableMismatch)` when `ring.variable()` differs from
    /// [`variable`](Factorization::variable); `ResourceLimit` when work,
    /// integer bits, exponent, node, or storage byte limits are exceeded; and
    /// `Cancelled` or `DeadlineExceeded` on request interruption.
    pub fn recompose(
        &self,
        ring: &PolynomialRing<Rationals>,
        context: &mut Context,
    ) -> Result<Polynomial<Rationals>> {
        if ring.variable() != &*self.variable {
            return Err(Error::new(
                FaultKind::VariableMismatch,
                None,
                "factorization variable does not match polynomial ring",
            ));
        }
        check_rational_bits(&self.leading, context)?;
        let mut acc = ring.constant(&self.leading, context)?;
        if self.factors.is_empty() || self.leading.is_zero() {
            return Ok(acc);
        }
        for entry in &self.factors {
            check_polynomial(ring, entry.factor(), context)?;
            check_poly_coeff_bits(entry.factor(), context)?;
            let pow = ring.power(entry.factor(), entry.multiplicity(), context)?;
            acc = ring.multiply(&acc, &pow, context)?;
        }
        Ok(acc)
    }

    /// Formats the factorization as a single-line printable ASCII string in
    /// [`variable`](Factorization::variable), using the same factored display
    /// grammar and exact per-byte [`Context::charge_output`] accounting as
    /// [`SquarefreeDecomposition::format_display`](super::SquarefreeDecomposition::format_display):
    ///
    /// - if `factors` is empty, writes the canonical rational string of
    ///   `leading` (`"0"`, `"5"`, `"-2/3"`);
    /// - if `leading == 1` and there is a single factor of multiplicity `1`,
    ///   writes the canonical term display of that factor;
    /// - otherwise prefixes `<leading>*` when `leading != 1`, parenthesizes
    ///   each factor `(<p_i>)`, appends `^<m_i>` when `m_i > 1`, and joins
    ///   factors with `*`.
    ///
    /// Exceeding `max_output_bytes` or `max_work`, or hitting cancellation or
    /// a deadline, returns an error with no partial output.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit` when `max_output_bytes`, `max_work`,
    /// `max_integer_bits`, `max_nodes`, or `max_storage_bytes` is exceeded,
    /// and `Cancelled` or `DeadlineExceeded` on request interruption.
    pub fn format_display(&self, context: &mut Context) -> Result<String> {
        if self.factors.is_empty() {
            let lead_term = Term::number(self.leading.clone(), context)?;
            return lead_term.display(context);
        }

        let ring = PolynomialRing::new(Rationals, &self.variable, context)?;
        let one = Rational::from(1_i64);
        let has_leading = self.leading != one;
        if self.factors.len() == 1 && !has_leading && self.factors[0].multiplicity == 1 {
            let term = ring.to_term(self.factors[0].factor(), context)?;
            return term.display(context);
        }

        let mut out = String::new();
        if has_leading {
            let lead_term = Term::number(self.leading.clone(), context)?;
            let lead_text = lead_term.display(context)?;
            out.push_str(&lead_text);
            context.charge_output(1)?;
            out.push('*');
        }

        let mut index = 0_usize;
        while index < self.factors.len() {
            if index > 0 {
                context.charge_output(1)?;
                out.push('*');
            }
            let entry = &self.factors[index];
            let term = ring.to_term(entry.factor(), context)?;
            let poly_text = term.display(context)?;
            context.charge_output(1)?;
            out.push('(');
            out.push_str(&poly_text);
            context.charge_output(1)?;
            out.push(')');
            if entry.multiplicity > 1 {
                let exp_len = 1_u64.saturating_add(decimal_digits(entry.multiplicity));
                context.charge_output(exp_len)?;
                let _ = write!(out, "^{}", entry.multiplicity);
            }
            index += 1;
        }

        Ok(out)
    }
}

/// Computes the complete factorization of `polynomial` in `ring`
/// ($\mathbb{Q}[x]$) into its leading rational coefficient and distinct monic
/// irreducible factors with positive multiplicities.
///
/// The pipeline runs Yun square-free decomposition, deterministic ascending
/// good-prime selection bounded by [`FACTOR_MAX_PRIMES`] and
/// [`FACTOR_MAX_PRIME_MODULUS`], Berlekamp factorization over
/// $\mathbb{F}_p[x]$, linear Hensel lifting over $\mathbb{Z}/p^k$,
/// deterministic subset recombination, recomposition self-checking, independent
/// irreducibility verification for every factor of degree at most
/// [`INDEPENDENT_IRREDUCIBILITY_MAX_DEGREE`], and checked
/// [`IrreducibleCertificate`] minting.
///
/// Returns `Ok(Settled::Value(Factorization))` when factorization and
/// verification complete, or `Ok(Settled::State(MathState::NotApplicable))` if
/// a bounded verification method (such as degree-5 Rabin irreducibility search)
/// legitimately exhausts [`FACTOR_MAX_PRIMES`] without a witness.
///
/// # Errors
///
/// Returns `ResourceLimit` when work, integer bit, exponent, node, or storage
/// byte limits are exceeded (including Berlekamp's $d^2$ matrix reservation
/// and deterministic prime or recombination work bounds); `Cancelled` or
/// `DeadlineExceeded` on request interruption; and `Fault(Internal)` if a
/// mathematical self-check fails.
pub fn factor_univariate(
    ring: &PolynomialRing<Rationals>,
    polynomial: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<Settled<Factorization>> {
    factor_univariate_with_limits(
        ring,
        polynomial,
        FACTOR_MAX_PRIMES,
        FACTOR_MAX_PRIME_MODULUS,
        context,
    )
}

/// The factorization of the monic `polynomial` when it is irreducible, so that
/// its only factor is the polynomial itself. A factorization that gives up after
/// `max_primes` primes does not show that it is.
pub(crate) fn irreducible_factorization(
    ring: &PolynomialRing<Rationals>,
    polynomial: &Polynomial<Rationals>,
    max_primes: u64,
    context: &mut Context,
) -> Result<Option<Factorization>> {
    let modulus = FACTOR_MAX_PRIME_MODULUS;
    let settled = factor_univariate_with_limits(ring, polynomial, max_primes, modulus, context)?;
    let Settled::Value(factorization) = settled else {
        return Ok(None);
    };
    match factorization.factors() {
        [only] if only.multiplicity() == 1 && only.factor().degree() == polynomial.degree() => {
            Ok(Some(factorization))
        }
        _ => Ok(None),
    }
}

/// Crate-internal entry point for [`factor_univariate`] with explicit prime
/// caps, surfacing [`FactorizationFailure::MethodAbandoned`] as
/// `Ok(Settled::State(MathState::NotApplicable))` and
/// [`FactorizationFailure::SelfCheck`] as `Err(FaultKind::Internal)`.
pub(crate) fn factor_univariate_with_limits(
    ring: &PolynomialRing<Rationals>,
    polynomial: &Polynomial<Rationals>,
    max_primes: u64,
    max_prime_modulus: u32,
    context: &mut Context,
) -> Result<Settled<Factorization>> {
    #[cfg(test)]
    let () = foundation_counters::record_factor_univariate();

    check_polynomial(ring, polynomial, context)?;
    check_poly_coeff_bits(polynomial, context)?;

    let variable: Box<str> = Box::from(ring.variable());

    if polynomial.is_zero() {
        let leading = Rational::from(0_i64);
        context.check(LimitField::IntegerBits, 1)?;
        context.charge(1)?;
        check_factorization_storage(ring, &leading, &[], context)?;
        return Ok(Settled::Value(Factorization {
            variable,
            leading,
            factors: Vec::new(),
        }));
    }

    if polynomial.degree() == Some(0) {
        let leading = match polynomial.coefficients().first() {
            Some(c) => c.clone(),
            None => {
                return FactorizationFailure::SelfCheck("degree-0 polynomial has no coefficient")
                    .into_settled();
            }
        };
        check_rational_bits(&leading, context)?;
        context.charge(1)?;
        check_factorization_storage(ring, &leading, &[], context)?;
        return Ok(Settled::Value(Factorization {
            variable,
            leading,
            factors: Vec::new(),
        }));
    }

    let sqfree = yun_squarefree(ring, polynomial, context)?;
    let leading = sqfree.leading().clone();
    let mut raw_factors: Vec<(Polynomial<Rationals>, u64)> = Vec::new();

    for component in sqfree.factors() {
        let comp_poly = component.factor();
        let mult = component.multiplicity();
        match comp_poly.degree() {
            Some(1) => {
                context.charge(1)?;
                raw_factors.push((comp_poly.clone(), mult));
            }
            Some(deg) if deg >= 2 => {
                let prim = to_primitive_integer_poly(comp_poly, direct_exact_divide, context)?;
                let (field, fp_ring, mod_factors) = select_good_prime(
                    &prim.terms,
                    ring.variable(),
                    max_primes,
                    max_prime_modulus,
                    context,
                )?;
                if mod_factors.len() == 1 {
                    raw_factors.push((comp_poly.clone(), mult));
                } else {
                    let bound = landau_mignotte_bound(&prim.terms, context)?;
                    let (lifted, modulus) =
                        hensel_lift(&prim.terms, &field, &fp_ring, &mod_factors, &bound, context)?;
                    let int_factors =
                        recombine_factors(prim.terms, lifted, &modulus, ring.variable(), context)?;
                    for int_factor in &int_factors {
                        let monic = build_monic_rational_poly(ring, int_factor, context)?;
                        raw_factors.push((monic, mult));
                    }
                }
            }
            _ => {
                return FactorizationFailure::SelfCheck(
                    "square-free component has degree less than 1",
                )
                .into_settled();
            }
        }
    }

    // Insertion sort all irreducible factors by ascending degree, then canonical
    // polynomial order.
    let mut i = 1_usize;
    while i < raw_factors.len() {
        let mut j = i;
        while j > 0 {
            if compare_canonical_polynomial(&raw_factors[j - 1].0, &raw_factors[j].0, context)?
                != Ordering::Greater
            {
                break;
            }
            raw_factors.swap(j - 1, j);
            j -= 1;
        }
        i += 1;
    }

    // Verify all factors are distinct (square-free components are pairwise coprime).
    let mut k = 1_usize;
    while k < raw_factors.len() {
        if compare_canonical_polynomial(&raw_factors[k - 1].0, &raw_factors[k].0, context)?
            == Ordering::Equal
        {
            return FactorizationFailure::SelfCheck(
                "duplicate irreducible factor in factorization",
            )
            .into_settled();
        }
        k += 1;
    }

    // Recomposition self-check before minting certificates.
    let recomposed = recompose_raw(ring, &leading, &raw_factors, context)?;
    if !rational_polys_equal(&recomposed, polynomial) {
        return FactorizationFailure::SelfCheck("factorization recomposition did not match input")
            .into_settled();
    }

    // Independent irreducibility verification for all factors with deg <= 5.
    for (factor, _) in &raw_factors {
        let deg = match factor.degree() {
            Some(d) if d >= 1 => d,
            _ => {
                return FactorizationFailure::SelfCheck("irreducible factor has degree < 1")
                    .into_settled();
            }
        };
        if deg <= INDEPENDENT_IRREDUCIBILITY_MAX_DEGREE {
            match verify_irreducible_up_to_five(
                ring,
                factor,
                max_primes,
                max_prime_modulus,
                context,
            )? {
                IndependentIrreducibility::Irreducible => {}
                IndependentIrreducibility::Reducible => {
                    return FactorizationFailure::SelfCheck(
                        "independent irreducibility verification rejected factor",
                    )
                    .into_settled();
                }
                IndependentIrreducibility::Abandoned => {
                    return FactorizationFailure::MethodAbandoned(
                        "independent degree-5 Rabin irreducibility search exhausted prime bound",
                    )
                    .into_settled();
                }
            }
        }
    }

    // Mint checked IrreducibleCertificates only after all checks succeed.
    let mut certified = Vec::with_capacity(raw_factors.len());
    for (factor, multiplicity) in raw_factors {
        let certificate = IrreducibleCertificate::new_checked(factor, VerifiedIrreducible::mint())?;
        certified.push(IrreducibleFactor {
            certificate,
            multiplicity,
        });
    }

    check_factorization_storage(ring, &leading, &certified, context)?;
    Ok(Settled::Value(Factorization {
        variable,
        leading,
        factors: certified,
    }))
}

/// Deterministically selects a good prime $p \ge 2$ for a primitive square-free
/// integer polynomial `prim_terms` (degree $\ge 2$) by scanning ascending
/// primes up to `max_primes` and `max_prime_modulus`, comparing up to 3 good
/// primes, and keeping the reduction with strictly fewest modular factors
/// (stopping immediately if a single modular factor proves irreducibility).
pub(crate) fn select_good_prime(
    prim_terms: &[(u64, Integer)],
    variable: &str,
    max_primes: u64,
    max_prime_modulus: u32,
    context: &mut Context,
) -> Result<(
    PrimeField,
    PolynomialRing<PrimeField>,
    Vec<Polynomial<PrimeField>>,
)> {
    let (target_deg, leading) = match prim_terms.last() {
        Some((deg, lc)) if *deg >= 2 => (*deg, lc),
        _ => {
            return Err(FactorizationFailure::self_check_error(
                "good prime selection requires degree >= 2",
            ));
        }
    };

    let mut primes = AscendingPrimes::new();
    let mut primes_tried = 0_u64;
    let mut good_count = 0_usize;
    let mut best: Option<(
        PrimeField,
        PolynomialRing<PrimeField>,
        Vec<Polynomial<PrimeField>>,
    )> = None;

    loop {
        let next_prime = primes.next_prime();
        let cap_exceeded = match next_prime {
            Some(_) if primes_tried >= max_primes => Some(LimitExceeded::new(
                LimitId::Field(LimitField::Work),
                None,
                max_primes,
                LimitAmount::Required(primes_tried.saturating_add(1)),
            )),
            Some(p) if p > max_prime_modulus => Some(LimitExceeded::new(
                LimitId::Field(LimitField::Work),
                None,
                u64::from(max_prime_modulus),
                LimitAmount::Required(u64::from(p)),
            )),
            None => Some(LimitExceeded::new(
                LimitId::Field(LimitField::Work),
                None,
                u64::from(max_prime_modulus),
                LimitAmount::Bound(u64::from(u32::MAX)),
            )),
            Some(_) => None,
        };
        if let Some(exceeded) = cap_exceeded {
            if let Some(found) = best {
                return Ok(found);
            }
            return Err(Error::resource_limit(exceeded, None));
        }

        let Some(prime) = next_prime else {
            return Err(FactorizationFailure::self_check_error(
                "prime stream missing value",
            ));
        };
        primes_tried = primes_tried.saturating_add(1);
        context.charge(1)?;

        let prime_int = Integer::from(u64::from(prime));
        if matches!(
            Integers.exact_divide(leading, &prime_int, context)?,
            RingQuotient::Quotient(_)
        ) {
            continue;
        }

        #[cfg(test)]
        let () = foundation_counters::record_prime_field();
        let field = PrimeField::new(prime, context)?;
        let fp_ring = PolynomialRing::new(field, variable, context)?;
        let f_p = reduce_int_terms_to_fp(prim_terms, &field, &fp_ring, context)?;
        if f_p.degree() != Some(target_deg) {
            continue;
        }

        let monic_p = fp_ring.monic(&f_p, context)?;
        let deriv_p = fp_ring.derivative(&monic_p, context)?;
        if deriv_p.is_zero() {
            continue;
        }
        let g = fp_ring.gcd(&monic_p, &deriv_p, context)?;
        if g.degree() != Some(0) {
            continue;
        }

        let factors = berlekamp_factor_mod_p(&field, &fp_ring, &monic_p, context)?;
        if factors.len() == 1 {
            return Ok((field, fp_ring, factors));
        }

        good_count += 1;
        if best
            .as_ref()
            .is_none_or(|(_, _, old)| factors.len() < old.len())
        {
            best = Some((field, fp_ring, factors));
        }
        if good_count >= MAX_GOOD_PRIMES_COMPARED {
            return match best {
                Some(found) => Ok(found),
                None => Err(FactorizationFailure::self_check_error(
                    "missing best prime after good reductions",
                )),
            };
        }
    }
}

/// Multiplies `leading` by each `(factor, multiplicity)` pair in `ring`.
fn recompose_raw(
    ring: &PolynomialRing<Rationals>,
    leading: &Rational,
    factors: &[(Polynomial<Rationals>, u64)],
    context: &mut Context,
) -> Result<Polynomial<Rationals>> {
    let mut acc = ring.constant(leading, context)?;
    for (factor, mult) in factors {
        let pow = ring.power(factor, *mult, context)?;
        acc = ring.multiply(&acc, &pow, context)?;
    }
    Ok(acc)
}

/// Converts a nonempty sparse integer polynomial into its monic
/// `Polynomial<Rationals>` in `ring` using a sparse Horner scheme.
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

/// Canonical total order on `Polynomial<Rationals>`: ascending degree, then
/// lexicographic on coefficients in ascending degree $k = 0, 1, \dots, d$
/// under exact rational comparison (treating absent terms as `0`).
pub(crate) fn compare_canonical_polynomial(
    left: &Polynomial<Rationals>,
    right: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<Ordering> {
    context.charge(1)?;
    let deg_ord = left.degree().cmp(&right.degree());
    if deg_ord != Ordering::Equal {
        return Ok(deg_ord);
    }

    let l_degs = left.degrees();
    let l_coeffs = left.coefficients();
    let r_degs = right.degrees();
    let r_coeffs = right.coefficients();
    let mut li = 0_usize;
    let mut ri = 0_usize;

    while li < l_degs.len() || ri < r_degs.len() {
        context.charge(1)?;
        match (l_degs.get(li), r_degs.get(ri)) {
            (Some(&ld), Some(&rd)) => {
                if ld < rd {
                    // Left has nonzero coeff at degree ld, right has 0.
                    return Ok(if l_coeffs[li].is_negative() {
                        Ordering::Less
                    } else {
                        Ordering::Greater
                    });
                }
                if rd < ld {
                    // Left has 0 at degree rd, right has nonzero coeff.
                    return Ok(if r_coeffs[ri].is_positive() {
                        Ordering::Less
                    } else {
                        Ordering::Greater
                    });
                }
                let ord = l_coeffs[li].compare(&r_coeffs[ri], context)?;
                if ord != Ordering::Equal {
                    return Ok(ord);
                }
                li += 1;
                ri += 1;
            }
            (Some(_), None) => {
                return Ok(if l_coeffs[li].is_negative() {
                    Ordering::Less
                } else {
                    Ordering::Greater
                });
            }
            (None, Some(_)) => {
                return Ok(if r_coeffs[ri].is_positive() {
                    Ordering::Less
                } else {
                    Ordering::Greater
                });
            }
            (None, None) => break,
        }
    }

    Ok(Ordering::Equal)
}

/// Structural equality on canonical `Polynomial<Rationals>`.
pub(super) fn rational_polys_equal(
    left: &Polynomial<Rationals>,
    right: &Polynomial<Rationals>,
) -> bool {
    left.degrees() == right.degrees() && left.coefficients() == right.coefficients()
}

/// Checks the bit lengths of a rational's parts against `max_integer_bits`.
pub(super) fn check_rational_bits(value: &Rational, context: &Context) -> Result<()> {
    let bits = value.numerator().bits().max(value.denominator().bits());
    context.check(LimitField::IntegerBits, bits)
}

/// Checks every coefficient bit length of `polynomial` against
/// `max_integer_bits`.
pub(super) fn check_poly_coeff_bits(
    polynomial: &Polynomial<Rationals>,
    context: &Context,
) -> Result<()> {
    for coeff in polynomial.coefficients() {
        check_rational_bits(coeff, context)?;
    }
    Ok(())
}

/// Checks the aggregate storage cost of a [`Factorization`] at `LimitScope::Value`.
/// Without a factor, the name of the variable is counted by itself.
fn check_factorization_storage(
    ring: &PolynomialRing<Rationals>,
    leading: &Rational,
    factors: &[IrreducibleFactor],
    context: &Context,
) -> Result<()> {
    let lead_storage = leading.storage();
    let mut nodes = Some(lead_storage.nodes);
    let mut bytes = Some(lead_storage.bytes);
    if factors.is_empty() {
        bytes = bytes.and_then(|b| b.checked_add(ring.variable().len() as u64));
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

/// Bit length of `value`: `0` for `0`, otherwise $\lfloor \log_2 v \rfloor + 1$.
pub(crate) const fn bit_length(value: u64) -> u64 {
    let mut rest = value;
    let mut bits = 0_u64;
    while rest > 0 {
        rest >>= 1;
        bits += 1;
    }
    bits
}

/// Number of decimal digits in `value` (at least `1`).
pub(super) const fn decimal_digits(value: u64) -> u64 {
    let mut rest = value / 10;
    let mut digits = 1_u64;
    while rest > 0 {
        rest /= 10;
        digits += 1;
    }
    digits
}
