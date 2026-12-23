//! Univariate rational functions over $\mathbb{Q}$ (without a rational
//! function field $K(t)$ type) and exact partial fraction decomposition.
//!
//! A [`RationalFunction`] represents a reduced univariate rational expression
//! $p(x) / q(x)$ over $\mathbb{Q}$ with $\gcd(p, q) = 1$, monic nonzero
//! denominator $q$, and an ordered, deduplicated list of monic positive-degree
//! denominator conditions that preserve removable holes and original
//! denominator witnesses (such as $(x - 11)/(x - 11)$, $0 \cdot x^{-1}$,
//! $(x^{-1})^0$, and $x^{-1} - x^{-1}$).
//!
//! [`partial_fractions`] splits a [`RationalFunction`] into its polynomial
//! quotient and proper partial fraction terms over the monic irreducible
//! factors of the denominator, ordered by ascending factor degree, canonical
//! polynomial order, and ascending power, and self-checks exact recomposition
//! back to the input rational function.

use std::boxed::Box;
use std::cmp::Ordering;
use std::fmt::Write as _;

use crate::coefficient::Rationals;
use crate::context::Storage;
use crate::number::Rational;
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::term::{Term, TermKind};
use crate::{Context, Error, FaultKind, LimitField, LimitScope, Result, Settled};

use super::factorization::{
    FACTOR_MAX_PRIME_MODULUS, FACTOR_MAX_PRIMES, bit_length, check_poly_coeff_bits,
    check_rational_bits, compare_canonical_polynomial, decimal_digits,
    factor_univariate_with_limits, irreducible_factorization, rational_polys_equal,
};
use super::gcd::multimodular_gcd;
use super::primitive::{check_polynomial, internal};

/// Work units charged when entering each node of a [`Term`] in
/// [`RationalFunction::from_term`].
const NODE_CHARGE: u64 = 1;

/// Reduced univariate rational function over $\mathbb{Q}$ with preserved
/// monic positive-degree denominator conditions.
///
/// The numerator and denominator are reduced to lowest terms via
/// [`multimodular_gcd`] with a monic nonzero denominator (and $(0, 1)$ when the
/// numerator is zero), while [`conditions`](RationalFunction::conditions)
/// preserves every non-constant denominator encountered before cancellation,
/// sorted in canonical polynomial order and deduplicated.
///
/// Like [`Polynomial`], this type omits `PartialEq`, `Eq`, `Ord`, and `Hash`
/// so arbitrarily large polynomials are never compared without charging a
/// [`Context`]:
///
/// ```compile_fail,E0369
/// use kalyx::algebra::RationalFunction;
/// use kalyx::coefficient::Rationals;
/// use kalyx::context::CancelFlag;
/// use kalyx::polynomial::PolynomialRing;
/// use kalyx::{Context, Limits, parse};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let ring = PolynomialRing::new(Rationals, "x", &mut context).unwrap();
/// let term = parse("1/(x - 1)", &mut context).unwrap();
/// let r = RationalFunction::from_term(&ring, &term, &mut context).unwrap();
/// let _same = r == r.clone();
/// ```
#[derive(Clone, Debug)]
pub struct RationalFunction {
    variable: Box<str>,
    numerator: Polynomial<Rationals>,
    denominator: Polynomial<Rationals>,
    conditions: Vec<Polynomial<Rationals>>,
}

impl RationalFunction {
    /// The rational function in `ring` with these fields, or `None` when there
    /// is none: `numerator` and `denominator` have a common factor, the
    /// `conditions` are not in strictly ascending canonical order, or a root of
    /// the denominator is a root of none of them. The denominator is monic, and
    /// 1 when the numerator is 0; every condition is monic and of degree at
    /// least 1.
    ///
    /// A condition need not be the denominator itself, as in the derivative of
    /// $\frac{1}{x - 1}$, so [`from_polynomials`](Self::from_polynomials), which
    /// adds the denominator, does not build every such value.
    ///
    /// # Errors
    ///
    /// Those of [`multimodular_gcd`] and of the divisions.
    pub(crate) fn from_parts(
        ring: &PolynomialRing<Rationals>,
        numerator: Polynomial<Rationals>,
        denominator: Polynomial<Rationals>,
        conditions: Vec<Polynomial<Rationals>>,
        context: &mut Context,
    ) -> Result<Option<Self>> {
        if multimodular_gcd(ring, &numerator, &denominator, context)?.degree() != Some(0)
            || !are_ascending(&conditions, context)?
        {
            return Ok(None);
        }
        let mut uncovered = denominator.clone();
        for condition in &conditions {
            loop {
                context.charge(1)?;
                let common = multimodular_gcd(ring, &uncovered, condition, context)?;
                if common.degree() == Some(0) {
                    break;
                }
                uncovered = divide_exact_rational(ring, &uncovered, &common, context)?;
            }
        }
        if uncovered.degree() != Some(0) {
            return Ok(None);
        }
        Ok(Some(Self {
            variable: Box::from(ring.variable()),
            numerator,
            denominator,
            conditions,
        }))
    }

    /// Builds a reduced [`RationalFunction`] from `numerator`, `denominator`,
    /// and additional non-zero polynomial `conditions` in `ring`.
    ///
    /// Rejects a zero `denominator` or zero entry in `conditions` with
    /// `Fault(DivisionByZero)`. All positive-degree `denominator` and
    /// `conditions` entries are normalized to monic form and recorded in
    /// canonical order before reducing `(numerator, denominator)` by
    /// [`multimodular_gcd`] and scaling so the denominator is monic.
    ///
    /// # Errors
    ///
    /// Returns `Fault(DivisionByZero)` when `denominator` or any condition is
    /// the zero polynomial; `ResourceLimit` when `max_work`,
    /// `max_integer_bits`, `max_exponent`, `max_nodes`, or `max_storage_bytes`
    /// is exceeded; `Cancelled` or `DeadlineExceeded` on request interruption;
    /// and `Fault(Internal)` on a broken internal invariant.
    pub fn from_polynomials(
        ring: &PolynomialRing<Rationals>,
        numerator: &Polynomial<Rationals>,
        denominator: &Polynomial<Rationals>,
        conditions: &[Polynomial<Rationals>],
        context: &mut Context,
    ) -> Result<Self> {
        if denominator.is_zero() {
            return Err(division_by_zero("rational function denominator is zero"));
        }
        check_polynomial(ring, numerator, context)?;
        check_poly_coeff_bits(numerator, context)?;
        check_polynomial(ring, denominator, context)?;
        check_poly_coeff_bits(denominator, context)?;
        for condition in conditions {
            if condition.is_zero() {
                return Err(division_by_zero("rational function condition is zero"));
            }
            check_polynomial(ring, condition, context)?;
            check_poly_coeff_bits(condition, context)?;
        }

        let mut recorded = Vec::new();
        add_condition(ring, &mut recorded, denominator, context)?;
        for condition in conditions {
            add_condition(ring, &mut recorded, condition, context)?;
        }

        let (num, den) = if numerator.is_zero() {
            (ring.zero(context)?, ring.one(context)?)
        } else {
            normalize_monic_fraction(ring, numerator, denominator, context)?
        };

        check_rational_function_storage(ring, &num, &den, &recorded, context)?;
        Ok(Self {
            variable: Box::from(ring.variable()),
            numerator: num,
            denominator: den,
            conditions: recorded,
        })
    }

    /// Evaluates a canonical [`Term`] into a reduced [`RationalFunction`] in
    /// `ring` using an explicit heap stack (no native recursion).
    ///
    /// Every denominator encountered in negative powers, products (including
    /// zero-coefficient products such as $0 \cdot b^{-1}$), sums (including
    /// zero-witness monomials such as $b^{-1} - b^{-1}$), and zero powers
    /// (such as $(b^{-1})^0$) is evaluated and its positive-degree monic
    /// denominator conditions are preserved.
    ///
    /// # Errors
    ///
    /// Returns `Fault(UnknownSymbol)` for symbols other than `ring.variable()`,
    /// `Fault(NotPolynomial)` for calls, constants, or conditions,
    /// `Fault(DivisionByZero)` when a negative power has a zero base,
    /// `ResourceLimit` when depth, work, integer bit, exponent, node, or
    /// storage byte limits are exceeded, `Cancelled` or `DeadlineExceeded` on
    /// request interruption, and `Fault(Internal)` on a broken internal
    /// invariant.
    pub fn from_term(
        ring: &PolynomialRing<Rationals>,
        term: &Term,
        context: &mut Context,
    ) -> Result<Self> {
        context.check(LimitField::Depth, term.depth())?;
        let working = visit_term(ring, term, context)?;
        check_rational_function_storage(
            ring,
            &working.num,
            &working.den,
            &working.conditions,
            context,
        )?;
        Ok(Self {
            variable: Box::from(ring.variable()),
            numerator: working.num,
            denominator: working.den,
            conditions: working.conditions,
        })
    }

    /// The variable name of the polynomial ring over which this rational
    /// function is defined.
    #[must_use]
    pub fn variable(&self) -> &str {
        &self.variable
    }

    /// The reduced numerator polynomial.
    #[must_use]
    pub const fn numerator(&self) -> &Polynomial<Rationals> {
        &self.numerator
    }

    /// The reduced monic nonzero denominator polynomial.
    #[must_use]
    pub const fn denominator(&self) -> &Polynomial<Rationals> {
        &self.denominator
    }

    /// Preserved monic positive-degree denominator conditions, sorted in
    /// canonical polynomial order and deduplicated.
    #[must_use]
    pub fn conditions(&self) -> &[Polynomial<Rationals>] {
        &self.conditions
    }

    /// Formats the rational function as a single-line printable ASCII string
    /// with exact per-byte [`Context::charge_output`] accounting:
    ///
    /// - `<num>` when `denominator` is constant `1`;
    /// - `(<num>)/(<den>)` otherwise.
    ///
    /// Preserved conditions remain in [`conditions`](RationalFunction::conditions)
    /// and are not appended to the display text. Exceeding `max_output_bytes`
    /// or `max_work`, or hitting cancellation or a deadline, fails with no
    /// partial output.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit` when `max_output_bytes`, `max_work`,
    /// `max_integer_bits`, `max_nodes`, or `max_storage_bytes` is exceeded,
    /// and `Cancelled` or `DeadlineExceeded` on request interruption.
    pub fn format_display(&self, context: &mut Context) -> Result<String> {
        let ring = PolynomialRing::new(Rationals, &self.variable, context)?;
        let num_term = ring.to_term(&self.numerator, context)?;
        if is_constant_one(&self.denominator) {
            return num_term.display(context);
        }

        let den_term = ring.to_term(&self.denominator, context)?;
        context.charge_output(1)?;
        let mut out = String::from("(");
        let num_text = num_term.display(context)?;
        out.push_str(&num_text);
        context.charge_output(3)?;
        out.push_str(")/(");
        let den_text = den_term.display(context)?;
        out.push_str(&den_text);
        context.charge_output(1)?;
        out.push(')');
        Ok(out)
    }

    /// Formats [`conditions`](RationalFunction::conditions) as a single-line
    /// printable ASCII `condition_input` string with exact per-byte
    /// [`Context::charge_output`] accounting:
    ///
    /// - `"true"` when [`conditions`](RationalFunction::conditions) is empty;
    /// - `"<p_1> != 0"` when there is one condition;
    /// - `"and(<p_1> != 0, ..., <p_k> != 0)"` when there are two or more
    ///   conditions.
    ///
    /// Temporary storage is guarded by [`Context::mark`] and
    /// [`Context::restore`] so zero temporary [`Storage`] leaks on success or
    /// error. Exceeding `max_output_bytes` or `max_work`, or hitting
    /// cancellation or a deadline, fails with no partial output.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit` when `max_output_bytes`, `max_work`,
    /// `max_integer_bits`, `max_nodes`, or `max_storage_bytes` is exceeded,
    /// and `Cancelled` or `DeadlineExceeded` on request interruption.
    pub fn format_conditions(&self, context: &mut Context) -> Result<String> {
        format_condition_list(&self.variable, &self.conditions, context)
    }

    /// Computes the exact symbolic derivative $(p' q - p q') / q^2$ with
    /// respect to [`variable`](RationalFunction::variable), reduced via
    /// [`multimodular_gcd`] to a monic denominator (or $(0, 1)$ when the
    /// derivative is identically zero) while inheriting
    /// [`conditions`](RationalFunction::conditions) identically without adding
    /// composite $q^2$ conditions.
    ///
    /// Temporary storage is guarded by [`Context::mark`] and
    /// [`Context::restore`] so zero temporary [`Storage`] leaks on success or
    /// error.
    ///
    /// ```
    /// use kalyx::algebra::RationalFunction;
    /// use kalyx::coefficient::Rationals;
    /// use kalyx::context::CancelFlag;
    /// use kalyx::polynomial::PolynomialRing;
    /// use kalyx::{Context, Limits, parse};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// let ring = PolynomialRing::new(Rationals, "x", &mut context)?;
    /// let term = parse("1/(x - 1)^2", &mut context)?;
    /// let rf = RationalFunction::from_term(&ring, &term, &mut context)?;
    /// let drf = rf.derivative(&mut context)?;
    /// assert_eq!(drf.format_display(&mut context)?, "(-2)/(-1 + 3*x - 3*x^2 + x^3)");
    /// assert_eq!(drf.format_conditions(&mut context)?, rf.format_conditions(&mut context)?);
    /// # Ok::<(), kalyx::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// Returns `Fault(DivisionByZero)` if the stored denominator or any
    /// condition is zero; `ResourceLimit` when `max_work`, `max_integer_bits`,
    /// `max_exponent`, `max_nodes`, or `max_storage_bytes` is exceeded;
    /// `Cancelled` or `DeadlineExceeded` on request interruption; and
    /// `Fault(Internal)` on a broken internal invariant.
    pub fn derivative(&self, context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let result = self.derivative_inner(context);
        context.restore(mark);
        result
    }

    /// Inner worker for [`RationalFunction::derivative`].
    fn derivative_inner(&self, context: &mut Context) -> Result<Self> {
        let ring = PolynomialRing::new(Rationals, &self.variable, context)?;
        if self.denominator.is_zero() {
            return Err(division_by_zero("rational function denominator is zero"));
        }
        check_polynomial(&ring, &self.numerator, context)?;
        check_poly_coeff_bits(&self.numerator, context)?;
        check_polynomial(&ring, &self.denominator, context)?;
        check_poly_coeff_bits(&self.denominator, context)?;
        for condition in &self.conditions {
            if condition.is_zero() {
                return Err(division_by_zero("rational function condition is zero"));
            }
            check_polynomial(&ring, condition, context)?;
            check_poly_coeff_bits(condition, context)?;
        }

        let p_prime = ring.derivative(&self.numerator, context)?;
        let q_prime = ring.derivative(&self.denominator, context)?;
        let lhs = ring.multiply(&p_prime, &self.denominator, context)?;
        let rhs = ring.multiply(&self.numerator, &q_prime, context)?;
        let raw_num = ring.subtract(&lhs, &rhs, context)?;
        let raw_den = ring.multiply(&self.denominator, &self.denominator, context)?;

        let (num, den) = if raw_num.is_zero() {
            (ring.zero(context)?, ring.one(context)?)
        } else {
            normalize_monic_fraction(&ring, &raw_num, &raw_den, context)?
        };

        let conditions = self.conditions.clone();
        check_rational_function_storage(&ring, &num, &den, &conditions, context)?;
        Ok(Self {
            variable: self.variable.clone(),
            numerator: num,
            denominator: den,
            conditions,
        })
    }

    /// Evaluates this rational function at the exact rational `point`.
    ///
    /// Checks every preserved condition in
    /// [`conditions`](RationalFunction::conditions) first and rejects any root
    /// (both poles and removable holes) with `Fault(OutsideDomain)`. Temporary
    /// storage is guarded by [`Context::mark`] and [`Context::restore`] so zero
    /// temporary [`Storage`] leaks on success or error.
    ///
    /// ```
    /// use kalyx::algebra::RationalFunction;
    /// use kalyx::coefficient::Rationals;
    /// use kalyx::context::CancelFlag;
    /// use kalyx::number::Rational;
    /// use kalyx::polynomial::PolynomialRing;
    /// use kalyx::{Context, ErrorKind, FaultKind, Limits, parse};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// let ring = PolynomialRing::new(Rationals, "x", &mut context)?;
    /// let term = parse("(x^2 - 1)/(x - 1)", &mut context)?;
    /// let rf = RationalFunction::from_term(&ring, &term, &mut context)?;
    /// assert_eq!(rf.evaluate(&Rational::from(2_i64), &mut context)?, Rational::from(3_i64));
    /// let err = rf.evaluate(&Rational::from(1_i64), &mut context).unwrap_err();
    /// assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
    /// # Ok::<(), kalyx::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// Returns `Fault(OutsideDomain)` when `point` is a root of any preserved
    /// condition; `Fault(DivisionByZero)` if the stored denominator or any
    /// condition is zero; `ResourceLimit` when `max_work`, `max_integer_bits`,
    /// `max_exponent`, `max_nodes`, or `max_storage_bytes` is exceeded;
    /// `Cancelled` or `DeadlineExceeded` on request interruption; and
    /// `Fault(Internal)` on a broken internal invariant.
    pub fn evaluate(&self, point: &Rational, context: &mut Context) -> Result<Rational> {
        let mark = context.mark();
        let result = self.evaluate_inner(point, context);
        context.restore(mark);
        result
    }

    /// Inner worker for [`RationalFunction::evaluate`].
    fn evaluate_inner(&self, point: &Rational, context: &mut Context) -> Result<Rational> {
        context.charge(1)?;
        check_rational_bits(point, context)?;

        let ring = PolynomialRing::new(Rationals, &self.variable, context)?;
        if self.denominator.is_zero() {
            return Err(division_by_zero("rational function denominator is zero"));
        }
        check_polynomial(&ring, &self.numerator, context)?;
        check_poly_coeff_bits(&self.numerator, context)?;
        check_polynomial(&ring, &self.denominator, context)?;
        check_poly_coeff_bits(&self.denominator, context)?;
        for condition in &self.conditions {
            if condition.is_zero() {
                return Err(division_by_zero("rational function condition is zero"));
            }
            check_polynomial(&ring, condition, context)?;
            check_poly_coeff_bits(condition, context)?;
        }

        for condition in &self.conditions {
            if ring.evaluate(condition, point, context)?.is_zero() {
                return Err(Error::new(
                    FaultKind::OutsideDomain,
                    None,
                    "rational function is undefined at a domain condition root",
                ));
            }
        }

        let num_val = ring.evaluate(&self.numerator, point, context)?;
        let den_val = ring.evaluate(&self.denominator, point, context)?;
        num_val.divide(&den_val, context)
    }
}

/// One proper partial fraction term $n(x) / b(x)^e$ in a [`PartialFractions`]
/// decomposition, with $0 \le \deg n \lt \deg b$, monic irreducible
/// $b \in \mathbb{Q}[x]$ of degree $\ge 1$, and positive power $e \ge 1$.
///
/// Like [`Polynomial`], this type omits `PartialEq`, `Eq`, `Ord`, and `Hash`.
#[derive(Clone, Debug)]
pub struct PartialFractionTerm {
    numerator: Polynomial<Rationals>,
    denominator_base: Polynomial<Rationals>,
    power: u64,
}

impl PartialFractionTerm {
    /// The fraction with these fields, which
    /// [`PartialFractions::from_parts`] validates.
    pub(crate) const fn from_parts(
        numerator: Polynomial<Rationals>,
        denominator_base: Polynomial<Rationals>,
        power: u64,
    ) -> Self {
        Self {
            numerator,
            denominator_base,
            power,
        }
    }

    /// The nonzero proper numerator polynomial ($\deg n \lt \deg b$).
    #[must_use]
    pub const fn numerator(&self) -> &Polynomial<Rationals> {
        &self.numerator
    }

    /// The monic irreducible denominator base polynomial $b$ ($\deg b \ge 1$).
    #[must_use]
    pub const fn denominator_base(&self) -> &Polynomial<Rationals> {
        &self.denominator_base
    }

    /// The positive denominator power $e \ge 1$.
    #[must_use]
    pub const fn power(&self) -> u64 {
        self.power
    }
}

/// Exact partial fraction decomposition of a univariate [`RationalFunction`]
/// over $\mathbb{Q}$:
/// $$f(x) = q(x) + \sum_{i} \frac{n_i(x)}{b_i(x)^{e_i}},$$
/// where $q \in \mathbb{Q}[x]$ is the polynomial part, each $b_i$ is a monic
/// irreducible polynomial over $\mathbb{Q}$ of degree $\ge 1$, $e_i \ge 1$,
/// $n_i$ is nonzero with $\deg n_i \lt \deg b_i$, and terms are ordered by
/// ascending $\deg b_i$, canonical polynomial order on $b_i$, and ascending
/// power $e_i$.
///
/// Like [`Polynomial`], this type omits `PartialEq`, `Eq`, `Ord`, and `Hash`.
#[derive(Clone, Debug)]
pub struct PartialFractions {
    variable: Box<str>,
    polynomial: Polynomial<Rationals>,
    terms: Vec<PartialFractionTerm>,
    conditions: Vec<Polynomial<Rationals>>,
}

impl PartialFractions {
    /// The decomposition in `ring` with these fields, or `None` when there is
    /// none: the `terms` are not in canonical order, a base is reducible, the
    /// `conditions` are not in strictly ascending canonical order, or a base
    /// divides none of them. Every numerator is not 0 and of a smaller degree
    /// than its base; every power is at least 1; every base and every condition
    /// is monic and of degree at least 1.
    ///
    /// # Errors
    ///
    /// Those of [`factor_univariate`](super::factor_univariate) and of the
    /// divisions.
    pub(crate) fn from_parts(
        ring: &PolynomialRing<Rationals>,
        polynomial: Polynomial<Rationals>,
        terms: Vec<PartialFractionTerm>,
        conditions: Vec<Polynomial<Rationals>>,
        context: &mut Context,
    ) -> Result<Option<Self>> {
        let mut bases: Vec<&Polynomial<Rationals>> = Vec::new();
        let mut previous_power = 0;
        for term in &terms {
            let base = &term.denominator_base;
            let order = match bases.last() {
                Some(previous) => compare_canonical_polynomial(previous, base, context)?,
                None => Ordering::Less,
            };
            match order {
                Ordering::Less => {
                    if irreducible_factorization(ring, base, FACTOR_MAX_PRIMES, context)?.is_none()
                    {
                        return Ok(None);
                    }
                    bases.push(base);
                }
                Ordering::Equal if term.power > previous_power => {}
                Ordering::Equal | Ordering::Greater => return Ok(None),
            }
            previous_power = term.power;
        }
        if !are_ascending(&conditions, context)? {
            return Ok(None);
        }
        for base in bases {
            if !divides_one(ring, base, &conditions, context)? {
                return Ok(None);
            }
        }
        Ok(Some(Self {
            variable: Box::from(ring.variable()),
            polynomial,
            terms,
            conditions,
        }))
    }

    /// The variable name of the polynomial ring over which this decomposition
    /// was computed.
    #[must_use]
    pub fn variable(&self) -> &str {
        &self.variable
    }

    /// The polynomial quotient part $q(x)$.
    #[must_use]
    pub const fn polynomial(&self) -> &Polynomial<Rationals> {
        &self.polynomial
    }

    /// The proper partial fraction terms in canonical order.
    #[must_use]
    pub fn terms(&self) -> &[PartialFractionTerm] {
        &self.terms
    }

    /// The preserved denominator conditions carried over from the input
    /// [`RationalFunction`].
    #[must_use]
    pub fn conditions(&self) -> &[Polynomial<Rationals>] {
        &self.conditions
    }

    /// Reconstructs $q(x) + \sum_i n_i(x) / b_i(x)^{e_i}$ as a reduced
    /// [`RationalFunction`] with GCD reduction and monic denominator,
    /// retaining the exact [`conditions`](PartialFractions::conditions) without
    /// inventing composite-product conditions.
    ///
    /// # Errors
    ///
    /// Returns `Fault(DivisionByZero)` if a stored condition is zero,
    /// `ResourceLimit` when work, integer bit, exponent, node, or storage byte
    /// limits are exceeded, `Cancelled` or `DeadlineExceeded` on request
    /// interruption, and `Fault(Internal)` on a broken internal invariant.
    pub fn recompose(&self, context: &mut Context) -> Result<RationalFunction> {
        let ring = PolynomialRing::new(Rationals, &self.variable, context)?;
        check_polynomial(&ring, &self.polynomial, context)?;
        check_poly_coeff_bits(&self.polynomial, context)?;
        for condition in &self.conditions {
            if condition.is_zero() {
                return Err(division_by_zero("partial fractions condition is zero"));
            }
            check_polynomial(&ring, condition, context)?;
            check_poly_coeff_bits(condition, context)?;
        }

        let mut acc = WorkingRational {
            num: self.polynomial.clone(),
            den: ring.one(context)?,
            conditions: Vec::new(),
        };

        for entry in &self.terms {
            check_polynomial(&ring, &entry.numerator, context)?;
            check_poly_coeff_bits(&entry.numerator, context)?;
            check_polynomial(&ring, &entry.denominator_base, context)?;
            check_poly_coeff_bits(&entry.denominator_base, context)?;
            if entry.power == 0 || !entry.denominator_base.degree().is_some_and(|d| d >= 1) {
                return Err(internal(
                    "partial fraction term has non-positive base degree or power",
                ));
            }
            let den_pow = ring.power(&entry.denominator_base, entry.power, context)?;
            let (term_num, term_den) = if entry.numerator.is_zero() {
                (ring.zero(context)?, ring.one(context)?)
            } else {
                normalize_monic_fraction(&ring, &entry.numerator, &den_pow, context)?
            };
            let term_rat = WorkingRational {
                num: term_num,
                den: term_den,
                conditions: Vec::new(),
            };
            acc = add_working(&ring, acc, term_rat, context)?;
        }

        check_rational_function_storage(&ring, &acc.num, &acc.den, &self.conditions, context)?;
        Ok(RationalFunction {
            variable: self.variable.clone(),
            numerator: acc.num,
            denominator: acc.den,
            conditions: self.conditions.clone(),
        })
    }

    /// Formats the decomposition as a single-line printable ASCII string with
    /// exact per-byte [`Context::charge_output`] accounting:
    ///
    /// - `polynomial: <q>; terms: none` when [`terms`](PartialFractions::terms)
    ///   is empty;
    /// - `polynomial: <q>; terms: (<n_1>)/(<b_1>)^<e_1>, (<n_2>)/(<b_2>)^<e_2>, ...`
    ///   otherwise.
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
        let ring = PolynomialRing::new(Rationals, &self.variable, context)?;
        let poly_term = ring.to_term(&self.polynomial, context)?;

        context.charge_output(12)?;
        let mut out = String::from("polynomial: ");
        let poly_text = poly_term.display(context)?;
        out.push_str(&poly_text);
        context.charge_output(9)?;
        out.push_str("; terms: ");

        if self.terms.is_empty() {
            context.charge_output(4)?;
            out.push_str("none");
            return Ok(out);
        }

        let mut index = 0_usize;
        while index < self.terms.len() {
            if index > 0 {
                context.charge_output(2)?;
                out.push_str(", ");
            }
            let entry = &self.terms[index];
            let num_term = ring.to_term(&entry.numerator, context)?;
            let base_term = ring.to_term(&entry.denominator_base, context)?;
            context.charge_output(1)?;
            out.push('(');
            let num_text = num_term.display(context)?;
            out.push_str(&num_text);
            context.charge_output(3)?;
            out.push_str(")/(");
            let base_text = base_term.display(context)?;
            out.push_str(&base_text);
            let suffix_len = 2_u64.saturating_add(decimal_digits(entry.power));
            context.charge_output(suffix_len)?;
            let _ = write!(out, ")^{}", entry.power);
            index += 1;
        }

        Ok(out)
    }

    /// Formats [`conditions`](PartialFractions::conditions) as a single-line
    /// printable ASCII `condition_input` string with exact per-byte
    /// [`Context::charge_output`] accounting:
    ///
    /// - `"true"` when [`conditions`](PartialFractions::conditions) is empty;
    /// - `"<p_1> != 0"` when there is one condition;
    /// - `"and(<p_1> != 0, ..., <p_k> != 0)"` when there are two or more
    ///   conditions.
    ///
    /// Temporary storage is guarded by [`Context::mark`] and
    /// [`Context::restore`] so zero temporary [`Storage`] leaks on success or
    /// error. Exceeding `max_output_bytes` or `max_work`, or hitting
    /// cancellation or a deadline, fails with no partial output.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit` when `max_output_bytes`, `max_work`,
    /// `max_integer_bits`, `max_nodes`, or `max_storage_bytes` is exceeded,
    /// and `Cancelled` or `DeadlineExceeded` on request interruption.
    pub fn format_conditions(&self, context: &mut Context) -> Result<String> {
        format_condition_list(&self.variable, &self.conditions, context)
    }
}

/// Formats a canonical slice of monic positive-degree denominator conditions
/// as single-line printable ASCII `condition_input` inside a
/// [`Context::mark`]/[`Context::restore`] guard so zero temporary [`Storage`]
/// leaks on return or failure.
fn format_condition_list(
    variable: &str,
    conditions: &[Polynomial<Rationals>],
    context: &mut Context,
) -> Result<String> {
    let mark = context.mark();
    let result = format_condition_list_inner(variable, conditions, context);
    context.restore(mark);
    result
}

/// Inner worker for [`format_condition_list`].
fn format_condition_list_inner(
    variable: &str,
    conditions: &[Polynomial<Rationals>],
    context: &mut Context,
) -> Result<String> {
    if conditions.is_empty() {
        context.charge_output(4)?;
        return Ok(String::from("true"));
    }

    let ring = PolynomialRing::new(Rationals, variable, context)?;
    let is_truth_var = variable == "true" || variable == "false";
    let one = Rational::from(1_i64);
    let mut out = String::new();

    if conditions.len() >= 2 {
        context.charge_output(4)?;
        out.push_str("and(");
    }

    let mut index = 0_usize;
    while index < conditions.len() {
        if index > 0 {
            context.charge_output(2)?;
            out.push_str(", ");
        }
        let poly = &conditions[index];
        let term = ring.to_term(poly, context)?;
        let needs_parens = is_truth_var
            && poly.degrees().first().is_some_and(|&deg| deg >= 1)
            && poly.coefficients().first().is_some_and(|c| *c == one);
        if needs_parens {
            context.charge_output(1)?;
            out.push('(');
        }
        let poly_text = term.display(context)?;
        out.push_str(&poly_text);
        if needs_parens {
            context.charge_output(1)?;
            out.push(')');
        }
        context.charge_output(5)?;
        out.push_str(" != 0");
        index += 1;
    }

    if conditions.len() >= 2 {
        context.charge_output(1)?;
        out.push(')');
    }

    Ok(out)
}

/// Computes the exact partial fraction decomposition of `rational` over
/// $\mathbb{Q}$.
///
/// Splits `rational` into its Euclidean polynomial quotient and proper
/// remainder, factors the denominator via
/// [`factor_univariate`](super::factor_univariate), expands each primary
/// component in its $p_i$-adic basis, checks exact recomposition back to
/// `rational`, and validates aggregate storage at `LimitScope::Value`.
///
/// Propagates `Ok(Settled::State(MathState::NotApplicable))` untouched if
/// complete factorization of the denominator settles in a non-value state.
///
/// # Errors
///
/// Returns `Fault(DivisionByZero)` if `rational` violates nonzero denominator
/// or condition invariants; `ResourceLimit` when work, integer bit, exponent,
/// node, or storage byte limits are exceeded; `Cancelled` or
/// `DeadlineExceeded` on request interruption; and `Fault(Internal)` if
/// exact division, coprimality, $p_i$-adic exhaustion, or recomposition
/// self-checking fails.
pub fn partial_fractions(
    rational: &RationalFunction,
    context: &mut Context,
) -> Result<Settled<PartialFractions>> {
    partial_fractions_with_limits(
        rational,
        FACTOR_MAX_PRIMES,
        FACTOR_MAX_PRIME_MODULUS,
        context,
    )
}

/// Crate-internal entry point for [`partial_fractions`] forwarding explicit
/// prime bounds to [`factor_univariate_with_limits`].
pub(crate) fn partial_fractions_with_limits(
    rational: &RationalFunction,
    max_primes: u64,
    max_prime_modulus: u32,
    context: &mut Context,
) -> Result<Settled<PartialFractions>> {
    let ring = PolynomialRing::new(Rationals, &rational.variable, context)?;
    if rational.denominator.is_zero() {
        return Err(division_by_zero("rational function denominator is zero"));
    }
    check_polynomial(&ring, &rational.numerator, context)?;
    check_poly_coeff_bits(&rational.numerator, context)?;
    check_polynomial(&ring, &rational.denominator, context)?;
    check_poly_coeff_bits(&rational.denominator, context)?;
    for condition in &rational.conditions {
        if condition.is_zero() {
            return Err(division_by_zero("rational function condition is zero"));
        }
        check_polynomial(&ring, condition, context)?;
        check_poly_coeff_bits(condition, context)?;
    }

    let div = ring.divide_with_remainder(&rational.numerator, &rational.denominator, context)?;
    let polynomial = div.quotient().clone();
    let remainder = div.remainder().clone();

    if remainder.is_zero() || rational.denominator.degree() == Some(0) {
        let pf = PartialFractions {
            variable: rational.variable.clone(),
            polynomial,
            terms: Vec::new(),
            conditions: rational.conditions.clone(),
        };
        verify_recomposition(&pf, rational, context)?;
        check_partial_fractions_storage(&ring, &pf.polynomial, &pf.terms, &pf.conditions, context)?;
        return Ok(Settled::Value(pf));
    }

    let factorization = match factor_univariate_with_limits(
        &ring,
        &rational.denominator,
        max_primes,
        max_prime_modulus,
        context,
    )? {
        Settled::Value(fac) => fac,
        Settled::State(state) => return Ok(Settled::State(state)),
    };

    let factors = factorization.factors();
    if factors.is_empty() {
        return Err(internal(
            "positive-degree denominator factored with no irreducible factors",
        ));
    }

    let one_rat = Rational::from(1_i64);
    let mut terms = Vec::new();

    for entry in factors {
        let base = entry.factor();
        let mult = entry.multiplicity();
        if mult == 0 || !base.degree().is_some_and(|d| d >= 1) {
            return Err(internal(
                "irreducible denominator factor has invalid degree or multiplicity",
            ));
        }
        let p_pow = ring.power(base, mult, context)?;
        let cofactor = divide_exact_rational(&ring, &rational.denominator, &p_pow, context)?;

        let inv = if factors.len() == 1 {
            if !is_constant_one(&cofactor) {
                return Err(internal(
                    "single-factor denominator cofactor is not constant 1",
                ));
            }
            ring.one(context)?
        } else {
            let bezout = ring.extended_gcd(&cofactor, &p_pow, context)?;
            if bezout.gcd().degree() != Some(0) {
                return Err(internal(
                    "partial fraction cofactor and factor power are not coprime",
                ));
            }
            let Some(gcd_lc) = bezout.gcd().coefficients().first() else {
                return Err(internal("degree-0 bezout gcd has no coefficient"));
            };
            if *gcd_lc == one_rat {
                bezout.left().clone()
            } else {
                let scale = gcd_lc.inverse(context)?;
                let scale_poly = ring.constant(&scale, context)?;
                ring.multiply(bezout.left(), &scale_poly, context)?
            }
        };

        let prod = ring.multiply(&remainder, &inv, context)?;
        let mut digits = ring.remainder(&prod, &p_pow, context)?;
        let mut base_terms = Vec::new();
        let mut exp = mult;
        while exp >= 1 {
            context.charge(1)?;
            let step = ring.divide_with_remainder(&digits, base, context)?;
            let rem_digit = step.remainder();
            if !rem_digit.is_zero() {
                base_terms.push(PartialFractionTerm {
                    numerator: rem_digit.clone(),
                    denominator_base: base.clone(),
                    power: exp,
                });
            }
            digits = step.quotient().clone();
            exp -= 1;
        }
        if !digits.is_zero() {
            return Err(internal(
                "p-adic partial fraction expansion left a nonzero quotient",
            ));
        }
        base_terms.reverse();
        terms.extend(base_terms);
    }

    let pf = PartialFractions {
        variable: rational.variable.clone(),
        polynomial,
        terms,
        conditions: rational.conditions.clone(),
    };
    verify_recomposition(&pf, rational, context)?;
    check_partial_fractions_storage(&ring, &pf.polynomial, &pf.terms, &pf.conditions, context)?;
    Ok(Settled::Value(pf))
}

// ---------------------------------------------------------------------------
// Explicit-stack evaluation of Term -> WorkingRational

/// Intermediate reduced rational function carried on the explicit evaluation
/// stack: `gcd(num, den) == 1`, `den` monic nonzero, `(0, 1)` when `num == 0`,
/// and `conditions` monic, degree $\ge 1$, canonically sorted and deduplicated.
struct WorkingRational {
    num: Polynomial<Rationals>,
    den: Polynomial<Rationals>,
    conditions: Vec<Polynomial<Rationals>>,
}

/// One frame of the explicit heap stack in [`RationalFunction::from_term`].
enum RationalFrame {
    /// A term to enter.
    Enter(Term),
    /// A power waiting for the rational value of its base.
    Raise(i64),
    /// A product waiting for the rational value of `factors[index]`.
    Factor {
        product: Term,
        index: usize,
        total: WorkingRational,
    },
    /// A sum waiting for the rational value of `cores[index]`.
    Monomial {
        sum: Term,
        index: usize,
        total: WorkingRational,
    },
}

/// Explicit heap stack and single-slot result register for
/// [`RationalFunction::from_term`].
struct RationalEvaluation {
    stack: Vec<RationalFrame>,
    result: Option<WorkingRational>,
}

/// Walks `root` iteratively on a heap stack and returns its reduced rational
/// function and preserved conditions.
fn visit_term(
    ring: &PolynomialRing<Rationals>,
    root: &Term,
    context: &mut Context,
) -> Result<WorkingRational> {
    let mut eval = RationalEvaluation {
        stack: vec![RationalFrame::Enter(root.clone())],
        result: None,
    };
    while let Some(frame) = eval.stack.pop() {
        step_frame(ring, frame, &mut eval, context)?;
    }
    match eval.result {
        Some(value) => Ok(value),
        None => Err(internal("rational evaluation ended without a result")),
    }
}

/// Executes one stack frame of [`visit_term`].
fn step_frame(
    ring: &PolynomialRing<Rationals>,
    frame: RationalFrame,
    eval: &mut RationalEvaluation,
    context: &mut Context,
) -> Result<()> {
    match frame {
        RationalFrame::Enter(term) => enter_term(ring, &term, eval, context),
        RationalFrame::Raise(exponent) => raise_power(ring, exponent, eval, context),
        RationalFrame::Factor {
            product,
            index,
            total,
        } => next_factor(ring, product, index, total, eval, context),
        RationalFrame::Monomial { sum, index, total } => {
            next_monomial(ring, sum, index, total, eval, context)
        }
    }
}

/// Enters one term node: charges `NODE_CHARGE`, handles leaves, rejects
/// non-rational kinds, and opens composite frames.
fn enter_term(
    ring: &PolynomialRing<Rationals>,
    term: &Term,
    eval: &mut RationalEvaluation,
    context: &mut Context,
) -> Result<()> {
    context.charge(NODE_CHARGE)?;
    match term.kind() {
        TermKind::Number => {
            let Some(value) = term.as_number() else {
                return Err(internal("a number without a value"));
            };
            let num = ring.constant(value, context)?;
            let den = ring.one(context)?;
            deliver(
                eval,
                WorkingRational {
                    num,
                    den,
                    conditions: Vec::new(),
                },
            )
        }
        TermKind::Symbol => {
            let Some(name) = term.as_symbol() else {
                return Err(internal("a symbol without a name"));
            };
            let variable = ring.variable();
            context.charge(shorter(name.len(), variable.len()))?;
            if name.as_bytes() != variable.as_bytes() {
                return Err(Error::new(
                    FaultKind::UnknownSymbol,
                    None,
                    "a symbol other than the variable of the polynomial ring",
                ));
            }
            let num = ring.generator(context)?;
            let den = ring.one(context)?;
            deliver(
                eval,
                WorkingRational {
                    num,
                    den,
                    conditions: Vec::new(),
                },
            )
        }
        TermKind::Power => {
            let Some((base, exponent)) = term.as_power() else {
                return Err(internal("a power without a base"));
            };
            eval.stack.push(RationalFrame::Raise(exponent));
            eval.stack.push(RationalFrame::Enter(base.clone()));
            Ok(())
        }
        TermKind::Product => {
            let Some((coefficient, factors)) = term.as_product() else {
                return Err(internal("a product without factors"));
            };
            let Some(first) = factors.first() else {
                return Err(internal("a product without factors"));
            };
            let total = WorkingRational {
                num: ring.constant(coefficient, context)?,
                den: ring.one(context)?,
                conditions: Vec::new(),
            };
            eval.stack.push(RationalFrame::Factor {
                product: term.clone(),
                index: 0,
                total,
            });
            eval.stack.push(RationalFrame::Enter(first.clone()));
            Ok(())
        }
        TermKind::Sum => {
            let Some((constant, _, cores)) = term.as_sum() else {
                return Err(internal("a sum without monomials"));
            };
            let Some(first) = cores.first() else {
                return Err(internal("a sum without monomials"));
            };
            let total = WorkingRational {
                num: ring.constant(constant, context)?,
                den: ring.one(context)?,
                conditions: Vec::new(),
            };
            eval.stack.push(RationalFrame::Monomial {
                sum: term.clone(),
                index: 0,
                total,
            });
            eval.stack.push(RationalFrame::Enter(first.clone()));
            Ok(())
        }
        TermKind::Call => Err(Error::new(
            FaultKind::NotPolynomial,
            None,
            "a function call is not a rational function",
        )),
        TermKind::Constant => Err(Error::new(
            FaultKind::NotPolynomial,
            None,
            "a constant is not a rational function over the rationals",
        )),
        TermKind::Condition => Err(Error::new(
            FaultKind::NotPolynomial,
            None,
            "a condition is not a rational function",
        )),
    }
}

/// Applies an integer exponent to the evaluated base rational function.
fn raise_power(
    ring: &PolynomialRing<Rationals>,
    exponent: i64,
    eval: &mut RationalEvaluation,
    context: &mut Context,
) -> Result<()> {
    let mut base = take(eval)?;
    if exponent == 0 {
        let one = ring.one(context)?;
        return deliver(
            eval,
            WorkingRational {
                num: one.clone(),
                den: one,
                conditions: base.conditions,
            },
        );
    }

    if exponent > 0 {
        let k = exponent.unsigned_abs();
        let num = ring.power(&base.num, k, context)?;
        let den = if num.is_zero() {
            ring.one(context)?
        } else {
            ring.power(&base.den, k, context)?
        };
        return deliver(
            eval,
            WorkingRational {
                num,
                den,
                conditions: base.conditions,
            },
        );
    }

    // Negative exponent: safe for i64::MIN via unsigned_abs().
    let k = exponent.unsigned_abs();
    if base.num.is_zero() {
        return Err(division_by_zero("negative power of zero rational function"));
    }
    add_condition(ring, &mut base.conditions, &base.num, context)?;
    let raw_num = ring.power(&base.den, k, context)?;
    let raw_den = ring.power(&base.num, k, context)?;
    let (num, den) = make_monic_fraction(ring, raw_num, raw_den, context)?;
    deliver(
        eval,
        WorkingRational {
            num,
            den,
            conditions: base.conditions,
        },
    )
}

/// Combines one evaluated factor into a product, always evaluating all factors
/// even when the running numerator is zero.
fn next_factor(
    ring: &PolynomialRing<Rationals>,
    product: Term,
    index: usize,
    total: WorkingRational,
    eval: &mut RationalEvaluation,
    context: &mut Context,
) -> Result<()> {
    let factor = take(eval)?;
    let total = multiply_working(ring, total, factor, context)?;
    let next = index + 1;
    let following = match product.as_product() {
        Some((_, factors)) => factors.get(next).cloned(),
        None => return Err(internal("a product without factors")),
    };
    match following {
        Some(next_term) => {
            eval.stack.push(RationalFrame::Factor {
                product,
                index: next,
                total,
            });
            eval.stack.push(RationalFrame::Enter(next_term));
            Ok(())
        }
        None => deliver(eval, total),
    }
}

/// Combines one evaluated monomial core into a sum, always evaluating all
/// cores even when `coefficients[index] == 0`.
fn next_monomial(
    ring: &PolynomialRing<Rationals>,
    sum: Term,
    index: usize,
    total: WorkingRational,
    eval: &mut RationalEvaluation,
    context: &mut Context,
) -> Result<()> {
    let core = take(eval)?;
    let next = index + 1;
    let (coeff, following) = match sum.as_sum() {
        Some((_, coefficients, cores)) => match coefficients.get(index) {
            Some(c) => (c.clone(), cores.get(next).cloned()),
            None => return Err(internal("a monomial without a coefficient")),
        },
        None => return Err(internal("a sum without monomials")),
    };

    let monomial = if coeff.is_zero() {
        WorkingRational {
            num: ring.zero(context)?,
            den: ring.one(context)?,
            conditions: core.conditions,
        }
    } else if coeff == Rational::from(1_i64) {
        core
    } else {
        let scale = ring.constant(&coeff, context)?;
        let scaled_num = ring.multiply(&scale, &core.num, context)?;
        WorkingRational {
            num: scaled_num,
            den: core.den,
            conditions: core.conditions,
        }
    };

    let total = add_working(ring, total, monomial, context)?;
    match following {
        Some(next_core) => {
            eval.stack.push(RationalFrame::Monomial {
                sum,
                index: next,
                total,
            });
            eval.stack.push(RationalFrame::Enter(next_core));
            Ok(())
        }
        None => deliver(eval, total),
    }
}

/// Stores a finished subterm value into the single-slot result register.
fn deliver(eval: &mut RationalEvaluation, value: WorkingRational) -> Result<()> {
    match eval.result.replace(value) {
        None => Ok(()),
        Some(_) => Err(internal("a rational evaluation result that no frame took")),
    }
}

/// Reads the child result from the single-slot result register.
fn take(eval: &mut RationalEvaluation) -> Result<WorkingRational> {
    match eval.result.take() {
        Some(value) => Ok(value),
        None => Err(internal("a rational frame without the result of its child")),
    }
}

// ---------------------------------------------------------------------------
// Arithmetic, GCD reduction, condition management, and storage checks

/// Multiplies two reduced rational values with cross-reduction via
/// [`multimodular_gcd`], merging all conditions even when one numerator is zero.
fn multiply_working(
    ring: &PolynomialRing<Rationals>,
    left: WorkingRational,
    right: WorkingRational,
    context: &mut Context,
) -> Result<WorkingRational> {
    let conditions = merge_conditions(left.conditions, right.conditions, context)?;
    if left.num.is_zero() || right.num.is_zero() {
        return Ok(WorkingRational {
            num: ring.zero(context)?,
            den: ring.one(context)?,
            conditions,
        });
    }

    let (l_num, r_den) = reduce_pair(ring, &left.num, &right.den, context)?;
    let (r_num, l_den) = reduce_pair(ring, &right.num, &left.den, context)?;
    let raw_num = ring.multiply(&l_num, &r_num, context)?;
    let raw_den = ring.multiply(&l_den, &r_den, context)?;
    let (num, den) = make_monic_fraction(ring, raw_num, raw_den, context)?;
    Ok(WorkingRational {
        num,
        den,
        conditions,
    })
}

/// Adds two reduced rational values using `g = multimodular_gcd(d1, d2)`,
/// `d1' = d1 / g`, `d2' = d2 / g`, `(n1*d2' + n2*d1') / (d1*d2')`, reducing the
/// result via [`multimodular_gcd`] and merging all conditions.
fn add_working(
    ring: &PolynomialRing<Rationals>,
    left: WorkingRational,
    right: WorkingRational,
    context: &mut Context,
) -> Result<WorkingRational> {
    let conditions = merge_conditions(left.conditions, right.conditions, context)?;
    if left.num.is_zero() {
        return Ok(WorkingRational {
            num: right.num,
            den: right.den,
            conditions,
        });
    }
    if right.num.is_zero() {
        return Ok(WorkingRational {
            num: left.num,
            den: left.den,
            conditions,
        });
    }

    let g = multimodular_gcd(ring, &left.den, &right.den, context)?;
    let d1_prime = if g.degree() == Some(0) {
        left.den.clone()
    } else {
        divide_exact_rational(ring, &left.den, &g, context)?
    };
    let d2_prime = if g.degree() == Some(0) {
        right.den.clone()
    } else {
        divide_exact_rational(ring, &right.den, &g, context)?
    };

    let t1 = ring.multiply(&left.num, &d2_prime, context)?;
    let t2 = ring.multiply(&right.num, &d1_prime, context)?;
    let raw_num = ring.add(&t1, &t2, context)?;
    if raw_num.is_zero() {
        return Ok(WorkingRational {
            num: raw_num,
            den: ring.one(context)?,
            conditions,
        });
    }

    let raw_den = ring.multiply(&left.den, &d2_prime, context)?;
    let (num, den) = normalize_monic_fraction(ring, &raw_num, &raw_den, context)?;
    Ok(WorkingRational {
        num,
        den,
        conditions,
    })
}

/// Divides `a` and `b` by their [`multimodular_gcd`] when non-constant.
fn reduce_pair(
    ring: &PolynomialRing<Rationals>,
    a: &Polynomial<Rationals>,
    b: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<(Polynomial<Rationals>, Polynomial<Rationals>)> {
    let g = multimodular_gcd(ring, a, b, context)?;
    if g.degree() == Some(0) {
        return Ok((a.clone(), b.clone()));
    }
    let a_red = divide_exact_rational(ring, a, &g, context)?;
    let b_red = divide_exact_rational(ring, b, &g, context)?;
    Ok((a_red, b_red))
}

/// Reduces a nonzero numerator/denominator pair by [`multimodular_gcd`] and
/// scales both so the denominator is monic.
fn normalize_monic_fraction(
    ring: &PolynomialRing<Rationals>,
    numerator: &Polynomial<Rationals>,
    denominator: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<(Polynomial<Rationals>, Polynomial<Rationals>)> {
    let (num_red, den_red) = reduce_pair(ring, numerator, denominator, context)?;
    make_monic_fraction(ring, num_red, den_red, context)
}

/// Scales `(num, den)` by `lc(den)^{-1}` so `den` is monic.
fn make_monic_fraction(
    ring: &PolynomialRing<Rationals>,
    num: Polynomial<Rationals>,
    den: Polynomial<Rationals>,
    context: &mut Context,
) -> Result<(Polynomial<Rationals>, Polynomial<Rationals>)> {
    let Some(lc) = den.coefficients().last() else {
        return Err(internal("nonzero rational denominator has no leading term"));
    };
    if *lc == Rational::from(1_i64) {
        return Ok((num, den));
    }
    let inv_lc = lc.inverse(context)?;
    let inv_poly = ring.constant(&inv_lc, context)?;
    let scaled_num = ring.multiply(&num, &inv_poly, context)?;
    let monic_den = ring.monic(&den, context)?;
    Ok((scaled_num, monic_den))
}

/// Exact polynomial division in $\mathbb{Q}[x]$, reporting `Fault(Internal)` on
/// any nonzero remainder.
fn divide_exact_rational(
    ring: &PolynomialRing<Rationals>,
    dividend: &Polynomial<Rationals>,
    divisor: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<Polynomial<Rationals>> {
    let div = ring.divide_with_remainder(dividend, divisor, context)?;
    if !div.remainder().is_zero() {
        return Err(internal(
            "exact rational polynomial division left remainder",
        ));
    }
    Ok(div.quotient().clone())
}

/// Records `candidate` into a canonically sorted, deduplicated list of monic
/// positive-degree denominator conditions:
/// - identically zero -> `Err(FaultKind::DivisionByZero)`;
/// - degree `0` -> omitted;
/// - degree $\ge 1$ -> normalized via `ring.monic`, inserted sorted by
///   [`compare_canonical_polynomial`], and deduplicated.
fn add_condition(
    ring: &PolynomialRing<Rationals>,
    conditions: &mut Vec<Polynomial<Rationals>>,
    candidate: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<()> {
    if candidate.is_zero() {
        return Err(division_by_zero("rational function condition is zero"));
    }
    if candidate.degree() == Some(0) {
        return Ok(());
    }
    let monic = ring.monic(candidate, context)?;
    let mut index = 0_usize;
    while index < conditions.len() {
        context.charge(1)?;
        match compare_canonical_polynomial(&conditions[index], &monic, context)? {
            Ordering::Less => {
                index += 1;
            }
            Ordering::Equal => {
                return Ok(());
            }
            Ordering::Greater => {
                conditions.insert(index, monic);
                return Ok(());
            }
        }
    }
    conditions.push(monic);
    Ok(())
}

/// Whether `conditions` are in strictly ascending canonical order.
fn are_ascending(conditions: &[Polynomial<Rationals>], context: &mut Context) -> Result<bool> {
    for pair in conditions.windows(2) {
        if compare_canonical_polynomial(&pair[0], &pair[1], context)? != Ordering::Less {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether `base` divides one of `conditions`.
fn divides_one(
    ring: &PolynomialRing<Rationals>,
    base: &Polynomial<Rationals>,
    conditions: &[Polynomial<Rationals>],
    context: &mut Context,
) -> Result<bool> {
    for condition in conditions {
        if ring.remainder(condition, base, context)?.is_zero() {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Merges two canonically sorted, deduplicated lists of monic positive-degree
/// conditions in linear time.
fn merge_conditions(
    left: Vec<Polynomial<Rationals>>,
    right: Vec<Polynomial<Rationals>>,
    context: &mut Context,
) -> Result<Vec<Polynomial<Rationals>>> {
    if left.is_empty() {
        return Ok(right);
    }
    if right.is_empty() {
        return Ok(left);
    }

    let mut merged = Vec::with_capacity(left.len().saturating_add(right.len()));
    let mut li = 0_usize;
    let mut ri = 0_usize;

    while li < left.len() && ri < right.len() {
        context.charge(1)?;
        match compare_canonical_polynomial(&left[li], &right[ri], context)? {
            Ordering::Less => {
                merged.push(left[li].clone());
                li += 1;
            }
            Ordering::Greater => {
                merged.push(right[ri].clone());
                ri += 1;
            }
            Ordering::Equal => {
                merged.push(left[li].clone());
                li += 1;
                ri += 1;
            }
        }
    }
    while li < left.len() {
        context.charge(1)?;
        merged.push(left[li].clone());
        li += 1;
    }
    while ri < right.len() {
        context.charge(1)?;
        merged.push(right[ri].clone());
        ri += 1;
    }

    Ok(merged)
}

/// Verifies that `pf.recompose(context)` matches `expected` in variable,
/// numerator, denominator, and preserved conditions.
fn verify_recomposition(
    pf: &PartialFractions,
    expected: &RationalFunction,
    context: &mut Context,
) -> Result<()> {
    let recomposed = pf.recompose(context)?;
    if recomposed.variable() != expected.variable()
        || !rational_polys_equal(recomposed.numerator(), expected.numerator())
        || !rational_polys_equal(recomposed.denominator(), expected.denominator())
        || !conditions_equal(recomposed.conditions(), expected.conditions())
    {
        return Err(internal(
            "partial fractions recomposition did not match input rational function",
        ));
    }
    Ok(())
}

/// Structural equality on two canonically ordered condition slices.
fn conditions_equal(left: &[Polynomial<Rationals>], right: &[Polynomial<Rationals>]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut index = 0_usize;
    while index < left.len() {
        if !rational_polys_equal(&left[index], &right[index]) {
            return false;
        }
        index += 1;
    }
    true
}

/// Returns `true` iff `poly` is the constant polynomial `1`.
fn is_constant_one(poly: &Polynomial<Rationals>) -> bool {
    poly.degrees() == [0] && poly.coefficients() == [Rational::from(1_i64)]
}

/// Smaller of two byte lengths as work units for symbol name comparison.
const fn shorter(left: usize, right: usize) -> u64 {
    if left < right {
        left as u64
    } else {
        right as u64
    }
}

/// Builds a `FaultKind::DivisionByZero` error without a span.
fn division_by_zero(message: &'static str) -> Error {
    Error::new(FaultKind::DivisionByZero, None, message)
}

/// Checks aggregate storage of a [`RationalFunction`] at `LimitScope::Value`.
fn check_rational_function_storage(
    ring: &PolynomialRing<Rationals>,
    numerator: &Polynomial<Rationals>,
    denominator: &Polynomial<Rationals>,
    conditions: &[Polynomial<Rationals>],
    context: &Context,
) -> Result<()> {
    let num_s = ring.storage(numerator);
    let den_s = ring.storage(denominator);
    let mut nodes = num_s.nodes.checked_add(den_s.nodes);
    let mut bytes = num_s.bytes.checked_add(den_s.bytes);

    for cond in conditions {
        let cond_s = ring.storage(cond);
        nodes = nodes.and_then(|n| n.checked_add(cond_s.nodes));
        bytes = bytes.and_then(|b| b.checked_add(cond_s.bytes));
    }

    check_aggregate_storage(nodes, bytes, context)
}

/// Checks aggregate storage of a [`PartialFractions`] at `LimitScope::Value`.
/// When every part is empty, the name of the variable is counted by itself.
fn check_partial_fractions_storage(
    ring: &PolynomialRing<Rationals>,
    polynomial: &Polynomial<Rationals>,
    terms: &[PartialFractionTerm],
    conditions: &[Polynomial<Rationals>],
    context: &Context,
) -> Result<()> {
    let poly_s = ring.storage(polynomial);
    let mut nodes = Some(poly_s.nodes);
    let mut bytes = Some(poly_s.bytes);
    if polynomial.is_zero() && terms.is_empty() && conditions.is_empty() {
        bytes = bytes.and_then(|b| b.checked_add(ring.variable().len() as u64));
    }

    for entry in terms {
        let num_s = ring.storage(&entry.numerator);
        let base_s = ring.storage(&entry.denominator_base);
        let power_bytes = bit_length(entry.power).saturating_add(4);
        nodes = nodes
            .and_then(|n| n.checked_add(num_s.nodes))
            .and_then(|n| n.checked_add(base_s.nodes))
            .and_then(|n| n.checked_add(1));
        bytes = bytes
            .and_then(|b| b.checked_add(num_s.bytes))
            .and_then(|b| b.checked_add(base_s.bytes))
            .and_then(|b| b.checked_add(power_bytes));
    }

    for cond in conditions {
        let cond_s = ring.storage(cond);
        nodes = nodes.and_then(|n| n.checked_add(cond_s.nodes));
        bytes = bytes.and_then(|b| b.checked_add(cond_s.bytes));
    }

    check_aggregate_storage(nodes, bytes, context)
}

/// Checks a checked `(nodes, bytes)` total against `LimitScope::Value`,
/// reporting an overflow via `check_bound_at`.
fn check_aggregate_storage(
    nodes: Option<u64>,
    bytes: Option<u64>,
    context: &Context,
) -> Result<()> {
    match (nodes, bytes) {
        (Some(n), Some(b)) => context.check_storage(Storage::new(n, b), LimitScope::Value),
        (None, _) => context.check_bound_at(LimitField::Nodes, None, None),
        (Some(n), None) => {
            context.check_storage(Storage::new(n, 0), LimitScope::Value)?;
            context.check_bound_at(LimitField::StorageBytes, None, None)
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::coefficient::Rationals;
    use crate::context::{CancelFlag, StorageCost};
    use crate::number::Rational;
    use crate::polynomial::PolynomialRing;
    use crate::term::Term;
    use crate::{
        Context, ErrorKind, FaultKind, LimitField, LimitId, Limits, MathState, Settled, parse,
    };

    use super::{
        FACTOR_MAX_PRIME_MODULUS, PartialFractions, RationalFunction,
        check_partial_fractions_storage, partial_fractions, partial_fractions_with_limits,
        rational_polys_equal,
    };

    fn default_ctx() -> Context {
        Context::new(Limits::new(), CancelFlag::new())
    }

    #[test]
    fn partial_fractions_without_any_part_count_the_name() {
        let mut ctx = default_ctx();
        let ring = PolynomialRing::new(Rationals, "abc", &mut ctx).unwrap();
        let zero = ring.zero(&mut ctx).unwrap();
        let rational =
            RationalFunction::from_term(&ring, &parse("0", &mut ctx).unwrap(), &mut ctx).unwrap();
        let fractions = partial_fractions(&rational, &mut ctx)
            .unwrap()
            .into_value()
            .unwrap();
        let cost = StorageCost::storage(&fractions);
        assert_eq!((cost.nodes, cost.bytes), (1, 4 + 3));
        for (bytes, accepted) in [(cost.bytes, true), (cost.bytes - 1, false)] {
            let limits = Limits::new().with_max_storage_bytes(bytes);
            let context = Context::new(limits, CancelFlag::new());
            let checked = check_partial_fractions_storage(&ring, &zero, &[], &[], &context);
            assert_eq!(checked.is_ok(), accepted, "{bytes}");
        }
    }

    fn expand_poly(
        ring: &PolynomialRing<Rationals>,
        src: &str,
        ctx: &mut Context,
    ) -> crate::polynomial::Polynomial<Rationals> {
        let term = parse(src, ctx).expect("parse polynomial");
        ring.expand(&term, ctx).expect("expand polynomial")
    }

    #[test]
    fn from_polynomials_reduces_normalizes_and_preserves_conditions() {
        let mut ctx = default_ctx();
        let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

        // Removable hole (x - 1) and extra unnormalized/duplicate/constant conditions.
        let num = expand_poly(&ring, "2*x^2 - 2", &mut ctx);
        let den = expand_poly(&ring, "4*x - 4", &mut ctx);
        let cond_dup = expand_poly(&ring, "3*x - 3", &mut ctx);
        let cond_const = expand_poly(&ring, "7", &mut ctx);
        let cond_other = expand_poly(&ring, "2*x - 22", &mut ctx);

        let rat = RationalFunction::from_polynomials(
            &ring,
            &num,
            &den,
            &[cond_dup, cond_const, cond_other],
            &mut ctx,
        )
        .unwrap();

        let expected_num = expand_poly(&ring, "1/2*x + 1/2", &mut ctx);
        let expected_den = expand_poly(&ring, "1", &mut ctx);
        let expected_c0 = expand_poly(&ring, "x - 11", &mut ctx);
        let expected_c1 = expand_poly(&ring, "x - 1", &mut ctx);

        assert_eq!(rat.variable(), "x");
        assert!(rational_polys_equal(rat.numerator(), &expected_num));
        assert!(rational_polys_equal(rat.denominator(), &expected_den));
        assert_eq!(rat.conditions().len(), 2);
        assert!(rational_polys_equal(&rat.conditions()[0], &expected_c0));
        assert!(rational_polys_equal(&rat.conditions()[1], &expected_c1));

        // Zero numerator stores (0, 1) while retaining denominator condition.
        let zero = ring.zero(&mut ctx).unwrap();
        let rat_zero =
            RationalFunction::from_polynomials(&ring, &zero, &den, &[], &mut ctx).unwrap();
        assert!(rat_zero.numerator().is_zero());
        assert!(rational_polys_equal(rat_zero.denominator(), &expected_den));
        assert_eq!(rat_zero.conditions().len(), 1);
        assert!(rational_polys_equal(
            &rat_zero.conditions()[0],
            &expected_c1
        ));

        // Zero denominator or zero condition fails with DivisionByZero.
        let err_den =
            RationalFunction::from_polynomials(&ring, &num, &zero, &[], &mut ctx).unwrap_err();
        assert_eq!(err_den.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));
        let err_cond =
            RationalFunction::from_polynomials(&ring, &num, &den, &[zero], &mut ctx).unwrap_err();
        assert_eq!(err_cond.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));
    }

    #[test]
    fn from_term_preserves_witnesses_and_rejects_invalid_inputs() {
        let mut ctx = default_ctx();
        let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

        let expected_x_minus_3 = expand_poly(&ring, "x - 3", &mut ctx);
        let expected_one = expand_poly(&ring, "1", &mut ctx);

        // 0 * (x - 3)^(-1) retains condition x - 3.
        let t_zero_mul = parse("0 * (1 / (x - 3))", &mut ctx).unwrap();
        let r_zero_mul = RationalFunction::from_term(&ring, &t_zero_mul, &mut ctx).unwrap();
        assert!(r_zero_mul.numerator().is_zero());
        assert!(rational_polys_equal(
            r_zero_mul.denominator(),
            &expected_one
        ));
        assert_eq!(r_zero_mul.conditions().len(), 1);
        assert!(rational_polys_equal(
            &r_zero_mul.conditions()[0],
            &expected_x_minus_3
        ));

        // ((x - 3)^(-1))^0 retains condition x - 3 and evaluates to 1.
        let t_zero_pow = parse("(1 / (x - 3))^0", &mut ctx).unwrap();
        let r_zero_pow = RationalFunction::from_term(&ring, &t_zero_pow, &mut ctx).unwrap();
        assert!(rational_polys_equal(r_zero_pow.numerator(), &expected_one));
        assert!(rational_polys_equal(
            r_zero_pow.denominator(),
            &expected_one
        ));
        assert_eq!(r_zero_pow.conditions().len(), 1);
        assert!(rational_polys_equal(
            &r_zero_pow.conditions()[0],
            &expected_x_minus_3
        ));

        // 1/(x - 3) - 1/(x - 3) retains condition x - 3 and evaluates to 0.
        let t_cancel_sum = parse("1/(x - 3) - 1/(x - 3)", &mut ctx).unwrap();
        let r_cancel_sum = RationalFunction::from_term(&ring, &t_cancel_sum, &mut ctx).unwrap();
        assert!(r_cancel_sum.numerator().is_zero());
        assert_eq!(r_cancel_sum.conditions().len(), 1);
        assert!(rational_polys_equal(
            &r_cancel_sum.conditions()[0],
            &expected_x_minus_3
        ));

        // Cancelling to zero under a negative power fails with DivisionByZero.
        let t_div_zero = parse("((x^2 - 1)/(x - 1) - (x + 1))^(-1)", &mut ctx).unwrap();
        let err_div_zero = RationalFunction::from_term(&ring, &t_div_zero, &mut ctx).unwrap_err();
        assert_eq!(
            err_div_zero.kind(),
            ErrorKind::Fault(FaultKind::DivisionByZero)
        );

        // Unknown symbol and non-rational kinds fail cleanly.
        let t_unknown = parse("1/(y - 1)", &mut ctx).unwrap();
        assert_eq!(
            RationalFunction::from_term(&ring, &t_unknown, &mut ctx)
                .unwrap_err()
                .kind(),
            ErrorKind::Fault(FaultKind::UnknownSymbol)
        );
        let t_const = parse("pi / x", &mut ctx).unwrap();
        assert_eq!(
            RationalFunction::from_term(&ring, &t_const, &mut ctx)
                .unwrap_err()
                .kind(),
            ErrorKind::Fault(FaultKind::NotPolynomial)
        );
        let t_call = parse("sin(x) / x", &mut ctx).unwrap();
        assert_eq!(
            RationalFunction::from_term(&ring, &t_call, &mut ctx)
                .unwrap_err()
                .kind(),
            ErrorKind::Fault(FaultKind::NotPolynomial)
        );

        // Extreme negative exponents are handled safely without overflow:
        // Term::power admits -i64::MAX under wide max_exponent; from_term under
        // default max_exponent rejects it cleanly with ResourceLimit(Exponent).
        let mut wide_ctx =
            Context::new(Limits::new().with_max_exponent(u64::MAX), CancelFlag::new());
        let x_term = Term::symbol("x", &mut wide_ctx).unwrap();
        let huge_neg_pow = x_term.power(-i64::MAX, &mut wide_ctx).unwrap();
        let err_huge = RationalFunction::from_term(&ring, &huge_neg_pow, &mut ctx).unwrap_err();
        assert_eq!(err_huge.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err_huge.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Exponent)
        );

        // Also test raise_power directly with i64::MIN to ensure unsigned_abs()
        // avoids signed negation overflow.
        let mut eval = super::RationalEvaluation {
            stack: Vec::new(),
            result: Some(super::WorkingRational {
                num: ring.generator(&mut ctx).unwrap(),
                den: ring.one(&mut ctx).unwrap(),
                conditions: Vec::new(),
            }),
        };
        let err_min = super::raise_power(&ring, i64::MIN, &mut eval, &mut ctx).unwrap_err();
        assert_eq!(err_min.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err_min.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Exponent)
        );
    }

    #[test]
    fn partial_fractions_decomposes_recompose_and_propagates_not_applicable() {
        let mut ctx = default_ctx();
        let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

        let term = parse(
            "(((1)*x^0+(1/2)*x^1)+(1)/(x-1)^1+(2)/(x-1)^2+((-1)*x+1)/(x^2+1)^1)*(x-11)/(x-11)",
            &mut ctx,
        )
        .unwrap();
        let rat = RationalFunction::from_term(&ring, &term, &mut ctx).unwrap();
        let pf = partial_fractions(&rat, &mut ctx)
            .unwrap()
            .into_value()
            .unwrap();

        let expected_poly = expand_poly(&ring, "1 + 1/2*x", &mut ctx);
        assert!(rational_polys_equal(pf.polynomial(), &expected_poly));
        assert_eq!(pf.terms().len(), 3);
        assert_eq!(pf.terms()[0].power(), 1);
        assert_eq!(pf.terms()[1].power(), 2);
        assert_eq!(pf.terms()[2].power(), 1);
        assert_eq!(pf.conditions().len(), rat.conditions().len());

        let recomposed = pf.recompose(&mut ctx).unwrap();
        assert!(rational_polys_equal(
            recomposed.numerator(),
            rat.numerator()
        ));
        assert!(rational_polys_equal(
            recomposed.denominator(),
            rat.denominator()
        ));
        assert_eq!(recomposed.conditions().len(), rat.conditions().len());

        // Propagate Settled::State(MathState::NotApplicable) from factorization.
        let one = ring.one(&mut ctx).unwrap();
        let quintic = expand_poly(&ring, "x^5 - 2", &mut ctx);
        let rat_q =
            RationalFunction::from_polynomials(&ring, &one, &quintic, &[], &mut ctx).unwrap();
        let settled =
            partial_fractions_with_limits(&rat_q, 4, FACTOR_MAX_PRIME_MODULUS, &mut ctx).unwrap();
        assert!(matches!(settled, Settled::State(MathState::NotApplicable)));
    }

    #[test]
    fn display_grammars_and_exact_output_byte_accounting() {
        let mut ctx = default_ctx();
        let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

        // Unit denominator displays as `<num>`.
        let t_poly = parse("(x^2 - 1)/(x - 1)", &mut ctx).unwrap();
        let r_poly = RationalFunction::from_term(&ring, &t_poly, &mut ctx).unwrap();
        let mut disp_ctx = default_ctx();
        let text_poly = r_poly.format_display(&mut disp_ctx).unwrap();
        assert!(
            text_poly == "1 + x",
            "unexpected unit-denominator display len={}",
            text_poly.len()
        );
        assert_eq!(disp_ctx.output_used(), text_poly.len() as u64);

        // Non-unit denominator displays as `(<num>)/(<den>)`.
        let t_frac = parse("1/(x - 1)", &mut ctx).unwrap();
        let r_frac = RationalFunction::from_term(&ring, &t_frac, &mut ctx).unwrap();
        let mut disp_ctx = default_ctx();
        let text_frac = r_frac.format_display(&mut disp_ctx).unwrap();
        assert!(
            text_frac == "(1)/(-1 + x)",
            "unexpected fraction display len={}",
            text_frac.len()
        );
        assert_eq!(disp_ctx.output_used(), text_frac.len() as u64);

        // Exact output boundary: one byte short fails with ResourceLimit(OutputBytes).
        let mut tight_ctx = Context::new(
            Limits::new().with_max_output_bytes(text_frac.len() as u64 - 1),
            CancelFlag::new(),
        );
        let err = r_frac.format_display(&mut tight_ctx).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::OutputBytes)
        );

        // PartialFractions display with empty terms.
        let pf_empty = partial_fractions(&r_poly, &mut ctx)
            .unwrap()
            .into_value()
            .unwrap();
        let mut disp_ctx = default_ctx();
        let text_empty = pf_empty.format_display(&mut disp_ctx).unwrap();
        assert!(
            text_empty == "polynomial: 1 + x; terms: none",
            "unexpected empty partial-fractions display len={}",
            text_empty.len()
        );
        assert_eq!(disp_ctx.output_used(), text_empty.len() as u64);

        // PartialFractions display with non-empty terms.
        let t_pf = parse("(2*x + 3)/(x - 1)^2", &mut ctx).unwrap();
        let r_pf = RationalFunction::from_term(&ring, &t_pf, &mut ctx).unwrap();
        let pf: PartialFractions = partial_fractions(&r_pf, &mut ctx)
            .unwrap()
            .into_value()
            .unwrap();
        let mut disp_ctx = default_ctx();
        let text_pf = pf.format_display(&mut disp_ctx).unwrap();
        assert!(
            text_pf == "polynomial: 0; terms: (2)/(-1 + x)^1, (5)/(-1 + x)^2",
            "unexpected partial-fractions display len={}",
            text_pf.len()
        );
        assert_eq!(disp_ctx.output_used(), text_pf.len() as u64);

        // Exact output boundary on PartialFractions::format_display.
        let mut tight_pf = Context::new(
            Limits::new().with_max_output_bytes(text_pf.len() as u64 - 1),
            CancelFlag::new(),
        );
        let err_pf = pf.format_display(&mut tight_pf).unwrap_err();
        assert_eq!(err_pf.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err_pf.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::OutputBytes)
        );
    }

    #[test]
    fn from_term_handles_deep_nesting_without_stack_overflow() {
        let handle = std::thread::Builder::new()
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                let iterations = 200_u64;
                let mut ctx = Context::new(
                    Limits::new()
                        .with_max_depth(2 * iterations + 16)
                        .with_max_work(50_000_000)
                        .with_max_nodes(1_000_000)
                        .with_max_storage_bytes(64 * 1024 * 1024),
                    CancelFlag::new(),
                );
                let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
                let x = Term::symbol("x", &mut ctx).unwrap();
                let one = Term::number(Rational::from(1_i64), &mut ctx).unwrap();
                let mut current = x;
                for _ in 0..iterations {
                    let inv = current.power(-1, &mut ctx).unwrap();
                    current = Term::sum(&[one.clone(), inv], &mut ctx).unwrap();
                }
                assert!(current.depth() > 256);
                let rat = RationalFunction::from_term(&ring, &current, &mut ctx).unwrap();
                assert!(!rat.numerator().is_zero());
                assert!(!rat.denominator().is_zero());
            })
            .expect("spawn depth test thread");
        handle.join().expect("depth test thread panicked");
    }

    #[test]
    fn verify_recomposition_rejects_tampered_partial_fractions_with_internal() {
        let mut ctx = default_ctx();
        let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
        let term = parse("(2*x + 3)/(x - 1)^2", &mut ctx).unwrap();
        let rf = RationalFunction::from_term(&ring, &term, &mut ctx).unwrap();
        let mut pf = partial_fractions(&rf, &mut ctx)
            .unwrap()
            .into_value()
            .unwrap();
        pf.polynomial = ring.one(&mut ctx).unwrap();
        let err = super::verify_recomposition(&pf, &rf, &mut ctx).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Internal));
    }

    #[test]
    fn format_conditions_emits_valid_condition_input_and_charges_exact_bytes() {
        let mut ctx = default_ctx();
        let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

        // Empty conditions -> "true" (4 bytes).
        let t_empty = parse("x^2 + 1", &mut ctx).unwrap();
        let rf_empty = RationalFunction::from_term(&ring, &t_empty, &mut ctx).unwrap();
        let pf_empty = partial_fractions(&rf_empty, &mut ctx)
            .unwrap()
            .into_value()
            .unwrap();
        for kind_idx in 0..2 {
            let mut c = default_ctx();
            let text = if kind_idx == 0 {
                rf_empty.format_conditions(&mut c).unwrap()
            } else {
                pf_empty.format_conditions(&mut c).unwrap()
            };
            assert!(
                text == "true",
                "unexpected empty condition len={}",
                text.len()
            );
            assert_eq!(c.output_used(), 4);
            assert_eq!(c.retained(), crate::context::Storage::ZERO);
            let mut parse_ctx = default_ctx();
            assert!(crate::syntax::parse_condition(&text, &mut parse_ctx).is_ok());

            let mut tight = Context::new(Limits::new().with_max_output_bytes(3), CancelFlag::new());
            let err = if kind_idx == 0 {
                rf_empty.format_conditions(&mut tight).unwrap_err()
            } else {
                pf_empty.format_conditions(&mut tight).unwrap_err()
            };
            assert_eq!(err.kind(), ErrorKind::ResourceLimit);
            assert_eq!(
                err.exceeded().unwrap().id(),
                &LimitId::Field(LimitField::OutputBytes)
            );
            assert_eq!(tight.retained(), crate::context::Storage::ZERO);
        }

        // Single condition -> "-1 + x != 0".
        let t_one = parse("1/(x - 1)", &mut ctx).unwrap();
        let rf_one = RationalFunction::from_term(&ring, &t_one, &mut ctx).unwrap();
        let pf_one = partial_fractions(&rf_one, &mut ctx)
            .unwrap()
            .into_value()
            .unwrap();
        for kind_idx in 0..2 {
            let mut c = default_ctx();
            let text = if kind_idx == 0 {
                rf_one.format_conditions(&mut c).unwrap()
            } else {
                pf_one.format_conditions(&mut c).unwrap()
            };
            assert!(
                text == "-1 + x != 0",
                "unexpected single condition len={}",
                text.len()
            );
            assert!(text.bytes().all(|b| (0x20..0x7f).contains(&b)));
            assert_eq!(c.output_used(), text.len() as u64);
            assert_eq!(c.retained(), crate::context::Storage::ZERO);
            let mut parse_ctx = default_ctx();
            assert!(crate::syntax::parse_condition(&text, &mut parse_ctx).is_ok());

            let mut exact = Context::new(
                Limits::new().with_max_output_bytes(text.len() as u64),
                CancelFlag::new(),
            );
            let exact_text = if kind_idx == 0 {
                rf_one.format_conditions(&mut exact).unwrap()
            } else {
                pf_one.format_conditions(&mut exact).unwrap()
            };
            assert!(exact_text == text, "exact limit mismatch");
            assert_eq!(exact.retained(), crate::context::Storage::ZERO);

            let mut tight = Context::new(
                Limits::new().with_max_output_bytes(text.len() as u64 - 1),
                CancelFlag::new(),
            );
            let err = if kind_idx == 0 {
                rf_one.format_conditions(&mut tight).unwrap_err()
            } else {
                pf_one.format_conditions(&mut tight).unwrap_err()
            };
            assert_eq!(err.kind(), ErrorKind::ResourceLimit);
            assert_eq!(
                err.exceeded().unwrap().id(),
                &LimitId::Field(LimitField::OutputBytes)
            );
            assert_eq!(tight.retained(), crate::context::Storage::ZERO);
        }

        // Multiple conditions -> "and(-11 + x != 0, -1 + x != 0)".
        let t_multi = parse("(x - 11)/(x - 11) + 1/(x - 1)", &mut ctx).unwrap();
        let rf_multi = RationalFunction::from_term(&ring, &t_multi, &mut ctx).unwrap();
        let pf_multi = partial_fractions(&rf_multi, &mut ctx)
            .unwrap()
            .into_value()
            .unwrap();
        for kind_idx in 0..2 {
            let mut c = default_ctx();
            let text = if kind_idx == 0 {
                rf_multi.format_conditions(&mut c).unwrap()
            } else {
                pf_multi.format_conditions(&mut c).unwrap()
            };
            assert!(
                text == "and(-11 + x != 0, -1 + x != 0)",
                "unexpected multi condition len={}",
                text.len()
            );
            assert!(text.bytes().all(|b| (0x20..0x7f).contains(&b)));
            assert_eq!(c.output_used(), text.len() as u64);
            assert_eq!(c.retained(), crate::context::Storage::ZERO);
            let mut parse_ctx = default_ctx();
            assert!(crate::syntax::parse_condition(&text, &mut parse_ctx).is_ok());

            let mut tight = Context::new(
                Limits::new().with_max_output_bytes(text.len() as u64 - 1),
                CancelFlag::new(),
            );
            let err = if kind_idx == 0 {
                rf_multi.format_conditions(&mut tight).unwrap_err()
            } else {
                pf_multi.format_conditions(&mut tight).unwrap_err()
            };
            assert_eq!(err.kind(), ErrorKind::ResourceLimit);
            assert_eq!(
                err.exceeded().unwrap().id(),
                &LimitId::Field(LimitField::OutputBytes)
            );
            assert_eq!(tight.retained(), crate::context::Storage::ZERO);
        }

        // Truth-keyword variable (`true`) parenthesizes bare left-hand side so
        // `parse_condition` still accepts the output.
        let ring_true = PolynomialRing::new(Rationals, "true", &mut ctx).unwrap();
        let t_truth = parse("1/true", &mut ctx).unwrap();
        let rf_truth = RationalFunction::from_term(&ring_true, &t_truth, &mut ctx).unwrap();
        let mut c_truth = default_ctx();
        let text_truth = rf_truth.format_conditions(&mut c_truth).unwrap();
        assert!(
            text_truth == "(true) != 0",
            "unexpected truth-var condition len={}",
            text_truth.len()
        );
        assert_eq!(c_truth.output_used(), text_truth.len() as u64);
        assert_eq!(c_truth.retained(), crate::context::Storage::ZERO);
        let mut parse_ctx = default_ctx();
        assert!(crate::syntax::parse_condition(&text_truth, &mut parse_ctx).is_ok());
    }

    #[test]
    fn rational_function_derivative_handles_zero_const_poly_quotient_holes_and_rollback() {
        let mut ctx = default_ctx();
        let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

        // Zero and constant -> 0/1 with no conditions.
        for src in ["0", "7/3"] {
            let t = parse(src, &mut ctx).unwrap();
            let rf = RationalFunction::from_term(&ring, &t, &mut ctx).unwrap();
            let mut dctx = default_ctx();
            let drf = rf.derivative(&mut dctx).unwrap();
            assert!(drf.numerator().is_zero());
            assert!(super::is_constant_one(drf.denominator()));
            assert!(drf.conditions().is_empty());
            assert_eq!(dctx.retained(), crate::context::Storage::ZERO);
        }

        // Polynomial: d/dx(3*x^3 - 2*x + 5) = 9*x^2 - 2.
        let t_poly = parse("3*x^3 - 2*x + 5", &mut ctx).unwrap();
        let rf_poly = RationalFunction::from_term(&ring, &t_poly, &mut ctx).unwrap();
        let drf_poly = rf_poly.derivative(&mut ctx).unwrap();
        let want_poly = expand_poly(&ring, "9*x^2 - 2", &mut ctx);
        assert!(rational_polys_equal(drf_poly.numerator(), &want_poly));
        assert!(super::is_constant_one(drf_poly.denominator()));
        assert!(drf_poly.conditions().is_empty());

        // Quotient with GCD cancellation: d/dx(1/(x - 1)^2) = -2/(x - 1)^3,
        // preserving exact conditions without introducing composite (x - 1)^4.
        let t_quot = parse("1/(x - 1)^2", &mut ctx).unwrap();
        let rf_quot = RationalFunction::from_term(&ring, &t_quot, &mut ctx).unwrap();
        let mut dctx = default_ctx();
        let drf_quot = rf_quot.derivative(&mut dctx).unwrap();
        let want_num = expand_poly(&ring, "-2", &mut ctx);
        let want_den = expand_poly(&ring, "(x - 1)^3", &mut ctx);
        assert!(rational_polys_equal(drf_quot.numerator(), &want_num));
        assert!(rational_polys_equal(drf_quot.denominator(), &want_den));
        assert!(super::conditions_equal(
            drf_quot.conditions(),
            rf_quot.conditions()
        ));
        assert_eq!(dctx.retained(), crate::context::Storage::ZERO);

        // Removable hole retention: d/dx((x^2 - 1)/(x - 1)) = 1 with condition x - 1.
        let t_hole = parse("(x^2 - 1)/(x - 1)", &mut ctx).unwrap();
        let rf_hole = RationalFunction::from_term(&ring, &t_hole, &mut ctx).unwrap();
        let drf_hole = rf_hole.derivative(&mut ctx).unwrap();
        let want_one = expand_poly(&ring, "1", &mut ctx);
        assert!(rational_polys_equal(drf_hole.numerator(), &want_one));
        assert!(super::is_constant_one(drf_hole.denominator()));
        assert!(super::conditions_equal(
            drf_hole.conditions(),
            rf_hole.conditions()
        ));

        // Rollback on tight resource limit leaves retained storage at zero.
        let mut tight = Context::new(Limits::new().with_max_work(3), CancelFlag::new());
        let err = rf_quot.derivative(&mut tight).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit);
        assert_eq!(tight.retained(), crate::context::Storage::ZERO);
    }

    #[test]
    fn rational_function_evaluate_checks_holes_poles_bits_and_rollback() {
        let mut ctx = default_ctx();
        let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

        // Removable hole at x = 1 and pole at x = -2.
        let t = parse("((x - 1)/(x - 1)) * (2*x + 1)/(x + 2)", &mut ctx).unwrap();
        let rf = RationalFunction::from_term(&ring, &t, &mut ctx).unwrap();

        // Valid rational point: x = 1/2 -> (2*(1/2) + 1)/(1/2 + 2) = 2 / (5/2) = 4/5.
        let mut ectx = default_ctx();
        let half = Rational::new(
            crate::number::Integer::from(1_i64),
            crate::number::Integer::from(2_i64),
            &mut ctx,
        )
        .unwrap();
        let val = rf.evaluate(&half, &mut ectx).unwrap();
        let want = Rational::new(
            crate::number::Integer::from(4_i64),
            crate::number::Integer::from(5_i64),
            &mut ctx,
        )
        .unwrap();
        assert_eq!(val, want);
        assert_eq!(ectx.retained(), crate::context::Storage::ZERO);

        // Removable hole x = 1 -> OutsideDomain.
        let mut hole_ctx = default_ctx();
        let err_hole = rf
            .evaluate(&Rational::from(1_i64), &mut hole_ctx)
            .unwrap_err();
        assert_eq!(err_hole.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
        assert_eq!(hole_ctx.retained(), crate::context::Storage::ZERO);

        // Pole x = -2 -> OutsideDomain.
        let mut pole_ctx = default_ctx();
        let err_pole = rf
            .evaluate(&Rational::from(-2_i64), &mut pole_ctx)
            .unwrap_err();
        assert_eq!(err_pole.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
        assert_eq!(pole_ctx.retained(), crate::context::Storage::ZERO);

        // Point exceeding max_integer_bits fails with ResourceLimit(IntegerBits) and zero leak.
        let big_point = Rational::from(2_i64).power(64, &mut ctx).unwrap();
        let mut bit_ctx = Context::new(Limits::new().with_max_integer_bits(32), CancelFlag::new());
        let err_bits = rf.evaluate(&big_point, &mut bit_ctx).unwrap_err();
        assert_eq!(err_bits.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err_bits.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::IntegerBits)
        );
        assert_eq!(bit_ctx.retained(), crate::context::Storage::ZERO);

        // Work-limit rollback leaves retained storage at zero.
        let mut tight = Context::new(Limits::new().with_max_work(2), CancelFlag::new());
        let err_work = rf.evaluate(&half, &mut tight).unwrap_err();
        assert_eq!(err_work.kind(), ErrorKind::ResourceLimit);
        assert_eq!(tight.retained(), crate::context::Storage::ZERO);
    }
}
