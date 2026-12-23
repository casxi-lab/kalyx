//! Simple algebraic number fields $\mathbb{Q}(a) \cong \mathbb{Q}[a]/(m(a))$:
//! the parent [`NumberField`] and its elements [`NumberFieldElement`].
//!
//! A [`NumberField`] is constructed exclusively from an
//! [`IrreducibleCertificate`] produced by checked univariate factorization over
//! $\mathbb{Q}$ (optionally paired with a 0-based canonical complex root index
//! `< deg(m)` selecting its complex embedding), fixing the internal polynomial
//! generator name `"a"` and storing the canonical monic minimal polynomial
//! $m \in \mathbb{Q}[a]$ of degree at least `1`. Every [`NumberFieldElement`]
//! holds a private canonical sparse ascending-degree remainder in $\mathbb{Q}[a]$
//! of degree strictly less than $\deg(m)$.
//!
//! Multiplication reduction and multiplicative inversion delegate directly to
//! the shared [`PolynomialRing::remainder`] and
//! [`PolynomialRing::extended_gcd`] algorithms over [`Rationals`]. Parent
//! equality through [`CoefficientRing::same_parent`] compares both the
//! selected embedding index and the defining minimal polynomial terms
//! deterministically without any pointer-identity shortcut, so cloned handles
//! and separately constructed equal parents incur identical work charges and
//! cancellation-probe polls.
//!
//! The module lies in the provable-subset directory `src/coefficient/` and
//! uses explicit `while` index loops with at most one loop per helper, no `?`
//! or `return` before a loop, no closures or iterator combinators, no `unsafe`,
//! no interior mutability, and no conditional compilation outside test modules.

use std::convert::Infallible;
use std::sync::Arc;

use crate::coefficient::{
    CoefficientField, CoefficientRing, IrreducibleCertificate, Rationals, ZeroTest, sealed,
};
use crate::context::{Storage, StorageCost};
use crate::number::{Integer, Rational};
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::{Context, Error, FaultKind, LimitField, LimitScope, Result};

/// The fixed generator symbol name of every number field's internal polynomial
/// ring $\mathbb{Q}[a]$.
const GENERATOR_NAME: &str = "a";

/// The machine width that bounds polynomial degrees alongside `max_exponent`.
const DEGREE_WIDTH: u64 = i64::MAX as u64;

/// The work units charged to admit a newly constructed [`NumberField`].
const ADMISSION_CHARGE: u64 = 1;

/// The work units charged for the initial degree and length check in
/// [`NumberField::same_parent`].
const PARENT_CHECK_CHARGE: u64 = 1;

/// The work units charged per compared term in [`NumberField::same_parent`].
const TERM_CHARGE: u64 = 1;

/// Internal defining data shared by cloned handles of a [`NumberField`].
#[derive(Debug)]
struct NumberFieldInner {
    ring: PolynomialRing<Rationals>,
    minimal_polynomial: Polynomial<Rationals>,
    degree: u64,
    embedding: Option<u64>,
}

/// A simple algebraic number field $\mathbb{Q}(a) \cong \mathbb{Q}[a]/(m(a))$
/// defined by a certified monic irreducible minimal polynomial
/// $m \in \mathbb{Q}[a]$ of degree at least `1`, optionally paired with a
/// 0-based canonical complex root index `< deg(m)` selecting its embedding
/// into $\mathbb{C}$.
///
/// [`NumberField::new`] and [`NumberField::with_embedding`] are the sole
/// constructors and accept only a verified [`IrreducibleCertificate`].
/// Regardless of the variable name of the polynomial that was factored, the
/// internal polynomial ring fixes the generator symbol `"a"`, and every
/// [`NumberFieldElement`] is stored as its unique sparse ascending-degree
/// remainder in $\mathbb{Q}[a]$ of degree strictly less than $\deg(m)$. This
/// fixed generator name and canonical remainder representation are stated only
/// in documentation and are not named in each element.
///
/// `NumberField` omits `PartialEq`, `Eq`, `Ord`, and `Hash`: parent equality
/// is checked exclusively through [`CoefficientRing::same_parent`], which
/// compares both the selected embedding index and the minimal-polynomial terms
/// deterministically under the request context without using pointer identity.
///
/// ```
/// use kalyx::algebra::factor_univariate;
/// use kalyx::coefficient::{CoefficientField, CoefficientRing, NumberField, Rationals, ZeroTest};
/// use kalyx::context::{CancelFlag, Storage};
/// use kalyx::number::Integer;
/// use kalyx::polynomial::PolynomialRing;
/// use kalyx::{Context, Limits, Settled, parse};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let qx = PolynomialRing::new(Rationals, "x", &mut context)?;
/// let poly = qx.expand(&parse("x^2 - 2", &mut context)?, &mut context)?;
/// let Settled::Value(fac) = factor_univariate(&qx, &poly, &mut context)? else {
///     unreachable!("x^2 - 2 factors cleanly");
/// };
/// let field = NumberField::new(fac.factors()[0].certificate(), &mut context)?;
/// assert_eq!(field.degree(), 2);
///
/// let a = field.generator(&mut context)?;
/// let a_sq = field.multiply(&a, &a, &mut context)?;
/// let two = field.from_integer(&Integer::from(2_i64), &mut context)?;
/// let diff = field.subtract(&a_sq, &two, &mut context)?;
/// assert_eq!(field.zero_test(&diff, &mut context)?, ZeroTest::Zero);
///
/// let inv = field.inverse(&a, &mut context)?;
/// let prod = field.multiply(&a, &inv, &mut context)?;
/// let one = field.one(&mut context)?;
/// let check = field.subtract(&prod, &one, &mut context)?;
/// assert_eq!(field.zero_test(&check, &mut context)?, ZeroTest::Zero);
/// assert_eq!(field.measure(&diff), Storage::new(1, 4));
/// # Ok::<(), kalyx::Error>(())
/// ```
///
/// Its field is private, so a number field cannot be built without a verified
/// certificate:
///
/// ```compile_fail,E0451
/// use kalyx::coefficient::NumberField;
///
/// let _field = NumberField { 0: loop {} };
/// ```
///
/// Number fields do not implement uncharged `==`:
///
/// ```compile_fail,E0369
/// use kalyx::coefficient::NumberField;
///
/// fn eq(left: &NumberField, right: &NumberField) -> bool {
///     left == right
/// }
/// ```
#[derive(Clone, Debug)]
pub struct NumberField(Arc<NumberFieldInner>);

/// An element of a [`NumberField`]: a canonical sparse ascending-degree
/// polynomial in $\mathbb{Q}[a]$ of degree strictly less than $\deg(m)$.
///
/// An element does not repeat its parent [`NumberField`] and can be constructed
/// only through the methods of a number field or a map into one. Like
/// [`Polynomial`], it omits `PartialEq`, `Eq`, `Ord`, and `Hash` so elements of
/// different fields or arbitrarily large degree are never compared without a
/// [`Context`].
///
/// Its field is private:
///
/// ```compile_fail,E0451
/// use kalyx::coefficient::{NumberFieldElement, Rationals};
/// use kalyx::context::CancelFlag;
/// use kalyx::polynomial::PolynomialRing;
/// use kalyx::{Context, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let ring = PolynomialRing::new(Rationals, "a", &mut context).unwrap();
/// let polynomial = ring.zero(&mut context).unwrap();
/// let _elem = NumberFieldElement { polynomial };
/// ```
///
/// Elements do not implement uncharged `==`:
///
/// ```compile_fail,E0369
/// use kalyx::coefficient::NumberFieldElement;
///
/// fn eq(left: &NumberFieldElement, right: &NumberFieldElement) -> bool {
///     left == right
/// }
/// ```
#[derive(Clone, Debug)]
pub struct NumberFieldElement {
    polynomial: Polynomial<Rationals>,
}

/// Builds an internal fault for a violated number-field invariant.
fn invariant_fault(message: &str) -> Error {
    Error::new(FaultKind::Internal, None, message)
}

/// Builds the division-by-zero fault without a span.
fn division_by_zero() -> Error {
    Error::new(FaultKind::DivisionByZero, None, "division by zero")
}

/// The bit length of a canonical rational: the larger bit length of its
/// numerator and denominator, at least `1`.
fn rational_bits(value: &Rational) -> u64 {
    let num = value.numerator().bits();
    let den = value.denominator().bits();
    let larger = if num > den { num } else { den };
    if larger > 1 { larger } else { 1 }
}

/// Checks the bit length of every coefficient in `coefficients` against
/// `max_integer_bits` without charging.
fn check_coefficient_bits(coefficients: &[Rational], context: &Context) -> Result<()> {
    let mut index = 0_usize;
    while index < coefficients.len() {
        let coeff = match coefficients.get(index) {
            Some(coeff) => coeff,
            None => {
                return Err(invariant_fault(
                    "minimal polynomial coefficient index out of range",
                ));
            }
        };
        context.check(LimitField::IntegerBits, rational_bits(coeff))?;
        index += 1;
    }
    Ok(())
}

/// Compares two minimal polynomials of equal degree and equal term count,
/// charging one work unit per term and comparing canonical `Rational` parts
/// structurally across every term so equal-degree equal-length comparisons
/// charge deterministically.
fn compare_minimal_polynomial_terms(
    left: &Polynomial<Rationals>,
    right: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<bool> {
    let left_degrees = left.degrees();
    let right_degrees = right.degrees();
    let left_coefficients = left.coefficients();
    let right_coefficients = right.coefficients();
    let count = left_degrees.len();
    let mut index = 0_usize;
    let mut equal = true;
    while index < count {
        context.charge(TERM_CHARGE)?;
        let term_equal = match (
            left_degrees.get(index),
            right_degrees.get(index),
            left_coefficients.get(index),
            right_coefficients.get(index),
        ) {
            (Some(ld), Some(rd), Some(lc), Some(rc)) => *ld == *rd && *lc == *rc,
            _ => {
                return Err(invariant_fault(
                    "minimal polynomial term index out of range",
                ));
            }
        };
        if !term_equal {
            equal = false;
        }
        index += 1;
    }
    Ok(equal)
}

/// Whether `polynomial` is the constant polynomial `1`.
fn is_constant_one(polynomial: &Polynomial<Rationals>) -> bool {
    match (polynomial.degrees(), polynomial.coefficients()) {
        ([0], [coeff]) => *coeff == Rational::from(1_i64),
        _ => false,
    }
}

/// The bit length of an unsigned 64-bit integer: `0` for `0`, otherwise
/// $\lfloor \log_2 \mathit{value} \rfloor + 1$.
fn u64_bit_length(value: u64) -> u64 {
    if value == 0 {
        0
    } else {
        (u64::BITS - value.leading_zeros()) as u64
    }
}

/// Logical storage cost of a [`NumberField`]: the polynomial storage of its
/// minimal polynomial in `"a"`, plus `(1, |k| + 4)` when a complex embedding
/// index `k` is selected.
fn number_field_storage(
    ring: &PolynomialRing<Rationals>,
    minimal_polynomial: &Polynomial<Rationals>,
    embedding: Option<u64>,
) -> Storage {
    let base = ring.storage(minimal_polynomial);
    match embedding {
        None => base,
        Some(index) => {
            let emb = Storage::new(1, u64_bit_length(index).saturating_add(4));
            base.saturating_add(emb)
        }
    }
}

/// Builds a [`NumberField`] with an optional 0-based canonical complex root
/// embedding index `< deg(m)`.
fn build_number_field(
    certificate: &IrreducibleCertificate,
    embedding: Option<u64>,
    context: &mut Context,
) -> Result<NumberField> {
    let raw = certificate.polynomial();
    let degree = match raw.degree() {
        Some(deg) if deg >= 1 => deg,
        _ => {
            return Err(invariant_fault(
                "number field requires a minimal polynomial of degree at least 1",
            ));
        }
    };
    let leading = match raw.coefficients().last() {
        Some(coeff) => coeff,
        None => {
            return Err(invariant_fault(
                "number field minimal polynomial is missing its leading coefficient",
            ));
        }
    };
    if *leading != Rational::from(1_i64) {
        return Err(invariant_fault(
            "number field requires a monic minimal polynomial",
        ));
    }
    match embedding {
        Some(index) if index >= degree => {
            return Err(Error::new(
                FaultKind::OutsideDomain,
                None,
                "number field embedding index is out of range for the minimal polynomial",
            ));
        }
        _ => {}
    }

    context.check_width_at(LimitField::Exponent, DEGREE_WIDTH, Some(degree), None)?;
    check_coefficient_bits(raw.coefficients(), context)?;

    let ring = PolynomialRing::new(Rationals, GENERATOR_NAME, context)?;
    let storage = number_field_storage(&ring, raw, embedding);
    context.check_storage(storage, LimitScope::Value)?;
    context.charge(raw.degrees().len() as u64)?;
    context.charge(ADMISSION_CHARGE)?;

    Ok(NumberField(Arc::new(NumberFieldInner {
        ring,
        minimal_polynomial: raw.clone(),
        degree,
        embedding,
    })))
}

impl NumberField {
    /// Constructs the number field $\mathbb{Q}(a) \cong \mathbb{Q}[a]/(m(a))$
    /// without a selected complex embedding from a verified
    /// [`IrreducibleCertificate`].
    ///
    /// Re-verifies that the certified minimal polynomial is non-zero, has
    /// degree at least `1`, and is monic; checks its degree against
    /// `max_exponent` (bounded by `i64::MAX`), checks the bit length of every
    /// coefficient against `max_integer_bits`, builds the internal polynomial
    /// ring in `"a"`, checks storage at `LimitScope::Value`, and charges the
    /// term copy and admission work units against `context`.
    ///
    /// # Errors
    ///
    /// Returns `Fault(Internal)` if the certificate violates its structural
    /// invariants; `ResourceLimit` when `max_exponent`, `max_integer_bits`,
    /// `max_nodes`, `max_storage_bytes`, or `max_work` is exceeded; and
    /// `Cancelled` or `DeadlineExceeded` on request interruption.
    pub fn new(certificate: &IrreducibleCertificate, context: &mut Context) -> Result<Self> {
        build_number_field(certificate, None, context)
    }

    /// Constructs the number field $\mathbb{Q}(a) \cong \mathbb{Q}[a]/(m(a))$
    /// paired with the 0-based canonical complex root index `embedding`
    /// (`embedding < deg(m)`) selecting its embedding into $\mathbb{C}$ among
    /// all distinct complex roots of $m$ ordered by `(Re, Im)`.
    ///
    /// Re-verifies certificate invariants, rejects `embedding >= deg(m)` with
    /// `Fault(OutsideDomain)` before checking limits or charging work, checks
    /// degree, coefficient bits, and total `Value` storage (minimal polynomial
    /// plus `(1, |embedding| + 4)`), and charges the term copy and admission
    /// work units deterministically against `context`.
    ///
    /// # Errors
    ///
    /// Returns `Fault(Internal)` if the certificate violates its structural
    /// invariants; `Fault(OutsideDomain)` when `embedding >= deg(m)`;
    /// `ResourceLimit` when `max_exponent`, `max_integer_bits`, `max_nodes`,
    /// `max_storage_bytes`, or `max_work` is exceeded; and `Cancelled` or
    /// `DeadlineExceeded` on request interruption.
    pub fn with_embedding(
        certificate: &IrreducibleCertificate,
        embedding: u64,
        context: &mut Context,
    ) -> Result<Self> {
        build_number_field(certificate, Some(embedding), context)
    }

    /// The canonical monic minimal polynomial $m \in \mathbb{Q}[a]$ of degree
    /// at least `1`.
    #[must_use]
    pub fn minimal_polynomial(&self) -> &Polynomial<Rationals> {
        &self.0.minimal_polynomial
    }

    /// The extension degree $[\mathbb{Q}(a) : \mathbb{Q}] = \deg(m) \ge 1$.
    #[must_use]
    pub fn degree(&self) -> u64 {
        self.0.degree
    }

    /// The 0-based canonical complex root index `< deg(m)` selecting this
    /// field's complex embedding, or `None` if constructed without an
    /// embedding via [`NumberField::new`].
    #[must_use]
    pub fn embedding(&self) -> Option<u64> {
        self.0.embedding
    }

    /// The canonical generator $a \bmod m$ of the field.
    ///
    /// When $\deg(m) = 1$, with $m(a) = a - r$, reducing $a$ modulo $m$ yields
    /// the rational constant $r$.
    ///
    /// # Errors
    ///
    /// Returns the limits and request failures of constructing the generator
    /// polynomial and reducing it modulo the minimal polynomial.
    pub fn generator(&self, context: &mut Context) -> Result<NumberFieldElement> {
        let a = self.0.ring.generator(context)?;
        let polynomial = self
            .0
            .ring
            .remainder(&a, &self.0.minimal_polynomial, context)?;
        Ok(NumberFieldElement { polynomial })
    }

    /// Reduces `polynomial` modulo the minimal polynomial $m$ via the shared
    /// [`PolynomialRing::remainder`] algorithm, returning its canonical
    /// representative of degree strictly less than $\deg(m)$.
    ///
    /// # Errors
    ///
    /// Returns the limits and request failures of reducing `polynomial` modulo
    /// the minimal polynomial.
    #[allow(
        clippy::wrong_self_convention,
        reason = "reducing a polynomial into the number field that `self` describes needs the field"
    )]
    pub fn from_polynomial(
        &self,
        polynomial: &Polynomial<Rationals>,
        context: &mut Context,
    ) -> Result<NumberFieldElement> {
        let reduced = self
            .0
            .ring
            .remainder(polynomial, &self.0.minimal_polynomial, context)?;
        Ok(NumberFieldElement {
            polynomial: reduced,
        })
    }

    /// The element whose remainder has these terms: `degrees` is strictly
    /// ascending and below the degree of the field, and `coefficients` holds the
    /// nonzero coefficient of each degree. Nothing is reduced; charges as
    /// [`PolynomialRing::sparse_polynomial`].
    ///
    /// # Errors
    ///
    /// As [`from_polynomial`](Self::from_polynomial), and `Fault(Internal)` for
    /// degrees that do not ascend or reach the degree of the field.
    pub(crate) fn sparse_element(
        &self,
        degrees: &[u64],
        coefficients: &[Rational],
        context: &mut Context,
    ) -> Result<NumberFieldElement> {
        let polynomial = self
            .0
            .ring
            .sparse_polynomial(degrees, coefficients, context)?;
        match polynomial.degree() {
            Some(degree) if degree >= self.0.degree => Err(invariant_fault(
                "number field element degree is not below the degree of the field",
            )),
            _ => Ok(NumberFieldElement { polynomial }),
        }
    }

    /// Embeds a rational `value` as the constant polynomial $\mathit{value} \cdot 1$
    /// in this number field after checking its bit length against
    /// `max_integer_bits`.
    #[allow(
        clippy::wrong_self_convention,
        reason = "embedding a rational into the number field that `self` describes needs the field"
    )]
    pub(super) fn from_rational(
        &self,
        value: &Rational,
        context: &mut Context,
    ) -> Result<NumberFieldElement> {
        context.check(LimitField::IntegerBits, rational_bits(value))?;
        let polynomial = self.0.ring.constant(value, context)?;
        Ok(NumberFieldElement { polynomial })
    }
}

impl NumberFieldElement {
    /// The underlying canonical polynomial in $\mathbb{Q}[a]$ of degree
    /// strictly less than $\deg(m)$.
    #[must_use]
    pub fn as_polynomial(&self) -> &Polynomial<Rationals> {
        &self.polynomial
    }

    /// The strictly increasing degrees of the nonzero terms of this element.
    #[must_use]
    pub fn degrees(&self) -> &[u64] {
        self.polynomial.degrees()
    }

    /// The nonzero rational coefficients matching [`degrees`](Self::degrees).
    #[must_use]
    pub fn coefficients(&self) -> &[Rational] {
        self.polynomial.coefficients()
    }

    /// The degree of the canonical polynomial representative, or `None` for
    /// zero.
    #[must_use]
    pub fn degree(&self) -> Option<u64> {
        self.polynomial.degree()
    }

    /// Whether this element is zero.
    #[must_use]
    pub fn is_zero(&self) -> bool {
        self.polynomial.is_zero()
    }
}

impl StorageCost for NumberField {
    fn storage(&self) -> Storage {
        number_field_storage(&self.0.ring, &self.0.minimal_polynomial, self.0.embedding)
    }
}

impl sealed::Sealed for NumberField {}

impl CoefficientRing for NumberField {
    type Element = NumberFieldElement;
    type Undecided = Infallible;

    /// Whether `self` and `other` have both the same selected embedding index
    /// and the same minimal polynomial, compared term by term without any
    /// pointer-identity shortcut.
    ///
    /// Charges `1` work unit for comparing the embedding index, degree, and
    /// nonzero term count, plus `1` work unit per term when all three match.
    fn same_parent(&self, other: &Self, context: &mut Context) -> Result<bool> {
        context.charge(PARENT_CHECK_CHARGE)?;
        let left = &self.0.minimal_polynomial;
        let right = &other.0.minimal_polynomial;
        if self.0.embedding != other.0.embedding
            || self.0.degree != other.0.degree
            || left.degrees().len() != right.degrees().len()
        {
            return Ok(false);
        }
        compare_minimal_polynomial_terms(left, right, context)
    }

    fn zero(&self, context: &mut Context) -> Result<NumberFieldElement> {
        let polynomial = self.0.ring.zero(context)?;
        Ok(NumberFieldElement { polynomial })
    }

    fn one(&self, context: &mut Context) -> Result<NumberFieldElement> {
        let polynomial = self.0.ring.one(context)?;
        Ok(NumberFieldElement { polynomial })
    }

    fn from_integer(&self, n: &Integer, context: &mut Context) -> Result<NumberFieldElement> {
        let value = Rationals.from_integer(n, context)?;
        let polynomial = self.0.ring.constant(&value, context)?;
        Ok(NumberFieldElement { polynomial })
    }

    fn negate(&self, a: &NumberFieldElement, context: &mut Context) -> Result<NumberFieldElement> {
        let polynomial = self.0.ring.negate(&a.polynomial, context)?;
        Ok(NumberFieldElement { polynomial })
    }

    fn add(
        &self,
        a: &NumberFieldElement,
        b: &NumberFieldElement,
        context: &mut Context,
    ) -> Result<NumberFieldElement> {
        let polynomial = self.0.ring.add(&a.polynomial, &b.polynomial, context)?;
        Ok(NumberFieldElement { polynomial })
    }

    fn subtract(
        &self,
        a: &NumberFieldElement,
        b: &NumberFieldElement,
        context: &mut Context,
    ) -> Result<NumberFieldElement> {
        let polynomial = self
            .0
            .ring
            .subtract(&a.polynomial, &b.polynomial, context)?;
        Ok(NumberFieldElement { polynomial })
    }

    fn multiply(
        &self,
        a: &NumberFieldElement,
        b: &NumberFieldElement,
        context: &mut Context,
    ) -> Result<NumberFieldElement> {
        let product = self
            .0
            .ring
            .multiply(&a.polynomial, &b.polynomial, context)?;
        let polynomial = self
            .0
            .ring
            .remainder(&product, &self.0.minimal_polynomial, context)?;
        Ok(NumberFieldElement { polynomial })
    }

    fn zero_test(
        &self,
        a: &NumberFieldElement,
        _context: &mut Context,
    ) -> Result<ZeroTest<Infallible>> {
        if a.is_zero() {
            Ok(ZeroTest::Zero)
        } else {
            Ok(ZeroTest::Nonzero)
        }
    }

    fn measure(&self, a: &NumberFieldElement) -> Storage {
        self.0.ring.storage(&a.polynomial)
    }
}

impl CoefficientField for NumberField {
    fn inverse(&self, a: &NumberFieldElement, context: &mut Context) -> Result<NumberFieldElement> {
        if a.is_zero() {
            return Err(division_by_zero());
        }
        let bezout =
            self.0
                .ring
                .extended_gcd(&a.polynomial, &self.0.minimal_polynomial, context)?;
        if !is_constant_one(bezout.gcd()) {
            return Err(invariant_fault(
                "nonzero number-field element is not coprime to the minimal polynomial",
            ));
        }
        let polynomial =
            self.0
                .ring
                .remainder(bezout.left(), &self.0.minimal_polynomial, context)?;
        Ok(NumberFieldElement { polynomial })
    }

    fn divide(
        &self,
        a: &NumberFieldElement,
        b: &NumberFieldElement,
        context: &mut Context,
    ) -> Result<NumberFieldElement> {
        if b.is_zero() {
            return Err(division_by_zero());
        }
        let inv = self.inverse(b, context)?;
        self.multiply(a, &inv, context)
    }
}
