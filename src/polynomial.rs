//! Univariate polynomials: the ring $K\[x\]$ of one variable over a
//! coefficient ring $K$, its polynomials, and over $\mathbb{Q}$ the
//! expansion of terms into polynomials, the conversion back to terms and
//! differentiation.
//!
//! A [`PolynomialRing`] is the parent structure: it holds the coefficient
//! ring $K$, a parent of the [coefficient-field trait](crate::coefficient),
//! and the name of the variable. A [`Polynomial`] holds only its terms, in
//! increasing degree and none with the coefficient zero: it stores neither
//! $K$ nor the variable, its fields are private, and only the methods of a
//! ring build one. Every operation takes the ring as its receiver and
//! assumes that the polynomials it is given belong to that ring. The ring
//! over $\mathbb{Q}$ is `PolynomialRing<Rationals>`, and its polynomials are
//! `Polynomial<Rationals>`, which is `Polynomial`: the same public type
//! holds the polynomials of the coefficient rings of later releases.
//!
//! The arithmetic is generic: zero, one, the variable $x$, constants, sums,
//! differences, negation, products, powers by repeated squaring and the
//! derivative reach the coefficients only through the methods of the
//! coefficient-field trait, for every ring whose zero test always decides,
//! and take the storage cost of each coefficient from
//! [`measure`](crate::coefficient::CoefficientRing::measure); they place no
//! other bound on the elements.
//! Every polynomial is checked before it is returned: its degree against
//! `max_exponent`, and its storage cost, which bounds its number of terms,
//! with `check_storage`. Every step is charged to the context.
//!
//! Over such a ring, a polynomial ring is itself a coefficient ring: it
//! implements [`CoefficientRing`] with these operations, so
//! $\mathbb{Q}\[x\]\[y\]$ is the ring of polynomials in $y$ over
//! $\mathbb{Q}\[x\]$. [`PolynomialRing::map`] maps a polynomial along a
//! [`CoefficientMap`], coefficient by coefficient.
//!
//! Evaluation at an element of the coefficient ring is generic as the
//! arithmetic is. Over a coefficient field, division with remainder, the
//! remainder alone, the monic form, the monic GCD, the extended GCD and
//! modular powers exist once for every field, bounded by
//! [`CoefficientField`]; the only division of coefficients is the inverse of
//! a leading coefficient, which the field computes.
//!
//! ```
//! use kalyx::coefficient::Rationals;
//! use kalyx::context::CancelFlag;
//! use kalyx::polynomial::PolynomialRing;
//! use kalyx::{Context, Limits, parse};
//!
//! let mut context = Context::new(Limits::new(), CancelFlag::new());
//! let ring = PolynomialRing::new(Rationals, "x", &mut context)?;
//! let term = parse("(x + 1)^3 - x^3", &mut context)?;
//! let polynomial = ring.expand(&term, &mut context)?;
//! assert_eq!(polynomial.degree(), Some(2));
//! assert_eq!(polynomial.degrees(), &[0, 1, 2]);
//! let expanded = ring.to_term(&polynomial, &mut context)?;
//! assert_eq!(expanded.display(&mut context)?, "1 + 3*x + 3*x^2");
//! let derivative = ring.differentiate(&term, &mut context)?;
//! assert_eq!(derivative.display(&mut context)?, "3 + 6*x");
//! # Ok::<(), kalyx::Error>(())
//! ```
//!
//! The rules of this module are stated in the component contract,
//! `docs/components/polynomials/contract.md`.

mod arithmetic;
mod conversion;
mod division;
mod evaluation;
mod expansion;
mod maps;
mod results;
mod ring;
mod terms;
#[cfg(test)]
mod tests;

use std::convert::Infallible;
use std::fmt;

use crate::coefficient::{CoefficientField, CoefficientMap, CoefficientRing, MapResult, Rationals};
use crate::context::Storage;
use crate::term::{Term, check_name};
use crate::{Context, Result};
use terms::PolynomialTerms;

pub use results::{PolynomialBezout, PolynomialDivision};
pub(crate) use terms::{ZERO_COST, added_cost};

/// The work units charged for a new ring, besides one per byte of the name
/// of its variable.
const RING_CHARGE: u64 = 1;

/// The ring $K\[x\]$ of polynomials in one variable over the coefficient ring
/// $K$: the parent structure of its polynomials.
///
/// It holds the coefficient ring and the name of the variable, and every
/// operation on its polynomials is a method that takes it as `&self`. The
/// methods assume that the polynomials they are given belong to this ring,
/// built by it or by a ring with the same coefficient ring and variable;
/// they never compare rings. Two rings are compared only by
/// [`same_parent`](CoefficientRing::same_parent), which the ring implements
/// as a coefficient ring when the zero test of its coefficient ring always
/// decides.
///
/// ```
/// use kalyx::coefficient::Rationals;
/// use kalyx::context::CancelFlag;
/// use kalyx::number::Rational;
/// use kalyx::polynomial::PolynomialRing;
/// use kalyx::{Context, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let ring = PolynomialRing::new(Rationals, "t", &mut context)?;
/// let t = ring.generator(&mut context)?;
/// let two = ring.constant(&Rational::from(2_i64), &mut context)?;
/// let sum = ring.add(&t, &two, &mut context)?;
/// let square = ring.power(&sum, 2, &mut context)?;
/// assert_eq!(square.degrees(), &[0, 1, 2]);
/// let expected = [4_i64, 4, 1].map(Rational::from);
/// assert_eq!(square.coefficients(), &expected);
/// let derivative = ring.derivative(&square, &mut context)?;
/// let term = ring.to_term(&derivative, &mut context)?;
/// assert_eq!(term.display(&mut context)?, "4 + 2*t");
/// # Ok::<(), kalyx::Error>(())
/// ```
#[derive(Clone, Debug)]
pub struct PolynomialRing<K: CoefficientRing = Rationals> {
    /// The coefficient ring.
    coefficients: K,
    /// The name of the variable, a valid symbol name.
    variable: Box<str>,
}

/// A polynomial of a [`PolynomialRing`]: its terms $c x^k$ in increasing
/// degree, none with the coefficient zero, so the zero polynomial has no
/// term.
///
/// The polynomial stores neither its coefficient ring nor its variable, and
/// only the methods of a ring build one, each of which checks it against the
/// limits of the context. The accessors read the degree and the terms
/// without a context. `Polynomial<Rationals>` is `Polynomial`.
///
/// A polynomial cannot be compared with `==`: its coefficients are compared
/// through [`coefficients`](Polynomial::coefficients), or through the
/// coefficient ring.
///
/// ```compile_fail,E0369
/// use kalyx::coefficient::Rationals;
/// use kalyx::context::CancelFlag;
/// use kalyx::polynomial::PolynomialRing;
/// use kalyx::{Context, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let ring = PolynomialRing::new(Rationals, "x", &mut context).unwrap();
/// let x = ring.generator(&mut context).unwrap();
/// let same = x == x.clone();
/// ```
pub struct Polynomial<K: CoefficientRing = Rationals> {
    terms: PolynomialTerms<K::Element>,
}

impl<K: CoefficientRing> PolynomialRing<K> {
    /// The ring of polynomials in the variable `variable` over
    /// `coefficients`.
    ///
    /// The name follows the rule of symbol names of the term core: an ASCII
    /// letter or `_`, followed by ASCII letters, digits and `_`, and not one
    /// of the names `pi`, `i` and `undefined` reserved for constants. The
    /// name is checked first, then one unit and one more per byte of the
    /// name are charged.
    ///
    /// ```
    /// use kalyx::coefficient::Rationals;
    /// use kalyx::context::CancelFlag;
    /// use kalyx::polynomial::PolynomialRing;
    /// use kalyx::{Context, ErrorKind, FaultKind, Limits, Span};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// let ring = PolynomialRing::new(Rationals, "x_1", &mut context)?;
    /// assert_eq!(ring.variable(), "x_1");
    /// let error = PolynomialRing::new(Rationals, "pi", &mut context).unwrap_err();
    /// assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Unsupported));
    /// let error = PolynomialRing::new(Rationals, "1x", &mut context).unwrap_err();
    /// assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Syntax));
    /// assert_eq!(error.span(), Span::new(0, 1));
    /// # Ok::<(), kalyx::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// The errors of `Term::symbol` for the name: `Fault(Syntax)` with the
    /// span of the first character that a name does not allow, or an empty
    /// span at 0 for the empty name, and `Fault(Unsupported)` with the span
    /// of the name for a reserved name; and the request failures of the
    /// charge.
    pub fn new(coefficients: K, variable: &str, context: &mut Context) -> Result<Self> {
        check_name(variable)?;
        context.charge((variable.len() as u64).saturating_add(RING_CHARGE))?;
        Ok(Self {
            coefficients,
            variable: Box::from(variable),
        })
    }

    /// The coefficient ring.
    #[must_use]
    pub const fn coefficient_ring(&self) -> &K {
        &self.coefficients
    }

    /// The name of the variable.
    #[must_use]
    pub fn variable(&self) -> &str {
        &self.variable
    }

    /// The storage cost of `polynomial` in this ring, by the formula of the
    /// contract, which counts the bytes of the variable name: the zero
    /// polynomial costs $(1, 4)$; otherwise, with $(n_c, b_c)$ the cost of a
    /// coefficient $c$, its [`measure`](CoefficientRing::measure) in the
    /// coefficient ring, and $\ell$ the bytes of the variable name, a term of
    /// degree 0 costs $(n_c, b_c)$, of degree 1 $(n_c + 2, b_c + \ell + 4)$,
    /// and of degree $k \ge 2$ $(n_c + 4, b_c + \ell + \lvert k \rvert + 12)$,
    /// each addition between terms $(1, 4)$, and a constant $(0, \ell)$ more
    /// for the variable name. Here $\lvert k \rvert$ is the bit length of
    /// $k$. Over $\mathbb{Q}$, $(n_c, b_c)$ is $(1, \mathrm{rb}(c))$, where
    /// $\mathrm{rb}(n/d) = \lvert n \rvert + \lvert d \rvert + 3$.
    ///
    /// It is the storage cost of a polynomial, a method of the ring since it
    /// needs the variable name, and like `measure` it takes no context and
    /// charges nothing. It takes constant time, since a polynomial keeps the
    /// cost of its terms, and stops at `u64::MAX`.
    #[must_use]
    pub fn storage(&self, polynomial: &Polynomial<K>) -> Storage {
        polynomial.storage_in(self.variable.len() as u64)
    }
}

impl<K: CoefficientRing> Polynomial<K> {
    /// The cost [`PolynomialRing::storage`] of this polynomial in a ring whose
    /// variable has a name of `length` bytes.
    pub(crate) fn storage_in(&self, length: u64) -> Storage {
        let (nodes, bytes) = self.terms.cost(length);
        Storage::new(saturated(nodes), saturated(bytes))
    }
}

/// `value`, or `u64::MAX` for an amount beyond it.
const fn saturated(value: Option<u64>) -> u64 {
    match value {
        Some(value) => value,
        None => u64::MAX,
    }
}

impl<K> PolynomialRing<K>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    /// The zero polynomial.
    ///
    /// Every polynomial that an operation returns is checked before it is
    /// returned: its degree against `max_exponent` and the width of `i64`,
    /// then its storage cost with `check_storage` at scope `Value`, together
    /// with the open frames and the reserved temporaries. Then one unit is
    /// charged for it.
    ///
    /// The operations of the ring need a zero test that always decides, so
    /// that no term keeps a zero coefficient: they exist only for a
    /// coefficient ring whose reason type of an undecided zero test is
    /// [`Infallible`]. They place no other bound on the coefficient ring or
    /// its elements, and take the cost of each coefficient from
    /// [`measure`](CoefficientRing::measure). Code generic over every
    /// coefficient ring cannot call them:
    ///
    /// ```compile_fail,E0599
    /// use kalyx::coefficient::CoefficientRing;
    /// use kalyx::polynomial::{Polynomial, PolynomialRing};
    /// use kalyx::{Context, Result};
    ///
    /// fn zero<K: CoefficientRing>(
    ///     ring: &PolynomialRing<K>,
    ///     context: &mut Context,
    /// ) -> Result<Polynomial<K>> {
    ///     ring.zero(context)
    /// }
    /// ```
    ///
    /// # Errors
    ///
    /// `ResourceLimit` with `LimitField::Exponent` for the degree of the
    /// result, with `LimitField::Nodes` or `LimitField::StorageBytes` and the
    /// scope `Value` for its cost, and the request failures of the charges;
    /// so for every operation of the ring.
    pub fn zero(&self, context: &mut Context) -> Result<Polynomial<K>> {
        arithmetic::admit(self, PolynomialTerms::new(), context)
    }

    /// The polynomial with these terms: `degrees` is strictly ascending and
    /// `coefficients` holds the nonzero coefficient of each degree. Charges one
    /// unit per term.
    ///
    /// # Errors
    ///
    /// As [`zero`](PolynomialRing::zero), and `Fault(Internal)` for degrees that
    /// do not ascend.
    pub(crate) fn sparse_polynomial(
        &self,
        degrees: &[u64],
        coefficients: &[K::Element],
        context: &mut Context,
    ) -> Result<Polynomial<K>> {
        arithmetic::sparse_polynomial(self, degrees, coefficients, context)
    }

    /// The polynomial 1: the one of the coefficient ring as a constant.
    ///
    /// # Errors
    ///
    /// As [`zero`](PolynomialRing::zero), and the errors of `one` and
    /// `zero_test` of the coefficient ring.
    pub fn one(&self, context: &mut Context) -> Result<Polynomial<K>> {
        let one = self.coefficients.one(context)?;
        arithmetic::monomial(self, one, 0, context)
    }

    /// The polynomial $x$ of the variable. The degree 1 is checked against
    /// `max_exponent` first.
    ///
    /// # Errors
    ///
    /// As [`one`](PolynomialRing::one).
    pub fn generator(&self, context: &mut Context) -> Result<Polynomial<K>> {
        terms::check_degree(Some(1), context)?;
        let one = self.coefficients.one(context)?;
        arithmetic::monomial(self, one, 1, context)
    }

    /// The constant polynomial `value`, which is the zero polynomial when
    /// the zero test of the coefficient ring finds `value` zero. The element
    /// is taken as it is; its cost is part of the storage cost of the
    /// polynomial.
    ///
    /// # Errors
    ///
    /// As [`zero`](PolynomialRing::zero), and the errors of `zero_test`.
    pub fn constant(&self, value: &K::Element, context: &mut Context) -> Result<Polynomial<K>> {
        arithmetic::monomial(self, value.clone(), 0, context)
    }

    /// The negation $-a$: one unit and the negation of the coefficient for
    /// each term.
    ///
    /// # Errors
    ///
    /// As [`zero`](PolynomialRing::zero), and the errors of the coefficient
    /// operations.
    pub fn negate(
        &self,
        polynomial: &Polynomial<K>,
        context: &mut Context,
    ) -> Result<Polynomial<K>> {
        arithmetic::negate(self, polynomial, context)
    }

    /// The sum $a + b$. The terms of both are merged in increasing degree:
    /// each step charges one unit and takes the next term of one of them, or
    /// the next terms of both when their degrees are equal, whose
    /// coefficients are added and tested for zero.
    ///
    /// # Errors
    ///
    /// As [`negate`](PolynomialRing::negate).
    pub fn add(
        &self,
        left: &Polynomial<K>,
        right: &Polynomial<K>,
        context: &mut Context,
    ) -> Result<Polynomial<K>> {
        arithmetic::add(self, left, right, context)
    }

    /// The difference $a - b$, merged as [`add`](PolynomialRing::add)
    /// merges: the coefficients of equal degrees are subtracted, and a term
    /// of $b$ alone is negated.
    ///
    /// # Errors
    ///
    /// As [`negate`](PolynomialRing::negate).
    pub fn subtract(
        &self,
        left: &Polynomial<K>,
        right: &Polynomial<K>,
        context: &mut Context,
    ) -> Result<Polynomial<K>> {
        arithmetic::subtract(self, left, right, context)
    }

    /// The product $a b$. The degree $\deg a + \deg b$ is checked against
    /// `max_exponent` first, in checked arithmetic. Then each term of the
    /// operand with fewer terms, `left` when they have as many, gives a row,
    /// the product of that term and the other operand, and the rows are
    /// summed in turn; every partial sum is checked as a result is.
    ///
    /// # Errors
    ///
    /// As [`negate`](PolynomialRing::negate); `ResourceLimit` with
    /// `LimitField::Exponent` for the degree of the product comes before any
    /// charge.
    pub fn multiply(
        &self,
        left: &Polynomial<K>,
        right: &Polynomial<K>,
        context: &mut Context,
    ) -> Result<Polynomial<K>> {
        arithmetic::multiply(self, left, right, context)
    }

    /// The power $a^k$ by repeated squaring, with $a^0 = 1$, also for
    /// $a = 0$. The exponent $k$ is checked against `max_exponent` and the
    /// width of `i64` first, then the degree $k \deg a$, in checked
    /// arithmetic. For $k \ge 1$ the power starts from a copy of $a$, and
    /// each bit of $k$ below its highest one, from the top, charges one
    /// unit, squares the power and, when the bit is set, multiplies it by
    /// $a$, each as [`multiply`](PolynomialRing::multiply).
    ///
    /// # Errors
    ///
    /// As [`multiply`](PolynomialRing::multiply); `ResourceLimit` with
    /// `LimitField::Exponent` for the exponent or the degree comes before
    /// any charge.
    pub fn power(
        &self,
        base: &Polynomial<K>,
        exponent: u64,
        context: &mut Context,
    ) -> Result<Polynomial<K>> {
        arithmetic::power(self, base, exponent, context)
    }

    /// The derivative $a'$ by the variable. Each term $c x^d$ charges one
    /// unit, and for $d \ge 1$ becomes $(d \cdot 1) \, c \, x^{d - 1}$: the
    /// integer $d$ enters as `from_integer`, the product is that of the
    /// coefficient ring, and the term is dropped when the zero test finds it
    /// zero. No coefficient is divided.
    ///
    /// # Errors
    ///
    /// As [`negate`](PolynomialRing::negate).
    pub fn derivative(
        &self,
        polynomial: &Polynomial<K>,
        context: &mut Context,
    ) -> Result<Polynomial<K>> {
        arithmetic::derivative(self, polynomial, context)
    }

    /// The value of `polynomial` $= \sum_i c_i x^{d_i}$ at the element
    /// `value` $= c$ of the coefficient ring: $\sum_i c_i c^{d_i}$, formed
    /// by the operations of the coefficient ring, with $c^0 = 1$, also for
    /// $c = 0$. This convention is fixed here: no parameter chooses it and
    /// the result does not name it.
    ///
    /// The sum starts from the `zero` of the coefficient ring. Each term
    /// $c_i x^{d_i}$, in increasing degree, charges one unit and forms the
    /// power $c^{d_i}$, which is the `one` of the coefficient ring for
    /// $d_i = 0$ and otherwise starts from $c$, each bit of $d_i$ below its
    /// highest one, from the top, charging one unit, squaring the power and,
    /// when the bit is set, multiplying it by $c$; then the product of $c_i$
    /// and the power, which is added to the sum. The value is an element, not
    /// a polynomial, so no result is checked or charged beyond the
    /// operations of the coefficient ring, which check and charge their own
    /// results; there is no zero test. Evaluation is a ring homomorphism.
    ///
    /// ```
    /// use kalyx::coefficient::Rationals;
    /// use kalyx::context::CancelFlag;
    /// use kalyx::number::Rational;
    /// use kalyx::polynomial::PolynomialRing;
    /// use kalyx::{Context, Limits, parse};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// let ring = PolynomialRing::new(Rationals, "x", &mut context)?;
    /// let polynomial = ring.expand(&parse("x^2 + 1", &mut context)?, &mut context)?;
    /// let value = ring.evaluate(&polynomial, &Rational::from(2_i64), &mut context)?;
    /// assert_eq!(value, Rational::from(5_i64));
    /// let three = ring.constant(&Rational::from(3_i64), &mut context)?;
    /// let value = ring.evaluate(&three, &Rational::from(0_i64), &mut context)?;
    /// assert_eq!(value, Rational::from(3_i64));
    /// # Ok::<(), kalyx::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// The errors of the operations of the coefficient ring, such as
    /// `ResourceLimit` with `LimitField::IntegerBits` over $\mathbb{Q}$, and
    /// the request failures of the charges.
    pub fn evaluate(
        &self,
        polynomial: &Polynomial<K>,
        value: &K::Element,
        context: &mut Context,
    ) -> Result<K::Element> {
        evaluation::evaluate(self, polynomial, value, context)
    }

    /// The polynomial `polynomial` over the source of `map`, mapped by `map`
    /// coefficient by coefficient into this ring, whose coefficient ring is
    /// taken to be the target of `map`; or [`MapResult::NotInDomain`] when a
    /// coefficient lies outside the domain of `map`.
    ///
    /// The terms are mapped in increasing degree: the image of each
    /// coefficient is tested for zero by the coefficient ring of this ring
    /// and written at the degree of its term when it is not zero, and the
    /// first coefficient outside the domain ends the map. The image is
    /// built in a frame of the context: the map takes a
    /// [`mark`](Context::mark) of the context, enters a frame, which charges
    /// one unit and fails at `max_frames`, and records the cost of the terms
    /// written so far as the cost of the frame after each term written,
    /// which charges one unit and checks that cost with the open frames and
    /// the reserved temporaries at scope `Frame`. On a coefficient outside
    /// the domain, and when the map of a coefficient, a zero test or the cost
    /// of the frame fails, it [`restore`](Context::restore)s the mark, which
    /// closes the frame and leaves [`retained`](Context::retained) at its
    /// value on entry. Otherwise it leaves the frame and checks the
    /// image as every result is checked, then charges one unit for it. The
    /// map of each coefficient and the zero test of each image charge as
    /// `map` and the coefficient ring state.
    ///
    /// ```
    /// use kalyx::coefficient::{IntegerEmbedding, Integers, MapResult, PrimeField};
    /// use kalyx::context::CancelFlag;
    /// use kalyx::number::Integer;
    /// use kalyx::polynomial::PolynomialRing;
    /// use kalyx::{Context, Limits};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// let integers = PolynomialRing::new(Integers, "x", &mut context)?;
    /// let f7 = PrimeField::new(7, &mut context)?;
    /// let residues = PolynomialRing::new(f7, "x", &mut context)?;
    /// let x = integers.generator(&mut context)?;
    /// let square = integers.power(&x, 2, &mut context)?;
    /// let nine = integers.constant(&Integer::from(9_i64), &mut context)?;
    /// let source = integers.add(&square, &nine, &mut context)?;
    /// match residues.map(&IntegerEmbedding::new(f7), &source, &mut context)? {
    ///     MapResult::Mapped(image) => {
    ///         assert_eq!(image.degrees(), &[0, 2]);
    ///         assert_eq!(image.coefficients()[0].value(), 2);
    ///     }
    ///     _ => unreachable!("the map of the integers is total"),
    /// }
    /// # Ok::<(), kalyx::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// `ResourceLimit` with `LimitField::Frames` when `max_frames` frames are
    /// open; with `LimitField::Nodes` or `LimitField::StorageBytes` and the
    /// scope `Frame` when the terms written so far do not fit; for the
    /// image, the errors of [`zero`](PolynomialRing::zero); the errors of
    /// the map and of the zero test; and the request failures of the
    /// charges.
    pub fn map<M>(
        &self,
        map: &M,
        polynomial: &Polynomial<M::Source>,
        context: &mut Context,
    ) -> Result<MapResult<Polynomial<K>>>
    where
        M: CoefficientMap<Target = K>,
    {
        maps::map(self, map, polynomial, context)
    }
}

impl<K> PolynomialRing<K>
where
    K: CoefficientField<Undecided = Infallible>,
{
    /// The division with remainder of `dividend` $= a$ by `divisor` $= b$
    /// over a coefficient field: the quotient $q$ and the remainder $r$,
    /// both canonical, with $a = q b + r$ and $\deg r \lt \deg b$, which
    /// determine them; for $\deg a \lt \deg b$, $q = 0$ and $r = a$.
    ///
    /// The divisor is tested for the zero polynomial first, before any check
    /// or charge. Then the dividend and the divisor are checked against the
    /// limits of the context as a result is checked, before any charge, and
    /// the inverse $u$ of the leading coefficient of $b$ is computed once.
    /// Each step of long division takes the leading term $c x^d$ of the
    /// working remainder $w$, which starts as $a$, while $d \ge \deg b$: it
    /// charges one unit, forms the quotient coefficient $c u$, tested for
    /// zero, and subtracts $(c u) x^{d - \deg b} b$ from $w$ in one loop over
    /// the terms of both, as the contract states. Without a step, the
    /// remainder is a copy of $a$, one unit per term. The quotient terms are
    /// then written in increasing degree, one unit each, and $q$ and $r$ are
    /// checked and charged as results, in this order.
    ///
    /// ```
    /// use kalyx::coefficient::Rationals;
    /// use kalyx::context::CancelFlag;
    /// use kalyx::polynomial::PolynomialRing;
    /// use kalyx::{Context, ErrorKind, FaultKind, Limits, parse};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// let ring = PolynomialRing::new(Rationals, "x", &mut context)?;
    /// let a = ring.expand(&parse("x^3 + 2*x + 1", &mut context)?, &mut context)?;
    /// let b = ring.expand(&parse("x^2 - 1", &mut context)?, &mut context)?;
    /// let division = ring.divide_with_remainder(&a, &b, &mut context)?;
    /// let quotient = ring.to_term(division.quotient(), &mut context)?;
    /// assert_eq!(quotient.display(&mut context)?, "x");
    /// let remainder = ring.to_term(division.remainder(), &mut context)?;
    /// assert_eq!(remainder.display(&mut context)?, "1 + 3*x");
    /// let zero = ring.zero(&mut context)?;
    /// let error = ring.divide_with_remainder(&a, &zero, &mut context).unwrap_err();
    /// assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));
    /// # Ok::<(), kalyx::Error>(())
    /// ```
    ///
    /// The algorithms over a coefficient field exist only for a coefficient
    /// field: a ring of polynomials over the integers has none of them.
    ///
    /// ```compile_fail,E0599
    /// use kalyx::coefficient::Integers;
    /// use kalyx::context::CancelFlag;
    /// use kalyx::polynomial::PolynomialRing;
    /// use kalyx::{Context, Limits};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// let ring = PolynomialRing::new(Integers, "x", &mut context).unwrap();
    /// let x = ring.generator(&mut context).unwrap();
    /// let division = ring.divide_with_remainder(&x, &x, &mut context);
    /// ```
    ///
    /// # Errors
    ///
    /// `Fault(DivisionByZero)` when `divisor` is the zero polynomial, before
    /// any check or charge, without a span; `ResourceLimit` with
    /// `LimitField::Exponent` for the degree of an operand or a result, and
    /// with `LimitField::Nodes` or `LimitField::StorageBytes` and the scope
    /// `Value` for the cost of an operand or a result; the errors of the
    /// coefficient operations; and the request failures of the charges.
    pub fn divide_with_remainder(
        &self,
        dividend: &Polynomial<K>,
        divisor: &Polynomial<K>,
        context: &mut Context,
    ) -> Result<PolynomialDivision<K>> {
        division::divide_with_remainder(self, dividend, divisor, context)
    }

    /// The remainder $r$ of the division of `dividend` by `divisor`: the
    /// remainder of [`divide_with_remainder`](PolynomialRing::divide_with_remainder),
    /// by the same tests, checks and steps without the quotient, whose
    /// coefficients the steps form but whose terms are neither written nor
    /// checked.
    ///
    /// # Errors
    ///
    /// As [`divide_with_remainder`](PolynomialRing::divide_with_remainder).
    pub fn remainder(
        &self,
        dividend: &Polynomial<K>,
        divisor: &Polynomial<K>,
        context: &mut Context,
    ) -> Result<Polynomial<K>> {
        division::remainder(self, dividend, divisor, context)
    }

    /// The monic form of `polynomial`: the polynomial times the inverse of
    /// its leading coefficient, whose leading coefficient is 1; the zero
    /// polynomial is its own monic form. This convention is fixed here: no
    /// parameter chooses it and the result does not name it.
    ///
    /// The zero polynomial is returned as `zero` returns it. Otherwise the
    /// inverse $u$ of the leading coefficient is computed, and each term
    /// charges one unit and is multiplied by $u$, the product tested for
    /// zero; the result is checked and charged.
    ///
    /// ```
    /// use kalyx::coefficient::Rationals;
    /// use kalyx::context::CancelFlag;
    /// use kalyx::polynomial::PolynomialRing;
    /// use kalyx::{Context, Limits, parse};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// let ring = PolynomialRing::new(Rationals, "x", &mut context)?;
    /// let polynomial = ring.expand(&parse("2*x + 1", &mut context)?, &mut context)?;
    /// let monic = ring.monic(&polynomial, &mut context)?;
    /// assert_eq!(ring.to_term(&monic, &mut context)?.display(&mut context)?, "1/2 + x");
    /// let zero = ring.zero(&mut context)?;
    /// assert!(ring.monic(&zero, &mut context)?.is_zero());
    /// # Ok::<(), kalyx::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// As [`zero`](PolynomialRing::zero), and the errors of the coefficient
    /// operations.
    pub fn monic(
        &self,
        polynomial: &Polynomial<K>,
        context: &mut Context,
    ) -> Result<Polynomial<K>> {
        division::monic(self, polynomial, context)
    }

    /// The greatest common divisor of `left` and `right`, monic: the monic
    /// form of the last remainder of the Euclidean algorithm that is not
    /// zero. So $\gcd(0, 0) = 0$, $\gcd(p, 0)$ is the monic form of $p$, and
    /// the GCD with a nonzero constant is 1. This normalization is fixed
    /// here: no parameter chooses it and the result does not name it.
    ///
    /// While the second of the two remainders, which start as `left` and
    /// `right`, is not zero, a round charges one unit and replaces them by
    /// the second and the remainder of the first by the second, as
    /// [`remainder`](PolynomialRing::remainder) forms it, with its checks
    /// and charges; then the last remainder that is not zero is made monic
    /// as [`monic`](PolynomialRing::monic) makes it, whose result is the
    /// GCD.
    ///
    /// ```
    /// use kalyx::coefficient::Rationals;
    /// use kalyx::context::CancelFlag;
    /// use kalyx::polynomial::PolynomialRing;
    /// use kalyx::{Context, Limits, parse};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// let ring = PolynomialRing::new(Rationals, "x", &mut context)?;
    /// let a = ring.expand(&parse("2*x^2 - 2", &mut context)?, &mut context)?;
    /// let b = ring.expand(&parse("x^2 + 2*x + 1", &mut context)?, &mut context)?;
    /// let gcd = ring.gcd(&a, &b, &mut context)?;
    /// assert_eq!(ring.to_term(&gcd, &mut context)?.display(&mut context)?, "1 + x");
    /// let zero = ring.zero(&mut context)?;
    /// assert!(ring.gcd(&zero, &zero, &mut context)?.is_zero());
    /// # Ok::<(), kalyx::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// As [`remainder`](PolynomialRing::remainder), without
    /// `DivisionByZero`.
    pub fn gcd(
        &self,
        left: &Polynomial<K>,
        right: &Polynomial<K>,
        context: &mut Context,
    ) -> Result<Polynomial<K>> {
        division::gcd(self, left, right, context)
    }

    /// The extended GCD of `left` $= a$ and `right` $= b$: the cofactors
    /// $s$ and $t$ and the monic GCD $g$ of [`gcd`](PolynomialRing::gcd),
    /// with $s a + t b = g$, and the cofactors those of lowest degree. When
    /// $b$ is zero, $t = 0$, and $s = 0$ too when $a$ is zero; when $b$ is a
    /// nonzero constant multiple of $g$, $s = 0$, whatever $a$ is; when $a$
    /// is a nonzero constant multiple of $g$ and $b$ is not, $t = 0$;
    /// otherwise $\deg s \lt \deg b - \deg g$ and
    /// $\deg t \lt \deg a - \deg g$. This choice of the cofactors is fixed
    /// here: no parameter chooses it and the result does not name it.
    ///
    /// The polynomials one and zero are built first, as
    /// [`one`](PolynomialRing::one) and [`zero`](PolynomialRing::zero) build
    /// them. The extended Euclidean algorithm starts from the states
    /// $(1, 0, a)$ and $(0, 1, b)$, each a remainder with its cofactors;
    /// while the remainder of the second is not zero, a round charges one
    /// unit, divides the first remainder by the second with
    /// [`divide_with_remainder`](PolynomialRing::divide_with_remainder),
    /// giving $(q, r)$, and forms the cofactors of $r$, those of the first
    /// state less $q$ times those of the second, with
    /// [`multiply`](PolynomialRing::multiply) and
    /// [`subtract`](PolynomialRing::subtract). The last state whose
    /// remainder is not zero is multiplied by the inverse of the leading
    /// coefficient of its remainder, $s$, $t$ and $g$ in this order, each as
    /// [`monic`](PolynomialRing::monic) multiplies and then checked and
    /// charged; both operands zero give $(0, 0, 0)$, three results.
    ///
    /// ```
    /// use kalyx::coefficient::Rationals;
    /// use kalyx::context::CancelFlag;
    /// use kalyx::polynomial::PolynomialRing;
    /// use kalyx::{Context, Limits, parse};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// let ring = PolynomialRing::new(Rationals, "x", &mut context)?;
    /// let a = ring.expand(&parse("x^2 - 1", &mut context)?, &mut context)?;
    /// let b = ring.expand(&parse("x - 1", &mut context)?, &mut context)?;
    /// let bezout = ring.extended_gcd(&a, &b, &mut context)?;
    /// assert!(bezout.left().is_zero());
    /// assert_eq!(ring.to_term(bezout.right(), &mut context)?.display(&mut context)?, "1");
    /// assert_eq!(ring.to_term(bezout.gcd(), &mut context)?.display(&mut context)?, "-1 + x");
    /// # Ok::<(), kalyx::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// As [`gcd`](PolynomialRing::gcd).
    pub fn extended_gcd(
        &self,
        left: &Polynomial<K>,
        right: &Polynomial<K>,
        context: &mut Context,
    ) -> Result<PolynomialBezout<K>> {
        division::extended_gcd(self, left, right, context)
    }

    /// The power `base` $= a$ to `exponent` $= k$ modulo `modulus` $= m$:
    /// the remainder of $a^k$ by $m$, canonical and of degree below
    /// $\deg m$. $a^0$ is the remainder of 1 by $m$, also for $a = 0$, so
    /// every power modulo a nonzero constant is zero. This convention is
    /// fixed here: no parameter chooses it and the result does not name it.
    ///
    /// The modulus is tested for the zero polynomial first, before any check
    /// or charge. For $k = 0$ the result is the remainder of the polynomial
    /// [`one`](PolynomialRing::one) by $m$, and $a$ is not read. For
    /// $k \ge 1$ the power starts from the remainder $a'$ of $a$ by $m$, and
    /// each bit of $k$ below its highest one, from the top, charges one
    /// unit, squares the power and takes its remainder by $m$, and, when the
    /// bit is set, multiplies it by $a'$ and takes the remainder by $m$, each
    /// as [`multiply`](PolynomialRing::multiply) and
    /// [`remainder`](PolynomialRing::remainder) with their checks and
    /// charges. The exponent is not checked against `max_exponent`, but each
    /// product, of degree up to $2 \deg m - 2$, is checked as a result is.
    ///
    /// ```
    /// use kalyx::coefficient::Rationals;
    /// use kalyx::context::CancelFlag;
    /// use kalyx::polynomial::PolynomialRing;
    /// use kalyx::{Context, Limits, parse};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// let ring = PolynomialRing::new(Rationals, "x", &mut context)?;
    /// let x = ring.generator(&mut context)?;
    /// let modulus = ring.expand(&parse("x^2 + 1", &mut context)?, &mut context)?;
    /// let power = ring.power_mod(&x, 5, &modulus, &mut context)?;
    /// assert_eq!(ring.to_term(&power, &mut context)?.display(&mut context)?, "x");
    /// let power = ring.power_mod(&x, 1 << 40, &modulus, &mut context)?;
    /// assert_eq!(ring.to_term(&power, &mut context)?.display(&mut context)?, "1");
    /// let three = ring.expand(&parse("3", &mut context)?, &mut context)?;
    /// assert!(ring.power_mod(&x, 0, &three, &mut context)?.is_zero());
    /// # Ok::<(), kalyx::Error>(())
    /// ```
    ///
    /// The prime fields have no modular power of their own: the one
    /// algorithm is this method of the polynomial ring. The path below does
    /// not resolve to a `power_mod` of a prime field, as an inherent method
    /// or a method of the coefficient traits.
    ///
    /// ```compile_fail,E0599
    /// use kalyx::coefficient::{CoefficientField, CoefficientRing, PrimeField};
    ///
    /// let power_mod = PrimeField::power_mod;
    /// ```
    ///
    /// # Errors
    ///
    /// As [`divide_with_remainder`](PolynomialRing::divide_with_remainder),
    /// with `DivisionByZero` for the zero polynomial `modulus`, before any
    /// check or charge, whatever the exponent.
    pub fn power_mod(
        &self,
        base: &Polynomial<K>,
        exponent: u64,
        modulus: &Polynomial<K>,
        context: &mut Context,
    ) -> Result<Polynomial<K>> {
        division::power_mod(self, base, exponent, modulus, context)
    }
}

impl PolynomialRing<Rationals> {
    /// The polynomial of `term`: its expansion in $\mathbb{Q}\[x\]$ for the
    /// variable $x$ of this ring.
    ///
    /// The depth of the term is checked against `max_depth` first, before
    /// any charge. Then the term is walked with a stack on the heap, the
    /// children of a node in their stored order, and every occurrence of a
    /// node charges one unit when it is entered, before its children, while
    /// its polynomial is formed after theirs: a number is a constant, the
    /// variable is $x$, a power with a nonnegative exponent is the power of
    /// the polynomial of its base, a product multiplies the constant of its
    /// coefficient by the polynomials of its factors, and a sum adds the
    /// polynomials of its monomials, each the constant of its coefficient
    /// times the polynomial of its core, to the constant of its constant.
    /// Coefficients that cancel leave no term, so the expansion of
    /// `(x + 1)^2 - x^2 - 2*x - 1` is the zero polynomial.
    ///
    /// ```
    /// use kalyx::coefficient::Rationals;
    /// use kalyx::context::CancelFlag;
    /// use kalyx::polynomial::PolynomialRing;
    /// use kalyx::{Context, ErrorKind, FaultKind, Limits, parse};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// let ring = PolynomialRing::new(Rationals, "x", &mut context)?;
    /// let term = parse("(x + 1)^2 - x^2 - 2*x - 1", &mut context)?;
    /// assert!(ring.expand(&term, &mut context)?.is_zero());
    /// let term = parse("x + y", &mut context)?;
    /// let error = ring.expand(&term, &mut context).unwrap_err();
    /// assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::UnknownSymbol));
    /// let term = parse("(x^2 - 1)/(x - 1)", &mut context)?;
    /// let error = ring.expand(&term, &mut context).unwrap_err();
    /// assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::NotPolynomial));
    /// # Ok::<(), kalyx::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// The first failure of the walk, in the order that the component contract
    /// states: `ResourceLimit` with `LimitField::Depth` for the depth of the
    /// term, before any charge; `Fault(UnknownSymbol)` for a symbol other than
    /// the variable; `Fault(NotPolynomial)` for a power with a negative
    /// exponent, after its base, for a call, before its arguments, and for a
    /// named constant; and the errors of the operations of the ring and of the
    /// charges, each node charged when it is entered, before its children.
    pub fn expand(&self, term: &Term, context: &mut Context) -> Result<Polynomial> {
        expansion::expand(self, term, context)
    }

    /// The canonical term of `polynomial`: the sum of the terms $c x^k$ of
    /// its terms, each charged one unit and built through the constructors
    /// of the term core, which check and charge every node. The symbol of
    /// the variable is built once, when there is a term of positive degree,
    /// and the zero polynomial is the number 0.
    ///
    /// # Errors
    ///
    /// The errors of the constructors of the term core, such as
    /// `ResourceLimit` with `LimitField::IntegerBits` for a coefficient
    /// beyond `max_integer_bits`, with `LimitField::Exponent` for a degree
    /// beyond `max_exponent`, and with `LimitField::Nodes`,
    /// `LimitField::StorageBytes` or `LimitField::Depth` for a node; and the
    /// request failures of the charges.
    pub fn to_term(&self, polynomial: &Polynomial, context: &mut Context) -> Result<Term> {
        conversion::to_term(self, polynomial, context)
    }

    /// The derivative of `term` by the variable of this ring, as a term: the
    /// expansion of `term`, its [`derivative`](PolynomialRing::derivative)
    /// and the term of the result, in that order.
    ///
    /// ```
    /// use kalyx::coefficient::Rationals;
    /// use kalyx::context::CancelFlag;
    /// use kalyx::polynomial::PolynomialRing;
    /// use kalyx::{Context, Limits, parse};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// let ring = PolynomialRing::new(Rationals, "t", &mut context)?;
    /// let term = parse("(t^3 - 2*t)/3", &mut context)?;
    /// let derivative = ring.differentiate(&term, &mut context)?;
    /// assert_eq!(derivative.display(&mut context)?, "-2/3 + t^2");
    /// # Ok::<(), kalyx::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// The errors of [`expand`](PolynomialRing::expand),
    /// [`derivative`](PolynomialRing::derivative) and
    /// [`to_term`](PolynomialRing::to_term).
    pub fn differentiate(&self, term: &Term, context: &mut Context) -> Result<Term> {
        let polynomial = self.expand(term, context)?;
        let derivative = self.derivative(&polynomial, context)?;
        self.to_term(&derivative, context)
    }
}

impl<K: CoefficientRing> Polynomial<K> {
    /// The degree: the highest degree of a term, or `None` for the zero
    /// polynomial.
    #[must_use]
    pub fn degree(&self) -> Option<u64> {
        self.terms.last_degree()
    }

    /// Whether this is the zero polynomial, which has no term.
    #[must_use]
    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    /// The degrees of the terms, in increasing order.
    #[must_use]
    pub fn degrees(&self) -> &[u64] {
        self.terms.degrees()
    }

    /// The coefficients of the terms, in the order of
    /// [`degrees`](Polynomial::degrees): the coefficient of the term of
    /// degree `degrees()[i]` is `coefficients()[i]`, and none is zero.
    #[must_use]
    pub fn coefficients(&self) -> &[K::Element] {
        self.terms.coefficients()
    }
}

impl<K: CoefficientRing> Clone for Polynomial<K> {
    /// A copy of the terms.
    fn clone(&self) -> Self {
        Self {
            terms: self.terms.clone(),
        }
    }
}

impl<K: CoefficientRing> fmt::Debug for Polynomial<K> {
    /// A shallow view: the degree and the number of terms, never the
    /// coefficients, so the output does not grow with the polynomial.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Polynomial")
            .field("degree", &self.degree())
            .field("terms", &self.terms.len())
            .finish_non_exhaustive()
    }
}
