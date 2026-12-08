//! The coefficient-field trait: the element operations of the rings and
//! fields whose elements are the coefficients of polynomials, with the field
//! of rational numbers $\mathbb{Q}$, [`Rationals`], the prime fields
//! $\mathbb F_p$ of the primes $p \lt 2^{32}$, [`PrimeField`], the simple
//! algebraic number fields $\mathbb{Q}(a)$, [`NumberField`] (built from an
//! [`IrreducibleCertificate`] with elements [`NumberFieldElement`]), the ring
//! of integers $\mathbb{Z}$, [`Integers`], the residue rings $\mathbb{Z}/n$,
//! [`ResidueRing`], and the maps between them ([`IntegerEmbedding`],
//! [`RationalEmbedding`], and [`RationalReduction`]).
//!
//! A trait is implemented by a value that describes the ring or field, its
//! *parent structure*, and the elements are its associated type: [`Rationals`]
//! is a zero-sized parent whose elements are [`Rational`]s. A field defined
//! by data known only at run time takes the same shape, and its elements do
//! not repeat the parent: a [`PrimeField`] holds its prime modulus, and its
//! elements are the [`PrimeResidue`]s $0 \le r \lt p$; a [`NumberField`] holds
//! its certified minimal polynomial $m \in \mathbb{Q}[a]$, and its elements
//! are the reduced [`NumberFieldElement`]s of degree below $\deg(m)$.
//!
//! There are two layers. [`CoefficientRing`] holds the ring operations and the
//! zero test; [`CoefficientField`] adds the inverse and the quotient, so a
//! division algorithm bounded by `CoefficientField` cannot be called on a ring
//! that is not a field. Every method takes the parent as `&self`, and every
//! method but [`measure`](CoefficientRing::measure) takes the request context
//! last and returns a `Result`; `measure`, the storage cost of an element,
//! takes no context and charges nothing. A ring that is not a field has the
//! result-state subtraits [`ExactDivision`] and [`UnitInverse`] instead, and
//! a map between two parents implements [`CoefficientMap`]. The univariate
//! polynomial rings of [`crate::polynomial`] and the multivariate polynomial
//! rings of [`crate::multivariate`] implement [`CoefficientRing`] as well,
//! over every ring whose zero test always decides, and neither subtrait.
//! Every trait of the module is sealed: only this library implements them,
//! so later releases can add required methods without breaking callers,
//! and callers cannot define their own coefficient fields yet. No trait has
//! a default method.
//!
//! ```
//! use kalyx::coefficient::{CoefficientField, CoefficientRing, Rationals, ZeroTest};
//! use kalyx::context::{CancelFlag, Storage};
//! use kalyx::number::Integer;
//! use kalyx::{Context, Limits};
//!
//! let mut context = Context::new(Limits::new(), CancelFlag::new());
//! let q = Rationals;
//! let three = q.from_integer(&Integer::from(3_i64), &mut context)?;
//! let third = q.inverse(&three, &mut context)?;
//! let one = q.multiply(&three, &third, &mut context)?;
//! assert_eq!(one, q.one(&mut context)?);
//! let zero = q.subtract(&one, &one, &mut context)?;
//! assert_eq!(q.zero_test(&zero, &mut context)?, ZeroTest::Zero);
//! // 1/3 costs one node and |1| + |3| + 3 = 6 bytes.
//! assert_eq!(q.measure(&third), Storage::new(1, 6));
//! # Ok::<(), kalyx::Error>(())
//! ```
//!
//! The rules of this module are stated in the component contract,
//! `docs/components/numbers/contract.md`.

use std::convert::Infallible;

use crate::context::{Storage, StorageCost};
use crate::multivariate::MultivariateRing;
use crate::number::{Integer, Rational};
use crate::polynomial::PolynomialRing;
use crate::{Context, Error, FaultKind, LimitField, Result};

mod certificate;
mod integers;
mod maps;
mod number_field;
mod prime;
mod residue;
#[cfg(test)]
pub(crate) mod test_fields;
#[cfg(test)]
mod tests;

pub use certificate::IrreducibleCertificate;
pub use integers::Integers;
pub use maps::{IntegerEmbedding, RationalEmbedding, RationalReduction};
pub use number_field::{NumberField, NumberFieldElement};
pub use prime::{PrimeField, PrimeResidue};
pub use residue::ResidueRing;

mod sealed {
    /// The seal of the coefficient traits: implemented only in this library.
    pub trait Sealed {}
}

// The polynomial rings implement `CoefficientRing` in `crate::polynomial`
// and `crate::multivariate`, which cannot name the seal, so the seal is
// implemented here.
impl<K: CoefficientRing> sealed::Sealed for PolynomialRing<K> {}
impl<K: CoefficientRing> sealed::Sealed for MultivariateRing<K> {}

/// The answer of a zero test: the element is zero, it is not, or the test
/// cannot decide, with the reason `U` that the ring gives.
///
/// The three cases are mathematically complete, so this enum is the one
/// public enum of the library that is not `#[non_exhaustive]`. A ring whose
/// zero test always decides has the reason type [`Infallible`], so
/// `Undecided` cannot occur.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ZeroTest<U> {
    /// The element is zero.
    Zero,
    /// The element is not zero.
    Nonzero,
    /// The test cannot decide, for the reason given.
    Undecided(U),
}

/// The element operations of a commutative ring with one, implemented by its
/// parent structure.
///
/// The methods assume that their elements belong to `self`; whether two
/// parents are the same is checked with
/// [`same_parent`](CoefficientRing::same_parent) only where a parent and an
/// element are stored together. Each operation checks the sizes of its
/// result before it works, charges the context for itself, and charges an
/// amount that depends only on its operands. Code generic over the trait
/// takes the storage cost of an element only from
/// [`measure`](CoefficientRing::measure).
///
/// The trait is sealed: a type outside this library cannot implement it, even
/// with every method, since the seal is in a private module.
///
/// ```compile_fail,E0603
/// use kalyx::coefficient::{CoefficientRing, ZeroTest};
/// use kalyx::context::Storage;
/// use kalyx::number::Integer;
/// use kalyx::{Context, Result};
///
/// struct Mine;
///
/// impl kalyx::coefficient::sealed::Sealed for Mine {}
///
/// impl CoefficientRing for Mine {
///     type Element = ();
///     type Undecided = ();
///     fn same_parent(&self, _: &Self, _: &mut Context) -> Result<bool> { Ok(true) }
///     fn zero(&self, _: &mut Context) -> Result<()> { Ok(()) }
///     fn one(&self, _: &mut Context) -> Result<()> { Ok(()) }
///     fn from_integer(&self, _: &Integer, _: &mut Context) -> Result<()> { Ok(()) }
///     fn negate(&self, _: &(), _: &mut Context) -> Result<()> { Ok(()) }
///     fn add(&self, _: &(), _: &(), _: &mut Context) -> Result<()> { Ok(()) }
///     fn subtract(&self, _: &(), _: &(), _: &mut Context) -> Result<()> { Ok(()) }
///     fn multiply(&self, _: &(), _: &(), _: &mut Context) -> Result<()> { Ok(()) }
///     fn zero_test(&self, _: &(), _: &mut Context) -> Result<ZeroTest<()>> {
///         Ok(ZeroTest::Zero)
///     }
///     fn measure(&self, _: &()) -> Storage { Storage::new(1, 0) }
/// }
/// ```
pub trait CoefficientRing: sealed::Sealed {
    /// The type of the elements. It need not have an equality: elements whose
    /// representation is not unique compare through the ring.
    type Element: Clone;

    /// Why the zero test could not decide; [`Infallible`] for a ring whose
    /// zero test always decides.
    type Undecided;

    /// Whether `self` and `other` are the same ring, by their defining data.
    ///
    /// # Errors
    ///
    /// The request failures of the context, for a ring whose comparison is
    /// charged.
    fn same_parent(&self, other: &Self, context: &mut Context) -> Result<bool>;

    /// The zero of the ring.
    ///
    /// # Errors
    ///
    /// The limits and request failures of the context.
    fn zero(&self, context: &mut Context) -> Result<Self::Element>;

    /// The one of the ring.
    ///
    /// # Errors
    ///
    /// The limits and request failures of the context.
    fn one(&self, context: &mut Context) -> Result<Self::Element>;

    /// The image $n \cdot 1$ of the integer `n`.
    ///
    /// # Errors
    ///
    /// The limits and request failures of the context.
    #[allow(
        clippy::wrong_self_convention,
        reason = "the image of an integer in the ring that `self` describes needs the ring"
    )]
    fn from_integer(&self, n: &Integer, context: &mut Context) -> Result<Self::Element>;

    /// The negation $-a$.
    ///
    /// # Errors
    ///
    /// The limits and request failures of the context.
    fn negate(&self, a: &Self::Element, context: &mut Context) -> Result<Self::Element>;

    /// The sum $a + b$.
    ///
    /// # Errors
    ///
    /// The limits and request failures of the context.
    fn add(
        &self,
        a: &Self::Element,
        b: &Self::Element,
        context: &mut Context,
    ) -> Result<Self::Element>;

    /// The difference $a - b$.
    ///
    /// # Errors
    ///
    /// The limits and request failures of the context.
    fn subtract(
        &self,
        a: &Self::Element,
        b: &Self::Element,
        context: &mut Context,
    ) -> Result<Self::Element>;

    /// The product $a \cdot b$.
    ///
    /// # Errors
    ///
    /// The limits and request failures of the context.
    fn multiply(
        &self,
        a: &Self::Element,
        b: &Self::Element,
        context: &mut Context,
    ) -> Result<Self::Element>;

    /// Whether `a` is zero: a decided answer is correct, and
    /// [`ZeroTest::Undecided`] carries the reason when the ring cannot decide.
    ///
    /// # Errors
    ///
    /// The request failures of the context, for a ring whose zero test is
    /// charged.
    fn zero_test(
        &self,
        a: &Self::Element,
        context: &mut Context,
    ) -> Result<ZeroTest<Self::Undecided>>;

    /// The storage cost of `a` as a value of its own: its nodes and logical
    /// bytes by the storage rules of the context. The storage formula of a
    /// value that holds coefficients, such as a polynomial, adds this cost for
    /// each of them.
    ///
    /// The cost depends only on the parent and the element. The method takes
    /// no context, charges nothing and cannot fail, as
    /// [`StorageCost::storage`] does; an element whose cost cannot be
    /// computed in constant time keeps its cost from when it was built, and
    /// this method reads it. Code generic over the trait, such as the
    /// polynomials, takes the cost of a coefficient only from here.
    fn measure(&self, a: &Self::Element) -> Storage;
}

/// The element operations of a field beyond those of its ring: the inverse
/// and the quotient.
///
/// Both fail with `Fault(DivisionByZero)` on a zero element or divisor. A
/// field whose zero test is structural tests the divisor before any charge
/// of the operation; a field whose zero test is charged pays for the test
/// first.
pub trait CoefficientField: CoefficientRing {
    /// The inverse $a^{-1}$ of a nonzero `a`.
    ///
    /// # Errors
    ///
    /// `Fault(DivisionByZero)` when `a` is zero; the limits and request
    /// failures of the context.
    fn inverse(&self, a: &Self::Element, context: &mut Context) -> Result<Self::Element>;

    /// The quotient $a / b$ for a nonzero `b`.
    ///
    /// # Errors
    ///
    /// `Fault(DivisionByZero)` when `b` is zero; the limits and request
    /// failures of the context.
    fn divide(
        &self,
        a: &Self::Element,
        b: &Self::Element,
        context: &mut Context,
    ) -> Result<Self::Element>;
}

/// The outcome of an exact division in a ring that is not a field: the
/// quotient when the divisor divides the dividend, and otherwise the result
/// state `Inexact`.
///
/// `Inexact` is a value of the answer, neither an error nor a rounded
/// quotient; a zero divisor is not an outcome but the request failure
/// `Fault(DivisionByZero)`. It is the outcome of
/// [`ExactDivision::exact_divide`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum RingQuotient<E> {
    /// The divisor divides the dividend, with this quotient.
    Quotient(E),
    /// The divisor does not divide the dividend.
    Inexact,
}

/// The outcome of the inverse of a unit in a ring that is not a field: the
/// inverse of a unit, and otherwise the result state `NonUnit` with a
/// divisor that shows that the element is not a unit.
///
/// `NonUnit` is a value of the answer, not an error; the inverse of zero in
/// a ring other than the zero ring is not an outcome but the request
/// failure `Fault(DivisionByZero)`. It is the outcome of
/// [`UnitInverse::unit_inverse`], whose implementations state the divisor.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum RingInverse<E> {
    /// The element is a unit, with this inverse.
    Inverse(E),
    /// The element is not a unit; the divisor shows it.
    NonUnit(Integer),
}

/// The result-state subtrait of exact division, for a ring that is not a
/// field, such as the integers.
///
/// Sealed through [`CoefficientRing`], so only this library implements it.
pub trait ExactDivision: CoefficientRing {
    /// The quotient $a / b$ when $b$ divides $a$, and otherwise
    /// [`RingQuotient::Inexact`].
    ///
    /// # Errors
    ///
    /// `Fault(DivisionByZero)` when `b` is zero, $0 / 0$ included, before
    /// any check or charge of the division; the limits and request failures
    /// of the context.
    fn exact_divide(
        &self,
        a: &Self::Element,
        b: &Self::Element,
        context: &mut Context,
    ) -> Result<RingQuotient<Self::Element>>;
}

/// The result-state subtrait of the inverse of a unit, for a ring that is
/// not a field, such as the integers and the residue rings.
///
/// Sealed through [`CoefficientRing`], so only this library implements it.
pub trait UnitInverse: CoefficientRing {
    /// The inverse of `a` when `a` is a unit, and otherwise
    /// [`RingInverse::NonUnit`] with a divisor that the implementation
    /// states.
    ///
    /// # Errors
    ///
    /// `Fault(DivisionByZero)` when `a` is zero in a ring other than the
    /// zero ring, before any check or charge; the limits and request
    /// failures of the context.
    fn unit_inverse(
        &self,
        a: &Self::Element,
        context: &mut Context,
    ) -> Result<RingInverse<Self::Element>>;
}

/// The outcome of a map between coefficient structures: the image of an
/// element in the domain of the map, and otherwise the result state
/// `NotInDomain`.
///
/// `NotInDomain` is a value of the answer, not an error: it refines the
/// mathematical state `NotApplicable` for one element and one map, and
/// apart from the checks and charges of the request context a map never
/// fails. It is the outcome of [`CoefficientMap::map`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum MapResult<E> {
    /// The element maps to this image.
    Mapped(E),
    /// The element lies outside the domain of the map.
    NotInDomain,
}

/// A map between two coefficient structures, over a source parent and a
/// target parent: a ring homomorphism from a subring of the source, its
/// domain, into the target.
///
/// On its domain a map preserves zero, one, sums and products, and an
/// element outside the domain gives [`MapResult::NotInDomain`]; a total map
/// has the whole source as its domain. A map holds its target parent; the
/// source parents of the maps of this release are zero-sized. Sealed, so
/// only this library implements it.
pub trait CoefficientMap: sealed::Sealed {
    /// The ring that the map starts from.
    type Source: CoefficientRing;
    /// The ring that the map goes to.
    type Target: CoefficientRing;

    /// The source parent.
    fn source(&self) -> &Self::Source;

    /// The target parent.
    fn target(&self) -> &Self::Target;

    /// The image of the element `a` of the source, or
    /// [`MapResult::NotInDomain`].
    ///
    /// # Errors
    ///
    /// The limits and request failures of the context, with the checks and
    /// charges that the map states; never an error for an element outside
    /// the domain.
    fn map(
        &self,
        a: &<Self::Source as CoefficientRing>::Element,
        context: &mut Context,
    ) -> Result<MapResult<<Self::Target as CoefficientRing>::Element>>;
}

/// The pair check: succeeds when `left` and `right` are the same parent by
/// [`same_parent`](CoefficientRing::same_parent), and fails with
/// `Fault(VariableMismatch)` when they are not.
///
/// A layer that stores a parent together with an element calls it before it
/// combines the elements of two such pairs, so that elements of different
/// parents, such as residues modulo two different primes, never meet in an
/// operation; the methods of the traits assume that their elements belong
/// to `self` and do not call it. Its checks and charges are those of
/// `same_parent`, which for [`Rationals`] and [`PrimeField`] charges
/// nothing.
///
/// # Errors
///
/// `Fault(VariableMismatch)` when the parents differ; the request failures
/// of `same_parent`, for a ring whose comparison is charged.
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "no layer stores a parent together with an element yet; its unit test calls it"
    )
)]
pub(crate) fn require_same_parent<K: CoefficientRing>(
    left: &K,
    right: &K,
    context: &mut Context,
) -> Result<()> {
    if left.same_parent(right, context)? {
        Ok(())
    } else {
        Err(Error::new(
            FaultKind::VariableMismatch,
            None,
            "the values belong to different parent structures",
        ))
    }
}

/// The field $\mathbb{Q}$ of rational numbers, whose elements are the
/// canonical [`Rational`]s.
///
/// Its zero test is structural and always decides, so its reason type is
/// [`Infallible`]. Its operations are those of [`Rational`], with the same
/// checks and charges; [`zero`](CoefficientRing::zero),
/// [`one`](CoefficientRing::one) and
/// [`from_integer`](CoefficientRing::from_integer) check the bits of the new
/// element and charge one unit each.
/// [`same_parent`](CoefficientRing::same_parent) and
/// [`zero_test`](CoefficientRing::zero_test) take constant time and charge
/// nothing: there is only one $\mathbb{Q}$, and its zero test reads the
/// numerator. [`measure`](CoefficientRing::measure) is the storage cost of
/// a rational, one node and $\lvert n \rvert + \lvert d \rvert + 3$ bytes
/// for $n/d$, where $\lvert k \rvert$ is the bit length of $k$: the value
/// of [`StorageCost`] for [`Rational`], in constant time.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Rationals;

impl sealed::Sealed for Rationals {}

/// The work units charged for a new element of [`Rationals`].
const ELEMENT_CHARGE: u64 = 1;

/// Admits a new element of [`Rationals`] with `bits` bits, at least 1 since
/// its denominator is 1: checks them against `max_integer_bits`, then charges
/// one unit. The caller builds the element only afterwards, so a rejected
/// element builds nothing but its error.
fn admit_element(bits: u64, context: &mut Context) -> Result<()> {
    context.check(LimitField::IntegerBits, bits.max(1))?;
    context.charge(ELEMENT_CHARGE)
}

impl CoefficientRing for Rationals {
    type Element = Rational;
    type Undecided = Infallible;

    /// Always `true`, without a charge.
    fn same_parent(&self, _other: &Self, _context: &mut Context) -> Result<bool> {
        Ok(true)
    }

    /// $0/1$.
    fn zero(&self, context: &mut Context) -> Result<Rational> {
        admit_element(1, context)?;
        Ok(Rational::from(0_i64))
    }

    /// $1/1$.
    fn one(&self, context: &mut Context) -> Result<Rational> {
        admit_element(1, context)?;
        Ok(Rational::from(1_i64))
    }

    /// $n/1$.
    fn from_integer(&self, n: &Integer, context: &mut Context) -> Result<Rational> {
        admit_element(n.bits(), context)?;
        Ok(Rational::from(n.clone()))
    }

    fn negate(&self, a: &Rational, context: &mut Context) -> Result<Rational> {
        a.negate(context)
    }

    fn add(&self, a: &Rational, b: &Rational, context: &mut Context) -> Result<Rational> {
        a.add(b, context)
    }

    fn subtract(&self, a: &Rational, b: &Rational, context: &mut Context) -> Result<Rational> {
        a.subtract(b, context)
    }

    fn multiply(&self, a: &Rational, b: &Rational, context: &mut Context) -> Result<Rational> {
        a.multiply(b, context)
    }

    /// [`ZeroTest::Zero`] or [`ZeroTest::Nonzero`], from the numerator,
    /// without a charge.
    fn zero_test(&self, a: &Rational, _context: &mut Context) -> Result<ZeroTest<Infallible>> {
        if a.is_zero() {
            Ok(ZeroTest::Zero)
        } else {
            Ok(ZeroTest::Nonzero)
        }
    }

    /// One node and $\lvert n \rvert + \lvert d \rvert + 3$ bytes for
    /// $n/d$, saturating at `u64::MAX`.
    fn measure(&self, a: &Rational) -> Storage {
        a.storage()
    }
}

impl CoefficientField for Rationals {
    fn inverse(&self, a: &Rational, context: &mut Context) -> Result<Rational> {
        a.inverse(context)
    }

    fn divide(&self, a: &Rational, b: &Rational, context: &mut Context) -> Result<Rational> {
        a.divide(b, context)
    }
}
