//! The polynomial ring as a coefficient ring: the implementation of
//! `CoefficientRing` for `PolynomialRing<K>`, over every coefficient ring
//! `K` whose zero test always decides, so that a polynomial ring is the
//! coefficient ring of another one, as $\mathbb{Q}\[x\]$ is that of
//! $\mathbb{Q}\[x\]\[y\]$.
//!
//! The methods are the operations of the ring, one implementation: each
//! calls the shared algorithm that the inherent operation of the same name
//! calls, with the same checks and charges. They are kept in a file of
//! their own, apart from the inherent operations of `src/polynomial.rs`, so
//! that each function has a key of its own in the inventory of the proof
//! tooling.

use std::convert::Infallible;

use crate::coefficient::{CoefficientRing, ZeroTest};
use crate::context::Storage;
use crate::number::Integer;
use crate::{Context, Result};

use super::arithmetic;
use super::expansion::{same_name, shorter};
use super::terms::PolynomialTerms;
use super::{Polynomial, PolynomialRing};

/// The polynomial ring $K\[x\]$ as a coefficient ring, with the polynomials
/// as its elements and a zero test that always decides.
///
/// The ring operations are the inherent operations of
/// [`PolynomialRing`], with their checks and charges, and method syntax
/// reaches those. `zero_test` reads the stored form and `measure` is
/// [`storage`](PolynomialRing::storage); neither charges.
/// [`same_parent`](CoefficientRing::same_parent) compares the coefficient
/// rings and the names of the variables. A polynomial ring is a ring and
/// not a field: it implements neither `CoefficientField` nor exact division
/// nor the inverse of a unit.
///
/// ```compile_fail,E0277
/// use kalyx::coefficient::{CoefficientField, Rationals};
/// use kalyx::context::CancelFlag;
/// use kalyx::polynomial::PolynomialRing;
/// use kalyx::{Context, Limits};
///
/// fn field<F: CoefficientField>(_: &F) {}
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let ring = PolynomialRing::new(Rationals, "x", &mut context).unwrap();
/// field(&ring);
/// ```
impl<K> CoefficientRing for PolynomialRing<K>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    type Element = Polynomial<K>;
    type Undecided = Infallible;

    /// Whether the coefficient rings are the same, by the `same_parent` of
    /// the coefficient ring, and the variables have the same name: first
    /// the comparison of the coefficient rings, with its charges, then one
    /// unit per byte of the shorter of the two names, charged whatever the
    /// coefficient rings gave, then the comparison of the names.
    fn same_parent(&self, other: &Self, context: &mut Context) -> Result<bool> {
        let coefficients = self
            .coefficients
            .same_parent(&other.coefficients, context)?;
        context.charge(shorter(self.variable.len(), other.variable.len()))?;
        Ok(coefficients && same_name(self.variable.as_bytes(), other.variable.as_bytes()))
    }

    /// The zero polynomial, as [`PolynomialRing::zero`].
    fn zero(&self, context: &mut Context) -> Result<Polynomial<K>> {
        arithmetic::admit(self, PolynomialTerms::new(), context)
    }

    /// The polynomial 1, as [`PolynomialRing::one`].
    fn one(&self, context: &mut Context) -> Result<Polynomial<K>> {
        let one = self.coefficients.one(context)?;
        arithmetic::monomial(self, one, 0, context)
    }

    /// The constant polynomial $n \cdot 1$: the `from_integer` of the
    /// coefficient ring, with its checks and charges, and then that element
    /// as [`PolynomialRing::constant`] takes it, with the zero test, the
    /// checks and the charge of a result.
    fn from_integer(&self, n: &Integer, context: &mut Context) -> Result<Polynomial<K>> {
        let value = self.coefficients.from_integer(n, context)?;
        arithmetic::monomial(self, value, 0, context)
    }

    /// The negation, as [`PolynomialRing::negate`].
    fn negate(&self, a: &Polynomial<K>, context: &mut Context) -> Result<Polynomial<K>> {
        arithmetic::negate(self, a, context)
    }

    /// The sum, as [`PolynomialRing::add`].
    fn add(
        &self,
        a: &Polynomial<K>,
        b: &Polynomial<K>,
        context: &mut Context,
    ) -> Result<Polynomial<K>> {
        arithmetic::add(self, a, b, context)
    }

    /// The difference, as [`PolynomialRing::subtract`].
    fn subtract(
        &self,
        a: &Polynomial<K>,
        b: &Polynomial<K>,
        context: &mut Context,
    ) -> Result<Polynomial<K>> {
        arithmetic::subtract(self, a, b, context)
    }

    /// The product, as [`PolynomialRing::multiply`].
    fn multiply(
        &self,
        a: &Polynomial<K>,
        b: &Polynomial<K>,
        context: &mut Context,
    ) -> Result<Polynomial<K>> {
        arithmetic::multiply(self, a, b, context)
    }

    /// [`ZeroTest::Zero`] for the zero polynomial, which has no term, and
    /// [`ZeroTest::Nonzero`] otherwise, in constant time and without a
    /// charge.
    fn zero_test(&self, a: &Polynomial<K>, _context: &mut Context) -> Result<ZeroTest<Infallible>> {
        if a.is_zero() {
            Ok(ZeroTest::Zero)
        } else {
            Ok(ZeroTest::Nonzero)
        }
    }

    /// The storage cost of the polynomial, [`PolynomialRing::storage`].
    fn measure(&self, a: &Polynomial<K>) -> Storage {
        self.storage(a)
    }
}
