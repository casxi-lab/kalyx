//! Multivariate polynomials: the ring $K\[x_1, \ldots, x_n\]$ of finitely many
//! variables over a coefficient ring $K$ with a monomial order, and its
//! canonical polynomials.
//!
//! A [`MultivariateRing`] is the parent structure: it holds the coefficient
//! ring $K$, the ordered list of distinct variable names (the first variable
//! most significant), and a [`MonomialOrder`]: `lex`, `grlex`, `grevlex` or a
//! two-block elimination order `block(first)`. A [`MultivariatePolynomial`]
//! stores only its nonzero terms in strictly increasing order under the ring's
//! monomial order, so the last term is the leading term and the zero
//! polynomial has no term.
//!
//! ```
//! use kalyx::coefficient::Rationals;
//! use kalyx::context::CancelFlag;
//! use kalyx::multivariate::{MonomialOrder, MultivariateRing};
//! use kalyx::number::Rational;
//! use kalyx::{Context, Limits};
//!
//! let mut context = Context::new(Limits::new(), CancelFlag::new());
//! let ring = MultivariateRing::new(
//!     Rationals,
//!     &["x", "y", "z"],
//!     MonomialOrder::GradedReverseLex,
//!     &mut context,
//! )?;
//! let poly = ring.from_terms(
//!     &[
//!         (&[2, 0, 0], Rational::from(1_i64)),
//!         (&[1, 0, 2], Rational::from(1_i64)),
//!         (&[0, 2, 1], Rational::from(1_i64)),
//!     ],
//!     &mut context,
//! )?;
//! assert_eq!(poly.leading_term(), Some(([0_u32, 2, 1].as_slice(), &Rational::from(1_i64))));
//! assert_eq!(poly.total_degree(), Some(3));
//! # Ok::<(), kalyx::Error>(())
//! ```
//!
//! The rules of this module are stated in the component contract,
//! `docs/components/multivariate/contract.md`.

mod order;
mod ring;
mod terms;
#[cfg(test)]
mod tests;

use std::convert::Infallible;
use std::fmt;

use crate::coefficient::{CoefficientRing, Rationals};
use crate::context::Storage;
use crate::{Context, Result};
use terms::MultivariateTerms;

pub use order::MonomialOrder;

/// The ring $K\[x_1, \ldots, x_n\]$ of polynomials in finitely many variables
/// over the coefficient ring $K$ with a monomial order.
///
/// The list of variable names may be empty, which gives the ring in zero
/// variables whose only monomial is the constant 1. Every operation on
/// polynomials takes the ring as `&self` and assumes that its operands belong
/// to this ring.
#[derive(Clone, Debug)]
pub struct MultivariateRing<K: CoefficientRing = Rationals> {
    coefficients: K,
    variables: Vec<String>,
    order: MonomialOrder,
}

/// A polynomial of a [`MultivariateRing`]: its nonzero terms in strictly
/// increasing order under the ring's monomial order, so the last term is the
/// leading term and the zero polynomial has no term.
///
/// The polynomial stores neither its coefficient ring, its variables nor its
/// order; its fields are private and only the methods of a ring build one.
///
/// A polynomial cannot be compared with `==`: its terms are inspected through
/// [`terms`](MultivariatePolynomial::terms),
/// [`monomials`](MultivariatePolynomial::monomials) and
/// [`coefficients`](MultivariatePolynomial::coefficients).
///
/// ```compile_fail,E0369
/// use kalyx::coefficient::Rationals;
/// use kalyx::context::CancelFlag;
/// use kalyx::multivariate::{MonomialOrder, MultivariateRing};
/// use kalyx::{Context, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let ring = MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::Lex, &mut context).unwrap();
/// let x = ring.generator(0, &mut context).unwrap();
/// let same = x == x.clone();
/// ```
pub struct MultivariatePolynomial<K: CoefficientRing = Rationals> {
    terms: MultivariateTerms<K::Element>,
}

impl<K: CoefficientRing> MultivariateRing<K> {
    /// The ring of multivariate polynomials in `variables` over
    /// `coefficients` ordered by `order`.
    ///
    /// Checks `variables.len()` against `max_nodes`, rejects a block order
    /// split `first > variables.len()` with `Fault(OutsideDomain)`, checks
    /// `max_input_bytes` across the variable names, checks each name in order
    /// as a valid non-reserved symbol name (`Fault(Syntax)` or
    /// `Fault(Unsupported)` with span) before checking for duplicates
    /// (`Fault(Syntax)` without span), and charges $1 + \sum (\lvert x_i \rvert + 1)$
    /// work units.
    ///
    /// # Errors
    ///
    /// `Fault(OutsideDomain)` when `order` is `Block { first }` with
    /// `first > variables.len()`; `Fault(Syntax)` or `Fault(Unsupported)` for
    /// malformed, reserved or repeated variable names; and `ResourceLimit`,
    /// `Cancelled` or `DeadlineExceeded` from the context.
    pub fn new(
        coefficients: K,
        variables: &[&str],
        order: MonomialOrder,
        context: &mut Context,
    ) -> Result<Self> {
        ring::validate_ring_inputs(variables, order, context)?;
        Ok(Self {
            coefficients,
            variables: ring::copy_variables(variables),
            order,
        })
    }

    /// The coefficient ring.
    #[must_use]
    pub const fn coefficient_ring(&self) -> &K {
        &self.coefficients
    }

    /// The names of the variables in their order, the first variable the most
    /// significant.
    #[must_use]
    pub fn variables(&self) -> &[String] {
        &self.variables
    }

    /// The monomial order of the ring.
    #[must_use]
    pub const fn order(&self) -> MonomialOrder {
        self.order
    }

    /// The storage cost of `polynomial` in this ring, in nodes and logical
    /// bytes, saturating at `u64::MAX`. Takes no context and charges nothing.
    #[must_use]
    pub fn storage(&self, polynomial: &MultivariatePolynomial<K>) -> Storage {
        let (nodes, bytes) = polynomial.terms.cost(&self.variables);
        Storage::new(saturated(nodes), saturated(bytes))
    }
}

/// `value`, or `u64::MAX` when `value` is `None`.
const fn saturated(value: Option<u64>) -> u64 {
    match value {
        Some(value) => value,
        None => u64::MAX,
    }
}

impl<K> MultivariateRing<K>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    /// The zero polynomial.
    ///
    /// The builders of a ring require a coefficient ring whose zero test always
    /// decides (`Undecided = Infallible`). Code generic over every
    /// `CoefficientRing` cannot call them:
    ///
    /// ```compile_fail,E0599
    /// use kalyx::coefficient::CoefficientRing;
    /// use kalyx::multivariate::{MultivariatePolynomial, MultivariateRing};
    /// use kalyx::{Context, Result};
    ///
    /// fn zero<K: CoefficientRing>(
    ///     ring: &MultivariateRing<K>,
    ///     context: &mut Context,
    /// ) -> Result<MultivariatePolynomial<K>> {
    ///     ring.zero(context)
    /// }
    /// ```
    ///
    /// # Errors
    ///
    /// `ResourceLimit` with `LimitField::Nodes` or `LimitField::StorageBytes`
    /// at scope `Value`, and request failures of the context.
    pub fn zero(&self, context: &mut Context) -> Result<MultivariatePolynomial<K>> {
        ring::zero(self, context)
    }

    /// The constant polynomial 1, or the zero polynomial in the zero ring.
    ///
    /// # Errors
    ///
    /// As [`zero`](MultivariateRing::zero), plus the errors of `one` and
    /// `zero_test` of the coefficient ring.
    pub fn one(&self, context: &mut Context) -> Result<MultivariatePolynomial<K>> {
        ring::one(self, context)
    }

    /// The constant polynomial `value`, or the zero polynomial when the zero
    /// test finds `value` zero.
    ///
    /// # Errors
    ///
    /// As [`zero`](MultivariateRing::zero), plus the errors of `zero_test`.
    pub fn constant(
        &self,
        value: &K::Element,
        context: &mut Context,
    ) -> Result<MultivariatePolynomial<K>> {
        ring::constant(self, value, context)
    }

    /// The variable at `index` as a polynomial of this ring.
    ///
    /// # Errors
    ///
    /// `Fault(OutsideDomain)` when `index >= self.variables().len()`,
    /// `ResourceLimit` with `LimitField::Exponent`, `LimitField::Nodes` or
    /// `LimitField::StorageBytes`, and errors of `one`, `zero_test` and
    /// context charges.
    pub fn generator(
        &self,
        index: usize,
        context: &mut Context,
    ) -> Result<MultivariatePolynomial<K>> {
        ring::generator(self, index, context)
    }

    /// Normalizes a list of `(powers, coefficient)` terms into canonical form:
    /// checks every exponent vector length against the ring's variable count,
    /// checks every exponent and total degree against
    /// `min(max_exponent, 2^32 - 1)`, sorts by the ring's monomial order, adds
    /// coefficients of equal monomials, drops terms whose coefficient tests
    /// as zero, and admits the result against the storage limits.
    ///
    /// # Errors
    ///
    /// `Fault(OutsideDomain)` when any exponent vector's length differs from
    /// `self.variables().len()`; `ResourceLimit` with `LimitField::Exponent`,
    /// `LimitField::Nodes`, `LimitField::StorageBytes` or `LimitField::Work`;
    /// and errors of `add` and `zero_test` of the coefficient ring.
    pub fn from_terms(
        &self,
        terms: &[(&[u32], K::Element)],
        context: &mut Context,
    ) -> Result<MultivariatePolynomial<K>> {
        ring::from_terms(self, terms, context)
    }

    /// Whether `polynomial` is monic: its leading coefficient is 1 by the zero
    /// test of `leading_coefficient - 1`. The zero polynomial is not monic.
    ///
    /// # Errors
    ///
    /// The errors of `one`, `subtract` and `zero_test` of the coefficient
    /// ring, and request failures of the context.
    pub fn is_monic(
        &self,
        polynomial: &MultivariatePolynomial<K>,
        context: &mut Context,
    ) -> Result<bool> {
        ring::is_monic(self, polynomial, context)
    }
}

impl<K: CoefficientRing> MultivariatePolynomial<K> {
    /// Whether this is the zero polynomial, which has no term.
    #[must_use]
    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    /// The largest total degree among the terms, or `None` for the zero
    /// polynomial.
    #[must_use]
    pub const fn total_degree(&self) -> Option<u32> {
        self.terms.max_degree()
    }

    /// The leading term: the exponent vector and coefficient of the greatest
    /// monomial under the ring's order, or `None` for the zero polynomial.
    #[must_use]
    pub fn leading_term(&self) -> Option<(&[u32], &K::Element)> {
        self.terms.last_term()
    }

    /// An iterator over the terms `(&[u32], &K::Element)` in strictly
    /// increasing monomial order.
    pub fn terms(&self) -> impl DoubleEndedIterator<Item = (&[u32], &K::Element)> {
        self.terms.iter()
    }

    /// The exponent vectors of the terms, in strictly increasing ring order.
    #[must_use]
    pub fn monomials(&self) -> &[Vec<u32>] {
        self.terms.monomials()
    }

    /// The coefficients of the terms, in the order of
    /// [`monomials`](MultivariatePolynomial::monomials).
    #[must_use]
    pub fn coefficients(&self) -> &[K::Element] {
        self.terms.coefficients()
    }
}

impl<K: CoefficientRing> Clone for MultivariatePolynomial<K> {
    fn clone(&self) -> Self {
        Self {
            terms: self.terms.clone(),
        }
    }
}

impl<K: CoefficientRing> fmt::Debug for MultivariatePolynomial<K> {
    /// A shallow view: the total degree and the number of terms.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MultivariatePolynomial")
            .field("total_degree", &self.total_degree())
            .field("terms", &self.terms.len())
            .finish_non_exhaustive()
    }
}
