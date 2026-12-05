//! The multivariate polynomial ring as a coefficient ring: the implementation
//! of [`CoefficientRing`] for [`MultivariateRing`], over every coefficient
//! ring `K` whose zero test always decides.
//!
//! Kept in a dedicated file, apart from the inherent operations of
//! `src/multivariate.rs`, so that each trait method has a distinct key in the
//! proof-tooling inventory.

use std::convert::Infallible;

use crate::coefficient::{CoefficientRing, ZeroTest};
use crate::context::Storage;
use crate::number::Integer;
use crate::{Context, Result};

use super::ring::{self, same_name, shorter};
use super::{MultivariatePolynomial, MultivariateRing, arithmetic};

/// The multivariate polynomial ring $K[x_1, \ldots, x_n]$ as a coefficient
/// ring, with [`MultivariatePolynomial`] as its elements and a zero test that
/// always decides.
///
/// `zero_test` reads the stored form and `measure` delegates to
/// [`MultivariateRing::storage`]; neither charges.
/// [`same_parent`](CoefficientRing::same_parent) compares the coefficient
/// rings, variable lists in order, and monomial orders (`Block { first: 0 }`
/// differs from `GradedReverseLex`). A multivariate ring is a ring and not a
/// field: it implements neither `CoefficientField` nor `ExactDivision` nor
/// `UnitInverse`:
///
/// ```compile_fail,E0277
/// use kalyx::coefficient::{CoefficientField, Rationals};
/// use kalyx::context::CancelFlag;
/// use kalyx::multivariate::{MonomialOrder, MultivariateRing};
/// use kalyx::{Context, Limits};
///
/// fn field<F: CoefficientField>(_: &F) {}
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let ring = MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::Lex, &mut context).unwrap();
/// field(&ring);
/// ```
impl<K> CoefficientRing for MultivariateRing<K>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    type Element = MultivariatePolynomial<K>;
    type Undecided = Infallible;

    /// Whether `self` and `other` have the same coefficient ring (by its
    /// `same_parent`), the same variable names in order, and equal monomial
    /// orders (`Block { first: 0 }` differs from `GradedReverseLex`).
    ///
    /// First compares coefficient rings via `same_parent`, then charges 1 unit
    /// for comparing variable counts and orders regardless of whether the
    /// coefficient rings matched, and then charges `min(len_a, len_b) + 1` per
    /// variable pair up to `min(self.variables.len(), other.variables.len())`.
    fn same_parent(&self, other: &Self, context: &mut Context) -> Result<bool> {
        let coefficients = self
            .coefficients
            .same_parent(&other.coefficients, context)?;
        context.charge(1)?;
        let names = compare_variable_lists(&self.variables, &other.variables, context)?;
        Ok(coefficients
            && self.variables.len() == other.variables.len()
            && names
            && self.order == other.order)
    }

    /// The zero polynomial, as [`MultivariateRing::zero`].
    fn zero(&self, context: &mut Context) -> Result<MultivariatePolynomial<K>> {
        ring::zero(self, context)
    }

    /// The polynomial 1, as [`MultivariateRing::one`].
    fn one(&self, context: &mut Context) -> Result<MultivariatePolynomial<K>> {
        ring::one(self, context)
    }

    /// The constant polynomial $n \cdot 1$: `from_integer` of the coefficient
    /// ring, then admitted as a constant polynomial.
    fn from_integer(
        &self,
        n: &Integer,
        context: &mut Context,
    ) -> Result<MultivariatePolynomial<K>> {
        let value = self.coefficients.from_integer(n, context)?;
        ring::monomial(self, value, vec![0; self.variables.len()], 0, context)
    }

    /// The negation, as [`MultivariateRing::negate`].
    fn negate(
        &self,
        a: &MultivariatePolynomial<K>,
        context: &mut Context,
    ) -> Result<MultivariatePolynomial<K>> {
        arithmetic::negate(self, a, context)
    }

    /// The sum, as [`MultivariateRing::add`].
    fn add(
        &self,
        a: &MultivariatePolynomial<K>,
        b: &MultivariatePolynomial<K>,
        context: &mut Context,
    ) -> Result<MultivariatePolynomial<K>> {
        arithmetic::add(self, a, b, context)
    }

    /// The difference, as [`MultivariateRing::subtract`].
    fn subtract(
        &self,
        a: &MultivariatePolynomial<K>,
        b: &MultivariatePolynomial<K>,
        context: &mut Context,
    ) -> Result<MultivariatePolynomial<K>> {
        arithmetic::subtract(self, a, b, context)
    }

    /// The product, as [`MultivariateRing::multiply`].
    fn multiply(
        &self,
        a: &MultivariatePolynomial<K>,
        b: &MultivariatePolynomial<K>,
        context: &mut Context,
    ) -> Result<MultivariatePolynomial<K>> {
        arithmetic::multiply(self, a, b, context)
    }

    /// [`ZeroTest::Zero`] when `a.is_zero()`, and [`ZeroTest::Nonzero`]
    /// otherwise, in constant time and without a charge.
    fn zero_test(
        &self,
        a: &MultivariatePolynomial<K>,
        _context: &mut Context,
    ) -> Result<ZeroTest<Infallible>> {
        if a.is_zero() {
            Ok(ZeroTest::Zero)
        } else {
            Ok(ZeroTest::Nonzero)
        }
    }

    /// The storage cost of the polynomial, [`MultivariateRing::storage`].
    fn measure(&self, a: &MultivariatePolynomial<K>) -> Storage {
        self.storage(a)
    }
}

/// Compares corresponding variable names up to `min(left.len(), right.len())`,
/// charging `min(len_a, len_b) + 1` per pair.
fn compare_variable_lists(
    left: &[String],
    right: &[String],
    context: &mut Context,
) -> Result<bool> {
    let count = if left.len() < right.len() {
        left.len()
    } else {
        right.len()
    };
    let mut equal = true;
    let mut index = 0;
    while index < count {
        let left_name = &left[index];
        let right_name = &right[index];
        context.charge(shorter(left_name.len(), right_name.len()).saturating_add(1))?;
        if !same_name(left_name.as_bytes(), right_name.as_bytes()) {
            equal = false;
        }
        index += 1;
    }
    Ok(equal)
}
