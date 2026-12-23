//! The storage costs of the results of the algebra and root operations as
//! values, and the charged comparisons of their stored forms.
//!
//! The formulas are the ones of the component contracts of the results. A
//! comparison charges one unit for the record and at least one for each entry
//! of a list that it reads, and stops at the first difference.

use crate::algebra::{
    Factorization, MultivariateDivision, MultivariateFactorization, PartialFractionTerm,
    PartialFractions, RationalFunction, SquarefreeDecomposition,
};
use crate::coefficient::{CoefficientRing, Rationals};
use crate::command::MultivariatePolynomialAnswer;
use crate::context::{Storage, StorageCost};
use crate::multivariate::{MultivariatePolynomial, MultivariateRing};
use crate::polynomial::Polynomial;
use crate::real_roots::{ComplexRoots, RealRoot, RealRoots, RootCount, same_polynomial_terms};
use crate::{Context, Evidence, Result};

/// The cost of a multiplicity or a power: a node and the bits of the number.
fn count_cost(count: u64) -> Storage {
    Storage::new(1, u64::from(u64::BITS - count.leading_zeros()) + 4)
}

/// `cost` and the cost of every part.
fn total(cost: Storage, parts: impl Iterator<Item = Storage>) -> Storage {
    parts.fold(cost, Storage::saturating_add)
}

/// The cost of the names of the variables of `ring`: a node and the length of
/// each. A result over the ring charges them next to its polynomials.
fn variables_cost(ring: &MultivariateRing<Rationals>) -> Storage {
    let names = ring.variables().iter();
    let names = names.map(|name| Storage::new(1, name.len() as u64));
    total(Storage::ZERO, names)
}

/// Whether two lists have pairwise the same items, of which `same` compares
/// two. Lists of different lengths differ at no further charge.
fn same_lists<T>(
    left: &[T],
    right: &[T],
    context: &mut Context,
    same: impl Fn(&T, &T, &mut Context) -> Result<bool>,
) -> Result<bool> {
    if left.len() != right.len() {
        return Ok(false);
    }
    for (left, right) in left.iter().zip(right) {
        if !same(left, right, context)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether two polynomials of one multivariate ring have the same terms, for
/// one unit per term and one per exponent.
fn same_multivariate_terms(
    left: &MultivariatePolynomial<Rationals>,
    right: &MultivariatePolynomial<Rationals>,
    context: &mut Context,
) -> Result<bool> {
    let same = same_lists(
        left.monomials(),
        right.monomials(),
        context,
        |a, b, context| {
            context.charge(a.len() as u64 + 1)?;
            Ok(a == b)
        },
    )?;
    Ok(same && left.coefficients() == right.coefficients())
}

/// Implements the cost and the comparison of a constant and factors with their
/// multiplicities. The name of the variable is charged when no factor has it.
macro_rules! stored_factors {
    ($result:ty) => {
        impl StorageCost for $result {
            fn storage(&self) -> Storage {
                let length = self.variable().len() as u64;
                let named = Storage::new(0, if self.factors().is_empty() { length } else { 0 });
                let factors = self.factors().iter().map(|entry| {
                    let cost = entry.factor().storage_in(length);
                    cost.saturating_add(count_cost(entry.multiplicity()))
                });
                total(self.leading().storage().saturating_add(named), factors)
            }
        }

        impl $result {
            /// Whether `self` and `other` have the same variable, constant and
            /// factors with their multiplicities.
            pub(super) fn same_parts(&self, other: &Self, context: &mut Context) -> Result<bool> {
                context.charge(1)?;
                if self.variable() != other.variable() || self.leading() != other.leading() {
                    return Ok(false);
                }
                same_lists(self.factors(), other.factors(), context, |a, b, context| {
                    Ok(a.multiplicity() == b.multiplicity()
                        && same_polynomial_terms(a.factor(), b.factor(), context)?)
                })
            }
        }
    };
}

stored_factors!(SquarefreeDecomposition);
stored_factors!(Factorization);

/// The cost of `conditions` in a variable whose name has `length` bytes, added
/// to `cost`.
fn with_conditions(cost: Storage, conditions: &[Polynomial<Rationals>], length: u64) -> Storage {
    total(cost, conditions.iter().map(|each| each.storage_in(length)))
}

impl StorageCost for RationalFunction {
    fn storage(&self) -> Storage {
        let length = self.variable().len() as u64;
        let parts = self.numerator().storage_in(length);
        let parts = parts.saturating_add(self.denominator().storage_in(length));
        with_conditions(parts, self.conditions(), length)
    }
}

impl RationalFunction {
    /// Whether `self` and `other` have the same variable, numerator, denominator
    /// and conditions.
    pub(super) fn same_parts(&self, other: &Self, context: &mut Context) -> Result<bool> {
        context.charge(1)?;
        let (left, right) = (self.conditions(), other.conditions());
        Ok(self.variable() == other.variable()
            && same_polynomial_terms(self.numerator(), other.numerator(), context)?
            && same_polynomial_terms(self.denominator(), other.denominator(), context)?
            && same_lists(left, right, context, same_polynomial_terms)?)
    }
}

impl StorageCost for PartialFractions {
    /// The name of the variable is charged when no polynomial has it.
    fn storage(&self) -> Storage {
        let length = self.variable().len() as u64;
        let mut cost = self.polynomial().storage_in(length);
        if self.polynomial().is_zero() && self.terms().is_empty() && self.conditions().is_empty() {
            cost = cost.saturating_add(Storage::new(0, length));
        }
        let terms = self.terms().iter().map(|term| {
            let numerator = term.numerator().storage_in(length);
            let cost = numerator.saturating_add(term.denominator_base().storage_in(length));
            cost.saturating_add(count_cost(term.power()))
        });
        with_conditions(total(cost, terms), self.conditions(), length)
    }
}

impl PartialFractions {
    /// Whether `self` and `other` have the same variable, polynomial part, terms
    /// and conditions.
    pub(super) fn same_parts(&self, other: &Self, context: &mut Context) -> Result<bool> {
        context.charge(1)?;
        let same_term =
            |a: &PartialFractionTerm, b: &PartialFractionTerm, context: &mut Context| {
                Ok(a.power() == b.power()
                    && same_polynomial_terms(a.numerator(), b.numerator(), context)?
                    && same_polynomial_terms(a.denominator_base(), b.denominator_base(), context)?)
            };
        let (left, right) = (self.conditions(), other.conditions());
        Ok(self.variable() == other.variable()
            && same_polynomial_terms(self.polynomial(), other.polynomial(), context)?
            && same_lists(self.terms(), other.terms(), context, same_term)?
            && same_lists(left, right, context, same_polynomial_terms)?)
    }
}

impl StorageCost for MultivariateDivision {
    fn storage(&self) -> Storage {
        let remainder = self.ring().storage(self.remainder());
        let quotients = self.quotients().iter();
        let quotients = quotients.map(|each| self.ring().storage(each));
        total(
            variables_cost(self.ring()).saturating_add(remainder),
            quotients,
        )
    }
}

impl MultivariateDivision {
    /// Whether `self` and `other` have the same ring, quotients and remainder.
    pub(super) fn same_parts(&self, other: &Self, context: &mut Context) -> Result<bool> {
        let (left, right) = (self.quotients(), other.quotients());
        Ok(self.ring().same_parent(other.ring(), context)?
            && same_lists(left, right, context, same_multivariate_terms)?
            && same_multivariate_terms(self.remainder(), other.remainder(), context)?)
    }
}

impl StorageCost for MultivariateFactorization {
    fn storage(&self) -> Storage {
        let factors = self.factors().iter().map(|entry| {
            let cost = self.ring().storage(entry.factor());
            cost.saturating_add(count_cost(entry.multiplicity()))
        });
        let leading = self.leading().storage();
        total(variables_cost(self.ring()).saturating_add(leading), factors)
    }
}

impl MultivariateFactorization {
    /// Whether `self` and `other` have the same ring, constant and factors with
    /// their multiplicities.
    pub(super) fn same_parts(&self, other: &Self, context: &mut Context) -> Result<bool> {
        if !self.ring().same_parent(other.ring(), context)? || self.leading() != other.leading() {
            return Ok(false);
        }
        same_lists(self.factors(), other.factors(), context, |a, b, context| {
            Ok(a.multiplicity() == b.multiplicity()
                && same_multivariate_terms(a.factor(), b.factor(), context)?)
        })
    }
}

impl StorageCost for MultivariateRing<Rationals> {
    /// The names of the variables, and a node and a byte for the order.
    fn storage(&self) -> Storage {
        variables_cost(self).saturating_add(Storage::new(1, 1))
    }
}

impl StorageCost for MultivariatePolynomialAnswer {
    fn storage(&self) -> Storage {
        let polynomial = self.ring().storage(self.polynomial());
        variables_cost(self.ring()).saturating_add(polynomial)
    }
}

impl MultivariatePolynomialAnswer {
    /// Whether `self` and `other` have the same ring and terms.
    pub(super) fn same_parts(&self, other: &Self, context: &mut Context) -> Result<bool> {
        Ok(self.ring().same_parent(other.ring(), context)?
            && same_multivariate_terms(self.polynomial(), other.polynomial(), context)?)
    }
}

impl StorageCost for RootCount {
    fn storage(&self) -> Storage {
        Self::storage(self)
    }
}

impl RootCount {
    /// Whether `self` and `other` are the same counts, for one unit.
    pub(super) fn same_parts(&self, other: &Self, context: &mut Context) -> Result<bool> {
        context.charge(1)?;
        Ok(self == other)
    }
}

impl StorageCost for RealRoots {
    fn storage(&self) -> Storage {
        Self::storage(self)
    }
}

impl RealRoots {
    /// Whether `self` and `other` have the same variable, completeness and
    /// roots, each with the same interval, polynomial and multiplicity.
    pub(super) fn same_parts(&self, other: &Self, context: &mut Context) -> Result<bool> {
        context.charge(1)?;
        if self.variable() != other.variable() || self.completeness() != other.completeness() {
            return Ok(false);
        }
        let same_root = |a: &RealRoot, b: &RealRoot, context: &mut Context| {
            context.charge(1)?;
            if a.multiplicity() != b.multiplicity() || a.interval() != b.interval() {
                return Ok(false);
            }
            match (a.defining_polynomial(), b.defining_polynomial()) {
                (Some(a), Some(b)) => same_polynomial_terms(a, b, context),
                (a, b) => Ok(a.is_none() && b.is_none()),
            }
        };
        same_lists(self.roots(), other.roots(), context, same_root)
    }
}

impl StorageCost for ComplexRoots {
    fn storage(&self) -> Storage {
        Self::storage(self)
    }
}

impl ComplexRoots {
    /// Whether `self` and `other` have the same variable, completeness and
    /// roots with their multiplicities. A root is compared by its identity, so
    /// the isolating boxes play no part.
    pub(super) fn same_parts(&self, other: &Self, context: &mut Context) -> Result<bool> {
        context.charge(1)?;
        if self.variable() != other.variable() || self.completeness() != other.completeness() {
            return Ok(false);
        }
        same_lists(self.roots(), other.roots(), context, |a, b, context| {
            Ok(a.multiplicity() == b.multiplicity()
                && a.value().equals(b.value(), context)? == Evidence::Proved)
        })
    }
}
