//! The terms of a multivariate polynomial and the checks against the limits
//! of the context.
//!
//! A multivariate polynomial stores two lists of the same length: the exponent
//! vectors of its monomials, strictly increasing under the order of the ring,
//! and their nonzero coefficients. The list keeps the measure of its storage
//! cost as it grows so that admission checks and `storage` read it directly.

use std::cmp::Ordering;

use crate::coefficient::CoefficientRing;
use crate::context::Storage;
use crate::{Context, Error, FaultKind, LimitField, LimitScope, Result};

use super::order::MonomialOrder;

/// The largest exponent or total degree of a multivariate polynomial: the
/// width of `u32`, which bounds `max_exponent` for multivariate polynomials.
pub(crate) const EXPONENT_WIDTH: u64 = u32::MAX as u64;

/// The cost of the zero polynomial: the cost of the number 0, one node and
/// $\lvert 0 \rvert + \lvert 1 \rvert + 3 = 4$ bytes.
pub(crate) const ZERO_COST: Storage = Storage::new(1, 4);

/// The nodes and bytes that a variable with exponent 1 adds to a term,
/// besides the bytes of its name: the symbol and the product, and the
/// operator of the product.
const LINEAR_EXTRA: Storage = Storage::new(2, 4);

/// The nodes and bytes that a variable with exponent $k \ge 2$ adds to a
/// term, besides the bytes of its name and the bit length of $k$: the symbol,
/// the exponent, the power and the product, the denominator 1 and rational
/// header bytes, and the operators of the power and the product.
const POWER_EXTRA: Storage = Storage::new(4, 12);

/// The cost of one addition between two terms.
pub(crate) const ADDITION_COST: Storage = Storage::new(1, 4);

/// The terms of a multivariate polynomial in strictly increasing order under
/// the ring's monomial order, none with the coefficient zero, and the measure
/// of their storage cost.
#[derive(Clone)]
pub(super) struct MultivariateTerms<E> {
    monomials: Vec<Vec<u32>>,
    coefficients: Vec<E>,
    max_degree: Option<u32>,
    has_positive_degree: bool,
    measure: MultivariateMeasure,
}

/// The accumulated storage cost of the terms of a polynomial, without the
/// trailing constant-only variable-name bytes.
#[derive(Clone, Copy)]
struct MultivariateMeasure {
    nodes: Option<u64>,
    bytes: Option<u64>,
}

/// An iterator over the terms `(&[u32], &E)` of a [`MultivariateTerms`].
pub(super) struct TermsIter<'a, E> {
    monomials: &'a [Vec<u32>],
    coefficients: &'a [E],
    front: usize,
    back: usize,
}

impl<'a, E> Iterator for TermsIter<'a, E> {
    type Item = (&'a [u32], &'a E);

    fn next(&mut self) -> Option<Self::Item> {
        if self.front < self.back {
            let index = self.front;
            self.front += 1;
            Some((self.monomials[index].as_slice(), &self.coefficients[index]))
        } else {
            None
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let remaining = self.back - self.front;
        (remaining, Some(remaining))
    }
}

impl<'a, E> DoubleEndedIterator for TermsIter<'a, E> {
    fn next_back(&mut self) -> Option<Self::Item> {
        if self.front < self.back {
            self.back -= 1;
            Some((
                self.monomials[self.back].as_slice(),
                &self.coefficients[self.back],
            ))
        } else {
            None
        }
    }
}

impl<E> ExactSizeIterator for TermsIter<'_, E> {
    fn len(&self) -> usize {
        self.back - self.front
    }
}

impl<E> MultivariateTerms<E> {
    /// No terms: the zero polynomial.
    pub(super) const fn new() -> Self {
        Self {
            monomials: Vec::new(),
            coefficients: Vec::new(),
            max_degree: None,
            has_positive_degree: false,
            measure: MultivariateMeasure {
                nodes: Some(0),
                bytes: Some(0),
            },
        }
    }

    /// No terms, with room for `capacity` terms.
    pub(super) fn with_capacity(capacity: usize) -> Self {
        Self {
            monomials: Vec::with_capacity(capacity),
            coefficients: Vec::with_capacity(capacity),
            max_degree: None,
            has_positive_degree: false,
            measure: MultivariateMeasure {
                nodes: Some(0),
                bytes: Some(0),
            },
        }
    }

    /// The number of terms.
    pub(super) fn len(&self) -> usize {
        self.monomials.len()
    }

    /// Whether there is no term: the zero polynomial.
    pub(super) fn is_empty(&self) -> bool {
        self.monomials.is_empty()
    }

    /// The exponent vectors of the terms, in strictly increasing ring order.
    pub(super) fn monomials(&self) -> &[Vec<u32>] {
        &self.monomials
    }

    /// The coefficients of the terms, in the order of `monomials`.
    pub(super) fn coefficients(&self) -> &[E] {
        &self.coefficients
    }

    /// The largest total degree among the terms, or `None` for no terms.
    pub(super) const fn max_degree(&self) -> Option<u32> {
        self.max_degree
    }

    /// The exponent vector and coefficient of the last term, or `None` for no
    /// terms.
    pub(super) fn last_term(&self) -> Option<(&[u32], &E)> {
        let length = self.monomials.len();
        if length == 0 {
            None
        } else {
            Some((
                self.monomials[length - 1].as_slice(),
                &self.coefficients[length - 1],
            ))
        }
    }

    /// The exponent vector and coefficient of the term at `index`, or `None`
    /// past the last term.
    pub(super) fn term(&self, index: usize) -> Option<(&[u32], &E)> {
        if index < self.monomials.len() {
            Some((self.monomials[index].as_slice(), &self.coefficients[index]))
        } else {
            None
        }
    }

    /// The exponent vector of the first term, or `None` for no terms.
    pub(super) fn first_monomial(&self) -> Option<&[u32]> {
        if self.monomials.is_empty() {
            None
        } else {
            Some(self.monomials[0].as_slice())
        }
    }

    /// The exponent vector of the last term, or `None` for no terms.
    pub(super) fn last_monomial(&self) -> Option<&[u32]> {
        let length = self.monomials.len();
        if length == 0 {
            None
        } else {
            Some(self.monomials[length - 1].as_slice())
        }
    }

    /// An iterator over `(&[u32], &E)` in stored order.
    pub(super) fn iter(&self) -> TermsIter<'_, E> {
        TermsIter {
            monomials: &self.monomials,
            coefficients: &self.coefficients,
            front: 0,
            back: self.monomials.len(),
        }
    }

    /// The storage cost of the polynomial for the variables `variables`: the
    /// nodes and the bytes, `None` when an amount does not fit in a `u64`.
    pub(super) fn cost(&self, variables: &[String]) -> (Option<u64>, Option<u64>) {
        if self.monomials.is_empty() {
            return (Some(ZERO_COST.nodes), Some(ZERO_COST.bytes));
        }
        if self.has_positive_degree {
            return (self.measure.nodes, self.measure.bytes);
        }
        let extra = variable_bytes(variables);
        (self.measure.nodes, add_options(self.measure.bytes, extra))
    }

    /// Appends a term whose coefficient belongs to `coefficients` and whose
    /// `powers` strictly follow earlier terms under `order`.
    pub(super) fn push<K>(
        &mut self,
        variables: &[String],
        coefficients: &K,
        order: MonomialOrder,
        powers: Vec<u32>,
        degree: u32,
        coefficient: E,
    ) -> Result<()>
    where
        K: CoefficientRing<Element = E>,
    {
        let element = coefficients.measure(&coefficient);
        self.append_term(variables, order, powers, degree, coefficient, element)
    }

    /// Appends a term whose coefficient costs `element`, checking that
    /// `powers` strictly follows the last term under `order`.
    fn append_term(
        &mut self,
        variables: &[String],
        order: MonomialOrder,
        powers: Vec<u32>,
        degree: u32,
        coefficient: E,
        element: Storage,
    ) -> Result<()> {
        if powers.len() != variables.len() {
            return Err(internal("a term with wrong exponent length"));
        }
        let joined = match self.last_monomial() {
            Some(last) => {
                if order.compare_exponents(&powers, last) != Ordering::Greater {
                    return Err(internal("a term not above the last monomial"));
                }
                true
            }
            None => false,
        };
        self.measure = self.measure.with_term(variables, &powers, element, joined);
        self.max_degree = Some(match self.max_degree {
            Some(prev) if prev >= degree => prev,
            _ => degree,
        });
        if degree > 0 {
            self.has_positive_degree = true;
        }
        self.monomials.push(powers);
        self.coefficients.push(coefficient);
        Ok(())
    }
}

impl MultivariateMeasure {
    /// Adds the cost of one term to `self`, plus an addition cost if `joined`.
    fn with_term(
        self,
        variables: &[String],
        powers: &[u32],
        element: Storage,
        joined: bool,
    ) -> Self {
        let own = term_cost(variables, powers, element);
        let (nodes, bytes) = if joined {
            (
                add_option(own.0, ADDITION_COST.nodes),
                add_option(own.1, ADDITION_COST.bytes),
            )
        } else {
            own
        };
        Self {
            nodes: add_options(self.nodes, nodes),
            bytes: add_options(self.bytes, bytes),
        }
    }
}

/// The cost of one term with exponent vector `powers` and coefficient cost
/// `element`.
fn term_cost(variables: &[String], powers: &[u32], element: Storage) -> (Option<u64>, Option<u64>) {
    let mut nodes = Some(element.nodes);
    let mut bytes = Some(element.bytes);
    let mut index = 0;
    while index < powers.len() {
        if powers[index] > 0 {
            let own = power_cost(variables[index].len() as u64, powers[index] as u64);
            nodes = add_option(nodes, own.nodes);
            bytes = add_option(bytes, own.bytes);
        }
        index += 1;
    }
    (nodes, bytes)
}

/// What a variable whose name has `name_length` bytes adds to a term that has it
/// with the exponent `exponent`, at least 1.
pub(crate) const fn power_cost(name_length: u64, exponent: u64) -> Storage {
    if exponent == 1 {
        let bytes = name_length.saturating_add(LINEAR_EXTRA.bytes);
        return Storage::new(LINEAR_EXTRA.nodes, bytes);
    }
    let bytes = name_length
        .saturating_add(bit_length(exponent))
        .saturating_add(POWER_EXTRA.bytes);
    Storage::new(POWER_EXTRA.nodes, bytes)
}

/// The sum of the byte lengths of all variable names.
fn variable_bytes(variables: &[String]) -> Option<u64> {
    let mut total = Some(0_u64);
    let mut index = 0;
    while index < variables.len() {
        total = add_option(total, variables[index].len() as u64);
        index += 1;
    }
    total
}

/// `total + value`, or `None` when `total` is `None` or the sum does not fit
/// in a `u64`.
const fn add_option(total: Option<u64>, value: u64) -> Option<u64> {
    match total {
        Some(total) => total.checked_add(value),
        None => None,
    }
}

/// `left + right`, or `None` when either is `None` or the sum does not fit in
/// a `u64`.
const fn add_options(left: Option<u64>, right: Option<u64>) -> Option<u64> {
    match right {
        Some(right) => add_option(left, right),
        None => None,
    }
}

/// The bit length of `value`: 0 for zero, otherwise
/// $\lfloor \log_2 v \rfloor + 1$.
const fn bit_length(value: u64) -> u64 {
    let mut rest = value;
    let mut bits = 0;
    while rest > 0 {
        rest >>= 1;
        bits += 1;
    }
    bits
}

/// Checks `terms` against the limits of `context`: its total degree against
/// `min(max_exponent, u32::MAX)` and its storage cost against `max_nodes` and
/// `max_storage_bytes` at scope `Value`. Charges nothing.
pub(super) fn check<E>(
    terms: &MultivariateTerms<E>,
    variables: &[String],
    context: &Context,
) -> Result<()> {
    if let Some(degree) = terms.max_degree() {
        check_exponent(Some(degree as u64), context)?;
    }
    let (nodes, bytes) = terms.cost(variables);
    admitted_cost(nodes, bytes, context)
}

/// Checks an exponent or total degree against `min(max_exponent, u32::MAX)`;
/// `None` exceeds every limit. Charges nothing.
pub(super) fn check_exponent(value: Option<u64>, context: &Context) -> Result<()> {
    context.check_width_at(LimitField::Exponent, EXPONENT_WIDTH, value, None)
}

/// Checks the storage cost `(nodes, bytes)` at scope `Value`.
fn admitted_cost(nodes: Option<u64>, bytes: Option<u64>, context: &Context) -> Result<()> {
    match nodes {
        None => Err(beyond_every_limit(LimitField::Nodes, context)),
        Some(nodes) => match bytes {
            None => {
                context.check_storage(Storage::new(nodes, 0), LimitScope::Value)?;
                Err(beyond_every_limit(LimitField::StorageBytes, context))
            }
            Some(bytes) => context.check_storage(Storage::new(nodes, bytes), LimitScope::Value),
        },
    }
}

/// The error of an amount of `field` that does not fit in a `u64`.
fn beyond_every_limit(field: LimitField, context: &Context) -> Error {
    match context.check_bound_at(field, None, None) {
        Err(error) => error,
        Ok(()) => internal("an amount beyond u64::MAX was admitted"),
    }
}

/// The fault of a broken internal invariant of multivariate polynomials.
pub(super) fn internal(message: &str) -> Error {
    Error::new(FaultKind::Internal, None, message)
}

/// Unit-test helper to push terms with an explicit coefficient storage cost.
#[cfg(test)]
mod test_writer {
    use super::MultivariateTerms;
    use crate::Result;
    use crate::context::Storage;
    use crate::multivariate::MonomialOrder;

    impl<E> MultivariateTerms<E> {
        /// Appends a term whose coefficient has storage cost `element`, for
        /// testing `u64` overflow paths.
        pub(in crate::multivariate) fn push_with_cost(
            &mut self,
            variables: &[String],
            order: MonomialOrder,
            powers: Vec<u32>,
            degree: u32,
            coefficient: E,
            element: Storage,
        ) -> Result<()> {
            self.append_term(variables, order, powers, degree, coefficient, element)
        }
    }
}
