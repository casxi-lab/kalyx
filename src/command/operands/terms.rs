//! The terms of stored values where their names are written in an expression.
//!
//! A rational function is its reduced quotient and, for each of its conditions
//! $b \ne 0$, the product $0 \cdot b^{-1}$: the constructors of the terms never drop
//! its base, so the condition stays also where the quotient cancels. A
//! factorization is the product of its factors, which is not expanded.

use crate::algebra::{
    Factorization, MultivariateFactorization, PartialFractions, RationalFunction,
    SquarefreeDecomposition,
};
use crate::coefficient::{CoefficientRing, Rationals};
use crate::functions::with_zero_products;
use crate::multivariate::MultivariateRing;
use crate::number::{Integer, Rational};
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::real_roots::{ComplexAlgebraic, RealAlgebraic};
use crate::term::{Term, integer_exponent};
use crate::value::Value;
use crate::{Context, Error, FaultKind, Result};

use super::super::MultivariatePolynomialAnswer;
use super::NOT_AN_EXPRESSION;

/// The kinds of values that the names in an operand can stand for.
#[derive(Clone, Copy)]
pub(super) enum Takes<'r> {
    /// Those that every expression and condition takes.
    Term,
    /// These and the multivariate polynomials and factorizations, which must be
    /// of the ring, if there is one.
    Ring(Option<&'r MultivariateRing<Rationals>>),
}

/// The term of `value` in an operand that takes `takes`.
///
/// # Errors
///
/// `Fault(Unsupported)` for a value of another kind and `Fault(VariableMismatch)`
/// for one of another ring, both without a span, and those of the construction.
pub(super) fn term_of(value: &Value, takes: Takes<'_>, context: &mut Context) -> Result<Term> {
    if let Some(term) = value.as_term() {
        return Ok(term.clone());
    }
    if let Some(number) = value.downcast_atom::<RealAlgebraic>() {
        return Term::from_real_algebraic(number, context);
    }
    if let Some(number) = value.downcast_atom::<ComplexAlgebraic>() {
        return Term::from_complex_algebraic(number, context);
    }
    if let Some(function) = value.downcast_atom::<RationalFunction>() {
        return rational_term(function, context);
    }
    if let Some(fractions) = value.downcast_atom::<PartialFractions>() {
        return rational_term(&fractions.recompose(context)?, context);
    }
    if let Some(product) = value.downcast_atom::<Factorization>() {
        let factors = product.factors().iter();
        let factors = factors.map(|factor| (factor.factor(), factor.multiplicity()));
        return factored_term(product.variable(), product.leading(), factors, context);
    }
    if let Some(product) = value.downcast_atom::<SquarefreeDecomposition>() {
        let factors = product.factors().iter();
        let factors = factors.map(|factor| (factor.factor(), factor.multiplicity()));
        return factored_term(product.variable(), product.leading(), factors, context);
    }
    if let Takes::Ring(ring) = takes {
        if let Some(answer) = value.downcast_atom::<MultivariatePolynomialAnswer>() {
            check_ring(ring, answer.ring(), context)?;
            return answer.ring().to_term(answer.polynomial(), context);
        }
        if let Some(product) = value.downcast_atom::<MultivariateFactorization>() {
            check_ring(ring, product.ring(), context)?;
            let polynomial = product.recompose(context)?;
            return product.ring().to_term(&polynomial, context);
        }
    }
    Err(Error::new(FaultKind::Unsupported, None, NOT_AN_EXPRESSION))
}

/// Checks that `ring` is the ring `expected`, if there is one.
fn check_ring(
    expected: Option<&MultivariateRing<Rationals>>,
    ring: &MultivariateRing<Rationals>,
    context: &mut Context,
) -> Result<()> {
    if let Some(expected) = expected
        && !expected.same_parent(ring, context)?
    {
        let message = "the value bound to this name has other variables or another monomial order";
        return Err(Error::new(FaultKind::VariableMismatch, None, message));
    }
    Ok(())
}

/// The reduced quotient of `value` with a product of 0 for each condition.
fn rational_term(value: &RationalFunction, context: &mut Context) -> Result<Term> {
    let ring = PolynomialRing::new(Rationals, value.variable(), context)?;
    let numerator = ring.to_term(value.numerator(), context)?;
    let denominator = ring.to_term(value.denominator(), context)?;
    let inverse = denominator.power(-1, context)?;
    let quotient = Term::product(&[numerator, inverse], context)?;
    let mut inverses = Vec::with_capacity(value.conditions().len());
    for condition in value.conditions() {
        inverses.push(ring.to_term(condition, context)?.power(-1, context)?);
    }
    with_zero_products(quotient, &inverses, context)
}

/// The product of `leading` and the powers of the `factors` in `variable`, each
/// with its multiplicity.
fn factored_term<'a>(
    variable: &str,
    leading: &Rational,
    factors: impl Iterator<Item = (&'a Polynomial<Rationals>, u64)>,
    context: &mut Context,
) -> Result<Term> {
    let ring = PolynomialRing::new(Rationals, variable, context)?;
    let mut product = vec![Term::number(leading.clone(), context)?];
    for (factor, multiplicity) in factors {
        let exponent = integer_exponent(&Integer::from(multiplicity), None, context)?;
        product.push(ring.to_term(factor, context)?.power(exponent, context)?);
    }
    Term::product(&product, context)
}
