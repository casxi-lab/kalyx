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
use crate::context::StorageCost;
use crate::functions::{FunctionValue, NamedValue};
use crate::multivariate::MultivariateRing;
use crate::number::{Integer, Rational};
use crate::numerical::{ComplexBall, RoundedReal};
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::real_roots::{ComplexAlgebraic, FieldElement, RealAlgebraic};
use crate::term::{Term, integer_exponent};
use crate::value::Value;
use crate::{Context, Error, FaultKind, Result};

use super::super::values::copied;
use super::super::{ComplexBallAnswer, MultivariatePolynomialAnswer, RealBallAnswer};
use super::NOT_AN_EXPRESSION;

/// The kinds of values that the names in an operand can stand for.
#[derive(Clone, Copy)]
pub(in crate::command) enum Takes<'r> {
    /// Those that every expression and condition takes.
    Term,
    /// These and the multivariate polynomials and factorizations, which must be
    /// of the ring, if there is one.
    Ring(Option<&'r MultivariateRing<Rationals>>),
    /// Those of every expression, the function values, the multivariate polynomials
    /// and the elements of a number field, by its embedding.
    Function,
    /// These, the rounded numbers and the balls.
    Numeric,
}

impl Takes<'_> {
    /// What a part of the operand takes, which is not one name as a whole.
    pub(super) const fn in_part(self) -> Takes<'static> {
        match self {
            Takes::Term => Takes::Term,
            Takes::Ring(_) => Takes::Ring(None),
            Takes::Function => Takes::Function,
            Takes::Numeric => Takes::Numeric,
        }
    }
}

/// The value of `name`, which is bound to `value`, in an operand that takes
/// `takes`, with the errors of [`term_of`]. A ball is the symbol `name`, until
/// another one stands for it.
pub(super) fn named_value<'a>(
    name: &str,
    value: &'a Value,
    takes: Takes<'_>,
    context: &mut Context,
) -> Result<NamedValue<'a>> {
    let is_ball = value.downcast_atom::<RealBallAnswer>().is_some()
        || value.downcast_atom::<ComplexBallAnswer>().is_some();
    let stored = match takes {
        Takes::Function | Takes::Numeric => value.downcast_atom::<FunctionValue>(),
        Takes::Term | Takes::Ring(_) => None,
    };
    let term = match stored {
        Some(stored) => stored.term().clone(),
        None if is_ball && matches!(takes, Takes::Numeric) => Term::symbol(name, context)?,
        None => term_of(value, takes, context)?,
    };
    let stored = stored.map(|stored| (stored.condition().clone(), stored.assumptions()));
    Ok(NamedValue { term, stored })
}

/// A copy of the ball that `value` is, if it is one.
pub(super) fn ball_of(value: &Value, context: &mut Context) -> Result<Option<ComplexBall>> {
    if let Some(answer) = value.downcast_atom::<ComplexBallAnswer>() {
        return copied(answer.ball(), value.storage(), context).map(Some);
    }
    let Some(answer) = value.downcast_atom::<RealBallAnswer>() else {
        return Ok(None);
    };
    let ball = copied(answer.ball(), value.storage(), context)?;
    ComplexBall::from_real(&ball, context).map(Some)
}

/// The term of `value` in an operand that takes `takes`. An element of a decoded
/// collection can be of a kind of a single term shape, which holds its term.
///
/// # Errors
///
/// `Fault(Unsupported)` for a value of another kind and `Fault(VariableMismatch)`
/// for one of another ring, both without a span, and those of the construction.
pub(super) fn term_of(value: &Value, takes: Takes<'_>, context: &mut Context) -> Result<Term> {
    if let Some(term) = value.downcast_atom::<Term>() {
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
    if !matches!(takes, Takes::Term)
        && let Some(answer) = value.downcast_atom::<MultivariatePolynomialAnswer>()
    {
        if let Takes::Ring(ring) = takes {
            check_ring(ring, answer.ring(), context)?;
        }
        return answer.ring().to_term(answer.polynomial(), context);
    }
    if let Takes::Ring(ring) = takes
        && let Some(product) = value.downcast_atom::<MultivariateFactorization>()
    {
        check_ring(ring, product.ring(), context)?;
        let polynomial = product.recompose(context)?;
        return product.ring().to_term(&polynomial, context);
    }
    if let Takes::Function | Takes::Numeric = takes
        && let Some(element) = value.downcast_atom::<FieldElement>()
    {
        return Term::from_complex_algebraic(&element.to_complex(context)?, context);
    }
    if let Takes::Numeric = takes
        && let Some(rounded) = value.downcast_atom::<RoundedReal>()
    {
        return Term::number(rounded.value().clone(), context);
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

/// The reduced quotient of `value` with a product of 0 for each condition, whose
/// negative power the constructors keep.
fn rational_term(value: &RationalFunction, context: &mut Context) -> Result<Term> {
    let ring = PolynomialRing::new(Rationals, value.variable(), context)?;
    let numerator = ring.to_term(value.numerator(), context)?;
    let denominator = ring.to_term(value.denominator(), context)?;
    let inverse = denominator.power(-1, context)?;
    let quotient = Term::product(&[numerator, inverse], context)?;
    let zero = Term::number(Rational::from(0_i64), context)?;
    let mut summands = vec![quotient];
    for condition in value.conditions() {
        let inverse = ring.to_term(condition, context)?.power(-1, context)?;
        summands.push(Term::product(&[zero.clone(), inverse], context)?);
    }
    Term::sum(&summands, context)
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
