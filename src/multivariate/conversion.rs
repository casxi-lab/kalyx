//! The conversion of a multivariate polynomial over $\mathbb{Q}$ back into
//! a canonical term.
//!
//! The term is built strictly through the constructors of [`Term`]: zero
//! becomes `0`, each nonzero term becomes the product of its coefficient
//! number and the positive-exponent variables in ring variable order (symbol
//! for exponent 1, `power` for exponent $\ge 2$), and the polynomial is their
//! sum.

use crate::coefficient::Rationals;
use crate::number::Rational;
use crate::term::Term;
use crate::{Context, Result};

use super::ring::STEP_CHARGE;
use super::terms::{MultivariateTerms, internal};
use super::{MultivariatePolynomial, MultivariateRing};

/// Converts `polynomial` in `ring` back into a canonical [`Term`].
pub(super) fn to_term(
    ring: &MultivariateRing<Rationals>,
    polynomial: &MultivariatePolynomial<Rationals>,
    context: &mut Context,
) -> Result<Term> {
    let mut symbols = vec![None; ring.variables.len()];
    let monomials = monomial_terms(ring, &polynomial.terms, &mut symbols, context)?;
    Term::sum(&monomials, context)
}

/// Builds the term of each entry of `terms` in stored order, charging one unit
/// per term before calling the term constructors.
fn monomial_terms(
    ring: &MultivariateRing<Rationals>,
    terms: &MultivariateTerms<Rational>,
    symbols: &mut [Option<Term>],
    context: &mut Context,
) -> Result<Vec<Term>> {
    let mut monomials = Vec::with_capacity(terms.len());
    let mut index = 0;
    while index < terms.len() {
        context.charge(STEP_CHARGE)?;
        monomials.push(monomial_term(ring, terms, index, symbols, context)?);
        index += 1;
    }
    Ok(monomials)
}

/// Builds the term of the polynomial term at `index`.
fn monomial_term(
    ring: &MultivariateRing<Rationals>,
    terms: &MultivariateTerms<Rational>,
    index: usize,
    symbols: &mut [Option<Term>],
    context: &mut Context,
) -> Result<Term> {
    let (powers, coefficient) = match terms.term(index) {
        Some(term) => term,
        None => return Err(internal("a converted term past the last term")),
    };
    let number = Term::number(coefficient.clone(), context)?;
    let factors = collect_factors(ring, powers, number, symbols, context)?;
    if factors.len() == 1 {
        return Ok(factors[0].clone());
    }
    Term::product(&factors, context)
}

/// Collects `number` followed by the positive-exponent variable powers in
/// ring variable order.
fn collect_factors(
    ring: &MultivariateRing<Rationals>,
    powers: &[u32],
    number: Term,
    symbols: &mut [Option<Term>],
    context: &mut Context,
) -> Result<Vec<Term>> {
    let mut factors = Vec::with_capacity(powers.len() + 1);
    factors.push(number);
    let mut var_index = 0;
    while var_index < powers.len() {
        let exponent = powers[var_index];
        if exponent > 0 {
            let symbol = variable_symbol(ring, symbols, var_index, context)?;
            factors.push(variable_power(&symbol, exponent, context)?);
        }
        var_index += 1;
    }
    Ok(factors)
}

/// Returns the cached symbol term for `ring.variables[var_index]`, building
/// it on first use.
fn variable_symbol(
    ring: &MultivariateRing<Rationals>,
    symbols: &mut [Option<Term>],
    var_index: usize,
    context: &mut Context,
) -> Result<Term> {
    match symbols.get(var_index) {
        Some(Some(symbol)) => Ok(symbol.clone()),
        Some(None) => {
            let symbol = Term::symbol(&ring.variables[var_index], context)?;
            symbols[var_index] = Some(symbol.clone());
            Ok(symbol)
        }
        None => Err(internal("a variable index past the ring variables")),
    }
}

/// $x^e$ for $e \ge 1$: the symbol itself for $e = 1$, otherwise
/// `symbol.power(e, context)`.
fn variable_power(symbol: &Term, exponent: u32, context: &mut Context) -> Result<Term> {
    if exponent == 1 {
        Ok(symbol.clone())
    } else {
        symbol.power(i64::from(exponent), context)
    }
}
