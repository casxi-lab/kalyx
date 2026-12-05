//! Evaluation at elements of the coefficient ring and simultaneous
//! substitution of polynomials in $K[x_1, \ldots, x_n]$.

use std::collections::BTreeMap;
use std::convert::Infallible;

use crate::coefficient::CoefficientRing;
use crate::{Context, Error, FaultKind, Result};

use super::arithmetic::{self, highest_bit};
use super::ring::{self, STEP_CHARGE};
use super::terms::{MultivariateTerms, internal};
use super::{MultivariatePolynomial, MultivariateRing};

/// Evaluates `polynomial` at `values`, one element of `K` per variable of
/// `ring` in order. Checks `values.len() == ring.variables().len()` first
/// before any charge.
pub(super) fn evaluate<K>(
    ring: &MultivariateRing<K>,
    polynomial: &MultivariatePolynomial<K>,
    values: &[K::Element],
    context: &mut Context,
) -> Result<K::Element>
where
    K: CoefficientRing,
{
    if values.len() != ring.variables.len() {
        return Err(Error::new(
            FaultKind::OutsideDomain,
            None,
            "evaluation value count differs from the multivariate ring",
        ));
    }
    let zero = ring.coefficients.zero(context)?;
    sum_of_terms(ring, &polynomial.terms, values, zero, context)
}

/// Adds the value of each term of `terms` at `values` to `total`, charging one
/// unit per term.
fn sum_of_terms<K>(
    ring: &MultivariateRing<K>,
    terms: &MultivariateTerms<K::Element>,
    values: &[K::Element],
    total: K::Element,
    context: &mut Context,
) -> Result<K::Element>
where
    K: CoefficientRing,
{
    let mut total = total;
    let mut index = 0;
    while index < terms.len() {
        context.charge(STEP_CHARGE)?;
        total = add_term(ring, terms, index, values, &total, context)?;
        index += 1;
    }
    Ok(total)
}

/// `total` plus the value of the term at `index` of `terms` at `values`.
fn add_term<K>(
    ring: &MultivariateRing<K>,
    terms: &MultivariateTerms<K::Element>,
    index: usize,
    values: &[K::Element],
    total: &K::Element,
    context: &mut Context,
) -> Result<K::Element>
where
    K: CoefficientRing,
{
    let (powers, coefficient) = match terms.term(index) {
        Some(term) => term,
        None => return Err(internal("an evaluated term past the last term")),
    };
    let monomial = evaluate_monomial(&ring.coefficients, powers, values, context)?;
    let product = ring
        .coefficients
        .multiply(coefficient, &monomial, context)?;
    ring.coefficients.add(total, &product, context)
}

/// The value $\prod_i v_i^{e_i}$ of the monomial `powers` at `values`.
fn evaluate_monomial<K>(
    coefficients: &K,
    powers: &[u32],
    values: &[K::Element],
    context: &mut Context,
) -> Result<K::Element>
where
    K: CoefficientRing,
{
    let product = coefficients.one(context)?;
    multiply_evaluated_powers(coefficients, powers, values, product, context)
}

/// Multiplies `product` by $v_i^{e_i}$ for each positive exponent $e_i$.
fn multiply_evaluated_powers<K>(
    coefficients: &K,
    powers: &[u32],
    values: &[K::Element],
    product: K::Element,
    context: &mut Context,
) -> Result<K::Element>
where
    K: CoefficientRing,
{
    let mut product = product;
    let mut index = 0;
    while index < powers.len() {
        let exponent = powers[index];
        if exponent > 0 {
            let power = element_power(coefficients, &values[index], u64::from(exponent), context)?;
            product = coefficients.multiply(&product, &power, context)?;
        }
        index += 1;
    }
    Ok(product)
}

/// $c^k$ in `coefficients`, with $c^0 = 1$ (including $0^0 = 1$).
fn element_power<K>(
    coefficients: &K,
    value: &K::Element,
    exponent: u64,
    context: &mut Context,
) -> Result<K::Element>
where
    K: CoefficientRing,
{
    if exponent == 0 {
        return coefficients.one(context);
    }
    raise_element(coefficients, value, exponent, context)
}

/// $c^k$ for $k \ge 1$ by repeated squaring from the highest bit down.
fn raise_element<K>(
    coefficients: &K,
    value: &K::Element,
    exponent: u64,
    context: &mut Context,
) -> Result<K::Element>
where
    K: CoefficientRing,
{
    let mut bit = highest_bit(exponent) / 2;
    let mut power = value.clone();
    while bit > 0 {
        context.charge(STEP_CHARGE)?;
        power = coefficients.multiply(&power, &power, context)?;
        if exponent & bit != 0 {
            power = coefficients.multiply(&power, value, context)?;
        }
        bit /= 2;
    }
    Ok(power)
}

// ---------------------------------------------------------------------------
// Simultaneous substitution

/// Simultaneously substitutes every bound variable in `values` into
/// `polynomial`, leaving unbound variables as generators. Validates every key
/// in `values` against `ring.variables()` first before building the result.
pub(super) fn substitute<K>(
    ring: &MultivariateRing<K>,
    polynomial: &MultivariatePolynomial<K>,
    values: &BTreeMap<String, MultivariatePolynomial<K>>,
    context: &mut Context,
) -> Result<MultivariatePolynomial<K>>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    validate_bindings(&ring.variables, values, context)?;
    let total = ring::zero(ring, context)?;
    substitute_terms(ring, &polynomial.terms, values, total, context)
}

/// Validates that every key in `values` is a variable of the ring.
fn validate_bindings<K>(
    variables: &[String],
    values: &BTreeMap<String, MultivariatePolynomial<K>>,
    context: &mut Context,
) -> Result<()>
where
    K: CoefficientRing,
{
    for name in values.keys() {
        ring::lookup_variable(variables, name, context)?;
    }
    Ok(())
}

/// Adds the substituted polynomial of each term of `terms` to `total`.
fn substitute_terms<K>(
    ring: &MultivariateRing<K>,
    terms: &MultivariateTerms<K::Element>,
    values: &BTreeMap<String, MultivariatePolynomial<K>>,
    total: MultivariatePolynomial<K>,
    context: &mut Context,
) -> Result<MultivariatePolynomial<K>>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let mut total = total;
    let mut index = 0;
    while index < terms.len() {
        context.charge(STEP_CHARGE)?;
        let term = substitute_one_term(ring, terms, index, values, context)?;
        total = arithmetic::add(ring, &total, &term, context)?;
        index += 1;
    }
    Ok(total)
}

/// Substitutes `values` into the term at `index` of `terms`.
fn substitute_one_term<K>(
    ring: &MultivariateRing<K>,
    terms: &MultivariateTerms<K::Element>,
    index: usize,
    values: &BTreeMap<String, MultivariatePolynomial<K>>,
    context: &mut Context,
) -> Result<MultivariatePolynomial<K>>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let (powers, coefficient) = match terms.term(index) {
        Some(term) => term,
        None => return Err(internal("a substituted term past the last term")),
    };
    let acc = ring::constant(ring, coefficient, context)?;
    multiply_substituted_factors(ring, powers, values, acc, context)
}

/// Multiplies `acc` by the substituted power of each positive-exponent
/// variable in `powers`.
fn multiply_substituted_factors<K>(
    ring: &MultivariateRing<K>,
    powers: &[u32],
    values: &BTreeMap<String, MultivariatePolynomial<K>>,
    acc: MultivariatePolynomial<K>,
    context: &mut Context,
) -> Result<MultivariatePolynomial<K>>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let mut acc = acc;
    let mut var_index = 0;
    while var_index < powers.len() {
        let exponent = powers[var_index];
        if exponent > 0 {
            let factor = substituted_factor(ring, var_index, exponent, values, context)?;
            acc = arithmetic::multiply(ring, &acc, &factor, context)?;
        }
        var_index += 1;
    }
    Ok(acc)
}

/// Computes $p^{e}$ where $p$ is the polynomial bound to `ring.variables[var_index]`
/// or the generator $x_{\mathrm{var\_index}}$ if unbound.
fn substituted_factor<K>(
    ring: &MultivariateRing<K>,
    var_index: usize,
    exponent: u32,
    values: &BTreeMap<String, MultivariatePolynomial<K>>,
    context: &mut Context,
) -> Result<MultivariatePolynomial<K>>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    match values.get(&ring.variables[var_index]) {
        Some(bound) => arithmetic::power(ring, bound, u64::from(exponent), context),
        None => {
            let generator = ring::generator(ring, var_index, context)?;
            arithmetic::power(ring, &generator, u64::from(exponent), context)
        }
    }
}
