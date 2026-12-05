//! The shared arithmetic and partial-derivative algorithms of the
//! multivariate polynomial ring $K[x_1, \ldots, x_n]$: copying, negation,
//! sums, differences, products, powers by repeated squaring, and partial
//! derivatives, once for every coefficient ring $K$ whose zero test always
//! decides.

use std::cmp::Ordering;
use std::convert::Infallible;

use crate::coefficient::CoefficientRing;
use crate::number::Integer;
use crate::{Context, Result};

use super::order::partial_degree;
use super::ring::{self, STEP_CHARGE};
use super::terms::{self, EXPONENT_WIDTH, MultivariateTerms, internal};
use super::{MultivariatePolynomial, MultivariateRing};

/// Whether a merge adds or subtracts its second operand.
#[derive(Clone, Copy)]
enum MultivariateSign {
    /// The sum of the two operands.
    Plus,
    /// The first operand minus the second.
    Minus,
}

/// The positions of a merge in its two operands.
struct MultivariateCursor {
    left: usize,
    right: usize,
}

/// A copy of `polynomial`: one unit per term for the copy, then admitted
/// under the limits of `context`.
pub(super) fn copy<K>(
    ring: &MultivariateRing<K>,
    polynomial: &MultivariatePolynomial<K>,
    context: &mut Context,
) -> Result<MultivariatePolynomial<K>>
where
    K: CoefficientRing,
{
    let copied = copy_terms(&polynomial.terms, context)?;
    ring::admit(ring, copied, context)
}

/// Copies `terms`, charging one unit per term.
fn copy_terms<E: Clone>(
    terms: &MultivariateTerms<E>,
    context: &mut Context,
) -> Result<MultivariateTerms<E>> {
    let mut index = 0;
    while index < terms.len() {
        context.charge(STEP_CHARGE)?;
        index += 1;
    }
    Ok(terms.clone())
}

// ---------------------------------------------------------------------------
// Negation, sums and differences

/// $-a$: one unit and the negation of the coefficient for each term.
pub(super) fn negate<K>(
    ring: &MultivariateRing<K>,
    polynomial: &MultivariatePolynomial<K>,
    context: &mut Context,
) -> Result<MultivariatePolynomial<K>>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let negated = negated_terms(ring, &polynomial.terms, context)?;
    ring::admit(ring, negated, context)
}

/// The terms of `terms` with their coefficients negated.
fn negated_terms<K>(
    ring: &MultivariateRing<K>,
    terms: &MultivariateTerms<K::Element>,
    context: &mut Context,
) -> Result<MultivariateTerms<K::Element>>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let mut negated = MultivariateTerms::with_capacity(terms.len());
    let mut index = 0;
    while index < terms.len() {
        context.charge(STEP_CHARGE)?;
        push_negated(ring, terms, index, &mut negated, context)?;
        index += 1;
    }
    Ok(negated)
}

/// Appends the negation of the term at `index` of `terms` to `negated`.
fn push_negated<K>(
    ring: &MultivariateRing<K>,
    terms: &MultivariateTerms<K::Element>,
    index: usize,
    negated: &mut MultivariateTerms<K::Element>,
    context: &mut Context,
) -> Result<()>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let (powers, coefficient) = match terms.term(index) {
        Some(term) => term,
        None => return Err(internal("a negated term past the last term")),
    };
    let degree = term_degree_u32(powers)?;
    let value = ring.coefficients.negate(coefficient, context)?;
    negated.push(
        &ring.variables,
        &ring.coefficients,
        ring.order,
        powers.to_vec(),
        degree,
        value,
    )
}

/// $a + b$.
pub(super) fn add<K>(
    ring: &MultivariateRing<K>,
    left: &MultivariatePolynomial<K>,
    right: &MultivariatePolynomial<K>,
    context: &mut Context,
) -> Result<MultivariatePolynomial<K>>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let merged = merge(
        ring,
        &left.terms,
        &right.terms,
        MultivariateSign::Plus,
        context,
    )?;
    ring::admit(ring, merged, context)
}

/// $a - b$.
pub(super) fn subtract<K>(
    ring: &MultivariateRing<K>,
    left: &MultivariatePolynomial<K>,
    right: &MultivariatePolynomial<K>,
    context: &mut Context,
) -> Result<MultivariatePolynomial<K>>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let merged = merge(
        ring,
        &left.terms,
        &right.terms,
        MultivariateSign::Minus,
        context,
    )?;
    ring::admit(ring, merged, context)
}

/// The sum `total + addend` of two owned polynomials, as term expansion adds
/// its monomials, then admitted.
pub(super) fn accumulate<K>(
    ring: &MultivariateRing<K>,
    total: MultivariatePolynomial<K>,
    addend: MultivariatePolynomial<K>,
    context: &mut Context,
) -> Result<MultivariatePolynomial<K>>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let sum = sum_terms(ring, total.terms, addend.terms, context)?;
    ring::admit(ring, sum, context)
}

/// The terms of `total + addend`: `addend` when `total` has no terms, `total`
/// when `addend` has none, `addend` appended to `total` when its least
/// monomial is strictly above `total`'s greatest monomial, and the merge
/// otherwise.
fn sum_terms<K>(
    ring: &MultivariateRing<K>,
    total: MultivariateTerms<K::Element>,
    addend: MultivariateTerms<K::Element>,
    context: &mut Context,
) -> Result<MultivariateTerms<K::Element>>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    match (total.last_monomial(), addend.first_monomial()) {
        (None, _) => Ok(addend),
        (_, None) => Ok(total),
        (Some(top), Some(bottom)) => {
            if ring.order.compare_exponents(top, bottom) == Ordering::Less {
                append(ring, total, &addend, context)
            } else {
                merge(ring, &total, &addend, MultivariateSign::Plus, context)
            }
        }
    }
}

/// `total` with the terms of `addend`, whose monomials all strictly follow
/// those of `total` under `ring.order`, appended in order: one unit per term.
fn append<K>(
    ring: &MultivariateRing<K>,
    total: MultivariateTerms<K::Element>,
    addend: &MultivariateTerms<K::Element>,
    context: &mut Context,
) -> Result<MultivariateTerms<K::Element>>
where
    K: CoefficientRing,
{
    let mut joined = total;
    let mut index = 0;
    while index < addend.len() {
        context.charge(STEP_CHARGE)?;
        push_copy(ring, addend, index, &mut joined)?;
        index += 1;
    }
    Ok(joined)
}

/// Appends a copy of the term at `index` of `terms` to `target`.
fn push_copy<K>(
    ring: &MultivariateRing<K>,
    terms: &MultivariateTerms<K::Element>,
    index: usize,
    target: &mut MultivariateTerms<K::Element>,
) -> Result<()>
where
    K: CoefficientRing,
{
    match terms.term(index) {
        Some((powers, coefficient)) => {
            let degree = term_degree_u32(powers)?;
            target.push(
                &ring.variables,
                &ring.coefficients,
                ring.order,
                powers.to_vec(),
                degree,
                coefficient.clone(),
            )
        }
        None => Err(internal("a copied term past the last term")),
    }
}

/// The terms of `left` plus or minus `right`, merged in increasing monomial
/// order under `ring.order`.
fn merge<K>(
    ring: &MultivariateRing<K>,
    left: &MultivariateTerms<K::Element>,
    right: &MultivariateTerms<K::Element>,
    sign: MultivariateSign,
    context: &mut Context,
) -> Result<MultivariateTerms<K::Element>>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let mut merged = MultivariateTerms::with_capacity(left.len().saturating_add(right.len()));
    let mut cursor = MultivariateCursor { left: 0, right: 0 };
    while cursor.left < left.len() || cursor.right < right.len() {
        context.charge(STEP_CHARGE)?;
        merge_step(ring, (left, right), sign, &mut cursor, &mut merged, context)?;
    }
    Ok(merged)
}

/// One step of [`merge`]: the term of smaller monomial, or the combination of
/// two terms of equal monomial, at the cursor.
fn merge_step<K>(
    ring: &MultivariateRing<K>,
    operands: (
        &MultivariateTerms<K::Element>,
        &MultivariateTerms<K::Element>,
    ),
    sign: MultivariateSign,
    cursor: &mut MultivariateCursor,
    merged: &mut MultivariateTerms<K::Element>,
    context: &mut Context,
) -> Result<()>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let (left, right) = operands;
    match (left.term(cursor.left), right.term(cursor.right)) {
        (Some((low, value)), None) => {
            let degree = term_degree_u32(low)?;
            merged.push(
                &ring.variables,
                &ring.coefficients,
                ring.order,
                low.to_vec(),
                degree,
                value.clone(),
            )?;
            cursor.left += 1;
            Ok(())
        }
        (None, Some((high, value))) => {
            push_signed(ring, high, value, sign, merged, context)?;
            cursor.right += 1;
            Ok(())
        }
        (Some((low, first)), Some((high, second))) => {
            match ring.order.compare_exponents(low, high) {
                Ordering::Less => {
                    let degree = term_degree_u32(low)?;
                    merged.push(
                        &ring.variables,
                        &ring.coefficients,
                        ring.order,
                        low.to_vec(),
                        degree,
                        first.clone(),
                    )?;
                    cursor.left += 1;
                }
                Ordering::Greater => {
                    push_signed(ring, high, second, sign, merged, context)?;
                    cursor.right += 1;
                }
                Ordering::Equal => {
                    push_combined(ring, low, (first, second), sign, merged, context)?;
                    cursor.left += 1;
                    cursor.right += 1;
                }
            }
            Ok(())
        }
        (None, None) => Err(internal("a merge step past both operands")),
    }
}

/// Appends the term of the second operand alone: its coefficient for a sum,
/// and its negation for a difference.
fn push_signed<K>(
    ring: &MultivariateRing<K>,
    powers: &[u32],
    value: &K::Element,
    sign: MultivariateSign,
    merged: &mut MultivariateTerms<K::Element>,
    context: &mut Context,
) -> Result<()>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let degree = term_degree_u32(powers)?;
    let signed = match sign {
        MultivariateSign::Plus => value.clone(),
        MultivariateSign::Minus => ring.coefficients.negate(value, context)?,
    };
    merged.push(
        &ring.variables,
        &ring.coefficients,
        ring.order,
        powers.to_vec(),
        degree,
        signed,
    )
}

/// Appends the sum or the difference of two coefficients of the same
/// monomial, unless the zero test finds the result zero.
fn push_combined<K>(
    ring: &MultivariateRing<K>,
    powers: &[u32],
    values: (&K::Element, &K::Element),
    sign: MultivariateSign,
    merged: &mut MultivariateTerms<K::Element>,
    context: &mut Context,
) -> Result<()>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let degree = term_degree_u32(powers)?;
    let (first, second) = values;
    let combined = match sign {
        MultivariateSign::Plus => ring.coefficients.add(first, second, context)?,
        MultivariateSign::Minus => ring.coefficients.subtract(first, second, context)?,
    };
    if !ring::is_zero(&ring.coefficients, &combined, context)? {
        merged.push(
            &ring.variables,
            &ring.coefficients,
            ring.order,
            powers.to_vec(),
            degree,
            combined,
        )?;
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Products and powers

/// $a b$. Checks the total degree sum against `min(max_exponent, u32::MAX)`
/// first before any coefficient arithmetic, then multiplies term-by-term from
/// the operand with fewer terms (compatibility with multiplication preserves
/// row order) and checks every partial sum.
pub(super) fn multiply<K>(
    ring: &MultivariateRing<K>,
    left: &MultivariatePolynomial<K>,
    right: &MultivariatePolynomial<K>,
    context: &mut Context,
) -> Result<MultivariatePolynomial<K>>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    check_product_degree(&left.terms, &right.terms, context)?;
    let total = if left.terms.len() <= right.terms.len() {
        product_rows(ring, &left.terms, &right.terms, context)?
    } else {
        product_rows(ring, &right.terms, &left.terms, context)?
    };
    ring::admit(ring, total, context)
}

/// Checks the total degree bound of the product of `left` and `right`, when
/// neither is zero, against `min(max_exponent, u32::MAX)`.
fn check_product_degree<E>(
    left: &MultivariateTerms<E>,
    right: &MultivariateTerms<E>,
    context: &Context,
) -> Result<()> {
    match (left.max_degree(), right.max_degree()) {
        (Some(first), Some(second)) => {
            terms::check_exponent(u64::from(first).checked_add(u64::from(second)), context)
        }
        _ => Ok(()),
    }
}

/// The terms of the product of `rows` and `other`, summed row by row.
fn product_rows<K>(
    ring: &MultivariateRing<K>,
    rows: &MultivariateTerms<K::Element>,
    other: &MultivariateTerms<K::Element>,
    context: &mut Context,
) -> Result<MultivariateTerms<K::Element>>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let mut total = MultivariateTerms::new();
    let mut index = 0;
    while index < rows.len() {
        context.charge(STEP_CHARGE)?;
        let row = product_row(ring, rows, index, other, context)?;
        total = sum_terms(ring, total, row, context)?;
        terms::check(&total, &ring.variables, context)?;
        index += 1;
    }
    Ok(total)
}

/// The row of the term at `index` of `rows`: that term times `other`.
fn product_row<K>(
    ring: &MultivariateRing<K>,
    rows: &MultivariateTerms<K::Element>,
    index: usize,
    other: &MultivariateTerms<K::Element>,
    context: &mut Context,
) -> Result<MultivariateTerms<K::Element>>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    match rows.term(index) {
        Some(factor) => scaled_terms(ring, factor, other, context),
        None => Err(internal("a row past the last term")),
    }
}

/// The terms of `factor` times `other`, in the order of `other`.
fn scaled_terms<K>(
    ring: &MultivariateRing<K>,
    factor: (&[u32], &K::Element),
    other: &MultivariateTerms<K::Element>,
    context: &mut Context,
) -> Result<MultivariateTerms<K::Element>>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let mut row = MultivariateTerms::with_capacity(other.len());
    let mut position = 0;
    while position < other.len() {
        context.charge(STEP_CHARGE)?;
        push_product(ring, factor, other, position, &mut row, context)?;
        position += 1;
    }
    Ok(row)
}

/// Appends `factor` times the term at `position` of `other` to `row`, checking
/// the exponent sums and total degree before coefficient multiplication and
/// dropping zero products via `zero_test`.
fn push_product<K>(
    ring: &MultivariateRing<K>,
    factor: (&[u32], &K::Element),
    other: &MultivariateTerms<K::Element>,
    position: usize,
    row: &mut MultivariateTerms<K::Element>,
    context: &mut Context,
) -> Result<()>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let (shift, scale) = factor;
    let (powers, value) = match other.term(position) {
        Some(term) => term,
        None => return Err(internal("a product term past the last term")),
    };
    let (sum_powers, sum_degree) = add_exponents(shift, powers, context)?;
    let product = ring.coefficients.multiply(scale, value, context)?;
    if !ring::is_zero(&ring.coefficients, &product, context)? {
        row.push(
            &ring.variables,
            &ring.coefficients,
            ring.order,
            sum_powers,
            sum_degree,
            product,
        )?;
    }
    Ok(())
}

/// Adds two exponent vectors of equal length, checking each sum and the
/// total degree against `min(max_exponent, u32::MAX)` before returning.
fn add_exponents(left: &[u32], right: &[u32], context: &Context) -> Result<(Vec<u32>, u32)> {
    if left.len() != right.len() {
        return Err(internal("exponent vectors of different lengths in product"));
    }
    let (powers, degree) = sum_exponent_entries(left, right)?;
    terms::check_exponent(degree, context)?;
    match degree {
        Some(total) if total <= EXPONENT_WIDTH => Ok((powers, total as u32)),
        _ => Err(internal("a product degree beyond u32::MAX")),
    }
}

/// Sums corresponding entries of `left` and `right`, accumulating total degree.
fn sum_exponent_entries(left: &[u32], right: &[u32]) -> Result<(Vec<u32>, Option<u64>)> {
    let mut powers = Vec::with_capacity(left.len());
    let mut total: Option<u64> = Some(0);
    let mut index = 0;
    while index < left.len() {
        let sum = match left[index].checked_add(right[index]) {
            Some(sum) => sum,
            None => return Err(internal("an exponent sum beyond u32::MAX")),
        };
        total = match total {
            Some(acc) => acc.checked_add(u64::from(sum)),
            None => None,
        };
        powers.push(sum);
        index += 1;
    }
    Ok((powers, total))
}

/// $a^k$ by repeated squaring from the highest binary digit of $k$ down, with
/// $a^0 = 1$ for every polynomial $a$, including $0^0 = 1$, and $0^k = 0$ for
/// $k \ge 1$.
pub(super) fn power<K>(
    ring: &MultivariateRing<K>,
    base: &MultivariatePolynomial<K>,
    exponent: u64,
    context: &mut Context,
) -> Result<MultivariatePolynomial<K>>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    terms::check_exponent(Some(exponent), context)?;
    check_power_degree(&base.terms, exponent, context)?;
    if exponent == 0 {
        return ring::one(ring, context);
    }
    let result = copy(ring, base, context)?;
    raise(ring, base, result, exponent, context)
}

/// Checks the total degree bound of `base^exponent` against
/// `min(max_exponent, u32::MAX)`.
fn check_power_degree<E>(
    base: &MultivariateTerms<E>,
    exponent: u64,
    context: &Context,
) -> Result<()> {
    match base.max_degree() {
        Some(degree) => terms::check_exponent(u64::from(degree).checked_mul(exponent), context),
        None => Ok(()),
    }
}

/// $a^k$ for $k \ge 1$, from the highest bit of $k$ down, starting from `result = base`.
fn raise<K>(
    ring: &MultivariateRing<K>,
    base: &MultivariatePolynomial<K>,
    mut result: MultivariatePolynomial<K>,
    exponent: u64,
    context: &mut Context,
) -> Result<MultivariatePolynomial<K>>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let mut bit = highest_bit(exponent) / 2;
    while bit > 0 {
        context.charge(STEP_CHARGE)?;
        result = multiply(ring, &result, &result, context)?;
        if exponent & bit != 0 {
            result = multiply(ring, &result, base, context)?;
        }
        bit /= 2;
    }
    Ok(result)
}

/// The highest power of two that is at most `value`, for `value >= 1`.
pub(super) fn highest_bit(value: u64) -> u64 {
    let mut bit: u64 = 1;
    while bit <= value / 2 {
        bit *= 2;
    }
    bit
}

// ---------------------------------------------------------------------------
// Partial derivative

/// $\partial a / \partial x_i$: looks up `variable` in `ring.variables`
/// (returning `Fault(UnknownSymbol)` if absent), then differentiates each term
/// using `from_integer` and `multiply` without dividing coefficients, dropping
/// terms whose coefficients vanish via `zero_test`.
pub(super) fn derivative<K>(
    ring: &MultivariateRing<K>,
    polynomial: &MultivariatePolynomial<K>,
    variable: &str,
    context: &mut Context,
) -> Result<MultivariatePolynomial<K>>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let var_index = ring::lookup_variable(&ring.variables, variable, context)?;
    let derived = derived_terms(ring, &polynomial.terms, var_index, context)?;
    ring::admit(ring, derived, context)
}

/// The terms of the partial derivative of `terms` with respect to variable
/// `var_index`.
fn derived_terms<K>(
    ring: &MultivariateRing<K>,
    terms: &MultivariateTerms<K::Element>,
    var_index: usize,
    context: &mut Context,
) -> Result<MultivariateTerms<K::Element>>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let mut derived = MultivariateTerms::with_capacity(terms.len());
    let mut index = 0;
    while index < terms.len() {
        context.charge(STEP_CHARGE)?;
        push_derived(ring, terms, index, var_index, &mut derived, context)?;
        index += 1;
    }
    Ok(derived)
}

/// Appends the partial derivative of the term at `index` of `terms` to
/// `derived`, or nothing when the exponent of `var_index` is 0 or the
/// scaled coefficient tests as zero.
fn push_derived<K>(
    ring: &MultivariateRing<K>,
    terms: &MultivariateTerms<K::Element>,
    index: usize,
    var_index: usize,
    derived: &mut MultivariateTerms<K::Element>,
    context: &mut Context,
) -> Result<()>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let (powers, coefficient) = match terms.term(index) {
        Some(term) => term,
        None => return Err(internal("a derived term past the last term")),
    };
    let exponent = powers[var_index];
    if exponent == 0 {
        return Ok(());
    }
    let degree = term_degree_u32(powers)?;
    if degree == 0 {
        return Err(internal("a positive exponent in a degree-zero monomial"));
    }
    let multiple = ring
        .coefficients
        .from_integer(&Integer::from(u64::from(exponent)), context)?;
    let value = ring
        .coefficients
        .multiply(&multiple, coefficient, context)?;
    if !ring::is_zero(&ring.coefficients, &value, context)? {
        let mut new_powers = powers.to_vec();
        new_powers[var_index] = exponent - 1;
        derived.push(
            &ring.variables,
            &ring.coefficients,
            ring.order,
            new_powers,
            degree - 1,
            value,
        )?;
    }
    Ok(())
}

/// The total degree of an admitted exponent slice as `u32`.
fn term_degree_u32(powers: &[u32]) -> Result<u32> {
    let degree = partial_degree(powers, 0, powers.len());
    if degree <= EXPONENT_WIDTH {
        Ok(degree as u32)
    } else {
        Err(internal(
            "an admitted term with total degree beyond u32::MAX",
        ))
    }
}
