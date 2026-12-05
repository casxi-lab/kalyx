//! Ring construction, variable validation, normalization and term builders for
//! multivariate polynomials.

use std::cmp::Ordering;
use std::convert::Infallible;

use crate::coefficient::{CoefficientRing, ZeroTest};
use crate::term::check_name;
use crate::{Context, Error, FaultKind, LimitField, Result};

use super::order::{Monomial, partial_degree};
use super::terms::{self, MultivariateTerms, internal};
use super::{MonomialOrder, MultivariatePolynomial, MultivariateRing};

/// The work units charged for building a ring, besides one plus the byte
/// length of each variable name.
const RING_CHARGE: u64 = 1;

/// The work units charged for each polynomial that an operation returns, after
/// its checks.
const RESULT_CHARGE: u64 = 1;

/// The work units charged for each step of a loop.
pub(super) const STEP_CHARGE: u64 = 1;

/// Validates the variable list and monomial order of a new ring, checks the
/// node and input-byte limits, and charges the context.
pub(super) fn validate_ring_inputs(
    variables: &[&str],
    order: MonomialOrder,
    context: &mut Context,
) -> Result<()> {
    context.check(LimitField::Nodes, variables.len() as u64)?;
    if let MonomialOrder::Block { first } = order
        && first > variables.len()
    {
        return Err(Error::new(
            FaultKind::OutsideDomain,
            None,
            "block order split exceeds the number of variables",
        ));
    }
    validate_variables(variables, context)?;
    context.charge(RING_CHARGE)
}

/// Validates each variable name in order (syntax/reserved name before
/// duplicate check), checks `max_input_bytes`, and charges `name.len() + 1`
/// per variable.
fn validate_variables(variables: &[&str], context: &mut Context) -> Result<()> {
    let mut total_bytes: Option<u64> = Some(0);
    let mut index = 0;
    while index < variables.len() {
        let name = variables[index];
        total_bytes = add_option(total_bytes, name.len() as u64);
        context.check_bound_at(LimitField::InputBytes, total_bytes, None)?;
        check_name(name)?;
        if has_duplicate(variables, index) {
            return Err(Error::new(
                FaultKind::Syntax,
                None,
                "duplicate variable name in multivariate ring",
            ));
        }
        context.charge((name.len() as u64).saturating_add(1))?;
        index += 1;
    }
    Ok(())
}

/// Whether `variables[index]` equals any earlier entry in `variables[0..index]`.
fn has_duplicate(variables: &[&str], index: usize) -> bool {
    let target = variables[index].as_bytes();
    let mut earlier = 0;
    while earlier < index {
        if same_name(variables[earlier].as_bytes(), target) {
            return true;
        }
        earlier += 1;
    }
    false
}

/// Whether two byte strings are identical.
pub(super) fn same_name(left: &[u8], right: &[u8]) -> bool {
    let mut index = 0;
    while index < left.len() && index < right.len() {
        if left[index] != right[index] {
            return false;
        }
        index += 1;
    }
    left.len() == right.len()
}

/// The smaller of two byte lengths, as work units for comparing two names.
pub(super) const fn shorter(left: usize, right: usize) -> u64 {
    if left < right {
        left as u64
    } else {
        right as u64
    }
}

/// Finds `name` in `variables`, charging `min(name.len(), entry.len()) + 1`
/// per variable compared, or returns `Fault(UnknownSymbol)` without a span.
pub(super) fn lookup_variable(
    variables: &[String],
    name: &str,
    context: &mut Context,
) -> Result<usize> {
    let mut index = 0;
    while index < variables.len() {
        let entry = &variables[index];
        context.charge(shorter(name.len(), entry.len()).saturating_add(1))?;
        if same_name(name.as_bytes(), entry.as_bytes()) {
            return Ok(index);
        }
        index += 1;
    }
    Err(Error::new(
        FaultKind::UnknownSymbol,
        None,
        "unknown variable in multivariate ring",
    ))
}

/// Copies the variable names into owned strings in their given order.
pub(super) fn copy_variables(variables: &[&str]) -> Vec<String> {
    let mut owned = Vec::with_capacity(variables.len());
    let mut index = 0;
    while index < variables.len() {
        owned.push(String::from(variables[index]));
        index += 1;
    }
    owned
}

/// `total + value`, or `None` when `total` is `None` or the sum overflows `u64`.
const fn add_option(total: Option<u64>, value: u64) -> Option<u64> {
    match total {
        Some(total) => total.checked_add(value),
        None => None,
    }
}

/// Whether `value` is zero by the zero test of `coefficients`.
pub(super) fn is_zero<K>(
    coefficients: &K,
    value: &K::Element,
    context: &mut Context,
) -> Result<bool>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    match coefficients.zero_test(value, context)? {
        ZeroTest::Zero => Ok(true),
        ZeroTest::Nonzero => Ok(false),
        ZeroTest::Undecided(reason) => match reason {},
    }
}

/// Checks `terms` against the limits of `context`, charges one unit, and wraps
/// them into a `MultivariatePolynomial`.
pub(super) fn admit<K>(
    ring: &MultivariateRing<K>,
    terms: MultivariateTerms<K::Element>,
    context: &mut Context,
) -> Result<MultivariatePolynomial<K>>
where
    K: CoefficientRing,
{
    terms::check(&terms, &ring.variables, context)?;
    context.charge(RESULT_CHARGE)?;
    Ok(MultivariatePolynomial { terms })
}

/// Builds a single-term polynomial (or zero if `coefficient` tests as zero)
/// and admits it.
pub(super) fn monomial<K>(
    ring: &MultivariateRing<K>,
    coefficient: K::Element,
    powers: Vec<u32>,
    degree: u32,
    context: &mut Context,
) -> Result<MultivariatePolynomial<K>>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let mut terms = MultivariateTerms::new();
    if !is_zero(&ring.coefficients, &coefficient, context)? {
        terms.push(
            &ring.variables,
            &ring.coefficients,
            ring.order,
            powers,
            degree,
            coefficient,
        )?;
    }
    admit(ring, terms, context)
}

/// The zero polynomial of `ring`.
pub(super) fn zero<K>(
    ring: &MultivariateRing<K>,
    context: &mut Context,
) -> Result<MultivariatePolynomial<K>>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    admit(ring, MultivariateTerms::new(), context)
}

/// The polynomial 1 of `ring`.
pub(super) fn one<K>(
    ring: &MultivariateRing<K>,
    context: &mut Context,
) -> Result<MultivariatePolynomial<K>>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let one = ring.coefficients.one(context)?;
    monomial(ring, one, vec![0; ring.variables.len()], 0, context)
}

/// The constant polynomial `value` of `ring`.
pub(super) fn constant<K>(
    ring: &MultivariateRing<K>,
    value: &K::Element,
    context: &mut Context,
) -> Result<MultivariatePolynomial<K>>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    monomial(
        ring,
        value.clone(),
        vec![0; ring.variables.len()],
        0,
        context,
    )
}

/// The variable at `index` as a polynomial of `ring`.
pub(super) fn generator<K>(
    ring: &MultivariateRing<K>,
    index: usize,
    context: &mut Context,
) -> Result<MultivariatePolynomial<K>>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    if index >= ring.variables.len() {
        return Err(Error::new(
            FaultKind::OutsideDomain,
            None,
            "variable index is outside the multivariate ring",
        ));
    }
    terms::check_exponent(Some(1), context)?;
    let one = ring.coefficients.one(context)?;
    let mut powers = vec![0; ring.variables.len()];
    powers[index] = 1;
    monomial(ring, one, powers, 1, context)
}

/// Normalizes a slice of `(powers, coefficient)` pairs into canonical form.
pub(super) fn from_terms<K>(
    ring: &MultivariateRing<K>,
    terms: &[(&[u32], K::Element)],
    context: &mut Context,
) -> Result<MultivariatePolynomial<K>>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    context.check(LimitField::Nodes, terms.len() as u64)?;
    let entries = prepare_terms(ring, terms, context)?;
    if entries.is_empty() {
        return admit(ring, MultivariateTerms::new(), context);
    }
    let positions = sorted_order(&entries, context)?;
    let merged = merge_sorted_terms(ring, &entries, &positions, context)?;
    admit(ring, merged, context)
}

/// Validates each `(powers, coefficient)` pair and converts it into a
/// `(Monomial, K::Element)` entry.
fn prepare_terms<K>(
    ring: &MultivariateRing<K>,
    terms: &[(&[u32], K::Element)],
    context: &Context,
) -> Result<Vec<(Monomial, K::Element)>>
where
    K: CoefficientRing,
{
    let mut entries = Vec::with_capacity(terms.len());
    let mut index = 0;
    while index < terms.len() {
        let (powers, coefficient) = &terms[index];
        if powers.len() != ring.variables.len() {
            return Err(Error::new(
                FaultKind::OutsideDomain,
                None,
                "monomial exponent count differs from the ring",
            ));
        }
        let degree = partial_degree(powers, 0, powers.len());
        terms::check_exponent(Some(degree), context)?;
        entries.push((
            Monomial::new(powers.to_vec(), degree as u32, ring.order),
            coefficient.clone(),
        ));
        index += 1;
    }
    Ok(entries)
}

/// The positions `0..entries.len()` sorted by `Monomial::cmp`, charging one
/// unit per merge step.
fn sorted_order<E>(entries: &[(Monomial, E)], context: &mut Context) -> Result<Vec<usize>> {
    let mut positions = identity(entries.len());
    let mut width: usize = 1;
    while width < entries.len() {
        positions = merge_pass(entries, &positions, width, context)?;
        width = width.saturating_mul(2);
    }
    Ok(positions)
}

/// The positions `0..length`.
fn identity(length: usize) -> Vec<usize> {
    let mut positions = Vec::with_capacity(length);
    let mut index = 0;
    while index < length {
        positions.push(index);
        index += 1;
    }
    positions
}

/// One pass of bottom-up merge sort over `positions`.
fn merge_pass<E>(
    entries: &[(Monomial, E)],
    positions: &[usize],
    width: usize,
    context: &mut Context,
) -> Result<Vec<usize>> {
    let mut merged = Vec::with_capacity(positions.len());
    let mut start = 0;
    while start < positions.len() {
        let middle = advance(start, width, positions.len());
        let end = advance(middle, width, positions.len());
        merge_runs(
            entries,
            positions,
            (start, middle, end),
            &mut merged,
            context,
        )?;
        start = end;
    }
    Ok(merged)
}

/// `start + width`, capped at `length`.
const fn advance(start: usize, width: usize, length: usize) -> usize {
    if width > length - start {
        length
    } else {
        start + width
    }
}

/// Merges `start..middle` and `middle..end` of `positions` into `merged`.
fn merge_runs<E>(
    entries: &[(Monomial, E)],
    positions: &[usize],
    run: (usize, usize, usize),
    merged: &mut Vec<usize>,
    context: &mut Context,
) -> Result<()> {
    let (start, middle, end) = run;
    let mut left = start;
    let mut right = middle;
    while left < middle || right < end {
        context.charge(STEP_CHARGE)?;
        let from_left = takes_left(entries, positions, (left, middle, right, end))?;
        let next = if from_left { left } else { right };
        merged.push(position_at(positions, next)?);
        if from_left {
            left += 1;
        } else {
            right += 1;
        }
    }
    Ok(())
}

/// Whether the next position in `merge_runs` comes from the left run.
fn takes_left<E>(
    entries: &[(Monomial, E)],
    positions: &[usize],
    cursors: (usize, usize, usize, usize),
) -> Result<bool> {
    let (left, middle, right, end) = cursors;
    if left >= middle {
        return Ok(false);
    }
    if right >= end {
        return Ok(true);
    }
    let left_entry = entry_at(entries, positions, left)?;
    let right_entry = entry_at(entries, positions, right)?;
    Ok(left_entry.0.cmp(&right_entry.0) != Ordering::Greater)
}

/// `positions[index]`.
fn position_at(positions: &[usize], index: usize) -> Result<usize> {
    match positions.get(index) {
        Some(position) => Ok(*position),
        None => Err(internal("a merge step outside its runs")),
    }
}

/// `entries[positions[index]]`.
fn entry_at<'a, E>(
    entries: &'a [(Monomial, E)],
    positions: &[usize],
    index: usize,
) -> Result<&'a (Monomial, E)> {
    match positions.get(index) {
        Some(position) => match entries.get(*position) {
            Some(entry) => Ok(entry),
            None => Err(internal("a sorted position outside its list")),
        },
        None => Err(internal("a sorted position outside its list")),
    }
}

/// Combines equal adjacent monomials in sorted order `positions` and drops
/// terms whose coefficients test as zero.
fn merge_sorted_terms<K>(
    ring: &MultivariateRing<K>,
    entries: &[(Monomial, K::Element)],
    positions: &[usize],
    context: &mut Context,
) -> Result<MultivariateTerms<K::Element>>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let mut merged = MultivariateTerms::with_capacity(positions.len());
    let mut pending: Option<(Monomial, K::Element)> = None;
    let mut index = 0;
    while index < positions.len() {
        context.charge(STEP_CHARGE)?;
        let (mono, coeff) = entry_at(entries, positions, index)?;
        pending = step_merge(ring, pending, mono, coeff, &mut merged, context)?;
        index += 1;
    }
    flush_pending(ring, pending, &mut merged, context)?;
    Ok(merged)
}

/// Processes one sorted `(mono, coeff)` entry against `pending`.
fn step_merge<K>(
    ring: &MultivariateRing<K>,
    pending: Option<(Monomial, K::Element)>,
    mono: &Monomial,
    coeff: &K::Element,
    merged: &mut MultivariateTerms<K::Element>,
    context: &mut Context,
) -> Result<Option<(Monomial, K::Element)>>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    match pending {
        None => Ok(Some((mono.clone(), coeff.clone()))),
        Some((prev_mono, prev_coeff)) => {
            if prev_mono.cmp(mono) == Ordering::Equal {
                let sum = ring.coefficients.add(&prev_coeff, coeff, context)?;
                Ok(Some((prev_mono, sum)))
            } else {
                flush_pending(ring, Some((prev_mono, prev_coeff)), merged, context)?;
                Ok(Some((mono.clone(), coeff.clone())))
            }
        }
    }
}

/// Appends `pending` to `merged` unless its coefficient tests as zero.
fn flush_pending<K>(
    ring: &MultivariateRing<K>,
    pending: Option<(Monomial, K::Element)>,
    merged: &mut MultivariateTerms<K::Element>,
    context: &mut Context,
) -> Result<()>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    if let Some((mono, coeff)) = pending
        && !is_zero(&ring.coefficients, &coeff, context)?
    {
        merged.push(
            &ring.variables,
            &ring.coefficients,
            ring.order,
            mono.powers().to_vec(),
            mono.degree(),
            coeff,
        )?;
    }
    Ok(())
}

/// Whether `polynomial` is monic: its leading coefficient equals 1.
pub(super) fn is_monic<K>(
    ring: &MultivariateRing<K>,
    polynomial: &MultivariatePolynomial<K>,
    context: &mut Context,
) -> Result<bool>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    match polynomial.leading_term() {
        None => Ok(false),
        Some((_, leading)) => {
            let one = ring.coefficients.one(context)?;
            let diff = ring.coefficients.subtract(leading, &one, context)?;
            is_zero(&ring.coefficients, &diff, context)
        }
    }
}
