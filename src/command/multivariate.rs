//! Command-entry helpers and handlers for the eight multivariate polynomial
//! operations (`poly-ring`, `mpoly`, `mdiv`, `mgcd`, `mfactor`, `mp-at`,
//! `msubs`, and `mdiff`).

use std::collections::{BTreeMap, BTreeSet};

use crate::algebra;
use crate::coefficient::Rationals;
use crate::multivariate::{MonomialOrder, MultivariatePolynomial, MultivariateRing};
use crate::term::Term;
use crate::{Context, Error, FaultKind, Result, Settled, Span};

use super::bindings::{ascii_trim_bounds, split_binding_entry};
use super::dispatch::{extract_number, variable_error};
use super::operands::{self, Entry, Reading, Table};
use super::{Answer, MultivariatePolynomialAnswer, Request};

/// Parses a comma-separated list of distinct, non-reserved ring variable
/// identifiers from `text`.
///
/// Charges `text.len() + 1` work units first and one unit per comma-separated
/// segment. Empty or ASCII-whitespace-only text returns an empty vector
/// (representing $\mathbb{Q}[]$). Empty segments, invalid identifiers
/// (first-invalid-character span), and duplicates fail with `Fault(Syntax)`;
/// reserved names (`pi`, `i`, `undefined`) fail with `Fault(Unsupported)` and
/// the whole-name byte span into `text`.
pub(crate) fn parse_names(text: &str, context: &mut Context) -> Result<Vec<String>> {
    context.charge((text.len() as u64).saturating_add(1))?;
    let (whole_start, whole_end) = ascii_trim_bounds(text, 0, text.len());
    if whole_start == whole_end {
        return Ok(Vec::new());
    }
    let bytes = text.as_bytes();
    let mut names = Vec::new();
    let mut seen = BTreeSet::new();
    let mut raw_start = 0;
    loop {
        let mut raw_end = raw_start;
        while raw_end < bytes.len() && bytes[raw_end] != b',' {
            raw_end += 1;
        }
        context.charge(1)?;
        let (start, end) = ascii_trim_bounds(text, raw_start, raw_end);
        if start == end {
            return Err(Error::new(
                FaultKind::Syntax,
                Span::new(raw_end, raw_end),
                "expected a variable name in comma-separated list",
            ));
        }
        let Some(segment) = text.get(start..end) else {
            return Err(Error::new(
                FaultKind::Internal,
                None,
                "invalid UTF-8 boundary while parsing variable names",
            ));
        };
        if let Err(error) = crate::term::check_name(segment) {
            return Err(error.with_span_offset(start));
        }
        if !seen.insert(segment) {
            return Err(Error::new(
                FaultKind::Syntax,
                Span::new(start, end),
                "duplicate variable name in ring variable list",
            ));
        }
        names.push(String::from(segment));
        if raw_end == bytes.len() {
            break;
        }
        raw_start = raw_end + 1;
    }
    Ok(names)
}

/// Parses a monomial order keyword (`lex`, `grlex`, or `grevlex`) from `text`.
///
/// Charges `text.len() + 1` work units, ASCII-trims `text` while tracking exact
/// byte offsets, and rejects any other text with `Fault(Syntax)` and the
/// trimmed span into `text`.
pub(crate) fn parse_monomial_order(text: &str, context: &mut Context) -> Result<MonomialOrder> {
    context.charge((text.len() as u64).saturating_add(1))?;
    let (start, end) = ascii_trim_bounds(text, 0, text.len());
    let Some(trimmed) = text.get(start..end) else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "invalid UTF-8 boundary while trimming monomial order",
        ));
    };
    match trimmed {
        "lex" => Ok(MonomialOrder::Lex),
        "grlex" => Ok(MonomialOrder::GradedLex),
        "grevlex" => Ok(MonomialOrder::GradedReverseLex),
        _ => Err(Error::new(
            FaultKind::Syntax,
            Span::new(start, end),
            "unknown monomial order: expected lex, grlex or grevlex",
        )),
    }
}

/// `poly-ring`: constructs $\mathbb{Q}[x_1, \dots, x_n]$ from `variables` and
/// `monomial_order`; `input` and `variable` are ignored.
pub(super) fn poly_ring(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let ring = read_multivariate_ring(name, table, request, context)?;
    Ok(Settled::Value(Answer::MultivariateRing(ring)))
}

/// `mpoly`: expands `input` into a multivariate polynomial in the specified
/// ring over $\mathbb{Q}$; `variable` is ignored.
pub(super) fn mpoly(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let ring = read_multivariate_ring(name, table, request, context)?;
    let poly = read_and_expand_input(name, table, &ring, &request.input, context)?;
    Ok(Settled::Value(Answer::MultivariatePolynomial(
        MultivariatePolynomialAnswer::new(ring, poly),
    )))
}

/// `mdiv`: ordered multivariate polynomial division by repeatable `divisor`
/// operands in table order; `variable` is ignored.
pub(super) fn mdiv(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let ring = read_multivariate_ring(name, table, request, context)?;
    let dividend = read_and_expand_input(name, table, &ring, &request.input, context)?;
    let divisor_entries = role_entries(table, 2, "missing divisor role table")?;
    let mut divisors = Vec::with_capacity(divisor_entries.len());
    for &entry in divisor_entries {
        let term = operands::read_ring_term(table, &ring, entry.text, context);
        let term = operands::in_operand(term, name, entry.index)?;
        let poly = operands::in_operand(ring.expand(&term, context), name, entry.index)?;
        divisors.push(poly);
    }
    let division = operands::in_operand(
        algebra::multivariate_divide(&ring, &dividend, &divisors, context),
        name,
        0,
    )?;
    Ok(Settled::Value(Answer::MultivariateDivision(division)))
}

/// `mgcd`: monic multimodular greatest common divisor of `input` and `right`
/// over $\mathbb{Q}[x_1, \dots, x_n]$; `variable` is ignored.
pub(super) fn mgcd(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let ring = read_multivariate_ring(name, table, request, context)?;
    let left = read_and_expand_input(name, table, &ring, &request.input, context)?;
    let right_entry = required_entry(table, 2, "missing required right operand")?;
    let right_term = operands::read_ring_term(table, &ring, right_entry.text, context);
    let right_term = operands::in_operand(right_term, name, right_entry.index)?;
    let right = operands::in_operand(ring.expand(&right_term, context), name, right_entry.index)?;
    let gcd = operands::in_operand(
        algebra::multivariate_gcd(&ring, &left, &right, context),
        name,
        0,
    )?;
    Ok(Settled::Value(Answer::MultivariatePolynomial(
        MultivariatePolynomialAnswer::new(ring, gcd),
    )))
}

/// `mfactor`: complete multivariate polynomial factorization over
/// $\mathbb{Q}[x_1, \dots, x_n]$; `variable` is ignored.
pub(super) fn mfactor(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let ring = read_multivariate_ring(name, table, request, context)?;
    let poly = read_and_expand_input(name, table, &ring, &request.input, context)?;
    let fac = operands::in_operand(algebra::factor_multivariate(&ring, &poly, context), name, 0)?;
    Ok(Settled::Value(Answer::MultivariateFactorization(fac)))
}

/// `mp-at`: evaluates `input` at repeatable closed rational `value` operands
/// in ring variable order; `variable` is ignored.
pub(super) fn mp_at(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let ring = read_multivariate_ring(name, table, request, context)?;
    let poly = read_and_expand_input(name, table, &ring, &request.input, context)?;
    let value_entries = role_entries(table, 2, "missing value role table")?;
    let mut values = Vec::with_capacity(value_entries.len());
    for &entry in value_entries {
        let term = operands::read_entry(name, table, entry, context)?;
        values.push(extract_number(name, entry.index, &term)?);
    }
    let evaluated = operands::in_operand(ring.evaluate(&poly, &values, context), name, 0)?;
    let term = operands::in_operand(Term::number(evaluated, context), name, 0)?;
    Ok(Settled::Value(Answer::Term(term)))
}

/// `msubs`: simultaneously substitutes repeatable `binding` (`name = expr`)
/// operands into `input` in the specified ring; `variable` is ignored.
pub(super) fn msubs(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let ring = read_multivariate_ring(name, table, request, context)?;
    let poly = read_and_expand_input(name, table, &ring, &request.input, context)?;
    let binding_entries = role_entries(table, 2, "missing binding role table")?;
    let ring_vars: BTreeSet<&str> = ring.variables().iter().map(String::as_str).collect();
    let mut seen: BTreeSet<&str> = BTreeSet::new();
    let mut bindings = BTreeMap::new();
    for &entry in binding_entries {
        let (variable, value) =
            read_ring_binding(name, table, &ring, &ring_vars, entry, &mut seen, context)?;
        bindings.insert(variable, value);
    }
    let substituted = operands::in_operand(ring.substitute(&poly, &bindings, context), name, 0)?;
    Ok(Settled::Value(Answer::MultivariatePolynomial(
        MultivariatePolynomialAnswer::new(ring, substituted),
    )))
}

/// `mdiff`: partial derivative of `input` with respect to `request.variable`
/// in the specified multivariate ring.
pub(super) fn mdiff(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    // Step 5: validate and charge `request.variable` without building a univariate ring.
    if let Err(error) = crate::term::check_name(&request.variable) {
        return Err(variable_error(error).into());
    }
    context.charge((request.variable.len() as u64).saturating_add(1))?;
    let ring = read_multivariate_ring(name, table, request, context)?;
    check_ring_variable(&ring, &request.variable, context)?;
    let poly = read_and_expand_input(name, table, &ring, &request.input, context)?;
    let derivative =
        operands::in_operand(ring.derivative(&poly, &request.variable, context), name, 0)?;
    Ok(Settled::Value(Answer::MultivariatePolynomial(
        MultivariatePolynomialAnswer::new(ring, derivative),
    )))
}

/// Checks that `variable` belongs to `ring.variables()`, charging per variable
/// compared and returning unframed `Fault(UnknownSymbol)` if absent.
fn check_ring_variable(
    ring: &MultivariateRing<Rationals>,
    variable: &str,
    context: &mut Context,
) -> Result<()> {
    for ring_var in ring.variables() {
        let cmp_len = ring_var.len().min(variable.len()) as u64;
        context.charge(cmp_len.saturating_add(1))?;
        if ring_var == variable {
            return Ok(());
        }
    }
    Err(Error::new(
        FaultKind::UnknownSymbol,
        None,
        "variable does not belong to the multivariate ring",
    ))
}

/// Runs step 6 (`operands::start`), reads required roles `variables` (role 0)
/// and `monomial_order` (role 1), and constructs `MultivariateRing<Rationals>`.
fn read_multivariate_ring(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<MultivariateRing<Rationals>> {
    operands::start(name, table, request, context)?;
    let vars_entry = required_entry(table, 0, "missing required variables operand")?;
    let order_entry = required_entry(table, 1, "missing required monomial_order operand")?;
    let names = operands::in_operand(
        parse_names(vars_entry.text, context),
        name,
        vars_entry.index,
    )?;
    let order = operands::in_operand(
        parse_monomial_order(order_entry.text, context),
        name,
        order_entry.index,
    )?;
    let refs: Vec<&str> = names.iter().map(String::as_str).collect();
    operands::in_operand(
        MultivariateRing::new(Rationals, &refs, order, context),
        name,
        vars_entry.index,
    )
}

/// Parses `input` (operand 0) and expands it in `ring`.
fn read_and_expand_input(
    name: &'static str,
    table: &Table<'_>,
    ring: &MultivariateRing<Rationals>,
    input: &str,
    context: &mut Context,
) -> Reading<MultivariatePolynomial<Rationals>> {
    let term = operands::read_ring_term(table, ring, input, context);
    let term = operands::in_operand(term, name, 0)?;
    Ok(operands::in_operand(ring.expand(&term, context), name, 0)?)
}

/// Splits one `binding` operand (`name = expr`) as every binding is split, reads
/// the right-hand term in `ring`, with the span of an error shifted to the operand,
/// then checks ring membership and expands the term.
fn read_ring_binding<'a>(
    name: &'static str,
    table: &Table<'_>,
    ring: &MultivariateRing<Rationals>,
    ring_vars: &BTreeSet<&str>,
    entry: Entry<'a>,
    seen: &mut BTreeSet<&'a str>,
    context: &mut Context,
) -> Reading<(String, MultivariatePolynomial<Rationals>)> {
    let parsed = split_binding_entry(name, entry, seen, context)?;
    let rhs_term = operands::read_ring_term(table, ring, parsed.rhs_text, context)
        .map_err(|error| error.with_span_offset(parsed.rhs_offset));
    let rhs_term = operands::in_operand(rhs_term, name, entry.index)?;
    if !ring_vars.contains(parsed.name) {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::UnknownSymbol,
                None,
                "binding variable does not belong to the multivariate ring",
            )
            .into(),
            name,
            entry.index,
        ));
    }
    let rhs_poly = operands::in_operand(ring.expand(&rhs_term, context), name, entry.index)?;
    Ok((String::from(parsed.name), rhs_poly))
}

/// Returns the single required entry at `role_index`.
fn required_entry<'a>(
    table: &Table<'a>,
    role_index: usize,
    missing_message: &'static str,
) -> Result<Entry<'a>> {
    let entries = role_entries(table, role_index, missing_message)?;
    match entries.first() {
        Some(&entry) => Ok(entry),
        None => Err(Error::new(FaultKind::Internal, None, missing_message)),
    }
}

/// Returns all entries at `role_index`.
fn role_entries<'t, 'a>(
    table: &'t Table<'a>,
    role_index: usize,
    missing_message: &'static str,
) -> Result<&'t [Entry<'a>]> {
    match table.roles.get(role_index) {
        Some(entries) => Ok(entries.as_slice()),
        None => Err(Error::new(FaultKind::Internal, None, missing_message)),
    }
}
