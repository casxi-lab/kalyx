//! Command-entry helpers and handlers for the eight multivariate polynomial
//! operations (`poly-ring`, `mpoly`, `mdiv`, `mgcd`, `mfactor`, `mp-at`,
//! `msubs`, and `mdiff`).

use std::collections::{BTreeMap, BTreeSet};

use crate::algebra;
use crate::coefficient::Rationals;
use crate::multivariate::{MonomialOrder, MultivariatePolynomial, MultivariateRing};
use crate::term::Term;
use crate::{Context, Error, FaultKind, Result, Settled, Span};

use super::dispatch::{extract_number, variable_error};
use super::operands::{self, Entry, Table};
use super::{Answer, MultivariatePolynomialAnswer, Request};

/// Parses a comma-separated list of distinct, non-reserved ring variable
/// identifiers from `text`.
///
/// Charges `text.len() + 1` work units first and one unit per comma-separated
/// segment. Empty or ASCII-whitespace-only text returns an empty vector
/// (representing $\mathbb{Q}[]$). Empty segments, invalid identifiers, reserved
/// names (`pi`, `i`, `undefined`), and duplicates fail with `Fault(Syntax)`
/// and the exact byte span into `text`.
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
        if !is_valid_identifier(segment) {
            return Err(Error::new(
                FaultKind::Syntax,
                Span::new(start, end),
                "invalid variable name: expected a letter or `_` followed by letters, digits and `_`",
            ));
        }
        if is_reserved_name(segment) {
            return Err(Error::new(
                FaultKind::Syntax,
                Span::new(start, end),
                "reserved name cannot be used as a ring variable",
            ));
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
) -> Result<Settled<Answer>> {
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
) -> Result<Settled<Answer>> {
    let ring = read_multivariate_ring(name, table, request, context)?;
    let poly = read_and_expand_input(name, &ring, &request.input, context)?;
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
) -> Result<Settled<Answer>> {
    let ring = read_multivariate_ring(name, table, request, context)?;
    let dividend = read_and_expand_input(name, &ring, &request.input, context)?;
    let divisor_entries = role_entries(table, 2, "missing divisor role table")?;
    let mut divisors = Vec::with_capacity(divisor_entries.len());
    for &entry in divisor_entries {
        let term =
            operands::in_operand(crate::syntax::parse(entry.text, context), name, entry.index)?;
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
) -> Result<Settled<Answer>> {
    let ring = read_multivariate_ring(name, table, request, context)?;
    let left = read_and_expand_input(name, &ring, &request.input, context)?;
    let right_entry = required_entry(table, 2, "missing required right operand")?;
    let right_term = operands::in_operand(
        crate::syntax::parse(right_entry.text, context),
        name,
        right_entry.index,
    )?;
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
) -> Result<Settled<Answer>> {
    let ring = read_multivariate_ring(name, table, request, context)?;
    let poly = read_and_expand_input(name, &ring, &request.input, context)?;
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
) -> Result<Settled<Answer>> {
    let ring = read_multivariate_ring(name, table, request, context)?;
    let poly = read_and_expand_input(name, &ring, &request.input, context)?;
    let value_entries = role_entries(table, 2, "missing value role table")?;
    let mut values = Vec::with_capacity(value_entries.len());
    for &entry in value_entries {
        let term =
            operands::in_operand(crate::syntax::parse(entry.text, context), name, entry.index)?;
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
) -> Result<Settled<Answer>> {
    let ring = read_multivariate_ring(name, table, request, context)?;
    let poly = read_and_expand_input(name, &ring, &request.input, context)?;
    let binding_entries = role_entries(table, 2, "missing binding role table")?;
    let mut bindings = BTreeMap::new();
    for &entry in binding_entries {
        parse_and_insert_binding(name, &ring, entry, &mut bindings, context)?;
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
) -> Result<Settled<Answer>> {
    // Step 5: validate `request.variable` without building a univariate ring.
    if let Err(error) = crate::term::check_name(&request.variable) {
        return Err(variable_error(error));
    }
    let ring = read_multivariate_ring(name, table, request, context)?;
    let poly = read_and_expand_input(name, &ring, &request.input, context)?;
    let derivative =
        operands::in_operand(ring.derivative(&poly, &request.variable, context), name, 0)?;
    Ok(Settled::Value(Answer::MultivariatePolynomial(
        MultivariatePolynomialAnswer::new(ring, derivative),
    )))
}

/// Runs step 6 (`check_input_bytes`), reads required roles `variables` (role 0)
/// and `monomial_order` (role 1), and constructs `MultivariateRing<Rationals>`.
fn read_multivariate_ring(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<MultivariateRing<Rationals>> {
    operands::check_input_bytes(request, context)?;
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
    ring: &MultivariateRing<Rationals>,
    input: &str,
    context: &mut Context,
) -> Result<MultivariatePolynomial<Rationals>> {
    let term = operands::in_operand(crate::syntax::parse(input, context), name, 0)?;
    operands::in_operand(ring.expand(&term, context), name, 0)
}

/// Parses one `binding` operand (`name = expr`), checking form, identifier
/// validity, reserved names, non-empty RHS, duplicates, RHS parsing with
/// shifted spans, ring membership, and expansion into `ring`.
fn parse_and_insert_binding(
    name: &'static str,
    ring: &MultivariateRing<Rationals>,
    entry: Entry<'_>,
    bindings: &mut BTreeMap<String, MultivariatePolynomial<Rationals>>,
    context: &mut Context,
) -> Result<()> {
    operands::in_operand(
        context.charge((entry.text.len() as u64).saturating_add(1)),
        name,
        entry.index,
    )?;
    let bytes = entry.text.as_bytes();
    let Some(eq_pos) = bytes.iter().position(|&b| b == b'=') else {
        let (start, end) = ascii_trim_bounds(entry.text, 0, bytes.len());
        return Err(operands::at_operand(
            Error::new(
                FaultKind::InvalidBinding,
                Span::new(start, end),
                "binding must have the form `name = expression`",
            ),
            name,
            entry.index,
        ));
    };
    if eq_pos > 0 && matches!(bytes[eq_pos - 1], b'!' | b'<' | b'>') {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::InvalidBinding,
                Span::new(eq_pos - 1, eq_pos + 1),
                "binding must use `=`, not a comparison operator",
            ),
            name,
            entry.index,
        ));
    }
    if eq_pos + 1 < bytes.len() && bytes[eq_pos + 1] == b'=' {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::InvalidBinding,
                Span::new(eq_pos, eq_pos + 2),
                "binding must use `=`, not `==`",
            ),
            name,
            entry.index,
        ));
    }
    let (lhs_start, lhs_end) = ascii_trim_bounds(entry.text, 0, eq_pos);
    if lhs_start == lhs_end {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::InvalidBinding,
                Span::new(lhs_start, lhs_end),
                "binding is missing a variable name before `=`",
            ),
            name,
            entry.index,
        ));
    }
    let Some(lhs) = entry.text.get(lhs_start..lhs_end) else {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::Internal,
                None,
                "invalid UTF-8 boundary while parsing binding variable",
            ),
            name,
            entry.index,
        ));
    };
    if !is_valid_identifier(lhs) {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::InvalidBinding,
                Span::new(lhs_start, lhs_end),
                "binding name must be a valid identifier",
            ),
            name,
            entry.index,
        ));
    }
    if is_reserved_name(lhs) {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::InvalidBinding,
                Span::new(lhs_start, lhs_end),
                "reserved name cannot be bound in a substitution",
            ),
            name,
            entry.index,
        ));
    }
    let (rhs_start, rhs_end) = ascii_trim_bounds(entry.text, eq_pos + 1, bytes.len());
    if rhs_start == rhs_end {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::InvalidBinding,
                Span::new(rhs_start, rhs_end),
                "binding is missing a right-hand expression after `=`",
            ),
            name,
            entry.index,
        ));
    }
    let Some(rhs_text) = entry.text.get(rhs_start..rhs_end) else {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::Internal,
                None,
                "invalid UTF-8 boundary while parsing binding expression",
            ),
            name,
            entry.index,
        ));
    };
    if bindings.contains_key(lhs) {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::InvalidBinding,
                Span::new(lhs_start, lhs_end),
                "duplicate binding for the same variable",
            ),
            name,
            entry.index,
        ));
    }
    let rhs_term = match crate::syntax::parse(rhs_text, context) {
        Ok(term) => term,
        Err(error) => {
            return Err(operands::at_operand(
                error.with_span_offset(rhs_start),
                name,
                entry.index,
            ));
        }
    };
    if !ring.variables().iter().any(|var| var == lhs) {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::UnknownSymbol,
                None,
                "binding variable does not belong to the multivariate ring",
            ),
            name,
            entry.index,
        ));
    }
    let rhs_poly = operands::in_operand(ring.expand(&rhs_term, context), name, entry.index)?;
    bindings.insert(String::from(lhs), rhs_poly);
    Ok(())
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

/// Trims leading and trailing ASCII whitespace within `range_start..range_end`
/// of `text`, returning `(range_end, range_end)` when the slice holds only
/// ASCII whitespace.
fn ascii_trim_bounds(text: &str, range_start: usize, range_end: usize) -> (usize, usize) {
    let bytes = text.as_bytes();
    let mut start = range_start;
    while start < range_end && bytes[start].is_ascii_whitespace() {
        start += 1;
    }
    if start == range_end {
        return (range_end, range_end);
    }
    let mut end = range_end;
    while end > start && bytes[end - 1].is_ascii_whitespace() {
        end -= 1;
    }
    (start, end)
}

/// Whether `text` matches `[A-Za-z_][A-Za-z0-9_]*`.
fn is_valid_identifier(text: &str) -> bool {
    let bytes = text.as_bytes();
    let Some(&first) = bytes.first() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == b'_') {
        return false;
    }
    bytes[1..]
        .iter()
        .all(|&b| b.is_ascii_alphanumeric() || b == b'_')
}

/// Whether `text` is one of the reserved names `pi`, `i`, or `undefined`.
fn is_reserved_name(text: &str) -> bool {
    matches!(text, "pi" | "i" | "undefined")
}
