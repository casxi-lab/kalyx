//! Shared binding-operand parser for `msubs`, `subs`, `f-subs`, and `approx`.
//!
//! Each `binding` operand has the form `name = expression`:
//! - Structural errors (missing `=`, comparison operators `!=`/`<=`/`>=`/`==`,
//!   empty name, invalid identifier, reserved name `pi`/`i`/`undefined`, empty
//!   right-hand side, or duplicate binding name) fail with
//!   `Fault(InvalidBinding)` carrying the operand's cause frame and exact span.
//! - Non-empty right-hand expressions are parsed with the caller's value parser
//!   (`operands::read_term` for `subs`, `operands::read_ring_term` for `msubs`,
//!   `operands::read_function` for `f-subs`, `operands::FunctionText` for
//!   `approx`), in which the names that the session of the request binds stand for
//!   their values; the name before `=` is never such a name. They keep
//!   the value's own `ErrorKind` (such as `DivisionByZero` for
//!   `x = 1/0` or `Syntax` for `x = 1+`) with its span shifted to the operand
//!   text and wrapped in the operand's cause frame.
//! - For `approx`, the text after `=` may also be a ball literal, such as
//!   `[1, 2]`, which `src/command/numerical.rs` reads.

use std::collections::BTreeSet;

use crate::functions::FunctionValue;
use crate::term::Term;
use crate::{Context, Error, FaultKind, Result, Span};

use super::operands::{self, Entry, Reading, Table};

/// A validated `name = rhs` split of one `binding` operand entry.
pub(super) struct ParsedBinding<'a> {
    /// Trimmed, validated, unique binding variable name.
    pub(super) name: &'a str,
    /// Trimmed non-empty right-hand expression text.
    pub(super) rhs_text: &'a str,
    /// Byte offset of `rhs_text` within `entry.text`.
    pub(super) rhs_offset: usize,
}

/// Trims leading and trailing ASCII whitespace within `range_start..range_end`
/// of `text`, returning `(range_end, range_end)` when the slice holds only
/// ASCII whitespace.
pub(super) fn ascii_trim_bounds(
    text: &str,
    range_start: usize,
    range_end: usize,
) -> (usize, usize) {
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

/// Validates and splits one `binding` operand (`name = expression`), charging
/// `entry.text.len() + 1` work units and recording `name` in `seen`.
pub(super) fn split_binding_entry<'a>(
    op_name: &'static str,
    entry: Entry<'a>,
    seen: &mut BTreeSet<&'a str>,
    context: &mut Context,
) -> Result<ParsedBinding<'a>> {
    operands::in_operand(
        context.charge((entry.text.len() as u64).saturating_add(1)),
        op_name,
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
            op_name,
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
            op_name,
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
            op_name,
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
            op_name,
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
            op_name,
            entry.index,
        ));
    };
    if crate::term::check_name(lhs).is_err() {
        let message = if crate::term::is_reserved(lhs.as_bytes()) {
            "reserved name cannot be bound in a substitution"
        } else {
            "binding name must be a valid identifier"
        };
        return Err(operands::at_operand(
            Error::new(
                FaultKind::InvalidBinding,
                Span::new(lhs_start, lhs_end),
                message,
            ),
            op_name,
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
            op_name,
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
            op_name,
            entry.index,
        ));
    };
    if !seen.insert(lhs) {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::InvalidBinding,
                Span::new(lhs_start, lhs_end),
                "duplicate binding for the same variable",
            ),
            op_name,
            entry.index,
        ));
    }
    Ok(ParsedBinding {
        name: lhs,
        rhs_text,
        rhs_offset: rhs_start,
    })
}

/// Parses one `binding` operand (`name = expression`) into a `(name, Term)`
/// pair using `operands::read_term` for the right-hand value, preserving the value's
/// own `ErrorKind` with a shifted span and operand cause frame on failure.
pub(super) fn parse_term_binding<'a>(
    op_name: &'static str,
    table: &Table<'_>,
    entry: Entry<'a>,
    seen: &mut BTreeSet<&'a str>,
    context: &mut Context,
) -> Reading<(String, Term)> {
    let parsed = split_binding_entry(op_name, entry, seen, context)?;
    let rhs_term = match operands::read_term(&table.outside(), parsed.rhs_text, context) {
        Ok(term) => term,
        Err(error) => {
            return Err(operands::at_operand(
                error.with_span_offset(parsed.rhs_offset),
                op_name,
                entry.index,
            ));
        }
    };
    Ok((String::from(parsed.name), rhs_term))
}

/// Parses one `binding` operand (`name = expression`) into a
/// `(name, FunctionValue)` pair using `operands::read_function`, under an empty
/// assumption scope without a call, preserving the value's own `ErrorKind` with a shifted
/// span and operand cause frame on failure.
pub(super) fn parse_function_binding<'a>(
    op_name: &'static str,
    table: &Table<'_>,
    entry: Entry<'a>,
    seen: &mut BTreeSet<&'a str>,
    context: &mut Context,
) -> Reading<(String, FunctionValue)> {
    let parsed = split_binding_entry(op_name, entry, seen, context)?;
    let rhs_value = match operands::read_function(table, parsed.rhs_text, context) {
        Ok(value) => value,
        Err(error) => {
            return Err(operands::at_operand(
                error.with_span_offset(parsed.rhs_offset),
                op_name,
                entry.index,
            ));
        }
    };
    Ok((String::from(parsed.name), rhs_value))
}
