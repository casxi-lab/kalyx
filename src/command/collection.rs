//! The collection and literal operations of the command entry: `col-len`,
//! `col-elem`, `col-slice`, `col-concat`, `col-equal`, `col-field`,
//! `col-lookup`, `col-contains` and `literal`.
//!
//! Every operand is read through `super::operands`, which handles session
//! bindings, literal reading and bare unbound symbol rejection before step 8.

use crate::context::StorageCost;
use crate::number::{Integer, Rational};
use crate::term::Term;
use crate::value::{MapKey, Value, truth_from_bool};
use crate::{Context, Error, FaultKind, Result, Settled};

use super::operands::{self, Entry, Table};
use super::values::answer_of;
use super::{Answer, Request};

/// `col-len`: number of characters of a string, elements of a list or tuple,
/// or entries of a record or map, returned as [`Answer::Term`].
pub(super) fn col_len(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let value = operands::read_literal_input(name, table, &request.input, true, context)?;
    let length = operands::in_operand(value.length(context), name, 0)?;
    // `usize` is 64 bits wide on every target of the library.
    let count = Rational::from(Integer::from(length as u64));
    let term = operands::in_operand(Term::number(count, context), name, 0)?;
    Ok(Settled::Value(Answer::Term(term)))
}

/// `col-elem`: element of a string, list or tuple at the required zero-based
/// `position`.
pub(super) fn col_elem(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let pos_entry = required_entry(table, 0)?;
    let target = operands::read_literal_input(name, table, &request.input, true, context)?;
    let pos_value = operands::read_literal_entry(name, table, pos_entry, true, context)?;
    if !is_sequence(&target) {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::Unsupported,
                None,
                "element access: the value is not a string, a list or a tuple",
            ),
            name,
            0,
        ));
    }
    let position = operands::in_operand(non_negative_usize(&pos_value), name, pos_entry.index)?;
    let elem = operands::in_operand(target.element(position, context), name, 0)?;
    let answer = operands::in_operand(answer_of(elem, context), name, 0)?;
    Ok(Settled::Value(answer))
}

/// `col-slice`: half-open slice `[start, end)` of a string, list or tuple.
pub(super) fn col_slice(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let start_entry = required_entry(table, 0)?;
    let end_entry = required_entry(table, 1)?;
    let target = operands::read_literal_input(name, table, &request.input, true, context)?;
    let start_value = operands::read_literal_entry(name, table, start_entry, true, context)?;
    let end_value = operands::read_literal_entry(name, table, end_entry, true, context)?;
    if !is_sequence(&target) {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::Unsupported,
                None,
                "slice: the value is not a string, a list or a tuple",
            ),
            name,
            0,
        ));
    }
    let start = operands::in_operand(non_negative_usize(&start_value), name, start_entry.index)?;
    let end = operands::in_operand(non_negative_usize(&end_value), name, end_entry.index)?;
    let sliced = operands::in_operand(target.slice(start, end, context), name, 0)?;
    let answer = operands::in_operand(answer_of(sliced, context), name, 0)?;
    Ok(Settled::Value(answer))
}

/// `col-concat`: concatenation of two strings, two lists or two tuples.
pub(super) fn col_concat(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let right_entry = required_entry(table, 0)?;
    let left = operands::read_literal_input(name, table, &request.input, true, context)?;
    let right = operands::read_literal_entry(name, table, right_entry, true, context)?;
    let joined = operands::in_operand(left.concatenate(&right, context), name, 0)?;
    let answer = operands::in_operand(answer_of(joined, context), name, 0)?;
    Ok(Settled::Value(answer))
}

/// `col-equal`: three-valued structural equality of two values of any kinds.
pub(super) fn col_equal(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let right_entry = required_entry(table, 0)?;
    let left = operands::read_literal_input(name, table, &request.input, false, context)?;
    let right = operands::read_literal_entry(name, table, right_entry, false, context)?;
    let truth = operands::in_operand(left.equal(&right, context), name, 0)?;
    Ok(Settled::Value(Answer::Truth(truth)))
}

/// `col-field`: value of the named `field` of a record.
pub(super) fn col_field(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let field_entry = required_entry(table, 0)?;
    let target = operands::read_literal_input(name, table, &request.input, true, context)?;
    let field_name = operands::read_identifier_entry(name, field_entry, context)?;
    let found = operands::in_operand(target.field(field_name, context), name, 0)?;
    let answer = operands::in_operand(answer_of(found, context), name, 0)?;
    Ok(Settled::Value(answer))
}

/// `col-lookup`: value associated with `key` in a map.
pub(super) fn col_lookup(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let key_entry = required_entry(table, 0)?;
    let target = operands::read_literal_input(name, table, &request.input, true, context)?;
    let key_value = operands::read_literal_entry(name, table, key_entry, true, context)?;
    if target.as_map().is_none() {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::Unsupported,
                None,
                "lookup: the value is not a map",
            ),
            name,
            0,
        ));
    }
    let key = operands::in_operand(map_key_of(&key_value, context), name, key_entry.index)?;
    let found = operands::in_operand(target.lookup(&key, context), name, 0)?;
    let answer = operands::in_operand(answer_of(found, context), name, 0)?;
    Ok(Settled::Value(answer))
}

/// `col-contains`: whether a map holds an entry for `key`.
pub(super) fn col_contains(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let key_entry = required_entry(table, 0)?;
    let target = operands::read_literal_input(name, table, &request.input, true, context)?;
    let key_value = operands::read_literal_entry(name, table, key_entry, true, context)?;
    if target.as_map().is_none() {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::Unsupported,
                None,
                "membership: the value is not a map",
            ),
            name,
            0,
        ));
    }
    let key = operands::in_operand(map_key_of(&key_value, context), name, key_entry.index)?;
    let found = operands::in_operand(target.contains_key(&key, context), name, 0)?;
    Ok(Settled::Value(Answer::Truth(truth_from_bool(found))))
}

/// `literal`: value of a literal, collection, string, truth or expression.
pub(super) fn literal(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let value = operands::read_literal_input(name, table, &request.input, false, context)?;
    let answer = operands::in_operand(answer_of(value, context), name, 0)?;
    Ok(Settled::Value(answer))
}

/// Whether `value` is a sequence (a string, a list or a tuple).
fn is_sequence(value: &Value) -> bool {
    value.as_text().is_some() || value.as_list().is_some() || value.as_tuple().is_some()
}

/// Converts a non-negative integer `value` to a `usize` without truncation.
fn non_negative_usize(value: &Value) -> Result<usize> {
    let Some(number) = value.as_term().and_then(Term::as_number) else {
        return Err(Error::new(
            FaultKind::Unsupported,
            None,
            "position must be a non-negative integer",
        ));
    };
    if !number.is_integer() || number.is_negative() {
        return Err(Error::new(
            FaultKind::Unsupported,
            None,
            "position must be a non-negative integer",
        ));
    }
    let Some(raw) = number.numerator().magnitude_u64() else {
        return Err(Error::new(
            FaultKind::Unsupported,
            None,
            "position is out of range",
        ));
    };
    usize::try_from(raw)
        .map_err(|_| Error::new(FaultKind::Unsupported, None, "position is out of range"))
}

/// Converts a definite truth value, integer or string into a [`MapKey`],
/// charging the key bytes before copying.
fn map_key_of(value: &Value, context: &mut Context) -> Result<MapKey> {
    if let Some(truth) = value.as_truth() {
        return MapKey::from_truth(truth);
    }
    if let Some(text) = value.as_text() {
        // `usize` is 64 bits wide on every target of the library.
        context.charge((text.as_str().len() as u64).saturating_add(1))?;
        return Ok(MapKey::Text(text.as_str().to_owned()));
    }
    if let Some(number) = value.as_term().and_then(Term::as_number)
        && number.is_integer()
    {
        let integer = number.numerator();
        context.charge(integer.storage().bytes.saturating_add(1))?;
        return Ok(MapKey::Integer(integer.clone()));
    }
    Err(Error::new(
        FaultKind::Unsupported,
        None,
        "map key must be a definite truth value, an integer or a string",
    ))
}

/// Returns the single entry of a required role after table validation.
fn required_entry<'a>(table: &Table<'a>, role: usize) -> Result<Entry<'a>> {
    table
        .roles
        .get(role)
        .and_then(|entries| entries.first())
        .copied()
        .ok_or_else(|| {
            Error::new(
                FaultKind::Internal,
                None,
                "required operand role missing after table validation",
            )
        })
}
