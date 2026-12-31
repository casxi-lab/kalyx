//! The iterator operations of the command entry: `iter-range`, `iter-counter`,
//! `iter-repeat`, `iter-list`, `iter-zip`, `iter-product`, `iter-permutations`,
//! `iter-combinations`, `iter-collect` and `iter-step`.
//!
//! Every operand is read through `super::operands`, which handles session
//! bindings, literal reading and bare unbound symbol rejection before step 8.

use crate::context::StorageCost;
use crate::number::Integer;
use crate::term::Term;
use crate::value::{IteratorAdvance, IteratorStep, IteratorValue, Record, Text, Value};
use crate::{Context, Error, FaultKind, Result, Settled};

use super::operands::{self, Entry, Table};
use super::{Answer, Request};

/// `iter-range`: lazy sequence of integers from `input` to `end` in steps of
/// optional `step` (default `1`), returned as [`Answer::Iterator`].
pub(super) fn iter_range(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let end_entry = required_entry(table, 0)?;
    let step_entry = optional_entry(table, 1);
    let start_value = operands::read_literal_input(name, table, &request.input, true, context)?;
    let end_value = operands::read_literal_entry(name, table, end_entry, true, context)?;
    let step_value = match step_entry {
        Some(entry) => Some((
            entry.index,
            operands::read_literal_entry(name, table, entry, true, context)?,
        )),
        None => None,
    };
    let start = operands::in_operand(exact_integer(&start_value, context), name, 0)?;
    let end = operands::in_operand(exact_integer(&end_value, context), name, end_entry.index)?;
    let step = match step_value {
        Some((index, ref value)) => {
            let step = operands::in_operand(exact_integer(value, context), name, index)?;
            if step.is_zero() {
                return Err(operands::at_operand(
                    Error::new(
                        FaultKind::InvalidInterval,
                        None,
                        "the step of an iteration is zero",
                    ),
                    name,
                    index,
                ));
            }
            step
        }
        None => Integer::from(1_u64),
    };
    let iterator = operands::in_operand(IteratorValue::range(start, end, step, context), name, 0)?;
    let value = operands::in_operand(Value::from_iterator(iterator, context), name, 0)?;
    Ok(Settled::Value(Answer::Iterator(value)))
}

/// `iter-counter`: unbounded lazy sequence of integers from `input` in steps of
/// optional `step` (default `1`), returned as [`Answer::Iterator`].
pub(super) fn iter_counter(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let step_entry = optional_entry(table, 0);
    let start_value = operands::read_literal_input(name, table, &request.input, true, context)?;
    let step_value = match step_entry {
        Some(entry) => Some((
            entry.index,
            operands::read_literal_entry(name, table, entry, true, context)?,
        )),
        None => None,
    };
    let start = operands::in_operand(exact_integer(&start_value, context), name, 0)?;
    let step = match step_value {
        Some((index, ref value)) => {
            let step = operands::in_operand(exact_integer(value, context), name, index)?;
            if step.is_zero() {
                return Err(operands::at_operand(
                    Error::new(
                        FaultKind::InvalidInterval,
                        None,
                        "the step of an iteration is zero",
                    ),
                    name,
                    index,
                ));
            }
            step
        }
        None => Integer::from(1_u64),
    };
    let iterator = operands::in_operand(IteratorValue::counter(start, step, context), name, 0)?;
    let value = operands::in_operand(Value::from_iterator(iterator, context), name, 0)?;
    Ok(Settled::Value(Answer::Iterator(value)))
}

/// `iter-repeat`: unbounded lazy sequence repeating `input` (of any kind,
/// keeping an unbound bare symbol as a symbol term), returned as
/// [`Answer::Iterator`].
pub(super) fn iter_repeat(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let value = operands::read_literal_input(name, table, &request.input, false, context)?;
    let iterator = operands::in_operand(IteratorValue::repeat(&value, context), name, 0)?;
    let wrapped = operands::in_operand(Value::from_iterator(iterator, context), name, 0)?;
    Ok(Settled::Value(Answer::Iterator(wrapped)))
}

/// `iter-list`: lazy sequence of the elements of a list, returned as
/// [`Answer::Iterator`].
pub(super) fn iter_list(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let value = operands::read_literal_input(name, table, &request.input, true, context)?;
    let iterator = operands::in_operand(IteratorValue::list(&value, context), name, 0)?;
    let wrapped = operands::in_operand(Value::from_iterator(iterator, context), name, 0)?;
    Ok(Settled::Value(Answer::Iterator(wrapped)))
}

/// `iter-zip`: lazy sequence of pairs from two iterators (`input` and
/// required `right`), returned as [`Answer::Iterator`].
pub(super) fn iter_zip(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let right_entry = required_entry(table, 0)?;
    let left_value = operands::read_literal_input(name, table, &request.input, true, context)?;
    let right_value = operands::read_literal_entry(name, table, right_entry, true, context)?;
    let left = operands::in_operand(iterator_of(&left_value), name, 0)?;
    let right = operands::in_operand(iterator_of(&right_value), name, right_entry.index)?;
    let iterator = operands::in_operand(left.zip(right, context), name, 0)?;
    let value = operands::in_operand(Value::from_iterator(iterator, context), name, 0)?;
    Ok(Settled::Value(Answer::Iterator(value)))
}

/// `iter-product`: lazy Cartesian product of zero or more `source` lists,
/// returned as [`Answer::Iterator`]. Reads every `source` entry before any
/// kind check.
pub(super) fn iter_product(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let entries = repeatable_entries(table, 0);
    let mut sources = Vec::with_capacity(entries.len());
    for &entry in entries {
        let value = operands::read_literal_entry(name, table, entry, true, context)?;
        sources.push((entry.index, value));
    }
    for &(index, ref value) in &sources {
        if value.as_list().is_none() {
            return Err(operands::at_operand(
                Error::new(
                    FaultKind::Unsupported,
                    None,
                    "an iteration goes through lists only",
                ),
                name,
                index,
            ));
        }
    }
    let values: Vec<Value> = sources.into_iter().map(|(_, value)| value).collect();
    let iterator = operands::in_operand(IteratorValue::product(&values, context), name, 0)?;
    let value = operands::in_operand(Value::from_iterator(iterator, context), name, 0)?;
    Ok(Settled::Value(Answer::Iterator(value)))
}

/// `iter-permutations`: lazy sequence of ordered `count`-element positional
/// choices from a list, returned as [`Answer::Iterator`].
pub(super) fn iter_permutations(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let count_entry = required_entry(table, 0)?;
    let source = operands::read_literal_input(name, table, &request.input, true, context)?;
    let count_value = operands::read_literal_entry(name, table, count_entry, true, context)?;
    if source.as_list().is_none() {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::Unsupported,
                None,
                "an iteration goes through lists only",
            ),
            name,
            0,
        ));
    }
    let count = operands::in_operand(
        enumeration_count(&count_value, context),
        name,
        count_entry.index,
    )?;
    let iterator = operands::in_operand(
        IteratorValue::permutations(&source, count, context),
        name,
        0,
    )?;
    let value = operands::in_operand(Value::from_iterator(iterator, context), name, 0)?;
    Ok(Settled::Value(Answer::Iterator(value)))
}

/// `iter-combinations`: lazy sequence of increasing `count`-element positional
/// choices from a list, returned as [`Answer::Iterator`].
pub(super) fn iter_combinations(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let count_entry = required_entry(table, 0)?;
    let source = operands::read_literal_input(name, table, &request.input, true, context)?;
    let count_value = operands::read_literal_entry(name, table, count_entry, true, context)?;
    if source.as_list().is_none() {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::Unsupported,
                None,
                "an iteration goes through lists only",
            ),
            name,
            0,
        ));
    }
    let count = operands::in_operand(
        enumeration_count(&count_value, context),
        name,
        count_entry.index,
    )?;
    let iterator = operands::in_operand(
        IteratorValue::combinations(&source, count, context),
        name,
        0,
    )?;
    let value = operands::in_operand(Value::from_iterator(iterator, context), name, 0)?;
    Ok(Settled::Value(Answer::Iterator(value)))
}

/// `iter-collect`: list of all elements of a finite iterator, returned as
/// [`Answer::List`].
pub(super) fn iter_collect(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let source = operands::read_literal_input(name, table, &request.input, true, context)?;
    let iterator = operands::in_operand(iterator_of(&source), name, 0)?;
    match operands::in_operand(iterator.materialize(context), name, 0)? {
        Settled::Value(list) => Ok(Settled::Value(Answer::List(list))),
        Settled::State(state) => Ok(Settled::State(state)),
    }
}

/// `iter-step`: advances an iterator by one step and returns a record with
/// `next`, `status` (`"done"`, `"skip"`, or `"yield"`) and optional `value`
/// as [`Answer::Record`].
pub(super) fn iter_step(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let source = operands::read_literal_input(name, table, &request.input, true, context)?;
    let iterator = operands::in_operand(iterator_of(&source), name, 0)?;
    match operands::in_operand(iterator.step(context), name, 0)? {
        Settled::Value(advance) => {
            let record = operands::in_operand(step_record(advance, context), name, 0)?;
            Ok(Settled::Value(Answer::Record(record)))
        }
        Settled::State(state) => Ok(Settled::State(state)),
    }
}

/// Extracts an exact signed [`Integer`] from `value`, charging its bytes plus
/// one unit before cloning.
fn exact_integer(value: &Value, context: &mut Context) -> Result<Integer> {
    let Some(number) = value.as_term().and_then(Term::as_number) else {
        return Err(Error::new(
            FaultKind::Unsupported,
            None,
            "iterator bound or step must be an integer",
        ));
    };
    if !number.is_integer() {
        return Err(Error::new(
            FaultKind::Unsupported,
            None,
            "iterator bound or step must be an integer",
        ));
    }
    let integer = number.numerator();
    context.charge(integer.storage().bytes.saturating_add(1))?;
    Ok(integer.clone())
}

/// Extracts a non-negative integer count for `iter-permutations` and
/// `iter-combinations`. Any non-negative integer at least $2^{64}$ maps to
/// `usize::MAX`, which exceeds every in-memory list length and yields an empty
/// iterator without overflow.
fn enumeration_count(value: &Value, context: &mut Context) -> Result<usize> {
    let Some(number) = value.as_term().and_then(Term::as_number) else {
        return Err(Error::new(
            FaultKind::Unsupported,
            None,
            "enumeration count must be a non-negative integer",
        ));
    };
    if !number.is_integer() || number.is_negative() {
        return Err(Error::new(
            FaultKind::Unsupported,
            None,
            "enumeration count must be a non-negative integer",
        ));
    }
    context.charge(1)?;
    Ok(number
        .numerator()
        .magnitude_u64()
        .and_then(|raw| usize::try_from(raw).ok())
        .unwrap_or(usize::MAX))
}

/// Extracts the [`IteratorValue`] from `value`, failing with
/// `Fault(Unsupported)` for any other kind.
fn iterator_of(value: &Value) -> Result<&IteratorValue> {
    value
        .as_iterator()
        .ok_or_else(|| Error::new(FaultKind::Unsupported, None, "expected an iterator"))
}

/// Builds the step record of `advance` with canonical UTF-8 ascending keys:
/// `next`, `status`, and (on [`IteratorStep::Yield`]) `value`.
fn step_record(advance: IteratorAdvance, context: &mut Context) -> Result<Value> {
    let (next, outcome) = (advance.next, advance.outcome);
    let (status, yielded) = match outcome {
        IteratorStep::Done => ("done", None),
        IteratorStep::Skip => ("skip", None),
        IteratorStep::Yield(value) => ("yield", Some(value)),
    };
    let next_value = Value::from_iterator(next, context)?;
    let status_text = Text::new(status, context)?;
    let status_value = Value::from_text(status_text, context)?;
    let mut entries = Vec::with_capacity(if yielded.is_some() { 3 } else { 2 });
    entries.push((String::from("next"), next_value));
    entries.push((String::from("status"), status_value));
    if let Some(value) = yielded {
        entries.push((String::from("value"), value));
    }
    let record = Record::from_entries(&entries, context)?;
    Value::from_record(record, context)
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

/// Returns the single entry of an optional role when present.
fn optional_entry<'a>(table: &Table<'a>, role: usize) -> Option<Entry<'a>> {
    table
        .roles
        .get(role)
        .and_then(|entries| entries.first())
        .copied()
}

/// Returns all entries of a repeatable role in table order.
fn repeatable_entries<'a>(table: &'a Table<'a>, role: usize) -> &'a [Entry<'a>] {
    table.roles.get(role).map_or(&[], Vec::as_slice)
}
