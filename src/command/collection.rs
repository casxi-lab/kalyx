//! The collection and literal operations of the command entry: `col-len`,
//! `col-elem`, `col-slice`, `col-concat`, `col-equal`, `col-field`,
//! `col-lookup`, `col-contains` and `literal`.
//!
//! Each operation reads all its operands as values, by
//! [`on_given`](super::operands::given::on_given), and computes its answer from
//! these alone in the function below it, which does not depend on how they were
//! given.

use crate::context::StorageCost;
use crate::number::{Integer, Rational};
use crate::term::Term;
use crate::value::{MapKey, Value, truth_from_bool};
use crate::{Context, Error, FaultKind, Result, Settled};

use super::operands::given::{Given, GivenResult, Reads, miscounted, on_given};
use super::operands::{self, Reading, Table};
use super::values::answer_of;
use super::{Answer, Request};

/// `col-len`: number of characters of a string, elements of a list or tuple,
/// or entries of a record or map, returned as [`Answer::Term`].
pub(super) fn col_len(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    on_given(name, table, request, Reads::Input, length, context)
}

pub(super) fn length(given: &[Given], context: &mut Context) -> GivenResult<Settled<Answer>> {
    let [target] = given else {
        return Err(miscounted());
    };
    let length = target.check(target.value.length(context))?;
    // `usize` is 64 bits wide on every target of the library.
    let count = Rational::from(Integer::from(length as u64));
    let term = target.check(Term::number(count, context))?;
    Ok(Settled::Value(Answer::Term(term)))
}

/// `col-elem`: element of a string, list or tuple at the required zero-based
/// `position`.
pub(super) fn col_elem(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    on_given(name, table, request, Reads::Input, element, context)
}

pub(super) fn element(given: &[Given], context: &mut Context) -> GivenResult<Settled<Answer>> {
    let [target, position] = given else {
        return Err(miscounted());
    };
    if !is_sequence(&target.value) {
        let message = "element access: the value is not a string, a list or a tuple";
        return Err(target.unsupported(message));
    }
    let position = position.check(non_negative_usize(&position.value))?;
    let element = target.check(target.value.element(position, context))?;
    answer(target, element, context)
}

/// `col-slice`: half-open slice `[start, end)` of a string, list or tuple.
pub(super) fn col_slice(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    on_given(name, table, request, Reads::Input, slice, context)
}

pub(super) fn slice(given: &[Given], context: &mut Context) -> GivenResult<Settled<Answer>> {
    let [target, start, end] = given else {
        return Err(miscounted());
    };
    if !is_sequence(&target.value) {
        let message = "slice: the value is not a string, a list or a tuple";
        return Err(target.unsupported(message));
    }
    let start = start.check(non_negative_usize(&start.value))?;
    let end = end.check(non_negative_usize(&end.value))?;
    let sliced = target.check(target.value.slice(start, end, context))?;
    answer(target, sliced, context)
}

/// `col-concat`: concatenation of two strings, two lists or two tuples.
pub(super) fn col_concat(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    on_given(name, table, request, Reads::Input, concatenation, context)
}

pub(super) fn concatenation(
    given: &[Given],
    context: &mut Context,
) -> GivenResult<Settled<Answer>> {
    let [left, right] = given else {
        return Err(miscounted());
    };
    let joined = left.check(left.value.concatenate(&right.value, context))?;
    answer(left, joined, context)
}

/// `col-equal`: three-valued structural equality of two values of any kinds.
pub(super) fn col_equal(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    on_given(
        name,
        table,
        request,
        Reads::InputOrSymbol,
        equality,
        context,
    )
}

pub(super) fn equality(given: &[Given], context: &mut Context) -> GivenResult<Settled<Answer>> {
    let [left, right] = given else {
        return Err(miscounted());
    };
    let truth = left.check(left.value.equal(&right.value, context))?;
    Ok(Settled::Value(Answer::Truth(truth)))
}

/// `col-field`: value of the named `field` of a record.
pub(super) fn col_field(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let value = operands::read_literal_input(name, table, &request.input, true, context)?;
    let target = Given { index: 0, value };
    let Some(&entry) = table.roles.iter().flatten().next() else {
        return Err(miscounted().in_operation(name).into());
    };
    let field = operands::read_identifier_entry(name, entry, context)?;
    let found = field_of(&target, field, context);
    Ok(found.map_err(|error| error.in_operation(name))?)
}

pub(super) fn field_of(
    target: &Given,
    field: &str,
    context: &mut Context,
) -> GivenResult<Settled<Answer>> {
    let found = target.check(target.value.field(field, context))?;
    answer(target, found, context)
}

/// `col-lookup`: value associated with `key` in a map.
pub(super) fn col_lookup(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    on_given(name, table, request, Reads::Input, lookup, context)
}

pub(super) fn lookup(given: &[Given], context: &mut Context) -> GivenResult<Settled<Answer>> {
    let [target, key] = given else {
        return Err(miscounted());
    };
    if target.value.as_map().is_none() {
        return Err(target.unsupported("lookup: the value is not a map"));
    }
    let key = key.check(map_key_of(&key.value, context))?;
    let found = target.check(target.value.lookup(&key, context))?;
    answer(target, found, context)
}

/// `col-contains`: whether a map holds an entry for `key`.
pub(super) fn col_contains(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    on_given(name, table, request, Reads::Input, membership, context)
}

pub(super) fn membership(given: &[Given], context: &mut Context) -> GivenResult<Settled<Answer>> {
    let [target, key] = given else {
        return Err(miscounted());
    };
    if target.value.as_map().is_none() {
        return Err(target.unsupported("membership: the value is not a map"));
    }
    let key = key.check(map_key_of(&key.value, context))?;
    let found = target.check(target.value.contains_key(&key, context))?;
    Ok(Settled::Value(Answer::Truth(truth_from_bool(found))))
}

/// `literal`: value of a literal, collection, string, truth or expression.
pub(super) fn literal(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let value = operands::read_literal_input(name, table, &request.input, false, context)?;
    let answer = operands::in_operand(answer_of(value, context), name, 0)?;
    Ok(Settled::Value(answer))
}

/// The answer that holds `value`, which was found in `target`.
fn answer(target: &Given, value: Value, context: &mut Context) -> GivenResult<Settled<Answer>> {
    Ok(Settled::Value(target.check(answer_of(value, context))?))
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
