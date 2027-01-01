//! The iterator operations of the command entry: `iter-range`, `iter-counter`,
//! `iter-repeat`, `iter-list`, `iter-map`, `iter-filter`, `iter-zip`, `iter-product`,
//! `iter-permutations`, `iter-combinations`, `iter-collect` and `iter-step`.
//!
//! Each operation reads all its operands as values, by
//! [`on_given`](super::operands::given::on_given), and computes its answer from
//! these alone in the function below it, which does not depend on how they were
//! given. The last two go through an iterator, whose functions run under the
//! assumptions of the session.

use crate::context::StorageCost;
use crate::number::Integer;
use crate::program::iterate;
use crate::term::Term;
use crate::value::{
    Iterated, Iteration, IteratorAdvance, IteratorStep, IteratorValue, Record, Text, Value,
};
use crate::{Context, Error, FaultKind, Result, Settled};

use super::operands::given::{Given, GivenResult, Reads, about, miscounted, on_given};
use super::operands::{Reading, Table};
use super::program::with_host;
use super::{Answer, Request};

/// `iter-range`: lazy sequence of integers from `input` to `end` in steps of
/// optional `step` (default `1`), returned as [`Answer::Iterator`].
pub(super) fn iter_range(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    on_given(name, table, request, Reads::Input, range, context)
}

pub(super) fn range(given: &[Given], context: &mut Context) -> GivenResult<Settled<Answer>> {
    let [start, end, step @ ..] = given else {
        return Err(miscounted());
    };
    let first = start.check(exact_integer(&start.value, context))?;
    let end = end.check(exact_integer(&end.value, context))?;
    let step = step_of(step.first(), context)?;
    answer(IteratorValue::range(first, end, step, context), context)
}

/// `iter-counter`: unbounded lazy sequence of integers from `input` in steps of
/// optional `step` (default `1`), returned as [`Answer::Iterator`].
pub(super) fn iter_counter(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    on_given(name, table, request, Reads::Input, counter, context)
}

pub(super) fn counter(given: &[Given], context: &mut Context) -> GivenResult<Settled<Answer>> {
    let [start, step @ ..] = given else {
        return Err(miscounted());
    };
    let first = start.check(exact_integer(&start.value, context))?;
    let step = step_of(step.first(), context)?;
    answer(IteratorValue::counter(first, step, context), context)
}

/// `iter-repeat`: unbounded lazy sequence repeating `input` (of any kind,
/// keeping an unbound bare symbol as a symbol term), returned as
/// [`Answer::Iterator`].
pub(super) fn iter_repeat(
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
        repetition,
        context,
    )
}

pub(super) fn repetition(given: &[Given], context: &mut Context) -> GivenResult<Settled<Answer>> {
    let [element] = given else {
        return Err(miscounted());
    };
    answer(IteratorValue::repeat(&element.value, context), context)
}

/// `iter-list`: lazy sequence of the elements of a list, returned as
/// [`Answer::Iterator`].
pub(super) fn iter_list(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    on_given(name, table, request, Reads::Input, elements, context)
}

pub(super) fn elements(given: &[Given], context: &mut Context) -> GivenResult<Settled<Answer>> {
    let [source] = given else {
        return Err(miscounted());
    };
    answer(IteratorValue::list(&source.value, context), context)
}

/// `iter-map`: lazy sequence of the results of a user function, the required
/// `function`, for the elements of an iterator, returned as [`Answer::Iterator`].
pub(super) fn iter_map(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    on_given(name, table, request, Reads::Input, mapping, context)
}

pub(super) fn mapping(given: &[Given], context: &mut Context) -> GivenResult<Settled<Answer>> {
    let (source, function) = applied(given)?;
    answer(source.map(function, context), context)
}

/// `iter-filter`: lazy sequence of the elements of an iterator for which a user
/// function, the required `function`, gives true, returned as [`Answer::Iterator`].
pub(super) fn iter_filter(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    on_given(name, table, request, Reads::Input, filtering, context)
}

pub(super) fn filtering(given: &[Given], context: &mut Context) -> GivenResult<Settled<Answer>> {
    let (source, function) = applied(given)?;
    answer(source.filter(function, context), context)
}

/// The iterator and the user function that are the operands `given`.
fn applied(given: &[Given]) -> GivenResult<(&IteratorValue, &Value)> {
    let [source, function] = given else {
        return Err(miscounted());
    };
    let source = source.check(iterator_of(&source.value))?;
    if function.value.as_user_function().is_none() {
        return Err(function.unsupported("expected a user function"));
    }
    Ok((source, &function.value))
}

/// `iter-zip`: lazy sequence of pairs from two iterators (`input` and
/// required `right`), returned as [`Answer::Iterator`].
pub(super) fn iter_zip(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    on_given(name, table, request, Reads::Input, pairs, context)
}

pub(super) fn pairs(given: &[Given], context: &mut Context) -> GivenResult<Settled<Answer>> {
    let [left, right] = given else {
        return Err(miscounted());
    };
    let left = left.check(iterator_of(&left.value))?;
    let right = right.check(iterator_of(&right.value))?;
    answer(left.zip(right, context), context)
}

/// `iter-product`: lazy Cartesian product of zero or more `source` lists,
/// returned as [`Answer::Iterator`]. Reads every `source` entry before any
/// kind check.
pub(super) fn iter_product(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    on_given(name, table, request, Reads::Entries, product, context)
}

pub(super) fn product(given: &[Given], context: &mut Context) -> GivenResult<Settled<Answer>> {
    for source in given {
        check_list(source)?;
    }
    let sources: Vec<Value> = given.iter().map(|source| source.value.clone()).collect();
    answer(IteratorValue::product(&sources, context), context)
}

/// `iter-permutations`: lazy sequence of ordered `count`-element positional
/// choices from a list, returned as [`Answer::Iterator`].
pub(super) fn iter_permutations(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    on_given(name, table, request, Reads::Input, arrangements, context)
}

pub(super) fn arrangements(given: &[Given], context: &mut Context) -> GivenResult<Settled<Answer>> {
    let [source, count] = given else {
        return Err(miscounted());
    };
    check_list(source)?;
    let count = count.check(enumeration_count(&count.value, context))?;
    answer(
        IteratorValue::permutations(&source.value, count, context),
        context,
    )
}

/// `iter-combinations`: lazy sequence of increasing `count`-element positional
/// choices from a list, returned as [`Answer::Iterator`].
pub(super) fn iter_combinations(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    on_given(name, table, request, Reads::Input, selections, context)
}

pub(super) fn selections(given: &[Given], context: &mut Context) -> GivenResult<Settled<Answer>> {
    let [source, count] = given else {
        return Err(miscounted());
    };
    check_list(source)?;
    let count = count.check(enumeration_count(&count.value, context))?;
    answer(
        IteratorValue::combinations(&source.value, count, context),
        context,
    )
}

/// `iter-collect`: list of all elements of a finite iterator, returned as
/// [`Answer::List`].
pub(super) fn iter_collect(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    go_through(name, table, request, Iteration::list, context)
}

/// `iter-step`: advances an iterator by one step and returns a record with
/// `next`, `status` (`"done"`, `"skip"`, or `"yield"`) and optional `value`
/// as [`Answer::Record`].
pub(super) fn iter_step(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    go_through(name, table, request, Iteration::step, context)
}

/// The answer of the iteration that `start` begins with the iterator of the input.
fn go_through(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    start: impl FnOnce(&IteratorValue, &mut Context) -> Result<Iteration>,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    let compute = |given: &[Given], context: &mut Context| {
        let [source] = given else {
            return Err(miscounted());
        };
        let iterator = source.check(iterator_of(&source.value))?;
        let iteration = source.check(start(iterator, context))?;
        let done = with_host(table, |host| iterate(iteration, host, context));
        match source.check(done)? {
            Settled::Value(done) => {
                let answer = source.check(answer_of(done, context))?;
                Ok(Settled::Value(answer))
            }
            Settled::State(state) => Ok(Settled::State(state)),
        }
    };
    on_given(name, table, request, Reads::Input, compute, context)
}

/// The answer of `iter-collect` or `iter-step` for what the iteration has made.
pub(super) fn answer_of(done: Iterated, context: &mut Context) -> Result<Answer> {
    match done {
        Iterated::Step(advance) => step_record(advance, context).map(Answer::Record),
        Iterated::List(list) => Ok(Answer::List(list)),
    }
}

/// The answer that holds `iterator`. An error of the iterator or of its value is
/// about the whole operation, which is the operand 0.
fn answer(iterator: Result<IteratorValue>, context: &mut Context) -> GivenResult<Settled<Answer>> {
    let value = about(0, Value::from_iterator(about(0, iterator)?, context))?;
    Ok(Settled::Value(Answer::Iterator(value)))
}

/// The optional operand `step` as a non-zero exact [`Integer`], `1` without it;
/// a zero step is `Fault(InvalidInterval)` about this operand.
fn step_of(step: Option<&Given>, context: &mut Context) -> GivenResult<Integer> {
    let Some(given) = step else {
        return Ok(Integer::from(1_u64));
    };
    let step = given.check(exact_integer(&given.value, context))?;
    if step.is_zero() {
        let message = "the step of an iteration is zero";
        return given.check(Err(Error::new(FaultKind::InvalidInterval, None, message)));
    }
    Ok(step)
}

/// Checks that `source` is a list, with `Fault(Unsupported)` about it otherwise.
fn check_list(source: &Given) -> GivenResult<()> {
    if source.value.as_list().is_none() {
        return Err(source.unsupported("an iteration goes through lists only"));
    }
    Ok(())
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
