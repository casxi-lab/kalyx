//! The operations of the command entry on random streams: `rand-stream`,
//! `rand-fork`, `rand-int` and `rand-permute`.
//!
//! A stream has no input syntax, so an operand that is one is the name of a
//! stored value. Each operation reads all its operands as values, by
//! [`on_given`] but for the algorithm of `rand-stream`, and computes its answer
//! from these alone in the function below it.

use crate::number::{Integer, Rational};
use crate::random::{RandomAlgorithm, RandomStream, SampleResult, UNKNOWN_ALGORITHM};
use crate::term::Term;
use crate::value::{List, Record, Text, Value};
use crate::{Context, Error, ErrorKind, FaultKind, LimitField, Result, Settled, Span};

use super::operands::given::{Given, GivenResult, Reads, about, miscounted, on_given};
use super::operands::{self, Entry, Table};
use super::{Answer, Request};

/// `rand-stream`: the root stream of the integer `input` with the generator that
/// the optional `algorithm` names (default `chacha20`), returned as
/// [`Answer::RandomStream`].
pub(super) fn rand_stream(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let value = operands::read_literal_input(name, table, &request.input, true, context)?;
    let algorithm = match table.roles.first().and_then(|entries| entries.first()) {
        Some(&entry) => read_algorithm(name, entry, context)?,
        None => RandomAlgorithm::ChaCha20,
    };
    root(&Given { index: 0, value }, algorithm, context).map_err(|error| error.in_operation(name))
}

fn root(
    seed: &Given,
    algorithm: RandomAlgorithm,
    context: &mut Context,
) -> GivenResult<Settled<Answer>> {
    let value = integer_of(seed, "the seed of a random stream is an integer")?;
    let stream = match algorithm {
        RandomAlgorithm::ChaCha20 => seed.check(RandomStream::from_seed(value, context))?,
    };
    Ok(Settled::Value(Answer::RandomStream(stream)))
}

/// `rand-fork`: the stream of the required `label` of the stream `input`, returned
/// as [`Answer::RandomStream`].
pub(super) fn rand_fork(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    on_given(name, table, request, Reads::Input, child, context)
}

fn child(given: &[Given], context: &mut Context) -> GivenResult<Settled<Answer>> {
    let [stream, label] = given else {
        return Err(miscounted());
    };
    let parent = stream_of(stream)?;
    let message = "the label of a fork is an integer from 0 to 2^64 - 1";
    let Some(label) = natural_of(label, message)? else {
        return Err(label.unsupported(message));
    };
    let forked = stream.check(parent.fork(label, context))?;
    Ok(Settled::Value(Answer::RandomStream(forked)))
}

/// `rand-int`: the optional `count` (default `1`) uniform integers between the
/// required `low` and `high`, both included, from the stream `input`, returned
/// with the stream after them in an [`Answer::Record`].
pub(super) fn rand_int(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    on_given(name, table, request, Reads::Input, integers, context)
}

fn integers(given: &[Given], context: &mut Context) -> GivenResult<Settled<Answer>> {
    let [stream, low, high, count @ ..] = given else {
        return Err(miscounted());
    };
    let source = stream_of(stream)?;
    let bound = "a bound of random integers is an integer";
    let (low, high) = (integer_of(low, bound)?, integer_of(high, bound)?);
    let count = match count.first() {
        Some(count) => count_of(count, context)?,
        None => 1,
    };
    let drawn = stream.check(source.integers(low, high, count, context))?;
    stream.check(integer_record(drawn, context))
}

/// `rand-permute`: the elements of the list `input` in a random order from the
/// required `stream`, returned with the stream after it in an [`Answer::Record`].
pub(super) fn rand_permute(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    on_given(name, table, request, Reads::Input, permutation, context)
}

fn permutation(given: &[Given], context: &mut Context) -> GivenResult<Settled<Answer>> {
    let [input, stream] = given else {
        return Err(miscounted());
    };
    let Some(list) = input.value.as_list() else {
        let message = "a random permutation is one of a list";
        return input.check(Err(Error::new(FaultKind::OutsideDomain, None, message)));
    };
    let source = stream_of(stream)?;
    let mixed = source.permute(list, context).map_err(|error| {
        // The only fault of the permutation of a list is that the stream ends.
        let is_fault = matches!(error.kind(), ErrorKind::Fault(_));
        let operand = if is_fault { stream } else { input };
        operand.error(error)
    })?;
    input.check(list_record(mixed, context))
}

/// The stream that `given` is, or `Fault(Unsupported)` about it.
fn stream_of(given: &Given) -> GivenResult<&RandomStream> {
    let stream = given.value.as_random_stream();
    stream.ok_or_else(|| given.unsupported("expected a random stream"))
}

/// The integer that `given` is, or `Fault(Unsupported)` with `message` about it.
fn integer_of<'a>(given: &'a Given, message: &'static str) -> GivenResult<&'a Integer> {
    let number = given.value.as_term().and_then(Term::as_number);
    match number.filter(|number| number.is_integer()) {
        Some(number) => Ok(number.numerator()),
        None => Err(given.unsupported(message)),
    }
}

/// The natural number that `given` is, `None` above $2^{64} - 1$, or
/// `Fault(Unsupported)` with `message` about it.
fn natural_of(given: &Given, message: &'static str) -> GivenResult<Option<u64>> {
    let integer = integer_of(given, message)?;
    if integer.is_negative() {
        return Err(given.unsupported(message));
    }
    Ok(integer.magnitude_u64())
}

/// The number of integers that `given` asks for. One above $2^{64} - 1$ exceeds
/// every `max_nodes`, as the integers would.
fn count_of(given: &Given, context: &Context) -> GivenResult<u64> {
    let message = "the number of random integers is a non-negative integer";
    match natural_of(given, message)? {
        Some(count) => Ok(count),
        None => {
            about(0, context.check_bound_at(LimitField::Nodes, None, None))?;
            Ok(u64::MAX)
        }
    }
}

/// Reads `entry`, the name of a generator with or without ASCII white space
/// around it, for its bytes and one unit.
///
/// # Errors
///
/// `Fault(Syntax)` with the span of the word when no generator has this name.
fn read_algorithm(
    name: &'static str,
    entry: Entry<'_>,
    context: &mut Context,
) -> Result<RandomAlgorithm> {
    let Entry { index, text } = entry;
    let charge = (text.len() as u64).saturating_add(1);
    operands::in_operand(context.charge(charge), name, index)?;
    let (word, start) = operands::trimmed(text);
    word.parse().map_err(|_| {
        let span = Span::new(start, start + word.len());
        let error = Error::new(FaultKind::Syntax, span, UNKNOWN_ALGORITHM);
        operands::at_operand(error, name, index)
    })
}

/// The record of the integers that were drawn.
fn integer_record(
    drawn: SampleResult<Vec<Integer>>,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    let mut values = Vec::with_capacity(drawn.value.len());
    for integer in drawn.value {
        values.push(integer_value(integer, context)?);
    }
    let list = List::from_values(&values, context)?;
    let values = Value::from_list(list, context)?;
    record(
        drawn.algorithm,
        drawn.consumed,
        drawn.stream,
        ("values", values),
        context,
    )
}

/// The record of the list that was mixed.
fn list_record(mixed: SampleResult<List>, context: &mut Context) -> Result<Settled<Answer>> {
    let list = Value::from_list(mixed.value, context)?;
    record(
        mixed.algorithm,
        mixed.consumed,
        mixed.stream,
        ("value", list),
        context,
    )
}

/// The record of a sample: the name of the generator, the number of blocks that
/// were used, the stream after them and what was drawn, under its key.
fn record(
    algorithm: RandomAlgorithm,
    consumed: u64,
    stream: RandomStream,
    (key, value): (&str, Value),
    context: &mut Context,
) -> Result<Settled<Answer>> {
    let algorithm = Text::new(algorithm.keyword(), context)?;
    let entries = [
        (
            String::from("algorithm"),
            Value::from_text(algorithm, context)?,
        ),
        (
            String::from("consumed"),
            integer_value(Integer::from(consumed), context)?,
        ),
        (
            String::from("stream"),
            Value::from_random_stream(stream, context)?,
        ),
        (String::from(key), value),
    ];
    let record = Record::from_entries(&entries, context)?;
    let record = Value::from_record(record, context)?;
    Ok(Settled::Value(Answer::Record(record)))
}

/// The value of `integer`.
fn integer_value(integer: Integer, context: &mut Context) -> Result<Value> {
    let term = Term::number(Rational::from(integer), context)?;
    Value::from_term(term, context)
}
