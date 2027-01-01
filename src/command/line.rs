//! The line bytes of an outcome: the only output format of the library.
//!
//! A line is a run of fields separated by tabs and ended by a line feed. The
//! first field says what the line holds, `value`, `state`, `error`,
//! `error-at`, `answer` or `committed`, and the next three are the input, context and
//! settings versions of the request. A value line adds the display text of
//! its term, a state line the name of its state, an error line its kind,
//! span, limit, scope, allowed value, amount and message, and an `error-at`
//! line the same fields and the location of the error, written from its
//! cause frames. An answer line adds the kind, the text, the condition and
//! the assumptions of a value. The value of a request that committed a change
//! of its session is on a `committed` line instead: after the versions of the
//! request, the version that it committed, then the fields that an answer
//! line gives after them, for a term too. `docs/semantics.md` states the bytes
//! of every field.
//!
//! Before it writes a line, `serialize` estimates its size from the fields
//! that it knows, every field but the display text of a value, and reserves
//! that much of the buffer of the line, at most the output that the request
//! has left. The estimate only reserves: each field is still charged with
//! `charge_output` before it is written into the line, and the display text
//! of a term charges its own pieces, so every byte of the line is charged
//! exactly once and cancellation is polled at every field. The line is
//! returned only when it is complete: a failure returns the error and no
//! bytes. The bytes depend only on the outcome, never on addresses, hashing,
//! time or the context.

use crate::{
    CauseFrame, Context, Error, ErrorKind, FaultKind, LimitAmount, LimitField, LimitId, LimitScope,
    MathState, Result, Settled, Span,
};

use super::{Answer, Outcome};

/// The separator of two fields.
const TAB: &[u8] = b"\t";

/// The end of a line.
const LINE_FEED: &[u8] = b"\n";

/// The field of a part that an error or a value does not have.
const NONE: &[u8] = b"-";

/// The digits of the `\x` escape.
const HEX: &[u8; 16] = b"0123456789abcdef";

/// The line bytes of `outcome`: one line, ended by a line feed, in the
/// format of `docs/semantics.md`.
///
/// Every byte is charged to `context` with `charge_output`, which at every
/// field polls cancellation, then the deadline, then checks the request's
/// cumulative `max_output_bytes`, and last charges one work unit per byte.
/// The display text of a value charges its own steps and pieces. The line is
/// returned only when every charge has succeeded, so a failure leaves no
/// partial output. The same outcome gives the same bytes in every run and
/// under every context. An error is written as an `error` line when it has
/// no cause frame or only the entry frame of the input, the operand 0, and
/// as an `error-at` line, which adds its location, otherwise.
///
/// ```
/// use kalyx::command::serialize;
/// use kalyx::context::CancelFlag;
/// use kalyx::{Context, ErrorKind, LimitField, LimitId, Limits, Request, execute};
///
/// let request = Request::new("eval", "x", "1/3 + 1/6");
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let outcome = execute(&request, &mut context);
/// assert_eq!(serialize(&outcome, &mut context)?, b"value\t0\t0\t0\t1/2\n");
///
/// let mut small = Context::new(Limits::new().with_max_output_bytes(12), CancelFlag::new());
/// let error = serialize(&outcome, &mut small).unwrap_err();
/// assert_eq!(error.kind(), ErrorKind::ResourceLimit);
/// let exceeded = error.exceeded().expect("a resource limit names its limit");
/// assert_eq!(exceeded.id(), &LimitId::Field(LimitField::OutputBytes));
///
/// // `eval` reads no role of the operand table, so the entry 1 is an
/// // unknown role, and its error line ends with its location, the index 1.
/// let request = Request::new("eval", "x", "1").with_operand("scope", "x: real");
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let outcome = execute(&request, &mut context);
/// let line = serialize(&outcome, &mut context)?;
/// assert!(line.starts_with(b"error-at\t0\t0\t0\tUnsupported\t-\t"));
/// assert!(line.ends_with(b"\t1\n"));
/// # Ok::<(), kalyx::Error>(())
/// ```
///
/// # Errors
///
/// `ResourceLimit` naming `max_output_bytes` when the line does not fit the
/// output that the request has left, or `max_work` when its charges do not
/// fit the work; `Cancelled` and `DeadlineExceeded` at a charge point; and
/// the errors of the display of a value, such as `ResourceLimit` naming
/// `max_integer_bits` for a number beyond that limit of `context`.
pub fn serialize(outcome: &Outcome, context: &mut Context) -> Result<Vec<u8>> {
    match &outcome.result {
        Ok(Settled::Value(Answer::Term(term))) if outcome.committed_context_version.is_some() => {
            write_precharged_answer_line(outcome, b"term", |ctx| term.display(ctx), context)
        }
        Ok(Settled::Value(Answer::Term(term))) => {
            let mut line = Vec::new();
            reserve(&mut line, b"value", outcome, &[Vec::new()], context);
            write_head(&mut line, b"value", outcome, context)?;
            write(&mut line, TAB, context)?;
            let text = term.display(context)?;
            // The display charged every byte of its text.
            line.extend_from_slice(text.as_bytes());
            write(&mut line, LINE_FEED, context)?;
            Ok(line)
        }
        Ok(Settled::Value(Answer::List(list))) => {
            write_precharged_answer_line(outcome, b"list", |ctx| list.display(ctx), context)
        }
        Ok(Settled::Value(Answer::Truth(truth))) => write_precharged_answer_line(
            outcome,
            b"truth",
            |ctx| {
                let keyword = super::truth_keyword(*truth);
                ctx.charge_output(keyword.len() as u64)?;
                Ok(String::from(keyword))
            },
            context,
        ),
        Ok(Settled::Value(Answer::Text(text))) => {
            write_precharged_answer_line(outcome, b"text", |ctx| text.display(ctx), context)
        }
        Ok(Settled::Value(Answer::Tuple(tuple))) => {
            write_precharged_answer_line(outcome, b"tuple", |ctx| tuple.display(ctx), context)
        }
        Ok(Settled::Value(Answer::Record(record))) => {
            write_precharged_answer_line(outcome, b"record", |ctx| record.display(ctx), context)
        }
        Ok(Settled::Value(Answer::Map(map))) => {
            write_precharged_answer_line(outcome, b"map", |ctx| map.display(ctx), context)
        }
        Ok(Settled::Value(Answer::Iterator(iterator))) => {
            write_precharged_answer_line(outcome, b"iterator", |ctx| iterator.display(ctx), context)
        }
        Ok(Settled::Value(Answer::UserFunction(function))) => write_precharged_answer_line(
            outcome,
            b"user-function",
            |ctx| function.display(ctx),
            context,
        ),
        Ok(Settled::Value(Answer::Program(program))) => {
            write_precharged_answer_line(outcome, b"program", |ctx| program.display(ctx), context)
        }
        Ok(Settled::Value(Answer::AssumptionScope(scope))) => write_precharged_answer_line(
            outcome,
            b"assumption-scope",
            |ctx| scope.format_display(ctx),
            context,
        ),
        Ok(Settled::Value(Answer::Divrem(answer))) => write_precharged_answer_line(
            outcome,
            b"divrem",
            |ctx| answer.format_display(ctx),
            context,
        ),
        Ok(Settled::Value(Answer::Gcdex(answer))) => write_precharged_answer_line(
            outcome,
            b"gcdex",
            |ctx| answer.format_display(ctx),
            context,
        ),
        Ok(Settled::Value(Answer::Squarefree(answer))) => write_precharged_answer_line(
            outcome,
            b"squarefree",
            |ctx| answer.format_display(ctx),
            context,
        ),
        Ok(Settled::Value(Answer::Roots(answer))) => write_precharged_answer_line(
            outcome,
            b"roots",
            |ctx| answer.format_display(ctx),
            context,
        ),
        Ok(Settled::Value(Answer::RootCount(answer))) => write_precharged_answer_line(
            outcome,
            b"root-count",
            |ctx| answer.format_display(ctx),
            context,
        ),
        Ok(Settled::Value(Answer::FunctionValue(answer))) => {
            let estimate = [
                b"function-value".to_vec(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
            ];
            let mut line = Vec::new();
            reserve(&mut line, b"answer", outcome, &estimate, context);
            write_head(&mut line, b"answer", outcome, context)?;
            write_field(&mut line, b"function-value", context)?;
            write(&mut line, TAB, context)?;
            let text = answer.term().display(context)?;
            // `Term::display` already charged every byte of `text`.
            line.extend_from_slice(text.as_bytes());
            write(&mut line, TAB, context)?;
            let cond = answer.condition().display(context)?;
            // `Term::display` already charged every byte of `cond`.
            line.extend_from_slice(cond.as_bytes());
            if answer.assumptions().is_empty() {
                write_field(&mut line, NONE, context)?;
            } else {
                write(&mut line, TAB, context)?;
                let scope = answer.assumptions().format_scope(context)?;
                // `Assumptions::format_scope` already charged every byte of `scope`.
                line.extend_from_slice(scope.as_bytes());
            }
            write(&mut line, LINE_FEED, context)?;
            Ok(line)
        }
        Ok(Settled::Value(Answer::Factorization(answer))) => write_precharged_answer_line(
            outcome,
            b"factorization",
            |ctx| answer.format_display(ctx),
            context,
        ),
        Ok(Settled::Value(Answer::PartialFractions(answer))) => {
            write_precharged_conditioned_answer_line(
                outcome,
                b"partial-fractions",
                |ctx| answer.format_display(ctx),
                |ctx| answer.format_conditions(ctx),
                context,
            )
        }
        Ok(Settled::Value(Answer::RationalFunction(answer))) => {
            write_precharged_conditioned_answer_line(
                outcome,
                b"rational-function",
                |ctx| answer.format_display(ctx),
                |ctx| answer.format_conditions(ctx),
                context,
            )
        }
        Ok(Settled::Value(Answer::Query(answer))) => {
            let estimate = [b"query".to_vec(), Vec::new(), Vec::new(), Vec::new()];
            let mut line = Vec::new();
            reserve(&mut line, b"answer", outcome, &estimate, context);
            write_head(&mut line, b"answer", outcome, context)?;
            write_field(&mut line, b"query", context)?;
            write(&mut line, TAB, context)?;
            let text = answer.format_display(context)?;
            // `QueryAnswer::format_display` already charged every byte of `text`.
            line.extend_from_slice(text.as_bytes());
            if let Some(cond) = answer.condition() {
                write(&mut line, TAB, context)?;
                let rendered = cond.display(context)?;
                // `Term::display` already charged every byte of `rendered`.
                line.extend_from_slice(rendered.as_bytes());
            } else {
                write_field(&mut line, NONE, context)?;
            }
            if answer.scope().is_empty() {
                write_field(&mut line, NONE, context)?;
            } else {
                write(&mut line, TAB, context)?;
                let scope = answer.scope().format_scope(context)?;
                // `Assumptions::format_scope` already charged every byte of `scope`.
                line.extend_from_slice(scope.as_bytes());
            }
            write(&mut line, LINE_FEED, context)?;
            Ok(line)
        }
        Ok(Settled::Value(Answer::MultivariateRing(ring))) => write_precharged_answer_line(
            outcome,
            b"multivariate-ring",
            |ctx| crate::algebra::format_multivariate_ring(ring, ctx),
            context,
        ),
        Ok(Settled::Value(Answer::MultivariatePolynomial(answer))) => write_precharged_answer_line(
            outcome,
            b"multivariate-polynomial",
            |ctx| answer.format_display(ctx),
            context,
        ),
        Ok(Settled::Value(Answer::MultivariateDivision(answer))) => write_precharged_answer_line(
            outcome,
            b"multivariate-division",
            |ctx| answer.format_display(ctx),
            context,
        ),
        Ok(Settled::Value(Answer::MultivariateFactorization(answer))) => {
            write_precharged_answer_line(
                outcome,
                b"multivariate-factorization",
                |ctx| answer.format_display(ctx),
                context,
            )
        }
        Ok(Settled::Value(Answer::Series(answer))) => {
            let estimate = [b"series".to_vec(), Vec::new(), Vec::new(), Vec::new()];
            let mut line = Vec::new();
            reserve(&mut line, b"answer", outcome, &estimate, context);
            write_head(&mut line, b"answer", outcome, context)?;
            write_field(&mut line, b"series", context)?;
            write(&mut line, TAB, context)?;
            let text = answer.display(context)?;
            // `SeriesExpansion::display` already charged every byte of `text`.
            line.extend_from_slice(text.as_bytes());
            write(&mut line, TAB, context)?;
            let cond = answer.condition().display(context)?;
            // `Term::display` already charged every byte of `cond`.
            line.extend_from_slice(cond.as_bytes());
            if answer.assumptions().is_empty() {
                write_field(&mut line, NONE, context)?;
            } else {
                write(&mut line, TAB, context)?;
                let scope = answer.assumptions().format_scope(context)?;
                // `Assumptions::format_scope` already charged every byte of `scope`.
                line.extend_from_slice(scope.as_bytes());
            }
            write(&mut line, LINE_FEED, context)?;
            Ok(line)
        }
        Ok(Settled::Value(Answer::RealAlgebraic(answer))) => write_precharged_answer_line(
            outcome,
            b"real-algebraic",
            |ctx| answer.format_display(ctx),
            context,
        ),
        Ok(Settled::Value(Answer::ComplexAlgebraic(answer))) => write_precharged_answer_line(
            outcome,
            b"complex-algebraic",
            |ctx| answer.format_display(ctx),
            context,
        ),
        Ok(Settled::Value(Answer::ComplexRoots(answer))) => write_precharged_answer_line(
            outcome,
            b"complex-roots",
            |ctx| answer.format_display(ctx),
            context,
        ),
        Ok(Settled::Value(Answer::RealSet(answer))) => write_precharged_answer_line(
            outcome,
            b"real-set",
            |ctx| answer.format_display(ctx),
            context,
        ),
        Ok(Settled::Value(Answer::RealRelation(answer))) => write_precharged_answer_line(
            outcome,
            b"relation",
            |ctx| answer.format_display(ctx),
            context,
        ),
        Ok(Settled::Value(Answer::NumberField(field))) => write_precharged_answer_line(
            outcome,
            b"number-field",
            |ctx| crate::real_roots::format_number_field(field, ctx),
            context,
        ),
        Ok(Settled::Value(Answer::FieldElement(element))) => write_precharged_answer_line(
            outcome,
            b"field-element",
            |ctx| element.format_display(ctx),
            context,
        ),
        Ok(Settled::Value(Answer::Precision(precision))) => write_precharged_answer_line(
            outcome,
            b"precision",
            |ctx| super::numerical::format_precision(precision, ctx),
            context,
        ),
        Ok(Settled::Value(Answer::RealBall(ball))) => write_precharged_ball_answer_line(
            outcome,
            b"real-ball",
            |ctx| ball.format_display(ctx),
            |ctx| ball.format_decimal_approx(ctx),
            context,
        ),
        Ok(Settled::Value(Answer::ComplexBall(ball))) => write_precharged_ball_answer_line(
            outcome,
            b"complex-ball",
            |ctx| ball.format_display(ctx),
            |ctx| ball.format_decimal_approx(ctx),
            context,
        ),
        Ok(Settled::Value(Answer::RoundedReal(rounded))) => write_precharged_answer_line(
            outcome,
            b"rounded-real",
            |ctx| super::numerical::format_rounded_real(rounded, ctx),
            context,
        ),
        Ok(Settled::Value(Answer::Evidence(evidence))) => write_precharged_answer_line(
            outcome,
            b"evidence",
            |ctx| {
                let keyword = super::evidence_keyword(*evidence);
                ctx.charge_output(keyword.len() as u64)?;
                Ok(String::from(keyword))
            },
            context,
        ),
        Ok(Settled::Value(Answer::Binary64Value(scalar))) => {
            write_precharged_answer_line(outcome, b"binary64", |ctx| scalar.display(ctx), context)
        }
        Ok(Settled::Value(Answer::RandomStream(stream))) => write_precharged_answer_line(
            outcome,
            b"random-stream",
            |ctx| stream.display(ctx),
            context,
        ),
        Ok(Settled::Value(Answer::Polynomial(polynomial))) => write_precharged_answer_line(
            outcome,
            b"polynomial",
            |ctx| polynomial.display(ctx),
            context,
        ),
        Ok(Settled::State(state)) => {
            write_line(b"state", outcome, &[state_name(*state).to_vec()], context)
        }
        Err(error) => match location(error.frames()) {
            None => write_line(b"error", outcome, &error_fields(error), context),
            Some(location) => {
                let [kind, span, limit, scope, allowed, amount, message] = error_fields(error);
                let fields = [kind, span, limit, scope, allowed, amount, message, location];
                write_line(b"error-at", outcome, &fields, context)
            }
        },
    }
}

/// Writes an `answer` line with no condition or assumptions (`-`, `-`) whose
/// display text formatter `format_text` already charges every byte of its
/// output via [`Context::charge_output`], avoiding double charging.
fn write_precharged_answer_line(
    outcome: &Outcome,
    kind: &[u8],
    format_text: impl FnOnce(&mut Context) -> Result<String>,
    context: &mut Context,
) -> Result<Vec<u8>> {
    let estimate = [kind.to_vec(), Vec::new(), NONE.to_vec(), NONE.to_vec()];
    let mut line = Vec::new();
    reserve(&mut line, b"answer", outcome, &estimate, context);
    write_head(&mut line, b"answer", outcome, context)?;
    write_field(&mut line, kind, context)?;
    write(&mut line, TAB, context)?;
    let text = format_text(context)?;
    // The display formatter already charged every byte of `text`.
    line.extend_from_slice(text.as_bytes());
    write_field(&mut line, NONE, context)?;
    write_field(&mut line, NONE, context)?;
    write(&mut line, LINE_FEED, context)?;
    Ok(line)
}

/// Writes a 9-field `answer` line for `real-ball` or `complex-ball` with no
/// condition or assumptions (`-`, `-`) and a trailing display-only decimal
/// approximation in field 9, where both formatters pre-charge their own output
/// bytes via [`Context::charge_output`].
fn write_precharged_ball_answer_line(
    outcome: &Outcome,
    kind: &[u8],
    format_text: impl FnOnce(&mut Context) -> Result<String>,
    format_decimal: impl FnOnce(&mut Context) -> Result<String>,
    context: &mut Context,
) -> Result<Vec<u8>> {
    let estimate = [
        kind.to_vec(),
        Vec::new(),
        NONE.to_vec(),
        NONE.to_vec(),
        Vec::new(),
    ];
    let mut line = Vec::new();
    reserve(&mut line, b"answer", outcome, &estimate, context);
    write_head(&mut line, b"answer", outcome, context)?;
    write_field(&mut line, kind, context)?;
    write(&mut line, TAB, context)?;
    let text = format_text(context)?;
    // The display formatter already charged every byte of `text`.
    line.extend_from_slice(text.as_bytes());
    write_field(&mut line, NONE, context)?;
    write_field(&mut line, NONE, context)?;
    write(&mut line, TAB, context)?;
    let decimal = format_decimal(context)?;
    // The decimal formatter already charged every byte of `decimal`.
    line.extend_from_slice(decimal.as_bytes());
    write(&mut line, LINE_FEED, context)?;
    Ok(line)
}

/// Writes an `answer` line with precharged display text and condition
/// formatters and no assumptions (`-`), avoiding double charging.
fn write_precharged_conditioned_answer_line(
    outcome: &Outcome,
    kind: &[u8],
    format_text: impl FnOnce(&mut Context) -> Result<String>,
    format_condition: impl FnOnce(&mut Context) -> Result<String>,
    context: &mut Context,
) -> Result<Vec<u8>> {
    let estimate = [kind.to_vec(), Vec::new(), Vec::new(), NONE.to_vec()];
    let mut line = Vec::new();
    reserve(&mut line, b"answer", outcome, &estimate, context);
    write_head(&mut line, b"answer", outcome, context)?;
    write_field(&mut line, kind, context)?;
    write(&mut line, TAB, context)?;
    let text = format_text(context)?;
    // The display formatter already charged every byte of `text`.
    line.extend_from_slice(text.as_bytes());
    write(&mut line, TAB, context)?;
    let condition = format_condition(context)?;
    // The condition formatter already charged every byte of `condition`.
    line.extend_from_slice(condition.as_bytes());
    write_field(&mut line, NONE, context)?;
    write(&mut line, LINE_FEED, context)?;
    Ok(line)
}

/// The answer line of a value of the kind `kind` with the display text
/// `text`, the condition `condition` and the assumptions `assumptions`, each
/// `-` when the value has none, after the versions of `outcome`: the line of
/// every value kind but a term. The kind is a name of the table of value
/// kinds, and the display of the kind gives the other three fields as
/// UTF-8 text without control characters, and the line adds no escapes to
/// them.
///
/// # Errors
///
/// As [`serialize`], without the errors of a display.
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the answer variants of this release pre-charge their display directly; the unit tests reach this general helper"
    )
)]
pub(super) fn answer_line(
    outcome: &Outcome,
    kind: &[u8],
    text: &[u8],
    condition: Option<&[u8]>,
    assumptions: Option<&[u8]>,
    context: &mut Context,
) -> Result<Vec<u8>> {
    let fields = [
        kind.to_vec(),
        text.to_vec(),
        condition.unwrap_or(NONE).to_vec(),
        assumptions.unwrap_or(NONE).to_vec(),
    ];
    write_line(b"answer", outcome, &fields, context)
}

/// The line of the first field `tag`, the versions of `outcome` and
/// `fields`, each field charged with the tab before it, then the line feed.
fn write_line(
    tag: &[u8],
    outcome: &Outcome,
    fields: &[Vec<u8>],
    context: &mut Context,
) -> Result<Vec<u8>> {
    let mut line = Vec::new();
    reserve(&mut line, tag, outcome, fields, context);
    write_head(&mut line, tag, outcome, context)?;
    let mut index = 0;
    while index < fields.len() {
        write_field(&mut line, &fields[index], context)?;
        index += 1;
    }
    write(&mut line, LINE_FEED, context)?;
    Ok(line)
}

/// The first field of the line of `outcome` that `tag` would begin outside a
/// commit: `committed` when the request of the outcome committed a change.
const fn first_field<'a>(tag: &'a [u8], outcome: &Outcome) -> &'a [u8] {
    match outcome.committed_context_version {
        Some(_) => b"committed",
        None => tag,
    }
}

/// Reserves the estimated size of the line of the first field `tag`, the
/// versions of `outcome` and `fields`, with their tabs and the line feed, at
/// most the output that `context` has left; charges nothing. A value line
/// gives one empty field, its tab, and the display text of its term adds to
/// the line as it is written. The reserved size never decides whether a line
/// fits: every byte is charged as it is written.
fn reserve(
    line: &mut Vec<u8>,
    tag: &[u8],
    outcome: &Outcome,
    fields: &[Vec<u8>],
    context: &Context,
) {
    // `usize` is 64 bits wide on every target of the library.
    let mut estimate = first_field(tag, outcome).len() as u64;
    let versions = [
        outcome.input_version,
        outcome.context_version,
        outcome.settings_version,
    ];
    let mut index = 0;
    while index < versions.len() {
        estimate = estimate
            .saturating_add(1)
            .saturating_add(digits(versions[index]));
        index += 1;
    }
    if let Some(version) = outcome.committed_context_version {
        estimate = estimate.saturating_add(1).saturating_add(digits(version));
    }
    index = 0;
    while index < fields.len() {
        estimate = estimate
            .saturating_add(1)
            .saturating_add(fields[index].len() as u64);
        index += 1;
    }
    estimate = estimate.saturating_add(1);
    let left = context
        .limits()
        .get(LimitField::OutputBytes)
        .saturating_sub(context.output_used());
    line.reserve(estimate.min(left) as usize);
}

/// The number of decimal digits of `value`.
const fn digits(value: u64) -> u64 {
    let mut count = 1;
    let mut rest = value / 10;
    while rest > 0 {
        count += 1;
        rest /= 10;
    }
    count
}

/// Writes the first field `tag` and the three versions of `outcome`; for a
/// request that committed a change, `committed` in place of `tag` and the
/// committed version after the three.
fn write_head(
    line: &mut Vec<u8>,
    tag: &[u8],
    outcome: &Outcome,
    context: &mut Context,
) -> Result<()> {
    write(line, first_field(tag, outcome), context)?;
    write_field(line, &decimal(outcome.input_version), context)?;
    write_field(line, &decimal(outcome.context_version), context)?;
    write_field(line, &decimal(outcome.settings_version), context)?;
    match outcome.committed_context_version {
        Some(version) => write_field(line, &decimal(version), context),
        None => Ok(()),
    }
}

/// The seven fields of `error` after the versions: its kind, span, limit,
/// scope, allowed value, amount and escaped message.
fn error_fields(error: &Error) -> [Vec<u8>; 7] {
    let kind = kind_name(error.kind()).to_vec();
    let span = span_text(error.span());
    let message = escape(error.message().as_bytes());
    match error.exceeded() {
        Some(exceeded) => [
            kind,
            span,
            limit_text(exceeded.id()),
            scope_name(exceeded.scope()).to_vec(),
            decimal(exceeded.allowed()),
            amount_text(exceeded.amount()),
            message,
        ],
        None => [
            kind,
            span,
            NONE.to_vec(),
            NONE.to_vec(),
            NONE.to_vec(),
            NONE.to_vec(),
            message,
        ],
    }
}

/// The location of an error with the cause frames `frames`, outer first:
/// the operand index of the entry frame, then `>`, the name, `#` and the
/// operand index of each nested frame. `None`, for an `error` line, when
/// the error has no frame, or only the entry frame of the operand 0.
fn location(frames: &[CauseFrame]) -> Option<Vec<u8>> {
    let (entry, nested) = frames.split_first()?;
    if nested.is_empty() && entry.operand_index() == 0 {
        return None;
    }
    let mut text = decimal(entry.operand_index());
    let mut index = 0;
    while index < nested.len() {
        let frame = &nested[index];
        text.extend_from_slice(b">");
        text.extend_from_slice(frame.name().as_bytes());
        text.extend_from_slice(b"#");
        text.extend_from_slice(&decimal(frame.operand_index()));
        index += 1;
    }
    Some(text)
}

/// Writes a tab and `field`, after charging their bytes as output.
fn write_field(line: &mut Vec<u8>, field: &[u8], context: &mut Context) -> Result<()> {
    context.charge_output((field.len() as u64).saturating_add(1))?;
    line.extend_from_slice(TAB);
    line.extend_from_slice(field);
    Ok(())
}

/// Writes `piece`, after charging its bytes as output.
fn write(line: &mut Vec<u8>, piece: &[u8], context: &mut Context) -> Result<()> {
    context.charge_output(piece.len() as u64)?;
    line.extend_from_slice(piece);
    Ok(())
}

/// The decimal digits of `value`, without a sign, leading zeros or
/// separators.
fn decimal(value: u64) -> Vec<u8> {
    value.to_string().into_bytes()
}

/// The name of the kind of an error: the request failures by their own
/// names, a fault by the name of its fault kind.
fn kind_name(kind: ErrorKind) -> &'static [u8] {
    match kind {
        ErrorKind::ResourceLimit => b"ResourceLimit",
        ErrorKind::Cancelled => b"Cancelled",
        ErrorKind::DeadlineExceeded => b"DeadlineExceeded",
        ErrorKind::Fault(fault) => fault_name(fault),
    }
}

/// The name of a fault kind.
fn fault_name(fault: FaultKind) -> &'static [u8] {
    match fault {
        FaultKind::Syntax => b"Syntax",
        FaultKind::UnknownSymbol => b"UnknownSymbol",
        FaultKind::DivisionByZero => b"DivisionByZero",
        FaultKind::NonIntegerExponent => b"NonIntegerExponent",
        FaultKind::NotPolynomial => b"NotPolynomial",
        FaultKind::Unsupported => b"Unsupported",
        FaultKind::Internal => b"Internal",
        FaultKind::OutsideDomain => b"OutsideDomain",
        FaultKind::VariableMismatch => b"VariableMismatch",
        FaultKind::InvalidInterval => b"InvalidInterval",
        FaultKind::ContradictoryAssumptions => b"ContradictoryAssumptions",
        FaultKind::InvalidBinding => b"InvalidBinding",
        FaultKind::StaleEnvironment => b"StaleEnvironment",
        FaultKind::DimensionMismatch => b"DimensionMismatch",
        FaultKind::InvalidEncoding => b"InvalidEncoding",
        FaultKind::VerificationFailure => b"VerificationFailure",
    }
}

/// The name of a mathematical state.
fn state_name(state: MathState) -> &'static [u8] {
    match state {
        MathState::NotConverged => b"NotConverged",
        MathState::Unevaluated => b"Unevaluated",
        MathState::NotApplicable => b"NotApplicable",
        MathState::Undecided => b"Undecided",
        MathState::IterationLimit => b"IterationLimit",
    }
}

/// The span as `start..end`, its byte offsets into the text of the operand
/// that the innermost cause frame names, the input for an error without a
/// location, or `-`.
fn span_text(span: Option<Span>) -> Vec<u8> {
    match span {
        Some(span) => {
            // `usize` is 64 bits wide on every target of the library.
            let mut text = decimal(span.start() as u64);
            text.extend_from_slice(b"..");
            text.extend_from_slice(&decimal(span.end() as u64));
            text
        }
        None => NONE.to_vec(),
    }
}

/// The identifier of a limit: `Field(name)` with the name of the field of
/// `Limits`, or `Parameter(name)` with the escaped name of the parameter.
fn limit_text(id: &LimitId) -> Vec<u8> {
    match id {
        LimitId::Field(field) => {
            let mut text = b"Field(".to_vec();
            text.extend_from_slice(field.name().as_bytes());
            text.extend_from_slice(b")");
            text
        }
        LimitId::Parameter(name) => {
            let mut text = b"Parameter(".to_vec();
            text.extend_from_slice(&escape(name.as_bytes()));
            text.extend_from_slice(b")");
            text
        }
    }
}

/// The scope of a limit, or `-` for a limit without one.
fn scope_name(scope: Option<LimitScope>) -> &'static [u8] {
    match scope {
        Some(LimitScope::Value) => b"Value",
        Some(LimitScope::Frame) => b"Frame",
        Some(LimitScope::Temporary) => b"Temporary",
        None => NONE,
    }
}

/// The amount of a limit: `Used(n)`, `Required(n)` or `Bound(n)`.
fn amount_text(amount: LimitAmount) -> Vec<u8> {
    let (name, value): (&[u8], u64) = match amount {
        LimitAmount::Used(value) => (b"Used(", value),
        LimitAmount::Required(value) => (b"Required(", value),
        LimitAmount::Bound(value) => (b"Bound(", value),
    };
    let mut text = name.to_vec();
    text.extend_from_slice(&decimal(value));
    text.extend_from_slice(b")");
    text
}

/// `text` with its backslashes, tabs, line feeds, carriage returns and other
/// control characters escaped: `\\`, `\t`, `\n`, `\r`, and `\xhh` with two
/// lowercase hexadecimal digits for every other byte below `0x20` and for
/// `0x7f`. Every other byte is kept, so UTF-8 text stays UTF-8.
fn escape(text: &[u8]) -> Vec<u8> {
    let mut escaped = Vec::with_capacity(text.len());
    let mut index = 0;
    while index < text.len() {
        let byte = text[index];
        match byte {
            b'\\' => escaped.extend_from_slice(b"\\\\"),
            b'\t' => escaped.extend_from_slice(b"\\t"),
            b'\n' => escaped.extend_from_slice(b"\\n"),
            b'\r' => escaped.extend_from_slice(b"\\r"),
            0x00..=0x1f | 0x7f => {
                escaped.extend_from_slice(b"\\x");
                escaped.push(HEX[(byte >> 4) as usize]);
                escaped.push(HEX[(byte & 0x0f) as usize]);
            }
            _ => escaped.push(byte),
        }
        index += 1;
    }
    escaped
}
