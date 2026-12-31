//! Names of a session in the first operand of a `derivative` or a
//! `substitute`: the section "Bound names in operands" of
//! `docs/components/session/contract.md` says that such an operand means the
//! text with the values written out, where no call binds a symbol of a value.
//!
//! The rows of `tests/fixtures/names_in_calls.tsv` are requests with their
//! answers and, where there is one, the text with the values written out, which
//! kalyx did not write.

#![allow(
    clippy::panic,
    clippy::unwrap_used,
    reason = "integration tests unwrap setup values and panic with context on failed assertions"
)]

use kalyx::command::serialize;
use kalyx::context::CancelFlag;
use kalyx::session::Session;
use kalyx::{Context, Limits, Outcome, Request, execute};

fn context() -> Context {
    Context::new(Limits::new(), CancelFlag::new())
}

const HEADER: &str = "case\tstored\toperation\tvariable\tinput\toperands\twritten\tanswer\tvalues";

/// A row of the fixture; a column without content is `-` there.
struct Row {
    case: &'static str,
    /// The names and the requests whose results a session stores before.
    stored: Vec<(&'static str, Request)>,
    request: Request,
    /// The request with the values written out, which needs no session.
    written: Option<Request>,
    answer: &'static str,
    /// Points and the value that the answer has there, `none` where it has
    /// none.
    values: &'static str,
}

/// The request `operation` on `input` with `operands`, each `role=text`.
fn request<'a>(
    operation: &str,
    variable: &str,
    input: &str,
    operands: impl Iterator<Item = &'a str>,
) -> Request {
    let request = Request::new(operation, variable.trim_matches('-'), input);
    operands.fold(request, |request, entry| {
        let (role, text) = entry.split_once('=').unwrap();
        request.with_operand(role, text)
    })
}

/// The entries of a column.
fn entries(column: &'static str) -> impl Iterator<Item = &'static str> {
    column.split(" ; ").filter(|entry| *entry != "-")
}

fn rows() -> Vec<Row> {
    let mut lines = include_str!("fixtures/names_in_calls.tsv").lines();
    assert_eq!(lines.next(), Some(HEADER));
    let read = |line: &'static str| {
        let columns: Vec<&str> = line.split('\t').collect();
        let [
            case,
            stored,
            operation,
            variable,
            input,
            operands,
            written,
            answer,
            values,
        ] = columns[..]
        else {
            panic!("another number of columns: {line}");
        };
        let stored = entries(stored).map(|entry| {
            let parts: Vec<&str> = entry.split('|').collect();
            let operands = parts[4..].iter().copied();
            (parts[0], request(parts[1], parts[2], parts[3], operands))
        });
        let mut texts = entries(written);
        let written = texts.next().map(|text| {
            let operands = entries(operands).chain(texts);
            request(operation, variable, text, operands)
        });
        Row {
            case,
            stored: stored.collect(),
            request: request(operation, variable, input, entries(operands)),
            written,
            answer,
            values,
        }
    };
    lines.map(read).collect()
}

/// The fields of the line of `outcome` that say what it is: for an answer its
/// kind, its value, its condition and its assumptions, for a value its text,
/// for an error its kind and its span.
fn answer(outcome: &Outcome) -> String {
    let line = String::from_utf8(serialize(outcome, &mut context()).unwrap()).unwrap();
    let fields: Vec<&str> = line.trim_end_matches('\n').split('\t').collect();
    match fields[0] {
        "answer" => fields[4..8].join(" | "),
        "value" => format!("term | {}", fields[4]),
        "state" => format!("state | {}", fields[4]),
        _ => format!("error | {} | {}", fields[4], fields[5]),
    }
}

/// Stores the result of `request` as `name`.
fn define(session: &mut Session, name: &str, request: &Request) {
    let request = request.clone().with_context_version(session.version());
    let defined = session.define(name, &request, &mut context());
    assert!(defined.result().is_ok(), "{name}, {request:?}: {defined:?}");
}

/// A session that holds the stored values of `row`.
fn session_of(row: &Row) -> Session {
    let mut session = Session::new();
    for (name, stored) in &row.stored {
        define(&mut session, name, stored);
    }
    session
}

/// The answer of `request` in `session`.
fn answer_in(session: &mut Session, request: &Request) -> String {
    let request = request.clone().with_context_version(session.version());
    answer(&session.execute(&request, &mut context()))
}

#[test]
fn the_requests_of_the_fixture_have_their_answers() {
    let rows = rows();
    assert_eq!(rows.len(), 408);
    for row in rows {
        let found = answer_in(&mut session_of(&row), &row.request);
        assert_eq!(found, row.answer, "{}", row.case);
    }
}

// The two notations of `kind 70` and `symbol 9` differ in where a condition
// stands: in the term of the text, and beside the term of the stored function
// value. Their answers are the same at the points of these rows.
#[test]
fn the_answers_are_those_of_the_texts_with_the_values_written_out() {
    let (mut same, mut others) = (0, Vec::new());
    for row in rows() {
        let Some(written) = &row.written else {
            continue;
        };
        let text = answer(&execute(written, &mut context()));
        // The text can say where the error is; the operand with names need not.
        let kind = |answer: &str| match answer.strip_prefix("error | ") {
            Some(error) => String::from(error.split(" | ").next().unwrap()),
            None => String::from(answer),
        };
        if kind(row.answer) == kind(&text) {
            same += 1;
            continue;
        }
        others.push(row.case);
        let mut session = session_of(&row);
        define(&mut session, "result", &row.request);
        for entry in row.values.split("; ") {
            let (point, expected) = entry.split_once(": ").unwrap();
            let at = |input: &str| Request::new("f-subs", "", input).with_operand("binding", point);
            let named = answer_in(&mut session, &at("result"));
            let text = answer(&execute(&at(&written.input), &mut context()));
            assert_eq!(kind(&named), kind(&text), "{} at {point}", row.case);
            let fails = kind(&named) == "OutsideDomain";
            assert_eq!(fails, expected == "none", "{} at {point}", row.case);
        }
    }
    assert_eq!(others, ["kind 70", "symbol 9"]);
    assert_eq!(same, 251);
}

#[test]
fn a_value_that_cannot_stand_in_an_expression_is_unsupported_and_has_no_span() {
    let refused = |row: &Row| row.case.starts_with("refused");
    let rows: Vec<Row> = rows().into_iter().filter(refused).collect();
    assert_eq!(rows.len(), 151);
    for row in rows {
        assert_eq!(row.answer, "error | Unsupported | -", "{}", row.case);
        assert!(row.written.is_none(), "{}", row.case);
    }
}

/// `approx` of `input` at `point`: the text of its ball, `none` where it has no
/// value, and nothing where `approx` does not decide it.
fn approximate(input: &str, point: &str) -> Option<String> {
    let bindings = point.split(',').filter(|binding| !binding.is_empty());
    let request = Request::new("approx", "", input)
        .with_operand("precision", "53")
        .with_operand("scope", "-");
    let request = bindings.fold(request, |request, binding| {
        request.with_operand("binding", binding)
    });
    let line = answer(&execute(&request, &mut context()));
    let fields: Vec<&str> = line.split(" | ").collect();
    match fields[..] {
        ["real-ball", value, ..] => value.split(';').next().map(String::from),
        ["error", "OutsideDomain" | "DivisionByZero", _] => Some(String::from("none")),
        ["state", "Undecided"] | ["error", "ResourceLimit", _] => None,
        _ => panic!("approx {input} at {point}: {line}"),
    }
}

/// The value at `point` of the answer with the fields `fields`: that of its
/// term where its condition holds.
fn value_at(fields: &[&str], point: &str) -> Option<String> {
    match *fields {
        ["term", term] => approximate(term, point),
        ["function-value", term, condition, _] => {
            match approximate(&format!("piecewise({condition}, 1, 0)"), point)?.as_str() {
                "[1, 1]" => approximate(term, point),
                _ => Some(String::from("none")),
            }
        }
        ["real-ball", value, ..] => value.split(';').next().map(String::from),
        _ => panic!("an answer without a value: {fields:?}"),
    }
}

// The values were derived from the texts with the values of the names written out.
// `approx` evaluates no `derivative` and no `substitute` and leaves the points
// of such answers undecided: `tests/fixtures/README.md` says how those were
// checked.
#[test]
fn the_answers_of_the_fixture_have_the_derived_values() {
    let (mut checked, mut undecided) = (0, 0);
    for row in rows().iter().filter(|row| row.values != "-") {
        let fields: Vec<&str> = row.answer.split(" | ").collect();
        for entry in row.values.split("; ") {
            let (point, expected) = entry.split_once(": ").unwrap();
            let expected = match expected {
                "none" => String::from("none"),
                value => format!("[{value}, {value}]"),
            };
            match value_at(&fields, point) {
                Some(found) => {
                    assert_eq!(found, expected, "{} at {point}", row.case);
                    checked += 1;
                }
                None => undecided += 1,
            }
        }
    }
    assert_eq!((checked, undecided), (87, 65));
}

// The value is long and stands at forty places, all in the first operand of the
// `derivative` that binds its symbol.
#[test]
fn a_long_value_at_forty_places_is_read_like_the_text() {
    let poles: Vec<String> = (1..=11).map(|i| format!("1/(x + {i})")).collect();
    let value = poles.join(" + ");
    let sum = |name: &str, x: &str| {
        let parts: Vec<String> = (1..=40).map(|i| format!("{name}*{x}^{i}")).collect();
        parts.join(" + ")
    };
    let mut session = Session::new();
    define(&mut session, "b", &Request::new("simplify", "", &value));
    let input = format!("derivative({}, x, 1)", sum("b", "x"));
    let named = answer_in(&mut session, &Request::new("simplify", "", &input));
    let written = format!(
        "substitute(derivative({}, x_, 1), x_ = x)",
        sum(&format!("({value})"), "x_")
    );
    let text = answer(&execute(
        &Request::new("simplify", "", &written),
        &mut context(),
    ));
    assert_eq!(named, text);
    assert!(text.starts_with("term | substitute(derivative("), "{text}");
}
