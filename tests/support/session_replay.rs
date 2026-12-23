//! The replay of the rows of a vector file in one session.
//!
//! The rows run in their order on the same [`Session`], so a row reads what the
//! rows before it bound, and each names the version that the session has when
//! it runs. A row holds its step, the text that the step must give and the
//! version of the session after it. The caller builds the rows from its file;
//! nothing here knows a file format.

use kalyx::command::serialize;
use kalyx::context::CancelFlag;
use kalyx::session::Session;
use kalyx::{Context, ErrorKind, Limits, Outcome, Request, Result};

/// What a row does.
#[derive(Clone, Debug)]
pub enum Step {
    /// [`Session::execute`] of the request.
    Execute(Request),
    /// [`Session::define`] of the name by the request.
    Define(String, Request),
    /// [`Session::get`] of the name.
    Get(String),
    /// [`Session::remove`] of the name.
    Remove(String),
    /// [`Session::clear`].
    Clear,
}

/// A row of a vector file.
#[derive(Clone, Debug)]
pub struct Row {
    /// The text that a report of a difference names the row by.
    pub label: String,
    /// What the row does; the replay sets the context version of its request.
    pub step: Step,
    /// The text of the result, as [`replay`] states it.
    pub expected: String,
    /// The version of the session after the row.
    pub version: u64,
}

/// Runs `rows` in their order in `session` and returns their number, or the
/// report of the first row whose result or version is another. Each row runs
/// under a new context with `limits`.
///
/// The result of a row is the display text of its value, `missing` for a name
/// without a binding, `true` or `false` for a removal, the number of bindings
/// that a clearing removed, the name of a mathematical state, and for an error
/// the name of its kind, as the output lines write it.
pub fn replay(
    rows: &[Row],
    session: &mut Session,
    limits: Limits,
) -> std::result::Result<usize, String> {
    for row in rows {
        let found = run(&row.step, session, limits);
        if found != row.expected {
            return Err(format!(
                "{}: {found} instead of {}",
                row.label, row.expected
            ));
        }
        if session.version() != row.version {
            return Err(format!(
                "{}: version {} instead of {}",
                row.label,
                session.version(),
                row.version
            ));
        }
    }
    Ok(rows.len())
}

/// The result of `step` in `session` as a text.
fn run(step: &Step, session: &mut Session, limits: Limits) -> String {
    let context = &mut Context::new(limits, CancelFlag::new());
    let version = session.version();
    match step {
        Step::Execute(request) => {
            let request = request.clone().with_context_version(version);
            text(&session.execute(&request, context))
        }
        Step::Define(name, request) => {
            let request = request.clone().with_context_version(version);
            text(&session.define(name, &request, context))
        }
        Step::Get(name) => match session.get(name, version, context) {
            Ok(Some(value)) => typed(value.display(context)),
            Ok(None) => String::from("missing"),
            Err(error) => kind(error.kind()),
        },
        Step::Remove(name) => typed(session.remove(name, version, context)),
        Step::Clear => typed(session.clear(version, context)),
    }
}

/// The result of a typed method as a text.
fn typed<T: ToString>(result: Result<T>) -> String {
    match result {
        Ok(value) => value.to_string(),
        Err(error) => kind(error.kind()),
    }
}

/// The name of `kind`, as the output lines write it.
fn kind(kind: ErrorKind) -> String {
    match kind {
        ErrorKind::Fault(fault) => format!("{fault:?}"),
        other => format!("{other:?}"),
    }
}

/// The field of the line of `outcome` that holds the text of a value, the name
/// of a state or the kind of an error. The line is written under the default
/// limits.
pub fn text(outcome: &Outcome) -> String {
    let context = &mut Context::new(Limits::new(), CancelFlag::new());
    let line = String::from_utf8(serialize(outcome, context).unwrap()).unwrap();
    let fields: Vec<&str> = line.trim_end_matches('\n').split('\t').collect();
    let field = match fields[0] {
        "committed" => 6,
        "answer" => 5,
        _ => 4,
    };
    String::from(fields[field])
}
