//! The kalyx command-line program.
//!
//! The program runs requests of the command entry, for every operation of
//! its dispatch table. Given an operation in its arguments, it runs that one
//! request (argument mode); given no argument, it reads one request from
//! each line of its standard input (line mode), whose optional fifth field
//! holds the operand table. `kalyx repl` starts the interactive session, the
//! program `kalyx-repl` of a crate of its own, in the place of this one. For
//! every request that it runs itself, the program creates a fresh context
//! with the limits of the request, a cancellation flag of its own and, when
//! `--deadline` gives one, a deadline on the monotonic clock, runs
//! [`execute`], and writes the line of the outcome that [`serialize`] gives,
//! whole, to standard output. It writes results in no other form.
//! Diagnostics go to standard error; only there, a place in a line of line
//! mode is given in bytes of the whole line. The exit status says how the run
//! went. The help lists the operations by the metadata of the dispatch
//! table, [`operations`], and argument mode checks by it that a request has
//! every operand that its operation requires.
//!
//! `README.md` shows how to run the program; the command-line forms, the
//! line format and the exit statuses are stated in `docs/semantics.md`.

use std::env::args_os;
use std::env::current_exe;
use std::ffi::OsString;
use std::io::{BufRead, IsTerminal, Write, stderr, stdin, stdout};
#[cfg(unix)]
use std::os::unix::process::CommandExt;
use std::process::{Command, ExitCode};

use kalyx::command::{OperationMeta, RolePresence, operation, operations, serialize};
use kalyx::context::{CancelFlag, Clock, MonotonicClock};
use kalyx::{Context, Error, LimitField, Limits, Outcome, Request, Span, execute};

/// The exit status when every request gave a value or a state, or when the
/// version or the usage text was written as asked.
const SUCCESS: u8 = 0;

/// The exit status when some request ended with an error, or its value has
/// no line under the limits and the deadline of the request.
const REQUEST_FAILED: u8 = 1;

/// The exit status of a usage error: arguments that the program does not
/// accept, or a line of line mode that is not a request.
const USAGE: u8 = 2;

/// The exit status when reading standard input or writing standard output
/// fails, as when the reader of a pipe has closed it, or when `kalyx repl`
/// cannot start the session.
const STREAM_FAILED: u8 = 3;

/// The most fields of a line of line mode.
const LINE_FIELDS: usize = 5;

/// The index of INPUT among the fields of a line.
const INPUT_FIELD: usize = 2;

/// The index of LIMITS among the fields of a line.
const LIMITS_FIELD: usize = 3;

/// The index of OPERANDS among the fields of a line.
const OPERANDS_FIELD: usize = 4;

/// The number of the fields of `Limits`, which the limits of a request may
/// set.
const LIMIT_FIELDS: usize = 9;

/// The index of `max_work` among the fields of `Limits`.
const WORK_FIELD: usize = 0;

/// The usage text, written after a usage error and, with the list of the
/// operations after it, for `--help`.
const USAGE_TEXT: &str = "\
Usage: kalyx [OPTIONS] OPERATION [VARIABLE] INPUT
       kalyx
       kalyx [--limits LIMITS] [--work N] [--deadline DURATION] repl
       kalyx --version
       kalyx --help

With an operation, such as eval INPUT or diff VARIABLE INPUT, runs that one
request; kalyx --help lists the operations. Without arguments, reads one
request from each line of standard input: OPERATION, VARIABLE, INPUT and
optionally LIMITS and OPERANDS, separated by tabs. LIMITS is - or field=value
settings separated by ;, such as max_work=1000;max_depth=32, with work as
another name of max_work. OPERANDS is ROLE=TEXT entries separated by ;, where
TEXT writes a backslash, a ;, a tab, a line feed and a carriage return as \\\\,
\\;, \\t, \\n and \\r. Writes one result line per request to standard output.
With repl, starts an interactive session, the program kalyx-repl, in which the
three options hold for every request; :help in it says what a line may be.

Options, all before the operation; every argument after it is an operand:
  --limits LIMITS      the limits of the request
  --work N             the limit max_work=N, beside the others of --limits
  --deadline DURATION  the time that the request may take, a whole number
                       with a unit: ns, us, ms or s, such as 500ms
  --var NAME           the variable, in place of VARIABLE
  --operand ROLE=TEXT  an operand by its role; may be repeated

Exit status: 0 every request gave a value or a state, 1 a request failed,
2 usage error, 3 reading standard input or writing standard output failed, or
kalyx-repl did not start.
";

/// The program of the interactive session.
const SESSION: &str = "kalyx-repl";

/// The start of the list of the operations in the help.
const OPERATIONS_TEXT: &str = "
Operations, each with its operands: VARIABLE and INPUT follow the name, and a
name in lower case is a role, given with --operand ROLE=TEXT before the
operation, or in the field OPERANDS of a line. [role] may be left out, role...
is given once or more, and [role]... any number of times.
";

/// The usage problem of every invalid value of `--work`, a missing one
/// included.
const INVALID_WORK: &str = "--work needs a whole number of 64 bits, in decimal digits only";

/// The usage problem of every invalid value of `--deadline`, a missing one
/// included.
const INVALID_DEADLINE: &str = "--deadline needs a whole number and a unit, ns, us, ms or s, \
                                such as 500ms, of at most 2^64 - 1 nanoseconds";

/// What the arguments ask the program to do.
#[derive(Debug, PartialEq, Eq)]
enum Invocation {
    /// `--version`: write the name and the version of the package.
    Version,
    /// `--help`: write the usage text and the list of the operations.
    Help,
    /// No argument: line mode.
    Lines,
    /// An operation: argument mode, one request under its limits and, when
    /// `--deadline` gives one, within its time in nanoseconds.
    Single(Box<Request>, Limits, Option<u64>),
    /// `repl`: the interactive session, started with these arguments.
    Session(Vec<String>),
}

/// How the line of one request went.
#[derive(Debug, PartialEq, Eq)]
enum Reply {
    /// The request gave a value or a state, and its line was written.
    Answered,
    /// The request ended with an error, and its error line was written.
    Failed,
    /// The request has no line: the line of its value or state did not fit
    /// the limits of the request, or its deadline passed while the line was
    /// built, so nothing was written.
    Unwritten,
    /// Writing the line failed.
    WriteFailed,
}

/// A problem in a line of line mode and its place: the bytes `start..end` of
/// the line, without its line feed, counted from 0.
#[derive(Debug, PartialEq, Eq)]
struct LineProblem<'a> {
    /// What is wrong.
    problem: &'a str,
    /// The first byte of the place.
    start: usize,
    /// The byte after the place, `start` for an empty one.
    end: usize,
}

impl<'a> LineProblem<'a> {
    fn new(problem: &'a str, start: usize, end: usize) -> Self {
        Self {
            problem,
            start,
            end,
        }
    }

    /// The problem with its place `offset` bytes further on, for a place that
    /// was counted from the start of a field.
    fn shifted(self, offset: usize) -> Self {
        Self::new(
            self.problem,
            self.start.saturating_add(offset),
            self.end.saturating_add(offset),
        )
    }

    /// The diagnostic of the problem in line `number`, without the name of the
    /// program.
    fn diagnostic(&self, number: u64) -> String {
        let Self {
            problem,
            start,
            end,
        } = self;
        format!("line {number}: bytes {start}..{end}: {problem}")
    }
}

/// The result of reading one line of standard input.
#[derive(Debug, PartialEq, Eq)]
enum LineRead {
    /// A line was read, without its line feed.
    Line,
    /// The input has ended, and no byte of a further line was read.
    End,
    /// Reading failed.
    Failed,
}

fn main() -> ExitCode {
    let arguments: Vec<OsString> = args_os().skip(1).collect();
    ExitCode::from(run(arguments))
}

/// Runs the program on `arguments`, the arguments after the program name,
/// and returns its exit status.
fn run(arguments: Vec<OsString>) -> u8 {
    match invocation(arguments) {
        Ok(Invocation::Version) => write_text(&version_text()),
        Ok(Invocation::Help) => write_text(&help_text(operations())),
        Ok(Invocation::Lines) => run_lines(),
        Ok(Invocation::Single(request, limits, timeout)) => run_single(&request, limits, timeout),
        Ok(Invocation::Session(arguments)) => run_session(&arguments),
        Err(problem) => {
            let mut err = stderr().lock();
            // Nothing is left to report a failed write of standard error to.
            let _ = write!(err, "kalyx: {problem}\n\n{USAGE_TEXT}");
            let _ = err.flush();
            USAGE
        }
    }
}

/// The text of `--version`: the name and the version of the package.
fn version_text() -> String {
    let mut text = String::from("kalyx ");
    text.push_str(env!("CARGO_PKG_VERSION"));
    text.push('\n');
    text
}

/// The text of `--help`: the usage text, then two lines for each of
/// `operations`, its name with its operands and its summary.
fn help_text(operations: &[OperationMeta]) -> String {
    let mut text = String::from(USAGE_TEXT);
    text.push_str(OPERATIONS_TEXT);
    for operation in operations {
        text.push_str("  ");
        text.push_str(operation.name());
        if operation.reads_variable() {
            text.push_str(" VARIABLE");
        }
        if operation.reads_input() {
            text.push_str(" INPUT");
        }
        for role in operation.roles() {
            let (before, after) = match role.presence() {
                RolePresence::Optional => (" [", "]"),
                RolePresence::Repeatable => (" [", "]..."),
                RolePresence::RequiredRepeatable => (" ", "..."),
                _ => (" ", ""),
            };
            text.push_str(before);
            text.push_str(role.name());
            text.push_str(after);
        }
        text.push_str("\n      ");
        text.push_str(operation.summary());
        text.push('\n');
    }
    text
}

/// Writes `text` to standard output and returns the exit status.
fn write_text(text: &str) -> u8 {
    let mut out = stdout().lock();
    if write_line(&mut out, text.as_bytes()) {
        SUCCESS
    } else {
        report("cannot write to standard output");
        STREAM_FAILED
    }
}

/// Reads the invocation from `arguments`. This is the only function of the
/// program that reads options, all before the operation: every argument
/// after the operation is an operand, whatever it starts with.
///
/// # Errors
///
/// The usage problem, when an argument is not UTF-8, names an unknown
/// option, or gives an option without a valid value or without an operation;
/// when an option other than `--operand` is repeated, `--work` is given with
/// a `--limits` that sets the same limit, in either order, or `--var` with a
/// variable among the operands; when `repl` is given another option than
/// `--limits`, `--work` and `--deadline`, or an argument after it; when an
/// operation of the dispatch table has no input that it reads, or no operand
/// of a role that it requires; when another operation has no input; when
/// `iter-product` is given any non-empty positional argument; or when any has
/// more than two operands after its name.
fn invocation(arguments: Vec<OsString>) -> Result<Invocation, String> {
    let mut texts = Vec::with_capacity(arguments.len());
    for argument in arguments {
        match argument.into_string() {
            Ok(text) => texts.push(text),
            Err(_) => return Err("an argument is not UTF-8".into()),
        }
    }
    match texts.as_slice() {
        [] => return Ok(Invocation::Lines),
        [only] if only == "--version" => return Ok(Invocation::Version),
        [only] if only == "--help" || only == "-h" => return Ok(Invocation::Help),
        _ => {}
    }
    let mut limits = None;
    let mut work = None;
    let mut timeout = None;
    let mut variable = None;
    let mut operands: Vec<(&str, &str)> = Vec::new();
    let mut rest = texts.as_slice();
    while let [option, after @ ..] = rest
        && option.starts_with('-')
    {
        let value = after.first().map(String::as_str);
        match option.as_str() {
            "--limits" => {
                let spec = value.ok_or("--limits needs a value")?;
                set_once(
                    &mut limits,
                    limits_of(spec)?,
                    "--limits may not be repeated",
                )?;
            }
            "--work" => {
                let units = value.and_then(|text| decimal(text).ok());
                let units = units.ok_or(INVALID_WORK)?;
                set_once(&mut work, units, "--work may not be repeated")?;
            }
            "--deadline" => {
                let nanos = value.and_then(nanoseconds).ok_or(INVALID_DEADLINE)?;
                set_once(&mut timeout, nanos, "--deadline may not be repeated")?;
            }
            "--var" => {
                let name = value.ok_or("--var needs a name")?;
                set_once(&mut variable, name, "--var may not be repeated")?;
            }
            "--operand" => {
                let entry = value.and_then(|text| text.split_once('='));
                let (role, text) = entry.ok_or("--operand needs ROLE=TEXT")?;
                if role.is_empty() {
                    return Err("--operand role must not be empty".into());
                }
                operands.push((role, text));
            }
            _ => return Err("unknown option".into()),
        }
        // Every option above has a value, or the function has returned.
        rest = &after[1..];
    }
    let (mut limits, sets_work) = limits.unwrap_or((Limits::new(), false));
    if let Some(units) = work {
        if sets_work {
            return Err("--work and --limits both set the limit max_work".into());
        }
        limits = limits.with_max_work(units);
    }
    if let [name, after @ ..] = rest
        && name == "repl"
    {
        if variable.is_some() || !operands.is_empty() || !after.is_empty() {
            return Err("repl takes --limits, --work and --deadline before it, no more".into());
        }
        // Every limit is written out, so that the session starts with these
        // whatever its own defaults are.
        let mut startup = vec!["--limits".into(), limits_text(limits)];
        if let Some(nanos) = timeout {
            startup.extend(["--deadline".into(), format!("{nanos}ns")]);
        }
        return Ok(Invocation::Session(startup));
    }
    let request = single(rest, variable, &operands)?;
    Ok(Invocation::Single(Box::new(request), limits, timeout))
}

/// Stores `value`, the value of an option that may be given once, in `slot`.
///
/// # Errors
///
/// `repeated`, when the slot already holds a value.
fn set_once<T>(slot: &mut Option<T>, value: T, repeated: &'static str) -> Result<(), &'static str> {
    match slot.replace(value) {
        Some(_) => Err(repeated),
        None => Ok(()),
    }
}

/// The nanoseconds of `duration`, the decimal digits of a `u64` followed by
/// a unit, `ns`, `us`, `ms` or `s`; `None` for any other text and beyond
/// `u64::MAX` nanoseconds.
fn nanoseconds(duration: &str) -> Option<u64> {
    // `s` ends the other three units, so it comes last.
    for (unit, scale) in [
        ("ns", 1),
        ("us", 1_000),
        ("ms", 1_000_000),
        ("s", 1_000_000_000),
    ] {
        if let Some(digits) = duration.strip_suffix(unit) {
            return decimal(digits).ok()?.checked_mul(scale);
        }
    }
    None
}

/// The request of argument mode for `rest`, the operation and its
/// positional operands, with the variable that `--var` gives and the
/// `operands` that the options give by role. An operation that the dispatch
/// table does not hold needs an input and is otherwise left to the command
/// entry, which rejects it. `iter-product` rejects any non-empty positional
/// argument, requiring its sources as `--operand source=TEXT`, while still
/// accepting `--var`.
fn single(
    rest: &[String],
    variable: Option<&str>,
    operands: &[(&str, &str)],
) -> Result<Request, String> {
    let Some((name, positional)) = rest.split_first() else {
        return Err("an option needs an operation".into());
    };
    let known = operation(name);
    let mut request = match positional {
        [] if known.is_some_and(|known| !known.reads_input()) => {
            Request::new(name, variable.unwrap_or(""), "")
        }
        [] => return Err("the operation needs an input".into()),
        [input] => Request::new(name, variable.unwrap_or(""), input),
        [_, _] if variable.is_some() => {
            return Err("--var and an operand before the input both give the variable".into());
        }
        [variable, input] => Request::new(name, variable, input),
        _ => {
            return Err("too many arguments: an operation takes a variable and an input".into());
        }
    };
    if name == "iter-product" && positional.iter().any(|arg| !arg.is_empty()) {
        return Err(
            "iter-product takes its sources as --operand source=TEXT, not a positional argument"
                .into(),
        );
    }
    if let Some(known) = known {
        check_roles(known, operands)?;
    }
    for &(role, text) in operands {
        request = request.with_operand(role, text);
    }
    Ok(request)
}

/// Checks that `operands` holds each role that `operation` requires.
///
/// # Errors
///
/// The usage problem that names the missing roles.
fn check_roles(operation: &OperationMeta, operands: &[(&str, &str)]) -> Result<(), String> {
    let mut missing = String::new();
    for role in operation.roles() {
        let required = matches!(
            role.presence(),
            RolePresence::Required | RolePresence::RequiredRepeatable
        );
        if required && operands.iter().all(|(given, _)| *given != role.name()) {
            missing.push(' ');
            missing.push_str(role.name());
        }
    }
    if missing.is_empty() {
        return Ok(());
    }
    let mut problem = String::from("the operation ");
    problem.push_str(operation.name());
    problem.push_str(" needs an --operand ROLE=TEXT for each of these roles:");
    problem.push_str(&missing);
    Err(problem)
}

/// The context of one request: its limits, `clock`, a cancellation flag of
/// its own and, with `timeout`, a deadline that many nanoseconds after one
/// reading of `clock`, taken now.
fn context_of(limits: Limits, timeout: Option<u64>, clock: Box<dyn Clock>) -> Context {
    let context = Context::with_observers(limits, clock, Box::new(CancelFlag::new()));
    match timeout {
        Some(nanos) => context.with_timeout(nanos),
        None => context,
    }
}

/// Argument mode: runs `request` under `limits`, and within `timeout`
/// nanoseconds when it is given, and returns the exit status.
fn run_single(request: &Request, limits: Limits, timeout: Option<u64>) -> u8 {
    let mut context = context_of(limits, timeout, Box::new(MonotonicClock::new()));
    let mut out = stdout().lock();
    let reply = respond(request, &mut context, &mut out);
    status_of(&reply, None)
}

/// Starts the interactive session with `arguments`: the program [`SESSION`]
/// beside this one, or, when there is none, the one that `PATH` finds. On Unix
/// it takes the place of this process, so that Ctrl-C reaches it alone, and
/// this function returns only when that fails; elsewhere the function waits
/// for it and returns its exit status.
fn run_session(arguments: &[String]) -> u8 {
    let beside = current_exe().map(|path| path.with_file_name(SESSION));
    let mut command = match beside {
        Ok(path) if path.exists() => Command::new(path),
        _ => Command::new(SESSION),
    };
    command.args(arguments);
    #[cfg(unix)]
    let error = command.exec();
    #[cfg(not(unix))]
    let error = match command.status() {
        // Every status of the session fits; a session that was ended from
        // outside has none.
        Ok(status) => {
            let code = status.code().and_then(|code| u8::try_from(code).ok());
            return code.unwrap_or(STREAM_FAILED);
        }
        Err(error) => error,
    };
    let program = command.get_program().to_string_lossy();
    report(&format!(
        "cannot start {program}: {error}\n\
         The interactive session is a program of its own. Put {SESSION} beside kalyx or on\n\
         PATH; in the source of kalyx, cargo build --release --locked in the directory\n\
         repl builds it."
    ));
    STREAM_FAILED
}

/// Line mode: runs the request of every line of standard input, in order,
/// and returns the exit status, the highest of the statuses of its lines.
/// A failure to read or to write ends the run at once.
fn run_lines() -> u8 {
    let input = stdin();
    if input.is_terminal() {
        report(
            "reading requests from the terminal, one per line: \
             OPERATION<tab>VARIABLE<tab>INPUT[<tab>LIMITS[<tab>OPERANDS]]; \
             end the input with Ctrl-D",
        );
    }
    let mut reader = input.lock();
    let mut out = stdout().lock();
    let mut line = Vec::new();
    let mut number: u64 = 0;
    let mut status = SUCCESS;
    loop {
        match read_line(&mut reader, &mut line) {
            LineRead::Line => {}
            LineRead::End => return status,
            LineRead::Failed => {
                report("cannot read standard input");
                return STREAM_FAILED;
            }
        }
        number = number.saturating_add(1);
        let line_status = run_line(&line, number, &mut out);
        if line_status == STREAM_FAILED {
            return STREAM_FAILED;
        }
        status = status.max(line_status);
    }
}

/// Runs the request of `line`, the line `number` of line mode, writes its
/// line to `out` and returns its exit status. Line mode takes no option, so
/// its requests have no deadline. A line that is not a request has a
/// diagnostic instead; after the line of an error, once it is written, comes
/// the diagnostic of its [place](error_place), if it has one.
fn run_line<W: Write>(line: &[u8], number: u64, out: &mut W) -> u8 {
    match request_of_line(line) {
        Ok((request, limits)) => {
            let mut context = context_of(limits, None, Box::new(MonotonicClock::new()));
            let outcome = execute(&request, &mut context);
            let reply = write_outcome(&outcome, &mut context, out);
            if reply == Reply::Failed
                && let Err(error) = outcome.result()
                && let Some(place) = error_place(line, error)
            {
                report(&place.diagnostic(number));
            }
            status_of(&reply, Some(number))
        }
        Err(problem) => {
            report(&problem.diagnostic(number));
            USAGE
        }
    }
}

/// The exit status of `reply`, after its diagnostic, if it has one, on
/// standard error; `number` is the number of its line in line mode.
fn status_of(reply: &Reply, number: Option<u64>) -> u8 {
    match reply {
        Reply::Answered => SUCCESS,
        Reply::Failed => REQUEST_FAILED,
        Reply::Unwritten => {
            let problem = "the result has no line: writing it did not fit the limits or \
                           the deadline of its request";
            match number {
                Some(number) => report_line(number, problem),
                None => report(problem),
            }
            REQUEST_FAILED
        }
        Reply::WriteFailed => {
            report("cannot write to standard output");
            STREAM_FAILED
        }
    }
}

/// Runs `request` under `context` and [writes](write_outcome) its line to
/// `out`.
fn respond<W: Write>(request: &Request, context: &mut Context, out: &mut W) -> Reply {
    let outcome = execute(request, context);
    write_outcome(&outcome, context, out)
}

/// Writes the line of `outcome`, whose request ran under `context`, to
/// `out`, whole, with one `write!`, then flushes `out`.
///
/// The line is complete before any byte of it is written: the line under
/// `context`, or, when that fails and the outcome is an error, the line
/// under a fresh context with the default limits, a fresh flag and no
/// deadline, the fallback step of the contract of the command entry. A
/// value or a state whose line fails under `context` is never written, so a
/// cancellation, a limit or a deadline leaves the whole line or nothing.
fn write_outcome<W: Write>(outcome: &Outcome, context: &mut Context, out: &mut W) -> Reply {
    let Some(line) = line_of(outcome, context) else {
        return Reply::Unwritten;
    };
    if !write_line(out, &line) {
        return Reply::WriteFailed;
    }
    match outcome.result() {
        Ok(_) => Reply::Answered,
        Err(_) => Reply::Failed,
    }
}

/// The line of `outcome`: under `context`, or under a fresh default context
/// when that fails and the outcome is an error; `None` otherwise.
fn line_of(outcome: &Outcome, context: &mut Context) -> Option<Vec<u8>> {
    match serialize(outcome, context) {
        Ok(line) => Some(line),
        Err(_) => fallback_line(outcome),
    }
}

/// The fallback step: the line of an error outcome under
/// `Context::new(Limits::new(), CancelFlag::new())`. A value or a state is
/// never written again.
fn fallback_line(outcome: &Outcome) -> Option<Vec<u8>> {
    match outcome.result() {
        Err(_) => {
            let mut fresh = Context::new(Limits::new(), CancelFlag::new());
            serialize(outcome, &mut fresh).ok()
        }
        Ok(_) => None,
    }
}

/// Writes `bytes`, one output line of UTF-8 text, to `out` with one
/// `write!` and flushes `out`; whether both succeeded.
fn write_line<W: Write>(out: &mut W, bytes: &[u8]) -> bool {
    let Ok(text) = std::str::from_utf8(bytes) else {
        return false;
    };
    if write!(out, "{text}").is_err() {
        return false;
    }
    out.flush().is_ok()
}

/// Writes `problem` to standard error as a diagnostic of the program.
fn report(problem: &str) {
    let mut err = stderr().lock();
    // Nothing is left to report a failed write of standard error to.
    let _ = writeln!(err, "kalyx: {problem}");
    let _ = err.flush();
}

/// Writes `problem` to standard error as a diagnostic of line `number`.
fn report_line(number: u64, problem: &str) {
    let mut err = stderr().lock();
    // Nothing is left to report a failed write of standard error to.
    let _ = writeln!(err, "kalyx: line {number}: {problem}");
    let _ = err.flush();
}

/// Reads the next line of `reader` into `line`, without its line feed,
/// with `fill_buf` and `consume`. A read of 0 bytes is the end of the
/// input, and the last line may lack its line feed.
fn read_line<R: BufRead>(reader: &mut R, line: &mut Vec<u8>) -> LineRead {
    line.clear();
    let mut started = false;
    loop {
        let (used, ended) = match reader.fill_buf() {
            Ok([]) if started => return LineRead::Line,
            Ok([]) => return LineRead::End,
            Ok(buffer) => take_line_bytes(buffer, line),
            Err(_) => return LineRead::Failed,
        };
        started = true;
        reader.consume(used);
        if ended {
            return LineRead::Line;
        }
    }
}

/// Appends the bytes of `buffer` before its first line feed to `line`;
/// returns the number of bytes used, the line feed included, and whether
/// the line ended.
fn take_line_bytes(buffer: &[u8], line: &mut Vec<u8>) -> (usize, bool) {
    let mut index = 0;
    while index < buffer.len() {
        if buffer[index] == b'\n' {
            line.extend_from_slice(&buffer[..index]);
            return (index + 1, true);
        }
        index += 1;
    }
    line.extend_from_slice(buffer);
    (buffer.len(), false)
}

/// The request and the limits of `line`, a line of line mode without its
/// line feed: up to five fields separated by tabs, the operation, the
/// variable, the input, the limits and the operands by role, of which the
/// missing ones are empty.
///
/// # Errors
///
/// The first problem of a line that is not a request: it is not UTF-8, has
/// more than five fields, its limits are not valid, or, from left to right,
/// its operands are not.
fn request_of_line(line: &[u8]) -> Result<(Request, Limits), LineProblem<'static>> {
    let fields = line_fields(line)?;
    let field = |index: usize| fields.get(index).copied().unwrap_or("");
    let (limits, _) = limits_of(field(LIMITS_FIELD)).map_err(|problem| {
        LineProblem::new(problem, 0, field(LIMITS_FIELD).len())
            .shifted(field_start(&fields, LIMITS_FIELD))
    })?;
    let request = Request::new(field(0), field(1), field(INPUT_FIELD));
    let request = with_operands(request, field(OPERANDS_FIELD))
        .map_err(|problem| problem.shifted(field_start(&fields, OPERANDS_FIELD)))?;
    Ok((request, limits))
}

/// The fields of `line`, one to five, separated by tabs; one carriage return
/// at the end of the line is dropped.
///
/// # Errors
///
/// The problem of a line that is not UTF-8, at its first invalid bytes, or
/// that has more fields, from the sixth on.
fn line_fields(line: &[u8]) -> Result<Vec<&str>, LineProblem<'static>> {
    let bytes = match line {
        [rest @ .., b'\r'] => rest,
        _ => line,
    };
    let text = std::str::from_utf8(bytes).map_err(|error| {
        let start = error.valid_up_to();
        let end = match error.error_len() {
            Some(length) => start.saturating_add(length),
            None => bytes.len(),
        };
        LineProblem::new("the line is not UTF-8", start, end)
    })?;
    // The part after the fifth tab, if there is one, is not split further.
    let fields: Vec<&str> = text.splitn(LINE_FIELDS + 1, '\t').collect();
    match fields.get(LINE_FIELDS) {
        Some(rest) => Err(LineProblem::new(
            "the line has more than five fields",
            text.len() - rest.len(),
            text.len(),
        )),
        None => Ok(fields),
    }
}

/// The byte of the line at which its field `index` starts, where `fields`
/// are the fields of the line.
fn field_start(fields: &[&str], index: usize) -> usize {
    let before = fields.iter().take(index);
    before.map(|field| field.len().saturating_add(1)).sum()
}

/// `request` with the operands of `field`, the fifth field of a line: none
/// when it is empty, otherwise the entries `ROLE=TEXT` separated by `;`, in
/// their order.
///
/// # Errors
///
/// The first problem of the field, with its place in the field: that of
/// [`entry_role`] or of [`text_character`].
fn with_operands(mut request: Request, field: &str) -> Result<Request, LineProblem<'static>> {
    if field.is_empty() {
        return Ok(request);
    }
    let mut at = 0;
    loop {
        let (role, mut end) = entry_role(field, at)?;
        let mut text = String::new();
        while let Some((character, after)) = text_character(field, end)? {
            text.push(character);
            end = after;
        }
        request = request.with_operand(role, &text);
        if end == field.len() {
            return Ok(request);
        }
        // `end` is the byte of the `;` that ends the entry.
        at = end.saturating_add(1);
    }
}

/// The role of the entry of `field` at the byte `at`, up to its first `=`,
/// and the byte after that `=`, at which its text starts.
///
/// # Errors
///
/// The problem of an entry that is empty or has no `=`, at the entry, of an
/// empty role, at the `=` before which it is missing, or of a role with a
/// `\`, at that byte.
fn entry_role(field: &str, at: usize) -> Result<(&str, usize), LineProblem<'static>> {
    let rest = &field[at..];
    let length = rest.find(['=', ';', '\\']).unwrap_or(rest.len());
    let end = at.saturating_add(length);
    let after = end.saturating_add(1);
    match rest.as_bytes().get(length) {
        Some(b'=') if length == 0 => Err(LineProblem::new("an operand has an empty role", at, at)),
        Some(b'=') => Ok((&rest[..length], after)),
        Some(b'\\') => Err(LineProblem::new(
            "the role of an operand holds a backslash",
            end,
            after,
        )),
        _ if length == 0 => Err(LineProblem::new("an operand is empty", at, at)),
        _ => Err(LineProblem::new("an operand has no `=`", at, end)),
    }
}

/// The character of a text that `field` writes at the byte `at`, with the
/// byte after it, or `None` at the end of the text, a `;` or the end of the
/// field.
///
/// # Errors
///
/// The problem of a `\` that ends the field or that starts none of the five
/// escapes, at the `\` and the character after it.
fn text_character(field: &str, at: usize) -> Result<Option<(char, usize)>, LineProblem<'static>> {
    let mut rest = field[at..].chars();
    let Some(first) = rest.next().filter(|first| *first != ';') else {
        return Ok(None);
    };
    let after = at.saturating_add(first.len_utf8());
    if first != '\\' {
        return Ok(Some((first, after)));
    }
    let Some(escaped) = rest.next() else {
        return Err(LineProblem::new("a backslash ends the operands", at, after));
    };
    let after = after.saturating_add(escaped.len_utf8());
    let character = match escaped {
        '\\' | ';' => escaped,
        't' => '\t',
        'n' => '\n',
        'r' => '\r',
        _ => return Err(LineProblem::new("an unknown escape", at, after)),
    };
    Ok(Some((character, after)))
}

/// The message of `error`, the error of the request of `line`, with the bytes
/// of the line that its span stands for; `None` when the error has no span or
/// the line has no fifth field.
///
/// The span counts bytes of the operand that the entry frame of the error
/// names. That holds for an error with a nested frame too: only those of
/// `ineq` have a span, and the text that `ineq` reads there is that whole
/// operand.
fn error_place<'a>(line: &[u8], error: &'a Error) -> Option<LineProblem<'a>> {
    let span = error.span()?;
    let fields = line_fields(line).ok()?;
    let operands = fields.get(OPERANDS_FIELD)?;
    let operand = error
        .frames()
        .first()
        .map_or(0, |entry| entry.operand_index());
    let (field, start, end) = if operand == 0 {
        (INPUT_FIELD, span.start(), span.end())
    } else {
        let (start, end) = operand_place(operands, operand, span)?;
        (OPERANDS_FIELD, start, end)
    };
    Some(LineProblem::new(error.message(), start, end).shifted(field_start(&fields, field)))
}

/// The bytes of `field`, the fifth field of a line, that write the bytes
/// `span` of the text of its entry `operand`, counted from 1; `None` when it
/// has no such entry.
fn operand_place(field: &str, operand: u64, span: Span) -> Option<(usize, usize)> {
    let (_, mut text) = entry_role(field, 0).ok()?;
    for _ in 1..operand {
        // The end of the text is the `;` before the next entry.
        let next = text_place(field, text, usize::MAX)?.saturating_add(1);
        if next > field.len() {
            return None;
        }
        (_, text) = entry_role(field, next).ok()?;
    }
    Some((
        text_place(field, text, span.start())?,
        text_place(field, text, span.end())?,
    ))
}

/// The byte of `field` at which it writes the byte `offset` of the text that
/// starts at its byte `text`, or at which that text ends when it is shorter.
fn text_place(field: &str, text: usize, offset: usize) -> Option<usize> {
    let mut place = text;
    let mut read = 0;
    while read < offset
        && let Some((character, after)) = text_character(field, place).ok()?
    {
        read = read.saturating_add(character.len_utf8());
        place = after;
    }
    Some(place)
}

/// The limits that `spec` gives, and whether it sets `max_work`: the
/// default limits for `-` or the empty text, otherwise the defaults with the
/// `field=value` settings of `spec`, separated by `;`, applied. This is the
/// format of the `limits` column of the answer vectors, with `work` as
/// another name of `max_work`.
///
/// # Errors
///
/// The problem of a setting without `=`, of an unknown field of `Limits`, of
/// a field set twice, under either name, or of a value that is not the
/// decimal digits of a `u64`.
fn limits_of(spec: &str) -> Result<(Limits, bool), &'static str> {
    if spec.is_empty() || spec == "-" {
        Ok((Limits::new(), false))
    } else {
        apply_settings(spec)
    }
}

/// The default limits with the settings of `spec` applied, and whether one
/// of them sets `max_work`.
fn apply_settings(spec: &str) -> Result<(Limits, bool), &'static str> {
    let bytes = spec.as_bytes();
    let mut limits = Limits::new();
    let mut seen = [false; LIMIT_FIELDS];
    let mut start = 0;
    let mut index = 0;
    while index <= bytes.len() {
        if index == bytes.len() || bytes[index] == b';' {
            let (changed, field) = apply_setting(limits, &spec[start..index])?;
            if seen[field] {
                return Err("a limit is set twice");
            }
            seen[field] = true;
            limits = changed;
            start = index + 1;
        }
        index += 1;
    }
    Ok((limits, seen[WORK_FIELD]))
}

/// The text of `limits` that [`limits_of`] reads back, with every field.
fn limits_text(limits: Limits) -> String {
    let setting = |field: &LimitField| format!("{}={}", field.name(), limits.get(*field));
    let settings: Vec<String> = LimitField::ALL.iter().map(setting).collect();
    settings.join(";")
}

/// `limits` with the setting `field=value` applied, and the index of the
/// field.
fn apply_setting(limits: Limits, setting: &str) -> Result<(Limits, usize), &'static str> {
    let Some((name, digits)) = setting.split_once('=') else {
        return Err("a limit setting has no `=`");
    };
    let value = decimal(digits)?;
    match name {
        "max_work" | "work" => Ok((limits.with_max_work(value), WORK_FIELD)),
        "max_input_bytes" => Ok((limits.with_max_input_bytes(value), 1)),
        "max_output_bytes" => Ok((limits.with_max_output_bytes(value), 2)),
        "max_depth" => Ok((limits.with_max_depth(value), 3)),
        "max_nodes" => Ok((limits.with_max_nodes(value), 4)),
        "max_storage_bytes" => Ok((limits.with_max_storage_bytes(value), 5)),
        "max_integer_bits" => Ok((limits.with_max_integer_bits(value), 6)),
        "max_exponent" => Ok((limits.with_max_exponent(value), 7)),
        "max_frames" => Ok((limits.with_max_frames(value), 8)),
        _ => Err("unknown limit: a limit is a field of Limits, such as max_work"),
    }
}

/// The `u64` that `digits` writes in decimal: one or more ASCII digits,
/// without a sign.
fn decimal(digits: &str) -> Result<u64, &'static str> {
    let bytes = digits.as_bytes();
    if bytes.is_empty() {
        return Err("a limit has no value");
    }
    let mut value: u64 = 0;
    let mut index = 0;
    while index < bytes.len() {
        let byte = bytes[index];
        if !byte.is_ascii_digit() {
            return Err("a limit value is not decimal digits");
        }
        value = match append_digit(value, u64::from(byte - b'0')) {
            Some(value) => value,
            None => return Err("a limit value does not fit in 64 bits"),
        };
        index += 1;
    }
    Ok(value)
}

/// `value` with the decimal digit `digit` appended, or `None` beyond
/// `u64::MAX`.
fn append_digit(value: u64, digit: u64) -> Option<u64> {
    match value.checked_mul(10) {
        Some(tens) => tens.checked_add(digit),
        None => None,
    }
}

#[cfg(test)]
mod tests {
    use std::io::BufReader;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicU64, Ordering};

    use kalyx::ErrorKind;
    use kalyx::context::CancelProbe;

    use super::*;

    /// A writer that records each call of `write` and each flush.
    #[derive(Default)]
    struct Recorder {
        writes: Vec<Vec<u8>>,
        flushes: usize,
    }

    impl Write for Recorder {
        fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
            self.writes.push(buf.to_vec());
            Ok(buf.len())
        }

        fn flush(&mut self) -> std::io::Result<()> {
            self.flushes += 1;
            Ok(())
        }
    }

    /// A writer whose reader has gone, as a closed pipe.
    struct Closed;

    impl Write for Closed {
        fn write(&mut self, _: &[u8]) -> std::io::Result<usize> {
            Err(std::io::Error::from(std::io::ErrorKind::BrokenPipe))
        }

        fn flush(&mut self) -> std::io::Result<()> {
            Err(std::io::Error::from(std::io::ErrorKind::BrokenPipe))
        }
    }

    /// A writer that takes every write but fails to flush, as a pipe whose
    /// reader goes away before the buffered line reaches it.
    struct FlushFails;

    impl Write for FlushFails {
        fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
            Ok(buf.len())
        }

        fn flush(&mut self) -> std::io::Result<()> {
            Err(std::io::Error::from(std::io::ErrorKind::BrokenPipe))
        }
    }

    /// A probe that reports a cancellation from its poll number `at` on,
    /// counting from 0.
    struct CancelAt {
        at: u64,
        polls: u64,
    }

    impl CancelProbe for CancelAt {
        fn is_cancelled(&mut self) -> bool {
            let cancelled = self.polls >= self.at;
            self.polls += 1;
            cancelled
        }

        fn fork(&self) -> Box<dyn CancelProbe> {
            Box::new(Self {
                at: self.at,
                polls: self.polls,
            })
        }
    }

    /// A context with the default limits whose probe reports a
    /// cancellation from its poll number `at` on.
    fn cancelled_at(at: u64) -> Context {
        Context::with_observers(
            Limits::new(),
            Box::new(MonotonicClock::new()),
            Box::new(CancelAt { at, polls: 0 }),
        )
    }

    /// A clock whose reading the test holds: each reading adds `step` to the
    /// next one, so that a step of 0 stops the clock.
    #[derive(Clone)]
    struct TestClock {
        next: Arc<AtomicU64>,
        step: u64,
    }

    impl TestClock {
        fn new(start: u64, step: u64) -> Self {
            Self {
                next: Arc::new(AtomicU64::new(start)),
                step,
            }
        }

        /// The next reading, without taking it.
        fn next(&self) -> u64 {
            self.next.load(Ordering::Relaxed)
        }
    }

    impl Clock for TestClock {
        fn now(&mut self) -> u64 {
            self.next.fetch_add(self.step, Ordering::Relaxed)
        }

        fn fork(&self) -> Box<dyn Clock> {
            Box::new(self.clone())
        }
    }

    /// The reply to `request` under the default limits and `timeout` on
    /// `clock`, with what it wrote.
    fn respond_on(clock: &TestClock, request: &Request, timeout: u64) -> (Reply, Recorder) {
        let mut out = Recorder::default();
        let mut context = context_of(Limits::new(), Some(timeout), Box::new(clock.clone()));
        let reply = respond(request, &mut context, &mut out);
        (reply, out)
    }

    /// The line of `request` that the library gives under `limits`, with the
    /// fallback step, computed without the program.
    fn library_line(request: &Request, limits: Limits) -> Option<Vec<u8>> {
        let mut context = Context::new(limits, CancelFlag::new());
        let outcome = execute(request, &mut context);
        match serialize(&outcome, &mut context) {
            Ok(line) => Some(line),
            Err(_) if outcome.result().is_err() => serialize(
                &outcome,
                &mut Context::new(Limits::new(), CancelFlag::new()),
            )
            .ok(),
            Err(_) => None,
        }
    }

    /// Whether `bytes` is one whole line: it ends with its only line feed.
    fn is_whole_line(bytes: &[u8]) -> bool {
        bytes.last() == Some(&b'\n') && bytes.iter().filter(|&&byte| byte == b'\n').count() == 1
    }

    #[test]
    fn a_request_writes_its_line_with_one_write_and_a_flush() {
        let request = Request::new("expand", "x", "(x + 1)^2");
        let mut out = Recorder::default();
        let reply = respond(
            &request,
            &mut Context::new(Limits::new(), CancelFlag::new()),
            &mut out,
        );
        assert_eq!(reply, Reply::Answered);
        assert_eq!(out.writes, [b"value\t0\t0\t0\t1 + 2*x + x^2\n".to_vec()]);
        assert_eq!(out.flushes, 1);
    }

    #[test]
    fn a_cancelled_request_writes_its_error_line_whole() {
        let flag = CancelFlag::new();
        flag.cancel();
        let request = Request::new("eval", "x", "1/3 + 1/6");
        let mut out = Recorder::default();
        let reply = respond(&request, &mut Context::new(Limits::new(), flag), &mut out);
        assert_eq!(reply, Reply::Failed);
        assert_eq!(out.writes.len(), 1);
        assert!(out.writes[0].starts_with(b"error\t0\t0\t0\tCancelled\t"));
        assert!(is_whole_line(&out.writes[0]));
    }

    #[test]
    fn a_cancellation_at_any_charge_point_leaves_the_whole_line_or_nothing() {
        let request = Request::new("expand", "x", "(x + 1)^5");
        let value = b"value\t0\t0\t0\t1 + 5*x + 10*x^2 + 10*x^3 + 5*x^4 + x^5\n";
        let (mut errors, mut unwritten) = (0, 0);
        let mut at = 0;
        loop {
            assert!(at < 100_000, "the request never completed");
            let mut out = Recorder::default();
            let reply = respond(&request, &mut cancelled_at(at), &mut out);
            match reply {
                Reply::Answered => {
                    assert_eq!(out.writes, [value.to_vec()]);
                    break;
                }
                Reply::Failed => {
                    // Cancelled during the work: the error line, whole, from
                    // the fallback step.
                    assert_eq!(out.writes.len(), 1);
                    assert!(out.writes[0].starts_with(b"error\t0\t0\t0\tCancelled\t"));
                    assert!(is_whole_line(&out.writes[0]));
                    errors += 1;
                }
                Reply::Unwritten => {
                    // Cancelled while the value line was built: nothing.
                    assert!(out.writes.is_empty());
                    assert_eq!(out.flushes, 0);
                    unwritten += 1;
                }
                Reply::WriteFailed => panic!("the recorder never fails"),
            }
            at += 1;
        }
        assert!(errors > 0, "no cancellation fell into the work");
        assert!(unwritten > 0, "no cancellation fell into the line");
    }

    #[test]
    fn a_deadline_that_passes_ends_the_request_on_a_fake_clock() {
        let request = Request::new("eval", "", "1/3 + 1/6");
        // The clock stands still, and a reading equal to the deadline has
        // reached it; or it moves past the deadline after the one reading
        // that the context takes to set it.
        for (step, timeout) in [(0, 0), (1, 0), (1, 1), (1_000, 999)] {
            let clock = TestClock::new(5_000, step);
            let (reply, out) = respond_on(&clock, &request, timeout);
            assert_eq!(reply, Reply::Failed, "{step} {timeout}");
            assert_eq!(status_of(&reply, None), REQUEST_FAILED);
            // The line fails under the expired context, so it comes from the
            // fallback step, whole.
            assert_eq!(out.writes.len(), 1);
            assert!(out.writes[0].starts_with(b"error\t0\t0\t0\tDeadlineExceeded\t"));
            assert!(is_whole_line(&out.writes[0]));
            assert_eq!(out.flushes, 1);
        }
    }

    #[test]
    fn a_deadline_that_does_not_pass_keeps_the_value_on_a_fake_clock() {
        let request = Request::new("eval", "", "1/3 + 1/6");
        for (step, timeout) in [(0, 1), (1, 1_000_000), (1, u64::MAX)] {
            let clock = TestClock::new(5_000, step);
            let (reply, out) = respond_on(&clock, &request, timeout);
            assert_eq!(reply, Reply::Answered, "{step} {timeout}");
            assert_eq!(out.writes, [b"value\t0\t0\t0\t1/2\n".to_vec()]);
        }
        // A context takes one reading to set a deadline and none without one.
        let clock = TestClock::new(5_000, 1);
        let _ = context_of(Limits::new(), Some(7), Box::new(clock.clone()));
        assert_eq!(clock.next(), 5_001);
        let _ = context_of(Limits::new(), None, Box::new(clock.clone()));
        assert_eq!(clock.next(), 5_001);
    }

    #[test]
    fn a_deadline_keeps_the_limits_of_the_request() {
        let request = Request::new("expand", "x", "(x + 1)^3");
        let limits = Limits::new().with_max_work(1);
        let clock = TestClock::new(5_000, 1);
        let mut context = context_of(limits, Some(u64::MAX), Box::new(clock));
        let mut out = Recorder::default();
        let reply = respond(&request, &mut context, &mut out);
        assert_eq!(reply, Reply::Failed);
        let expected = library_line(&request, limits).unwrap();
        assert!(expected.starts_with(b"error\t0\t0\t0\tResourceLimit\t"));
        assert_eq!(out.writes, [expected]);
    }

    #[test]
    fn a_value_whose_deadline_passes_while_its_line_is_written_has_no_line() {
        let request = Request::new("expand", "x", "(x + 1)^20");
        // The readings, counted from 0, that setting the deadline and the
        // work take: the next one falls into the line.
        let clock = TestClock::new(0, 1);
        let mut context = context_of(Limits::new(), Some(u64::MAX), Box::new(clock.clone()));
        let outcome = execute(&request, &mut context);
        assert!(outcome.result().is_ok());
        let in_line = clock.next();
        assert!(serialize(&outcome, &mut context).is_ok());
        let after = clock.next();
        assert!(after > in_line, "the line reads no clock");

        // The deadline is reached by the first reading of the line: the
        // value is there, but neither its line nor another one is written.
        let (reply, out) = respond_on(&TestClock::new(0, 1), &request, in_line);
        assert_eq!(reply, Reply::Unwritten);
        assert!(out.writes.is_empty());
        assert_eq!(out.flushes, 0);
        assert_eq!(status_of(&reply, None), REQUEST_FAILED);

        // One reading earlier it ends the work, with an error line; after the
        // last reading of the line it changes nothing.
        let (reply, out) = respond_on(&TestClock::new(0, 1), &request, in_line - 1);
        assert_eq!(reply, Reply::Failed);
        assert!(out.writes[0].starts_with(b"error\t0\t0\t0\tDeadlineExceeded\t"));
        let (reply, out) = respond_on(&TestClock::new(0, 1), &request, after);
        assert_eq!(reply, Reply::Answered);
        assert_eq!(out.writes, [library_line(&request, Limits::new()).unwrap()]);
    }

    #[test]
    fn a_value_whose_line_exceeds_its_limits_is_not_written() {
        let request = Request::new("eval", "x", "1/3 + 1/6");
        let limits = Limits::new().with_max_output_bytes(5);
        let mut out = Recorder::default();
        let reply = respond(
            &request,
            &mut Context::new(limits, CancelFlag::new()),
            &mut out,
        );
        assert_eq!(reply, Reply::Unwritten);
        assert!(out.writes.is_empty());
        assert_eq!(library_line(&request, limits), None);
    }

    #[test]
    fn an_error_whose_line_exceeds_its_limits_takes_the_fallback_step() {
        let request = Request::new("eval", "x", "0*(1/0)");
        let limits = Limits::new().with_max_output_bytes(5);
        let mut out = Recorder::default();
        let reply = respond(
            &request,
            &mut Context::new(limits, CancelFlag::new()),
            &mut out,
        );
        assert_eq!(reply, Reply::Failed);
        let expected = library_line(&request, limits).unwrap();
        assert!(expected.starts_with(b"error\t0\t0\t0\tDivisionByZero\t3..6\t"));
        assert_eq!(out.writes, [expected]);
    }

    #[test]
    fn a_failed_write_is_reported_and_never_panics() {
        let request = Request::new("eval", "x", "1");
        let mut context = Context::new(Limits::new(), CancelFlag::new());
        assert_eq!(
            respond(&request, &mut context, &mut Closed),
            Reply::WriteFailed
        );
        assert_eq!(status_of(&Reply::WriteFailed, None), STREAM_FAILED);
        // A line that is written but cannot be flushed fails as well.
        let mut context = Context::new(Limits::new(), CancelFlag::new());
        assert_eq!(
            respond(&request, &mut context, &mut FlushFails),
            Reply::WriteFailed
        );
    }

    #[test]
    fn replies_map_to_exit_statuses() {
        assert_eq!(status_of(&Reply::Answered, None), SUCCESS);
        assert_eq!(status_of(&Reply::Failed, Some(1)), REQUEST_FAILED);
        assert_eq!(status_of(&Reply::Unwritten, Some(2)), REQUEST_FAILED);
        assert_eq!(status_of(&Reply::WriteFailed, Some(3)), STREAM_FAILED);
    }

    /// The lines that `read_line` reads from `input` through a buffer of
    /// `capacity` bytes.
    fn read_all(input: &[u8], capacity: usize) -> Vec<Vec<u8>> {
        let mut reader = BufReader::with_capacity(capacity, input);
        let mut line = Vec::new();
        let mut lines = Vec::new();
        loop {
            match read_line(&mut reader, &mut line) {
                LineRead::Line => lines.push(line.clone()),
                LineRead::End => return lines,
                LineRead::Failed => panic!("reading a slice never fails"),
            }
        }
    }

    #[test]
    fn lines_are_read_with_or_without_a_last_line_feed() {
        for capacity in [1, 2, 3, 64] {
            let expected = [b"eval".to_vec(), b"".to_vec(), b"x\ty".to_vec()];
            assert_eq!(read_all(b"eval\n\nx\ty\n", capacity), expected);
            assert_eq!(read_all(b"eval\n\nx\ty", capacity), expected);
            assert!(read_all(b"", capacity).is_empty());
            assert_eq!(read_all(b"\n", capacity), [Vec::<u8>::new()]);
        }
    }

    #[test]
    fn a_line_holds_up_to_five_fields_and_the_missing_ones_are_empty() {
        let (request, limits) = request_of_line(b"expand\tx\t(x+1)^2\tmax_work=9").unwrap();
        assert_eq!(request, Request::new("expand", "x", "(x+1)^2"));
        assert_eq!(limits, Limits::new().with_max_work(9));
        let (request, limits) = request_of_line(b"diff\tt\tt^3\r").unwrap();
        assert_eq!(request, Request::new("diff", "t", "t^3"));
        assert_eq!(limits, Limits::new());
        let (request, _) = request_of_line(b"eval").unwrap();
        assert_eq!(request, Request::new("eval", "", ""));
        let (request, _) = request_of_line(b"").unwrap();
        assert_eq!(request, Request::new("", "", ""));
        let (request, limits) = request_of_line(b"eval\t\t1 + 2\t").unwrap();
        assert_eq!(request, Request::new("eval", "", "1 + 2"));
        assert_eq!(limits, Limits::new());
        // The limits of a line have the format of `--limits`, with its alias.
        let (_, limits) = request_of_line(b"eval\t\t1\twork=9;max_depth=4").unwrap();
        assert_eq!(limits, Limits::new().with_max_work(9).with_max_depth(4));
        // A line takes no option: its first field is the operation.
        let (request, limits) = request_of_line(b"--deadline\t1s\teval").unwrap();
        assert_eq!(request, Request::new("--deadline", "1s", "eval"));
        assert_eq!(limits, Limits::new());
    }

    #[test]
    fn a_line_that_is_not_a_request_is_rejected() {
        assert!(request_of_line(b"eval\tx\t1\t-\textra").is_err());
        assert!(request_of_line(b"eval\tx\t\xff").is_err());
        assert!(request_of_line(b"eval\tx\t1\tmax_wrk=1").is_err());
        assert!(request_of_line(b"eval\tx\t1\twork=1;max_work=1").is_err());
    }

    /// The operands by role of a request, each its role and its text.
    type Operands = &'static [(&'static str, &'static str)];

    /// A place in a line or in an operand: its first byte and the byte after it.
    type Place = (usize, usize);

    /// Lines that are requests, each with the exit status of its request and
    /// the operands by role that it holds.
    const READ_LINES: [(&[u8], u8, Operands); 13] = [
        (b"gcd\tx\tx^2 - 1\t\tright=x - 1", 0, &[("right", "x - 1")]),
        (b"gcd\tx\tx^2 - 1\t-\tright=x - 1", 0, &[("right", "x - 1")]),
        (
            b"gcd\tx\tx^2 - 1\tmax_work=100000\tright=x - 1",
            0,
            &[("right", "x - 1")],
        ),
        (b"gcd\tx\tx^2 - 1\t", 1, &[]),
        (b"gcd\tx\tx^2 - 1\t\t", 1, &[]),
        (b"eval\t\t1 + 2\t\t", 0, &[]),
        (
            b"subs\t\tx - y\t\tbinding=x = y;binding=y = x",
            0,
            &[("binding", "x = y"), ("binding", "y = x")],
        ),
        (
            b"gcd\tx\tx^2 - 1\t\tright=x - 1;right=",
            1,
            &[("right", "x - 1"), ("right", "")],
        ),
        (
            b"eval\t\t1\t\ta=\\\\\\;\\t\\n\\r=",
            1,
            &[("a", "\\;\t\n\r=")],
        ),
        (b"gcd\tx\tx^2 - 1\t\t right=x", 1, &[(" right", "x")]),
        (
            b"gcd\tx\tx^2 - 1\t\tright=x - 1\r",
            0,
            &[("right", "x - 1")],
        ),
        (
            b"gcd\tx\tx^2 - 1\t\tright=x - 1\r\r",
            0,
            &[("right", "x - 1\r")],
        ),
        (
            b"ask\t\tx\t\tproperty=positive;scope=x: positive",
            0,
            &[("property", "positive"), ("scope", "x: positive")],
        ),
    ];

    /// Lines that are not requests, each with its problem and the place of it.
    const MALFORMED_LINES: [(&[u8], &str, Place); 23] = [
        (b"gcd\tx\tx^2 - 1\t\t;", "an operand is empty", (15, 15)),
        (
            b"gcd\tx\tx^2 - 1\t\t;right=x",
            "an operand is empty",
            (15, 15),
        ),
        (
            b"gcd\tx\tx^2 - 1\t\tright=x;",
            "an operand is empty",
            (23, 23),
        ),
        (
            b"gcd\tx\tx^2 - 1\t\tright=x;;right=y",
            "an operand is empty",
            (23, 23),
        ),
        (
            b"gcd\tx\tx^2 - 1\t\tright",
            "an operand has no `=`",
            (15, 20),
        ),
        (
            b"gcd\tx\tx^2 - 1\t\tright=x;scope",
            "an operand has no `=`",
            (23, 28),
        ),
        (
            b"gcd\tx\tx^2 - 1\t\t=x",
            "an operand has an empty role",
            (15, 15),
        ),
        (
            b"gcd\tx\tx^2 - 1\t\tri\\ght=x",
            "the role of an operand holds a backslash",
            (17, 18),
        ),
        (
            b"gcd\tx\tx^2 - 1\t\ta\\;b=x",
            "the role of an operand holds a backslash",
            (16, 17),
        ),
        (
            b"gcd\tx\tx^2 - 1\t\tright=x\\",
            "a backslash ends the operands",
            (22, 23),
        ),
        (
            b"gcd\tx\tx^2 - 1\t\tright=x\\\r",
            "a backslash ends the operands",
            (22, 23),
        ),
        (
            b"gcd\tx\tx^2 - 1\t\tright=\\x",
            "an unknown escape",
            (21, 23),
        ),
        (
            b"gcd\tx\tx^2 - 1\t\tright=\\=",
            "an unknown escape",
            (21, 23),
        ),
        (
            b"gcd\tx\tx^2 - 1\t\tright=\\\xc3\xa9",
            "an unknown escape",
            (21, 24),
        ),
        (
            b"gcd\tx\tx^2 - 1\t\tright=x\\\ty",
            "the line has more than five fields",
            (24, 25),
        ),
        (
            b"gcd\tx\tx^2 - 1\t\tright=x\t",
            "the line has more than five fields",
            (23, 23),
        ),
        (
            b"gcd\tx\tx^2 - 1\t\tright=x\ta\tb",
            "the line has more than five fields",
            (23, 26),
        ),
        (
            b"eval\tx\t1\tfoo=1",
            "unknown limit: a limit is a field of Limits, such as max_work",
            (9, 14),
        ),
        (
            b"gcd\tx\tx^2 - 1\tmax_work=1x\tright",
            "a limit value is not decimal digits",
            (14, 25),
        ),
        (
            b"gcd\tx\tx^2 - 1\t\tright=\xff",
            "the line is not UTF-8",
            (21, 22),
        ),
        (
            b"gcd\tx\tx^2 - 1\t\tright=x\xe2\x82",
            "the line is not UTF-8",
            (22, 24),
        ),
        (b"eval\tx\t\xff\t\ta\tb", "the line is not UTF-8", (7, 8)),
        (
            b"gcd\tx\tx^2 - 1\tbogus\tright=x\ty",
            "the line has more than five fields",
            (28, 29),
        ),
    ];

    /// Lines whose requests end with an error that has a place in the line, each
    /// with the operand that the error is in, the span of the error in that
    /// operand and the place in the line.
    const PLACED_LINES: [(&[u8], u64, Place, Place); 14] = [
        (b"gcd\tx\tx^2 - 1\t\tright=x \\\\ 2", 1, (2, 3), (23, 25)),
        (
            b"gcd\tx\tx^2 - 1\t\tright=x + \xc3\xa9",
            1,
            (4, 6),
            (25, 27),
        ),
        (b"gcd\tx\tx^2 - 1\t\tright=", 1, (0, 0), (21, 21)),
        (b"gcd\tx\tx + 1/0\t\tright=x", 0, (4, 7), (10, 13)),
        (b"gcd\tx\tx^2 - 1\t\tright=x + (1", 1, (6, 6), (27, 27)),
        (b"fexpr\t\tsin(x)\t\tscope=x:\\tfoo", 1, (3, 6), (25, 28)),
        (
            b"subs\t\tx + y\t\tbinding=x = 1;binding=y = 1/0",
            2,
            (4, 7),
            (39, 42),
        ),
        (b"rel-and\tx\tx <= 1/0\t\tright=x > 0", 0, (5, 8), (15, 18)),
        (b"rel-and\tx\tx <= 1\t\tright=x > 1/0", 1, (4, 7), (28, 31)),
        (
            b"gcd\tx\tx^2 - 1\tmax_work=20\tright=x - 1",
            0,
            (0, 1),
            (6, 7),
        ),
        (
            b"gcd\tx\tx^2 - 1\tmax_output_bytes=8\tright=x + (1",
            1,
            (6, 6),
            (45, 45),
        ),
        (
            b"approx\t\t1\t\tprecision=bits: 53\\; rounding: nearest\\; \
              abs: 1/0\\; rel: 0\\; guards: 8..16\\; iterations: 9;scope=-",
            1,
            (34, 37),
            (57, 60),
        ),
        (b"eval\tx\t1/0\t\t", 0, (0, 3), (7, 10)),
        (
            b"approx\t\t1\t\tprecision=bits: 53\\; rounding: nearest\\; \
              abs: 1\\; rel: 0\\; guards: 8..16\\; iterations: 9;scope=x: foo",
            2,
            (3, 6),
            (109, 112),
        ),
    ];

    /// A line as those of `PLACED_LINES`, whose error comes after a character
    /// of three bytes, U+3000, in the same operand: the span and the place
    /// count bytes, not characters.
    const WIDE_LINE: (&[u8], u64, Place, Place) = (
        b"approx\t\t1\t\tprecision=bits: 53\\; rounding: nearest\\; \
          abs:\xe3\x80\x801/0\\; rel: 0\\; guards: 8..16\\; iterations: 9;scope=-",
        1,
        (36, 39),
        (59, 62),
    );

    /// Lines whose requests fail without a place in the line: without a fifth
    /// field, with an error without a span, and with a value that has no line.
    const UNPLACED_LINES: [&[u8]; 3] = [
        b"eval\tx\t1/0",
        b"gcd\tx\tx\t\tright=x;bogus=1",
        b"gcd\tx\tx^2 - 1\tmax_output_bytes=8\tright=x - 1",
    ];

    /// The reply to the request of `line`, a line of line mode, with what it
    /// wrote and the place of its error, as line mode finds them.
    fn answer(line: &[u8]) -> (Reply, Recorder, Option<(String, usize, usize)>) {
        let (request, limits) = request_of_line(line).unwrap();
        let mut context = context_of(limits, None, Box::new(MonotonicClock::new()));
        let outcome = execute(&request, &mut context);
        let mut out = Recorder::default();
        let reply = write_outcome(&outcome, &mut context, &mut out);
        let place = outcome.result().as_ref().err().and_then(|error| {
            let LineProblem {
                problem,
                start,
                end,
            } = error_place(line, error)?;
            Some((problem.to_owned(), start, end))
        });
        (reply, out, place)
    }

    #[test]
    fn the_operands_of_a_line_are_read_from_its_fifth_field() {
        for (line, status, operands) in READ_LINES {
            let text = std::str::from_utf8(line).unwrap();
            let fields: Vec<&str> = text.split('\t').collect();
            let mut expected = Request::new(fields[0], fields[1], fields[2]);
            for &(role, operand) in operands {
                expected = expected.with_operand(role, operand);
            }
            let (request, _) = request_of_line(line).unwrap();
            assert_eq!(request, expected, "{text:?}");
            let (reply, out, _) = answer(line);
            assert_eq!(status_of(&reply, None), status, "{text:?}");
            assert_eq!(out.writes.len(), 1, "{text:?}");
        }
    }

    #[test]
    fn the_problem_of_a_malformed_line_has_its_place_in_the_line() {
        for (line, problem, (start, end)) in MALFORMED_LINES {
            assert_eq!(
                request_of_line(line).err(),
                Some(LineProblem::new(problem, start, end)),
                "{}",
                line.escape_ascii()
            );
        }
        assert_eq!(
            LineProblem::new("an operand is empty", 15, 15).diagnostic(7),
            "line 7: bytes 15..15: an operand is empty"
        );
    }

    #[test]
    fn the_span_of_an_error_becomes_a_place_in_the_line() {
        for (line, operand, span, place) in PLACED_LINES.into_iter().chain([WIDE_LINE]) {
            let label = line.escape_ascii();
            let (request, limits) = request_of_line(line).unwrap();
            let outcome = execute(&request, &mut Context::new(limits, CancelFlag::new()));
            let error = outcome.result().as_ref().unwrap_err();
            assert_eq!(error.span(), Span::new(span.0, span.1), "{label}");
            assert_eq!(error.frames()[0].operand_index(), operand, "{label}");
            let (reply, out, found) = answer(line);
            assert_eq!(reply, Reply::Failed, "{label}");
            // The line of the error is that of the library, with the span in
            // the operand; the place is only in the diagnostic.
            assert_eq!(
                out.writes,
                [library_line(&request, limits).unwrap()],
                "{label}"
            );
            assert_eq!(
                found,
                Some((error.message().to_owned(), place.0, place.1)),
                "{label}"
            );
        }
    }

    #[test]
    fn an_operand_after_the_last_entry_has_no_place() {
        let span = Span::new(0, 1).unwrap();
        assert_eq!(operand_place("a=x;b=y", 2, span), Some((6, 7)));
        assert_eq!(operand_place("a=x;b=y", 3, span), None);
        assert_eq!(operand_place("a=x;b=y", u64::MAX, span), None);
    }

    #[test]
    fn a_failure_without_a_span_or_a_fifth_field_has_no_place() {
        for line in UNPLACED_LINES {
            let (reply, _, place) = answer(line);
            assert_ne!(reply, Reply::Answered, "{}", line.escape_ascii());
            assert_eq!(place, None, "{}", line.escape_ascii());
        }
        let cases =
            READ_LINES.len() + MALFORMED_LINES.len() + PLACED_LINES.len() + UNPLACED_LINES.len();
        assert_eq!(cases, 53);
    }

    #[test]
    fn limits_take_the_format_of_the_answer_vectors() {
        assert_eq!(limits_of("-"), Ok((Limits::new(), false)));
        assert_eq!(limits_of(""), Ok((Limits::new(), false)));
        assert_eq!(
            limits_of("max_depth=32;max_work=18446744073709551615"),
            Ok((
                Limits::new().with_max_depth(32).with_max_work(u64::MAX),
                true
            ))
        );
        let every = "max_work=1;max_input_bytes=2;max_output_bytes=3;max_depth=4;max_nodes=5;\
                     max_storage_bytes=6;max_integer_bits=7;max_exponent=8;max_frames=9";
        let expected = Limits::new()
            .with_max_work(1)
            .with_max_input_bytes(2)
            .with_max_output_bytes(3)
            .with_max_depth(4)
            .with_max_nodes(5)
            .with_max_storage_bytes(6)
            .with_max_integer_bits(7)
            .with_max_exponent(8)
            .with_max_frames(9);
        assert_eq!(limits_of(every), Ok((expected, true)));
    }

    #[test]
    fn limits_take_work_as_an_alias() {
        assert_eq!(
            limits_of("work=7"),
            Ok((Limits::new().with_max_work(7), true))
        );
        assert_eq!(
            limits_of("max_depth=3;work=0"),
            Ok((Limits::new().with_max_depth(3).with_max_work(0), true))
        );
        assert_eq!(
            limits_of("max_depth=3"),
            Ok((Limits::new().with_max_depth(3), false))
        );
    }

    #[test]
    fn invalid_limits_are_rejected() {
        for spec in [
            "max_work",
            "max_work=",
            "max_work=+5",
            "max_work=-1",
            "max_work=1x",
            "max_work=18446744073709551616",
            "max_work=1;max_work=2",
            "work=1;work=1",
            "work=1;max_work=1",
            "max_work=1;max_depth=2;work=1",
            "work",
            "work=",
            "work=-1",
            "max_work=1;",
            ";max_work=1",
            "bogus=1",
            " max_work=1",
        ] {
            assert!(limits_of(spec).is_err(), "{spec}");
        }
    }

    /// The arguments `texts` as the program receives them.
    fn arguments(texts: &[&str]) -> Vec<OsString> {
        texts.iter().map(OsString::from).collect()
    }

    /// The invocation of argument mode that runs `request`.
    fn single_request(
        request: Request,
        limits: Limits,
        timeout: Option<u64>,
    ) -> Result<Invocation, String> {
        Ok(Invocation::Single(Box::new(request), limits, timeout))
    }

    /// The problem of the arguments `texts`, `None` when they have none.
    fn problem_of(texts: &[&str]) -> Option<String> {
        invocation(arguments(texts)).err()
    }

    #[test]
    fn arguments_select_the_mode() {
        assert_eq!(invocation(arguments(&[])), Ok(Invocation::Lines));
        assert_eq!(
            invocation(arguments(&["--version"])),
            Ok(Invocation::Version)
        );
        assert_eq!(invocation(arguments(&["--help"])), Ok(Invocation::Help));
        assert_eq!(invocation(arguments(&["-h"])), Ok(Invocation::Help));
        assert_eq!(
            invocation(arguments(&["eval", "-2"])),
            single_request(Request::new("eval", "", "-2"), Limits::new(), None)
        );
        assert_eq!(
            invocation(arguments(&[
                "--limits",
                "max_exponent=3",
                "diff",
                "x",
                "x^2"
            ])),
            single_request(
                Request::new("diff", "x", "x^2"),
                Limits::new().with_max_exponent(3),
                None
            )
        );
        // An unknown operation is a request, which the command entry rejects,
        // whatever its operands.
        assert_eq!(
            invocation(arguments(&["--operand", "divisor=1", "unknown", "x"])),
            single_request(
                Request::new("unknown", "", "x").with_operand("divisor", "1"),
                Limits::new(),
                None
            )
        );
        // Repeatable `--operand ROLE=TEXT` attaches role operands in order.
        assert_eq!(
            invocation(arguments(&[
                "--limits",
                "max_work=50000",
                "--operand",
                "bits=2",
                "--operand",
                "rounding=nearest",
                "round",
                "7/4",
            ])),
            single_request(
                Request::new("round", "", "7/4")
                    .with_operand("bits", "2")
                    .with_operand("rounding", "nearest"),
                Limits::new().with_max_work(50_000),
                None
            )
        );
        // Every argument after the operation is an operand, also one that
        // reads like an option.
        assert_eq!(
            invocation(arguments(&["eval", "--work", "5"])),
            single_request(Request::new("eval", "--work", "5"), Limits::new(), None)
        );
        assert_eq!(
            invocation(arguments(&["factor", "x", "--var"])),
            single_request(Request::new("factor", "x", "--var"), Limits::new(), None)
        );
    }

    #[test]
    fn work_sets_the_work_limit_beside_other_limits() {
        let request = || Request::new("eval", "", "1");
        for (options, limits) in [
            (&["--work", "9"][..], Limits::new().with_max_work(9)),
            (&["--work", "0"], Limits::new().with_max_work(0)),
            (
                &["--work", "18446744073709551615"],
                Limits::new().with_max_work(u64::MAX),
            ),
            (
                &["--work", "9", "--limits", "-"],
                Limits::new().with_max_work(9),
            ),
            (
                &["--work", "9", "--limits", "max_depth=3;max_nodes=4"],
                Limits::new()
                    .with_max_work(9)
                    .with_max_depth(3)
                    .with_max_nodes(4),
            ),
            (
                &["--limits", "max_depth=3;max_nodes=4", "--work", "9"],
                Limits::new()
                    .with_max_work(9)
                    .with_max_depth(3)
                    .with_max_nodes(4),
            ),
        ] {
            let texts = [options, &["eval", "1"]].concat();
            assert_eq!(
                invocation(arguments(&texts)),
                single_request(request(), limits, None),
                "{options:?}"
            );
        }
    }

    #[test]
    fn every_option_keeps_its_effect_beside_the_others() {
        let bits = ["--operand", "bits=2"];
        let rounding = ["--operand", "rounding=nearest"];
        let var = ["--var", "t"];
        let deadline = ["--deadline", "3us"];
        let limits = ["--limits", "max_depth=3"];
        let work = ["--work", "9"];
        for options in [
            [bits, deadline, work, var, limits, rounding],
            [limits, var, bits, rounding, work, deadline],
            [deadline, bits, limits, rounding, var, work],
        ] {
            let texts = [&options.concat()[..], &["round", "7/4"]].concat();
            assert_eq!(
                invocation(arguments(&texts)),
                single_request(
                    Request::new("round", "t", "7/4")
                        .with_operand("bits", "2")
                        .with_operand("rounding", "nearest"),
                    Limits::new().with_max_depth(3).with_max_work(9),
                    Some(3_000)
                ),
                "{options:?}"
            );
        }
    }

    #[test]
    fn work_conflicts_with_limits_in_both_orders() {
        let mut problems = Vec::new();
        // The same value twice is a conflict as well.
        for spec in ["work=9", "max_work=9", "work=1", "max_depth=3;max_work=1"] {
            problems.push(problem_of(&["--work", "9", "--limits", spec, "eval", "1"]));
            problems.push(problem_of(&["--limits", spec, "--work", "9", "eval", "1"]));
        }
        assert!(problems[0].is_some());
        assert!(problems.iter().all(|problem| *problem == problems[0]));
    }

    #[test]
    fn every_invalid_work_value_reports_one_message() {
        assert_eq!(problem_of(&["--work"]).as_deref(), Some(INVALID_WORK));
        for value in [
            "",
            " ",
            "+5",
            "-1",
            "0x10",
            "1.5",
            "1e3",
            "five",
            "5 ",
            "18446744073709551616",
        ] {
            let problem = problem_of(&["--work", value, "eval", "1"]);
            assert_eq!(problem.as_deref(), Some(INVALID_WORK), "{value}");
        }
    }

    #[test]
    fn var_sets_the_variable() {
        // The name takes the place of the positional variable as it is: the
        // command entry reads it, or ignores it, as it does a positional one.
        for (operation, name) in [
            ("diff", "t"),
            ("diff", ""),
            ("diff", "1x"),
            ("diff", "--work"),
            ("eval", "t"),
        ] {
            let by_option = invocation(arguments(&["--var", name, operation, "t^2"]));
            assert_eq!(
                by_option,
                invocation(arguments(&[operation, name, "t^2"])),
                "{operation} {name}"
            );
            assert_eq!(
                by_option,
                single_request(Request::new(operation, name, "t^2"), Limits::new(), None)
            );
        }
    }

    #[test]
    fn var_conflicts_with_a_positional_variable() {
        // Also with the same name and with an operation without a variable.
        for texts in [
            &["--var", "x", "diff", "t", "t^2"][..],
            &["--var", "t", "diff", "t", "t^2"],
            &["--var", "", "diff", "", "t^2"],
            &["--var", "x", "eval", "x", "1"],
        ] {
            assert!(problem_of(texts).is_some(), "{texts:?}");
        }
    }

    #[test]
    fn deadline_reads_four_units() {
        for (duration, nanos) in [
            ("0s", 0),
            ("7ns", 7),
            ("7us", 7_000),
            ("7ms", 7_000_000),
            ("7s", 7_000_000_000),
            ("18446744073709551615ns", u64::MAX),
            ("18446744073709551us", 18_446_744_073_709_551_000),
            ("18446744073709ms", 18_446_744_073_709_000_000),
            ("18446744073s", 18_446_744_073_000_000_000),
        ] {
            assert_eq!(
                invocation(arguments(&["--deadline", duration, "eval", "1"])),
                single_request(Request::new("eval", "", "1"), Limits::new(), Some(nanos)),
                "{duration}"
            );
        }
    }

    #[test]
    fn invalid_deadlines_are_rejected() {
        assert_eq!(
            problem_of(&["--deadline"]).as_deref(),
            Some(INVALID_DEADLINE)
        );
        for duration in [
            "",
            "5",
            "s",
            "ms",
            "-5s",
            "+5s",
            "1.5s",
            "5 s",
            " 5s",
            "5s ",
            "5S",
            "5MS",
            "5m",
            "5min",
            "5h",
            "5ks",
            "5ps",
            "5\u{b5}s",
            "s5",
            "5s5s",
            "18446744073709551616ns",
            "18446744073709552us",
            "18446744073710ms",
            "18446744074s",
        ] {
            let problem = problem_of(&["--deadline", duration, "eval", "1"]);
            assert_eq!(problem.as_deref(), Some(INVALID_DEADLINE), "{duration}");
        }
    }

    #[test]
    fn usage_errors_are_rejected() {
        for texts in [
            &["eval"][..],
            &["eval", "x", "1", "2"],
            &["--bogus"],
            &["--version", "eval", "1"],
            &["--limits"],
            &["--limits", "max_work=1"],
            &["--limits", "max_work", "eval", "1"],
            &[
                "--limits",
                "max_work=1",
                "--limits",
                "max_work=2",
                "eval",
                "1",
            ],
            &["--operand"],
            &["--operand", "noequals", "eval", "1"],
            &["--operand", "=value", "eval", "1"],
            &["--operand", "bits=2"],
            // An option after the operation is an operand, one too many.
            &["eval", "1", "--work", "5"],
            &["factor", "x^2", "--var", "x"],
            &["eval", "x", "1", "--work"],
            // Repeated options, also with the same value.
            &["--limits", "-", "--limits", "-", "eval", "1"],
            &["--work", "5", "--work", "5", "eval", "1"],
            &["--deadline", "1s", "--deadline", "1s", "eval", "1"],
            &["--var", "x", "--var", "x", "diff", "x^2"],
            &["--var"],
            // Options without an operation, or without its input.
            &["--work", "5"],
            &["--deadline", "1s"],
            &["--var", "x"],
            &["--var", "x", "diff"],
            &["unknown"],
            &["unknown", "x", "1", "2"],
            // The options that stand alone, beside another argument.
            &["--version", "--help"],
            &["--help", "eval"],
            &["-h", "--work", "5"],
            &["--work", "5", "--version"],
            &["--limits", "-", "-h"],
        ] {
            assert!(problem_of(texts).is_some(), "{texts:?}");
        }
    }

    /// The rows of the fixture that the tests of `kalyx-repl` read too:
    /// arguments, each after a `|`, then the limits and the nanoseconds, or
    /// `usage` when a session is not started with them.
    const STARTUP: &str = include_str!("../tests/fixtures/startup_options.tsv");

    #[test]
    fn the_startup_options_read_as_the_fixture_says() {
        let mut rows = 0;
        for row in STARTUP.lines().skip(1) {
            let [options, limits, nanos] = row.split('\t').collect::<Vec<_>>()[..] else {
                panic!("{row}");
            };
            let mut texts: Vec<&str> = options.split('|').skip(1).collect();
            texts.push("repl");
            let expected = match (limits, nanos) {
                ("usage", _) => None,
                (_, "-") => Some(vec!["--limits".to_string(), limits.to_string()]),
                _ => Some(vec![
                    "--limits".to_string(),
                    limits.to_string(),
                    "--deadline".to_string(),
                    format!("{nanos}ns"),
                ]),
            };
            let found = invocation(arguments(&texts)).ok();
            assert_eq!(found, expected.map(Invocation::Session), "{row}");
            rows += 1;
        }
        assert_eq!(rows, 44);
    }

    /// The operations of `table` whose name starts no line of the list of the
    /// operations in `help`.
    fn unlisted(help: &str, table: &[OperationMeta]) -> Vec<&'static str> {
        let (_, list) = help.split_once(OPERATIONS_TEXT).unwrap();
        let listed: Vec<&str> = list
            .lines()
            .filter_map(|line| line.strip_prefix("  "))
            .filter(|line| !line.starts_with(' '))
            .map(|line| line.split(' ').next().unwrap())
            .collect();
        table
            .iter()
            .map(OperationMeta::name)
            .filter(|name| !listed.contains(name))
            .collect()
    }

    #[test]
    fn the_help_lists_every_operation_of_the_dispatch_table() {
        let help = help_text(operations());
        assert!(help.starts_with(USAGE_TEXT));
        assert!(unlisted(&help, operations()).is_empty());
        let (_, list) = help.split_once(OPERATIONS_TEXT).unwrap();
        assert_eq!(list.lines().count(), 2 * operations().len());
        for operation in operations() {
            assert!(
                list.contains(&format!("\n      {}\n", operation.summary())),
                "{}",
                operation.name()
            );
        }
        // One operation for each way to read the variable and the input and
        // for each presence of a role.
        for line in [
            "eval INPUT",
            "diff VARIABLE INPUT",
            "poly-ring variables monomial_order",
            "count-roots VARIABLE INPUT [lower] [upper]",
            "mdiv INPUT variables monomial_order [divisor]...",
            "subs INPUT binding...",
        ] {
            assert!(list.contains(&format!("  {line}\n")), "{line}");
        }
    }

    #[test]
    fn a_help_without_a_registered_operation_fails_the_check() {
        for index in 0..operations().len() {
            let mut table = operations().to_vec();
            let removed = table.remove(index);
            assert_eq!(unlisted(&help_text(&table), operations()), [removed.name()]);
        }
    }

    #[test]
    fn every_required_role_is_checked_on_its_own() {
        let mut checked = 0;
        for operation in operations() {
            let required: Vec<&str> = operation
                .roles()
                .iter()
                .filter(|role| {
                    matches!(
                        role.presence(),
                        RolePresence::Required | RolePresence::RequiredRepeatable
                    )
                })
                .map(|role| role.name())
                .collect();
            let given: Vec<(&str, &str)> = required.iter().map(|role| (*role, "1")).collect();
            assert_eq!(check_roles(operation, &given), Ok(()));
            for (index, role) in required.iter().enumerate() {
                let mut rest = given.clone();
                rest.remove(index);
                // An empty text is an operand, and another role is none.
                let mut empty = rest.clone();
                empty.push((role, ""));
                assert_eq!(check_roles(operation, &empty), Ok(()));
                rest.push(("other", "1"));
                let problem = check_roles(operation, &rest).unwrap_err();
                assert!(problem.ends_with(&format!("roles: {role}")), "{problem}");
                assert!(problem.contains(operation.name()), "{problem}");
                checked += 1;
            }
        }
        assert_eq!(checked, 69);
    }

    #[test]
    fn iter_product_argument_mode_accepts_sources_and_rejects_positional_arguments() {
        for accepted in [
            &["iter-product"][..],
            &["iter-product", ""][..],
            &["iter-product", "", ""][..],
            &["--var", "x", "iter-product"][..],
            &["--var", "x", "iter-product", ""][..],
            &["--operand", "source=[0, 1]", "iter-product"][..],
            &[
                "--operand",
                "source=[0, 1]",
                "--operand",
                "source=[2, 3]",
                "iter-product",
            ][..],
        ] {
            let texts: Vec<OsString> = accepted.iter().map(OsString::from).collect();
            let Ok(Invocation::Single(request, _, _)) = invocation(texts) else {
                panic!("expected single invocation for {accepted:?}");
            };
            assert_eq!(request.operation, "iter-product");
            assert!(request.input.is_empty());
            if accepted.contains(&"--var") {
                assert_eq!(request.variable, "x");
            }
        }
        for rejected in [
            &["iter-product", "[1, 2]"][..],
            &["iter-product", "[0,1]", ""][..],
            &["iter-product", "", "[0,1]"][..],
            &["iter-product", "x", "[1, 2]"][..],
            &["--var", "x", "iter-product", "[1, 2]"][..],
        ] {
            let problem = problem_of(rejected).expect("non-empty positional arg must be rejected");
            assert!(
                problem.contains("--operand source=TEXT"),
                "unexpected message for {rejected:?}: {problem}"
            );
        }
    }

    #[cfg(unix)]
    #[test]
    fn an_argument_that_is_not_utf8_is_a_usage_error() {
        use std::os::unix::ffi::OsStringExt;

        let argument = OsString::from_vec(vec![b'1', 0xff]);
        let texts = vec![OsString::from("eval"), argument];
        assert!(invocation(texts).is_err());
    }

    /// Requests that stand for the others at their limits, each as the arguments
    /// of argument mode and as a line without LIMITS.
    const LIMITED: [(&[&str], &str); 8] = [
        (
            &["--operand", "right=x^2 - 2*x + 1", "gcd", "x", "x^2 - 1"],
            "gcd\tx\tx^2 - 1\t\tright=x^2 - 2*x + 1",
        ),
        (
            &[
                "--operand",
                "binding=x = y",
                "--operand",
                "binding=y = x",
                "subs",
                "x - y",
            ],
            "subs\t\tx - y\t\tbinding=x = y;binding=y = x",
        ),
        (
            &[
                "--operand",
                "variables=x, y",
                "--operand",
                "monomial_order=lex",
                "mfactor",
                "x^2 - y^2",
            ],
            "mfactor\t\tx^2 - y^2\t\tvariables=x, y;monomial_order=lex",
        ),
        (
            &[
                "--operand",
                "center=1",
                "--operand",
                "order=3",
                "f-series",
                "x",
                "log(x)",
            ],
            "f-series\tx\tlog(x)\t\tcenter=1;order=3",
        ),
        (
            &["--operand", "field=field(t^2 + 1, 1)", "field-value", "a^2"],
            "field-value\t\ta^2\t\tfield=field(t^2 + 1, 1)",
        ),
        (
            &["--operand", "right=x <= 2", "rel-and", "x", "1/x > 0"],
            "rel-and\tx\t1/x > 0\t\tright=x <= 2",
        ),
        (
            &["--operand", "rounding=nearest", "precision", "53"],
            "precision\t\t53\t\trounding=nearest",
        ),
        (
            &["--operand", "right=Ioo(1, 2)", "set-union", "Icc(-1, 1)"],
            "set-union\t\tIcc(-1, 1)\t\tright=Ioo(1, 2)",
        ),
    ];

    /// `line`, whose field LIMITS is empty, with `limits` in it.
    fn with_limits(line: &str, limits: &str) -> String {
        let mut fields: Vec<&str> = line.split('\t').collect();
        assert_eq!(fields[LIMITS_FIELD], "");
        fields[LIMITS_FIELD] = limits;
        fields.join("\t")
    }

    /// The request that `texts`, arguments, and `line` both give, with its
    /// limits, after a check that they are the same.
    fn same_request(texts: &[&str], line: &str) -> (Request, Limits) {
        let read = request_of_line(line.as_bytes()).unwrap();
        assert_eq!(
            invocation(arguments(texts)),
            single_request(read.0.clone(), read.1, None)
        );
        read
    }

    /// What argument mode writes for `texts` under the limits `limits` and
    /// line mode for `line`, with the exit status, after a check that both do
    /// what the library does: its line, or nothing when there is none.
    fn in_both_modes(texts: &[&str], line: &str, limits: &str) -> (u8, Vec<u8>) {
        let line = with_limits(line, limits);
        let texts = [&["--limits", limits], texts].concat();
        let (request, limits) = same_request(&texts, &line);
        let Ok(Invocation::Single(single, single_limits, None)) = invocation(arguments(&texts))
        else {
            panic!("one request: {texts:?}");
        };
        let mut out = Recorder::default();
        let mut context = context_of(single_limits, None, Box::new(MonotonicClock::new()));
        let before = context.retained();
        let reply = respond(&single, &mut context, &mut out);
        assert_eq!(context.retained(), before);
        assert_eq!(*single, request, "a request is not changed");
        let written = out.writes.concat();
        assert_eq!(
            written,
            library_line(&request, limits).unwrap_or_default(),
            "{line}"
        );
        let (line_reply, line_out, _) = answer(line.as_bytes());
        assert_eq!(line_reply, reply, "{line}");
        assert_eq!(line_out.writes.concat(), written, "{line}");
        (status_of(&reply, None), written)
    }

    /// The limit that `error` exceeded.
    fn exceeded(error: &Error) -> &str {
        assert_eq!(error.kind(), ErrorKind::ResourceLimit);
        error.exceeded().unwrap().id().name()
    }

    #[test]
    fn both_modes_keep_the_limits_as_the_library_does() {
        for (texts, line) in LIMITED {
            let (request, limits) = same_request(texts, line);
            let run = |limits: Limits| {
                let mut context = Context::new(limits, CancelFlag::new());
                let before = context.retained();
                let outcome = execute(&request, &mut context);
                assert_eq!(context.retained(), before, "{line}");
                (outcome, context)
            };
            let (outcome, mut context) = run(limits);
            let work = context.work_used();
            let expected = serialize(&outcome, &mut context).unwrap();
            let line_work = context.work_used();
            assert!(0 < work && work < line_work, "{line}");

            // The work of the request and its line, and one unit less: the
            // value is there, but its line is not.
            let in_modes = |setting: &str| in_both_modes(texts, line, setting);
            let whole = (SUCCESS, expected);
            assert_eq!(in_modes(&format!("max_work={line_work}")), whole, "{line}");
            let short = format!("max_work={}", line_work - 1);
            assert_eq!(in_modes(&short), (REQUEST_FAILED, Vec::new()), "{line}");
            let (outcome, mut context) = run(limits.with_max_work(line_work - 1));
            let error = serialize(&outcome, &mut context).unwrap_err();
            assert_eq!(exceeded(&error), "max_work", "{line}");

            // The work of the request alone, and one unit less: an error.
            let (outcome, _) = run(limits.with_max_work(work));
            assert!(outcome.result().is_ok(), "{line}");
            let (outcome, _) = run(limits.with_max_work(work - 1));
            let error = outcome.result().as_ref().unwrap_err();
            assert_eq!(exceeded(error), "max_work", "{line}");
            let (status, written) = in_modes(&format!("max_work={}", work - 1));
            assert_eq!(status, REQUEST_FAILED, "{line}");
            assert!(is_whole_line(&written), "{line}");

            // The least storage that is enough, and one byte less.
            let enough = |bytes: u64| {
                library_line(&request, limits.with_max_storage_bytes(bytes))
                    .is_some_and(|line| line == whole.1)
            };
            let (mut low, mut high) = (0, 1 << 16);
            assert!(!enough(low) && enough(high), "{line}");
            while high - low > 1 {
                let middle = low.midpoint(high);
                if enough(middle) {
                    high = middle;
                } else {
                    low = middle;
                }
            }
            assert_eq!(in_modes(&format!("max_storage_bytes={high}")), whole);
            let (outcome, _) = run(limits.with_max_storage_bytes(low));
            let error = outcome.result().as_ref().unwrap_err();
            assert_eq!(exceeded(error), "max_storage_bytes", "{line}");
            let (status, written) = in_modes(&format!("max_storage_bytes={low}"));
            assert_eq!(status, REQUEST_FAILED, "{line}");
            assert!(is_whole_line(&written), "{line}");
        }
    }

    #[test]
    fn both_modes_are_cancelled_at_every_charge_point_as_the_library_is() {
        for (texts, line) in LIMITED {
            let (request, limits) = same_request(texts, line);
            assert_eq!(limits, Limits::new());
            let expected = library_line(&request, limits).unwrap();
            // The requests of the two modes are this one, so one run stands for
            // both; the library runs beside it.
            let (mut errors, mut unwritten) = (0, 0);
            for at in 0.. {
                let mut context = cancelled_at(at);
                let before = context.retained();
                let outcome = execute(&request, &mut context);
                assert_eq!(context.retained(), before, "{line} {at}");
                let written = serialize(&outcome, &mut context);
                let mut out = Recorder::default();
                let reply = respond(&request, &mut cancelled_at(at), &mut out);
                match outcome.result() {
                    Err(error) => {
                        assert_eq!(error.kind(), ErrorKind::Cancelled, "{line} {at}");
                        assert!(written.is_err(), "{line} {at}");
                        assert_eq!(reply, Reply::Failed, "{line} {at}");
                        assert_eq!(out.writes, [fallback_line(&outcome).unwrap()]);
                        assert!(is_whole_line(&out.writes[0]), "{line} {at}");
                        errors += 1;
                    }
                    Ok(_) if written.is_err() => {
                        assert_eq!(reply, Reply::Unwritten, "{line} {at}");
                        assert!(out.writes.is_empty(), "{line} {at}");
                        unwritten += 1;
                    }
                    Ok(_) => {
                        assert_eq!(reply, Reply::Answered, "{line} {at}");
                        assert_eq!(out.writes, [&expected[..]], "{line} {at}");
                        break;
                    }
                }
            }
            assert_eq!(same_request(texts, line).0, request);
            assert!(errors > 0 && unwritten > 0, "{line}");
        }
    }

    #[test]
    fn a_deep_operand_is_read_on_a_small_stack() {
        let nested = |levels: usize| format!("{}x{}", "(".repeat(levels), ")".repeat(levels));
        let thread = std::thread::Builder::new()
            .stack_size(2 * 1024 * 1024)
            .spawn(move || {
                let value = b"value\t0\t0\t0\t1\n".to_vec();
                for (levels, limits, status) in [
                    (1_000, "max_depth=1010", SUCCESS),
                    (127, "-", SUCCESS),
                    (128, "-", REQUEST_FAILED),
                ] {
                    let operand = format!("right={}", nested(levels));
                    let texts = ["--operand", &operand, "gcd", "x", "x^2 - 1"];
                    let line = format!("gcd\tx\tx^2 - 1\t\t{operand}");
                    let (found, written) = in_both_modes(&texts, &line, limits);
                    assert_eq!(found, status, "{levels}");
                    if status == SUCCESS {
                        assert_eq!(written, value, "{levels}");
                    } else {
                        let text = String::from_utf8(written).unwrap();
                        assert!(text.contains("\tField(max_depth)\t"), "{text}");
                    }
                }
            })
            .unwrap();
        thread.join().unwrap();
    }

    /// SplitMix64, a fixed-seed generator written here; the tests use no
    /// external generator.
    struct SplitMix64(u64);

    impl SplitMix64 {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^ (z >> 31)
        }

        fn below(&mut self, bound: usize) -> usize {
            (self.next() % bound as u64) as usize
        }

        fn pick<T: Copy>(&mut self, items: &[T]) -> T {
            items[self.below(items.len())]
        }
    }

    /// Texts of operands: for each way to read a role, one that is read, then
    /// texts that few or no roles read, some with bytes that a line escapes.
    const TEXTS: [&str; 26] = [
        "x^2 - 1",
        "x + 1",
        "x: real",
        "positive",
        "x, y",
        "lex",
        "x = 1/2",
        "Icc(0, 1)",
        "x > 0",
        "field(x^2 + 1, 1)",
        "2",
        "nearest",
        "bits: 30; rounding: nearest; abs: 0; rel: 1/1000; guards: 8..64; iterations: 50",
        "root(x^2 - 2, 1)",
        "sin(x) + i",
        "-",
        "",
        " ",
        "1/0",
        "x + (1",
        "x + \u{e9}",
        "bits: 30; rounding: nearest; abs: 1/0; rel: 0; guards: 8..64; iterations: 50",
        "x\t+ 1",
        "x\n+ 1\r",
        "a\\b; c=d",
        "\\",
    ];

    /// A random request, mostly with the roles that its operation reads.
    fn random_request(random: &mut SplitMix64) -> Request {
        let operation = random.pick(operations());
        let name = match random.below(12) {
            0 => random.pick(&["", "Eval", "solve", "\u{e9}", "--work"]),
            _ => operation.name(),
        };
        let variable = match random.below(6) {
            0 => random.pick(&["t", "", "1x", "pi"]),
            _ => "x",
        };
        // Mostly a polynomial, a number, a set or a condition, and never a text
        // with a tab or a line feed, which no field but the fifth can hold.
        let input = match random.below(4) {
            0 => random.pick(&TEXTS[..22]),
            _ => random.pick(&["x^2 - 1", "x^2 - 1", "2", "Icc(0, 1)", "x > 0"]),
        };
        let mut request = Request::new(name, variable, input);
        for role in operation.roles() {
            if random.below(16) > 0 {
                let position = match role.start_symbol() {
                    "input" => random.below(2),
                    "scope_input" => 2,
                    "property" => 3,
                    "symbols" => 4,
                    "monomial_order" => 5,
                    "binding" => 6,
                    "set_input" => 7,
                    "condition_input" => 8,
                    "field_input" => 9,
                    "rounding" => 11,
                    "precision" => 12,
                    _ => 10,
                };
                let text = match random.below(8) {
                    0 => random.pick(&TEXTS),
                    _ => TEXTS[position],
                };
                request = request.with_operand(role.name(), text);
            }
        }
        if random.below(8) == 0 {
            request = request.with_operand(random.pick(&["scope", "Right", " "]), "1");
        }
        request
    }

    /// `request` as a line of line mode with `limits`: each byte of a text that
    /// a line cannot hold is escaped.
    fn line_of_request(request: &Request, limits: &str) -> String {
        let operands: Vec<String> = request
            .operands
            .iter()
            .map(|operand| {
                let text = operand
                    .text
                    .replace('\\', "\\\\")
                    .replace(';', "\\;")
                    .replace('\t', "\\t")
                    .replace('\n', "\\n")
                    .replace('\r', "\\r");
                format!("{}={text}", operand.role)
            })
            .collect();
        let Request {
            operation,
            variable,
            input,
            ..
        } = request;
        format!(
            "{operation}\t{variable}\t{input}\t{limits}\t{}",
            operands.join(";")
        )
    }

    /// `line` with one to three of its bytes removed, replaced or doubled.
    fn damaged(mut line: Vec<u8>, random: &mut SplitMix64) -> Vec<u8> {
        for _ in 0..=random.below(3) {
            let index = random.below(line.len());
            match random.below(3) {
                0 => {
                    line.remove(index);
                }
                1 => line[index] = random.pick(b"\t;=\\\r\xffx"),
                _ => line.insert(index, random.pick(b"\t;=\\\r\xc3 ")),
            }
        }
        line
    }

    #[test]
    fn random_lines_run_as_their_requests_do() {
        let mut random = SplitMix64(0x5EED_0000_0000_0503);
        let (mut answered, mut failed, mut placed, mut malformed) = (0, 0, 0, 0);
        for index in 0..4_000 {
            let request = random_request(&mut random);
            let limits = random.pick(&["max_work=20000", "max_work=20000;max_depth=3"]);
            let line = line_of_request(&request, limits).into_bytes();
            let line = if index % 4 == 3 {
                damaged(line, &mut random)
            } else {
                let (read, read_limits) = request_of_line(&line).unwrap();
                assert_eq!(read, request, "{}", line.escape_ascii());
                assert_eq!(limits_of(limits), Ok((read_limits, true)));
                line
            };
            let label = line.escape_ascii();
            let (read, limits) = match request_of_line(&line) {
                Ok(read) => read,
                Err(LineProblem { start, end, .. }) => {
                    assert!(start <= end && end <= line.len(), "{label}");
                    malformed += 1;
                    continue;
                }
            };
            let (reply, out, place) = answer(&line);
            let expected: Vec<Vec<u8>> = library_line(&read, limits).into_iter().collect();
            assert_eq!(out.writes, expected, "{label}");
            match reply {
                Reply::Answered => answered += 1,
                Reply::Failed => failed += 1,
                Reply::Unwritten => {}
                Reply::WriteFailed => panic!("the recorder never fails"),
            }
            if let Some((_, start, end)) = place {
                assert_eq!(reply, Reply::Failed, "{label}");
                assert!(start <= end && end <= line.len(), "{label}");
                placed += 1;
            }
        }
        assert!(answered > 100 && failed > 100 && placed > 100 && malformed > 100);
    }

    #[test]
    fn random_arguments_run_as_their_requests_do() {
        let mut random = SplitMix64(0x5EED_0000_0000_0504);
        let (mut answered, mut failed, mut rejected) = (0, 0, 0);
        for _ in 0..2_000 {
            let request = random_request(&mut random);
            let mut texts: Vec<String> = Vec::new();
            for operand in &request.operands {
                texts.push("--operand".to_owned());
                texts.push(format!("{}={}", operand.role, operand.text));
            }
            for (option, values) in [
                (
                    "--limits",
                    ["-", "max_work=20000", "max_depth=3", "work=1x"],
                ),
                ("--work", ["20000", "9", "", "20000"]),
                ("--deadline", ["1s", "0ns", "5", "1s"]),
                ("--var", ["x", "t", "x", ""]),
                ("--seed", ["1"; 4]),
            ] {
                if random.below(12) == 0 {
                    let at = 2 * random.below(texts.len() / 2 + 1);
                    let value = random.pick(&values).to_owned();
                    texts.splice(at..at, [option.to_owned(), value]);
                }
            }
            texts.push(request.operation.clone());
            if operation(&request.operation).is_none_or(OperationMeta::reads_input) {
                if random.below(8) > 0 {
                    texts.push(request.variable.clone());
                }
                texts.push(request.input.clone());
            }
            if random.below(16) == 0 {
                texts.remove(random.below(texts.len()));
            }
            let arguments: Vec<OsString> = texts.iter().map(OsString::from).collect();
            let read = invocation(arguments);
            let (single, limits, timeout) = match read {
                Ok(Invocation::Single(single, limits, timeout)) => (single, limits, timeout),
                Ok(_) => continue,
                Err(problem) => {
                    assert!(!problem.is_empty(), "{texts:?}");
                    rejected += 1;
                    continue;
                }
            };
            let clock = TestClock::new(5_000, 0);
            let mut out = Recorder::default();
            let mut context = context_of(limits, timeout, Box::new(clock));
            let reply = respond(&single, &mut context, &mut out);
            if timeout != Some(0) {
                let expected: Vec<Vec<u8>> = library_line(&single, limits).into_iter().collect();
                assert_eq!(out.writes, expected, "{texts:?}");
            }
            assert!(out.writes.iter().all(|line| is_whole_line(line)));
            match reply {
                Reply::Answered => answered += 1,
                Reply::Failed => failed += 1,
                Reply::Unwritten => {}
                Reply::WriteFailed => panic!("the recorder never fails"),
            }
        }
        assert!(answered > 100 && failed > 100 && rejected > 100);
    }

    #[test]
    fn the_version_is_that_of_the_package() {
        assert_eq!(
            version_text(),
            format!("kalyx {}\n", env!("CARGO_PKG_VERSION"))
        );
    }
}
