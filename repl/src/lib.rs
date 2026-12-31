//! The interactive session of kalyx, the code of the program `kalyx-repl`.
//!
//! The session reads a line at a time, runs its request through
//! [`Session::execute`] or [`Session::define`] under a context of its own, and
//! writes the line of the outcome that [`serialize`] gives, whole, to standard
//! output. Diagnostics and the prompt go to standard error. Ctrl-C cancels the
//! request that is running and nothing else.
//!
//! This library target exists for the tests of the program, which run its code
//! with a clock and a probe of their own. It is no interface: the crate is not
//! published, and other programs use the package `kalyx`. The contract is
//! `docs/components/repl/contract.md`.

use std::ffi::OsString;
use std::io::{BufRead, IsTerminal, Write, stderr, stdin, stdout};

use kalyx::command::serialize;
use kalyx::context::{CancelFlag, CancelProbe, Clock, MonotonicClock};
use kalyx::session::Session;
use kalyx::{Context, Limits, Outcome};

mod help;
pub mod input;
pub mod line;
pub mod options;
pub mod signal;

use input::{LineRead, read_line};
use line::{Calculation, Line, Usage};
use options::Startup;
use signal::{Interrupt, SignalCancelProbe};

/// The exit status when every line was answered.
pub const SUCCESS: u8 = 0;

/// The exit status when some request ended with an error, or has no line.
pub const REQUEST_FAILED: u8 = 1;

/// The exit status of a usage error: an argument that the program does not
/// accept, or a line that is no request.
pub const USAGE: u8 = 2;

/// The exit status when reading standard input or writing standard output
/// fails, or when Ctrl-C cannot be handled.
pub const STREAM_FAILED: u8 = 3;

/// The prompt, which standard error gets when it and the input are terminals.
const PROMPT: &str = "kalyx> ";

/// The usage text, written after a usage error in the arguments.
const USAGE_TEXT: &str = "\
Usage: kalyx-repl [--limits LIMITS] [--work N] [--deadline DURATION]

Starts an interactive session; :help in it says what a line may be. LIMITS is
field=value settings separated by ;, such as max_work=1000;max_depth=32, N the
limit max_work, and DURATION the time that a request may take, a whole number
with a unit: ns, us, ms or s, such as 500ms.
";

/// Runs the program on `arguments`, those after its name, and returns its exit
/// status.
pub fn run(arguments: Vec<OsString>) -> u8 {
    let mut err = stderr().lock();
    let startup = match Startup::read(arguments) {
        Ok(startup) => startup,
        Err(problem) => {
            report(&mut err, &format!("{problem}\n\n{USAGE_TEXT}"));
            return USAGE;
        }
    };
    let Ok(interrupt) = Interrupt::registered() else {
        report(&mut err, "cannot handle Ctrl-C, so no session starts\n");
        return STREAM_FAILED;
    };
    let input = stdin();
    let program = Program {
        startup,
        interrupt,
        clock: || Box::new(MonotonicClock::new()),
        probe: |probe| Box::new(probe),
        prompt: input.is_terminal() && err.is_terminal(),
    };
    program.converse(&mut input.lock(), &mut stdout().lock(), &mut err)
}

/// A session that has not started, with what it observes the world by.
pub struct Program<C, P>
where
    C: FnMut() -> Box<dyn Clock>,
    P: FnMut(SignalCancelProbe) -> Box<dyn CancelProbe>,
{
    /// The limits and the time of a request.
    pub startup: Startup,
    /// The flag that Ctrl-C sets.
    pub interrupt: Interrupt,
    /// The clock of each request.
    pub clock: C,
    /// The probe of each request, made of the one that reads the flag.
    pub probe: P,
    /// Whether to write the prompt before each line.
    pub prompt: bool,
}

impl<C, P> Program<C, P>
where
    C: FnMut() -> Box<dyn Clock>,
    P: FnMut(SignalCancelProbe) -> Box<dyn CancelProbe>,
{
    /// Runs the session on the lines of `input` until `:quit`, `:exit` or the
    /// end of the input, and returns the highest status of its lines. A
    /// failure to read `input` or to write `out` ends it at once. A failure to
    /// write `err` is ignored: nothing is left to report it to.
    pub fn converse<R, O, E>(mut self, input: &mut R, out: &mut O, err: &mut E) -> u8
    where
        R: BufRead,
        O: Write,
        E: Write,
    {
        let mut session = Session::new();
        let mut bytes = Vec::new();
        let mut number: u64 = 0;
        let mut status = SUCCESS;
        let most = self.startup.limits.max_input_bytes;
        loop {
            if self.prompt {
                let _ = write!(err, "{PROMPT}");
                let _ = err.flush();
            }
            let read = read_line(input, &mut bytes, most, &self.interrupt);
            number = number.saturating_add(1);
            let line = match read {
                LineRead::Line => line::read(&bytes),
                LineRead::Dropped => Ok(Line::Blank),
                LineRead::TooLong => {
                    let problem = format!("the line has more than max_input_bytes={most} bytes");
                    report_line(err, number, &problem);
                    status = status.max(USAGE);
                    continue;
                }
                LineRead::End => return status,
                LineRead::Failed => {
                    report(err, "cannot read standard input\n");
                    return STREAM_FAILED;
                }
            };
            let line_status = match line {
                Ok(Line::Blank) => SUCCESS,
                Ok(Line::Quit) => return status,
                Ok(Line::Help(about)) => {
                    let text = about.map_or_else(help::text, help::of);
                    write_whole(out, text.as_bytes(), err, SUCCESS)
                }
                Ok(Line::Run(calculation)) => {
                    self.answer(&mut session, *calculation, number, out, err)
                }
                Err(Usage {
                    problem,
                    start,
                    end,
                }) => {
                    report_line(err, number, &format!("bytes {start}..{end}: {problem}"));
                    USAGE
                }
            };
            if line_status == STREAM_FAILED {
                return STREAM_FAILED;
            }
            status = status.max(line_status);
        }
    }

    /// Runs the request of `calculation`, that of the line `number`, on
    /// `session`, writes its line to `out` and returns its status.
    fn answer<O: Write, E: Write>(
        &mut self,
        session: &mut Session,
        calculation: Calculation,
        number: u64,
        out: &mut O,
        err: &mut E,
    ) -> u8 {
        let mut context = self.context(calculation.changes.applied(&self.startup));
        let request = calculation.request.with_context_version(session.version());
        let outcome = match &calculation.name {
            Some(name) => session.define(name, &request, &mut context),
            None => session.execute(&request, &mut context),
        };
        let status = match outcome.result() {
            Ok(_) => SUCCESS,
            Err(_) => REQUEST_FAILED,
        };
        let line = serialize(&outcome, &mut context).ok();
        if let Some(line) = line.or_else(|| fallback_line(&outcome)) {
            return write_whole(out, &line, err, status);
        }
        let mut problem = String::from(
            "the result has no line: Ctrl-C, a limit or the deadline of the request stopped it \
             while the line was written",
        );
        if let Some(version) = outcome.committed_context_version() {
            problem += "; the session has changed all the same, and its version is ";
            problem += &version.to_string();
        }
        report_line(err, number, &problem);
        REQUEST_FAILED
    }

    /// The context of one request, with the limits and the time of `startup`,
    /// which starts now.
    fn context(&mut self, startup: Startup) -> Context {
        let probe = (self.probe)(self.interrupt.probe());
        let context = Context::with_observers(startup.limits, (self.clock)(), probe);
        match startup.deadline {
            Some(nanos) => context.with_timeout(nanos),
            None => context,
        }
    }
}

/// The line of an error under a context with the default limits, no deadline
/// and a flag that nothing sets, the fallback step of the command entry; none
/// for a value or a state, which is never written again.
fn fallback_line(outcome: &Outcome) -> Option<Vec<u8>> {
    if outcome.result().is_ok() {
        return None;
    }
    let mut fresh = Context::new(Limits::new(), CancelFlag::new());
    serialize(outcome, &mut fresh).ok()
}

/// Writes `text`, UTF-8, to `out` with one `write!` and flushes it; `status`,
/// or [`STREAM_FAILED`] with a diagnostic when that fails.
fn write_whole<O: Write, E: Write>(out: &mut O, text: &[u8], err: &mut E, status: u8) -> u8 {
    let text = String::from_utf8_lossy(text);
    if write!(out, "{text}").and_then(|()| out.flush()).is_ok() {
        return status;
    }
    report(err, "cannot write to standard output\n");
    STREAM_FAILED
}

/// Writes `text` to `err` as a diagnostic of the program.
fn report<E: Write>(err: &mut E, text: &str) {
    let _ = write!(err, "kalyx-repl: {text}");
    let _ = err.flush();
}

/// Writes `problem` to `err` as a diagnostic of the line `number`.
fn report_line<E: Write>(err: &mut E, number: u64, problem: &str) {
    report(err, &format!("line {number}: {problem}\n"));
}
