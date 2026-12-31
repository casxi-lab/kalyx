//! Ctrl-C, sent as a signal to a running session.
//!
//! A test sends a signal only to a program that it started itself, by the
//! number of that process, through the `kill` program of the system. When the
//! signal comes is never left to chance: a session of this file stops at a
//! charge of a request until the signal has come, and the program is sent the
//! signal while a request runs that would take far longer than the test, or
//! while none can run.

#![cfg(unix)]
#![allow(
    clippy::unwrap_used,
    clippy::panic,
    reason = "the helpers of the tests unwrap their results and panic on a malformed case, as the tests do"
)]

mod common;

use std::env::{current_exe, var};
use std::io::{Write, stderr, stdin, stdout};
use std::process::{Command, exit};
use std::thread::sleep;
use std::time::{Duration, Instant};

use common::{PATIENCE, Running, Watched, kind, polls};
use kalyx::Request;
use kalyx::context::{CancelProbe, MonotonicClock};
use kalyx_repl::Program;
use kalyx_repl::options::Startup;
use kalyx_repl::signal::Interrupt;

/// The variable that makes this test program a session. It holds the number of
/// a request and of a charge of it, `REQUEST:CHARGE`, at which the session
/// writes the line `stopped` and waits for the signal.
const STOP: &str = "KALYX_REPL_TEST_STOP";

/// The session that [`stopping_at`] starts in a process of its own. In any
/// other run of the tests it does nothing.
#[test]
fn a_session_that_stops_at_a_charge() {
    let Ok(stop) = var(STOP) else {
        return;
    };
    let (request, charge) = stop.split_once(':').unwrap();
    let (request, charge): (u64, u64) = (request.parse().unwrap(), charge.parse().unwrap());
    let interrupt = Interrupt::registered().unwrap();
    // The test harness may have left its own line open.
    writeln!(stdout(), "\nstarted").unwrap();
    let mut requests = 0;
    let program = Program {
        startup: Startup::default(),
        interrupt,
        clock: || Box::new(MonotonicClock::new()),
        probe: |probe| {
            requests += 1;
            let here = requests == request;
            let mut signal = probe.clone();
            Box::new(Watched::new(probe, move |poll| {
                if here && poll == charge {
                    writeln!(stdout(), "stopped").unwrap();
                    stdout().flush().unwrap();
                    let started = Instant::now();
                    while !signal.is_cancelled() {
                        assert!(started.elapsed() < PATIENCE, "the signal comes");
                        sleep(Duration::from_millis(1));
                    }
                }
            }))
        },
        prompt: false,
    };
    let status = program.converse(&mut stdin().lock(), &mut stdout(), &mut stderr());
    exit(status.into());
}

/// Starts [`a_session_that_stops_at_a_charge`] with the charge `charge` of the
/// request `request`.
fn stopping_at(request: u64, charge: u64) -> Running {
    let test = "a_session_that_stops_at_a_charge";
    let session = Running::start(
        Command::new(current_exe().unwrap())
            .args(["--exact", test, "--nocapture"])
            .env(STOP, format!("{request}:{charge}")),
    );
    while session.line() != "started" {}
    session
}

#[test]
fn a_signal_while_a_request_computes_cancels_that_request_alone() {
    let mut session = stopping_at(2, 1);
    session.write("let a = 1/3\n");
    let line = session.line();
    assert_eq!(kind(&line), "committed");
    session.write("eval a + 1/6\n");
    assert_eq!(session.line(), "stopped");
    session.interrupt();
    let line = session.line();
    assert!(line.starts_with("error\t0\t1\t0\tCancelled\t"), "{line}");
    session.write("eval a + 1/6\n");
    assert_eq!(session.line(), "value\t0\t1\t0\t1/2");
    let ran = session.end();
    assert_eq!(
        (ran.status, ran.out.len(), ran.err.len()),
        (1, 0, 0),
        "{ran:?}"
    );
}

#[test]
fn a_signal_while_the_line_is_written_keeps_the_commit() {
    let (ran, _) = polls(Some("b"), &Request::new("literal", "", "1/2"));
    let mut session = stopping_at(1, ran + 1);
    session.write("let b = 1/2\n");
    assert_eq!(session.line(), "stopped");
    session.interrupt();
    session.write("eval b\n");
    assert_eq!(session.line(), "value\t0\t1\t0\t1/2");
    let ran = session.end();
    assert_eq!(
        (ran.status, ran.out.len(), ran.err.len()),
        (1, 0, 1),
        "{ran:?}"
    );
    let problem = &ran.err[0];
    assert!(problem.starts_with("kalyx-repl: line 1: the result has no line: "));
    assert!(problem.ends_with(" its version is 1"), "{problem}");
}

/// The program built from this package.
const PROGRAM: &str = env!("CARGO_BIN_EXE_kalyx-repl");

#[test]
fn a_signal_stops_a_long_request_of_the_program() {
    let most = u64::MAX;
    let limits = format!(
        "max_work={most};max_integer_bits={most};max_exponent={most};max_storage_bytes={most}"
    );
    // The deadline ends the request if the signal does not.
    let arguments = ["--limits", &limits, "--deadline", "120s"];
    let mut program = Running::start(Command::new(PROGRAM).args(arguments));
    // An answer shows that the program handles the signal by now.
    program.write("let a = 1/3\n");
    assert_eq!(kind(&program.line()), "committed");
    // A signal that comes before the request starts does nothing, so it is
    // sent until the request ends.
    program.write("--var x refine x^2 - 2; width=1/2^1000000\n");
    let started = Instant::now();
    let line = loop {
        program.interrupt();
        if let Some(line) = program.line_within(Duration::from_millis(50)) {
            break line;
        }
        assert!(started.elapsed() < PATIENCE, "the signal stops the request");
    };
    assert_eq!(
        kind(&line).split(' ').next_back(),
        Some("Cancelled"),
        "{line}"
    );
    program.write("eval a + 1/6\n");
    assert_eq!(program.line(), "value\t0\t1\t0\t1/2");
    let ran = program.end();
    assert_eq!(
        (ran.status, ran.out.len(), ran.err.len()),
        (1, 0, 0),
        "{ran:?}"
    );
}

#[test]
fn a_signal_at_an_idle_prompt_fails_nothing() {
    let mut program = Running::start(&mut Command::new(PROGRAM));
    program.write("let a = 1/3\n");
    assert_eq!(kind(&program.line()), "committed");
    // The request is over once its line is there, and no other was asked for.
    program.interrupt();
    program.write("eval a + 1/6\n");
    assert_eq!(program.line(), "value\t0\t1\t0\t1/2");
    let ran = program.end();
    assert_eq!(
        (ran.status, ran.out.len(), ran.err.len()),
        (0, 0, 0),
        "{ran:?}"
    );
}
