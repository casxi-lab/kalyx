//! The command-line program, run as a process: argument mode for each
//! operation and with each option, line mode with and without a line feed
//! after the last line, the exit statuses, usage errors, missing operands of
//! every operation, the help, a closed standard output, a standard input that
//! cannot be read, `--version`, the replay of every case of
//! `vectors/r02.tsv` through line mode, and one request of every operation and
//! further ones, with operands by role in the fifth field of a line, in
//! argument mode, in line mode and in the library, all compared byte for byte
//! with the lines of the command entry; the same for the last request of
//! sessions, alone and with everything that it reads written out; the
//! diagnostics of line mode with their places in the whole line, which change
//! no result line; and `kalyx repl`, with a script in the place of the program
//! `kalyx-repl`, whose own tests are in `repl/`. The forms, the line format and
//! the exit statuses are those of `docs/semantics.md`.

#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "the helpers of the tests unwrap their results and panic on a malformed case, as the tests do"
)]

use std::io::Write;
use std::process::{Child, Command, Output, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Mutex, MutexGuard, PoisonError};

use kalyx::command::{RolePresence, operation, operations, serialize};
use kalyx::context::CancelFlag;
use kalyx::{Context, ErrorKind, FaultKind, Limits, Request, execute};

mod requests;
#[path = "requests/sessions.rs"]
mod sessions;

use requests::{REQUESTS, Row, forms};
use sessions::PAIRS;

const VECTORS: &str = include_str!("../vectors/r02.tsv");

/// The program built from this package.
const PROGRAM: &str = env!("CARGO_BIN_EXE_kalyx");

/// Held while a child process starts, and by a test that closes the reading
/// end of a pipe, from before the pipe is created until that end is closed.
/// From its creation until it executes the program, a child holds a copy of
/// every descriptor of this process, close-on-exec descriptors included, and
/// it may still hold them for a moment after `spawn` returns. Without the
/// lock, a child that one test starts could hold the reading end of a pipe
/// that another test has closed, and a write to that pipe would then succeed.
static STARTING: Mutex<()> = Mutex::new(());

/// Takes [`STARTING`] until the guard is dropped. A test that panicked while
/// holding it leaves nothing to repair, so a poisoned lock is taken as well.
fn starting() -> MutexGuard<'static, ()> {
    STARTING.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Starts `command` while holding [`STARTING`].
fn start(command: &mut Command) -> Child {
    let _starting = starting();
    command.spawn().expect("the program starts")
}

/// Runs the program with `arguments` and `input` on its standard input.
fn run(arguments: &[&str], input: &[u8]) -> Output {
    let mut child = start(
        Command::new(PROGRAM)
            .args(arguments)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped()),
    );
    let mut stdin = child.stdin.take().expect("standard input is piped");
    let input = input.to_vec();
    // A thread writes the input, so that a large output cannot block it.
    let writer = std::thread::spawn(move || {
        // The program may end before it reads all of its input.
        let _ = stdin.write_all(&input);
    });
    let output = child.wait_with_output().expect("the program ends");
    writer.join().expect("the writer ends");
    output
}

/// Runs the program with `input` on its standard input and the reading end
/// of its standard output closed before it writes.
fn run_with_closed_output(input: &[u8]) -> Output {
    // No other child starts until the reading end is closed, so none holds a
    // copy of it.
    let starting = starting();
    let mut child = Command::new(PROGRAM)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("the program starts");
    drop(child.stdout.take());
    drop(starting);
    let mut stdin = child.stdin.take().expect("standard input is piped");
    // The program may end before it reads all of its input.
    let _ = stdin.write_all(input);
    drop(stdin);
    child.wait_with_output().expect("the program ends")
}

/// The exit status of `output`.
fn status(output: &Output) -> i32 {
    output
        .status
        .code()
        .expect("the program exits with a status")
}

/// Standard error of `output` as text.
fn stderr(output: &Output) -> String {
    String::from_utf8(output.stderr.clone()).expect("standard error is UTF-8")
}

/// Asserts that standard error of `output` holds no panic message.
fn assert_no_panic(output: &Output) {
    let text = stderr(output);
    assert!(!text.contains("panicked"), "{text}");
}

#[test]
fn argument_mode_runs_each_operation() {
    let output = run(&["eval", "1/3 + 1/6"], b"");
    assert_eq!(status(&output), 0);
    assert_eq!(output.stdout, b"value\t0\t0\t0\t1/2\n");
    assert!(output.stderr.is_empty());

    let output = run(&["expand", "x", "(x + 1)^3"], b"");
    assert_eq!(status(&output), 0);
    assert_eq!(output.stdout, b"value\t0\t0\t0\t1 + 3*x + 3*x^2 + x^3\n");

    let output = run(&["diff", "t", "t^3 - 2*t"], b"");
    assert_eq!(status(&output), 0);
    assert_eq!(output.stdout, b"value\t0\t0\t0\t-2 + 3*t^2\n");
    assert!(output.stderr.is_empty());
}

#[test]
fn argument_mode_writes_an_error_line_and_exits_with_1() {
    let output = run(&["eval", "1/0"], b"");
    assert_eq!(status(&output), 1);
    assert!(
        output
            .stdout
            .starts_with(b"error\t0\t0\t0\tDivisionByZero\t0..3\t-\t-\t-\t-\t")
    );
    assert!(output.stderr.is_empty());

    // An operation that the command entry does not have is a request that
    // fails, never a fallback to another operation.
    let output = run(&["solve", "x"], b"");
    assert_eq!(status(&output), 1);
    assert!(
        output
            .stdout
            .starts_with(b"error\t0\t0\t0\tUnsupported\t-\t-\t-\t-\t-\t")
    );
}

#[test]
fn argument_mode_takes_limits() {
    let output = run(&["--limits", "max_exponent=4", "expand", "x", "x^5"], b"");
    assert_eq!(status(&output), 1);
    assert!(output.stdout.starts_with(
        b"error\t0\t0\t0\tResourceLimit\t2..3\tField(max_exponent)\t-\t4\tRequired(5)\t"
    ));

    // A value line that does not fit its limits is not written, and the
    // diagnostic names both causes of a missing line.
    let output = run(&["--limits", "max_output_bytes=5", "eval", "1"], b"");
    assert_eq!(status(&output), 1);
    assert!(output.stdout.is_empty());
    let text = stderr(&output);
    assert!(text.starts_with("kalyx: "), "{text}");
    for part in ["has no line", "limits", "deadline"] {
        assert!(text.contains(part), "{part}: {text}");
    }
}

#[test]
fn argument_mode_takes_work_variable_and_deadline() {
    let limited = b"error\t0\t0\t0\tResourceLimit\t";
    for options in [
        &["--work", "1"][..],
        &["--limits", "work=1"],
        &["--limits", "max_depth=32", "--work", "1"],
        &["--work", "1", "--limits", "max_depth=32"],
        &["--deadline", "86400s", "--work", "1"],
    ] {
        let output = run(&[options, &["expand", "x", "(x + 1)^3"]].concat(), b"");
        assert_eq!(status(&output), 1, "{options:?}");
        assert!(output.stdout.starts_with(limited), "{options:?}");
        let line = String::from_utf8(output.stdout).unwrap();
        assert!(line.contains("\tField(max_work)\t"), "{line}");
        assert!(output.stderr.is_empty(), "{options:?}");
    }

    let output = run(&["--var", "t", "diff", "t^3 - 2*t"], b"");
    assert_eq!(status(&output), 0);
    assert_eq!(output.stdout, b"value\t0\t0\t0\t-2 + 3*t^2\n");
    // `eval` does not read the variable, and a name that is none is an error
    // of the request, both as for a variable before the input.
    let output = run(&["--var", "t", "eval", "1/3 + 1/6"], b"");
    assert_eq!(status(&output), 0);
    assert_eq!(output.stdout, b"value\t0\t0\t0\t1/2\n");
    for name in ["", "1x"] {
        let output = run(&["--var", name, "diff", "t^2"], b"");
        assert_eq!(status(&output), 1, "{name}");
        assert!(output.stdout.starts_with(b"error\t"), "{name}");
        assert_eq!(output.stdout, run(&["diff", name, "t^2"], b"").stdout);
    }

    // The deadline 0 has passed at the first reading of the clock; a day
    // does not pass.
    let output = run(&["--deadline", "0ns", "eval", "1/3 + 1/6"], b"");
    assert_eq!(status(&output), 1);
    assert!(
        output
            .stdout
            .starts_with(b"error\t0\t0\t0\tDeadlineExceeded\t")
    );
    assert!(output.stderr.is_empty());
    let output = run(&["--deadline", "86400s", "eval", "1/3 + 1/6"], b"");
    assert_eq!(status(&output), 0);
    assert_eq!(output.stdout, b"value\t0\t0\t0\t1/2\n");
}

#[test]
fn usage_errors_exit_with_2_and_write_no_line() {
    for arguments in [
        &["eval"][..],
        &["eval", "x", "1", "2"],
        &["--bogus"],
        &["--limits"],
        &["--limits", "max_work=1"],
        &["--limits", "max_wrk=1", "eval", "1"],
        &["--version", "extra"],
        &["--limits", "work=1;max_work=1", "eval", "1"],
        &["--work", "5x", "eval", "1"],
        &["--work", "5", "--limits", "work=5", "eval", "1"],
        &["--limits", "max_work=5", "--work", "5", "eval", "1"],
        &["eval", "1", "--work", "5"],
        &["--var", "x", "diff", "x", "x^2"],
        &["--deadline", "5", "eval", "1"],
        &["--deadline", "1s"],
        &["unknown"],
        &["unknown", "x", "1", "2"],
    ] {
        let output = run(arguments, b"");
        assert_eq!(status(&output), 2, "{arguments:?}");
        assert!(output.stdout.is_empty(), "{arguments:?}");
        let text = stderr(&output);
        assert!(text.starts_with("kalyx: "), "{text}");
        assert!(text.contains("Usage: kalyx"), "{text}");
        assert!(!text.contains("[role]"), "only the help lists operations");
    }
}

/// The operations that require operands beside the input, each with these
/// roles, written out apart from the dispatch table.
const REQUIRED_ROLES: [(&str, &[&str]); 59] = [
    ("divrem", &["divisor"]),
    ("gcd", &["right"]),
    ("gcdex", &["right"]),
    ("resultant", &["right"]),
    ("compose", &["inner"]),
    ("refine", &["width"]),
    ("ask", &["property"]),
    ("f-ask", &["property"]),
    ("poly-ring", &["variables", "monomial_order"]),
    ("mpoly", &["variables", "monomial_order"]),
    ("mdiv", &["variables", "monomial_order"]),
    ("mgcd", &["variables", "monomial_order", "right"]),
    ("mfactor", &["variables", "monomial_order"]),
    ("mp-at", &["variables", "monomial_order"]),
    ("msubs", &["variables", "monomial_order"]),
    ("mdiff", &["variables", "monomial_order"]),
    ("f-series", &["center", "order"]),
    ("alg-root", &["index"]),
    ("radical", &["degree"]),
    ("alg-compare", &["right"]),
    ("alg-at", &["point"]),
    ("subs", &["binding"]),
    ("at", &["point"]),
    ("complex-root", &["index"]),
    ("principal-root", &["degree"]),
    ("complex-at", &["point"]),
    ("complex-equal", &["right"]),
    ("set-union", &["right"]),
    ("set-intersect", &["right"]),
    ("set-difference", &["right"]),
    ("contains", &["point"]),
    ("rel-and", &["right"]),
    ("rel-or", &["right"]),
    ("number-field", &["embedding"]),
    ("field-element", &["field"]),
    ("field-value", &["field"]),
    ("precision", &["rounding"]),
    ("ball", &["real_lower", "real_upper"]),
    ("round", &["bits", "rounding"]),
    ("approx", &["precision", "scope"]),
    ("session-set", &["name", "operation"]),
    ("session-get", &["name"]),
    ("series-coeff", &["power"]),
    ("col-elem", &["position"]),
    ("col-slice", &["start", "end"]),
    ("col-concat", &["right"]),
    ("col-equal", &["right"]),
    ("col-field", &["field"]),
    ("col-lookup", &["key"]),
    ("col-contains", &["key"]),
    ("iter-range", &["end"]),
    ("iter-map", &["function"]),
    ("iter-filter", &["function"]),
    ("iter-zip", &["right"]),
    ("iter-permutations", &["count"]),
    ("iter-combinations", &["count"]),
    ("rand-fork", &["label"]),
    ("rand-int", &["low", "high"]),
    ("rand-permute", &["stream"]),
];

/// The operations that read no input.
const WITHOUT_INPUT: [&str; 6] = [
    "poly-ring",
    "session-get",
    "session-vars",
    "session-clear",
    "assumptions",
    "iter-product",
];

// Every operation of the dispatch table that requires an operand by its role
// gives a usage error without it: no request runs, the diagnostic names each
// missing role, and nothing goes to standard output. The same request in a
// line of line mode still runs and fails with an error line, before its roles
// are read when the operation needs a session, which line mode has not.
#[test]
fn a_recognized_operation_without_a_required_operand_is_a_usage_error() {
    let mut lines = String::new();
    for (name, roles) in REQUIRED_ROLES {
        let arguments: &[&str] = if WITHOUT_INPUT.contains(&name) {
            &[name]
        } else {
            &[name, "x", "1"]
        };
        let output = run(arguments, b"");
        assert_eq!(status(&output), 2, "{name}");
        assert!(output.stdout.is_empty(), "{name}");
        let text = stderr(&output);
        let first = text.lines().next().unwrap();
        assert!(first.starts_with("kalyx: "), "{first}");
        assert!(first.contains(&format!("operation {name} ")), "{first}");
        assert!(
            first.ends_with(&format!("roles: {}", roles.join(" "))),
            "{first}"
        );
        lines.push_str(&format!("{name}\tx\t1\n"));
    }
    let output = run(&[], lines.as_bytes());
    assert_eq!(status(&output), 1);
    assert!(output.stderr.is_empty());
    let text = String::from_utf8(output.stdout).unwrap();
    assert_eq!(text.lines().count(), REQUIRED_ROLES.len());
    for (line, (name, _)) in text.lines().zip(REQUIRED_ROLES) {
        let kind = if operation(name).unwrap().requires_session() {
            "Unsupported"
        } else {
            "Syntax"
        };
        assert!(
            line.starts_with(&format!("error\t0\t0\t0\t{kind}\t-\t")),
            "{name}: {line}"
        );
    }

    // Every operation that reads the input requires it, and no other
    // operation of the table requires a role.
    let mut without_roles = 0;
    for operation in operations() {
        let name = operation.name();
        if !WITHOUT_INPUT.contains(&name) {
            let output = run(&[name], b"");
            assert_eq!(status(&output), 2, "{name}");
            assert!(output.stdout.is_empty(), "{name}");
            assert!(stderr(&output).starts_with("kalyx: the operation needs an input\n"));
        }
        if REQUIRED_ROLES.iter().all(|(known, _)| *known != name) {
            let arguments: &[&str] = if name == "iter-product" {
                &[name]
            } else {
                &[name, "x", "1"]
            };
            assert_ne!(status(&run(arguments, b"")), 2, "{name}");
            without_roles += 1;
        }
    }
    assert_eq!(without_roles + REQUIRED_ROLES.len(), operations().len());
}

#[test]
fn an_operation_that_reads_no_input_takes_none() {
    let ring = [
        "--operand",
        "variables=x,y",
        "--operand",
        "monomial_order=lex",
        "poly-ring",
    ];
    let output = run(&ring, b"");
    assert_eq!(status(&output), 0, "{}", stderr(&output));
    let request = Request::new("poly-ring", "", "")
        .with_operand("variables", "x,y")
        .with_operand("monomial_order", "lex");
    assert_eq!(
        Some(&output.stdout),
        entry_line(&request, Limits::new()).as_ref()
    );
    // An input and a variable that are given are ignored.
    for ignored in [&["1"][..], &["x", "1"]] {
        let given = run(&[&ring[..], ignored].concat(), b"");
        assert_eq!(status(&given), 0);
        assert_eq!(given.stdout, output.stdout);
    }

    // `iter-product` takes zero or more `--operand source=TEXT` entries,
    // rejects any non-empty positional argument in argument mode while still
    // accepting `--var` and empty positional arguments, and ignores `input` in
    // line mode.
    let product = run(&["iter-product"], b"");
    assert_eq!(status(&product), 0, "{}", stderr(&product));
    assert_eq!(
        Some(&product.stdout),
        entry_line(&Request::new("iter-product", "", ""), Limits::new()).as_ref()
    );
    for accepted in [
        &["iter-product", ""][..],
        &["iter-product", "", ""][..],
        &["--var", "x", "iter-product"][..],
    ] {
        let output = run(accepted, b"");
        assert_eq!(status(&output), 0, "{accepted:?}: {}", stderr(&output));
        assert_eq!(output.stdout, product.stdout, "{accepted:?}");
    }
    for rejected in [
        &["iter-product", "[1, 2]"][..],
        &["iter-product", " "][..],
        &["iter-product", "[0,1]", ""][..],
        &["iter-product", "", "[0,1]"][..],
        &["iter-product", "x", "[1, 2]"][..],
        &["--var", "x", "iter-product", "[1, 2]"][..],
    ] {
        let output = run(rejected, b"");
        assert_eq!(status(&output), 2, "{rejected:?}");
        assert!(output.stdout.is_empty(), "{rejected:?}");
        let text = stderr(&output);
        assert!(text.contains("--operand source=TEXT"), "{text}");
    }
    let line_mode = run(&[], b"iter-product\t\t[1, 2]\n");
    assert_eq!(status(&line_mode), 0, "{}", stderr(&line_mode));
    assert!(line_mode.stderr.is_empty());
    assert_eq!(line_mode.stdout, product.stdout);
}

// The usage errors that the tests of the earlier program ran are usage
// errors here as well, but for two: no argument is line mode, and an unknown
// operation is a request that fails.
#[test]
fn the_usage_errors_of_the_earlier_program_follow_the_contract() {
    for arguments in [
        &["eval", "1", "--var", "x"][..],
        &["eval", "1", "--work", "10"],
        &["igcd", "12", "18", "--work", "x"],
    ] {
        let output = run(arguments, b"");
        assert_eq!(status(&output), 2, "{arguments:?}");
        assert!(output.stdout.is_empty(), "{arguments:?}");
    }
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;

        let child = start(
            Command::new(PROGRAM)
                .arg(std::ffi::OsStr::from_bytes(b"\xff"))
                .stdin(Stdio::null())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped()),
        );
        let output = child.wait_with_output().expect("the program ends");
        assert_eq!(status(&output), 2);
        assert!(output.stdout.is_empty());
        assert!(stderr(&output).starts_with("kalyx: an argument is not UTF-8\n"));
    }

    let output = run(&[], b"");
    assert_eq!(status(&output), 0);
    assert!(output.stdout.is_empty());
    let output = run(&["unknown", "x"], b"");
    assert_eq!(status(&output), 1);
    assert!(output.stdout.starts_with(b"error\t0\t0\t0\tUnsupported\t"));
}

// The earlier program took these options after the operation. The operation
// `igcd` of its test belongs to a later release, so `eval` runs under the
// work limit 0 here.
#[test]
fn options_before_the_operation_select_the_variable_and_the_work_limit() {
    let output = run(&["--var", "t", "diff", "(t^3 - 2*t)/3"], b"");
    assert_eq!(status(&output), 0);
    assert_eq!(output.stdout, b"value\t0\t0\t0\t-2/3 + t^2\n");
    let output = run(&["--work", "0", "eval", "1/3 + 1/6"], b"");
    assert_eq!(status(&output), 1);
    assert!(
        output
            .stdout
            .starts_with(b"error\t0\t0\t0\tResourceLimit\t")
    );
    let output = run(&["igcd", "12", "18"], b"");
    assert_eq!(status(&output), 1);
    assert!(output.stdout.starts_with(b"error\t0\t0\t0\tUnsupported\t"));
}

// The library runs without the program: `operation` tells which operations a
// request may name, and `execute` runs one.
#[test]
fn the_command_module_serves_the_library() {
    assert!(operation("eval").is_some());
    assert!(operation("igcd").is_none());
    let request = Request::new("eval", "", "1/3+1/6");
    assert_eq!(
        entry_line(&request, Limits::new()).unwrap(),
        b"value\t0\t0\t0\t1/2\n"
    );
    let mut context = Context::new(Limits::new(), CancelFlag::new());
    let outcome = execute(&Request::new("igcd", "12", "18"), &mut context);
    assert_eq!(
        outcome.result().as_ref().unwrap_err().kind(),
        ErrorKind::Fault(FaultKind::Unsupported)
    );
}

#[test]
fn help_writes_the_usage_to_standard_output() {
    let output = run(&["--help"], b"");
    assert_eq!(status(&output), 0);
    assert!(output.stderr.is_empty());
    assert!(output.stdout.starts_with(b"Usage: kalyx"));
    let text = String::from_utf8(output.stdout.clone()).unwrap();
    for option in ["--limits", "--work", "--deadline", "--var", "--operand"] {
        assert!(text.contains(option), "{option}");
    }
    for operation in operations() {
        // `session-vars` reads neither an input nor a role, so its line of the
        // list is its name alone.
        let line = format!("\n  {}", operation.name());
        assert!(
            [' ', '\n']
                .iter()
                .any(|end| text.contains(&format!("{line}{end}"))),
            "{}",
            operation.name()
        );
    }
    let short = run(&["-h"], b"");
    assert_eq!(status(&short), 0);
    assert_eq!(short.stdout, output.stdout);
}

#[test]
fn version_writes_the_package_version() {
    let output = run(&["--version"], b"");
    assert_eq!(status(&output), 0);
    let expected = format!("kalyx {}\n", env!("CARGO_PKG_VERSION"));
    assert_eq!(output.stdout, expected.as_bytes());
    assert!(output.stderr.is_empty());
}

#[test]
fn line_mode_answers_every_line() {
    let input = b"eval\tx\t1/3 + 1/6\nexpand\tx\t(x+1)^2\ndiff\tx\tx^3\t-\n";
    let output = run(&[], input);
    assert_eq!(status(&output), 0);
    assert_eq!(
        output.stdout,
        b"value\t0\t0\t0\t1/2\nvalue\t0\t0\t0\t1 + 2*x + x^2\nvalue\t0\t0\t0\t3*x^2\n"
    );
    assert!(output.stderr.is_empty());
}

#[test]
fn line_mode_reads_a_last_line_without_a_line_feed() {
    let output = run(&[], b"eval\tx\t2^10\r\ndiff\tx\tx^2 + x");
    assert_eq!(status(&output), 0);
    assert_eq!(
        output.stdout,
        b"value\t0\t0\t0\t1024\nvalue\t0\t0\t0\t1 + 2*x\n"
    );
}

#[test]
fn line_mode_reports_errors_and_goes_on() {
    // A failing request has its error line; a line that is not a request
    // has a diagnostic and no line; the run goes on and its status is the
    // highest of its lines.
    let input = b"eval\tx\t1/0\neval\tx\t1\t-\textra\neval\tx\t2\n";
    let output = run(&[], input);
    assert_eq!(status(&output), 2);
    let text = String::from_utf8(output.stdout.clone()).unwrap();
    let lines: Vec<&str> = text.lines().collect();
    assert_eq!(lines.len(), 2);
    assert!(lines[0].starts_with("error\t0\t0\t0\tDivisionByZero\t"));
    assert_eq!(lines[1], "value\t0\t0\t0\t2");
    assert!(stderr(&output).starts_with("kalyx: line 2: "));

    let output = run(&[], b"eval\tx\t1/0\neval\tx\t2\n");
    assert_eq!(status(&output), 1);
    assert!(output.stderr.is_empty());

    // An empty input has no request.
    let output = run(&[], b"");
    assert_eq!(status(&output), 0);
    assert!(output.stdout.is_empty());
}

// A value whose line does not fit the limits of its request has no line: its
// diagnostic names the line and gives no place, and the lines after it run.
#[test]
fn line_mode_reports_a_value_without_a_line_and_goes_on() {
    let input = b"eval\tx\t1\tmax_output_bytes=5\neval\tx\t2\n";
    let output = run(&[], input);
    assert_eq!(status(&output), 1);
    assert_eq!(output.stdout, b"value\t0\t0\t0\t2\n");
    let text = stderr(&output);
    assert!(
        text.starts_with("kalyx: line 1: the result has no line"),
        "{text}"
    );
    assert_eq!(text.lines().count(), 1);

    let output = run(&[], &[&input[..], b"eval\tx\t3\tmax_wrk=1\n"].concat());
    assert_eq!(status(&output), 2);
    assert_eq!(output.stdout, b"value\t0\t0\t0\t2\n");
    let text = stderr(&output);
    let last = text.lines().last().unwrap();
    assert!(last.starts_with("kalyx: line 3: bytes 9..18: "), "{text}");
}

/// Asserts that argument mode, line mode, which reads all rows at once, and
/// the library give the line of every row of `rows`, and the program its exit
/// status.
fn assert_every_entry_gives(rows: &[Row]) {
    let mut input = String::new();
    let mut expected = String::new();
    for row in rows {
        let (arguments, line, code, result) = *row;
        let output = run(arguments, b"");
        assert_eq!(status(&output), code, "{arguments:?}");
        assert_eq!(output.stdout, result.as_bytes(), "{arguments:?}");
        let (request, limits) = requests::request(row);
        let entry = entry_line(&request, limits).unwrap_or_default();
        assert_eq!(entry, result.as_bytes(), "{arguments:?}");
        input.push_str(line);
        input.push('\n');
        expected.push_str(result);
    }
    let output = run(&[], input.as_bytes());
    assert_eq!(String::from_utf8(output.stdout).unwrap(), expected);
    let highest = rows.iter().map(|row| row.2).max();
    assert_eq!(output.status.code(), highest);
}

/// The operations of the dispatch table that no row of `rows` runs.
fn without_a_form(rows: &[Row]) -> Vec<&'static str> {
    let written: Vec<String> = rows
        .iter()
        .map(|row| requests::request(row).0.operation)
        .collect();
    operations()
        .iter()
        .map(|operation| operation.name())
        .filter(|name| written.iter().all(|known| known != name))
        .collect()
}

// Every operation of the dispatch table can be written in argument mode and in
// a line, whatever operands by role it requires. Each gives a value or a state
// there, except for the operations that need a session and for those that take a
// stored iterator or a stored random stream, which have no input syntax. All of
// these return errors in both stateless modes.
#[test]
fn every_operation_can_be_written_in_both_modes() {
    const NEEDS_STORED_VALUE: [&str; 8] = [
        "iter-map",
        "iter-filter",
        "iter-zip",
        "iter-collect",
        "iter-step",
        "rand-fork",
        "rand-int",
        "rand-permute",
    ];
    let rows = forms();
    assert_eq!(without_a_form(&rows), [""; 0]);
    assert_eq!(rows.len(), operations().len());
    for row in &rows {
        let (request, _) = requests::request(row);
        assert_eq!(row.1.split('\t').next(), Some(&*request.operation));
        let meta = operation(&request.operation).unwrap();
        let result = row.3;
        if meta.requires_session() || NEEDS_STORED_VALUE.contains(&meta.name()) {
            assert_eq!(row.2, 1);
            // The stream of `rand-permute` is an operand by role.
            let (kind, rest) = result.split_once('\t').unwrap();
            let by_role = meta.name() == "rand-permute";
            assert_eq!(kind, if by_role { "error-at" } else { "error" });
            assert!(rest.starts_with("0\t0\t0\tUnsupported\t-\t"));
        } else {
            assert_eq!(row.2, 0);
            assert!(!result.starts_with("error") && !result.is_empty());
        }
        let given = |name: &str| request.operands.iter().any(|operand| operand.role == name);
        for role in meta.roles() {
            let optional = matches!(
                role.presence(),
                RolePresence::Optional | RolePresence::Repeatable
            );
            assert!(optional || given(role.name()), "{}", meta.name());
        }
    }
    assert_every_entry_gives(&rows);
}

#[test]
fn an_operation_without_a_form_fails_the_check() {
    let rows = forms();
    for index in 0..rows.len() {
        let mut fewer = rows.clone();
        let removed = requests::request(&fewer.remove(index)).0;
        assert_eq!(without_a_form(&fewer), [removed.operation]);
    }
}

#[test]
fn both_modes_and_the_library_give_the_same_line_for_every_request() {
    assert_eq!(REQUESTS.len(), 133);
    assert_every_entry_gives(&REQUESTS);
}

// Without a session, a request that reads names, assumptions or functions of
// one has another outcome, the same in every entry. With all of them written
// out it has the outcome of the session, which the tests of `repl/` compare
// with the written line.
#[test]
fn a_request_of_a_session_has_its_outcome_here_when_all_is_written_out() {
    assert_eq!(PAIRS.len(), 24);
    let alone: Vec<Row> = PAIRS.iter().map(|pair| pair.alone).collect();
    let same: Vec<Row> = PAIRS.iter().map(|pair| pair.same).collect();
    assert_every_entry_gives(&alone);
    assert_every_entry_gives(&same);
    // The fields of a line but its three versions.
    let outcome = |line: &str| -> Vec<String> {
        let fields = line.split('\t').map(str::to_string).enumerate();
        fields
            .filter(|(index, _)| !(1..4).contains(index))
            .map(|(_, field)| field)
            .collect()
    };
    for pair in &PAIRS {
        let (_, line) = pair.session.last().unwrap();
        assert_eq!(outcome(pair.same.3), outcome(line), "{line}");
        assert_ne!(outcome(pair.alone.3), outcome(line), "{line}");
        // The request is none of those of the shared table.
        assert!(REQUESTS.iter().all(|row| row.0 != pair.same.0), "{line}");
    }
}

#[test]
fn unregistered_col_specialized_with_no_arguments_exits_with_usage_status_2() {
    let output = run(&["col-specialized"], b"");
    assert_eq!(status(&output), 2);
    assert!(output.stdout.is_empty());
    let text = stderr(&output);
    assert!(text.starts_with("kalyx: "), "{text}");
    assert!(text.contains("Usage: kalyx"), "{text}");
}

// The place of an error in its line is only in the diagnostic. The empty fifth
// field changes no request, but it makes line mode write the place of each
// error that has a span: the lines of the outcomes stay the same.
#[test]
fn the_diagnostics_of_line_mode_change_no_result_line() {
    let (mut plain, mut placed) = (String::new(), String::new());
    for row in VECTORS.lines().skip(1) {
        let columns: Vec<&str> = row.split('\t').collect();
        let line = [columns[1], columns[2], columns[3], columns[6]].join("\t");
        plain.push_str(&format!("{line}\n"));
        placed.push_str(&format!("{line}\t\n"));
    }
    let without = run(&[], plain.as_bytes());
    let with = run(&[], placed.as_bytes());
    assert!(without.stderr.is_empty());
    let result = String::from_utf8(without.stdout).unwrap();
    let spans = result
        .lines()
        .filter(|line| line.starts_with("error\t") && line.split('\t').nth(5) != Some("-"))
        .count();
    assert!(spans > 0);
    assert_eq!(stderr(&with).lines().count(), spans);
    assert_eq!(String::from_utf8(with.stdout).unwrap(), result);
    assert_eq!(with.status.code(), without.status.code());
}

#[test]
fn the_diagnostics_of_line_mode_give_places_in_the_whole_line() {
    let input = b"eval\t\t1 + 2\t\t\n\
        gcd\tx\tx^2 - 1\t\tright=x + (1\n\
        gcd\tx\tx + 1/0\t\tright=x\n\
        gcd\tx\tx^2 - 1\t\tright=x;\r\n\
        eval\tx\t1/0\n\
        eval\tx\t1\tfoo=1\n\
        gcd\tx\tx\t\tright=x;bogus=1\n\
        gcd\tx\tx^2 - 1\tmax_output_bytes=8\tright=x - 1\n\
        gcd\tx\tx^2 - 1\tmax_work=20\tright=x - 1\n";
    let output = run(&[], input);
    assert_eq!(status(&output), 2);
    assert_eq!(
        stderr(&output),
        "kalyx: line 2: bytes 27..27: expected `)`\n\
         kalyx: line 3: bytes 10..13: division by zero\n\
         kalyx: line 4: bytes 23..23: an operand is empty\n\
         kalyx: line 6: bytes 9..14: unknown limit: a limit is a field of Limits, such as max_work\n\
         kalyx: line 8: the result has no line: writing it did not fit the limits or the deadline of its request\n\
         kalyx: line 9: bytes 6..7: resource limit exceeded: max_work\n"
    );
    let text = String::from_utf8(output.stdout).unwrap();
    let spans: Vec<Option<&str>> = text.lines().map(|line| line.split('\t').nth(5)).collect();
    // The result lines keep the span in the operand.
    assert_eq!(
        spans,
        [
            None,
            Some("6..6"),
            Some("4..7"),
            Some("0..3"),
            Some("-"),
            Some("0..1")
        ]
    );

    // The diagnostic comes after the line, so it is not written without it.
    let output = run_with_closed_output(b"gcd\tx\tx + 1/0\t\tright=x\n");
    assert_eq!(status(&output), 3);
    assert_eq!(stderr(&output), "kalyx: cannot write to standard output\n");
}

#[test]
fn a_closed_standard_output_exits_with_3_without_a_panic() {
    let output = run_with_closed_output(b"eval\tx\t1\neval\tx\t2\n");
    assert_eq!(status(&output), 3);
    assert_no_panic(&output);
    assert!(stderr(&output).contains("kalyx: cannot write to standard output"));
}

#[test]
fn a_write_failure_stops_line_mode_at_once() {
    // Standard output is closed before any input is written, so that the
    // first write fails.
    let output = run_with_closed_output(b"eval\tx\t1\neval\tx\t2\neval\tx\t3\n");
    assert_eq!(status(&output), 3);
    assert_no_panic(&output);
    // One diagnostic: the run ended at the first failed write.
    assert_eq!(
        stderr(&output)
            .matches("cannot write to standard output")
            .count(),
        1
    );
}

#[test]
fn a_closed_standard_output_stays_closed_while_other_children_start() {
    // `CLOSING` threads run the program with its standard output closed,
    // while as many others start children until the closing threads are
    // done. Every run with a closed standard output must find it closed.
    const CLOSING: usize = 4;
    const ROUNDS: usize = 50;

    /// Tells the starting threads to stop when dropped, also when the test
    /// panics, so that the scope can end.
    struct Stop<'a>(&'a AtomicBool);

    impl Drop for Stop<'_> {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Relaxed);
        }
    }

    let done = AtomicBool::new(false);
    let failures = std::thread::scope(|scope| {
        let _stop = Stop(&done);
        for _ in 0..CLOSING {
            scope.spawn(|| {
                while !done.load(Ordering::Relaxed) {
                    assert_eq!(status(&run(&["--version"], b"")), 0);
                }
            });
        }
        let closing: Vec<_> = (0..CLOSING)
            .map(|_| {
                scope.spawn(|| {
                    (0..ROUNDS)
                        .filter(|_| status(&run_with_closed_output(b"eval\tx\t1\n")) != 3)
                        .count()
                })
            })
            .collect();
        closing
            .into_iter()
            .map(|thread| thread.join().expect("a closing thread ends"))
            .sum::<usize>()
    });
    assert_eq!(
        failures,
        0,
        "{failures} of {} runs with a closed standard output did not exit with 3",
        CLOSING * ROUNDS
    );
}

#[test]
fn version_and_help_to_a_closed_pipe_exit_with_3() {
    for argument in ["--version", "--help"] {
        // No other child starts between the creation of the pipe and the
        // start of this one, so none holds a copy of the reading end.
        let starting = starting();
        let (reader, writer) = std::io::pipe().expect("a pipe");
        drop(reader);
        let child = Command::new(PROGRAM)
            .arg(argument)
            .stdin(Stdio::null())
            .stdout(writer)
            .stderr(Stdio::piped())
            .spawn()
            .expect("the program starts");
        drop(starting);
        let output = child.wait_with_output().expect("the program ends");
        assert_eq!(status(&output), 3, "{argument}");
        assert_no_panic(&output);
        assert!(
            stderr(&output).contains("kalyx: cannot write to standard output"),
            "{argument}"
        );
    }
}

#[cfg(unix)]
#[test]
fn a_read_failure_exits_with_3() {
    // A directory opens but cannot be read, so the first read fails.
    let directory = std::fs::File::open("/").expect("the root directory opens");
    let child = start(
        Command::new(PROGRAM)
            .stdin(Stdio::from(directory))
            .stdout(Stdio::piped())
            .stderr(Stdio::piped()),
    );
    let output = child.wait_with_output().expect("the program ends");
    assert_eq!(status(&output), 3);
    assert!(output.stdout.is_empty());
    assert_no_panic(&output);
    assert!(stderr(&output).contains("kalyx: cannot read standard input"));
}

/// The limits of the `limits` column of a vector: `-`, or `field=value`
/// settings separated by `;`.
fn vector_limits(column: &str) -> Limits {
    let mut limits = Limits::new();
    if column == "-" {
        return limits;
    }
    for setting in column.split(';') {
        let (field, value) = setting.split_once('=').expect("a setting has `=`");
        let value: u64 = value.parse().expect("a limit is a u64");
        limits = match field {
            "max_work" => limits.with_max_work(value),
            "max_input_bytes" => limits.with_max_input_bytes(value),
            "max_output_bytes" => limits.with_max_output_bytes(value),
            "max_depth" => limits.with_max_depth(value),
            "max_nodes" => limits.with_max_nodes(value),
            "max_storage_bytes" => limits.with_max_storage_bytes(value),
            "max_integer_bits" => limits.with_max_integer_bits(value),
            "max_exponent" => limits.with_max_exponent(value),
            "max_frames" => limits.with_max_frames(value),
            _ => panic!("unknown limit {field}"),
        };
    }
    limits
}

/// The line that the command entry gives for `request` under `limits`, with
/// the fallback step of its contract; `None` for a value or a state whose
/// line fails.
fn entry_line(request: &Request, limits: Limits) -> Option<Vec<u8>> {
    let mut context = Context::new(limits, CancelFlag::new());
    let outcome = execute(request, &mut context);
    match serialize(&outcome, &mut context) {
        Ok(line) => Some(line),
        Err(_) if outcome.result().is_err() => {
            let mut fresh = Context::new(Limits::new(), CancelFlag::new());
            Some(serialize(&outcome, &mut fresh).expect("the fallback line"))
        }
        Err(_) => None,
    }
}

#[test]
fn every_vector_of_r02_replays_through_line_mode_byte_for_byte() {
    let mut input = Vec::new();
    let mut expected = Vec::new();
    let mut cases = 0;
    let mut limited = 0;
    let mut failures = 0;
    for row in VECTORS.lines().skip(1) {
        let columns: Vec<&str> = row.split('\t').collect();
        let [_id, operation, variable, text, result, _answer, limits] = columns[..] else {
            panic!("a case has seven columns: {row}");
        };
        let line = format!("{operation}\t{variable}\t{text}\t{limits}\n");
        input.extend_from_slice(line.as_bytes());
        let request = Request::new(operation, variable, text);
        let entry = entry_line(&request, vector_limits(limits)).expect("every case has a line");
        assert_eq!(entry.starts_with(b"value\t"), result == "ok", "{row}");
        expected.extend_from_slice(&entry);
        cases += 1;
        limited += usize::from(limits != "-");
        failures += usize::from(result != "ok");
    }
    assert_eq!(cases, 58);
    assert_eq!(limited, 4);
    assert!(failures > 0);
    let output = run(&[], &input);
    assert_eq!(
        String::from_utf8(output.stdout.clone()).unwrap(),
        String::from_utf8(expected.clone()).unwrap()
    );
    assert_eq!(output.stdout, expected);
    assert_eq!(status(&output), 1);
    assert!(output.stderr.is_empty(), "{}", stderr(&output));
}

#[test]
fn argument_mode_runs_numerical_commands_for_every_arity_and_matches_library() {
    let cases: [(&str, &[&str], Request); 7] = [
        (
            "precision-arity-2",
            &["--operand", "rounding=nearest", "precision", "53"],
            Request::new("precision", "", "53").with_operand("rounding", "nearest"),
        ),
        (
            "precision-arity-4",
            &[
                "--operand",
                "rounding=down",
                "--operand",
                "abs_tolerance=1/1000",
                "--operand",
                "rel_tolerance=0",
                "precision",
                "32",
            ],
            Request::new("precision", "", "32")
                .with_operand("rounding", "down")
                .with_operand("abs_tolerance", "1/1000")
                .with_operand("rel_tolerance", "0"),
        ),
        (
            "precision-arity-6",
            &[
                "--operand",
                "rounding=up",
                "--operand",
                "abs_tolerance=1/1000",
                "--operand",
                "rel_tolerance=1/1000",
                "--operand",
                "initial_guard_bits=8",
                "--operand",
                "max_guard_bits=64",
                "precision",
                "40",
            ],
            Request::new("precision", "", "40")
                .with_operand("rounding", "up")
                .with_operand("abs_tolerance", "1/1000")
                .with_operand("rel_tolerance", "1/1000")
                .with_operand("initial_guard_bits", "8")
                .with_operand("max_guard_bits", "64"),
        ),
        (
            "precision-arity-7",
            &[
                "--operand",
                "rounding=zero",
                "--operand",
                "abs_tolerance=1/1000",
                "--operand",
                "rel_tolerance=1/1000",
                "--operand",
                "initial_guard_bits=8",
                "--operand",
                "max_guard_bits=64",
                "--operand",
                "max_iterations=5000",
                "precision",
                "40",
            ],
            Request::new("precision", "", "40")
                .with_operand("rounding", "zero")
                .with_operand("abs_tolerance", "1/1000")
                .with_operand("rel_tolerance", "1/1000")
                .with_operand("initial_guard_bits", "8")
                .with_operand("max_guard_bits", "64")
                .with_operand("max_iterations", "5000"),
        ),
        (
            "ball-arity-3",
            &[
                "--operand",
                "real_lower=3/2",
                "--operand",
                "real_upper=3/2",
                "ball",
                "16",
            ],
            Request::new("ball", "", "16")
                .with_operand("real_lower", "3/2")
                .with_operand("real_upper", "3/2"),
        ),
        (
            "ball-arity-5",
            &[
                "--operand",
                "real_lower=3/2",
                "--operand",
                "real_upper=3/2",
                "--operand",
                "imag_lower=0",
                "--operand",
                "imag_upper=0",
                "ball",
                "16",
            ],
            Request::new("ball", "", "16")
                .with_operand("real_lower", "3/2")
                .with_operand("real_upper", "3/2")
                .with_operand("imag_lower", "0")
                .with_operand("imag_upper", "0"),
        ),
        (
            "round-arity-3",
            &[
                "--operand",
                "bits=2",
                "--operand",
                "rounding=nearest",
                "round",
                "7/4",
            ],
            Request::new("round", "", "7/4")
                .with_operand("bits", "2")
                .with_operand("rounding", "nearest"),
        ),
    ];

    for (label, args, req) in cases {
        let output = run(args, b"");
        assert_eq!(status(&output), 0, "{label}: {}", stderr(&output));
        assert!(output.stderr.is_empty(), "{label}: {}", stderr(&output));
        let expected = entry_line(&req, Limits::new()).expect("library line");
        assert_eq!(output.stdout, expected, "{label}");
    }
}

// The signs of scopes change nothing for a scope that has none and does not
// read: its whole line, with the message, is that of the releases before them.
#[test]
fn a_broken_scope_without_signs_keeps_its_line() {
    let row: Row = (
        &[
            "--operand",
            "property=real",
            "--operand",
            "scope=x: real y",
            "ask",
            "x",
        ],
        "ask\t\tx\t\tproperty=real;scope=x: real y",
        1,
        "error-at\t0\t0\t0\tSyntax\t8..9\t-\t-\t-\t-\texpected `,` or the end of the input\t2\n",
    );
    assert_every_entry_gives(&[row]);
}

#[test]
fn argument_mode_numerical_command_negative_cases_and_invalid_interval() {
    let error_cases: [(&str, &[&str], &[u8]); 5] = [
        (
            "precision-zero-bits",
            &["--operand", "rounding=nearest", "precision", "0"],
            b"error\t0\t0\t0\tOutsideDomain\t",
        ),
        (
            "ball-reversed-real",
            &[
                "--operand",
                "real_lower=2",
                "--operand",
                "real_upper=1",
                "ball",
                "16",
            ],
            b"error\t0\t0\t0\tInvalidInterval\t",
        ),
        (
            "ball-reversed-imag",
            &[
                "--operand",
                "real_lower=0",
                "--operand",
                "real_upper=1",
                "--operand",
                "imag_lower=3",
                "--operand",
                "imag_upper=1",
                "ball",
                "16",
            ],
            b"error\t0\t0\t0\tInvalidInterval\t",
        ),
        (
            "round-invalid-rounding",
            &[
                "--operand",
                "bits=2",
                "--operand",
                "rounding=bogus",
                "round",
                "7/4",
            ],
            b"error-at\t0\t0\t0\tSyntax\t",
        ),
        (
            "precision-invalid-arity",
            &[
                "--operand",
                "rounding=nearest",
                "--operand",
                "abs_tolerance=1/10",
                "precision",
                "16",
            ],
            b"error\t0\t0\t0\tSyntax\t",
        ),
    ];

    for (label, args, prefix) in error_cases {
        let output = run(args, b"");
        assert_eq!(status(&output), 1, "{label}");
        assert!(output.stderr.is_empty(), "{label}: {}", stderr(&output));
        assert!(
            output.stdout.starts_with(prefix),
            "{label}: got {:?}",
            String::from_utf8_lossy(&output.stdout)
        );
    }

    // Usage errors for malformed --operand exit with 2.
    for bad_args in [
        &["--operand", "missing_equals", "eval", "1"][..],
        &["--operand", "=value", "eval", "1"],
    ] {
        let output = run(bad_args, b"");
        assert_eq!(status(&output), 2, "{bad_args:?}");
        assert!(output.stdout.is_empty());
    }
}

#[test]
fn argument_mode_runs_approx_and_matches_library_byte_for_byte() {
    let limits = Limits::new().with_max_work(50_000_000);
    let positive_and_state_cases: [(&str, &[&str], Request); 6] = [
        (
            "approx-arity-3-pi",
            &[
                "--limits",
                "max_work=50000000",
                "--operand",
                "precision=40",
                "--operand",
                "scope=-",
                "approx",
                "pi",
            ],
            Request::new("approx", "", "pi")
                .with_operand("precision", "40")
                .with_operand("scope", "-"),
        ),
        (
            "approx-arity-3-complex",
            &[
                "--limits",
                "max_work=50000000",
                "--operand",
                "precision=32",
                "--operand",
                "scope=-",
                "approx",
                "sqrt(-4) + 1",
            ],
            Request::new("approx", "", "sqrt(-4) + 1")
                .with_operand("precision", "32")
                .with_operand("scope", "-"),
        ),
        (
            "approx-arity-4-expr-binding",
            &[
                "--limits",
                "max_work=50000000",
                "--operand",
                "precision=32",
                "--operand",
                "scope=x: positive",
                "--operand",
                "binding=x=1/2",
                "approx",
                "sin(x)",
            ],
            Request::new("approx", "", "sin(x)")
                .with_operand("precision", "32")
                .with_operand("scope", "x: positive")
                .with_operand("binding", "x=1/2"),
        ),
        (
            "approx-arity-5-two-bindings",
            &[
                "--limits",
                "max_work=50000000",
                "--operand",
                "precision=32",
                "--operand",
                "scope=a: real, b: positive",
                "--operand",
                "binding=a=0",
                "--operand",
                "binding=b=8",
                "approx",
                "exp(a) + rootn(b, 3)",
            ],
            Request::new("approx", "", "exp(a) + rootn(b, 3)")
                .with_operand("precision", "32")
                .with_operand("scope", "a: real, b: positive")
                .with_operand("binding", "a=0")
                .with_operand("binding", "b=8"),
        ),
        (
            "approx-state-not-converged",
            &[
                "--limits",
                "max_work=50000000",
                "--operand",
                "precision=bits: 30; rounding: nearest; abs: 1/1000000; rel: 1/1000000; guards: 0..16; iterations: 100",
                "--operand",
                "scope=-",
                "--operand",
                "binding=x=[1, 2]",
                "approx",
                "x",
            ],
            Request::new("approx", "", "x")
                .with_operand(
                    "precision",
                    "bits: 30; rounding: nearest; abs: 1/1000000; rel: 1/1000000; guards: 0..16; iterations: 100",
                )
                .with_operand("scope", "-")
                .with_operand("binding", "x=[1, 2]"),
        ),
        (
            "approx-state-iteration-limit",
            &[
                "--limits",
                "max_work=50000000",
                "--operand",
                "precision=bits: 40; rounding: nearest; abs: 1/1000000000000; rel: 0; guards: 16..16; iterations: 1",
                "--operand",
                "scope=-",
                "approx",
                "exp(1)",
            ],
            Request::new("approx", "", "exp(1)")
                .with_operand(
                    "precision",
                    "bits: 40; rounding: nearest; abs: 1/1000000000000; rel: 0; guards: 16..16; iterations: 1",
                )
                .with_operand("scope", "-"),
        ),
    ];

    for (label, args, req) in positive_and_state_cases {
        let output = run(args, b"");
        assert_eq!(status(&output), 0, "{label}: {}", stderr(&output));
        assert!(output.stderr.is_empty(), "{label}: {}", stderr(&output));
        let expected = entry_line(&req, limits).expect("library line");
        assert_eq!(output.stdout, expected, "{label}");
    }

    let negative_cases: [(&str, &[&str], Request, &[u8]); 3] = [
        (
            "approx-invalid-binding",
            &[
                "--operand",
                "precision=32",
                "--operand",
                "scope=-",
                "--operand",
                "binding=bad",
                "approx",
                "x",
            ],
            Request::new("approx", "", "x")
                .with_operand("precision", "32")
                .with_operand("scope", "-")
                .with_operand("binding", "bad"),
            b"error-at\t0\t0\t0\tInvalidBinding\t",
        ),
        (
            "approx-invalid-interval",
            &[
                "--operand",
                "precision=32",
                "--operand",
                "scope=-",
                "--operand",
                "binding=x=[2, 1]",
                "approx",
                "x",
            ],
            Request::new("approx", "", "x")
                .with_operand("precision", "32")
                .with_operand("scope", "-")
                .with_operand("binding", "x=[2, 1]"),
            b"error-at\t0\t0\t0\tInvalidInterval\t",
        ),
        (
            "approx-outside-domain",
            &[
                "--operand",
                "precision=32",
                "--operand",
                "scope=x: positive",
                "--operand",
                "binding=x=-1",
                "approx",
                "x",
            ],
            Request::new("approx", "", "x")
                .with_operand("precision", "32")
                .with_operand("scope", "x: positive")
                .with_operand("binding", "x=-1"),
            b"error\t0\t0\t0\tOutsideDomain\t",
        ),
    ];

    for (label, args, req, prefix) in negative_cases {
        let output = run(args, b"");
        assert_eq!(status(&output), 1, "{label}");
        assert!(output.stderr.is_empty(), "{label}: {}", stderr(&output));
        assert!(output.stdout.starts_with(prefix), "{label}");
        let expected = entry_line(&req, Limits::new()).expect("library line");
        assert_eq!(output.stdout, expected, "{label}");
    }
}

/// `kalyx repl` with a script in the place of `kalyx-repl`.
#[cfg(unix)]
mod session {
    use std::fs::{OpenOptions, create_dir_all, hard_link, remove_dir_all};
    use std::os::unix::fs::OpenOptionsExt;
    use std::path::{Path, PathBuf};

    use super::*;

    /// The most that a limit can be.
    const MOST: &str = "18446744073709551615";

    /// A new directory for the test `test`, with nothing in it.
    fn directory(test: &str) -> PathBuf {
        let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(test);
        // The directory is there when the test has run before.
        let _ = remove_dir_all(&path);
        create_dir_all(&path).unwrap();
        path
    }

    /// Writes the script `script` as `kalyx-repl` in `directory`, with the
    /// permissions `mode`. No child starts meanwhile, since one that held the
    /// open file for a moment would keep the script from being executed.
    fn put_session(directory: &Path, script: &str, mode: u32) {
        let _starting = starting();
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(mode)
            .open(directory.join("kalyx-repl"))
            .unwrap();
        writeln!(file, "#!/bin/sh\n{script}").unwrap();
    }

    /// The program, linked into `directory`, with `arguments` and no other
    /// directory than `path` in `PATH`.
    fn program(directory: &Path, path: &Path, arguments: &[&str]) -> Command {
        let program = directory.join("kalyx");
        if !program.exists() {
            hard_link(PROGRAM, &program).unwrap();
        }
        let mut command = Command::new(program);
        command.args(arguments).env("PATH", path);
        command
    }

    /// Runs `command` with `input` on its standard input; its number, its
    /// status and the lines of standard output and of standard error.
    fn finish(command: &mut Command, input: &str) -> (u32, i32, Vec<String>, Vec<String>) {
        let mut child = start(
            command
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped()),
        );
        let number = child.id();
        // A program that does not start the session reads no input.
        let _ = child.stdin.take().unwrap().write_all(input.as_bytes());
        let output = child.wait_with_output().unwrap();
        let lines = |bytes: &[u8]| {
            let text = std::str::from_utf8(bytes).unwrap();
            text.lines().map(str::to_string).collect()
        };
        (
            number,
            status(&output),
            lines(&output.stdout),
            lines(&output.stderr),
        )
    }

    #[test]
    fn the_repl_replaces_the_process_and_gets_the_normal_options() {
        let here = directory("repl-options");
        // The script writes its own number and its arguments, reads a line,
        // writes it to both outputs, and ends with a status of its own.
        let script = "echo $$\nfor text; do echo \"$text\"; done\nread line\n\
                      echo \"$line\"\necho \"$line\" >&2\nexit 7";
        put_session(&here, script, 0o755);
        let defaults = "max_input_bytes=65536;max_output_bytes=65536;max_depth=128;\
                        max_nodes=8192;max_storage_bytes=262144;max_integer_bits=4096;\
                        max_exponent=4096";
        for (options, limits, deadline) in [
            (
                &[][..],
                format!("max_work=100000;{defaults};max_frames=32"),
                None,
            ),
            (
                &[
                    "--work",
                    MOST,
                    "--deadline",
                    "3ms",
                    "--limits",
                    "max_frames=5",
                ],
                format!("max_work={MOST};{defaults};max_frames=5"),
                Some("3000000ns"),
            ),
        ] {
            let arguments = [options, &["repl"]].concat();
            let run = finish(&mut program(&here, &here, &arguments), "a line\n");
            let mut out = vec![run.0.to_string(), "--limits".to_string(), limits];
            if let Some(deadline) = deadline {
                out.extend(["--deadline".to_string(), deadline.to_string()]);
            }
            out.push("a line".to_string());
            assert_eq!(run, (run.0, 7, out, vec!["a line".to_string()]));
        }
    }

    #[test]
    fn a_missing_companion_exits_with_3() {
        let here = directory("repl-missing");
        let missing = finish(&mut program(&here, &here, &["repl"]), "");
        // One that is there but cannot be executed is not passed over for the
        // one that `PATH` finds.
        let path = directory("repl-missing-path");
        put_session(&path, "echo path", 0o755);
        put_session(&here, "echo beside", 0o644);
        let barred = finish(&mut program(&here, &path, &["repl"]), "");
        for (_, status, out, err) in [missing, barred] {
            assert_eq!((status, out.len()), (3, 0), "{err:?}");
            assert!(err[0].starts_with("kalyx: cannot start "), "{err:?}");
            assert!(err[0].contains("kalyx-repl: "), "{err:?}");
            let advice = err[1..].join(" ");
            assert!(advice.contains("beside kalyx or on PATH"), "{advice}");
            assert!(
                advice.contains("cargo install --locked --path repl installs it"),
                "{advice}"
            );
        }
    }

    #[test]
    fn the_companion_beside_the_program_comes_first() {
        let here = directory("repl-beside");
        let path = directory("repl-path");
        put_session(&path, "echo path", 0o755);
        let run = finish(&mut program(&here, &path, &["repl"]), "");
        assert_eq!((run.1, run.2), (0, vec!["path".to_string()]));
        put_session(&here, "echo beside", 0o755);
        let run = finish(&mut program(&here, &path, &["repl"]), "");
        assert_eq!((run.1, run.2), (0, vec!["beside".to_string()]));
    }

    #[test]
    fn the_repl_command_rejects_other_arguments() {
        let here = directory("repl-rejects");
        put_session(&here, "echo started", 0o755);
        for arguments in [
            &["--var", "x", "repl"][..],
            &["--operand", "a=b", "repl"],
            &["repl", "extra"],
            &["repl", ""],
            &["repl", "--work", "5"],
            &["--work", "5", "--limits", "work=5", "repl"],
            &["--deadline", "5", "repl"],
        ] {
            let (_, status, out, err) = finish(&mut program(&here, &here, arguments), "");
            assert_eq!((status, out.len()), (2, 0), "{arguments:?}");
            assert!(err[0].starts_with("kalyx: "), "{err:?}");
        }
        // In line mode `repl` is the name of no operation, as before.
        let (_, status, out, _) = finish(&mut program(&here, &here, &[]), "repl\t\t1\n");
        assert_eq!(status, 1);
        assert!(out[0].contains("\tUnsupported\t"), "{out:?}");
    }
}
