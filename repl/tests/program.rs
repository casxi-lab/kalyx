//! The program `kalyx-repl`, run as a process: the lines that it shares with
//! the library, its commands, its diagnostics and its exit statuses.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    reason = "the helpers of the tests unwrap their results and panic on a malformed case, as the tests do"
)]

mod common;

use std::fs::File;
use std::io::Write;
use std::process::{Command, Stdio};

use common::{Ran, Running, library, set, starting};
use kalyx::Request;
use kalyx::command::operations;

/// The program built from this package.
const PROGRAM: &str = env!("CARGO_BIN_EXE_kalyx-repl");

/// Runs the program with `arguments` on `input`.
fn run(arguments: &[&str], input: &str) -> Ran {
    let mut program = Running::start(Command::new(PROGRAM).args(arguments));
    program.write(input);
    program.end()
}

/// Runs the program on `input` and asserts that its lines are those of the
/// library for `requests`.
fn answers(input: &str, requests: &[Request]) -> Ran {
    let ran = run(&[], input);
    assert_eq!(ran.out, library(requests), "{input}");
    assert_eq!(ran.err.len(), 0, "{ran:?}");
    ran
}

/// The request of `operation` without a variable.
fn request(operation: &str, input: &str) -> Request {
    Request::new(operation, "", input)
}

/// The fields of version and of text of a line of a value.
fn value(version: u64, text: &str) -> String {
    format!("value\t0\t{version}\t0\t{text}")
}

#[test]
fn a_failed_request_leaves_the_session_as_it_was() {
    let ran = run(&[], "let a = 1/3\neval 1/0\neval a\n");
    assert_eq!(ran.kinds(), ["committed", "error DivisionByZero", "value"]);
    assert_eq!(ran.out[2], value(1, "1/3"));
    assert_eq!((ran.status, ran.err.len()), (1, 0));
}

#[test]
fn a_usage_error_leaves_the_session_as_it_was() {
    let ran = run(&[], "let a = 1/3\nat x\neval a\n");
    assert_eq!(ran.kinds(), ["committed", "value"]);
    assert_eq!(ran.out[1], value(1, "1/3"));
    assert_eq!(ran.err.len(), 1);
    assert!(ran.err[0].starts_with("kalyx-repl: line 2: bytes 0..4: "));
    assert_eq!(ran.status, 2);
}

#[test]
fn the_line_number_counts_every_line() {
    let long = "x".repeat(70_000);
    let ran = run(&[], &format!("\n  \n{long}\neval 1\n:nope\n"));
    let places: Vec<&str> = ran
        .err
        .iter()
        .map(|line| line.split(": ").nth(1).unwrap())
        .collect();
    assert_eq!(places, ["line 3", "line 5"]);
    assert_eq!((ran.out.len(), ran.status), (1, 2));
}

#[test]
fn malformed_commands_do_not_hide_following_valid_calculations() {
    let ran = run(
        &[],
        ":nope\n:get absent\nlet bad name=2\nlet a=\nsubs x; x=1; x=2\nat x\ngcd x; x; x\n\
         expand t --var t extra\n:quit extra\n2+2\n",
    );
    let numbers: Vec<&str> = ran
        .err
        .iter()
        .map(|line| line.split(": ").nth(1).unwrap())
        .collect();
    assert_eq!(
        numbers,
        ["line 1", "line 4", "line 5", "line 6", "line 7", "line 9"]
    );
    assert_eq!(ran.out.len(), 4);
    assert!(
        ran.out[..3].iter().all(|line| line.starts_with("error")),
        "{ran:?}"
    );
    assert_eq!(ran.out[3], value(0, "4"));
    assert_eq!(ran.status, 2);
}

#[test]
fn the_reading_commands_run_the_session_operations() {
    let get = |name: &str| request("session-get", "").with_operand("name", name);
    let vars = || request("session-vars", "");
    let ran = answers(
        ":vars\nlet b = 2\nlet a = [1, 2]\n:vars\n:get a\n:get b\n:get absent\n:get pi\n:vars\n",
        &[
            vars(),
            set("b", request("literal", "2")),
            set("a", request("literal", "[1, 2]")),
            vars(),
            get("a"),
            get("b"),
            get("absent"),
            get("pi"),
            vars(),
        ],
    );
    assert_eq!(ran.kinds()[1..3], ["committed", "committed"]);
    // Both names are bound, and stand in ascending order.
    let shown = |line: usize| ran.out[line].split('\t').nth(5);
    assert_eq!(shown(3), Some(r#"list("a", "b")"#));
    assert_eq!(shown(4), Some("list(1, 2)"));
    assert_eq!(ran.out[5], value(2, "2"));
    assert_eq!(ran.out[3], ran.out[8]);
    assert_eq!(ran.status, 1);
}

#[test]
fn the_clear_command_commits() {
    let clear = || request("session-clear", "");
    let ran = answers(
        "let a = 1\nassume x: positive\nlet b = 2\n:clear a\n:clear a\n:clear\n:vars\nassumptions\n",
        &[
            set("a", request("literal", "1")),
            request("assume", "x: positive"),
            set("b", request("literal", "2")),
            clear().with_operand("name", "a"),
            clear().with_operand("name", "a"),
            clear(),
            request("session-vars", ""),
            request("assumptions", ""),
        ],
    );
    let kinds = ran.kinds();
    assert!(kinds[..6].iter().all(|kind| kind == "committed"), "{ran:?}");
    assert!(ran.out[7].contains("positive"), "{ran:?}");
    assert_eq!(ran.status, 0);
}

#[test]
fn the_help_lists_every_operation_and_every_command() {
    let help = run(&[], ":help\n");
    assert_eq!((help.status, help.err.len()), (0, 0));
    for text in [
        ":get NAME",
        ":vars",
        ":clear [NAME]",
        ":help [OPERATION]",
        ":quit",
        ":exit",
        "let NAME = ",
        "; ROLE=TEXT",
        "--var NAME",
        "--limits LIMITS",
        "--work N",
        "--deadline DURATION",
    ] {
        assert!(help.out.iter().any(|line| line.contains(text)), "{text}");
    }
    for operation in operations() {
        let name = operation.name();
        let one = run(&[], &format!(":help {name}\n"));
        assert_eq!((one.status, one.out.len()), (0, 2), "{name}");
        // The first line has the name and the operands, the second one the
        // summary, and the whole help has both.
        let mut words = one.out[0].split_whitespace();
        assert_eq!(words.next(), Some(name));
        for (word, read) in [
            ("VARIABLE", operation.reads_variable()),
            ("INPUT", operation.reads_input()),
        ] {
            let written = words.clone().any(|other| other == word);
            assert_eq!(written, read, "{name}: {word}");
        }
        for role in operation.roles() {
            let bare = |word: &str| word.trim_matches(['[', ']', '.']) == role.name();
            assert!(words.clone().any(bare), "{name}: {}", role.name());
        }
        assert_eq!(one.out[1].trim(), operation.summary());
        assert!(help.out.windows(2).any(|lines| lines == one.out), "{name}");
    }
    for line in [":help nosuch", ":help :get", ":help gcd lcm"] {
        let ran = run(&[], &format!("let a = 1\n{line}\neval a\n"));
        assert_eq!((ran.status, ran.err.len()), (2, 1), "{line}");
        assert_eq!(ran.out[1..], [value(1, "1")], "{line}");
    }
}

#[test]
fn the_session_ends_with_the_highest_status() {
    for (input, answers, status) in [
        ("", 0, 0),
        (":quit\neval 1\n:nope\n", 0, 0),
        ("eval 1/0\n:exit\n:nope\n", 1, 1),
        (":nope\neval 1/0\n:quit", 1, 2),
        (":quit extra\neval 1\n", 1, 2),
        (":exit extra\neval 1", 1, 2),
        ("eval 1/0\neval 1", 2, 1),
    ] {
        let ran = run(&[], input);
        assert_eq!((ran.out.len(), ran.status), (answers, status), "{input:?}");
    }
}

#[test]
fn let_binds_what_session_set_binds() {
    let precision = "bits: 30; rounding: nearest; abs: 1/1000000; rel: 1/1000000; \
                     guards: 0..16; iterations: 100";
    let ran = answers(
        &format!(
            "let a = 1/3\n\
             --var x let g = gcd x^2 - 1; right=x - 1\n\
             --var x let d = diff a*x^2\n\
             let s = approx y; precision={}; scope=-; binding=y=[1, 2]\n\
             let pi = 3\n\
             let a = 1/0\n\
             eval a\n\
             :vars\n",
            precision.replace(';', "\\;")
        ),
        &[
            set("a", request("literal", "1/3")),
            set(
                "g",
                Request::new("gcd", "x", "x^2 - 1").with_operand("right", "x - 1"),
            ),
            set("d", Request::new("diff", "x", "a*x^2")),
            set(
                "s",
                request("approx", "y")
                    .with_operand("precision", precision)
                    .with_operand("scope", "-")
                    .with_operand("binding", "y=[1, 2]"),
            ),
            set("pi", request("literal", "3")),
            set("a", request("literal", "1/0")),
            request("eval", "a"),
            request("session-vars", ""),
        ],
    );
    let kinds = ran.kinds();
    assert_eq!(kinds[..4], ["committed", "committed", "committed", "state"]);
    assert_eq!(ran.out[6], value(3, "1/3"));
    assert_eq!(ran.status, 1);
}

#[test]
fn the_startup_options_hold_for_every_line() {
    let ran = run(
        &["--work", "1"],
        "eval 1+1\n--work 1000 eval 1+1\n--limits max_nodes=9 eval 1+1\neval 1+1\n",
    );
    // An option of a line changes the limits of the start, not the default ones.
    let limit = "error ResourceLimit";
    assert_eq!(ran.kinds(), [limit, "value", limit, limit]);
    let ran = run(
        &["--deadline", "0s"],
        "eval 1\n--deadline 1000s eval 1\neval 1\n",
    );
    let late = "error DeadlineExceeded";
    assert_eq!(ran.kinds(), [late, "value", late]);
    // The bound of a line is that of the start, whatever the line says.
    let line = "--limits max_input_bytes=9 eval 1+1\n";
    let ran = run(&["--limits", "max_input_bytes=8"], line);
    assert_eq!(
        (ran.status, ran.out.len(), ran.err.len()),
        (2, 0, 1),
        "{ran:?}"
    );
}

#[test]
fn invalid_arguments_end_the_program_before_the_session() {
    for arguments in [
        &["--var", "x"][..],
        &["eval", "1"],
        &["--work"],
        &["--help"],
    ] {
        let ran = run(arguments, "eval 1\n");
        assert_eq!((ran.status, ran.out.len()), (2, 0), "{arguments:?}");
        assert!(ran.err[0].starts_with("kalyx-repl: "), "{ran:?}");
        assert!(ran.err.iter().any(|line| line.starts_with("Usage: ")));
    }
}

#[test]
fn the_exit_status_is_the_highest_of_the_session() {
    for (input, status) in [
        ("eval 1\n", 0),
        ("\n  \n:help\n", 0),
        ("eval 1/0\neval 1\n", 1),
        ("--limits max_output_bytes=12 eval 1/3\neval 1\n", 1),
        (":nope\neval 1\n", 2),
        ("eval 1/0\n:nope\neval 1/0\n", 2),
    ] {
        assert_eq!(run(&[], input).status, status, "{input:?}");
    }

    // A directory opens as standard input, but no byte can be read from it.
    let mut child = Command::new(PROGRAM);
    child.stdin(File::open(env!("CARGO_MANIFEST_DIR")).unwrap());
    let output = child.output().unwrap();
    let ran = Ran::new(
        output.status.code().unwrap(),
        &output.stdout,
        &output.stderr,
    );
    assert_eq!(ran.err, ["kalyx-repl: cannot read standard input"]);
    assert_eq!((ran.status, ran.out.len()), (3, 0));

    // The first line that cannot be written ends the session.
    for line in ["eval 1\n", "eval 1/0\n", ":help\n"] {
        let starting = starting();
        let mut child = Command::new(PROGRAM)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        drop(child.stdout.take());
        drop(starting);
        let mut stdin = child.stdin.take().unwrap();
        // The program may end before it has read all of its input.
        let _ = stdin.write_all(format!("{line}:nope\n").as_bytes());
        drop(stdin);
        let output = child.wait_with_output().unwrap();
        let ran = Ran::new(output.status.code().unwrap(), b"", &output.stderr);
        assert_eq!(ran.err, ["kalyx-repl: cannot write to standard output"]);
        assert_eq!(ran.status, 3);
    }
}

#[test]
fn no_prompt_is_written_when_the_input_is_no_terminal() {
    let ran = run(&[], "eval 1\n\neval 2\n");
    assert_eq!((ran.out.len(), ran.err.len()), (2, 0), "{ran:?}");
}
