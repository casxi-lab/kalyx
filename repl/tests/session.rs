//! The session, run in the process of the test: the syntax of a line against
//! its fixture and against random requests, the bound of a line, and the clock
//! and the probe of each request.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    reason = "the helpers of the tests unwrap their results and panic on a malformed case, as the tests do"
)]

mod common;

use std::io::{self, BufRead, ErrorKind, Read};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use common::{Ran, Script, Step, Watched, converse, polls, session};
use kalyx::command::{OperationMeta, RolePresence, operation, operations};
use kalyx::context::{Clock, MonotonicClock};
use kalyx::{Limits, Request};
use kalyx_repl::Program;
use kalyx_repl::line::{Line, Usage, read};
use kalyx_repl::options::Startup;
use kalyx_repl::signal::Interrupt;

/// The cases of the line syntax: a line, how it reads, and what a new session
/// answers. In a line and a request, `\t`, `\r`, `\0` and `\u` write a tab, a
/// carriage return, a zero byte and a no-break space, and `\\` a backslash.
const LINES: &str = include_str!("fixtures/lines.tsv");

/// The text that a field of [`LINES`] writes.
fn unescaped(field: &str) -> String {
    let mut characters = field.chars();
    let mut text = String::new();
    while let Some(character) = characters.next() {
        text.push(match character {
            '\\' => match characters.next().unwrap() {
                't' => '\t',
                'r' => '\r',
                '0' => '\0',
                'u' => '\u{a0}',
                '\\' => '\\',
                other => panic!("{field}: {other}"),
            },
            other => other,
        });
    }
    text
}

/// A request as the fixture writes it.
fn shown(request: &Request) -> String {
    let mut text = format!(
        "{} | {} | {}",
        request.operation, request.variable, request.input
    );
    for operand in &request.operands {
        text += &format!(" | {}={}", operand.role, operand.text);
    }
    text
}

#[test]
fn every_line_reads_as_the_fixture_says() {
    let mut rows = 0;
    for row in LINES.lines().skip(1) {
        let fields: Vec<&str> = row.split('\t').collect();
        let [_, line, reading, translation, status, output, span] = fields[..] else {
            panic!("{row}");
        };
        let line = unescaped(line);
        let found = match read(line.as_bytes()) {
            Ok(Line::Blank) => ("blank".to_string(), "-".to_string(), "-".to_string()),
            Ok(Line::Quit) => ("quit".to_string(), "-".to_string(), "-".to_string()),
            Ok(Line::Help(about)) => {
                let name = about.map_or("-", OperationMeta::name);
                ("help".to_string(), name.to_string(), "-".to_string())
            }
            Ok(Line::Run(calculation)) => {
                let reading = match &calculation.name {
                    Some(name) => format!("let {name}"),
                    None => "request".to_string(),
                };
                (reading, shown(&calculation.request), "-".to_string())
            }
            Err(Usage {
                problem,
                start,
                end,
            }) => ("usage".to_string(), problem, format!("{start}..{end}")),
        };
        let expected = (
            reading.to_string(),
            unescaped(translation),
            span.to_string(),
        );
        assert_eq!(found, expected, "{row}");

        let ran = session(format!("{line}\n"));
        assert_eq!(ran.status.to_string(), status, "{row}: {ran:?}");
        if reading == "help" {
            assert!(!ran.out.is_empty(), "{row}");
        } else {
            let kinds = if output == "-" {
                vec![]
            } else {
                vec![output.to_string()]
            };
            assert_eq!(ran.kinds(), kinds, "{row}: {ran:?}");
        }
        // Standard error holds the place of a usage error, or says that the
        // result has no line.
        let quiet = output != "-" || matches!(reading, "help" | "blank" | "quit");
        assert_eq!(ran.err.len(), usize::from(!quiet), "{row}: {ran:?}");
        if reading == "usage" {
            let start = format!("kalyx-repl: line 1: bytes {span}: {translation}");
            assert_eq!(ran.err, [unescaped(&start)], "{row}");
        }
        rows += 1;
    }
    assert_eq!(rows, 164);
}

#[test]
fn a_problem_that_the_fixture_does_not_show_has_its_place() {
    let both = "--work and --limits both set max_work";
    let roles = "missing operand bits, rounding";
    let encoding = "the line is not UTF-8";
    for (line, problem, start, end) in [
        // Of two options in conflict the later one has the place.
        (&b"--limits work=6 --work 5 eval 1"[..], both, 16, 22),
        // The conflict comes before what follows the options.
        (b"--work 5 --limits work=6", both, 9, 17),
        (b"--work 5 --limits work=6 :vars", both, 9, 17),
        (b"--work 5 --limits work=6 let a", both, 9, 17),
        // All the missing roles are named.
        (b"round 7/4", roles, 0, 9),
        // A sequence that the line cuts short goes to its end, an invalid one
        // to the byte that cannot follow.
        (b"eval \xe2\x82", encoding, 5, 7),
        (b"eval \xe2\x82 1", encoding, 5, 7),
        (b"eval \xff\xff", encoding, 5, 6),
        // It comes before an unknown command.
        (b":nope \xff", encoding, 6, 7),
    ] {
        let found = read(line);
        let expected = Usage {
            problem: problem.to_string(),
            start,
            end,
        };
        assert_eq!(found, Err(expected), "{}", line.escape_ascii());
    }
    // A vertical tab is no white space of a line, so it is for the library.
    let ran = session("\u{b}eval 1\n");
    assert_eq!((ran.kinds(), ran.status), (vec!["error Syntax".into()], 1));
}

/// A sequence of numbers that is the same in every run.
struct Random(u64);

impl Random {
    /// The next number, below `bound`.
    fn below(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) as usize % bound
    }

    /// A text of up to `most` of the pieces `from`.
    fn text(&mut self, from: &[&str], most: usize) -> String {
        let length = self.below(most + 1);
        (0..length).map(|_| from[self.below(from.len())]).collect()
    }
}

/// The pieces of the random texts: what the syntax gives a meaning, and other
/// characters of one and of more bytes.
const PIECES: [&str; 26] = [
    "a", "x", "1", "+", "=", " ", "  ", "\t", "\n", "\r", ";", "\\", "\"", "(", ")", "[", "]", "{",
    "}", ":", "-", "--", "é", "\u{a0}", "\0", "∫",
];

/// `text` as a line writes it.
fn escaped(text: &str) -> String {
    let last = text.len().saturating_sub(1);
    let mut line = String::new();
    for (at, character) in text.char_indices() {
        match character {
            '\t' => line += "\\t",
            '\n' => line += "\\n",
            '\r' => line += "\\r",
            ' ' if at == 0 || at == last => line += "\\ ",
            '\\' | ';' | '"' | '(' | ')' | '[' | ']' | '{' | '}' => {
                line.push('\\');
                line.push(character);
            }
            _ => line.push(character),
        }
    }
    line
}

/// How many random requests are read back, and as many random texts. In a
/// debug build both take about a second.
const ROUNDS: usize = 100_000;

#[test]
fn a_request_written_as_a_line_reads_back() {
    let mut random = Random(0x9e37_79b9_7f4a_7c15);
    for _ in 0..ROUNDS {
        let known = operations()[random.below(operations().len())];
        let variable = random.text(&["x", "y", "é", "-", ";", "\\", ":"], 2);
        let mut request = Request::new(known.name(), &variable, "");
        let mut parts = Vec::new();
        // The input of a definition and of a call starts with the operation.
        let named = ["fn", "call"].contains(&known.name());
        let start = if named {
            format!("{} ", known.name())
        } else {
            String::new()
        };
        if known.reads_input() {
            let rest = random.text(&PIECES, 8) + "x";
            parts.push(start.clone() + &escaped(&rest));
            request.input = start + &rest;
        }
        let required = known.roles().iter().filter(|role| {
            matches!(
                role.presence(),
                RolePresence::Required | RolePresence::RequiredRepeatable
            )
        });
        let mut roles: Vec<&str> = required.map(|role| role.name()).collect();
        for _ in 0..random.below(3) {
            roles.push(["bogus", "a b", "é", ":"][random.below(4)]);
        }
        for role in roles {
            let text = random.text(&PIECES, 8);
            parts.push(format!("{role}={}", escaped(&text)));
            request = request.with_operand(role, &text);
        }
        let name = (random.below(2) == 0).then(|| random.text(&["a", "b", "é"], 2) + "n");
        let mut line = String::new();
        if !variable.is_empty() {
            line += &format!("--var {variable} ");
        }
        if let Some(name) = &name {
            line += &format!("let {name} = ");
        }
        if !named {
            line += &format!("{} ", known.name());
        }
        line += &parts.join("; ");
        match read(line.as_bytes()) {
            Ok(Line::Run(found)) => {
                assert_eq!((found.name, found.request), (name, request), "{line:?}")
            }
            other => panic!("{line:?}: {other:?}"),
        }
    }
}

#[test]
fn any_text_reads_and_a_problem_has_its_place_in_the_line() {
    let words = [
        "let ",
        "eval ",
        "gcd ",
        "session-vars",
        "--var ",
        "--work ",
        "--limits ",
        "--deadline ",
        ":get ",
        ":help ",
        ":clear",
        "right=",
        "point=",
        "=",
        "; ",
        "5",
        "max_work=1",
    ];
    let pieces: Vec<&str> = PIECES.into_iter().chain(words).collect();
    let mut random = Random(0x2545_f491_4f6c_dd1d);
    for _ in 0..ROUNDS {
        let line = random.text(&pieces, 10);
        if let Err(Usage { start, end, .. }) = read(line.as_bytes()) {
            assert!(
                start <= end && line.get(start..end).is_some(),
                "{line:?}: {start}..{end}"
            );
        }
    }
}

#[test]
fn the_line_syntax_is_not_in_the_dispatch_table() {
    for name in [
        "repl", "let", ":get", ":vars", ":clear", ":help", ":quit", ":exit",
    ] {
        assert_eq!(operation(name), None);
    }
}

/// A clock that shows the number it shares.
#[derive(Clone)]
struct Shown(Arc<AtomicU64>);

impl Clock for Shown {
    fn now(&mut self) -> u64 {
        self.0.load(Ordering::SeqCst)
    }

    fn fork(&self) -> Box<dyn Clock> {
        Box::new(self.clone())
    }
}

#[test]
fn the_deadline_of_each_request_starts_when_the_request_starts() {
    let time = Arc::new(AtomicU64::new(0));
    let ahead = |nanos: u64| {
        let time = Arc::clone(&time);
        move || {
            time.fetch_add(nanos, Ordering::SeqCst);
        }
    };
    let line = || Step::Bytes(b"eval 1/3 + 1/6\n".to_vec());
    let input = Script::new([
        line(),
        Step::Do(Box::new(ahead(10_000))),
        line(),
        line(),
        line(),
    ]);
    let mut requests = 0;
    let program = Program {
        startup: Startup {
            deadline: Some(1_000),
            ..Startup::default()
        },
        interrupt: Interrupt::new(),
        clock: || Box::new(Shown(Arc::clone(&time))),
        probe: |probe| {
            requests += 1;
            let third = requests == 3;
            let pass = ahead(1_000);
            Box::new(Watched::new(probe, move |poll| {
                if third && poll == 1 {
                    pass();
                }
            }))
        },
        prompt: false,
    };
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let status = program.converse(&mut { input }, &mut out, &mut err);
    let ran = Ran::new(status.into(), &out, &err);
    assert_eq!(
        ran.kinds(),
        ["value", "value", "error DeadlineExceeded", "value"]
    );
    assert!(
        ran.out
            .iter()
            .all(|line| line.split('\t').nth(2) == Some("0")),
        "{ran:?}"
    );
    assert_eq!((ran.status, ran.err.len()), (1, 0));
}

#[test]
fn a_line_over_the_input_limit_is_drained_and_the_session_continues() {
    let startup = Startup {
        limits: Limits::new().with_max_input_bytes(8),
        deadline: None,
    };
    let long = "kalyx-repl: line 1: the line has more than max_input_bytes=8 bytes";
    for (line, answer) in [
        ("eval 11", Some("11")),
        ("eval 1+1", Some("2")),
        ("eval 1+11", None),
        ("eval 1 \r", Some("1")),
        ("eval 1+1\r", None),
        ("eval 1+1111111111111111111111", None),
    ] {
        for size in [1, 7, 8192] {
            for (rest, more) in [("\n1+4\n", Some("5")), ("\n1+4", Some("5")), ("", None)] {
                let input = Script::chunks(format!("{line}{rest}").as_bytes(), size);
                let ran = converse(startup, &Interrupt::new(), input);
                let answers: Vec<&str> = ran
                    .out
                    .iter()
                    .map(|line| line.split('\t').next_back().unwrap())
                    .collect();
                let expected: Vec<&str> = answer.into_iter().chain(more).collect();
                assert_eq!(answers, expected, "{line:?} {size} {rest:?}: {ran:?}");
                let problems = if answer.is_some() { &[][..] } else { &[long] };
                assert_eq!(ran.err, problems, "{line:?} {size} {rest:?}");
                assert_eq!(ran.status, if answer.is_some() { 0 } else { 2 });
            }
        }
    }
}

#[test]
fn oversized_and_invalid_utf8_lines_recover_and_eof_accepts_last_line() {
    let mut input = vec![b'x'; 70_000];
    input.extend_from_slice(b"\n\xff\nlet a=2\na+3");
    let ran = session(&input);
    assert_eq!(
        ran.err,
        [
            "kalyx-repl: line 1: the line has more than max_input_bytes=65536 bytes",
            "kalyx-repl: line 2: bytes 0..1: the line is not UTF-8",
        ]
    );
    assert_eq!(ran.kinds(), ["committed", "value"]);
    assert_eq!(ran.out[1], "value\t0\t1\t0\t5");
    assert_eq!(ran.status, 2);
}

#[test]
fn a_signal_drops_the_line_that_it_interrupts() {
    let bytes = |text: &str| Step::Bytes(text.as_bytes().to_vec());
    let interrupt = Interrupt::new();
    let signal = || {
        let interrupt = interrupt.clone();
        Step::Do(Box::new(move || interrupt.set()))
    };
    let run = |steps: Vec<Step>| {
        let ran = converse(Startup::default(), &interrupt, Script::new(steps));
        assert_eq!((ran.status, ran.err.len()), (0, 0), "{ran:?}");
        ran.out
    };
    let value = |text: &str| format!("value\t0\t0\t0\t{text}");
    // Before the line: the line runs.
    assert_eq!(run(vec![signal(), bytes("1+1\n")]), [value("2")]);
    // After a part of it: the line is dropped to its end, and the next runs.
    assert_eq!(
        run(vec![bytes("1+"), signal(), bytes("1\n2+2\n")]),
        [value("4")]
    );
    assert_eq!(
        run(vec![bytes("1+"), signal(), bytes("1"), bytes("1\n2+2\n")]),
        [value("4")]
    );
    assert_eq!(run(vec![bytes("1+1"), signal()]), Vec::<String>::new());
    // The next line was read with the one that the signal ends.
    assert_eq!(
        run(vec![bytes("1+1\n2+2\n"), signal(), bytes("3+3\n")]).len(),
        3
    );
    // A dropped line has a number, as every other line.
    let steps = [bytes("1+"), signal(), bytes("1\n:nope\n")];
    let ran = converse(Startup::default(), &interrupt, Script::new(steps));
    assert_eq!((ran.status, ran.out.len(), ran.err.len()), (2, 0, 1));
    assert!(ran.err[0].starts_with("kalyx-repl: line 2: "), "{ran:?}");
}

/// An input of whole lines that sets the flag when the session has taken the
/// line `last` from it, counted from 1: after the flag was cleared for this
/// line, and before its request starts.
struct Late<'a> {
    bytes: &'a [u8],
    taken: u32,
    last: u32,
    interrupt: Interrupt,
}

impl Read for Late<'_> {
    fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
        panic!("the session reads with fill_buf and consume")
    }
}

impl BufRead for Late<'_> {
    fn fill_buf(&mut self) -> io::Result<&[u8]> {
        Ok(self.bytes)
    }

    fn consume(&mut self, amount: usize) {
        self.bytes = &self.bytes[amount..];
        self.taken += 1;
        if self.taken == self.last {
            self.interrupt.set();
        }
    }
}

#[test]
fn a_signal_between_reading_a_line_and_its_request_cancels_the_request() {
    let signalled = |last: u32| {
        let interrupt = Interrupt::new();
        let input = Late {
            bytes: b"let a = 1/3\na + 1/6\n\n:nope\n:help eval\na + 1/6\n",
            taken: 0,
            last,
            interrupt: interrupt.clone(),
        };
        converse(Startup::default(), &interrupt, input)
    };
    let whole = signalled(0);
    let half = "value\t0\t1\t0\t1/2";
    assert_eq!(whole.kinds()[..2], ["committed", "value"]);
    assert_eq!((whole.out[1].as_str(), whole.status), (half, 2));
    // The binding is not made, and the next request runs.
    let first = signalled(1);
    assert_eq!(first.kinds()[..2], ["error Cancelled", "value"]);
    assert_eq!(first.out[1], "value\t0\t0\t0\t1/6 + a");
    // The binding of the line before stays.
    let second = signalled(2);
    assert_eq!(second.kinds()[..2], ["committed", "error Cancelled"]);
    assert_eq!(second.out.last().unwrap(), half);
    // On a line that asks for no request it cancels none.
    for last in 3..=5 {
        assert_eq!(signalled(last), whole, "{last}");
    }
}

#[test]
fn an_interrupted_read_is_read_again() {
    let bytes = |text: &str| Step::Bytes(text.as_bytes().to_vec());
    let interrupted = || Step::Error(ErrorKind::Interrupted);
    let steps = [
        interrupted(),
        bytes("1+"),
        interrupted(),
        interrupted(),
        bytes("1\n"),
        interrupted(),
    ];
    let ran = converse(Startup::default(), &Interrupt::new(), Script::new(steps));
    assert_eq!(ran.out, ["value\t0\t0\t0\t2"]);
    assert_eq!((ran.status, ran.err.len()), (0, 0));
}

#[test]
fn the_prompt_comes_before_each_line_and_not_on_standard_output() {
    let program = Program {
        startup: Startup::default(),
        interrupt: Interrupt::new(),
        clock: || Box::new(MonotonicClock::new()),
        probe: |probe| Box::new(probe),
        prompt: true,
    };
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let status = program.converse(&mut &b"1\n\n2"[..], &mut out, &mut err);
    assert_eq!(status, 0);
    assert_eq!(out, b"value\t0\t0\t0\t1\nvalue\t0\t0\t0\t2\n");
    assert_eq!(err, "kalyx> ".repeat(4).as_bytes());
}

/// Runs `lines` in a session whose first request finds, at its poll `at`, that
/// Ctrl-C has set the flag.
fn cancelled_at(at: u64, lines: &str) -> Ran {
    let interrupt = Interrupt::new();
    let mut requests = 0;
    let program = Program {
        startup: Startup::default(),
        interrupt: interrupt.clone(),
        clock: || Box::new(MonotonicClock::new()),
        probe: |probe| {
            requests += 1;
            let first = requests == 1;
            let interrupt = interrupt.clone();
            Box::new(Watched::new(probe, move |poll| {
                if first && poll == at {
                    interrupt.set();
                }
            }))
        },
        prompt: false,
    };
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let status = program.converse(&mut lines.as_bytes(), &mut out, &mut err);
    Ran::new(status.into(), &out, &err)
}

#[test]
fn a_cancellation_at_every_charge_leaves_the_session_whole() {
    let (ran, written) = polls(Some("a"), &Request::new("literal", "", "1/3"));
    assert!(ran > 1 && written > 1, "{ran} {written}");
    for at in 1..=ran + written + 1 {
        let found = cancelled_at(at, "let a = 1/3\na\n");
        let (kinds, value, status) = if at <= ran {
            // The error names the operand that was being read, if there was one.
            let named = found.out[0].starts_with("error-at");
            let cancelled = if named {
                "error-at Cancelled"
            } else {
                "error Cancelled"
            };
            (vec![cancelled, "value"], "value\t0\t0\t0\ta", 1)
        } else if at <= ran + written {
            (vec!["value"], "value\t0\t1\t0\t1/3", 1)
        } else {
            (vec!["committed", "value"], "value\t0\t1\t0\t1/3", 0)
        };
        assert_eq!(found.kinds(), kinds, "{at}: {found:?}");
        assert_eq!(found.out.last().unwrap(), value, "{at}");
        assert_eq!(found.status, status, "{at}");
        let unwritten = at > ran && at <= ran + written;
        assert_eq!(found.err.len(), usize::from(unwritten), "{at}: {found:?}");
        if unwritten {
            assert!(found.err[0].starts_with("kalyx-repl: line 1: the result has no line: "));
            assert!(found.err[0].ends_with(" its version is 1"), "{found:?}");
        }
    }
}

#[test]
fn a_cancelled_error_line_falls_back_to_the_error() {
    let (ran, written) = polls(None, &Request::new("eval", "", "1/0"));
    let whole = session("eval 1/0\neval 1\n");
    assert_eq!(whole.kinds(), ["error DivisionByZero", "value"]);
    assert_eq!(whole.status, 1);
    assert!(written > 1);
    for at in ran + 1..=ran + written {
        assert_eq!(cancelled_at(at, "eval 1/0\neval 1\n"), whole, "{at}");
    }
}
