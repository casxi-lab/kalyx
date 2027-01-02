//! The limits, the cancellation and the deadline of a request in a session:
//! at every bound the session gives the lines of the library byte for byte,
//! the status and the diagnostics of its contract, and keeps its bindings, its
//! assumptions and its version unless the request has committed. Then deep
//! nesting on a small stack, and random lines.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    reason = "the helpers of the tests unwrap their results and panic on a malformed case, as the tests do"
)]

mod common;

use std::process::Command;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread::Builder;

use common::{
    Counting, Library, Ran, Random, Running, Watched, calculation, cancelled_at, context, converse,
    plain, request,
};
use kalyx::command::serialize;
use kalyx::context::{CancelFlag, Clock, MonotonicClock};
use kalyx::session::Session;
use kalyx::{ErrorKind, LimitField, LimitId, Limits, Outcome};
use kalyx_repl::Program;
use kalyx_repl::options::Startup;
use kalyx_repl::signal::Interrupt;

/// Requests in a session, each after the lines that it needs. All but
/// `mfactor` read the session or change it, and the last three commit.
const CASES: [(&[&str], &str); 10] = [
    (&["let a = 1/3"], "eval a + 1/6"),
    (&["assume x: positive"], "f-refine sqrt(x^2)"),
    (&[FACTORIAL], "call fac(5)"),
    (
        &["let L = list(1, 2)"],
        "program { let t = 0; for k in L do { let t = t + k }; t }",
    ),
    (
        &["let L = list(5, 7, \"a\")"],
        "col-concat L; right=list(1)",
    ),
    (&["let b = 2"], "approx sqrt(b); precision=40; scope=-"),
    (&[], "mfactor x^2 - y^2; variables=x, y; monomial_order=lex"),
    (&["let a = 1/3"], "let a = a + 1"),
    (&["assume x: real"], "fn g(t) = t*x"),
    (&["let a = 1/3"], "session-clear"),
];

/// A function that calls itself.
const FACTORIAL: &str = "fn fac(n) := { if n == 0 then { 1 } else { let r = call fac(n-1); n*r } }";

/// How many of [`CASES`] change nothing, those before the ones that commit.
const READING: usize = 7;

/// How a session has ended that took some lines and then one more.
struct End {
    /// The outcome of the last request.
    outcome: Outcome,
    /// Its line, if it has one.
    line: Option<String>,
    /// The diagnostics of the session.
    err: Vec<String>,
    /// The names, the assumptions and the value of each name after it, as the
    /// lines of the requests that read them, which hold the version.
    state: Vec<String>,
}

impl End {
    /// The kind of the error that has ended the request.
    fn error(&self) -> ErrorKind {
        self.outcome.result().as_ref().unwrap_err().kind()
    }
}

/// The lines that read the names, the assumptions and the value of each name
/// of `session`.
fn reading(session: &Session) -> Vec<String> {
    let context = &mut plain(Startup::default());
    let names = session.list_names(session.version(), context).unwrap();
    let values = names.iter().map(|name| format!(":get {name}"));
    [":vars", "assumptions"]
        .map(String::from)
        .into_iter()
        .chain(values)
        .collect()
}

/// What a session holds after `before`.
fn held(before: &[&str]) -> Vec<String> {
    let mut library = Library::new(Startup::default(), plain);
    for line in before {
        library.take(line);
    }
    let from = library.ran.out.len();
    for line in reading(&library.session) {
        library.take(&line);
    }
    library.ran.out.split_off(from)
}

/// Runs `before` and then `last` in the library and in the session, both with
/// a Ctrl-C at the poll `at` of the last request, counted from 1, asserts that
/// they agree in every line, in the diagnostics and in the status, also in
/// what they hold afterwards, and returns how the last request has ended.
fn end(before: &[&str], last: &str, at: u64) -> End {
    let number = before.len() as u32 + 1;
    let mut requests = 0;
    let mut library = Library::new(Startup::default(), |startup| {
        requests += 1;
        let this = requests == number;
        let interrupt = Interrupt::new();
        let probe = Watched::new(interrupt.probe(), move |poll| {
            if this && poll == at {
                interrupt.set();
            }
        });
        context(startup, Box::new(MonotonicClock::new()), Box::new(probe))
    });
    for line in before {
        assert!(library.take(line).unwrap().result().is_ok(), "{line}");
    }
    let outcome = library.take(last).unwrap();
    let after = library.ran.out.len();
    let reading = reading(&library.session);
    for line in &reading {
        library.take(line);
    }
    let Ran { out, err, .. } = &library.ran;
    let found = End {
        outcome,
        line: (after > before.len()).then(|| out[after - 1].clone()),
        err: err.clone(),
        state: out[after..].to_vec(),
    };
    let taken: Vec<&str> = before.iter().copied().chain([last]).collect();
    let lines = format!("{}\n{}", taken.join("\n"), reading.join("\n"));
    let ran = cancelled_at(number, at, &lines);
    assert_eq!(ran, library.ran, "{last} {at}");
    found
}

/// What a request costs on a session: the work and the polls of the probe
/// until its end, and those of its line.
struct Cost {
    work: u64,
    line_work: u64,
    polls: u64,
    line_polls: u64,
}

/// The cost of `last` after `before`, under the default limits.
fn cost(before: &[&str], last: &str) -> Cost {
    let mut library = Library::new(Startup::default(), plain);
    for line in before {
        library.take(line);
    }
    let session = &mut library.session;
    let request = request(calculation(last)).with_context_version(session.version());
    let count = Arc::new(AtomicU64::new(0));
    let probe = Box::new(Counting(Arc::clone(&count)));
    let clock = Box::new(MonotonicClock::new());
    let mut context = context(Startup::default(), clock, probe);
    let outcome = session.execute(&request, &mut context);
    let (work, polls) = (context.work_used(), count.load(Ordering::SeqCst));
    serialize(&outcome, &mut context).unwrap();
    Cost {
        work,
        line_work: context.work_used() - work,
        polls,
        line_polls: count.load(Ordering::SeqCst) - polls,
    }
}

/// `last` with the limit `field` at `value`.
fn limited(last: &str, field: LimitField, value: u64) -> String {
    format!("--limits {}={value} {last}", field.name())
}

/// Asserts that the limit `field` has ended the request.
fn assert_exceeded(found: &End, field: LimitField) {
    assert_eq!(found.error(), ErrorKind::ResourceLimit);
    let error = found.outcome.result().as_ref().unwrap_err();
    assert_eq!(error.exceeded().unwrap().id(), &LimitId::Field(field));
    let line = found.line.as_ref().unwrap();
    assert!(line.contains(&format!("\tField({})\t", field.name())));
}

/// Asserts that a request has ended without a line, with a diagnostic that
/// gives the version after a commit and none otherwise.
fn assert_no_line(found: &End) {
    assert!(found.outcome.result().is_ok());
    assert_eq!((&found.line, found.err.len()), (&None, 1));
    let version = found.outcome.committed_context_version();
    let given = found.err[0]
        .split_once("its version is ")
        .map(|(_, version)| version.parse().unwrap());
    assert_eq!(given, version, "{}", found.err[0]);
}

/// Asserts what `whole`, the end of a request without a limit, leaves of a
/// session that held `start`.
fn assert_whole(index: usize, whole: &End, start: &[String]) {
    assert!(whole.line.is_some() && whole.err.is_empty());
    let committed = whole.outcome.committed_context_version();
    let before = whole.outcome.context_version();
    if index < READING {
        assert_eq!((committed, &whole.state[..]), (None, start));
    } else {
        assert_eq!(committed, Some(before + 1));
        assert_ne!(whole.state, start);
    }
}

#[test]
fn the_work_of_a_request_has_three_ranges() {
    for (index, (before, last)) in CASES.into_iter().enumerate() {
        let (cost, start) = (cost(before, last), held(before));
        let whole = end(before, last, 0);
        assert_whole(index, &whole, &start);
        let under = |work: u64| end(before, &limited(last, LimitField::Work, work), 0);
        // One unit less than the request needs: it ends with the limit.
        let less = under(cost.work - 1);
        assert_exceeded(&less, LimitField::Work);
        assert_eq!(less.state, start, "{last}");
        // Enough for the request but not for its line, which is never written
        // in part: what the request has done stays.
        assert!(cost.line_work > 1);
        for work in cost.work..cost.work + cost.line_work {
            let unwritten = under(work);
            assert_no_line(&unwritten);
            assert_eq!(unwritten.state, whole.state, "{last} {work}");
        }
        let enough = under(cost.work + cost.line_work);
        assert_eq!((enough.line, enough.state), (whole.line, whole.state));
    }
}

#[test]
fn the_storage_of_a_request_has_two_ranges() {
    for (index, (before, last)) in CASES.into_iter().enumerate() {
        let start = held(before);
        let whole = end(before, last, 0);
        assert_whole(index, &whole, &start);
        let under = |bytes: u64| end(before, &limited(last, LimitField::StorageBytes, bytes), 0);
        // The least limit that the request does not exceed.
        let (mut less, mut enough) = (0, Limits::new().max_storage_bytes);
        while enough - less > 1 {
            let middle = less + (enough - less) / 2;
            match under(middle).outcome.result() {
                Ok(_) => enough = middle,
                Err(_) => less = middle,
            }
        }
        let over = under(less);
        assert_exceeded(&over, LimitField::StorageBytes);
        assert_eq!(over.state, start, "{last}");
        let fits = under(enough);
        assert_eq!((fits.line, fits.state), (whole.line, whole.state));
    }
}

/// Sessions that hold a list, an assumption and a function, each under both
/// limits, with their lines and what the program writes for them. Alone,
/// `eval 1 + 2` fails under the first limit and fits the second one, which is one
/// more. What the session holds then adds its nodes or its bytes: the request
/// fails under that limit and under the one below the sum of both, and fits the
/// sum. `:clear` removes bindings only, so the assumption still counts after it.
const HOLDING: [&[(&str, &str)]; 6] = [
    &[
        (
            "--limits max_nodes=2 eval 1 + 2",
            "error\t0\t0\t0\tResourceLimit\t0..5\tField(max_nodes)\tValue\t2\tRequired(3)\tresource limit exceeded: max_nodes",
        ),
        ("--limits max_nodes=3 eval 1 + 2", "value\t0\t0\t0\t3"),
        (
            "let L = list(1, 2, 3)",
            "committed\t0\t0\t0\t1\tlist\tlist(1, 2, 3)\t-\t-",
        ),
        (
            "--limits max_nodes=3 eval 1 + 2",
            "error\t0\t1\t0\tResourceLimit\t0..1\tField(max_nodes)\tValue\t3\tRequired(5)\tresource limit exceeded: max_nodes",
        ),
        (
            "--limits max_nodes=6 eval 1 + 2",
            "error\t0\t1\t0\tResourceLimit\t0..5\tField(max_nodes)\tValue\t6\tRequired(7)\tresource limit exceeded: max_nodes",
        ),
        ("--limits max_nodes=7 eval 1 + 2", "value\t0\t1\t0\t3"),
        (":clear", "committed\t0\t1\t0\t2\tterm\t1\t-\t-"),
        ("--limits max_nodes=3 eval 1 + 2", "value\t0\t2\t0\t3"),
    ],
    &[
        (
            "--limits max_storage_bytes=5 eval 1 + 2",
            "error\t0\t0\t0\tResourceLimit\t4..5\tField(max_storage_bytes)\tValue\t5\tRequired(6)\tresource limit exceeded: max_storage_bytes",
        ),
        (
            "--limits max_storage_bytes=6 eval 1 + 2",
            "value\t0\t0\t0\t3",
        ),
        (
            "let L = list(1, 2, 3)",
            "committed\t0\t0\t0\t1\tlist\tlist(1, 2, 3)\t-\t-",
        ),
        (
            "--limits max_storage_bytes=6 eval 1 + 2",
            "error\t0\t1\t0\tResourceLimit\t0..1\tField(max_storage_bytes)\tValue\t6\tRequired(31)\tresource limit exceeded: max_storage_bytes",
        ),
        (
            "--limits max_storage_bytes=31 eval 1 + 2",
            "error\t0\t1\t0\tResourceLimit\t4..5\tField(max_storage_bytes)\tValue\t31\tRequired(32)\tresource limit exceeded: max_storage_bytes",
        ),
        (
            "--limits max_storage_bytes=32 eval 1 + 2",
            "value\t0\t1\t0\t3",
        ),
        (":clear", "committed\t0\t1\t0\t2\tterm\t1\t-\t-"),
        (
            "--limits max_storage_bytes=6 eval 1 + 2",
            "value\t0\t2\t0\t3",
        ),
    ],
    &[
        (
            "--limits max_nodes=2 eval 1 + 2",
            "error\t0\t0\t0\tResourceLimit\t0..5\tField(max_nodes)\tValue\t2\tRequired(3)\tresource limit exceeded: max_nodes",
        ),
        ("--limits max_nodes=3 eval 1 + 2", "value\t0\t0\t0\t3"),
        (
            "assume x: positive",
            "committed\t0\t0\t0\t1\tassumption-scope\tx: positive\t-\t-",
        ),
        (
            "--limits max_nodes=3 eval 1 + 2",
            "error\t0\t1\t0\tResourceLimit\t4..5\tField(max_nodes)\tValue\t3\tRequired(4)\tresource limit exceeded: max_nodes",
        ),
        (
            "--limits max_nodes=4 eval 1 + 2",
            "error\t0\t1\t0\tResourceLimit\t0..5\tField(max_nodes)\tValue\t4\tRequired(5)\tresource limit exceeded: max_nodes",
        ),
        ("--limits max_nodes=5 eval 1 + 2", "value\t0\t1\t0\t3"),
        (":clear", "committed\t0\t1\t0\t2\tterm\t0\t-\t-"),
        (
            "--limits max_nodes=3 eval 1 + 2",
            "error\t0\t2\t0\tResourceLimit\t4..5\tField(max_nodes)\tValue\t3\tRequired(4)\tresource limit exceeded: max_nodes",
        ),
    ],
    &[
        (
            "--limits max_storage_bytes=5 eval 1 + 2",
            "error\t0\t0\t0\tResourceLimit\t4..5\tField(max_storage_bytes)\tValue\t5\tRequired(6)\tresource limit exceeded: max_storage_bytes",
        ),
        (
            "--limits max_storage_bytes=6 eval 1 + 2",
            "value\t0\t0\t0\t3",
        ),
        (
            "assume x: positive",
            "committed\t0\t0\t0\t1\tassumption-scope\tx: positive\t-\t-",
        ),
        (
            "--limits max_storage_bytes=6 eval 1 + 2",
            "error\t0\t1\t0\tResourceLimit\t0..1\tField(max_storage_bytes)\tValue\t6\tRequired(15)\tresource limit exceeded: max_storage_bytes",
        ),
        (
            "--limits max_storage_bytes=15 eval 1 + 2",
            "error\t0\t1\t0\tResourceLimit\t4..5\tField(max_storage_bytes)\tValue\t15\tRequired(16)\tresource limit exceeded: max_storage_bytes",
        ),
        (
            "--limits max_storage_bytes=16 eval 1 + 2",
            "value\t0\t1\t0\t3",
        ),
        (":clear", "committed\t0\t1\t0\t2\tterm\t0\t-\t-"),
        (
            "--limits max_storage_bytes=6 eval 1 + 2",
            "error\t0\t2\t0\tResourceLimit\t0..1\tField(max_storage_bytes)\tValue\t6\tRequired(15)\tresource limit exceeded: max_storage_bytes",
        ),
    ],
    &[
        (
            "--limits max_nodes=2 eval 1 + 2",
            "error\t0\t0\t0\tResourceLimit\t0..5\tField(max_nodes)\tValue\t2\tRequired(3)\tresource limit exceeded: max_nodes",
        ),
        ("--limits max_nodes=3 eval 1 + 2", "value\t0\t0\t0\t3"),
        (
            "fn f(x) = x",
            "committed\t0\t0\t0\t1\tuser-function\tfn f(x) = x; captures: []\t-\t-",
        ),
        (
            "--limits max_nodes=3 eval 1 + 2",
            "error\t0\t1\t0\tResourceLimit\t0..1\tField(max_nodes)\tValue\t3\tRequired(4)\tresource limit exceeded: max_nodes",
        ),
        (
            "--limits max_nodes=5 eval 1 + 2",
            "error\t0\t1\t0\tResourceLimit\t0..5\tField(max_nodes)\tValue\t5\tRequired(6)\tresource limit exceeded: max_nodes",
        ),
        ("--limits max_nodes=6 eval 1 + 2", "value\t0\t1\t0\t3"),
        (":clear", "committed\t0\t1\t0\t2\tterm\t1\t-\t-"),
        ("--limits max_nodes=3 eval 1 + 2", "value\t0\t2\t0\t3"),
    ],
    &[
        (
            "--limits max_storage_bytes=5 eval 1 + 2",
            "error\t0\t0\t0\tResourceLimit\t4..5\tField(max_storage_bytes)\tValue\t5\tRequired(6)\tresource limit exceeded: max_storage_bytes",
        ),
        (
            "--limits max_storage_bytes=6 eval 1 + 2",
            "value\t0\t0\t0\t3",
        ),
        (
            "fn f(x) = x",
            "committed\t0\t0\t0\t1\tuser-function\tfn f(x) = x; captures: []\t-\t-",
        ),
        (
            "--limits max_storage_bytes=6 eval 1 + 2",
            "error\t0\t1\t0\tResourceLimit\t0..1\tField(max_storage_bytes)\tValue\t6\tRequired(17)\tresource limit exceeded: max_storage_bytes",
        ),
        (
            "--limits max_storage_bytes=17 eval 1 + 2",
            "error\t0\t1\t0\tResourceLimit\t4..5\tField(max_storage_bytes)\tValue\t17\tRequired(18)\tresource limit exceeded: max_storage_bytes",
        ),
        (
            "--limits max_storage_bytes=18 eval 1 + 2",
            "value\t0\t1\t0\t3",
        ),
        (":clear", "committed\t0\t1\t0\t2\tterm\t1\t-\t-"),
        (
            "--limits max_storage_bytes=6 eval 1 + 2",
            "value\t0\t2\t0\t3",
        ),
    ],
];

#[test]
fn what_a_session_holds_counts_against_every_request() {
    for lines in HOLDING {
        let mut library = Library::new(Startup::default(), plain);
        let mut program = Running::start(&mut Command::new(env!("CARGO_BIN_EXE_kalyx-repl")));
        for (line, _) in lines {
            library.take(line);
            program.write(&format!("{line}\n"));
        }
        let out = lines.iter().map(|(_, written)| written.to_string());
        let expected = Ran {
            status: 1,
            out: out.collect(),
            err: Vec::new(),
        };
        assert_eq!(library.ran, expected);
        assert_eq!(program.end(), expected);
    }
}

#[test]
fn a_cancellation_at_every_charge_keeps_what_was_committed_before_it() {
    for (index, (before, last)) in CASES.into_iter().enumerate() {
        let (cost, start) = (cost(before, last), held(before));
        let whole = end(before, last, 0);
        assert_whole(index, &whole, &start);
        assert!(cost.polls > 1 && cost.line_polls > 1, "{last}");
        for at in 1..=cost.polls {
            let stopped = end(before, last, at);
            assert_eq!(stopped.error(), ErrorKind::Cancelled, "{last} {at}");
            assert!(stopped.line.is_some() && stopped.err.is_empty());
            assert_eq!(stopped.state, start, "{last} {at}");
        }
        for at in cost.polls + 1..=cost.polls + cost.line_polls {
            let unwritten = end(before, last, at);
            assert_no_line(&unwritten);
            assert_eq!(unwritten.state, whole.state, "{last} {at}");
        }
        let late = end(before, last, cost.polls + cost.line_polls + 1);
        assert_eq!((late.line, late.state), (whole.line, whole.state));
    }
}

/// A clock that shows one nanosecond more at each reading. Its clones are one
/// clock.
#[derive(Clone)]
struct Ticking(Arc<AtomicU64>);

impl Clock for Ticking {
    fn now(&mut self) -> u64 {
        self.0.fetch_add(1, Ordering::SeqCst)
    }

    fn fork(&self) -> Box<dyn Clock> {
        Box::new(self.clone())
    }
}

// The clock goes on from request to request, so the second of two equal
// requests ends as the first one does only if its time starts when it starts.
#[test]
fn a_deadline_that_passes_leaves_the_session_as_it_was() {
    let start = held(&[FACTORIAL]);
    let mut late = 0;
    for deadline in 0.. {
        let timed = format!("--deadline {deadline}ns call fac(5)");
        let clock = Ticking(Arc::new(AtomicU64::new(7)));
        let mut library = Library::new(Startup::default(), |startup| {
            let probe = Box::new(CancelFlag::new());
            context(startup, Box::new(clock.clone()), probe)
        });
        library.take(FACTORIAL);
        let first = library.take(&timed).unwrap();
        let second = library.take(&timed).unwrap();
        let after = library.ran.out.len();
        let reading = reading(&library.session);
        for line in &reading {
            library.take(line);
        }
        let program = Program {
            startup: Startup::default(),
            interrupt: Interrupt::new(),
            clock: {
                let clock = Ticking(Arc::new(AtomicU64::new(7)));
                move || Box::new(clock.clone())
            },
            probe: |probe| Box::new(probe),
            prompt: false,
        };
        let input = [FACTORIAL, &timed, &timed, &reading.join("\n")].join("\n");
        let (mut out, mut err) = (Vec::new(), Vec::new());
        let status = program.converse(&mut input.as_bytes(), &mut out, &mut err);
        assert_eq!(Ran::new(status.into(), &out, &err), library.ran);
        assert_eq!(library.ran.out[after..], start, "{deadline}");

        assert_eq!(first.result().is_ok(), second.result().is_ok());
        if let Err(error) = first.result() {
            assert_eq!(error.kind(), ErrorKind::DeadlineExceeded);
            assert_eq!(library.ran.out[1], library.ran.out[2], "{deadline}");
            late = deadline + 1;
        } else if library.ran.err.is_empty() {
            assert_eq!(library.ran.out[1], "value\t0\t1\t0\t120");
            assert_eq!(library.ran.out[1], library.ran.out[2]);
            break;
        }
    }
    assert!(late > 1, "the request reads the clock while it runs");
}

#[test]
fn deep_nesting_ends_with_a_line_on_a_small_stack() {
    let deep = || {
        let text = format!("{}1{}", "(".repeat(1000), ")".repeat(1000));
        let value = end(&[], &format!("--limits max_depth=1010 {text}"), 0);
        assert_eq!(value.line.unwrap(), "value\t0\t0\t0\t1");
        assert_exceeded(&end(&[], &text, 0), LimitField::Depth);
    };
    let small = Builder::new().stack_size(2 << 20);
    small.spawn(deep).unwrap().join().unwrap();
}

/// The names of the random lines, of which some are bound.
const NAMES: [&str; 7] = ["a", "b", "x", "L", "f", "g", "r"];

/// A random expression of at most `depth` levels.
fn expression(random: &mut Random, depth: usize) -> String {
    let choice = random.below(if depth == 0 { 3 } else { 9 });
    if choice < 3 {
        let atoms = ["1/3", "2", "0", "x", "a", "b", "t"];
        return atoms[random.below(atoms.len())].to_string();
    }
    let mut next = || expression(random, depth - 1);
    match choice {
        3 => format!("({} + {})", next(), next()),
        4 => format!("{}*{}", next(), next()),
        5 => format!("({} - {})", next(), next()),
        6 => format!("({})/({})", next(), next()),
        7 => format!("({})^2", next()),
        _ => format!("f({})", next()),
    }
}

/// A random line: a command, a calculation, a change of the session, or pieces
/// of lines in a row; some with a limit of their own.
fn line(random: &mut Random) -> String {
    const PIECES: [&str; 20] = [
        "a", "x", "1", "+", "=", " ", ";", "\\", "\"", "(", ")", "[", "]", "{", "}", ":", "--",
        "é", "eval ", "let ",
    ];
    let name = NAMES[random.below(NAMES.len())];
    let first = expression(random, 3);
    let second = expression(random, 2);
    let limit = match random.below(8) {
        0 => format!("--work {} ", random.below(300)),
        1 => format!("--limits max_storage_bytes={} ", random.below(3000)),
        2 => format!("--limits max_output_bytes={} ", random.below(40)),
        _ => String::new(),
    };
    let line = match random.below(25) {
        0 => return ":vars".to_string(),
        1 => return format!(":get {name}"),
        2 => return format!(":clear {name}"),
        3 | 4 => return random.text(&PIECES, 8),
        5 => "assumptions".to_string(),
        6 => {
            let fact = ["x: positive", "x: real", "x: negative", "a: real", "-"][random.below(5)];
            let mode = ["merge", "replace"][random.below(2)];
            format!("assume {fact}; mode={mode}")
        }
        7 => format!("fn {name}(t) = {first}"),
        8 => format!("call {name}({second})"),
        9 => format!("let {name} = call f({second})"),
        10 => format!("let {name} = [{first}, {second}]"),
        11 | 12 => format!("let {name} = {first}"),
        13 => format!("eval {first}"),
        14 => format!("--var x expand {first}"),
        15 => format!("--var x gcd {first}; right={second}"),
        16 => format!("f-refine sqrt(({second})^2)"),
        17 => format!("col-elem {name}; position={}", random.below(4)),
        18 => format!("iter-collect {name}"),
        19 => format!("program {{ let t = 0; for k in {name} do {{ let t = t + {second} }}; t }}"),
        20 => format!("let {name} = iter-range 0; end={}", random.below(5)),
        // The work often ends while an operand by role is read.
        21 => {
            let work = random.below(200);
            return format!("--work {work} --var x gcd {second}; right={first}");
        }
        22 => {
            let work = random.below(150);
            return format!("--work {work} col-concat [{second}]; right=[{first}, {first}]");
        }
        // One iteration is not enough, so a request with a number ends in a state,
        // and one with an `a` that has no number ends with an error.
        23 => {
            let number = ["1", "2", "1/3", "a"][random.below(4)];
            let precision = "bits: 32\\; rounding: nearest\\; abs: 1/10000000\\; rel: 0\\; \
                             guards: 16..16\\; iterations: 1";
            format!("approx exp({number}); precision={precision}; scope=-")
        }
        _ => first,
    };
    limit + &line
}

#[test]
fn random_lines_have_the_lines_of_the_library() {
    let mut random = Random(0x6a09_e667_f3bc_c909);
    let startup = Startup {
        limits: Limits::new().with_max_work(20_000),
        deadline: None,
    };
    let bound = [
        "let a = 1/3",
        "let L = list(1, 2, 3)",
        "let r = iter-range 0; end=3",
        "assume x: positive",
        "fn f(t) = t^2 + a",
    ];
    let lines: Vec<String> = bound
        .map(String::from)
        .into_iter()
        .chain((0..2000).map(|_| line(&mut random)))
        .collect();
    let mut library = Library::new(startup, plain);
    for line in &lines {
        library.take(line);
    }
    let ran = converse(startup, &Interrupt::new(), lines.join("\n").as_bytes());
    for (found, expected) in ran.out.iter().zip(&library.ran.out) {
        assert_eq!(found, expected);
    }
    assert!(ran == library.ran, "the sessions differ beside their lines");
    // The lines are of each of these kinds.
    let kinds = ran.kinds();
    for expected in [
        "committed",
        "value",
        "answer",
        "state",
        "error Syntax",
        "error ResourceLimit",
        "error-at ResourceLimit",
        "error DivisionByZero",
    ] {
        let count = kinds.iter().filter(|kind| *kind == expected).count();
        assert!(count > 5, "{expected}: {count}");
    }
    // Some lines ask for nothing that can run, and some results have no line.
    let count = |part: &str| ran.err.iter().filter(|line| line.contains(part)).count();
    let (usage, unwritten) = (count(": bytes "), count(": the result has no line: "));
    assert!(usage > 20 && unwritten > 20, "{usage} {unwritten}");
    assert_eq!(usage + unwritten, ran.err.len());
}
