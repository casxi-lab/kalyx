//! The session beside the two other entries: a line for every request of the
//! shared table and for every operation of the dispatch table, with the
//! request that it asks for and the line of its outcome, which the library
//! gives as well, byte for byte. `tests/cli.rs` of the package `kalyx` holds
//! the library and the program `kalyx` to the same table, so the three entries
//! give one line where each is compared with the written one.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    reason = "the helpers of the tests unwrap their results and panic on a malformed case, as the tests do"
)]

mod common;
#[path = "../../tests/requests/mod.rs"]
mod requests;
#[path = "../../tests/requests/sessions.rs"]
mod sessions;

use std::slice::from_ref;

use common::{Library, calculation, cancelled_at, context, kind, line_of, plain, session};
use kalyx::command::{operation, operations};
use kalyx::context::{CancelFlag, MonotonicClock};
use kalyx::execute;
use kalyx_repl::options::Startup;
use requests::{REQUESTS, request};
use sessions::PAIRS;

/// For each row of [`REQUESTS`], in its order, the line that asks for its
/// request.
static LINES: [&str; REQUESTS.len()] = [
    "eval 1 + 2",
    "--var x expand (x + 1)^3",
    "--var t diff t^3 - 2*t",
    "--var t divrem t^2; divisor=t + 1",
    "--var x gcd x^2 - 1; right=x^2 - 2*x + 1",
    "--var x gcdex x^2 - 1; right=x - 1",
    "--var x resultant x^2 - 2; right=x - 1",
    "--var t discriminant 3*t^2 + t + 1",
    "--var x compose x^2; inner=x + 1",
    "--var x squarefree (x + 1)^2",
    "--var x roots x^2 + 1",
    "--var x count-roots x^2 - 2; lower=0; upper=2",
    "--var x refine x^2 - 2; width=1/100",
    "fexpr sin(x); scope=x: real",
    "simplify root(x^3 - 3*x + 1, 1)",
    "--var x factor x^4 - 1",
    "--var x apart 1/(x^2 - 1)",
    "f-refine sqrt(x^2); scope=x: positive",
    "ask x; property=positive; scope=x: positive",
    "f-ask x; property=positive; scope=x: negative",
    "poly-ring variables=x, y; monomial_order=lex",
    "mpoly (x + y)^3; variables=x, y; monomial_order=lex",
    "mdiv x^2 - y^2; variables=x, y; monomial_order=lex; divisor=x + y",
    "mgcd x^2 - y^2; variables=x, y; monomial_order=lex; right=x + y",
    "mfactor x^2 - y^2; variables=x, y; monomial_order=lex",
    "mp-at (x + y)^3; variables=x, y; monomial_order=lex; value=1/2; value=-2/3",
    "msubs x + y; variables=x, y; monomial_order=lex; binding=x = y; binding=y = x^2",
    "--var x mdiff x^2*y + 3*y^3; variables=x, y; monomial_order=lex",
    "--var x f-diff x^2; order=1",
    "--var t rat-diff t^2",
    "--var x f-series log(x); center=1; order=3",
    "alg 3/7",
    "--var x alg-root (x - 1)^3 * (x + 2); index=1",
    "radical -8; degree=3",
    "alg-compare root(x^2 - 2, 1); right=root(x^2 - 3, 1)",
    "--var t minpoly root(x^2 - 2, 1)",
    "--var t alg-at t^2 + 1; point=root(t^2 - 2, 1)",
    "f-subs sin(x) + log(y); scope=x: real, y: positive; binding=x = z",
    "subs x - y; binding=x = y; binding=y = x",
    "--var x at (x^2 - 1)/(x - 1); point=2",
    "complex 1 + 2*i",
    "--var x complex-roots x^2 + 1",
    "--var x complex-root x^2 + 1; index=1",
    "conjugate croot(-2 + x^3, 1)",
    "norm2 3 + 4*i",
    "principal-root -8; degree=3",
    "--var t complex-minpoly 1 + i",
    "--var t complex-at t^2 + 1; point=i",
    "complex-equal i; right=-i",
    "complex-real 3 + 4*i",
    "complex-imag 3 + 4*i",
    "--var x ineq 1/x > 0",
    "interval reals()",
    "set union(Icc(-1, 1), Ioo(1, 2))",
    "set-union Icc(-1, 1); right=Ioo(1, 2)",
    "set-intersect Icc(-1, 1); right=Ico(1, 2)",
    "set-difference Icc(-1, 1); right=Icc(0, 0)",
    "set-complement Icc(0, 0)",
    "contains Icc(0, root(x^2 - 2, 1)); point=rootn(2, 2)",
    "--var x rel-and 1/x > 0; right=x <= 2",
    "--var t rel-or t^2 < 1; right=t >= 1",
    "--var x rel-not 1/x > 0",
    "--var x number-field x^2 + 1; embedding=i",
    "field-element a^3; field=field(t^2 + 1, 1)",
    "field-value a^2; field=field(t^2 + 1, 1)",
    "precision 53; rounding=nearest",
    "ball 16; real_lower=1/2; real_upper=3/2",
    "round 7/4; bits=2; rounding=nearest",
    "--limits max_work=50000000 approx sin(x); precision=32; scope=x: positive; binding=x=1/2",
    "--var x session-set 1/3; name=a; operation=eval",
    "session-get name=a",
    "session-clear name=a",
    "assume x: positive; mode=merge",
    "assumptions scope=x: real",
    "series-coeff T; power=3",
    "col-len [1, 2, 3]",
    "col-elem [10, 20, 30]; position=1",
    "col-slice [10, 20, 30, 40]; start=1; end=3",
    "col-concat [1, 2]; right=[3, 4]",
    "col-equal [1, 2]; right=[1, 2]",
    "col-field record(a: 7, b: 8); field=a",
    "col-lookup map(1: 9, 2: 10); key=1",
    "col-contains map(1: 9); key=1",
    "literal tuple(1, \"a\")",
    "iter-range 0; end=7; step=3",
    "iter-counter 1; step=2",
    "iter-repeat 1",
    "iter-list [1, 2]",
    "iter-map 1; function=2",
    "iter-filter 1; function=2",
    "iter-zip 1; right=2",
    "iter-product source=[0, 1]; source=[2, 3]",
    "iter-permutations [1, 2, 3]; count=2",
    "iter-combinations [1, 2, 3]; count=2",
    "iter-collect 1",
    "iter-step 1",
    "encode-value 1/2",
    "decode-value \"010006ff170001ff02ff\"",
    "value-digest \"hi\"",
    "program { let a = 2; for k in [1, 2] do { let a = a*k }; a + x }",
    "fn f(x) = a*x",
    "call f(2)",
    "rand-stream 42",
    "rand-fork 42; label=1",
    "rand-int 42; low=1; high=6",
    "rand-permute [1, 2, 3]; stream=42",
    "deps a + b",
    "precision 40; rounding=zero; abs_tolerance=1/1000; rel_tolerance=1/1000; initial_guard_bits=8; max_guard_bits=64; max_iterations=5000",
    "round 7/4; rounding=nearest; bits=2",
    "ball 16; real_lower=3/2; real_upper=3/2; imag_lower=0; imag_upper=0",
    "--limits max_work=50000000 approx x; precision=bits: 30\\; rounding: nearest\\; abs: 1/1000000\\; rel: 1/1000000\\; guards: 0..16\\; iterations: 100; scope=-; binding=x=[1, 2]",
    "--limits max_work=50000000 approx exp(1); precision=bits: 40\\; rounding: nearest\\; abs: 1/1000000000000\\; rel: 0\\; guards: 16..16\\; iterations: 1; scope=-",
    "--limits max_work=50000000 approx exp(a) + rootn(b, 3); precision=32; scope=a: real, b: positive; binding=a=0; binding=b=8",
    "mdiv x^2 - y^2; variables=x, y; monomial_order=lex; divisor=x + y; divisor=y",
    "mdiv x^2 + 1; variables=x, y; monomial_order=lex",
    "ask exp(i); property=\\ \\ nonzero\\t",
    "--var x gcd x^2 - 1; right=x\\n- 1",
    "--var x gcd x^2 - 1; right=x\\r- 1",
    "--var x gcd x^2 - 1; right=x \\\\ 2",
    "--var x gcd x^2 - 1; right=x + é",
    "--var x gcd x^2 - 1; right=",
    "--var x gcd x + 1/0; right=x",
    "--var x gcd x^2 - 1; right=x + (1",
    "fexpr sin(x); scope=x:\\tfoo",
    "subs x + y; binding=x = 1; binding=y = 1/0",
    "--var x rel-and x <= 1/0; right=x > 0",
    "--var x rel-and x <= 1; right=x > 1/0",
    "--var x gcd x; right=x; bogus=1",
    "--var x gcd x; right=x; right=1",
    "eval 1; scope=x: real",
    "--limits max_work=20 --var x gcd x^2 - 1; right=x - 1",
    "--limits max_output_bytes=8 --var x gcd x^2 - 1; right=x + (1",
    "--limits max_output_bytes=8 --var x gcd x^2 - 1; right=x - 1",
];

/// For each operation that needs a session, or an iterator or a random stream,
/// which no text writes, a session whose last line runs it, and the line of its
/// outcome.
static SESSIONS: [(&[&str], &str); 17] = [
    (
        &["session-set 1/3; name=a; operation=eval"],
        "committed\t0\t0\t0\t1\tterm\t1/3\t-\t-\n",
    ),
    (
        &["let a = 1/3", "session-get name=a"],
        "value\t0\t1\t0\t1/3\n",
    ),
    (
        &["let b = 2", "let a = 1", "session-vars"],
        "answer\t0\t2\t0\tlist\tlist(\"a\", \"b\")\t-\t-\n",
    ),
    (
        &["let a = 1/3", "session-clear name=a"],
        "committed\t0\t1\t0\t2\tterm\t1\t-\t-\n",
    ),
    (
        &["assume x: positive; mode=merge"],
        "committed\t0\t0\t0\t1\tassumption-scope\tx: positive\t-\t-\n",
    ),
    (
        &["assume x: positive", "assumptions"],
        "answer\t0\t1\t0\tassumption-scope\tx: positive\t-\t-\n",
    ),
    (
        &[
            "--var x let T = f-series sin(x); scope=x: real; center=0; order=5",
            "series-coeff T; power=3",
        ],
        "answer\t0\t1\t0\tfunction-value\t-1/6\ttrue\tx: real\n",
    ),
    (
        &["let a = 2", "fn f(x) = a*x"],
        "committed\t0\t1\t0\t2\tuser-function\tfn f(x) = a*x; captures: [a]\t-\t-\n",
    ),
    (
        &["let a = 2", "fn f(x) = a*x", "call f(2)"],
        "value\t0\t2\t0\t4\n",
    ),
    (
        &[
            "fn inc(x) = x + 1",
            "let r = iter-range 0; end=3",
            "iter-map r; function=inc",
        ],
        "answer\t0\t2\t0\titerator\titerator(map, function=inc)\t-\t-\n",
    ),
    (
        &[
            "fn big(x) := { if x > 1 then { true } else { false } }",
            "let r = iter-range 0; end=4",
            "iter-filter r; function=big",
        ],
        "answer\t0\t2\t0\titerator\titerator(filter, function=big)\t-\t-\n",
    ),
    (
        &[
            "let r = iter-range 0; end=3",
            "let s = iter-list [5, 6, 7]",
            "iter-zip r; right=s",
        ],
        "answer\t0\t2\t0\titerator\titerator(zip, pending=none)\t-\t-\n",
    ),
    (
        &["let r = iter-range 0; end=3", "iter-collect r"],
        "answer\t0\t1\t0\tlist\tlist(0, 1, 2)\t-\t-\n",
    ),
    (
        &["let r = iter-range 0; end=3", "iter-step r"],
        "answer\t0\t1\t0\trecord\trecord(next: iterator(range, next=1, end=3, step=1), status: \"yield\", value: 0)\t-\t-\n",
    ),
    (
        &["let r = rand-stream 42", "rand-fork r; label=1"],
        "answer\t0\t1\t0\trandom-stream\trandom-stream(chacha20, key=0xa398490daa6ad55ca1ba97cbd677cbb32ccbff9f60d420151fe1363af92cc10f, counter=0, path=[1])\t-\t-\n",
    ),
    (
        &["let r = rand-stream 42", "rand-int r; low=1; high=6"],
        "answer\t0\t1\t0\trecord\trecord(algorithm: \"chacha20\", consumed: 1, stream: random-stream(chacha20, key=0xc6f4e2dd40950b7ab9330441fa9e09451fec26b7227544b20910de3c50c18aaf, counter=1, path=[]), values: list(1))\t-\t-\n",
    ),
    (
        &["let r = rand-stream 42", "rand-permute [1, 2, 3]; stream=r"],
        "answer\t0\t1\t0\trecord\trecord(algorithm: \"chacha20\", consumed: 1, stream: random-stream(chacha20, key=0xc6f4e2dd40950b7ab9330441fa9e09451fec26b7227544b20910de3c50c18aaf, counter=1, path=[]), value: list(3, 2, 1))\t-\t-\n",
    ),
];

/// The line of an operation that needs a session in an entry without one.
const NEEDS_A_SESSION: &str = "error\t0\t0\t0\tUnsupported\t-\t-\t-\t-\t-\tthe operation needs a session, and this entry runs requests without one\n";

/// Asserts that the session and the library give `expected`, a line for each
/// line of `lines`.
fn assert_answers(lines: &[&str], expected: &str) {
    let mut library = Library::new(Startup::default(), plain);
    for line in lines {
        library.take(line);
    }
    let ran = session(lines.join("\n"));
    assert_eq!(ran, library.ran, "{lines:?}");
    assert_eq!(ran.out.join("\n") + "\n", expected, "{lines:?}");
    assert_eq!(ran.err.len(), 0, "{lines:?}");
}

/// A session for each operation of the dispatch table, whose last line runs it.
fn forms() -> Vec<&'static [&'static str]> {
    let sessions = SESSIONS.iter().map(|(lines, _)| *lines);
    let ran = |lines: &[&str]| calculation(lines.last().unwrap()).request.operation;
    let apart: Vec<String> = sessions.clone().map(ran).collect();
    // The last of the forms is no row of the table.
    LINES[..requests::forms().len() - 1]
        .iter()
        .map(from_ref)
        .filter(|lines| !apart.contains(&ran(lines)))
        .chain(sessions)
        .collect()
}

/// The operations of the dispatch table that the last line of no session of
/// `forms` runs.
fn without_a_form(forms: &[&[&str]]) -> Vec<&'static str> {
    let written: Vec<String> = forms
        .iter()
        .map(|lines| calculation(lines.last().unwrap()).request.operation)
        .collect();
    operations()
        .iter()
        .map(|operation| operation.name())
        .filter(|name| written.iter().all(|known| known != name))
        .collect()
}

#[test]
fn every_operation_can_be_written_in_the_session() {
    let forms = forms();
    assert_eq!(without_a_form(&forms), [""; 0]);
    assert_eq!((forms.len(), operations().len()), (108, 108));
    for lines in forms {
        let ran = session(lines.join("\n"));
        let last = kind(ran.out.last().unwrap());
        assert!(
            ["value", "answer", "committed"].contains(&last.as_str()),
            "{lines:?}: {ran:?}"
        );
        assert_eq!((ran.status, ran.err.len()), (0, 0), "{lines:?}: {ran:?}");
    }
}

#[test]
fn an_operation_without_a_form_fails_the_check() {
    let forms = forms();
    for index in 0..forms.len() {
        let mut fewer = forms.clone();
        let removed = fewer.remove(index);
        let removed = calculation(removed.last().unwrap()).request.operation;
        assert_eq!(without_a_form(&fewer), [removed]);
    }
}

#[test]
fn an_operation_that_needs_more_than_a_text_has_its_value_in_a_session() {
    for (lines, expected) in SESSIONS {
        let mut library = Library::new(Startup::default(), plain);
        for line in lines {
            library.take(line);
        }
        let ran = session(lines.join("\n"));
        assert_eq!(ran, library.ran, "{lines:?}");
        assert_eq!(ran.out.len(), lines.len(), "{lines:?}: {ran:?}");
        assert_eq!(format!("{}\n", ran.out.last().unwrap()), expected);
    }
}

#[test]
fn every_line_asks_for_the_request_of_its_row() {
    for (line, row) in LINES.into_iter().zip(&REQUESTS) {
        let found = calculation(line);
        let limits = found.changes.applied(&Startup::default()).limits;
        assert_eq!((found.request, limits), request(row), "{line}");
        assert_eq!(found.name, None, "{line}");
    }
    // The one form that is no row of the table.
    let form = request(requests::forms().last().unwrap()).0;
    let written = SESSIONS.iter().map(|(lines, _)| lines.last().unwrap());
    let found: Vec<_> = written
        .map(|line| calculation(line).request)
        .filter(|request| request.operation == form.operation)
        .collect();
    assert_eq!(found, [form]);
}

#[test]
fn a_function_is_defined_called_and_its_value_bound() {
    assert_answers(
        &["fn f(x) = x + 1", "call f(2)", "let y = call f(2)"],
        "committed\t0\t0\t0\t1\tuser-function\tfn f(x) = x + 1; captures: []\t-\t-\n\
         value\t0\t1\t0\t3\n\
         committed\t0\t1\t0\t2\tterm\t3\t-\t-\n",
    );
}

/// Why the line of a row is not compared with that of the other entries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Apart {
    /// The operation runs in a session alone.
    NeedsASession,
    /// The outcome depends on `max_work`, and a session makes one charge more.
    CountsTheWork,
    /// The value has no line.
    HasNoLine,
}

/// The reason for `row`, if it has one.
fn apart(row: &requests::Row) -> Option<Apart> {
    let (request, limits) = request(row);
    if operation(&request.operation).unwrap().requires_session() {
        Some(Apart::NeedsASession)
    } else if row.3.contains("\tField(max_work)\t") {
        assert_eq!(limits.max_work, 20);
        Some(Apart::CountsTheWork)
    } else if row.3.is_empty() {
        Some(Apart::HasNoLine)
    } else {
        None
    }
}

#[test]
fn the_three_entries_give_one_line_for_a_request_that_reads_no_session() {
    let mut compared = 0;
    for (line, row) in LINES.into_iter().zip(&REQUESTS) {
        if apart(row).is_none() {
            assert_answers(&[line], row.3);
            compared += 1;
        }
    }
    assert_eq!(compared, 123);
    for pair in &PAIRS {
        let found = calculation(pair.same_line);
        let limits = found.changes.applied(&Startup::default()).limits;
        assert_eq!((found.request, limits), request(&pair.same));
        assert_answers(&[pair.same_line], pair.same.3);
        compared += 1;
    }
    assert_eq!(compared, 147);
}

#[test]
fn a_request_that_reads_the_session_has_its_written_line() {
    assert_eq!(PAIRS.len(), 24);
    for pair in &PAIRS {
        let (lines, answers): (Vec<&str>, Vec<&str>) = pair.session.iter().copied().unzip();
        assert_answers(&lines, &answers.concat());
        let last = calculation(lines.last().unwrap()).request;
        assert_eq!(last, request(&pair.alone).0);
    }
}

/// The lines of the rows that are not compared for `reason`, with their rows.
fn apart_for(reason: Apart) -> Vec<(&'static str, &'static requests::Row)> {
    let rows = LINES.into_iter().zip(&REQUESTS);
    rows.filter(|(_, row)| apart(row) == Some(reason)).collect()
}

// Without a session these operations give an error, and the program always has
// a session, so the lines differ by design. `SESSIONS` holds each of them.
#[test]
fn an_operation_that_needs_a_session_is_compared_in_sessions_alone() {
    let rows = apart_for(Apart::NeedsASession);
    assert_eq!(rows.len(), 8);
    for (line, row) in rows {
        assert_eq!(row.3, NEEDS_A_SESSION, "{line}");
        let ran = session(line);
        assert_eq!(ran.out.len(), 1, "{line}");
        assert_ne!(ran.out[0].clone() + "\n", NEEDS_A_SESSION, "{line}");
    }
}

// A session charges one unit for the comparison of the versions before the
// first charge of the operation, so a request that runs out of work does so one
// unit earlier, and its line, which holds the work, differs by design.
#[test]
fn a_request_whose_outcome_depends_on_the_work_is_compared_in_sessions_alone() {
    let rows = apart_for(Apart::CountsTheWork);
    let [(line, row)] = rows[..] else {
        panic!("{rows:?}");
    };
    let mut library = Library::new(Startup::default(), plain);
    library.take(line);
    let ran = session(line);
    assert_eq!(ran, library.ran);
    assert_ne!(ran.out[0].clone() + "\n", row.3);
    // One unit more, and the session is where the other entries are.
    let more = line.replace("max_work=20", "max_work=21");
    assert_ne!(more, line);
    let fields = |line: &str| -> Vec<String> { line.split('\t').map(str::to_string).collect() };
    let (found, expected) = (fields(&session(more).out[0]), fields(row.3.trim_end()));
    assert_eq!(found[..8], expected[..8]);
    assert_eq!(found[8..10], ["21", "Required(23)"]);
    assert_eq!(expected[8..10], ["20", "Required(22)"]);
}

// That first charge of a session also observes the deadline and a cancellation,
// before any operand is read. The first charge without a session reads the
// input, and its error has a place there.
#[test]
fn a_request_that_is_over_before_it_starts_has_another_line_in_a_session() {
    const EVAL: &str = "eval 1 + 2";
    let without = |line: &str, flag: CancelFlag| {
        let found = calculation(line);
        let startup = found.changes.applied(&Startup::default());
        let clock = Box::new(MonotonicClock::new());
        let mut context = context(startup, clock, Box::new(flag));
        line_of(&execute(&found.request, &mut context), &mut context).unwrap()
    };

    let late = format!("--deadline 0s {EVAL}");
    assert_answers(
        &[&late],
        "error\t0\t0\t0\tDeadlineExceeded\t-\t-\t-\t-\t-\tdeadline exceeded\n",
    );
    assert_eq!(
        without(&late, CancelFlag::new()),
        "error\t0\t0\t0\tDeadlineExceeded\t0..1\t-\t-\t-\t-\tdeadline exceeded\n"
    );

    let flag = CancelFlag::new();
    flag.cancel();
    let mut library = Library::new(Startup::default(), |startup| {
        context(
            startup,
            Box::new(MonotonicClock::new()),
            Box::new(flag.clone()),
        )
    });
    library.take(EVAL);
    let ran = cancelled_at(1, 1, EVAL);
    assert_eq!(ran, library.ran);
    assert_eq!(
        ran.out,
        ["error\t0\t0\t0\tCancelled\t-\t-\t-\t-\t-\tcomputation cancelled"]
    );
    assert_eq!(
        without(EVAL, flag),
        "error\t0\t0\t0\tCancelled\t0..1\t-\t-\t-\t-\tcomputation cancelled\n"
    );
}

// There are no bytes to compare: no entry writes a line, and `tests/cli.rs`
// says so of the program `kalyx`.
#[test]
fn a_value_that_has_no_line_has_none_in_the_session() {
    let rows = apart_for(Apart::HasNoLine);
    let [(line, _)] = rows[..] else {
        panic!("{rows:?}");
    };
    let mut library = Library::new(Startup::default(), plain);
    library.take(line);
    let ran = session(line);
    assert_eq!(ran, library.ran);
    assert_eq!((ran.status, ran.out.len(), ran.err.len()), (1, 0, 1));
}
