//! The operations `program`, `fn` and `call`, as code outside the library sees
//! them: what a definition captures, which errors a call has, what a program may
//! change, the frames of a recursion, and that an error line does not grow with it.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    reason = "integration tests unwrap setup values and panic with context on failed assertions"
)]

use kalyx::command::serialize;
use kalyx::context::{CancelFlag, Storage};
use kalyx::encoding::encode_value;
use kalyx::session::Session;
use kalyx::{
    Context, ErrorKind, FaultKind, LimitField, LimitId, Limits, Outcome, Request, execute,
};

/// The longest line of an error whose own line does not fit.
const MAX_FALLBACK_LINE_BYTES: usize = 1_465;

fn context(limits: Limits) -> Context {
    Context::new(limits, CancelFlag::new())
}

fn request(session: &Session, operation: &str, input: &str) -> Request {
    Request::new(operation, "x", input).with_context_version(session.version())
}

/// The outcome of `operation` on `input` in `session` under the default limits.
fn run(session: &mut Session, operation: &str, input: &str) -> Outcome {
    let request = request(session, operation, input);
    session.execute(&request, &mut context(Limits::new()))
}

/// The line of `outcome`, without its line feed.
fn line(outcome: &Outcome) -> String {
    let bytes = serialize(outcome, &mut context(Limits::new())).unwrap();
    String::from_utf8(bytes).unwrap().trim_end().to_owned()
}

/// The fields of the line of `outcome` after the versions.
fn shown(outcome: &Outcome) -> String {
    let line = line(outcome);
    let versions = if line.starts_with("committed") { 5 } else { 4 };
    line.splitn(versions + 1, '\t').last().unwrap().to_owned()
}

/// What `operation` gives for `input`, which succeeds.
fn value(session: &mut Session, operation: &str, input: &str) -> String {
    let outcome = run(session, operation, input);
    assert!(outcome.result().is_ok(), "{input}: {outcome:?}");
    shown(&outcome)
}

/// Binds `name` to what `operation` gives for `input`.
fn bind(session: &mut Session, name: &str, operation: &str, input: &str) {
    let request = request(session, operation, input);
    let outcome = session.define(name, &request, &mut context(Limits::new()));
    assert!(
        outcome.committed_context_version().is_some(),
        "{input}: {outcome:?}"
    );
}

/// Defines the functions `definitions`.
fn define(session: &mut Session, definitions: &[&str]) {
    for definition in definitions {
        let outcome = run(session, "fn", definition);
        let version = outcome.committed_context_version();
        assert_eq!(
            version,
            Some(session.version()),
            "{definition}: {outcome:?}"
        );
    }
}

/// The kind of the error that `operation` has for `input`, which commits nothing.
fn fault(session: &mut Session, operation: &str, input: &str) -> ErrorKind {
    let version = session.version();
    let outcome = run(session, operation, input);
    assert_eq!(session.version(), version, "{input}");
    match outcome.result() {
        Err(error) => error.kind(),
        Ok(value) => panic!("{input}: {value:?}"),
    }
}

fn exceeded(outcome: &Outcome) -> LimitId {
    let error = outcome.result().as_ref().unwrap_err();
    error
        .exceeded()
        .unwrap_or_else(|| panic!("{error:?}"))
        .id()
        .clone()
}

/// The encoding of what `session` binds to `name`.
fn encoding(session: &Session, name: &str) -> Vec<u8> {
    let c = &mut context(Limits::new());
    let value = session.get(name, session.version(), c).unwrap().unwrap();
    encode_value(&value, c).unwrap()
}

// ---------------------------------------------------------------------------
// Definitions

#[test]
fn a_definition_commits_the_function_under_its_name() {
    let mut session = Session::new();
    bind(&mut session, "a", "eval", "3");
    let outcome = run(&mut session, "fn", "fn f(x)=a*x+1");
    assert_eq!(
        line(&outcome),
        "committed\t0\t1\t0\t2\tuser-function\tfn f(x) = a*x + 1; captures: [a]\t-\t-"
    );
    assert_eq!(
        value(&mut session, "session-vars", ""),
        "list\tlist(\"a\", \"f\")\t-\t-"
    );
    let bound = Request::new("session-get", "", "")
        .with_context_version(2)
        .with_operand("name", "f");
    let bound = session.execute(&bound, &mut context(Limits::new()));
    assert_eq!(
        line(&bound),
        "answer\t0\t2\t0\tuser-function\tfn f(x) = a*x + 1; captures: [a]\t-\t-"
    );
    // A definition is an operation of its own and nothing that `session-set` runs.
    let wrapped = session.define(
        "g",
        &request(&session, "fn", "fn g(x) = x"),
        &mut context(Limits::new()),
    );
    let kind = wrapped.result().as_ref().unwrap_err().kind();
    assert_eq!(kind, ErrorKind::Fault(FaultKind::Unsupported));
}

// The values are those of the time of the definition.
#[test]
fn a_function_keeps_the_values_that_it_has_captured() {
    let mut session = Session::new();
    bind(&mut session, "a", "eval", "3");
    define(&mut session, &["fn f(x) = a*x + 1"]);
    let (shown, bytes) = (value(&mut session, "literal", "f"), encoding(&session, "f"));
    assert_eq!(value(&mut session, "call", "call f(2)"), "7");
    bind(&mut session, "a", "eval", "100");
    assert_eq!(value(&mut session, "call", "call f(2)"), "7");
    let remove = Request::new("session-clear", "", "")
        .with_context_version(session.version())
        .with_operand("name", "a");
    let removed = session.execute(&remove, &mut context(Limits::new()));
    assert!(removed.committed_context_version().is_some());
    assert_eq!(value(&mut session, "call", "call f(2)"), "7");
    assert_eq!(value(&mut session, "literal", "f"), shown);
    assert_eq!(encoding(&session, "f"), bytes);

    // A name without a value is a symbol of the body for good.
    define(&mut session, &["fn g(x) = x + w"]);
    bind(&mut session, "w", "eval", "5");
    assert_eq!(value(&mut session, "call", "call g(1)"), "1 + w");
}

#[test]
fn a_recursion_calls_the_function_itself_after_another_has_its_name() {
    let mut session = Session::new();
    define(
        &mut session,
        &["fn fact(n) := { if n == 0 then { 1 } else { let r = call fact(n - 1); n*r } }"],
    );
    bind(&mut session, "old", "literal", "fact");
    define(&mut session, &["fn fact(n) = 0"]);
    assert_eq!(value(&mut session, "call", "call old(8)"), "40320");
    assert_eq!(value(&mut session, "call", "call fact(8)"), "0");
    // An immediate body calls the function that had the name before.
    define(&mut session, &["fn fact(n) = fact(n) + n"]);
    assert_eq!(value(&mut session, "call", "call fact(8)"), "8");
}

#[test]
fn a_function_that_a_function_returns_has_captured_its_arguments() {
    let mut session = Session::new();
    define(&mut session, &["fn make(a) := { fn add(x) = a + x; add }"]);
    bind(&mut session, "plus2", "call", "call make(2)");
    bind(&mut session, "plus3", "call", "call make(3)");
    assert_eq!(value(&mut session, "call", "call plus2(5)"), "7");
    assert_eq!(value(&mut session, "call", "call plus3(5)"), "8");
    assert_eq!(
        value(&mut session, "literal", "plus2"),
        "user-function\tfn add(x) = a + x; captures: [a]\t-\t-"
    );
}

// `substitute` binds the symbol `x` in its first operand and not the function.
#[test]
fn a_function_that_is_called_under_a_bound_name_is_captured() {
    let mut session = Session::new();
    define(
        &mut session,
        &["fn x(t) = t^2", "fn g(u) = substitute(x(u) + x, x = 2)"],
    );
    let shown = value(&mut session, "literal", "g");
    assert!(shown.contains("; captures: [x]\t"), "{shown}");
}

// ---------------------------------------------------------------------------
// Calls

#[test]
fn a_definition_runs_nothing_and_a_call_has_the_error() {
    let mut session = Session::new();
    bind(&mut session, "n", "eval", "3");
    define(
        &mut session,
        &[
            "fn bad(x) = 1/0",
            "fn two(x, y) = x - y",
            "fn inner(x) := { fn g(u) = u; call g(x, x) }",
            "fn through(h, x) := { call h(x) }",
            "fn again(x) := { call again() }",
        ],
    );
    let kinds = [
        ("call bad(1)", FaultKind::DivisionByZero),
        ("call nope(1)", FaultKind::UnknownSymbol),
        ("call n(1)", FaultKind::Unsupported),
        // The reader knows the functions of the session and their parameters.
        ("call two(1)", FaultKind::Syntax),
        ("call two(1, 2, 3)", FaultKind::Syntax),
        // It does not know a local function, an argument or the function itself.
        ("call inner(1)", FaultKind::InvalidBinding),
        ("call through(two, 1)", FaultKind::InvalidBinding),
        ("call again(1)", FaultKind::InvalidBinding),
    ];
    for (input, kind) in kinds {
        let found = fault(&mut session, "call", input);
        assert_eq!(found, ErrorKind::Fault(kind), "{input}");
    }
    assert_eq!(value(&mut session, "call", "call two(5, 3)"), "2");
}

// The condition of a captured value holds for what is computed with it.
#[test]
fn a_value_that_a_function_has_captured_keeps_its_condition() {
    let mut session = Session::new();
    let quotient = request(&session, "rat-diff", "1/(x - 1)");
    let bound = session.define("H", &quotient, &mut context(Limits::new()));
    assert!(bound.committed_context_version().is_some());
    bind(&mut session, "F", "fexpr", "x + 1/x");
    define(&mut session, &["fn hole(t) = H + t", "fn open(t) = F + t"]);
    let hole = value(&mut session, "call", "call hole(0)");
    let substituted = request(&session, "f-subs", &hole).with_operand("binding", "x = 1");
    let outcome = session.execute(&substituted, &mut context(Limits::new()));
    let kind = outcome.result().as_ref().unwrap_err().kind();
    assert_eq!(kind, ErrorKind::Fault(FaultKind::OutsideDomain), "{hole}");
    let kind = fault(&mut session, "call", "call open(0)");
    assert_eq!(kind, ErrorKind::Fault(FaultKind::Unsupported));
}

// ---------------------------------------------------------------------------
// Programs

// A name of the session in an expression is its value, as in the operand of
// `literal`, so a `substitute` does not reach the symbols of that value.
#[test]
fn an_expression_of_a_program_is_read_as_a_literal_is() {
    let mut session = Session::new();
    bind(&mut session, "R", "simplify", "x + 2");
    bind(&mut session, "l", "literal", "[1, {a: 2}]");
    let inputs = [
        "substitute(R, x = 7)",
        "substitute(x + 2, x = 7)",
        "R^2",
        "l",
        "[R, l]",
    ];
    for input in inputs {
        let program = value(&mut session, "program", &format!("program {{ {input} }}"));
        assert_eq!(program, value(&mut session, "literal", input), "{input}");
    }
}

// The elements of a decoded list have the kind `number`, which no literal gives.
// Every name that can hold one of them stands in an expression like the name of the
// element of a list that was written out.
#[test]
fn a_decoded_element_stands_in_an_expression() {
    let mut session = Session::new();
    bind(&mut session, "written", "literal", "[1, 2]");
    let digits = "\"014502ff170001ff01ff170002ff01ff\"";
    bind(&mut session, "decoded", "decode-value", digits);
    bind(&mut session, "one", "decode-value", "\"01170001ff01ff\"");
    define(
        &mut session,
        &[
            "fn next(x) = x + 1",
            "fn pair(x) := { [x, x + 1] }",
            "fn first() := { let e = run col-elem(decoded, 0); fn g() := { e + 1 }; return call g() }",
            "fn head(l, t) := { let e = run col-elem(l, 0); e*t^2 }",
            "fn times_written(t) := { let e = run col-elem(written, 1); e*t }",
            "fn times_decoded(t) := { let e = run col-elem(decoded, 1); e*t }",
        ],
    );
    for (program, expected) in [
        (
            "{ let t = 0; for x in LIST do { let t = t + x^2 }; t }",
            "5",
        ),
        ("{ let e = run col-elem(LIST, 1); e + 1 }", "3"),
        ("{ let e = run col-elem(LIST, 1); next(e) }", "3"),
        (
            "{ let e = run col-elem(LIST, 1); [e, e + 1] }",
            "list\tlist(2, 3)\t-\t-",
        ),
        (
            "{ let t = []; for x in run iter-map(run iter-list(LIST), pair) do { let t = run col-concat(t, x) }; t }",
            "list\tlist(1, 2, 2, 3)\t-\t-",
        ),
        (
            "{ fn big(x) := { run col-equal(x - 1, 1) }; run iter-collect(run iter-filter(run iter-list(LIST), big)) }",
            "list\tlist(2)\t-\t-",
        ),
        (
            "{ fn g(x) := { fn h() := { x + 1 }; return h }; let h = call g(1); call h() }",
            "2",
        ),
        // The symbols of a value below a call that binds one are those of its elements
        // and of what it has captured.
        (
            "{ derivative(head(LIST, t), t, 1) }",
            "derivative(t^2, t, 1)",
        ),
        (
            "{ substitute(head(LIST, t) + t, t = 3) }",
            "substitute(t + t^2, t = 3)",
        ),
        (
            "{ derivative(times_LIST(t), t, 1) }",
            "derivative(2*t, t, 1)",
        ),
    ] {
        for list in ["written", "decoded"] {
            let program = program.replace("LIST", list);
            let given = value(&mut session, "program", &program);
            assert_eq!(given, expected, "{program}");
        }
    }
    assert_eq!(value(&mut session, "call", "call first()"), "2");
    assert_eq!(value(&mut session, "program", "{ one + 1 }"), "2");
    assert_eq!(value(&mut session, "call", "call next(one)"), "2");

    // `fn f(x) = a*x^2`, which has captured 1/2 of the kind `number` as `a`.
    let digits =
        "\"014a01ff660001ff01ff780702ff000301ff61050301ff780002ff01ff01ff01ff61170001ff02ff\"";
    bind(&mut session, "kept", "decode-value", digits);
    for (operation, input, expected) in [
        ("call", "call kept(2)", "2"),
        ("program", "{ kept(t) + 1 }", "1 + 1/2*t^2"),
        (
            "program",
            "{ derivative(kept(t), t, 1) }",
            "derivative(1/2*t^2, t, 1)",
        ),
    ] {
        assert_eq!(value(&mut session, operation, input), expected, "{input}");
    }
}

#[test]
fn a_program_reads_the_session_and_changes_nothing_of_it() {
    let mut session = Session::new();
    bind(&mut session, "a", "eval", "3");
    let assumed = run(&mut session, "assume", "y: positive");
    assert!(assumed.committed_context_version().is_some());
    define(&mut session, &["fn sq(x) = x^2"]);
    let names = value(&mut session, "session-vars", "");
    let facts = value(&mut session, "assumptions", "");
    let version = session.version();

    let source = "{ let a = a + 1; fn sq(u) = u^3; let s = 0; \
                  for k in [1, 2] do { let c = call sq(k); let s = s + c }; \
                  if y > 0 then { s + a } else { return 0 } }";
    assert_eq!(value(&mut session, "program", source), "13");
    assert_eq!(session.version(), version);
    assert_eq!(value(&mut session, "session-vars", ""), names);
    assert_eq!(value(&mut session, "assumptions", ""), facts);
    assert_eq!(value(&mut session, "literal", "a"), "3");
    assert_eq!(value(&mut session, "call", "call sq(3)"), "9");
    // Without the assumption the condition is open.
    let outcome = execute(
        &Request::new("program", "", "{ if y > 0 then { 1 } else { 0 } }"),
        &mut context(Limits::new()),
    );
    assert_eq!(line(&outcome), "state\t0\t0\t0\tUndecided");

    // Around a program, `session-set` binds its result.
    bind(&mut session, "total", "program", source);
    assert_eq!(session.version(), version + 1);
    assert_eq!(value(&mut session, "literal", "total"), "13");
}

#[test]
fn only_a_program_runs_without_a_session() {
    let program = Request::new(
        "program",
        "",
        "{ fn f(x) = x + 1; let y = call f(1); [y, a] }",
    );
    let outcome = execute(&program, &mut context(Limits::new()));
    assert_eq!(line(&outcome), "answer\t0\t0\t0\tlist\tlist(2, a)\t-\t-");
    for (operation, input) in [("fn", "fn f(x) = x"), ("call", "call f(1)")] {
        let c = &mut context(Limits::new());
        let outcome = execute(&Request::new(operation, "", input), c);
        let error = outcome.result().as_ref().unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Unsupported));
        assert_eq!(c.work_used(), 0, "{operation}");
    }
}

// ---------------------------------------------------------------------------
// Frames

const FACT: &str = "fn fact(n) := { if n == 0 then { 1 } else { let r = call fact(n - 1); n*r } }";

#[test]
fn every_call_and_every_program_takes_a_frame() {
    let mut session = Session::new();
    define(&mut session, &[FACT]);
    let frames = |most| context(Limits::new().with_max_frames(most));
    for (operation, input, needed, result) in [
        ("call", "call fact(6)", 7, "720"),
        ("program", "{ fact(6) }", 8, "720"),
        ("program", "{ 1 }", 1, "1"),
        (
            "program",
            "{ let s = 0; for k in [1, 2, 3] do { let s = s + k }; s }",
            1,
            "6",
        ),
        ("eval", "2 + 3", 0, "5"),
    ] {
        let request = request(&session, operation, input);
        let outcome = session.execute(&request, &mut frames(needed));
        assert_eq!(shown(&outcome), result, "{input}");
        if needed > 0 {
            let outcome = session.execute(&request, &mut frames(needed - 1));
            assert_eq!(
                exceeded(&outcome),
                LimitId::Field(LimitField::Frames),
                "{input}"
            );
        }
    }
}

// The line names the operation alone, whatever the function is called and however
// deep the call is that fails.
#[test]
fn the_line_of_an_error_does_not_grow_with_the_calls() {
    let mut session = Session::new();
    let long = "a".repeat(200);
    for name in ["g", "other", &long] {
        let definition =
            format!("fn {name}(n) := {{ if n == 0 then {{ 1/0 }} else {{ call {name}(n - 1) }} }}");
        define(&mut session, &[&definition]);
    }
    let mut lines = Vec::new();
    for name in ["g", "other", &long] {
        for depth in [1, 10, 1_000] {
            let limits = Limits::new()
                .with_max_frames(2_000)
                .with_max_work(1 << 40)
                .with_max_nodes(1 << 30)
                .with_max_storage_bytes(1 << 40);
            let request = request(&session, "call", &format!("call {name}({depth})"));
            let outcome = session.execute(&request, &mut context(limits));
            let error = outcome.result().as_ref().unwrap_err();
            assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));
            assert_eq!(error.frames().len(), 1, "{error:?}");
            lines.push(line(&outcome));
        }
    }
    assert!(lines[0].len() <= MAX_FALLBACK_LINE_BYTES && !lines[0].contains("other"));
    lines.dedup();
    assert_eq!(lines.len(), 1, "{lines:?}");
}

// What a program has reserved is given back however it ends.
#[test]
fn a_context_is_used_again_after_a_limit() {
    let mut session = Session::new();
    define(&mut session, &[FACT, "fn down(n) := { call down(n + 1) }"]);
    let frames = Limits::new().with_max_frames(20);
    let storage = Limits::new()
        .with_max_work(1 << 30)
        .with_max_nodes(4_000)
        .with_max_frames(1 << 20);
    for (limits, input, field) in [
        (frames, "call down(0)", LimitField::Frames),
        (storage, "call down(0)", LimitField::Nodes),
    ] {
        let c = &mut context(limits);
        let request = request(&session, "call", input);
        let outcome = session.execute(&request, c);
        assert_eq!(exceeded(&outcome), LimitId::Field(field));
        assert_eq!(c.retained(), Storage::ZERO);
        let again = Request::new("call", "", "call fact(6)").with_context_version(2);
        assert_eq!(shown(&session.execute(&again, c)), "720");
        assert_eq!(c.retained(), Storage::ZERO);
    }
}
