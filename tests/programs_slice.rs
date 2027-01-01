//! The integration tests of the `programs` slice: the 15 tests of
//! `tests/environment/program_loops.rs` and the 31 of
//! `tests/environment/user_functions.rs` in
//! `cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78`, in the grammar of kalyx. Each
//! has the name of its source, but for those that [`LATER`] names, which need operations
//! of later releases. Where kalyx differs by its contracts, a comment says so.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    reason = "integration test helpers unwrap outcomes and panic on assertion failures"
)]

#[allow(
    dead_code,
    reason = "the test support module also serves other integration test files"
)]
mod support;

use std::fmt::Write as _;
use std::process::Command;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use kalyx::command::{Answer, serialize};
use kalyx::context::{CancelFlag, CancelProbe, Clock, Storage};
use kalyx::session::Session;
use kalyx::value::{IteratorStep, Value};
use kalyx::{
    Context, Error, ErrorKind, FaultKind, LimitField, LimitId, Limits, MathState, Outcome, Request,
    Settled, execute,
};

use support::Sequence;

/// The rows that need an operation of a later release.
const LATER: [(&str, &str); 5] = [
    (
        "environment::program_loops::a_loop_reads_specialized_multiplicities_through_an_array_atomically",
        "arrays and the members of a factorization",
    ),
    (
        "environment::user_functions::examples::ex4_members_select_owned_parts_by_exact_arity",
        "the members of a value",
    ),
    (
        "environment::user_functions::examples::ex5_promotion_is_exact_and_keeps_excluded_points",
        "promotion",
    ),
    (
        "environment::user_functions::properties::member_domains_for_fields_multivariate_systems_and_bound_reuse",
        "members, promotion and systems of polynomials",
    ),
    (
        "environment::user_functions::properties::members_analysis_and_ode_programs_match_exact_answers",
        "members, integration and differential equations",
    ),
];

const FACTORIAL: &str =
    "fn fact(n) := { if n == 0 then { 1 } else { let p = call fact(n - 1); n*p } }";
const INVALID: ErrorKind = ErrorKind::Fault(FaultKind::InvalidBinding);
const DIVISION: ErrorKind = ErrorKind::Fault(FaultKind::DivisionByZero);
const SYNTAX: ErrorKind = ErrorKind::Fault(FaultKind::Syntax);
const UNSUPPORTED: ErrorKind = ErrorKind::Fault(FaultKind::Unsupported);

type Roles<'a> = &'a [(&'a str, &'a str)];

// ---------------------------------------------------------------------------
// Requests

fn wide() -> Limits {
    Limits::new().with_max_work(100_000_000)
}

fn context(limits: Limits) -> Context {
    Context::new(limits, CancelFlag::new())
}

fn request(operation: &str, input: &str, roles: Roles) -> Request {
    let request = Request::new(operation, "x", input);
    roles.iter().fold(request, |request, (role, text)| {
        request.with_operand(role, text)
    })
}

/// The outcome of `request`, which leaves no storage reserved in `c`.
fn run(session: &mut Session, request: Request, c: &mut Context) -> Outcome {
    let outcome = session.execute(&request.with_context_version(session.version()), c);
    assert_eq!(c.retained(), Storage::ZERO, "{outcome:?}");
    outcome
}

/// The operation that the word in front of `text` names: `program` for a block, `fn` for
/// a definition, `call` for a call and `literal` for any other text.
fn of(text: &str) -> Request {
    let operation = match text.split([' ', '\t']).next().unwrap() {
        "{" => "program",
        "fn" => "fn",
        "call" => "call",
        _ => "literal",
    };
    request(operation, text, &[])
}

/// The display text of the value of `outcome`.
fn shown(outcome: &Outcome) -> String {
    let line = serialize(outcome, &mut context(wide())).unwrap();
    let line = String::from_utf8(line).unwrap();
    let fields: Vec<&str> = line.trim_end_matches('\n').split('\t').collect();
    match fields[0] {
        "value" => fields[4].to_owned(),
        "answer" => fields[5].to_owned(),
        "committed" => fields[6].to_owned(),
        _ => panic!("no value: {line}"),
    }
}

fn answer(session: &mut Session, request: Request) -> String {
    shown(&run(session, request, &mut context(wide())))
}

fn value(session: &mut Session, text: &str) -> String {
    answer(session, of(text))
}

/// The value of `text` in a session without bindings, which stays so.
fn alone(text: &str) -> String {
    let mut session = Session::new();
    let shown = value(&mut session, text);
    assert_eq!((session.version(), session.len()), (0, 0));
    shown
}

fn define(session: &mut Session, name: &str, request: Request, c: &mut Context) -> Outcome {
    let request = request.with_context_version(session.version());
    let outcome = session.define(name, &request, c);
    assert_eq!(c.retained(), Storage::ZERO, "{outcome:?}");
    outcome
}

/// Binds `name` to the value of `text`, whose display text it returns.
fn bind(session: &mut Session, name: &str, text: &str) -> String {
    bind_to(session, name, of(text))
}

fn bind_to(session: &mut Session, name: &str, request: Request) -> String {
    shown(&define(session, name, request, &mut context(wide())))
}

/// The error of `outcome`.
fn error(outcome: Outcome) -> Error {
    match outcome.into_result() {
        Err(error) => error,
        Ok(settled) => panic!("no error: {settled:?}"),
    }
}

/// The error of `text`, which changes nothing in `session`.
fn failure(session: &mut Session, text: &str) -> ErrorKind {
    failure_under(session, text, &mut context(wide())).kind()
}

fn failure_under(session: &mut Session, text: &str, c: &mut Context) -> Error {
    let before = snapshot(session);
    let found = error(run(session, of(text), c));
    assert_eq!(snapshot(session), before, "{text}");
    found
}

/// The error of binding `name` to the value of `text`, which changes nothing.
fn unbound(session: &mut Session, name: &str, text: &str, c: &mut Context) -> Error {
    let before = snapshot(session);
    let found = error(define(session, name, of(text), c));
    assert_eq!(snapshot(session), before, "{text}");
    found
}

/// The limit that `error` names.
fn limit(error: &Error) -> LimitField {
    let exceeded = error.exceeded().unwrap_or_else(|| panic!("{error:?}"));
    match exceeded.id() {
        LimitId::Field(field) => *field,
        id => panic!("{id:?}"),
    }
}

/// The version of `session`, and its names with their values.
fn snapshot(session: &Session) -> (u64, Vec<(String, String)>) {
    let (version, c) = (session.version(), &mut context(wide()));
    let names = session.list_names(version, c).unwrap();
    let shown = names.into_iter().map(|name| {
        let value = bound(session, &name);
        (name, value.display(&mut context(wide())).unwrap())
    });
    (version, shown.collect())
}

fn bound(session: &Session, name: &str) -> Value {
    let found = session.get(name, session.version(), &mut context(wide()));
    found.unwrap().unwrap()
}

/// Binds the function that `source` defines, and gives the names that it has captured
/// and its display text, which has its parameters and, in `=` or `:=`, its mode.
fn function(session: &mut Session, source: &str) -> (Vec<String>, String) {
    let text = value(session, source);
    let name = source.trim_start_matches("fn ").split('(').next().unwrap();
    let bound = bound(session, name);
    let function = bound.as_user_function().unwrap();
    assert_eq!(function.definition().name(), name);
    let captures = function.captures().map(|(name, _)| name.to_owned());
    (captures.collect(), text)
}

fn captures(session: &mut Session, source: &str) -> Vec<String> {
    function(session, source).0
}

fn on_stack(size: usize, check: impl FnOnce() + Send + 'static) {
    let thread = std::thread::Builder::new().stack_size(size);
    thread.spawn(check).unwrap().join().unwrap();
}

/// A clock that goes on by one at each reading.
#[derive(Clone, Default)]
struct Ticks(Arc<AtomicU64>);

impl Clock for Ticks {
    fn now(&mut self) -> u64 {
        self.0.fetch_add(1, Ordering::Relaxed)
    }
    fn fork(&self) -> Box<dyn Clock> {
        Box::new(self.clone())
    }
}

/// A probe that asks for the end of the request at its reading `at`.
#[derive(Clone)]
struct CancelAt {
    readings: Arc<AtomicU64>,
    at: u64,
}

impl CancelProbe for CancelAt {
    fn is_cancelled(&mut self) -> bool {
        self.readings.fetch_add(1, Ordering::Relaxed) >= self.at
    }
    fn fork(&self) -> Box<dyn CancelProbe> {
        Box::new(self.clone())
    }
}

// ---------------------------------------------------------------------------
// Loops

// The variable of a loop ends with its round, so the last expression does not read it.
#[test]
fn empty_and_finite_loops_return_unit_and_keep_bindings_in_the_program_frame() {
    let session = &mut Session::new();
    bind(session, "x", "100");
    bind(session, "total", "200");
    let before = snapshot(session);
    for (program, expected) in [
        ("{ for x in run iter-range(0, 0) do { 1/0 } }", "tuple()"),
        ("{ for x in run iter-range(0, 3) do { x } }", "tuple()"),
        (
            "{ let total = 0; for x in run iter-range(0, 4) do { let total = total + x }; total }",
            "6",
        ),
        // The name is again the one of the session.
        (
            "{ let total = 0; for x in run iter-range(0, 4) do { let total = total + x }; total + x }",
            "106",
        ),
    ] {
        assert_eq!(value(session, program), expected, "{program}");
    }
    assert_eq!(snapshot(session), before);
}

// A loop goes through a list and a tuple too.
#[test]
fn source_is_evaluated_once_and_only_iterator_values_are_accepted() {
    let session = &mut Session::new();
    let program = "{ let source = run iter-range(0, 4); let total = 0; \
         for x in source do { let source = run iter-range(0, 0); let total = total + x }; total }";
    assert_eq!(value(session, program), "6");
    bind(session, "saved", "99");
    for source in ["7", "\"iterator\"", "{a: 1}"] {
        let program = format!("{{ for x in {source} do {{ x }} }}");
        let found = unbound(session, "saved", &program, &mut context(wide()));
        assert_eq!(found.kind(), UNSUPPORTED, "{source}");
    }
    for (source, expected) in [("list(1, 2)", "3"), ("tuple()", "0"), ("(4, 5)", "9")] {
        let program =
            format!("{{ let total = 0; for x in {source} do {{ let total = total + x }}; total }}");
        assert_eq!(value(session, &program), expected, "{source}");
    }
}

// A `let` in a branch of an `if` ends with the branch, so the sum chooses its term with
// `piecewise`, whose conditions `f-refine` decides.
#[test]
fn nested_loops_share_the_frame_and_return_remains_block_local() {
    for (program, expected) in [
        (
            "{ let total = 0; for x in run iter-range(0, 3) do { for y in run iter-range(0, 2) do \
             { let total = total + 1; return 100 }; return 200 }; total }",
            "6",
        ),
        (
            "{ let total = 0; for x in run iter-range(0, 3) do { if x == 0 then \
             { let total = total + 10 } else { let total = total + x } }; total }",
            "0",
        ),
    ] {
        assert_eq!(alone(program), expected, "{program}");
    }
    let program = "{ let total = 0; for x in run iter-range(0, 3) do \
         { let total = total + piecewise(x == 0, 10, x) }; total }";
    let session = &mut Session::new();
    bind(session, "R", program);
    assert_eq!(answer(session, request("f-refine", "R", &[])), "13");
}

// The argument is a command in a command in place of a program. A function that a round
// defines ends with the round.
#[test]
fn functions_branches_pending_arguments_and_iterator_callbacks_share_the_vm() {
    let session = &mut Session::new();
    for source in [
        "fn add(a, b) = a + b",
        "fn bump(n) := { let total = n; for k in run iter-range(0, 2) do { let total = total + 1 }; total }",
        "fn positive(n) := { if n == 0 then { run col-equal(0, 1) } else { run col-equal(1, 1) } }",
    ] {
        value(session, source);
    }
    bind(session, "range", "{ run iter-range(0, 3) }");
    bind(session, "selected", "{ run iter-filter(range, positive) }");
    bind(session, "mapped", "{ run iter-map(selected, bump) }");
    let program = "{ let total = 0; for x in mapped do { let total = call add(total, x) }; \
         call add(total, run col-len(run iter-collect(run iter-range(0, 1)))) }";
    assert_eq!(value(session, program), "8");
    let program = "{ let last = 0; for x in run iter-range(1, 3) do \
         { fn local(y) = x + y; let last = call local(8) }; last }";
    assert_eq!(value(session, program), "10");
    let program = "{ for x in run iter-range(1, 3) do { fn local(y) = x + y }; call local(8) }";
    let unknown = ErrorKind::Fault(FaultKind::UnknownSymbol);
    assert_eq!(failure(session, program), unknown);
}

#[test]
fn iterator_skip_rounds_do_not_run_the_body() {
    let session = &mut Session::new();
    value(session, "fn never(x) := { run col-equal(0, 1) }");
    bind(session, "range", "{ run iter-range(0, 3) }");
    bind(session, "selected", "{ run iter-filter(range, never) }");
    let program = "{ for x in selected do { 1/0 } }";
    assert_eq!(value(session, program), "tuple()");
    bind(session, "other", "{ run iter-range(10, 12) }");
    bind(session, "paired", "{ run iter-zip(range, other) }");
    let program = "{ let count = 0; for pair in paired do { let count = count + 1 }; count }";
    assert_eq!(value(session, program), "2");
}

#[test]
fn infinite_yields_and_infinite_skips_fail_with_the_request_budget() {
    let session = &mut Session::new();
    bind(session, "saved", "17");
    bind(session, "source", "{ run iter-repeat(1) }");
    value(session, "fn never(x) := { run col-equal(0, 1) }");
    bind(session, "skipped", "{ run iter-filter(source, never) }");
    for source in ["source", "skipped"] {
        let c = &mut context(Limits::new().with_max_work(100_000));
        let program = format!("{{ for x in {source} do {{ let saved = x }} }}");
        let found = unbound(session, "saved", &program, c);
        assert_eq!(limit(&found), LimitField::Work, "{source}");
        assert!(c.work_used() > 90_000, "the loop has to run: {source}");
    }
}

#[test]
fn errors_in_iterator_callbacks_and_later_bodies_abort_the_whole_assignment() {
    let session = &mut Session::new();
    bind(session, "saved", "17");
    bind(session, "source", "{ run iter-range(0, 4) }");
    value(session, "fn bad(x) := { 1/(x - 2) }");
    bind(session, "mapped", "{ run iter-map(source, bad) }");
    for program in [
        "{ for x in source do { let saved = x; 1/(x - 2) } }",
        "{ for x in mapped do { let saved = x } }",
    ] {
        let found = unbound(session, "saved", program, &mut context(wide()));
        assert_eq!(found.kind(), DIVISION, "{program}");
    }
}

#[test]
fn exact_success_budget_includes_the_last_round_and_outer_commit() {
    let program = "{ let sum = 0; for x in run iter-range(0, 3) do { let sum = sum + x }; sum }";
    for is_bound in [false, true] {
        let given = |c: &mut Context| {
            let session = &mut Session::new();
            let outcome = if is_bound {
                define(session, "total", of(program), c)
            } else {
                run(session, of(program), c)
            };
            (outcome, session.version())
        };
        let full = &mut context(wide());
        let (outcome, version) = given(full);
        assert_eq!(
            (shown(&outcome).as_str(), version),
            ("3", u64::from(is_bound))
        );
        let work = full.work_used();
        let (outcome, version) = given(&mut context(wide().with_max_work(work)));
        assert_eq!(
            (shown(&outcome).as_str(), version),
            ("3", u64::from(is_bound))
        );
        let (outcome, version) = given(&mut context(wide().with_max_work(work - 1)));
        assert_eq!((limit(&error(outcome)), version), (LimitField::Work, 0));
    }
}

// The last element is kept in a name outside the loop.
#[test]
fn loops_do_not_allocate_call_frames_or_native_frames_per_iteration() {
    on_stack(256 * 1024, || {
        let program =
            "{ let last = 0; for x in run iter-range(0, 2000) do { let last = x }; last }";
        let c = &mut context(wide().with_max_frames(1));
        let outcome = execute(&of(program).with_input_version(5), c);
        assert_eq!(shown(&outcome), "1999");
        assert_eq!(outcome.input_version(), 5);
        assert_eq!(outcome.context_version(), 0);
        assert_eq!(outcome.committed_context_version(), None);
    });
}

#[test]
fn growing_accumulators_and_recursive_calls_keep_resource_errors_uncatchable() {
    let session = &mut Session::new();
    bind(session, "saved", "17");
    value(
        session,
        "fn recurse(x) := { for n in run iter-range(0, 1) do { call recurse(x) } }",
    );
    for (text, limits, field) in [
        (
            "{ let s = \"a\"; for x in run iter-range(0, 20) do { let s = run col-concat(s, s) }; s }",
            wide().with_max_storage_bytes(10_000),
            LimitField::StorageBytes,
        ),
        (
            "call recurse(0)",
            wide().with_max_frames(3),
            LimitField::Frames,
        ),
    ] {
        let found = unbound(session, "saved", text, &mut context(limits));
        assert_eq!(limit(&found), field, "{text}");
    }
}

// The last element is kept in a name outside the loop.
#[test]
fn loop_keywords_inside_strings_and_nested_blocks_are_data() {
    let program = "{ let last = 0; for x in run iter-list(list(\" do ; }\")) do \
         { let y = \" in do ; { --work 0\"; let last = x }; last }";
    assert_eq!(alone(program), "\" do ; }\"");
    for program in [
        "{ for x run iter-range(0, 1) do { x } }",
        "{ for x in run iter-range(0, 1) { x } }",
        "{ for x in run iter-range(0, 1) do x }",
        "{ for x in run iter-range(0, 1) do { x } trailing }",
        "{ for x in run iter-range(0, 1) do { return x; x } }",
    ] {
        assert_eq!(failure(&mut Session::new(), program), SYNTAX, "{program}");
    }
}

#[test]
fn program_loop_builds_steps_materializes_copies_and_drops_100000_maps() {
    on_stack(256 * 1024, || {
        let limits = Limits::new()
            .with_max_nodes(20_000_000)
            .with_max_storage_bytes(200_000_000)
            .with_max_depth(200_000)
            .with_max_work(u64::MAX);
        let c = &mut context(limits);
        let session = &mut Session::new();
        let program = "{ fn identity(x) = x; let chain = run iter-range(0, 1); \
             for depth in run iter-range(0, 100000) do { let chain = run iter-map(chain, identity) }; \
             chain }";
        let outcome = define(session, "chain", of(program), c);
        assert_eq!(outcome.committed_context_version(), Some(1));
        let copy = session.get("chain", 1, c).unwrap().unwrap();
        let iterator = copy.as_iterator().unwrap();
        let Settled::Value(step) = iterator.step(c).unwrap() else {
            panic!("a state");
        };
        assert!(matches!(step.outcome, IteratorStep::Yield(_)));
        let Settled::Value(list) = iterator.materialize(c).unwrap() else {
            panic!("a state");
        };
        assert_eq!(list.display(c).unwrap(), "list(0)");
    });
}

// The variable of the loops is `k`, since `i` is a reserved name.
#[test]
fn map_accumulator_preserves_aliases_and_stricter_receiving_checks() {
    let session = &mut Session::new();
    let program = "{ fn inc(x) = x + 1; let chain = run iter-range(0, 1); let old = chain; \
         for k in run iter-range(0, 4) do { let chain = run iter-map(chain, inc) }; \
         let first = run iter-collect(old); let last = run iter-collect(chain); list(first, last) }";
    assert_eq!(value(session, program), "list(list(0), list(4))");
    let chain = "{ fn identity(x) = x; let chain = run iter-range(0, 1); \
         for k in run iter-range(0, 20) do { let chain = run iter-map(chain, identity) }; chain }";
    bind(session, "chain", chain);
    let strict = &mut context(wide().with_max_nodes(50));
    let program = "{ fn identity(x) = x; \
         for k in run iter-range(0, 1) do { let chain = run iter-map(chain, identity) }; chain }";
    let found = unbound(session, "chain", program, strict);
    assert_eq!(limit(&found), LimitField::Nodes);
}

// A name that a round makes ends with the round, so `destination` is made before it.
#[test]
fn map_replacements_keep_closure_captures_and_distinct_source_bindings() {
    for (program, expected) in [
        (
            "{ fn inc(x) = x + 1; let chain = run iter-range(0, 1); \
             fn old() := { run iter-collect(chain) }; \
             for k in run iter-range(0, 4) do { let chain = run iter-map(chain, inc) }; \
             let first = call old(); let last = run iter-collect(chain); list(first, last) }",
            "list(list(0), list(4))",
        ),
        (
            "{ fn inc(x) = x + 1; let source = run iter-range(0, 1); let destination = 0; \
             for k in run iter-range(0, 4) do { let destination = run iter-map(source, inc) }; \
             let first = run iter-collect(source); let last = run iter-collect(destination); \
             list(first, last) }",
            "list(list(0), list(1))",
        ),
    ] {
        assert_eq!(alone(program), expected, "{program}");
    }
}

// ---------------------------------------------------------------------------
// User functions: examples

// A wrong number of arguments of a function of the session is an error of the syntax.
#[test]
fn ex1_immediate_functions_freeze_their_captures() {
    let session = &mut Session::new();
    bind(session, "a", "3");
    let (captures, text) = function(session, "fn affine(x) = a*x+1");
    assert_eq!(text, "fn affine(x) = a*x + 1; captures: [a]");
    assert_eq!(captures, ["a"]);
    bind(session, "a", "100");
    assert_eq!(value(session, "call affine(2)"), "7");
    assert_eq!(failure(session, "call affine()"), SYNTAX);
}

#[test]
fn ex2_delayed_programs_recurse_on_the_interpreter_stack() {
    let session = &mut Session::new();
    let (captures, text) = function(session, FACTORIAL);
    assert!(text.starts_with("fn fact(n) := { "), "{text}");
    assert!(captures.is_empty());
    assert_eq!(value(session, "call fact(6)"), "720");
    assert_eq!(value(session, "call fact(0)"), "1");
}

#[test]
fn ex3_returned_closures_own_their_captures() {
    let program = "{ fn make(a) := { fn add(x) = a + x; add }; \
         let plus2 = call make(2); call plus2(5) }";
    let output = Command::new(env!("CARGO_BIN_EXE_kalyx"))
        .args(["program", program])
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"value\t0\t0\t0\t7\n");
    let session = &mut Session::new();
    value(session, "fn make(a) := { fn add(x) = a + x; add }");
    let closure = bind(session, "plus2", "call make(2)");
    assert_eq!(closure, "fn add(x) = a + x; captures: [a]");
    bind(session, "a", "1000");
    assert_eq!(value(session, "call plus2(5)"), "7");
}

// A call has no frame of its own around that of the function.
#[test]
fn ex6_call_depth_counts_the_private_frame_of_a_top_level_call() {
    let session = &mut Session::new();
    value(session, FACTORIAL);
    let frames = |frames| context(wide().with_max_frames(frames));
    let found = unbound(session, "r", "call fact(6)", &mut frames(6));
    assert_eq!(limit(&found), LimitField::Frames);
    let outcome = run(session, of("call fact(6)"), &mut frames(7));
    assert_eq!(shown(&outcome), "720");
}

// ---------------------------------------------------------------------------
// User functions: properties

fn replaced(session: &mut Session, name: &str, bindings: &[&str]) -> String {
    let roles: Vec<_> = bindings.iter().map(|text| ("binding", *text)).collect();
    answer(session, request("f-subs", name, &roles))
}

// An immediate function is not evaluated when it is defined.
#[test]
fn immediate_hygiene_snapshot_alias_and_simultaneous_parameters() {
    let session = &mut Session::new();
    bind(session, "a", "3");
    value(session, "fn f(x) = a*x + 1");
    bind(session, "saved", "f");
    bind(session, "a", "100");
    assert_eq!(value(session, "call f(2)"), "7");
    value(session, "fn f(x) = x - 10");
    assert_eq!(value(session, "call saved(2)"), "7");
    let symbol = request("simplify", "x", &[]);
    bind_to(session, "a", symbol);
    value(session, "fn hygienic(x) = a + x + __arg0");
    bind(session, "R", "call hygienic(2)");
    assert_eq!(replaced(session, "R", &["x = 5", "__arg0 = 7"]), "14");
    value(session, "fn swap(x, y) = x - y");
    bind(session, "R", "call swap(y, x)");
    assert_eq!(replaced(session, "R", &["x = 2", "y = 7"]), "5");
    value(session, "fn absent(t) = z + t");
    bind(session, "z", "100");
    bind(session, "R", "call absent(1)");
    assert_eq!(replaced(session, "R", &["z = 2"]), "3");
    for (source, kind) in [
        ("fn bad(x, x) = x", INVALID),
        ("fn bad(pi) = pi", UNSUPPORTED),
        ("fn bad(bad) = 1", INVALID),
    ] {
        assert_eq!(failure(session, source), kind, "{source}");
    }
    value(session, "fn bad(x) = 1/0");
    assert_eq!(failure(session, "call bad(1)"), DIVISION);
}

// The conditions are written out, and an undecided one is a state.
#[test]
fn delayed_locals_closures_higher_order_and_timing() {
    let session = &mut Session::new();
    bind(session, "a", "8");
    value(session, "fn f(x) := { let a = x + 1; a*2 }");
    assert_eq!(value(session, "call f(3)"), "8");
    assert_eq!(value(session, "a"), "8");
    value(session, "fn make(a) := { fn add(x) = a + x; add }");
    bind(session, "plus2", "call make(2)");
    value(session, "fn apply(g, t) := { call g(t) }");
    assert_eq!(value(session, "call apply(plus2, 5)"), "7");
    value(session, "fn captured(x) := { call plus2(x) }");
    value(session, "fn plus2(x) = x + 100");
    assert_eq!(value(session, "call captured(5)"), "7");
    value(session, "fn later(x) := { let a = x; 1/0 }");
    let found = unbound(session, "a", "call later(2)", &mut context(wide()));
    assert_eq!(found.kind(), DIVISION);
    assert_eq!(value(session, "a"), "8");
    value(
        session,
        "fn branch(x) := { if and(0 <= x, x <= 0) then { 2 } else { 1/0 } }",
    );
    assert_eq!(value(session, "call branch(0)"), "2");
    value(
        session,
        "fn unknown() := { if z > 0 then { 1 } else { 2 } }",
    );
    let outcome = run(session, of("call unknown()"), &mut context(wide()));
    assert!(matches!(
        outcome.result(),
        Ok(Settled::State(MathState::Undecided))
    ));
    for source in [
        "fn bad() := {}",
        "fn bad() := { 1 --work 999 }",
        "fn bad() := { :clear }",
        "fn bad() := { return 1; 2 }",
    ] {
        assert_eq!(failure(session, source), SYNTAX, "{source}");
    }
}

// Two of the five parts: integrals, binomial coefficients and differential equations come
// in later releases.
#[test]
fn composed_analysis_integer_ode_numeric_and_independent_sessions() {
    let session = &mut Session::new();
    let precision = request("precision", "40", &[("rounding", "nearest")]);
    bind_to(session, "P", precision);
    value(session, "fn sine(t) := { run approx(sin(t), P) }");
    let outcome = run(session, of("call sine(0)"), &mut context(wide()));
    assert!(matches!(
        outcome.result(),
        Ok(Settled::Value(Answer::RealBall(_)))
    ));
    let other = &mut Session::new();
    let unknown = ErrorKind::Fault(FaultKind::UnknownSymbol);
    assert_eq!(failure(other, "call sine(0)"), unknown);
    assert_eq!(value(other, "{ fn f(x) = x + 1; call f(2) }"), "3");
    assert!(other.is_empty());
}

/// A fraction in lowest terms with a positive denominator.
fn fraction(numerator: i128, denominator: i128) -> (i128, i128) {
    let (mut a, mut b) = (numerator.abs(), denominator);
    while b != 0 {
        (a, b) = (b, a % b);
    }
    (numerator / a, denominator / a)
}

fn text((numerator, denominator): (i128, i128)) -> String {
    let mut text = numerator.to_string();
    if denominator != 1 {
        write!(text, "/{denominator}").unwrap();
    }
    text
}

/// `a*b + c`.
fn add_product(a: (i128, i128), b: (i128, i128), c: (i128, i128)) -> (i128, i128) {
    let (numerator, denominator) = (a.0 * b.0, a.1 * b.1);
    fraction(numerator * c.1 + c.0 * denominator, denominator * c.1)
}

#[test]
fn captures_and_returned_closures_match_exact_polynomial_values() {
    // a, u and v are fractions with numerators in -9..9 and denominators in 1..9; the
    // later `let a = 999` must not reach either function.
    let mut sequence = Sequence::new(260_626);
    for _ in 0..30 {
        let [a, u, v] = [(); 3].map(|()| {
            let numerator = sequence.next_in(-9, 9);
            fraction(numerator.into(), sequence.next_in(1, 9).into())
        });
        let degree = sequence.next_in(1, 4);
        let (a_text, u_text, v_text) = (text(a), text(u), text(v));
        let program = format!(
            "{{ let a = {a_text}; fn f(x, y) = x^{degree} + a*y + a; let a = 999; \
             call f({u_text}, {v_text}) }}"
        );
        let power = (0..degree).fold((1, 1), |power, _| add_product(power, u, (0, 1)));
        let want = add_product(a, v, add_product(power, (1, 1), a));
        assert_eq!(alone(&program), text(want), "{program}");
        let closure = format!(
            "{{ let a = {a_text}; fn make(k) := {{ fn inner(t) = k*t + a; inner }}; \
             let f = call make({u_text}); let a = 999; call f({v_text}) }}"
        );
        assert_eq!(alone(&closure), text(add_product(u, v, a)), "{closure}");
    }
}

// A `substitute` in a program does not reach the symbols of a value, so the session
// replaces the one of the result.
#[test]
fn recursion_higher_order_calls_and_hygiene_match_exact_answers() {
    // The saved alias keeps the recursive factorial after `fac` is defined again; n! is
    // the product 1*2*...*n.
    for n in 0..16_u64 {
        let program = format!(
            "{{ fn fac(n) := {{ if n == 0 then {{ 1 }} else {{ let p = call fac(n - 1); n*p }} }}; \
             let old = fac; fn fac(n) = n; call old({n}) }}"
        );
        let factorial: u64 = (1..=n).product();
        assert_eq!(alone(&program), factorial.to_string(), "{program}");
    }
    for n in 0..12 {
        let program = format!(
            "{{ fn f(x) = x^2 + 1; fn apply(g, n) := {{ call g(n) }}; call apply(f, {n}) }}"
        );
        assert_eq!(alone(&program), (n * n + 1).to_string(), "{program}");
        // The captured expression x is not the parameter x: f(n) = x + n.
        let session = &mut Session::new();
        let program = format!("{{ let a = x; fn f(x) = a + x; call f({n}) }}");
        bind(session, "R", &program);
        assert_eq!(replaced(session, "R", &["x = 7"]), (n + 7).to_string());
    }
}

// The function gives the ball, whose end points the test reads.
#[test]
fn a_captured_precision_decides_the_enclosure_width() {
    for bits in [8_u32, 12, 16, 20] {
        let program = format!(
            "{{ let P = run precision({bits}, nearest); fn f() := {{ run approx(1/3, P) }}; \
             let P = run precision(80, nearest); call f() }}"
        );
        let outcome = execute(&of(&program), &mut context(wide()));
        let Ok(Settled::Value(Answer::RealBall(ball))) = outcome.result() else {
            panic!("no ball: {outcome:?}");
        };
        // At most 2^(2 - bits) wide, and wider than 2^-(bits + 24), which a request for 80
        // bits could not leave.
        let (lower, upper) = (ball.ball().lower(), ball.ball().upper());
        for condition in [
            format!("{lower} <= 1/3"),
            format!("1/3 <= {upper}"),
            format!("{upper} - {lower} <= 1/{}", 1_u64 << (bits - 2)),
            format!("{upper} - {lower} > 1/{}", 1_u64 << (bits + 24)),
        ] {
            let program = format!("{{ if {condition} then {{ 1 }} else {{ 0 }} }}");
            assert_eq!(alone(&program), "1", "{bits} bits: {condition}");
        }
    }
}

// ---------------------------------------------------------------------------
// User functions: boundaries

// The part about a function with a captured value that has a hole. The others need the
// members of a value, promotion, matrices or equations. `rat-diff` gives the values: one
// has a pole, and only its condition takes the point from the other, `1 + x`.
#[test]
fn typed_members_promotions_domains_and_frame_lifetime() {
    let session = &mut Session::new();
    for (input, beside) in [("1/(x - 1)", "-1/4"), ("((x^2 - 1)/(x - 1))^2/2", "4")] {
        bind_to(session, "H", request("rat-diff", input, &[]));
        value(session, "fn hole(t) = H + t");
        bind(session, "V", "call hole(0)");
        assert_eq!(replaced(session, "V", &["x = 3"]), beside, "{input}");
        let at_the_hole = request("f-subs", "V", &[("binding", "x = 1")]);
        let found = error(run(session, at_the_hole, &mut context(wide())));
        let outside = ErrorKind::Fault(FaultKind::OutsideDomain);
        assert_eq!(found.kind(), outside, "{input}");
    }
}

// Six of the ten programs; the others need operations of later releases. An immediate
// function is not evaluated when it is defined.
#[test]
fn failing_programs_report_their_error_and_bind_nothing() {
    let session = &mut Session::new();
    for (program, kind) in [
        ("{ fn f(x) = x; call f() }", INVALID),
        ("{ fn f(x) = x; call f(1, 2) }", INVALID),
        ("{ fn f() = 1/0; call f() }", DIVISION),
        ("{ fn f() := { 1/0 }; call f() }", DIVISION),
        ("{ fn f(x) = x; call f({fn\tbad() = 1}) }", SYNTAX),
    ] {
        assert_eq!(failure(session, program), kind, "{program}");
        assert!(session.is_empty(), "{program}");
    }
    let program = "{ fn f(n) := { call f(n) }; call f(1) }";
    let found = failure_under(session, program, &mut context(wide()));
    assert_eq!(limit(&found), LimitField::Frames);
    assert_eq!(value(session, "{ fn f() = 1/0; 1 }"), "1");
    // Only the branch that is chosen runs.
    let program = "{ fn f(n) := { if n == 0 then { 7 } else { 1/0 } }; call f(0) }";
    assert_eq!(value(session, program), "7");
    assert!(session.is_empty());
}

#[test]
fn strings_in_programs_are_data() {
    let session = &mut Session::new();
    // The 26 characters hold separators, braces, a keyword, an option and quotes.
    let program = r#"{ let s = "a;b|c{d} then --work 1 \"q\""; run col-len(s) }"#;
    assert_eq!(value(session, program), "26");
    // Names inside a string are not captured.
    bind(session, "a", "1");
    bind(session, "s", "\"z\"");
    let (captures, text) = function(session, "fn quoted() := { \"a s then\" }");
    assert_eq!(text, "fn quoted() := { \"a s then\" }; captures: []");
    assert!(captures.is_empty());
    let text = value(session, "fn joined() := { run col-concat(\"a|\", s) }");
    assert_eq!(
        text,
        "fn joined() := { run col-concat(\"a|\", s) }; captures: [s]"
    );
    assert_eq!(value(session, "call joined()"), "\"a|z\"");
    assert_eq!(value(session, "call quoted()"), "\"a s then\"");
    for source in [
        "{ \"abc }",
        "fn open() := { \"abc }",
        "{ run col-len(\"a\\\") }",
    ] {
        assert_eq!(failure(session, source), SYNTAX, "{source}");
    }
}

// An undecided condition is a state.
#[test]
fn programs_build_and_operate_on_collection_values() {
    let session = &mut Session::new();
    let program = "{ let L = list(1, 2); let M = run col-concat(L, list(3)); run col-len(M) }";
    assert_eq!(value(session, program), "3");
    value(session, "fn second(s) := { run col-elem(s, 1) }");
    assert_eq!(value(session, "call second(\"x;y\")"), "\";\"");
    assert_eq!(value(session, "call second(tuple(1, list(2)))"), "list(2)");
    assert_eq!(
        value(session, "{ let L = tuple(\"a\", 2); L }"),
        "tuple(\"a\", 2)"
    );
    value(
        session,
        "fn same(a, b) := { if run col-equal(a, b) then { \"same\" } else { \"different\" } }",
    );
    assert_eq!(value(session, "call same(list(1), list(1))"), "\"same\"");
    let different = value(session, "call same(list(1), tuple(1))");
    assert_eq!(different, "\"different\"");
    for (name, symbol) in [("p", "x"), ("q", "y")] {
        let symbol = request("simplify", symbol, &[]);
        bind_to(session, name, symbol);
    }
    let outcome = run(
        session,
        of("call same(list(p), list(q))"),
        &mut context(wide()),
    );
    assert!(matches!(
        outcome.result(),
        Ok(Settled::State(MathState::Undecided))
    ));
}

// ---------------------------------------------------------------------------
// User functions: resources

fn storage(bytes: u64) -> Limits {
    let limits = wide().with_max_input_bytes(1 << 20);
    limits.with_max_storage_bytes(bytes)
}

/// The string of 20,000 letters, in quotes.
fn long_text() -> String {
    format!("\"{}\"", "a".repeat(20_000))
}

// The parameter costs one node and 20,009 bytes with its name. The value that a function
// reads or returns holds it a second time beside the parameter, and a name that a program
// gives the value again, and the argument of a call, a third time.
#[test]
fn copies_of_collection_values_inside_calls_are_checked_with_the_frames() {
    let session = &mut Session::new();
    for source in [
        "fn assigned(s) := { let M = s; run col-len(M) }",
        "fn simplified(s) := { s }",
        "fn inner(t) := { run col-len(t) }",
        "fn passed(s) := { call inner(s) }",
        "fn unread(s) := { 1 }",
    ] {
        value(session, source);
    }
    for (name, too_little, enough) in [
        ("unread", 15_000, 35_000),
        ("inner", 35_000, 50_000),
        ("simplified", 35_000, 50_000),
        ("assigned", 50_000, 100_000),
        ("passed", 50_000, 100_000),
    ] {
        let call = format!("call {name}({})", long_text());
        let found = failure_under(session, &call, &mut context(storage(too_little)));
        assert_eq!(limit(&found), LimitField::StorageBytes, "{name}");
        let outcome = run(session, of(&call), &mut context(storage(enough)));
        assert!(outcome.result().is_ok(), "{name}: {outcome:?}");
    }
}

// What a function has captured belongs to the function and is not counted again in a
// frame, but a local name that has the value holds it once more: under 70,000 bytes only
// the function without such a name fits.
#[test]
fn captures_bound_in_a_nested_frame_are_checked_with_the_frames() {
    let with = |reader: &str| {
        let mut session = Session::new();
        let list = format!("list({})", long_text());
        let outcome = define(&mut session, "L", of(&list), &mut context(storage(1 << 20)));
        assert!(outcome.result().is_ok(), "{outcome:?}");
        value(&mut session, reader);
        value(&mut session, "fn outer() := { call reader() }");
        let version = session.version();
        assert!(session.remove("L", version, &mut context(wide())).unwrap());
        session
    };
    let mut named = with("fn reader() := { let M = L; run col-len(M) }");
    let mut unnamed = with("fn reader() := { run col-len(L) }");
    let found = failure_under(&mut named, "call outer()", &mut context(storage(70_000)));
    assert_eq!(limit(&found), LimitField::StorageBytes);
    for (session, bytes) in [(&mut unnamed, 70_000), (&mut named, 100_000)] {
        let outcome = run(session, of("call outer()"), &mut context(storage(bytes)));
        assert_eq!(shown(&outcome), "1");
    }
}

// A captured value is shared, so there is no charge for a copy that could come too early.
#[test]
fn captured_collection_values_count_toward_function_storage() {
    let session = &mut Session::new();
    let list = format!("list({})", long_text());
    let outcome = define(session, "L", of(&list), &mut context(storage(1 << 20)));
    assert!(outcome.result().is_ok(), "{outcome:?}");
    // The list fits, and not a second time with the function that captures it.
    let source = "fn g() := { run col-len(L) }";
    let failed = &mut context(storage(30_000));
    let found = failure_under(session, source, failed);
    assert_eq!(limit(&found), LimitField::StorageBytes);
    let (captures, text) = function(session, source);
    assert_eq!(text, "fn g() := { run col-len(L) }; captures: [L]");
    assert_eq!(captures, ["L"]);
    assert_eq!(value(session, "call g()"), "1");
}

#[test]
fn recursive_self_alias_and_shared_limits() {
    let session = &mut Session::new();
    value(session, FACTORIAL);
    bind(session, "old", "fact");
    value(session, "fn fact(n) = n");
    assert_eq!(value(session, "call old(8)"), "40320");
    value(session, "fn loop(n) := { call loop(n) }");
    let c = &mut context(wide().with_max_frames(4));
    let found = failure_under(session, "call loop(1)", c);
    assert_eq!(limit(&found), LimitField::Frames);
    // The failed call has left no frame open in the same context.
    assert_eq!(shown(&run(session, of("call old(2)"), c)), "2");
    let c = &mut context(wide().with_max_nodes(150).with_max_frames(1_000));
    let found = failure_under(session, "call loop(1)", c);
    assert_eq!(limit(&found), LimitField::Nodes);
    let full = &mut context(wide());
    assert_eq!(shown(&run(session, of("call old(5)"), full)), "120");
    let work = full.work_used();
    let c = &mut context(wide().with_max_work(work));
    assert_eq!(shown(&run(session, of("call old(5)"), c)), "120");
    let c = &mut context(wide().with_max_work(work - 1));
    let found = failure_under(session, "call old(5)", c);
    assert_eq!(limit(&found), LimitField::Work);
    let before = snapshot(session);
    let stale = of("call old(3)").with_context_version(session.version() - 1);
    let found = error(session.execute(&stale, &mut context(wide())));
    assert_eq!(found.kind(), ErrorKind::Fault(FaultKind::StaleEnvironment));
    assert_eq!(snapshot(session), before);
}

// A long loop is the work, and a clock and a probe that the test drives say when. The
// part about a matrix comes with the matrices.
#[test]
fn receiving_capture_limits_cancel_and_deadline_roll_back() {
    let session = &mut Session::new();
    value(
        session,
        "fn big(n) := { let t = 0; for k in run iter-range(0, n) do { let t = t + k }; t }",
    );
    assert_eq!(value(session, "call big(4)"), "6");
    let flag = CancelFlag::new();
    flag.cancel();
    let cancelled = &mut Context::new(wide(), flag);
    let found = unbound(session, "result", "call big(2)", cancelled);
    assert_eq!(found.kind(), ErrorKind::Cancelled);
    let limits = wide().with_max_work(u64::MAX);
    let readings = Arc::new(AtomicU64::new(0));
    let probe = CancelAt {
        readings: Arc::clone(&readings),
        at: 20_000,
    };
    let c = &mut Context::with_observers(limits, Box::new(Ticks::default()), Box::new(probe));
    let found = unbound(session, "result", "call big(50000)", c);
    assert_eq!(found.kind(), ErrorKind::Cancelled);
    assert!(readings.load(Ordering::Relaxed) > 20_000);
    let clock = Ticks::default();
    let c = Context::with_observers(limits, Box::new(clock), Box::new(CancelFlag::new()));
    let c = &mut c.with_deadline(500);
    let found = unbound(session, "result", "call big(50000)", c);
    assert_eq!(found.kind(), ErrorKind::DeadlineExceeded);
    assert!(c.work_used() > 1_000, "the loop has to run");
    let names = session.list_names(session.version(), &mut context(wide()));
    assert_eq!(names.unwrap(), ["big"]);
}

// The 24 promotions in one another and the matrix come with later releases.
#[test]
fn explicit_stack_ceiling_temporary_limits_and_command_nesting() {
    let session = &mut Session::new();
    value(session, "fn loop(n) := { call loop(n) }");
    for (limits, field) in [
        (wide().with_max_frames(1_000), LimitField::Frames),
        (
            wide().with_max_frames(1_000).with_max_nodes(80),
            LimitField::Nodes,
        ),
    ] {
        let found = failure_under(session, "call loop(1)", &mut context(limits));
        assert_eq!(limit(&found), field);
    }
    for source in ["call", "{ }", "call\tloop"] {
        assert_eq!(failure(session, source), SYNTAX, "{source}");
    }
    bind(session, "call", "3");
    let name = request("literal", "call", &[]);
    assert_eq!(answer(session, name), "3");
    value(session, "fn id(v) := { v }");
    assert_eq!(value(session, "call id(list(1, 2))"), "list(1, 2)");
    for argument in ["fn\tbad() = 1", "let\tbad = 1"] {
        let source = format!("call id({{{argument}}})");
        assert_eq!(failure(session, &source), SYNTAX, "{source}");
    }
}

// `fact(3)` needs four frames, `fail(1)` and `fact(2)` three.
#[test]
fn nested_call_failures_restore_depth_for_context_reuse() {
    let session = &mut Session::new();
    value(session, FACTORIAL);
    value(session, "fn fail(n) := { let p = call fact(n); 1/0 }");
    bind(session, "result", "17");
    let c = &mut context(wide().with_max_frames(3));
    for _ in 0..8 {
        let found = unbound(session, "result", "call fact(3)", c);
        assert_eq!(limit(&found), LimitField::Frames);
        assert_eq!(shown(&run(session, of("call fact(2)"), c)), "2");
        let found = unbound(session, "result", "call fail(1)", c);
        assert_eq!(found.kind(), DIVISION);
        assert_eq!(shown(&run(session, of("call fact(2)"), c)), "2");
        assert_eq!(shown(&run(session, of("result"), c)), "17");
    }
    let c = &mut context(wide().with_max_frames(0));
    let found = failure_under(session, "call fact(0)", c);
    assert_eq!(limit(&found), LimitField::Frames);
    assert_eq!(shown(&run(session, of("2 + 3"), c)), "5");
}

// ---------------------------------------------------------------------------
// User functions: captures of collections with keys

#[test]
fn keyed_heads_and_nested_field_names_are_data_but_values_are_captured() {
    let session = &mut Session::new();
    for name in ["record", "map", "outer", "inner", "field"] {
        bind(session, name, "99");
    }
    bind(session, "payload", "7");
    let source = r#"fn build() := { record(outer: record(inner: payload), field: map("\";|record(fake: x)": payload)) }"#;
    assert_eq!(captures(session, source), ["payload"]);
    let source = "fn key_and_value() := { record(record: record, field: field) }";
    assert_eq!(captures(session, source), ["field", "record"]);
    let both = value(session, "call key_and_value()");
    assert_eq!(both, "record(field: 99, record: 99)");
    let version = session.version();
    let removed = session.remove("payload", version, &mut context(wide()));
    assert!(removed.unwrap());
    assert_eq!(
        value(session, "call build()"),
        r#"record(field: map("\";|record(fake: x)": 7), outer: record(inner: 7))"#
    );
}

// A command is no operand of a comparison, so its value has a name first.
#[test]
fn field_operand_does_not_capture_its_same_named_binding() {
    let session = &mut Session::new();
    bind(session, "field", "99");
    bind(session, "r", "record(field: 9)");
    let source = "fn read() := { run col-field(r, field) }";
    assert_eq!(captures(session, source), ["r"]);
    let version = session.version();
    assert!(session.remove("r", version, &mut context(wide())).unwrap());
    assert_eq!(value(session, "call read()"), "9");
    bind(session, "r", "record(field: 0)");
    let source =
        "fn choose() := { let v = run col-field(r, field); if v == 0 then { 2 } else { 3 } }";
    assert_eq!(captures(session, source), ["r"]);
    assert_eq!(value(session, "call choose()"), "2");
}

#[test]
fn then_and_else_are_field_data_in_standalone_calculations() {
    let session = &mut Session::new();
    bind(session, "then", "99");
    bind(session, "else", "99");
    bind(session, "r", "record(then: 9, else: 8)");
    for (name, expected) in [("then", "9"), ("else", "8")] {
        let source = format!("fn read_{name}() := {{ run col-field(r, {name}) }}");
        assert_eq!(captures(session, &source), ["r"]);
        assert_eq!(value(session, &format!("call read_{name}()")), expected);
    }
}

#[test]
fn new_map_command_heads_are_data_while_operand_names_are_references() {
    let session = &mut Session::new();
    for name in ["col", "lookup", "contains"] {
        bind(session, name, "99");
    }
    bind(session, "m", r#"map("x": 1)"#);
    bind(session, "key", r#""x""#);
    for (source, call, expected) in [
        (
            "fn read_map() := { run col-lookup(m, key) }",
            "call read_map()",
            "1",
        ),
        (
            "fn has_key() := { run col-contains(m, key) }",
            "call has_key()",
            "true",
        ),
    ] {
        assert_eq!(captures(session, source), ["key", "m"]);
        assert_eq!(value(session, call), expected);
    }
}

// A function cannot have the name of a head of the grammar.
#[test]
fn ordinary_record_and_map_names_and_callable_names_keep_their_captures() {
    let session = &mut Session::new();
    bind(session, "record", "2");
    bind(session, "map", "3");
    let source = "fn sum() := { record + map }";
    assert_eq!(captures(session, source), ["map", "record"]);
    assert_eq!(value(session, "call sum()"), "5");
    assert_eq!(failure(session, "fn record(x) = x + 1"), INVALID);
    value(session, "fn next(x) = x + 1");
    let source = "fn invoke() := { call next(3) }";
    assert_eq!(captures(session, source), ["next"]);
    assert_eq!(value(session, "call invoke()"), "4");
}

// The three strings take 60,038 bytes, and the function that captures none of them fits
// beside them.
#[test]
fn irrelevant_large_key_bindings_do_not_inflate_closure_storage() {
    let session = &mut Session::new();
    for name in ["record", "map", "alpha"] {
        let text = of(&long_text());
        let outcome = define(session, name, text, &mut context(storage(1 << 20)));
        assert!(outcome.result().is_ok(), "{name}: {outcome:?}");
    }
    let source = r#"fn compact() := { record(alpha: map("x": 1)) }"#;
    let outcome = run(session, of(source), &mut context(storage(61_000)));
    assert!(outcome.result().is_ok(), "{outcome:?}");
    let function = bound(session, "compact");
    let function = function.as_user_function().unwrap();
    assert_eq!(function.captures().count(), 0);
    let text = value(session, "call compact()");
    assert_eq!(text, r#"record(alpha: map("x": 1))"#);
}

// ---------------------------------------------------------------------------
// The inventory

#[test]
fn every_inventory_row_of_the_programs_slice_has_its_test() {
    let source = include_str!("programs_slice.rs");
    let rows: Vec<&str> = include_str!("../vectors/integration_tests.tsv")
        .lines()
        .filter_map(|line| line.split('\t').next())
        .filter(|id| {
            id.starts_with("environment::program_loops::")
                || id.starts_with("environment::user_functions::")
        })
        .collect();
    assert_eq!(rows.len(), 46);
    for (id, _) in LATER {
        assert!(rows.contains(&id), "{id}");
    }
    for id in rows {
        let name = id.rsplit("::").next().unwrap();
        let has_test = source.contains(&format!("#[test]\nfn {name}() {{"));
        let is_later = LATER.iter().any(|(later, _)| *later == id);
        assert_ne!(has_test, is_later, "{id}");
    }
}
