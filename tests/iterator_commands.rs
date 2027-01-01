//! Integration tests for the iterator commands of the command entry:
//! `iter-range`, `iter-counter`, `iter-repeat`, `iter-list`, `iter-map`,
//! `iter-filter`, `iter-zip`, `iter-product`, `iter-permutations`,
//! `iter-combinations`, `iter-collect`, and `iter-step`.
//!
//! Covers functional semantics and error ordering, pre-cancelled and expired
//! empty-table `iter-product`, bare unbound symbol rejection in operand-reading
//! order, `iter-product` full revalidation before kind checks and empty-source
//! short-circuiting, output determinism and byte bounds for `Answer::Iterator`,
//! value-model registry and checked storage invariants, exact resource limits
//! and per-charge-point cancellation, `session-set` rollback, deep zip nesting
//! on a 2 MiB thread stack, injected-clock deadlines, and seeded randomized
//! requests across all 21 collection, literal, and iterator operations.

#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "integration test helpers unwrap outcomes and panic on assertion failures"
)]

use std::collections::BTreeMap;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use kalyx::command::{Answer, serialize};
use kalyx::context::{CancelFlag, CancelProbe, Clock, Storage, StorageCost};
use kalyx::number::Integer;
use kalyx::program::UserFunction;
use kalyx::session::Session;
use kalyx::syntax::{UserCallTable, parse_user_function};
use kalyx::value::{
    AtomPayload, IteratorForecast, IteratorStep, IteratorValue, KIND_ITERATOR, KindDescriptor,
    List, Value, find_kind,
};
use kalyx::{
    Context, Error, ErrorKind, FaultKind, LimitField, LimitId, Limits, MathState, Outcome, Request,
    Settled, Span, execute,
};

const MAX_FALLBACK_LINE_BYTES: usize = 1_465;
const TWO_TO_64: &str = "18446744073709551616";
const TWO_TO_100: &str = "1267650600228229401496703205376";

// ---------------------------------------------------------------------------
// Fakes and helpers

#[derive(Clone, Default)]
struct FakeClock {
    now: Arc<AtomicU64>,
    reads: Arc<AtomicU64>,
}

impl FakeClock {
    fn at(now: u64) -> Self {
        let clock = Self::default();
        clock.set(now);
        clock
    }

    fn set(&self, now: u64) {
        self.now.store(now, Ordering::SeqCst);
    }
}

impl Clock for FakeClock {
    fn now(&mut self) -> u64 {
        self.reads.fetch_add(1, Ordering::SeqCst);
        self.now.load(Ordering::SeqCst)
    }

    fn fork(&self) -> Box<dyn Clock> {
        Box::new(self.clone())
    }
}

#[derive(Clone, Default)]
struct TickingClock {
    reads: Arc<AtomicU64>,
}

impl TickingClock {
    fn reads(&self) -> u64 {
        self.reads.load(Ordering::SeqCst)
    }
}

impl Clock for TickingClock {
    fn now(&mut self) -> u64 {
        self.reads.fetch_add(1, Ordering::SeqCst) + 1
    }

    fn fork(&self) -> Box<dyn Clock> {
        Box::new(self.clone())
    }
}

#[derive(Clone)]
struct CountingProbe {
    polls: Arc<AtomicU64>,
    cancel_after: u64,
}

impl CountingProbe {
    fn after(cancel_after: u64) -> Self {
        Self {
            polls: Arc::new(AtomicU64::new(0)),
            cancel_after,
        }
    }

    fn never() -> Self {
        Self::after(u64::MAX)
    }

    fn polls(&self) -> u64 {
        self.polls.load(Ordering::SeqCst)
    }
}

impl CancelProbe for CountingProbe {
    fn is_cancelled(&mut self) -> bool {
        let poll = self.polls.fetch_add(1, Ordering::SeqCst) + 1;
        poll > self.cancel_after
    }

    fn fork(&self) -> Box<dyn CancelProbe> {
        Box::new(self.clone())
    }
}

struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn index(&mut self, len: usize) -> usize {
        (self.next_u64() as usize) % len
    }

    fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        let idx = self.index(items.len());
        &items[idx]
    }
}

fn context(limits: Limits) -> Context {
    Context::new(limits, CancelFlag::new())
}

fn observed(limits: Limits, clock: impl Clock + 'static, probe: &CountingProbe) -> Context {
    Context::with_observers(limits, Box::new(clock), Box::new(probe.clone()))
}

fn wide() -> Limits {
    Limits::new()
        .with_max_work(u64::MAX)
        .with_max_depth(1 << 20)
        .with_max_nodes(1 << 40)
        .with_max_storage_bytes(1 << 40)
        .with_max_output_bytes(u64::MAX)
        .with_max_exponent(1 << 20)
}

fn run(request: &Request, limits: Limits) -> (Outcome, Context) {
    let mut ctx = context(limits);
    let outcome = execute(request, &mut ctx);
    assert_eq!(ctx.retained(), Storage::ZERO);
    (outcome, ctx)
}

fn line(outcome: &Outcome) -> String {
    let mut ctx = context(wide());
    let bytes = serialize(outcome, &mut ctx).expect("serialize outcome");
    assert_eq!(ctx.retained(), Storage::ZERO);
    String::from_utf8(bytes).expect("valid utf-8 line")
}

fn fields(line: &str) -> Vec<&str> {
    line.strip_suffix('\n')
        .expect("line ends with newline")
        .split('\t')
        .collect()
}

fn answer(outcome: &Outcome) -> &Answer {
    match outcome.result() {
        Ok(Settled::Value(value)) => value,
        other => panic!("expected settled value, got {other:?}"),
    }
}

fn error(outcome: &Outcome) -> &Error {
    match outcome.result() {
        Err(err) => err,
        other => panic!("expected error, got {other:?}"),
    }
}

fn frames(err: &Error) -> Vec<(&str, u64)> {
    err.frames()
        .iter()
        .map(|frame| (frame.name(), frame.operand_index()))
        .collect()
}

fn assert_fault(err: &Error, expected: FaultKind, expected_span: Option<Span>) {
    assert_eq!(err.kind(), ErrorKind::Fault(expected), "error: {err:?}");
    assert_eq!(err.span(), expected_span, "error: {err:?}");
}

fn assert_limit(err: &Error, field: LimitField) {
    assert_eq!(err.kind(), ErrorKind::ResourceLimit, "error: {err:?}");
    assert_eq!(
        err.exceeded().expect("limit metadata").id(),
        &LimitId::Field(field),
        "error: {err:?}"
    );
}

fn assert_answer_term_text(outcome: &Outcome, expected: &str) {
    let Answer::Term(term) = answer(outcome) else {
        panic!("expected Answer::Term, got {:?}", answer(outcome));
    };
    let mut ctx = context(wide());
    assert_eq!(term.display(&mut ctx).unwrap(), expected);
}

fn assert_answer_value_display(outcome: &Outcome, expected_kind: &str, expected_display: &str) {
    let rendered = line(outcome);
    let cols = fields(&rendered);
    assert_eq!(cols[0], "answer", "line: {rendered:?}");
    assert_eq!(cols[4], expected_kind, "line: {rendered:?}");
    assert_eq!(cols[5], expected_display, "line: {rendered:?}");
    assert_eq!(cols[6], "-", "line: {rendered:?}");
    assert_eq!(cols[7], "-", "line: {rendered:?}");
}

fn define_in(session: &mut Session, name: &str, req: Request) {
    let req = req.with_context_version(session.version());
    let mut ctx = context(wide());
    let outcome = session.define(name, &req, &mut ctx);
    assert!(
        outcome.result().is_ok(),
        "define {name} failed: {:?}",
        outcome.result()
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
}

fn session_run(session: &mut Session, req: Request, limits: Limits) -> (Outcome, Context) {
    let req = req.with_context_version(session.version());
    let mut ctx = context(limits);
    let outcome = session.execute(&req, &mut ctx);
    assert_eq!(ctx.retained(), Storage::ZERO);
    (outcome, ctx)
}

fn collect_stateless(req: Request) -> Outcome {
    let mut session = Session::new();
    define_in(&mut session, "it", req);
    session_run(
        &mut session,
        Request::new("iter-collect", "", "it"),
        Limits::new(),
    )
    .0
}

fn field_of(session: &mut Session, record_name: &str, field: &str) -> Outcome {
    session_run(
        session,
        Request::new("col-field", "", record_name).with_operand("field", field),
        Limits::new(),
    )
    .0
}

fn find_min_limit<F>(mut run_with: F) -> u64
where
    F: FnMut(u64) -> Outcome,
{
    let mut high: u64 = 1;
    while run_with(high).result().is_err() {
        high = high.checked_mul(2).expect("limit search overflow");
    }
    let mut low: u64 = 0;
    while low + 1 < high {
        let mid = low + (high - low) / 2;
        if run_with(mid).result().is_ok() {
            high = mid;
        } else {
            low = mid;
        }
    }
    high
}

// ---------------------------------------------------------------------------
// 1. Functional positive and negative coverage for all twelve iter-* commands

#[test]
fn iter_range_covers_signed_bounds_steps_empty_ranges_and_errors() {
    let req = Request::new("iter-range", "", "0")
        .with_operand("end", "7")
        .with_operand("step", "3");
    let (out, _) = run(&req, Limits::new());
    assert!(matches!(answer(&out), Answer::Iterator(_)));
    assert_answer_value_display(&out, "iterator", "iterator(range, next=0, end=7, step=3)");
    assert_answer_value_display(&collect_stateless(req), "list", "list(0, 3, 6)");

    let default_step = Request::new("iter-range", "", "-2").with_operand("end", "2");
    assert_answer_value_display(
        &collect_stateless(default_step),
        "list",
        "list(-2, -1, 0, 1)",
    );

    let negative_step = Request::new("iter-range", "", "5")
        .with_operand("end", "0")
        .with_operand("step", "-2");
    assert_answer_value_display(&collect_stateless(negative_step), "list", "list(5, 3, 1)");

    let negative_bounds = Request::new("iter-range", "", "-1")
        .with_operand("end", "-6")
        .with_operand("step", "-2");
    assert_answer_value_display(
        &collect_stateless(negative_bounds),
        "list",
        "list(-1, -3, -5)",
    );

    for empty_req in [
        Request::new("iter-range", "", "5").with_operand("end", "5"),
        Request::new("iter-range", "", "5")
            .with_operand("end", "2")
            .with_operand("step", "1"),
        Request::new("iter-range", "", "0")
            .with_operand("end", "5")
            .with_operand("step", "-1"),
    ] {
        assert_answer_value_display(&collect_stateless(empty_req), "list", "list()");
    }

    // Zero step fails with InvalidInterval at the `step` operand index.
    let (zero_step, _) = run(
        &Request::new("iter-range", "", "0")
            .with_operand("end", "2")
            .with_operand("step", "0"),
        Limits::new(),
    );
    let err = error(&zero_step);
    assert_fault(err, FaultKind::InvalidInterval, None);
    assert_eq!(frames(err), [("iter-range", 2)]);

    // When `step` precedes `end` in the operand table, zero step reports at operand 1.
    let (zero_step_first, _) = run(
        &Request::new("iter-range", "", "0")
            .with_operand("step", "0")
            .with_operand("end", "2"),
        Limits::new(),
    );
    let err = error(&zero_step_first);
    assert_fault(err, FaultKind::InvalidInterval, None);
    assert_eq!(frames(err), [("iter-range", 1)]);

    // Non-integer bounds or step fail with Unsupported at the exact operand index.
    for (req, op_index) in [
        (
            Request::new("iter-range", "", "1/2").with_operand("end", "2"),
            0,
        ),
        (
            Request::new("iter-range", "", "0").with_operand("end", "\"a\""),
            1,
        ),
        (
            Request::new("iter-range", "", "0")
                .with_operand("end", "2")
                .with_operand("step", "1/2"),
            2,
        ),
    ] {
        let (out, _) = run(&req, Limits::new());
        let err = error(&out);
        assert_fault(err, FaultKind::Unsupported, None);
        assert_eq!(frames(err), [("iter-range", op_index)]);
    }
}

#[test]
fn iter_counter_covers_signed_starts_default_step_and_errors() {
    let mut session = Session::new();

    // Negative start and positive step: -2, 1.
    define_in(
        &mut session,
        "c1",
        Request::new("iter-counter", "", "-2").with_operand("step", "3"),
    );
    define_in(&mut session, "s1", Request::new("iter-step", "", "c1"));
    assert_answer_value_display(&field_of(&mut session, "s1", "status"), "text", "\"yield\"");
    assert_answer_term_text(&field_of(&mut session, "s1", "value"), "-2");
    define_in(
        &mut session,
        "c1_next",
        Request::new("col-field", "", "s1").with_operand("field", "next"),
    );
    define_in(&mut session, "s2", Request::new("iter-step", "", "c1_next"));
    assert_answer_value_display(&field_of(&mut session, "s2", "status"), "text", "\"yield\"");
    assert_answer_term_text(&field_of(&mut session, "s2", "value"), "1");

    // Default step = 1: 4, 5.
    define_in(&mut session, "c2", Request::new("iter-counter", "", "4"));
    define_in(&mut session, "s3", Request::new("iter-step", "", "c2"));
    assert_answer_term_text(&field_of(&mut session, "s3", "value"), "4");
    define_in(
        &mut session,
        "c2_next",
        Request::new("col-field", "", "s3").with_operand("field", "next"),
    );
    define_in(&mut session, "s4", Request::new("iter-step", "", "c2_next"));
    assert_answer_term_text(&field_of(&mut session, "s4", "value"), "5");

    // Negatives: zero step -> InvalidInterval at `step` index; non-integer
    // start/step -> Unsupported.
    let (zero_step, _) = run(
        &Request::new("iter-counter", "", "0").with_operand("step", "0"),
        Limits::new(),
    );
    let err = error(&zero_step);
    assert_fault(err, FaultKind::InvalidInterval, None);
    assert_eq!(frames(err), [("iter-counter", 1)]);

    for (req, op_index) in [
        (Request::new("iter-counter", "", "\"a\""), 0),
        (
            Request::new("iter-counter", "", "0").with_operand("step", "1/2"),
            1,
        ),
    ] {
        let (out, _) = run(&req, Limits::new());
        let err = error(&out);
        assert_fault(err, FaultKind::Unsupported, None);
        assert_eq!(frames(err), [("iter-counter", op_index)]);
    }
}

#[test]
fn iter_repeat_repeats_any_value_retains_unbound_symbols_and_rejects_bad_requests() {
    let mut session = Session::new();
    define_in(
        &mut session,
        "rep",
        Request::new("iter-repeat", "", "list(\"a;b\", tuple(3))"),
    );
    define_in(&mut session, "step1", Request::new("iter-step", "", "rep"));
    assert_answer_value_display(
        &field_of(&mut session, "step1", "status"),
        "text",
        "\"yield\"",
    );
    assert_answer_value_display(
        &field_of(&mut session, "step1", "value"),
        "list",
        "list(\"a;b\", tuple(3))",
    );

    // Collecting an infinite repeat iterator fails with ResourceLimit(Nodes).
    let (collect_out, _) = session_run(
        &mut session,
        Request::new("iter-collect", "", "rep"),
        Limits::new(),
    );
    assert_limit(error(&collect_out), LimitField::Nodes);
    assert_eq!(frames(error(&collect_out)), [("iter-collect", 0)]);

    // Unbound bare symbol is retained as a symbol term.
    let (sym_iter, _) = run(&Request::new("iter-repeat", "", "missing"), Limits::new());
    assert!(matches!(answer(&sym_iter), Answer::Iterator(_)));
    assert_answer_value_display(&sym_iter, "iterator", "iterator(repeat, value=term)");

    define_in(
        &mut session,
        "rep_sym",
        Request::new("iter-repeat", "", "missing"),
    );
    define_in(
        &mut session,
        "sym_step",
        Request::new("iter-step", "", "rep_sym"),
    );
    assert_answer_term_text(&field_of(&mut session, "sym_step", "value"), "missing");

    // Negatives: unknown role -> Unsupported at operand 1; empty input -> Syntax at 0..0.
    let (unknown_role, _) = run(
        &Request::new("iter-repeat", "", "1").with_operand("count", "2"),
        Limits::new(),
    );
    let err = error(&unknown_role);
    assert_fault(err, FaultKind::Unsupported, None);
    assert_eq!(frames(err), [("iter-repeat", 1)]);

    let (empty_in, _) = run(&Request::new("iter-repeat", "", ""), Limits::new());
    let err = error(&empty_in);
    assert_fault(err, FaultKind::Syntax, Span::new(0, 0));
    assert_eq!(frames(err), [("iter-repeat", 0)]);
}

#[test]
fn iter_list_materializes_identically_and_rejects_non_lists() {
    let req = Request::new("iter-list", "", "list(1, \"x\", true)");
    let (out, _) = run(&req, Limits::new());
    assert!(matches!(answer(&out), Answer::Iterator(_)));
    assert_answer_value_display(&out, "iterator", "iterator(list, position=0, length=3)");
    assert_answer_value_display(&collect_stateless(req), "list", "list(1, \"x\", true)");

    assert_answer_value_display(
        &collect_stateless(Request::new("iter-list", "", "[]")),
        "list",
        "list()",
    );

    for bad in ["tuple(1)", "\"abc\"", "42", "record(a: 1)"] {
        let (out, _) = run(&Request::new("iter-list", "", bad), Limits::new());
        let err = error(&out);
        assert_fault(err, FaultKind::Unsupported, None);
        assert_eq!(frames(err), [("iter-list", 0)]);
    }
}

/// Binds the function `source`.
fn define_function(session: &mut Session, source: &str) {
    let (outcome, _) = session_run(session, Request::new("fn", "", source), wide());
    assert!(outcome.result().is_ok(), "{source}: {outcome:?}");
}

/// A session with the iterator `it` over 0, 1 and 2, a function that squares, one that
/// accepts numbers above 0, and others that do not decide.
fn function_session() -> Session {
    let mut session = Session::new();
    for source in [
        "fn square(x) := { x^2 }",
        "fn some(x) := { if x > 0 then { true } else { false } }",
        "fn open(x) := { run col-equal(w, x) }",
        "fn number(x) := { 1 }",
        "fn two(x, y) := { x }",
        "fn bad(x) := { 1/(x - 1) }",
    ] {
        define_function(&mut session, source);
    }
    let range = Request::new("iter-range", "", "0").with_operand("end", "3");
    define_in(&mut session, "it", range);
    session
}

fn applied(operation: &str, source: &str, function: &str) -> Request {
    Request::new(operation, "", source).with_operand("function", function)
}

#[test]
fn iter_map_and_iter_filter_apply_a_bound_function_and_reject_other_operands() {
    let mut session = function_session();
    for (operation, function, shown, all) in [
        (
            "iter-map",
            "square",
            "iterator(map, function=square)",
            "list(0, 1, 4)",
        ),
        (
            "iter-filter",
            "some",
            "iterator(filter, function=some)",
            "list(1, 2)",
        ),
    ] {
        let request = applied(operation, "it", function);
        let (outcome, _) = session_run(&mut session, request.clone(), Limits::new());
        assert!(matches!(answer(&outcome), Answer::Iterator(_)));
        assert_answer_value_display(&outcome, "iterator", shown);
        define_in(&mut session, "applied", request);
        let collect = Request::new("iter-collect", "", "applied");
        let (outcome, _) = session_run(&mut session, collect, Limits::new());
        assert_answer_value_display(&outcome, "list", all);

        for (source, function, kind, index) in [
            ("it", "it", FaultKind::Unsupported, 1),
            ("it", "1", FaultKind::Unsupported, 1),
            ("list(1)", "square", FaultKind::Unsupported, 0),
            // Both operands are read before the kind of one is checked.
            ("list(1)", "missing", FaultKind::UnknownSymbol, 1),
            ("missing", "1", FaultKind::UnknownSymbol, 0),
        ] {
            let request = applied(operation, source, function);
            let (outcome, _) = session_run(&mut session, request, Limits::new());
            assert_fault(error(&outcome), kind, None);
            assert_eq!(frames(error(&outcome)), [(operation, index)]);
        }
        let (outcome, _) = session_run(
            &mut session,
            Request::new(operation, "", "it"),
            Limits::new(),
        );
        assert_fault(error(&outcome), FaultKind::Syntax, None);
    }
    // No text is a function.
    let (outcome, _) = run(&applied("iter-map", "1", "square"), Limits::new());
    assert_fault(error(&outcome), FaultKind::UnknownSymbol, None);
    assert_eq!(frames(error(&outcome)), [("iter-map", 1)]);
}

// The state of a `filter` and the errors of a function come from `iter-collect` and
// `iter-step`. They commit nothing, and the error is about the operand 0.
#[test]
fn an_iteration_ends_in_the_state_or_the_error_of_its_function() {
    let mut session = function_session();
    for operation in ["iter-collect", "iter-step"] {
        define_in(&mut session, "f", applied("iter-filter", "it", "open"));
        let version = session.version();
        let request = Request::new(operation, "", "f").with_context_version(version);
        let outcome = session.define("new", &request, &mut context(wide()));
        assert!(matches!(
            outcome.result(),
            Ok(Settled::State(MathState::Undecided))
        ));
        assert_eq!(session.version(), version);
        let line = line(&outcome);
        assert_eq!(fields(&line)[0], "state", "{line:?}");

        for (kind, function) in [
            (FaultKind::Unsupported, "number"),
            (FaultKind::InvalidBinding, "two"),
        ] {
            define_in(&mut session, "f", applied("iter-filter", "it", function));
            let request = Request::new(operation, "", "f");
            let (outcome, _) = session_run(&mut session, request, Limits::new());
            assert_fault(error(&outcome), kind, None);
            assert_eq!(frames(error(&outcome)), [(operation, 0)]);
        }
    }
    // The first element is there before the second one fails.
    define_in(&mut session, "f", applied("iter-map", "it", "bad"));
    let collect = Request::new("iter-collect", "", "f");
    let (outcome, _) = session_run(&mut session, collect, Limits::new());
    assert_fault(error(&outcome), FaultKind::DivisionByZero, None);
    define_in(&mut session, "s", Request::new("iter-step", "", "f"));
    assert_answer_term_text(&field_of(&mut session, "s", "value"), "-1");
}

// The functions of an iterator run under the assumptions of the session.
#[test]
fn the_functions_of_an_iterator_use_the_assumptions_of_the_session() {
    let mut session = function_session();
    define_function(
        &mut session,
        "fn by_sign(x) := { if s > 0 then { true } else { false } }",
    );
    define_function(
        &mut session,
        "fn signed(x) := { if s > 0 then { x } else { -x } }",
    );
    define_in(&mut session, "f", applied("iter-filter", "it", "by_sign"));
    define_in(&mut session, "m", applied("iter-map", "it", "signed"));
    let given = |session: &mut Session, operation: &str, name: &str| {
        let request = Request::new(operation, "", name);
        session_run(session, request, Limits::new()).0
    };
    for name in ["f", "m"] {
        for operation in ["iter-collect", "iter-step"] {
            let outcome = given(&mut session, operation, name);
            let line = line(&outcome);
            assert_eq!(fields(&line)[4], "Undecided", "{operation} {name}");
        }
    }
    let assume = Request::new("assume", "", "s: positive");
    assert!(session_run(&mut session, assume, wide()).0.result().is_ok());
    for name in ["f", "m"] {
        let outcome = given(&mut session, "iter-collect", name);
        assert_answer_value_display(&outcome, "list", "list(0, 1, 2)");
        let outcome = given(&mut session, "iter-step", name);
        let line = line(&outcome);
        assert!(line.contains("status: \"yield\", value: 0"), "{line}");
    }
}

/// A payload of a kind that a host registers.
#[derive(Clone, Debug)]
struct Widget;

impl AtomPayload for Widget {
    fn atom_storage(&self) -> Storage {
        Storage::new(1, 1)
    }
    fn clone_box(&self) -> Box<dyn AtomPayload> {
        Box::new(Self)
    }
    fn stored_eq(&self, _: &dyn AtomPayload, _: &mut Context) -> kalyx::Result<bool> {
        Ok(true)
    }
    fn value_equal(&self, _: &dyn AtomPayload, _: &mut Context) -> kalyx::Result<kalyx::Truth> {
        Ok(kalyx::Truth::True)
    }
    fn write_display(&self, out: &mut String, _: &mut Context) -> kalyx::Result<()> {
        out.push_str("widget");
        Ok(())
    }
    fn as_any(&self) -> &dyn std::any::Any {
        self
    }
}

// A host can put a value of its own kind into an iterator. A function takes it as it is,
// and a command that would give it alone refuses it.
#[test]
fn a_value_of_an_extension_kind_reaches_a_function() {
    let c = &mut context(wide());
    let kind = KindDescriptor::extension("test-widget", 0x60, false).unwrap();
    let widget = Value::from_atom(kind, Widget, c).unwrap();
    let list = List::from_values(&[widget], c).unwrap();
    let source = IteratorValue::repeat(&Value::from_list(list, c).unwrap(), c).unwrap();
    let mut step = |function: &str| {
        let function = parse_user_function(function, &UserCallTable::new(), c).unwrap();
        let function = UserFunction::new(function, BTreeMap::new(), c).unwrap();
        let function = Value::from_user_function(function, c).unwrap();
        source.map(&function, c).unwrap().step(c)
    };
    for (function, expected) in [
        ("fn same(x) := { x }", "list(widget)"),
        (
            "fn all(x) := { run iter-collect(run iter-list(x)) }",
            "list(widget)",
        ),
    ] {
        let Settled::Value(advance) = step(function).unwrap() else {
            panic!("{function}");
        };
        let IteratorStep::Yield(value) = advance.outcome else {
            panic!("{function}");
        };
        let shown = value.display(&mut context(wide())).unwrap();
        assert_eq!(shown, expected, "{function}");
    }
    for function in [
        "fn first(x) := { run col-elem(x, 0) }",
        "fn next(x) := { let s = run iter-step(run iter-list(x)); run col-field(s, value) }",
    ] {
        let error = step(function).unwrap_err();
        assert_fault(&error, FaultKind::Unsupported, None);
    }
}

// Going through an iterator opens no frame, and a call of its function opens one.
#[test]
fn a_step_with_a_function_opens_the_frame_of_a_call() {
    let mut session = function_session();
    define_in(&mut session, "one", applied("iter-map", "it", "square"));
    define_function(&mut session, "fn outer(x) := { square(x) + 1 }");
    define_in(&mut session, "two", applied("iter-map", "it", "outer"));
    for (name, frames) in [("it", 0), ("one", 1), ("two", 2)] {
        for operation in ["iter-collect", "iter-step"] {
            let request = Request::new(operation, "", name);
            let limits = wide().with_max_frames(frames);
            let (outcome, _) = session_run(&mut session, request.clone(), limits);
            assert!(outcome.result().is_ok(), "{name}: {outcome:?}");
            if let Some(less) = frames.checked_sub(1) {
                let (outcome, _) = session_run(&mut session, request, limits.with_max_frames(less));
                assert_limit(error(&outcome), LimitField::Frames);
            }
        }
    }
}

#[test]
fn iter_zip_pairs_iterators_and_rejects_non_iterators() {
    let mut session = Session::new();
    define_in(&mut session, "it1", Request::new("iter-list", "", "[1, 2]"));
    define_in(
        &mut session,
        "it2",
        Request::new("iter-list", "", "[7, 8, 9]"),
    );
    define_in(&mut session, "xs", Request::new("literal", "", "[1, 2]"));

    define_in(
        &mut session,
        "zipped",
        Request::new("iter-zip", "", "it1").with_operand("right", "it2"),
    );
    let (collected, _) = session_run(
        &mut session,
        Request::new("iter-collect", "", "zipped"),
        Limits::new(),
    );
    assert_answer_value_display(&collected, "list", "list(tuple(1, 7), tuple(2, 8))");

    // Stateless non-iterators fail with Unsupported.
    let (stateless_err, _) = run(
        &Request::new("iter-zip", "", "list(1)").with_operand("right", "list(2)"),
        Limits::new(),
    );
    assert_fault(error(&stateless_err), FaultKind::Unsupported, None);
    assert_eq!(frames(error(&stateless_err)), [("iter-zip", 0)]);

    // Session non-iterators at operand 0 and operand 1 fail at their exact indices.
    for (left, right, op_index) in [("xs", "it2", 0), ("it1", "xs", 1), ("1", "it2", 0)] {
        let (out, _) = session_run(
            &mut session,
            Request::new("iter-zip", "", left).with_operand("right", right),
            Limits::new(),
        );
        let err = error(&out);
        assert_fault(err, FaultKind::Unsupported, None);
        assert_eq!(frames(err), [("iter-zip", op_index)]);
    }
}

#[test]
fn iter_product_handles_zero_many_empty_sources_ignored_input_and_errors() {
    // Zero sources yield the single empty tuple.
    let zero_req = Request::new("iter-product", "", "");
    let (zero_out, _) = run(&zero_req, Limits::new());
    assert!(matches!(answer(&zero_out), Answer::Iterator(_)));
    assert_answer_value_display(&collect_stateless(zero_req), "list", "list(tuple())");

    // Two sources yield four pairs in lexicographic order.
    let two_req = Request::new("iter-product", "", "")
        .with_operand("source", "[0, 1]")
        .with_operand("source", "[2, 3]");
    assert_answer_value_display(
        &collect_stateless(two_req),
        "list",
        "list(tuple(0, 2), tuple(0, 3), tuple(1, 2), tuple(1, 3))",
    );

    // Any empty source yields an empty iterator.
    let empty_src_req = Request::new("iter-product", "", "")
        .with_operand("source", "[0, 1]")
        .with_operand("source", "[]")
        .with_operand("source", "[2]");
    assert_answer_value_display(&collect_stateless(empty_src_req), "list", "list()");

    // Library execute with non-empty positional input and zero sources ignores
    // `input` and yields `list(tuple())`.
    let ignored_input_req = Request::new("iter-product", "", "[1, 2]");
    assert_answer_value_display(
        &collect_stateless(ignored_input_req),
        "list",
        "list(tuple())",
    );

    // Non-list source fails with Unsupported at its operand index.
    let (bad_first, _) = run(
        &Request::new("iter-product", "", "").with_operand("source", "tuple(1)"),
        Limits::new(),
    );
    assert_fault(error(&bad_first), FaultKind::Unsupported, None);
    assert_eq!(frames(error(&bad_first)), [("iter-product", 1)]);

    let (bad_second, _) = run(
        &Request::new("iter-product", "", "")
            .with_operand("source", "[1]")
            .with_operand("source", "\"a\""),
        Limits::new(),
    );
    assert_fault(error(&bad_second), FaultKind::Unsupported, None);
    assert_eq!(frames(error(&bad_second)), [("iter-product", 2)]);

    // With a non-empty operand table, `max_input_bytes` counts the ignored
    // `input` alongside every `source` entry.
    let oversized_input = "a".repeat(200);
    let src_text = "[1, 2]";
    let exact_bytes = (oversized_input.len() + src_text.len()) as u64;
    let counted_req =
        Request::new("iter-product", "", &oversized_input).with_operand("source", src_text);

    let (ok_bytes, _) = run(
        &counted_req,
        Limits::new().with_max_input_bytes(exact_bytes),
    );
    assert!(matches!(answer(&ok_bytes), Answer::Iterator(_)));

    let (fail_bytes, _) = run(
        &counted_req,
        Limits::new().with_max_input_bytes(exact_bytes - 1),
    );
    let err = error(&fail_bytes);
    assert_limit(err, LimitField::InputBytes);
    assert_eq!(err.span(), None);
    assert!(err.frames().is_empty());
}

#[test]
fn iter_permutations_handles_small_zero_and_huge_counts_and_errors() {
    let req = Request::new("iter-permutations", "", "list(1, 2, 3)").with_operand("count", "2");
    assert_answer_value_display(
        &collect_stateless(req),
        "list",
        "list(tuple(1, 2), tuple(1, 3), tuple(2, 1), tuple(2, 3), tuple(3, 1), tuple(3, 2))",
    );

    let zero_count =
        Request::new("iter-permutations", "", "list(1, 2, 3)").with_operand("count", "0");
    assert_answer_value_display(&collect_stateless(zero_count), "list", "list(tuple())");

    for huge in [TWO_TO_64, TWO_TO_100] {
        let huge_req =
            Request::new("iter-permutations", "", "list(1, 2, 3)").with_operand("count", huge);
        let (out, _) = run(&huge_req, Limits::new());
        let Answer::Iterator(val) = answer(&out) else {
            panic!("expected Answer::Iterator");
        };
        assert_eq!(
            val.as_iterator().unwrap().forecast(),
            &IteratorForecast::Exact(Integer::from(0_u64))
        );
        assert_answer_value_display(&collect_stateless(huge_req), "list", "list()");
    }

    for (input, count, op_index) in [
        ("list(1)", "-1", 1),
        ("list(1)", "1/2", 1),
        ("tuple(1)", "1", 0),
    ] {
        let (out, _) = run(
            &Request::new("iter-permutations", "", input).with_operand("count", count),
            Limits::new(),
        );
        let err = error(&out);
        assert_fault(err, FaultKind::Unsupported, None);
        assert_eq!(frames(err), [("iter-permutations", op_index)]);
    }
}

#[test]
fn iter_combinations_handles_small_zero_and_huge_counts_and_errors() {
    let req = Request::new("iter-combinations", "", "list(1, 2, 3)").with_operand("count", "2");
    assert_answer_value_display(
        &collect_stateless(req),
        "list",
        "list(tuple(1, 2), tuple(1, 3), tuple(2, 3))",
    );

    let zero_count =
        Request::new("iter-combinations", "", "list(1, 2, 3)").with_operand("count", "0");
    assert_answer_value_display(&collect_stateless(zero_count), "list", "list(tuple())");

    for huge in [TWO_TO_64, TWO_TO_100] {
        let huge_req =
            Request::new("iter-combinations", "", "list(1, 2, 3)").with_operand("count", huge);
        let (out, _) = run(&huge_req, Limits::new());
        let Answer::Iterator(val) = answer(&out) else {
            panic!("expected Answer::Iterator");
        };
        assert_eq!(
            val.as_iterator().unwrap().forecast(),
            &IteratorForecast::Exact(Integer::from(0_u64))
        );
        assert_answer_value_display(&collect_stateless(huge_req), "list", "list()");
    }

    for (input, count, op_index) in [
        ("list(1)", "-1", 1),
        ("list(1)", "\"1\"", 1),
        ("tuple(1)", "1", 0),
    ] {
        let (out, _) = run(
            &Request::new("iter-combinations", "", input).with_operand("count", count),
            Limits::new(),
        );
        let err = error(&out);
        assert_fault(err, FaultKind::Unsupported, None);
        assert_eq!(frames(err), [("iter-combinations", op_index)]);
    }
}

#[test]
fn iter_collect_materializes_finite_and_rejects_non_iterators_and_infinite_iterators() {
    let mut session = Session::new();
    define_in(
        &mut session,
        "fin",
        Request::new("iter-range", "", "0")
            .with_operand("end", "5")
            .with_operand("step", "2"),
    );
    let (collected, _) = session_run(
        &mut session,
        Request::new("iter-collect", "", "fin"),
        Limits::new(),
    );
    assert!(matches!(answer(&collected), Answer::List(_)));
    assert_answer_value_display(&collected, "list", "list(0, 2, 4)");

    // Non-iterator input fails with Unsupported.
    let (stateless_err, _) = run(&Request::new("iter-collect", "", "list(1)"), Limits::new());
    assert_fault(error(&stateless_err), FaultKind::Unsupported, None);
    assert_eq!(frames(error(&stateless_err)), [("iter-collect", 0)]);

    // Infinite iterators fail preflight with ResourceLimit(Nodes) and charge
    // zero work beyond reading the operand.
    define_in(&mut session, "cnt", Request::new("iter-counter", "", "0"));
    define_in(&mut session, "rep", Request::new("iter-repeat", "", "1"));
    for name in ["cnt", "rep"] {
        let (lit_out, lit_ctx) = session_run(
            &mut session,
            Request::new("literal", "", name),
            Limits::new(),
        );
        assert!(matches!(answer(&lit_out), Answer::Iterator(_)));

        let (collect_out, collect_ctx) = session_run(
            &mut session,
            Request::new("iter-collect", "", name),
            Limits::new(),
        );
        assert_limit(error(&collect_out), LimitField::Nodes);
        assert_eq!(frames(error(&collect_out)), [("iter-collect", 0)]);
        assert_eq!(
            collect_ctx.work_used(),
            lit_ctx.work_used(),
            "infinite preflight for {name} must add zero work charge"
        );
    }
}

#[test]
fn iter_step_produces_yield_skip_done_records_and_keeps_snapshots_immutable() {
    let mut session = Session::new();

    // Range 0..1: yield 0, then done.
    define_in(
        &mut session,
        "r",
        Request::new("iter-range", "", "0").with_operand("end", "1"),
    );
    define_in(&mut session, "r_s1", Request::new("iter-step", "", "r"));
    assert_answer_value_display(
        &field_of(&mut session, "r_s1", "status"),
        "text",
        "\"yield\"",
    );
    assert_answer_term_text(&field_of(&mut session, "r_s1", "value"), "0");
    let next_out = field_of(&mut session, "r_s1", "next");
    assert!(matches!(answer(&next_out), Answer::Iterator(_)));

    // Stepping `r` again yields the same 0 because bound iterators are immutable.
    define_in(&mut session, "r_again", Request::new("iter-step", "", "r"));
    assert_answer_value_display(
        &field_of(&mut session, "r_again", "status"),
        "text",
        "\"yield\"",
    );
    assert_answer_term_text(&field_of(&mut session, "r_again", "value"), "0");

    // Advance to the next snapshot -> done without a `value` field.
    define_in(
        &mut session,
        "r_next",
        Request::new("col-field", "", "r_s1").with_operand("field", "next"),
    );
    define_in(
        &mut session,
        "r_s2",
        Request::new("iter-step", "", "r_next"),
    );
    assert_answer_value_display(
        &field_of(&mut session, "r_s2", "status"),
        "text",
        "\"done\"",
    );
    assert!(matches!(
        answer(&field_of(&mut session, "r_s2", "next")),
        Answer::Iterator(_)
    ));
    let missing_value = field_of(&mut session, "r_s2", "value");
    assert_fault(error(&missing_value), FaultKind::Unsupported, None);

    // Zip of single-element lists: skip -> yield tuple(10, 20) -> done.
    define_in(&mut session, "l1", Request::new("iter-list", "", "[10]"));
    define_in(&mut session, "l2", Request::new("iter-list", "", "[20]"));
    define_in(
        &mut session,
        "z",
        Request::new("iter-zip", "", "l1").with_operand("right", "l2"),
    );

    define_in(&mut session, "z_s1", Request::new("iter-step", "", "z"));
    assert_answer_value_display(
        &field_of(&mut session, "z_s1", "status"),
        "text",
        "\"skip\"",
    );
    assert_fault(
        error(&field_of(&mut session, "z_s1", "value")),
        FaultKind::Unsupported,
        None,
    );
    define_in(
        &mut session,
        "z_n1",
        Request::new("col-field", "", "z_s1").with_operand("field", "next"),
    );
    let (z_n1_lit, _) = session_run(
        &mut session,
        Request::new("literal", "", "z_n1"),
        Limits::new(),
    );
    assert_answer_value_display(&z_n1_lit, "iterator", "iterator(zip, pending=term)");

    define_in(&mut session, "z_s2", Request::new("iter-step", "", "z_n1"));
    assert_answer_value_display(
        &field_of(&mut session, "z_s2", "status"),
        "text",
        "\"yield\"",
    );
    assert_answer_value_display(
        &field_of(&mut session, "z_s2", "value"),
        "tuple",
        "tuple(10, 20)",
    );

    define_in(
        &mut session,
        "z_n2",
        Request::new("col-field", "", "z_s2").with_operand("field", "next"),
    );
    define_in(&mut session, "z_s3", Request::new("iter-step", "", "z_n2"));
    assert_answer_value_display(
        &field_of(&mut session, "z_s3", "status"),
        "text",
        "\"done\"",
    );
    assert_fault(
        error(&field_of(&mut session, "z_s3", "value")),
        FaultKind::Unsupported,
        None,
    );

    // Original `z` snapshot still starts with `skip`.
    define_in(&mut session, "z_again", Request::new("iter-step", "", "z"));
    assert_answer_value_display(
        &field_of(&mut session, "z_again", "status"),
        "text",
        "\"skip\"",
    );

    // Negatives: non-iterators fail with Unsupported.
    for bad in ["1", "list(1)"] {
        let (out, _) = run(&Request::new("iter-step", "", bad), Limits::new());
        let err = error(&out);
        assert_fault(err, FaultKind::Unsupported, None);
        assert_eq!(frames(err), [("iter-step", 0)]);
    }
}

// ---------------------------------------------------------------------------
// 2. Pre-cancelled and expired-deadline empty-table iter-product

#[test]
fn empty_table_iter_product_stops_at_first_charge_on_cancellation_and_deadline() {
    let requests = [
        Request::new("iter-product", "", ""),
        Request::new("iter-product", "1x", "@"),
    ];
    let limit_sets = [
        Limits::new(),
        Limits::new().with_max_depth(0).with_max_input_bytes(0),
    ];

    for req in &requests {
        for &limits in &limit_sets {
            // Pre-cancelled context stops at the first charge point.
            let flag = CancelFlag::new();
            flag.cancel();
            let mut ctx = Context::new(limits, flag);
            let outcome = execute(req, &mut ctx);
            let err = error(&outcome);
            assert_eq!(err.kind(), ErrorKind::Cancelled);
            assert_eq!(frames(err), [("iter-product", 0)]);
            assert_eq!(ctx.work_used(), 0);
            assert_eq!(ctx.retained(), Storage::ZERO);
            assert_eq!(
                serialize(&outcome, &mut ctx).unwrap_err().kind(),
                ErrorKind::Cancelled
            );
            assert_eq!(ctx.output_used(), 0);
            assert_eq!(ctx.retained(), Storage::ZERO);

            // Already-expired deadline stops at the first charge point.
            let probe = CountingProbe::never();
            let mut ctx = observed(limits, FakeClock::at(10), &probe).with_deadline(10);
            let outcome = execute(req, &mut ctx);
            let err = error(&outcome);
            assert_eq!(err.kind(), ErrorKind::DeadlineExceeded);
            assert_eq!(frames(err), [("iter-product", 0)]);
            assert_eq!(ctx.work_used(), 0);
            assert_eq!(ctx.retained(), Storage::ZERO);
            assert_eq!(
                serialize(&outcome, &mut ctx).unwrap_err().kind(),
                ErrorKind::DeadlineExceeded
            );
            assert_eq!(ctx.output_used(), 0);
            assert_eq!(ctx.retained(), Storage::ZERO);
        }
    }
}

// ---------------------------------------------------------------------------
// 3. Bare unbound symbol rejection in operand-reading order

#[test]
fn strict_iterator_commands_reject_unbound_bare_symbols_in_reading_order() {
    let mut populated = Session::new();
    define_in(&mut populated, "zero", Request::new("eval", "", "0"));
    define_in(&mut populated, "five", Request::new("eval", "", "5"));
    define_in(&mut populated, "two", Request::new("eval", "", "2"));
    define_in(
        &mut populated,
        "nums",
        Request::new("literal", "", "[1, 2, 3]"),
    );
    define_in(&mut populated, "it1", Request::new("iter-list", "", "nums"));
    define_in(
        &mut populated,
        "it2",
        Request::new("iter-range", "", "zero")
            .with_operand("end", "five")
            .with_operand("step", "two"),
    );

    // By-name invocation succeeds for the iterator commands without a function.
    for req in [
        Request::new("iter-range", "", "zero")
            .with_operand("end", "five")
            .with_operand("step", "two"),
        Request::new("iter-counter", "", "zero").with_operand("step", "two"),
        Request::new("iter-repeat", "", "nums"),
        Request::new("iter-list", "", "nums"),
        Request::new("iter-zip", "", "it1").with_operand("right", "it2"),
        Request::new("iter-product", "", "")
            .with_operand("source", "nums")
            .with_operand("source", "nums"),
        Request::new("iter-permutations", "", "nums").with_operand("count", "two"),
        Request::new("iter-combinations", "", "nums").with_operand("count", "two"),
        Request::new("iter-collect", "", "it2"),
        Request::new("iter-step", "", "it2"),
    ] {
        let op = req.operation.clone();
        let (out, _) = session_run(&mut populated, req, Limits::new());
        assert!(
            out.result().is_ok(),
            "{op} by name failed: {:?}",
            out.result()
        );
    }

    // All nine strict iterator commands reject unbound bare symbols immediately
    // while reading operands, even when a later operand has a syntax error.
    let mut empty_session = Session::new();
    let unbound_cases: [(&str, Request, u64); 15] = [
        (
            "iter-range",
            Request::new("iter-range", "", "missing").with_operand("end", "1 +"),
            0,
        ),
        (
            "iter-range",
            Request::new("iter-range", "", "0")
                .with_operand("end", "missing")
                .with_operand("step", "1 +"),
            1,
        ),
        (
            "iter-range",
            Request::new("iter-range", "", "0")
                .with_operand("end", "5")
                .with_operand("step", "missing"),
            2,
        ),
        (
            "iter-counter",
            Request::new("iter-counter", "", "missing").with_operand("step", "1 +"),
            0,
        ),
        (
            "iter-counter",
            Request::new("iter-counter", "", "0").with_operand("step", "missing"),
            1,
        ),
        ("iter-list", Request::new("iter-list", "", "missing"), 0),
        (
            "iter-zip",
            Request::new("iter-zip", "", "missing").with_operand("right", "1 +"),
            0,
        ),
        (
            "iter-zip",
            Request::new("iter-zip", "", "1").with_operand("right", "missing"),
            1,
        ),
        (
            "iter-product",
            Request::new("iter-product", "", "")
                .with_operand("source", "missing")
                .with_operand("source", "1 +"),
            1,
        ),
        (
            "iter-product",
            Request::new("iter-product", "", "")
                .with_operand("source", "[1]")
                .with_operand("source", "missing"),
            2,
        ),
        (
            "iter-permutations",
            Request::new("iter-permutations", "", "missing").with_operand("count", "1 +"),
            0,
        ),
        (
            "iter-permutations",
            Request::new("iter-permutations", "", "[1]").with_operand("count", "missing"),
            1,
        ),
        (
            "iter-combinations",
            Request::new("iter-combinations", "", "missing").with_operand("count", "1 +"),
            0,
        ),
        (
            "iter-combinations",
            Request::new("iter-combinations", "", "[1]").with_operand("count", "missing"),
            1,
        ),
        (
            "iter-collect",
            Request::new("iter-collect", "", "absent"),
            0,
        ),
    ];
    for (op, req, op_index) in unbound_cases {
        let (stateless_out, _) = run(&req, Limits::new());
        let err = error(&stateless_out);
        assert_fault(err, FaultKind::UnknownSymbol, None);
        assert_eq!(frames(err), [(op, op_index)]);

        let (empty_out, _) = session_run(&mut empty_session, req.clone(), Limits::new());
        let err = error(&empty_out);
        assert_fault(err, FaultKind::UnknownSymbol, None);
        assert_eq!(frames(err), [(op, op_index)]);

        let (pop_out, _) = session_run(&mut populated, req, Limits::new());
        let err = error(&pop_out);
        assert_fault(err, FaultKind::UnknownSymbol, None);
        assert_eq!(frames(err), [(op, op_index)]);
    }

    // `iter-step absent` rejects unbound bare symbol in stateless and session modes.
    let step_req = Request::new("iter-step", "", "absent");
    for outcome in [
        run(&step_req, Limits::new()).0,
        session_run(&mut empty_session, step_req.clone(), Limits::new()).0,
        session_run(&mut populated, step_req, Limits::new()).0,
    ] {
        let err = error(&outcome);
        assert_fault(err, FaultKind::UnknownSymbol, None);
        assert_eq!(frames(err), [("iter-step", 0)]);
    }

    // `iter-zip` with bound left iterator and unbound right symbol fails at operand 1.
    let (zip_right_unbound, _) = session_run(
        &mut populated,
        Request::new("iter-zip", "", "it1").with_operand("right", "missing"),
        Limits::new(),
    );
    assert_fault(error(&zip_right_unbound), FaultKind::UnknownSymbol, None);
    assert_eq!(frames(error(&zip_right_unbound)), [("iter-zip", 1)]);

    // Contrast: `iter-repeat missing` succeeds in stateless and session modes.
    let repeat_req = Request::new("iter-repeat", "", "missing");
    for outcome in [
        run(&repeat_req, Limits::new()).0,
        session_run(&mut empty_session, repeat_req.clone(), Limits::new()).0,
        session_run(&mut populated, repeat_req, Limits::new()).0,
    ] {
        assert!(matches!(answer(&outcome), Answer::Iterator(_)));
    }
}

// Step 7 reads every operand before step 8 checks a kind, and step 8 checks
// the operands in the order that the value contract states.
#[test]
fn every_operand_is_read_before_kinds_are_checked_in_order() {
    let request = |op: &str, input: &str, operands: &[(&str, &str)]| {
        operands
            .iter()
            .fold(Request::new(op, "", input), |req, (role, text)| {
                req.with_operand(role, text)
            })
    };
    let cases = [
        (
            request("iter-range", "1/2", &[("end", "1 +")]),
            FaultKind::Syntax,
            1,
        ),
        (
            request("iter-range", "1/2", &[("end", "1"), ("step", "1 +")]),
            FaultKind::Syntax,
            2,
        ),
        (
            request("iter-range", "0", &[("end", "\"a\""), ("step", "1 +")]),
            FaultKind::Syntax,
            2,
        ),
        (
            request("iter-counter", "\"a\"", &[("step", "1 +")]),
            FaultKind::Syntax,
            1,
        ),
        (
            request("iter-permutations", "tuple(1)", &[("count", "1 +")]),
            FaultKind::Syntax,
            1,
        ),
        (
            request("iter-combinations", "tuple(1)", &[("count", "1 +")]),
            FaultKind::Syntax,
            1,
        ),
        (
            request("iter-range", "1/2", &[("end", "\"a\""), ("step", "0")]),
            FaultKind::Unsupported,
            0,
        ),
        (
            request("iter-range", "0", &[("end", "\"a\""), ("step", "0")]),
            FaultKind::Unsupported,
            1,
        ),
        (
            request("iter-counter", "\"a\"", &[("step", "0")]),
            FaultKind::Unsupported,
            0,
        ),
        (
            request("iter-permutations", "tuple(1)", &[("count", "-1")]),
            FaultKind::Unsupported,
            0,
        ),
        (
            request("iter-combinations", "tuple(1)", &[("count", "-1")]),
            FaultKind::Unsupported,
            0,
        ),
        (
            request(
                "iter-product",
                "",
                &[("source", "1"), ("source", "[1]"), ("source", "\"a\"")],
            ),
            FaultKind::Unsupported,
            1,
        ),
    ];
    for (req, kind, index) in cases {
        let (out, _) = run(&req, Limits::new());
        let err = error(&out);
        assert_eq!(err.kind(), ErrorKind::Fault(kind), "{req:?}");
        assert_eq!(frames(err), [(req.operation.as_str(), index)], "{req:?}");
    }
}

// The conversion of an integer operand charges its storage bytes and one unit
// at the index of that operand, and that of a count one unit, before any copy.
// The unit of the table entry (step 3) carries the same frame and no span.
#[test]
fn operand_conversions_are_charged_at_their_own_operand() {
    let failures = |req: &Request, index: u64| {
        let (full, ctx) = run(req, wide());
        assert!(full.result().is_ok());
        (0..ctx.work_used())
            .filter(|&work| {
                let (out, _) = run(req, wide().with_max_work(work));
                let err = error(&out);
                assert_limit(err, LimitField::Work);
                err.span().is_none() && frames(err) == [(req.operation.as_str(), index)]
            })
            .count()
    };
    let range = Request::new("iter-range", "", "0")
        .with_operand("end", TWO_TO_100)
        .with_operand("step", "3");
    assert_eq!(failures(&range, 1), 1 + 101 + 4 + 1);
    assert_eq!(failures(&range, 2), 1 + 2 + 4 + 1);
    for op in ["iter-permutations", "iter-combinations"] {
        let req = Request::new(op, "", "[1, 2, 3]").with_operand("count", "2");
        assert_eq!(failures(&req, 1), 1 + 1, "{op}");
    }
}

// ---------------------------------------------------------------------------
// 4. iter-product full revalidation before kind checks and empty-copy skip

#[test]
fn product_revalidates_all_inputs_before_kind_checks_and_skips_empty_copies() {
    // Operand 1 has wrong kind (`1`), operand 2 has a syntax error (`list(`).
    // All sources must be read before any kind check, so Syntax at operand 2
    // is reported instead of Unsupported at operand 1.
    let bad_req = Request::new("iter-product", "", "")
        .with_operand("source", "1")
        .with_operand("source", "list(");
    let (bad_out, _) = run(&bad_req, Limits::new());
    let err = error(&bad_out);
    assert_fault(err, FaultKind::Syntax, Span::new(5, 5));
    assert_eq!(frames(err), [("iter-product", 2)]);

    // Forty empty-list sources succeed under a 100-byte storage cap because
    // operand reading restores its mark and `IteratorValue::product` returns
    // the empty iterator without retaining all forty lists.
    let mut forty = Request::new("iter-product", "", "");
    for _ in 0..40 {
        forty = forty.with_operand("source", "list()");
    }
    let (out, _) = run(&forty, Limits::new().with_max_storage_bytes(100));
    let Answer::Iterator(val) = answer(&out) else {
        panic!("expected Answer::Iterator, got {:?}", answer(&out));
    };
    assert_eq!(
        val.as_iterator().unwrap().forecast(),
        &IteratorForecast::Exact(Integer::from(0_u64))
    );
}

// ---------------------------------------------------------------------------
// 5. Display determinism and output byte bounds for Answer::Iterator

#[test]
fn iterator_answers_serialize_deterministically_within_output_bounds() {
    let mut session = Session::new();
    define_in(
        &mut session,
        "z_left",
        Request::new("iter-list", "", "[1, 2]"),
    );
    define_in(
        &mut session,
        "z_right",
        Request::new("iter-list", "", "[3, 4]"),
    );

    define_function(&mut session, "fn square(x) := { x^2 }");

    // Covers all ten constructors of an iterator: range, count, repeat, list, map,
    // filter, zip, and enumeration (product, permutation, combination).
    let cases: [(&str, Request, bool, &str); 10] = [
        (
            "map",
            applied("iter-map", "z_left", "square"),
            true,
            "iterator(map, function=square)",
        ),
        (
            "filter",
            applied("iter-filter", "z_left", "square"),
            true,
            "iterator(filter, function=square)",
        ),
        (
            "range",
            Request::new("iter-range", "", "0")
                .with_operand("end", "7")
                .with_operand("step", "3"),
            false,
            "iterator(range, next=0, end=7, step=3)",
        ),
        (
            "count",
            Request::new("iter-counter", "", "-2").with_operand("step", "3"),
            false,
            "iterator(count, next=-2, step=3)",
        ),
        (
            "repeat",
            Request::new("iter-repeat", "", "list(1, 2)"),
            false,
            "iterator(repeat, value=list)",
        ),
        (
            "list",
            Request::new("iter-list", "", "[1, 2, 3]"),
            false,
            "iterator(list, position=0, length=3)",
        ),
        (
            "zip",
            Request::new("iter-zip", "", "z_left").with_operand("right", "z_right"),
            true,
            "iterator(zip, pending=none)",
        ),
        (
            "enum_product",
            Request::new("iter-product", "", "")
                .with_operand("source", "[0, 1]")
                .with_operand("source", "[2, 3]"),
            false,
            "iterator(enumeration, kind=product, lengths=[2, 2], positions=[0, 0], done=false)",
        ),
        (
            "enum_permutation",
            Request::new("iter-permutations", "", "[1, 2, 3]").with_operand("count", "2"),
            false,
            "iterator(enumeration, kind=permutation, lengths=[3], positions=[0, 1], done=false)",
        ),
        (
            "enum_combination",
            Request::new("iter-combinations", "", "[1, 2, 3]").with_operand("count", "2"),
            false,
            "iterator(enumeration, kind=combination, lengths=[3], positions=[0, 1], done=false)",
        ),
    ];

    let check_bounds = |label: &str, outcome: &Outcome, expected_bytes: &[u8]| {
        let exact = expected_bytes.len() as u64;

        let mut ok_ctx = context(Limits::new().with_max_output_bytes(exact));
        let ok_bytes = serialize(outcome, &mut ok_ctx).expect("exact output bytes must pass");
        assert_eq!(ok_bytes, expected_bytes, "{label} exact bytes");
        assert_eq!(ok_ctx.output_used(), exact, "{label} exact output_used");
        assert_eq!(ok_ctx.retained(), Storage::ZERO);

        let mut fail_ctx = context(Limits::new().with_max_output_bytes(exact - 1));
        let err = serialize(outcome, &mut fail_ctx).expect_err("exact - 1 must fail");
        assert_limit(&err, LimitField::OutputBytes);
        assert_eq!(fail_ctx.retained(), Storage::ZERO);

        let mut zero_ctx = context(Limits::new().with_max_output_bytes(0));
        let err_zero = serialize(outcome, &mut zero_ctx).expect_err("0 max_output_bytes must fail");
        assert_limit(&err_zero, LimitField::OutputBytes);
        assert_eq!(zero_ctx.output_used(), 0);
        assert_eq!(zero_ctx.retained(), Storage::ZERO);
    };

    for (label, req, use_session, expected_display) in cases {
        let (out_a, out_b) = if use_session {
            (
                session_run(&mut session, req.clone(), Limits::new()).0,
                session_run(&mut session, req.clone(), Limits::new()).0,
            )
        } else {
            (run(&req, Limits::new()).0, run(&req, Limits::new()).0)
        };
        assert_answer_value_display(&out_a, "iterator", expected_display);
        let bytes_a = line(&out_a).into_bytes();
        let bytes_b = line(&out_b).into_bytes();
        assert_eq!(bytes_a, bytes_b, "{label} deterministic bytes");
        check_bounds(label, &out_a, &bytes_a);

        // Also check committed `session-set` line bounds.
        let mut set_req = Request::new("session-set", "", &req.input)
            .with_operand("name", label)
            .with_operand("operation", &req.operation);
        set_req.operands.extend_from_slice(&req.operands);
        let (committed, _) = session_run(&mut session, set_req, Limits::new());
        let committed_line = line(&committed);
        let cols = fields(&committed_line);
        assert_eq!(cols[0], "committed", "{label}");
        assert_eq!(cols[5], "iterator", "{label}");
        assert_eq!(cols[6], expected_display, "{label}");
        check_bounds(
            &format!("{label}_committed"),
            &committed,
            committed_line.as_bytes(),
        );
    }
}

// ---------------------------------------------------------------------------
// 6. Value-model registry and checked storage for Iterator

#[test]
fn iterator_values_use_checked_construction_and_value_model_registry() {
    let mut session = Session::new();
    define_in(&mut session, "a", Request::new("iter-list", "", "[1, 2]"));
    define_in(&mut session, "b", Request::new("iter-list", "", "[3, 4]"));

    let producers: [(&str, Request, bool); 8] = [
        (
            "range",
            Request::new("iter-range", "", "0").with_operand("end", "5"),
            false,
        ),
        ("counter", Request::new("iter-counter", "", "1"), false),
        ("repeat", Request::new("iter-repeat", "", "true"), false),
        ("list", Request::new("iter-list", "", "[1, 2]"), false),
        (
            "zip",
            Request::new("iter-zip", "", "a").with_operand("right", "b"),
            true,
        ),
        (
            "product",
            Request::new("iter-product", "", "")
                .with_operand("source", "[1]")
                .with_operand("source", "[2]"),
            false,
        ),
        (
            "permutations",
            Request::new("iter-permutations", "", "[1, 2]").with_operand("count", "1"),
            false,
        ),
        (
            "combinations",
            Request::new("iter-combinations", "", "[1, 2]").with_operand("count", "1"),
            false,
        ),
    ];

    let mut check_ctx = context(wide());
    for (label, req, use_session) in producers {
        let outcome = if use_session {
            session_run(&mut session, req.clone(), Limits::new()).0
        } else {
            run(&req, Limits::new()).0
        };
        let Answer::Iterator(val) = answer(&outcome) else {
            panic!("{label}: expected Answer::Iterator");
        };
        assert_eq!(val.descriptor(), KIND_ITERATOR, "{label}");
        assert_eq!(find_kind("iterator"), Some(val.descriptor()), "{label}");
        assert_eq!(val.kind_id(), KIND_ITERATOR.id(), "{label}");
        assert_eq!(val.kind_tag(), KIND_ITERATOR.tag(), "{label}");
        assert_eq!(
            val.storage(),
            val.as_iterator().expect("iterator payload").storage(),
            "{label}"
        );

        // Round-trip through session storage preserves descriptor and storage.
        let binding = format!("it_{label}");
        define_in(&mut session, &binding, req);
        let stored = session
            .get(&binding, session.version(), &mut check_ctx)
            .unwrap()
            .unwrap();
        assert_eq!(stored.descriptor(), KIND_ITERATOR, "{label} stored");
        assert_eq!(stored.kind_id(), KIND_ITERATOR.id(), "{label} stored");
        assert_eq!(stored.kind_tag(), KIND_ITERATOR.tag(), "{label} stored");
        assert_eq!(stored.storage(), val.storage(), "{label} stored");
        assert!(stored.stored_eq(val, &mut check_ctx).unwrap());
    }

    // Extension registration rejects the built-in `iterator` name and tag.
    let name_err = KindDescriptor::extension("iterator", 0x60, false)
        .expect_err("built-in iterator name must be rejected");
    assert_eq!(name_err.kind(), ErrorKind::Fault(FaultKind::InvalidBinding));

    let tag_err = KindDescriptor::extension("custom-iter-ext", KIND_ITERATOR.tag(), false)
        .expect_err("built-in iterator tag must be rejected");
    assert_eq!(tag_err.kind(), ErrorKind::Fault(FaultKind::InvalidEncoding));
}

// ---------------------------------------------------------------------------
// 7. Resource-boundary, cancellation, rollback, deep nesting, and deadline

#[test]
fn iterator_commands_observe_limits_and_cancellation_at_every_charge_point() {
    let stateless_cases: [(&str, Request); 7] = [
        (
            "iter-range",
            Request::new("iter-range", "", "0")
                .with_operand("end", "7")
                .with_operand("step", "3"),
        ),
        (
            "iter-counter",
            Request::new("iter-counter", "", "-2").with_operand("step", "3"),
        ),
        (
            "iter-repeat",
            Request::new("iter-repeat", "", "tuple(1, \"a\")"),
        ),
        ("iter-list", Request::new("iter-list", "", "list(1, 2, 3)")),
        (
            "iter-product",
            Request::new("iter-product", "", "")
                .with_operand("source", "list(0, 1)")
                .with_operand("source", "list(2, 3)"),
        ),
        (
            "iter-permutations",
            Request::new("iter-permutations", "", "list(1, 2, 3)").with_operand("count", "2"),
        ),
        (
            "iter-combinations",
            Request::new("iter-combinations", "", "list(1, 2, 3)").with_operand("count", "2"),
        ),
    ];

    for (label, req) in stateless_cases {
        let probe = CountingProbe::never();
        let mut measure_ctx = observed(wide(), FakeClock::at(0), &probe);
        let full = execute(&req, &mut measure_ctx);
        assert!(full.result().is_ok(), "{label}: {:?}", full.result());
        assert_eq!(measure_ctx.retained(), Storage::ZERO);
        let exact_work = measure_ctx.work_used();
        let total_polls = probe.polls();
        assert!(exact_work > 0, "{label} should charge work");
        assert!(total_polls > 0, "{label} should poll cancellation");

        // Exact and exact - 1 max_work.
        let (ok_work, _) = run(&req, wide().with_max_work(exact_work));
        assert!(ok_work.result().is_ok(), "{label} exact work");
        let (fail_work, mut fail_work_ctx) = run(&req, wide().with_max_work(exact_work - 1));
        assert_limit(error(&fail_work), LimitField::Work);
        assert_eq!(fail_work_ctx.retained(), Storage::ZERO);
        assert!(serialize(&fail_work, &mut fail_work_ctx).is_err());

        // Exact and exact - 1 max_nodes.
        let exact_nodes = find_min_limit(|limit| run(&req, wide().with_max_nodes(limit)).0);
        assert!(exact_nodes > 0, "{label} nodes");
        let (ok_nodes, _) = run(&req, wide().with_max_nodes(exact_nodes));
        assert!(ok_nodes.result().is_ok(), "{label} exact nodes");
        let (fail_nodes, fail_nodes_ctx) = run(&req, wide().with_max_nodes(exact_nodes - 1));
        assert_limit(error(&fail_nodes), LimitField::Nodes);
        assert_eq!(fail_nodes_ctx.retained(), Storage::ZERO);

        // Exact and exact - 1 max_storage_bytes.
        let exact_bytes = find_min_limit(|limit| run(&req, wide().with_max_storage_bytes(limit)).0);
        assert!(exact_bytes > 0, "{label} bytes");
        let (ok_bytes, _) = run(&req, wide().with_max_storage_bytes(exact_bytes));
        assert!(ok_bytes.result().is_ok(), "{label} exact bytes");
        let (fail_bytes, fail_bytes_ctx) =
            run(&req, wide().with_max_storage_bytes(exact_bytes - 1));
        assert_limit(error(&fail_bytes), LimitField::StorageBytes);
        assert_eq!(fail_bytes_ctx.retained(), Storage::ZERO);

        // Cancellation at every charge point 1..=total_polls.
        for point in 1..=total_polls {
            let cancel_probe = CountingProbe::after(point - 1);
            let mut ctx = observed(wide(), FakeClock::at(0), &cancel_probe);
            let outcome = execute(&req, &mut ctx);
            assert_eq!(
                error(&outcome).kind(),
                ErrorKind::Cancelled,
                "{label} cancel point {point}/{total_polls}"
            );
            assert_eq!(ctx.retained(), Storage::ZERO);
            assert_eq!(
                serialize(&outcome, &mut ctx).unwrap_err().kind(),
                ErrorKind::Cancelled
            );
            assert_eq!(ctx.output_used(), 0);
        }
        let pass_probe = CountingProbe::after(total_polls);
        let mut ctx = observed(wide(), FakeClock::at(0), &pass_probe);
        assert!(execute(&req, &mut ctx).result().is_ok());
    }

    // Session cases: iter-zip, iter-map, iter-filter, and iter-collect and iter-step
    // without and with a function.
    let mut zip_session = Session::new();
    define_in(
        &mut zip_session,
        "it1",
        Request::new("iter-range", "", "0").with_operand("end", "3"),
    );
    define_in(
        &mut zip_session,
        "it2",
        Request::new("iter-list", "", "list(10, 20)"),
    );

    let mut collect_session = Session::new();
    define_in(
        &mut collect_session,
        "it1",
        Request::new("iter-range", "", "0")
            .with_operand("end", "5")
            .with_operand("step", "2"),
    );

    let mut step_session = Session::new();
    define_in(
        &mut step_session,
        "it1",
        Request::new("iter-range", "", "0")
            .with_operand("end", "5")
            .with_operand("step", "2"),
    );

    let mut map_session = function_session();
    let mut filter_session = function_session();
    let mut collect_function = function_session();
    define_in(
        &mut collect_function,
        "chosen",
        applied("iter-filter", "it", "some"),
    );
    define_in(
        &mut collect_function,
        "squares",
        applied("iter-map", "chosen", "square"),
    );
    let mut step_function = function_session();
    define_in(
        &mut step_function,
        "squares",
        applied("iter-map", "it", "square"),
    );

    let session_cases: [(&str, &mut Session, Request); 7] = [
        (
            "iter-map",
            &mut map_session,
            applied("iter-map", "it", "square"),
        ),
        (
            "iter-filter",
            &mut filter_session,
            applied("iter-filter", "it", "some"),
        ),
        (
            "iter-collect with functions",
            &mut collect_function,
            Request::new("iter-collect", "", "squares"),
        ),
        (
            "iter-step with a function",
            &mut step_function,
            Request::new("iter-step", "", "squares"),
        ),
        (
            "iter-zip",
            &mut zip_session,
            Request::new("iter-zip", "", "it1").with_operand("right", "it2"),
        ),
        (
            "iter-collect",
            &mut collect_session,
            Request::new("iter-collect", "", "it1"),
        ),
        (
            "iter-step",
            &mut step_session,
            Request::new("iter-step", "", "it1"),
        ),
    ];

    for (label, session, base_req) in session_cases {
        let start_version = session.version();
        let req = base_req.with_context_version(start_version);

        let probe = CountingProbe::never();
        let mut measure_ctx = observed(wide(), FakeClock::at(0), &probe);
        let full = session.execute(&req, &mut measure_ctx);
        assert!(full.result().is_ok(), "{label}: {:?}", full.result());
        assert_eq!(measure_ctx.retained(), Storage::ZERO);
        let exact_work = measure_ctx.work_used();
        let total_polls = probe.polls();
        assert!(exact_work > 0, "{label} work");
        assert!(total_polls > 0, "{label} polls");

        // Exact and exact - 1 max_work.
        let mut ok_ctx = context(wide().with_max_work(exact_work));
        assert!(session.execute(&req, &mut ok_ctx).result().is_ok());
        assert_eq!(ok_ctx.retained(), Storage::ZERO);

        let mut fail_ctx = context(wide().with_max_work(exact_work - 1));
        let fail_work = session.execute(&req, &mut fail_ctx);
        assert_limit(error(&fail_work), LimitField::Work);
        assert_eq!(fail_ctx.retained(), Storage::ZERO);
        assert_eq!(session.version(), start_version);
        assert!(serialize(&fail_work, &mut fail_ctx).is_err());

        // Exact and exact - 1 max_nodes.
        let exact_nodes = find_min_limit(|limit| {
            let mut c = context(wide().with_max_nodes(limit));
            session.execute(&req, &mut c)
        });
        assert!(exact_nodes > 0, "{label} nodes");
        let mut ok_nodes = context(wide().with_max_nodes(exact_nodes));
        assert!(session.execute(&req, &mut ok_nodes).result().is_ok());
        let mut fail_nodes_ctx = context(wide().with_max_nodes(exact_nodes - 1));
        let fail_nodes = session.execute(&req, &mut fail_nodes_ctx);
        assert_limit(error(&fail_nodes), LimitField::Nodes);
        assert_eq!(fail_nodes_ctx.retained(), Storage::ZERO);
        assert_eq!(session.version(), start_version);

        // Exact and exact - 1 max_storage_bytes.
        let exact_bytes = find_min_limit(|limit| {
            let mut c = context(wide().with_max_storage_bytes(limit));
            session.execute(&req, &mut c)
        });
        assert!(exact_bytes > 0, "{label} bytes");
        let mut ok_bytes = context(wide().with_max_storage_bytes(exact_bytes));
        assert!(session.execute(&req, &mut ok_bytes).result().is_ok());
        let mut fail_bytes_ctx = context(wide().with_max_storage_bytes(exact_bytes - 1));
        let fail_bytes = session.execute(&req, &mut fail_bytes_ctx);
        assert_limit(error(&fail_bytes), LimitField::StorageBytes);
        assert_eq!(fail_bytes_ctx.retained(), Storage::ZERO);
        assert_eq!(session.version(), start_version);

        // Per-charge-point cancellation 1..=total_polls.
        for point in 1..=total_polls {
            let cancel_probe = CountingProbe::after(point - 1);
            let mut ctx = observed(wide(), FakeClock::at(0), &cancel_probe);
            let outcome = session.execute(&req, &mut ctx);
            assert_eq!(
                error(&outcome).kind(),
                ErrorKind::Cancelled,
                "{label} cancel point {point}/{total_polls}"
            );
            assert_eq!(ctx.retained(), Storage::ZERO);
            assert_eq!(session.version(), start_version);
            assert_eq!(
                serialize(&outcome, &mut ctx).unwrap_err().kind(),
                ErrorKind::Cancelled
            );
            assert_eq!(ctx.output_used(), 0);
        }
        let pass_probe = CountingProbe::after(total_polls);
        let mut ctx = observed(wide(), FakeClock::at(0), &pass_probe);
        assert!(session.execute(&req, &mut ctx).result().is_ok());
        assert_eq!(session.version(), start_version);
    }
}

#[test]
fn session_set_rolls_back_iter_collect_on_limit_and_cancellation() {
    let make_session = || {
        let mut session = Session::new();
        define_in(&mut session, "keep", Request::new("eval", "", "17"));
        define_in(
            &mut session,
            "it1",
            Request::new("iter-range", "", "0")
                .with_operand("end", "5")
                .with_operand("step", "2"),
        );
        session
    };

    let assert_keep_unchanged = |session: &Session| {
        assert_eq!(session.version(), 2);
        let mut ctx = context(wide());
        let val = session.get("keep", 2, &mut ctx).unwrap().unwrap();
        assert_eq!(val.display(&mut ctx).unwrap(), "17");
    };

    let req = Request::new("session-set", "", "it1")
        .with_operand("name", "keep")
        .with_operand("operation", "iter-collect")
        .with_context_version(2);

    // Measure exact work and total cancellation polls.
    let mut measure_session = make_session();
    let probe = CountingProbe::never();
    let mut measure_ctx = observed(wide(), FakeClock::at(0), &probe);
    let full = measure_session.execute(&req, &mut measure_ctx);
    assert!(full.result().is_ok(), "full: {:?}", full.result());
    assert_eq!(measure_session.version(), 3);
    assert_eq!(measure_ctx.retained(), Storage::ZERO);
    let exact_work = measure_ctx.work_used();
    let total_polls = probe.polls();

    // Exact - 1 max_work rolls back cleanly.
    let mut session = make_session();
    let mut ctx = context(wide().with_max_work(exact_work - 1));
    let out = session.execute(&req, &mut ctx);
    assert_limit(error(&out), LimitField::Work);
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_keep_unchanged(&session);
    assert!(serialize(&out, &mut ctx).is_err());

    // Exact and exact - 1 max_nodes roll back cleanly.
    let exact_nodes = find_min_limit(|limit| {
        let mut s = make_session();
        let mut c = context(wide().with_max_nodes(limit));
        s.execute(&req, &mut c)
    });
    let mut session = make_session();
    let mut ctx = context(wide().with_max_nodes(exact_nodes - 1));
    let out = session.execute(&req, &mut ctx);
    assert_limit(error(&out), LimitField::Nodes);
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_keep_unchanged(&session);

    // Exact and exact - 1 max_storage_bytes roll back cleanly.
    let exact_bytes = find_min_limit(|limit| {
        let mut s = make_session();
        let mut c = context(wide().with_max_storage_bytes(limit));
        s.execute(&req, &mut c)
    });
    let mut session = make_session();
    let mut ctx = context(wide().with_max_storage_bytes(exact_bytes - 1));
    let out = session.execute(&req, &mut ctx);
    assert_limit(error(&out), LimitField::StorageBytes);
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_keep_unchanged(&session);

    // Cancellation at every charge point 1..=total_polls rolls back cleanly.
    let mut session = make_session();
    for point in 1..=total_polls {
        let cancel_probe = CountingProbe::after(point - 1);
        let mut ctx = observed(wide(), FakeClock::at(0), &cancel_probe);
        let out = session.execute(&req, &mut ctx);
        assert_eq!(
            error(&out).kind(),
            ErrorKind::Cancelled,
            "cancel point {point}/{total_polls}"
        );
        assert_eq!(ctx.retained(), Storage::ZERO);
        assert_keep_unchanged(&session);
        assert_eq!(
            serialize(&out, &mut ctx).unwrap_err().kind(),
            ErrorKind::Cancelled
        );
        assert_eq!(ctx.output_used(), 0);
    }
}

#[test]
fn deep_nested_zips_stay_within_two_mib_stack_and_default_limits() {
    let handle = std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            // 1. Build 1,000 nested `iter-zip`s under raised limits and step once.
            let raised = Limits::new()
                .with_max_nodes(32_768)
                .with_max_storage_bytes(4 << 20)
                .with_max_work(100_000_000);
            let mut session = Session::new();
            let mut init_ctx = context(raised);
            assert!(
                session
                    .define(
                        "base",
                        &Request::new("iter-range", "", "0").with_operand("end", "2"),
                        &mut init_ctx,
                    )
                    .result()
                    .is_ok()
            );
            assert_eq!(init_ctx.retained(), Storage::ZERO);

            let mut z_init_ctx = context(raised);
            assert!(
                session
                    .define(
                        "z",
                        &Request::new("iter-range", "", "0")
                            .with_operand("end", "2")
                            .with_context_version(session.version()),
                        &mut z_init_ctx,
                    )
                    .result()
                    .is_ok()
            );
            assert_eq!(z_init_ctx.retained(), Storage::ZERO);

            for depth in 1..=1_000 {
                let mut step_ctx = context(raised);
                let req = Request::new("iter-zip", "", "z")
                    .with_operand("right", "base")
                    .with_context_version(session.version());
                let out = session.define("z", &req, &mut step_ctx);
                assert!(
                    out.result().is_ok(),
                    "zip nesting failed at depth {depth}: {:?}",
                    out.result()
                );
                assert_eq!(step_ctx.retained(), Storage::ZERO);
            }

            let mut step_ctx = context(raised);
            let step_req =
                Request::new("iter-step", "", "z").with_context_version(session.version());
            let step_out = session.execute(&step_req, &mut step_ctx);
            assert!(
                matches!(answer(&step_out), Answer::Record(_)),
                "expected step record at depth 1000"
            );
            assert_eq!(step_ctx.retained(), Storage::ZERO);

            // 2. Under default limits, chaining `iter-zip` stops cleanly with a
            // structured `ResourceLimit` and zero retained storage.
            let default_limits = Limits::new();
            let mut bounded = Session::new();
            let mut ctx = context(default_limits);
            assert!(
                bounded
                    .define(
                        "base",
                        &Request::new("iter-range", "", "0").with_operand("end", "2"),
                        &mut ctx,
                    )
                    .result()
                    .is_ok()
            );
            let mut ctx = context(default_limits);
            assert!(
                bounded
                    .define(
                        "z",
                        &Request::new("iter-range", "", "0")
                            .with_operand("end", "2")
                            .with_context_version(bounded.version()),
                        &mut ctx,
                    )
                    .result()
                    .is_ok()
            );

            let mut limit_err = None;
            for _ in 1..=1_000 {
                let mut step_ctx = context(default_limits);
                let req = Request::new("iter-zip", "", "z")
                    .with_operand("right", "base")
                    .with_context_version(bounded.version());
                let out = bounded.define("z", &req, &mut step_ctx);
                assert_eq!(step_ctx.retained(), Storage::ZERO);
                if let Err(err) = out.result() {
                    limit_err = Some(err.clone());
                    break;
                }
            }
            let err = limit_err.expect("default limits must stop unbounded zip nesting");
            assert_eq!(err.kind(), ErrorKind::ResourceLimit);
            assert!(matches!(
                err.exceeded().expect("limit metadata").id(),
                LimitId::Field(_)
            ));
        })
        .expect("spawn 2 MiB stack thread");

    handle.join().expect("2 MiB stack thread panicked");
}

#[test]
fn iter_collect_observes_a_deadline_on_an_injected_clock() {
    let mut session = Session::new();
    define_in(&mut session, "keep", Request::new("eval", "", "17"));
    define_in(
        &mut session,
        "big",
        Request::new("iter-range", "", "0").with_operand("end", "250"),
    );

    let read_req = Request::new("iter-collect", "", "big").with_context_version(2);
    let set_req = Request::new("session-set", "", "big")
        .with_operand("name", "keep")
        .with_operand("operation", "iter-collect")
        .with_context_version(2);

    for (label, req) in [
        ("iter-collect", &read_req),
        ("session-set-collect", &set_req),
    ] {
        let probe = CountingProbe::never();

        // Already expired at 0.
        let mut ctx = observed(wide(), FakeClock::at(10), &probe).with_deadline(10);
        let out = session.execute(req, &mut ctx);
        assert_eq!(
            error(&out).kind(),
            ErrorKind::DeadlineExceeded,
            "{label} at 0"
        );
        assert_eq!(ctx.work_used(), 0);
        assert_eq!(ctx.retained(), Storage::ZERO);
        assert_eq!(session.version(), 2);
        assert_eq!(
            serialize(&out, &mut ctx).unwrap_err().kind(),
            ErrorKind::DeadlineExceeded
        );
        assert_eq!(ctx.output_used(), 0);

        // Confirm full run reads the clock at least twice (use a separate session
        // copy for `session-set` so `session` stays at version 2).
        let mut measure_session = Session::new();
        define_in(&mut measure_session, "keep", Request::new("eval", "", "17"));
        define_in(
            &mut measure_session,
            "big",
            Request::new("iter-range", "", "0").with_operand("end", "250"),
        );
        let full_clock = TickingClock::default();
        let mut full_ctx = observed(wide(), full_clock.clone(), &probe).with_deadline(u64::MAX);
        let full_out = measure_session.execute(req, &mut full_ctx);
        assert!(
            full_out.result().is_ok(),
            "{label} full: {:?}",
            full_out.result()
        );
        let total_reads = full_clock.reads();
        assert!(
            total_reads >= 2,
            "{label} needs >= 2 clock readings, got {total_reads}"
        );

        // Expire mid-request on the second clock reading.
        let mid_clock = TickingClock::default();
        let mut mid_ctx = observed(wide(), mid_clock.clone(), &probe).with_deadline(2);
        let mid_out = session.execute(req, &mut mid_ctx);
        assert_eq!(
            error(&mid_out).kind(),
            ErrorKind::DeadlineExceeded,
            "{label} mid"
        );
        assert_eq!(mid_clock.reads(), 2);
        assert!(mid_ctx.work_used() > 0 && mid_ctx.work_used() < full_ctx.work_used());
        assert_eq!(mid_ctx.retained(), Storage::ZERO);
        assert_eq!(session.version(), 2);
        assert_eq!(
            serialize(&mid_out, &mut mid_ctx).unwrap_err().kind(),
            ErrorKind::DeadlineExceeded
        );
        assert_eq!(mid_ctx.output_used(), 0);
    }

    let mut check_ctx = context(wide());
    let still_keep = session.get("keep", 2, &mut check_ctx).unwrap().unwrap();
    assert_eq!(still_keep.display(&mut check_ctx).unwrap(), "17");
}

// ---------------------------------------------------------------------------
// 8. Seeded random requests across all 21 collection, literal and iterator operations

const ALL_COLLECTION_AND_ITERATOR_OPS: [&str; 21] = [
    "col-len",
    "col-elem",
    "col-slice",
    "col-concat",
    "col-equal",
    "col-field",
    "col-lookup",
    "col-contains",
    "literal",
    "iter-range",
    "iter-counter",
    "iter-repeat",
    "iter-list",
    "iter-map",
    "iter-filter",
    "iter-zip",
    "iter-product",
    "iter-permutations",
    "iter-combinations",
    "iter-collect",
    "iter-step",
];

fn random_atom(rng: &mut SplitMix64) -> &'static str {
    const ATOMS: &[&str] = &[
        "0",
        "1",
        "-2",
        "3",
        "1/2",
        "true",
        "false",
        "\"\"",
        "\"aé\"",
        "\"a;b\"",
        "list()",
        "list(1, 2, 3)",
        "[0, 1]",
        "tuple()",
        "tuple(1, \"x\")",
        "record(a: 1, b: true)",
        "map(1: \"one\", false: 2, \"k\": 3)",
        "missing",
        "x",
        "18446744073709551616",
        "",
        "[",
        "\"unterminated",
        "list(1, list(2, tuple(3)))",
    ];
    rng.pick(ATOMS)
}

fn random_valid_request(op: &str, rng: &mut SplitMix64) -> Request {
    match op {
        "col-len" => Request::new(
            op,
            "",
            rng.pick(&[
                "\"aé\"",
                "list(1, 2)",
                "tuple(1)",
                "record(a: 1)",
                "map(1: 2)",
            ]),
        ),
        "col-elem" => Request::new(
            op,
            "",
            rng.pick(&["list(5, 7, \"a\")", "\"aé😀\"", "tuple(1, 2)"]),
        )
        .with_operand("position", rng.pick(&["0", "1"])),
        "col-slice" => Request::new(
            op,
            "",
            rng.pick(&["list(1, 2, 3)", "\"aé😀\"", "tuple(1, 2, 3)"]),
        )
        .with_operand("start", "0")
        .with_operand("end", rng.pick(&["1", "2"])),
        "col-concat" => match rng.index(3) {
            0 => Request::new(op, "", "\"a\"").with_operand("right", "\"é\""),
            1 => Request::new(op, "", "list(1)").with_operand("right", "list(2, 3)"),
            _ => Request::new(op, "", "tuple(1)").with_operand("right", "tuple(2)"),
        },
        "col-equal" => Request::new(op, "", rng.pick(&["list(1)", "x", "1", "record(a: 1)"]))
            .with_operand("right", rng.pick(&["list(1)", "y", "true", "record(a: 1)"])),
        "col-field" => Request::new(op, "", "record(a: 1, then: 2, z: list(3))")
            .with_operand("field", rng.pick(&["a", "then", "z"])),
        "col-lookup" => Request::new(op, "", "map(1: \"one\", \"k\": 2, false: 3)")
            .with_operand("key", rng.pick(&["1", "\"k\"", "false"])),
        "col-contains" => Request::new(op, "", "map(1: \"one\", \"k\": 2, false: 3)")
            .with_operand("key", rng.pick(&["1", "\"absent\"", "true", "false"])),
        "literal" => Request::new(
            op,
            "",
            rng.pick(&[
                "[1, 2]",
                "tuple(1, true)",
                "record(a: 1)",
                "map(1: \"x\")",
                "\"aé\"",
                "x + 1",
                "true",
            ]),
        ),
        "iter-range" => {
            let base = Request::new(op, "", rng.pick(&["-2", "0", "4"]))
                .with_operand("end", rng.pick(&["-1", "3", "6"]));
            if rng.index(2) == 0 {
                base.with_operand("step", rng.pick(&["1", "2", "-1"]))
            } else {
                base
            }
        }
        "iter-counter" => {
            let base = Request::new(op, "", rng.pick(&["-2", "0", "5"]));
            if rng.index(2) == 0 {
                base.with_operand("step", rng.pick(&["1", "3", "-2"]))
            } else {
                base
            }
        }
        "iter-repeat" => Request::new(op, "", rng.pick(&["1", "list(1, 2)", "missing", "\"a\""])),
        "iter-list" => Request::new(op, "", rng.pick(&["[]", "[1, 2]", "list(1, \"x\", true)"])),
        "iter-map" | "iter-filter" => {
            Request::new(op, "", "list(1)").with_operand("function", "list(2)")
        }
        "iter-zip" => Request::new(op, "", "list(1)").with_operand("right", "list(2)"),
        "iter-product" => match rng.index(3) {
            0 => Request::new(op, "", ""),
            1 => Request::new(op, "", "")
                .with_operand("source", "[0, 1]")
                .with_operand("source", "[2, 3]"),
            _ => Request::new(op, "", "")
                .with_operand("source", "[1]")
                .with_operand("source", "[]"),
        },
        "iter-permutations" | "iter-combinations" => {
            Request::new(op, "", rng.pick(&["list(1, 2, 3)", "[]"]))
                .with_operand("count", rng.pick(&["0", "1", "2", TWO_TO_64]))
        }
        "iter-collect" | "iter-step" => {
            Request::new(op, "", rng.pick(&["list(1)", "1", "missing"]))
        }
        other => panic!("unexpected operation {other}"),
    }
}

fn random_noisy_request(op: &str, rng: &mut SplitMix64) -> Request {
    const ROLES: &[&str] = &[
        "position",
        "start",
        "end",
        "right",
        "field",
        "key",
        "step",
        "source",
        "function",
        "count",
        "unknown-role",
    ];
    let mut req = Request::new(op, "", random_atom(rng));
    let role_count = rng.index(4);
    for _ in 0..role_count {
        let role = rng.pick(ROLES);
        let text = random_atom(rng);
        req = req.with_operand(role, text);
    }
    req
}

fn random_limits(rng: &mut SplitMix64) -> Limits {
    match rng.index(6) {
        0 => Limits::new(),
        1 => Limits::new().with_max_work(rng.index(64) as u64 + 1),
        2 => Limits::new().with_max_nodes(rng.index(16) as u64 + 1),
        3 => Limits::new().with_max_storage_bytes(rng.index(256) as u64 + 1),
        4 => Limits::new().with_max_depth(rng.index(5) as u64),
        _ => Limits::new().with_max_output_bytes(rng.index(96) as u64 + 1),
    }
}

fn verify_fuzz_outcome(outcome: &Outcome, ctx: &mut Context, label: &str) -> bool {
    assert_eq!(
        ctx.retained(),
        Storage::ZERO,
        "{label} retained after execute"
    );

    let is_ok = match outcome.result() {
        Ok(_) => true,
        Err(err) => {
            if err.kind() == ErrorKind::ResourceLimit {
                assert!(
                    matches!(
                        err.exceeded().expect("limit metadata").id(),
                        LimitId::Field(_)
                    ),
                    "{label} expected structured LimitId::Field(_), got {err:?}"
                );
            }
            // Every Err outcome must serialize to a valid UTF-8 line <= B under
            // default Limits without retaining storage.
            let mut default_ctx = context(Limits::new());
            let err_bytes = serialize(outcome, &mut default_ctx)
                .unwrap_or_else(|e| panic!("{label} error serialize failed: {e:?}"));
            assert_eq!(
                default_ctx.retained(),
                Storage::ZERO,
                "{label} default retained"
            );
            assert!(
                err_bytes.len() <= MAX_FALLBACK_LINE_BYTES,
                "{label} error line len {} > {MAX_FALLBACK_LINE_BYTES}",
                err_bytes.len()
            );
            let err_text = std::str::from_utf8(&err_bytes).expect("valid UTF-8 error line");
            assert!(err_text.ends_with('\n'), "{label} missing newline");
            false
        }
    };

    // Also run serialize under the request's own context and check invariants.
    match serialize(outcome, ctx) {
        Ok(bytes) => {
            let text = std::str::from_utf8(&bytes).expect("valid UTF-8 serialized line");
            assert!(
                text.ends_with('\n'),
                "{label} serialized line missing newline"
            );
        }
        Err(err) => {
            if err.kind() == ErrorKind::ResourceLimit {
                assert!(
                    matches!(
                        err.exceeded().expect("limit metadata").id(),
                        LimitId::Field(_)
                    ),
                    "{label} serialize ResourceLimit must be structured: {err:?}"
                );
            }
        }
    }
    assert_eq!(
        ctx.retained(),
        Storage::ZERO,
        "{label} retained after serialize"
    );

    // Zero output budget never writes partial output.
    let mut zero_ctx = context(Limits::new().with_max_output_bytes(0));
    let zero_err = serialize(outcome, &mut zero_ctx).expect_err("0 output budget must fail");
    assert_limit(&zero_err, LimitField::OutputBytes);
    assert_eq!(zero_ctx.output_used(), 0);
    assert_eq!(zero_ctx.retained(), Storage::ZERO);

    is_ok
}

#[test]
fn seeded_random_requests_across_all_collection_and_iterator_operations_never_panic() {
    let handle = std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            const SEED: u64 = 0xF0570401;
            const REQUEST_COUNT: usize = 2_048;

            let mut rng = SplitMix64::new(SEED);
            let mut ok_counts = [0_usize; 21];
            let mut err_counts = [0_usize; 21];

            for i in 0..REQUEST_COUNT {
                // Guarantee early full coverage across all 21 operations, then sample uniformly.
                let op_idx = if i < ALL_COLLECTION_AND_ITERATOR_OPS.len() * 2 {
                    i % ALL_COLLECTION_AND_ITERATOR_OPS.len()
                } else {
                    rng.index(ALL_COLLECTION_AND_ITERATOR_OPS.len())
                };
                let op = ALL_COLLECTION_AND_ITERATOR_OPS[op_idx];
                let req = if i % 2 == 0 {
                    random_valid_request(op, &mut rng)
                } else {
                    random_noisy_request(op, &mut rng)
                };
                let limits = if i < ALL_COLLECTION_AND_ITERATOR_OPS.len() * 2 && i % 2 == 0 {
                    Limits::new()
                } else {
                    random_limits(&mut rng)
                };

                let result = catch_unwind(AssertUnwindSafe(|| {
                    let mut ctx = context(limits);
                    let outcome = execute(&req, &mut ctx);
                    verify_fuzz_outcome(&outcome, &mut ctx, &format!("stateless[{i}]:{op}"))
                }));
                let is_ok = result
                    .unwrap_or_else(|_| panic!("panic on request {i} ({op}, seed {SEED:#x})"));
                if is_ok {
                    ok_counts[op_idx] += 1;
                } else {
                    err_counts[op_idx] += 1;
                }
            }

            // Session fuzzing for the five iterator-consuming operations so all 21
            // operations observe both Ok and Err outcomes without panicking.
            let mut session = Session::new();
            define_in(
                &mut session,
                "it1",
                Request::new("iter-range", "", "0").with_operand("end", "4"),
            );
            define_in(
                &mut session,
                "it2",
                Request::new("iter-list", "", "[10, 20]"),
            );
            define_in(&mut session, "inf", Request::new("iter-counter", "", "0"));
            define_function(&mut session, "fn square(x) := { x^2 }");
            define_function(&mut session, "fn bad(x) := { 1/(x - 1) }");
            define_in(&mut session, "it3", applied("iter-map", "it1", "square"));
            define_in(&mut session, "fails", applied("iter-map", "it1", "bad"));
            define_in(
                &mut session,
                "not_it",
                Request::new("literal", "", "[1, 2]"),
            );

            let session_ops = [
                (13_usize, "iter-map"),
                (14_usize, "iter-filter"),
                (15_usize, "iter-zip"),
                (19_usize, "iter-collect"),
                (20_usize, "iter-step"),
            ];
            for i in 0..160 {
                let (op_idx, op) = session_ops[i % session_ops.len()];
                let req = if i % 2 == 0 {
                    match op {
                        "iter-map" | "iter-filter" => {
                            applied(op, rng.pick(&["it1", "inf"]), "square")
                        }
                        "iter-zip" => Request::new(op, "", "it1").with_operand("right", "it2"),
                        _ => Request::new(op, "", rng.pick(&["it1", "it2", "it3"])),
                    }
                } else {
                    match op {
                        "iter-map" | "iter-filter" => applied(
                            op,
                            rng.pick(&["it1", "not_it", "missing"]),
                            rng.pick(&["it1", "missing", "["]),
                        ),
                        "iter-zip" => Request::new(op, "", rng.pick(&["it1", "not_it", "missing"]))
                            .with_operand("right", rng.pick(&["not_it", "missing", "["])),
                        _ => Request::new(
                            op,
                            "",
                            rng.pick(&["inf", "fails", "not_it", "missing", "["]),
                        ),
                    }
                }
                .with_context_version(session.version());
                let limits = if i < 12 && i % 2 == 0 {
                    Limits::new()
                } else {
                    random_limits(&mut rng)
                };

                let result = catch_unwind(AssertUnwindSafe(|| {
                    let mut ctx = context(limits);
                    let outcome = session.execute(&req, &mut ctx);
                    verify_fuzz_outcome(&outcome, &mut ctx, &format!("session[{i}]:{op}"))
                }));
                let is_ok = result.unwrap_or_else(|_| {
                    panic!("panic on session request {i} ({op}, seed {SEED:#x})")
                });
                if is_ok {
                    ok_counts[op_idx] += 1;
                } else {
                    err_counts[op_idx] += 1;
                }
            }

            let total_ok: usize = ok_counts.iter().sum();
            let total_err: usize = err_counts.iter().sum();
            assert!(total_ok > 0, "expected Ok outcomes");
            assert!(total_err > 0, "expected Err outcomes");
            for (idx, op) in ALL_COLLECTION_AND_ITERATOR_OPS.iter().enumerate() {
                assert!(ok_counts[idx] > 0, "{op} had 0 Ok outcomes");
                assert!(err_counts[idx] > 0, "{op} had 0 Err outcomes");
            }
        })
        .expect("spawn 2 MiB stack thread");

    handle.join().expect("2 MiB stack thread panicked");
}

#[test]
fn iter_step_at_max_integer_bits_edge_succeeds_while_serialize_fails() {
    // Under `max_integer_bits = 8`, 255 has bit length 8 (fits) while 255 + 1 =
    // 256 has bit length 9 (exceeds the limit). Stepping `iter-counter 255`
    // yields 255 and stores `next = 256` in the successor iterator without
    // failing; serializing the resulting record fails on `IntegerBits` when
    // formatting `next`, returning no line.
    let narrow = Limits::new().with_max_integer_bits(8);

    // 1. Direct `iter-step`: execute succeeds, serialize fails under `narrow`.
    let mut session = Session::new();
    define_in(
        &mut session,
        "edge",
        Request::new("iter-counter", "", "255"),
    );
    assert_eq!(session.version(), 1);

    let step_req = Request::new("iter-step", "", "edge").with_context_version(1);
    let mut step_ctx = context(narrow);
    let step_out = session.execute(&step_req, &mut step_ctx);
    assert!(
        matches!(step_out.result(), Ok(Settled::Value(Answer::Record(_)))),
        "expected step record, got {:?}",
        step_out.result()
    );
    assert_eq!(step_ctx.output_used(), 0);
    assert_eq!(step_ctx.retained(), Storage::ZERO);

    let ser_err = serialize(&step_out, &mut step_ctx)
        .expect_err("serializing next=256 under max_integer_bits=8 must fail");
    assert_limit(&ser_err, LimitField::IntegerBits);
    assert_eq!(step_ctx.retained(), Storage::ZERO);

    // Under default limits, the same outcome serializes cleanly.
    assert_answer_value_display(
        &step_out,
        "record",
        "record(next: iterator(count, next=256, step=1), status: \"yield\", value: 255)",
    );

    // 2. Via `session-set`: the binding is committed (version increments) even
    // though serializing the committed answer line fails under `narrow`.
    let set_req = Request::new("session-set", "", "edge")
        .with_operand("name", "step_rec")
        .with_operand("operation", "iter-step")
        .with_context_version(1);
    let mut set_ctx = context(narrow);
    let set_out = session.execute(&set_req, &mut set_ctx);
    assert!(
        matches!(set_out.result(), Ok(Settled::Value(Answer::Record(_)))),
        "expected committed step record, got {:?}",
        set_out.result()
    );
    assert_eq!(set_out.committed_context_version(), Some(2));
    assert_eq!(session.version(), 2);
    assert_eq!(set_ctx.output_used(), 0);
    assert_eq!(set_ctx.retained(), Storage::ZERO);

    let set_ser_err = serialize(&set_out, &mut set_ctx)
        .expect_err("serializing committed next=256 under max_integer_bits=8 must fail");
    assert_limit(&set_ser_err, LimitField::IntegerBits);
    assert_eq!(set_ctx.retained(), Storage::ZERO);

    // The committed binding is readable in the session and its successor fails
    // when stepped under `narrow`.
    assert_answer_value_display(
        &field_of(&mut session, "step_rec", "status"),
        "text",
        "\"yield\"",
    );
    assert_answer_term_text(&field_of(&mut session, "step_rec", "value"), "255");
    define_in(
        &mut session,
        "edge_next",
        Request::new("col-field", "", "step_rec").with_operand("field", "next"),
    );
    let (next_step, _) = session_run(
        &mut session,
        Request::new("iter-step", "", "edge_next"),
        narrow,
    );
    assert_limit(error(&next_step), LimitField::IntegerBits);
    assert_eq!(frames(error(&next_step)), [("iter-step", 0)]);
}
