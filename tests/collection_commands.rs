//! Integration tests for the collection and literal commands of the command
//! entry: `col-len`, `col-elem`, `col-slice`, `col-concat`, `col-equal`,
//! `col-field`, `col-lookup`, `col-contains`, and `literal`.
//!
//! Covers functional semantics, error ordering, session binding resolution,
//! parenthesized expression evaluation, Unicode formatting/control character
//! serialization, output determinism and byte bounds, value-model registry and
//! checked construction invariants, pre-charge syntax vs cancellation/deadline
//! ordering, exact resource limits and per-charge-point cancellation,
//! `session-set` rollback, injected-clock deadlines, and deep nesting on a
//! 2 MiB thread stack.

#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "integration test helpers unwrap outcomes and panic on assertion failures"
)]

use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use kalyx::command::{Answer, serialize};
use kalyx::context::{CancelFlag, CancelProbe, Clock, Storage, StorageCost};
use kalyx::number::{Integer, Rational};
use kalyx::session::Session;
use kalyx::syntax::{UserCallTable, parse_literal, parse_program};
use kalyx::term::Term;
use kalyx::value::{KindDescriptor, List, Map, MapKey, Record, Text, Tuple, Value, find_kind};
use kalyx::{
    Context, Error, ErrorKind, FaultKind, LimitField, LimitId, Limits, Outcome, Request, Settled,
    Span, Truth, execute,
};

const ARCHITECTURE: &str = include_str!("../docs/architecture.md");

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

fn assert_answer_truth(outcome: &Outcome, expected: Truth) {
    let Answer::Truth(actual) = answer(outcome) else {
        panic!("expected Answer::Truth, got {:?}", answer(outcome));
    };
    assert_eq!(*actual, expected);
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
// 1. Unregistered col-specialized rejection

#[test]
fn unregistered_col_specialized_is_rejected_everywhere() {
    // Stateless execute fails at step 2 with Unsupported, no span, no frames.
    let req = Request::new("col-specialized", "", "list(1, 2)").with_operand("index", "0");
    let (outcome, _) = run(&req, Limits::new());
    let err = error(&outcome);
    assert_fault(err, FaultKind::Unsupported, None);
    assert!(err.frames().is_empty(), "frames: {:?}", err.frames());

    // Session::define / session-set rejects col-specialized at step 3 on the
    // `operation` operand index.
    let mut session = Session::new();
    let mut ctx = context(Limits::new());
    let outcome = session.define(
        "out",
        &Request::new("col-specialized", "", "list(1, 2)"),
        &mut ctx,
    );
    let err = error(&outcome);
    assert_fault(err, FaultKind::Unsupported, None);
    assert_eq!(frames(err), [("session-set", 2)]);
    assert_eq!(session.version(), 0);
    assert!(session.is_empty());

    let explicit_set = Request::new("session-set", "", "list(1, 2)")
        .with_operand("operation", "col-specialized")
        .with_operand("name", "out");
    let (outcome, _) = session_run(&mut session, explicit_set, Limits::new());
    let err = error(&outcome);
    assert_fault(err, FaultKind::Unsupported, None);
    assert_eq!(frames(err), [("session-set", 1)]);
    assert_eq!(session.version(), 0);

    // Program parser rejects `run col-specialized(...)` with Unsupported.
    let mut ctx = context(Limits::new());
    let err = parse_program(
        "program { run col-specialized(r, 0) }",
        &UserCallTable::new(),
        &mut ctx,
    )
    .expect_err("col-specialized must not parse as a registered program operation");
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Unsupported));
    assert_eq!(ctx.retained(), Storage::ZERO);
}

// ---------------------------------------------------------------------------
// 2. Functional positive and negative coverage for all eight col-* commands

#[test]
fn col_len_counts_characters_elements_and_entries_and_rejects_non_collections() {
    for (input, expected) in [
        ("\"aé😀\"", "3"),
        ("\"\"", "0"),
        ("list(1, 2)", "2"),
        ("list()", "0"),
        ("[1, 2, 3]", "3"),
        ("tuple(1, 2, 3)", "3"),
        ("tuple()", "0"),
        ("()", "0"),
        ("record(a: 1)", "1"),
        ("record()", "0"),
        ("map(1: 2)", "1"),
        ("map()", "0"),
    ] {
        let (outcome, _) = run(&Request::new("col-len", "", input), Limits::new());
        assert_answer_term_text(&outcome, expected);
    }

    for invalid in ["42", "true", "false"] {
        let (outcome, _) = run(&Request::new("col-len", "", invalid), Limits::new());
        let err = error(&outcome);
        assert_fault(err, FaultKind::Unsupported, None);
        assert_eq!(frames(err), [("col-len", 0)]);
    }
}

#[test]
fn col_elem_indexes_sequences_and_rejects_invalid_targets_and_positions() {
    let (outcome, _) = run(
        &Request::new("col-elem", "", "list(5, 7, \"a\")").with_operand("position", "1"),
        Limits::new(),
    );
    assert_answer_term_text(&outcome, "7");

    let (outcome, _) = run(
        &Request::new("col-elem", "", "list(5, 7, \"a\")").with_operand("position", "2"),
        Limits::new(),
    );
    assert_answer_value_display(&outcome, "text", "\"a\"");

    let (outcome, _) = run(
        &Request::new("col-elem", "", "\"aé😀\"").with_operand("position", "1"),
        Limits::new(),
    );
    assert_answer_value_display(&outcome, "text", "\"é\"");

    let (outcome, _) = run(
        &Request::new("col-elem", "", "\"aé😀\"").with_operand("position", "2"),
        Limits::new(),
    );
    assert_answer_value_display(&outcome, "text", "\"😀\"");

    let (outcome, _) = run(
        &Request::new("col-elem", "", "tuple(10, true, \"z\")").with_operand("position", "1"),
        Limits::new(),
    );
    assert_answer_truth(&outcome, Truth::True);

    for (input, pos, op_index) in [
        ("list(1)", "1", 0),
        ("\"aé😀\"", "3", 0),
        ("42", "0", 0),
        ("record(a: 1)", "0", 0),
        ("map(0: 1)", "0", 0),
        ("list(1)", "-1", 1),
        ("list(1)", "1/2", 1),
    ] {
        let (outcome, _) = run(
            &Request::new("col-elem", "", input).with_operand("position", pos),
            Limits::new(),
        );
        let err = error(&outcome);
        assert_fault(err, FaultKind::Unsupported, None);
        assert_eq!(frames(err), [("col-elem", op_index)]);
    }
}

#[test]
fn col_slice_extracts_half_open_ranges_and_orders_bound_checks() {
    let (outcome, _) = run(
        &Request::new("col-slice", "", "list(5, 7, \"a\")")
            .with_operand("start", "1")
            .with_operand("end", "3"),
        Limits::new(),
    );
    assert_answer_value_display(&outcome, "list", "list(7, \"a\")");

    let (outcome, _) = run(
        &Request::new("col-slice", "", "\"aé😀\"")
            .with_operand("start", "1")
            .with_operand("end", "3"),
        Limits::new(),
    );
    assert_answer_value_display(&outcome, "text", "\"é😀\"");

    let (outcome, _) = run(
        &Request::new("col-slice", "", "tuple(1, 2, 3)")
            .with_operand("start", "0")
            .with_operand("end", "2"),
        Limits::new(),
    );
    assert_answer_value_display(&outcome, "tuple", "tuple(1, 2)");

    let (outcome, _) = run(
        &Request::new("col-slice", "", "list(1, 2)")
            .with_operand("start", "2")
            .with_operand("end", "2"),
        Limits::new(),
    );
    assert_answer_value_display(&outcome, "list", "list()");

    // `start > end` with `end <= len` reports InvalidInterval.
    let (outcome, _) = run(
        &Request::new("col-slice", "", "list(1, 2)")
            .with_operand("start", "2")
            .with_operand("end", "1"),
        Limits::new(),
    );
    let err = error(&outcome);
    assert_fault(err, FaultKind::InvalidInterval, None);
    assert_eq!(frames(err), [("col-slice", 0)]);

    // `end > len` is checked BEFORE `start > end`, so both (0, 5) and (6, 5)
    // report Unsupported rather than InvalidInterval.
    for (input, start, end, op_index) in [
        ("list(1, 2)", "0", "5", 0),
        ("list(1, 2)", "6", "5", 0),
        ("list(1, 2)", "-1", "1", 1),
        ("list(1, 2)", "0", "1/2", 2),
        ("42", "0", "0", 0),
    ] {
        let (outcome, _) = run(
            &Request::new("col-slice", "", input)
                .with_operand("start", start)
                .with_operand("end", end),
            Limits::new(),
        );
        let err = error(&outcome);
        assert_fault(err, FaultKind::Unsupported, None);
        assert_eq!(frames(err), [("col-slice", op_index)]);
    }
}

#[test]
fn col_concat_joins_matching_sequences_and_rejects_mismatches() {
    let (outcome, _) = run(
        &Request::new("col-concat", "", "\"a;b\"").with_operand("right", "\"é\""),
        Limits::new(),
    );
    assert_answer_value_display(&outcome, "text", "\"a;bé\"");

    let (outcome, _) = run(
        &Request::new("col-concat", "", "list(1)").with_operand("right", "list(2)"),
        Limits::new(),
    );
    assert_answer_value_display(&outcome, "list", "list(1, 2)");

    let (outcome, _) = run(
        &Request::new("col-concat", "", "tuple(1)").with_operand("right", "tuple(2)"),
        Limits::new(),
    );
    assert_answer_value_display(&outcome, "tuple", "tuple(1, 2)");

    for (left, right) in [
        ("list(1)", "tuple(1)"),
        ("\"a\"", "list(\"b\")"),
        ("1", "2"),
    ] {
        let (outcome, _) = run(
            &Request::new("col-concat", "", left).with_operand("right", right),
            Limits::new(),
        );
        let err = error(&outcome);
        assert_fault(err, FaultKind::Unsupported, None);
        assert_eq!(frames(err), [("col-concat", 0)]);
    }
}

#[test]
fn col_equal_computes_three_valued_structural_equality() {
    for (left, right, expected) in [
        ("list(5)", "list(5)", Truth::True),
        ("list(5)", "tuple(5)", Truth::False),
        ("x", "y", Truth::Unknown),
        ("x", "x", Truth::True),
        ("record(b: 2, a: 1)", "record(a: 1, b: 2)", Truth::True),
        ("1", "\"1\"", Truth::False),
        ("1", "true", Truth::False),
        ("\"true\"", "true", Truth::False),
    ] {
        let (outcome, _) = run(
            &Request::new("col-equal", "", left).with_operand("right", right),
            Limits::new(),
        );
        assert_answer_truth(&outcome, expected);
    }

    // Stored Truth::Unknown compared with Truth::Unknown, Truth::True, and an
    // atom of another kind.
    let mut session = Session::new();
    define_in(
        &mut session,
        "u",
        Request::new("col-equal", "", "x").with_operand("right", "y"),
    );
    for (left, right, expected) in [
        ("u", "u", Truth::Unknown),
        ("u", "true", Truth::Unknown),
        ("u", "1", Truth::False),
    ] {
        let (outcome, _) = session_run(
            &mut session,
            Request::new("col-equal", "", left).with_operand("right", right),
            Limits::new(),
        );
        assert_answer_truth(&outcome, expected);
    }

    // Negative: missing `right` role and syntax error in input.
    let (outcome, _) = run(&Request::new("col-equal", "", "1"), Limits::new());
    let err = error(&outcome);
    assert_fault(err, FaultKind::Syntax, None);
    assert!(err.frames().is_empty());

    let (outcome, _) = run(
        &Request::new("col-equal", "", "[").with_operand("right", "1"),
        Limits::new(),
    );
    let err = error(&outcome);
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Syntax));
    assert_eq!(frames(err), [("col-equal", 0)]);
}

#[test]
fn col_field_reads_record_fields_and_validates_identifier_without_session_lookup() {
    let (outcome, _) = run(
        &Request::new("col-field", "", "record(z: 7, a: list(1, 2))").with_operand("field", "a"),
        Limits::new(),
    );
    assert_answer_value_display(&outcome, "list", "list(1, 2)");

    let keywords = "record(then: 1, pi: 2, i: 3, undefined: 4, true: 5, false: 6, list: 7)";
    for (name, expected) in [
        ("then", "1"),
        ("pi", "2"),
        ("i", "3"),
        ("undefined", "4"),
        ("true", "5"),
        ("false", "6"),
        ("list", "7"),
        ("  then  ", "1"),
    ] {
        let (outcome, _) = run(
            &Request::new("col-field", "", keywords).with_operand("field", name),
            Limits::new(),
        );
        assert_answer_term_text(&outcome, expected);
    }

    // Missing field and non-record target.
    for (input, field) in [("record(a: 1)", "missing"), ("list(1)", "a")] {
        let (outcome, _) = run(
            &Request::new("col-field", "", input).with_operand("field", field),
            Limits::new(),
        );
        let err = error(&outcome);
        assert_fault(err, FaultKind::Unsupported, None);
        assert_eq!(frames(err), [("col-field", 0)]);
    }

    // Invalid field identifiers fail with Fault(Syntax) and exact trimmed span at operand 1.
    for (raw, start, end) in [
        ("", 0, 0),
        ("\"a\"", 0, 3),
        ("1a", 0, 2),
        ("a-b", 0, 3),
        ("a b", 0, 3),
        ("  1a  ", 2, 4),
    ] {
        let (outcome, _) = run(
            &Request::new("col-field", "", "record(a: 1)").with_operand("field", raw),
            Limits::new(),
        );
        let err = error(&outcome);
        assert_fault(err, FaultKind::Syntax, Span::new(start, end));
        assert_eq!(frames(err), [("col-field", 1)]);
    }

    // Session binding with the same name as the field is never looked up.
    let mut session = Session::new();
    define_in(&mut session, "field", Request::new("eval", "", "99"));
    define_in(
        &mut session,
        "r",
        Request::new("literal", "", "record(field: 7)"),
    );
    let (outcome, _) = session_run(
        &mut session,
        Request::new("col-field", "", "r").with_operand("field", "field"),
        Limits::new(),
    );
    assert_answer_term_text(&outcome, "7");
}

#[test]
fn col_lookup_and_col_contains_handle_typed_map_keys() {
    let map = "map(\"é\": 3, 2: \"two\", true: 9)";
    let (outcome, _) = run(
        &Request::new("col-lookup", "", map).with_operand("key", "\"é\""),
        Limits::new(),
    );
    assert_answer_term_text(&outcome, "3");

    let (outcome, _) = run(
        &Request::new("col-lookup", "", map).with_operand("key", "2"),
        Limits::new(),
    );
    assert_answer_value_display(&outcome, "text", "\"two\"");

    let (outcome, _) = run(
        &Request::new("col-lookup", "", map).with_operand("key", "true"),
        Limits::new(),
    );
    assert_answer_term_text(&outcome, "9");

    let contains_map = "map(false: 0, -3: 1, \"x\": 2)";
    for (key, expected) in [
        ("false", Truth::True),
        ("-3", Truth::True),
        ("\"absent\"", Truth::False),
    ] {
        let (outcome, _) = run(
            &Request::new("col-contains", "", contains_map).with_operand("key", key),
            Limits::new(),
        );
        assert_answer_truth(&outcome, expected);
    }

    // Negative integers, large integers (2^100, -2^100), booleans, and strict
    // type separation (1 != "1" != true).
    const TWO_TO_100: &str = "1267650600228229401496703205376";
    let typed_map = format!(
        "map(1: \"int\", \"1\": \"str\", true: \"bool\", false: \"nope\", \
         -7: \"neg\", {TWO_TO_100}: \"big\", -{TWO_TO_100}: \"negbig\")"
    );
    for (key, expected) in [
        ("1", "\"int\""),
        ("\"1\"", "\"str\""),
        ("true", "\"bool\""),
        ("false", "\"nope\""),
        ("-7", "\"neg\""),
        (TWO_TO_100, "\"big\""),
        ("2^100", "\"big\""),
        ("-2^100", "\"negbig\""),
    ] {
        let (outcome, _) = run(
            &Request::new("col-lookup", "", &typed_map).with_operand("key", key),
            Limits::new(),
        );
        assert_answer_value_display(&outcome, "text", expected);

        let (outcome, _) = run(
            &Request::new("col-contains", "", &typed_map).with_operand("key", key),
            Limits::new(),
        );
        assert_answer_truth(&outcome, Truth::True);
    }

    let (outcome, _) = run(
        &Request::new("col-contains", "", "map(1: \"int\")").with_operand("key", "\"1\""),
        Limits::new(),
    );
    assert_answer_truth(&outcome, Truth::False);

    let (outcome, _) = run(
        &Request::new("col-contains", "", "map(1: \"int\")").with_operand("key", "true"),
        Limits::new(),
    );
    assert_answer_truth(&outcome, Truth::False);

    // Negative lookup and contains cases.
    for (op, input, key, op_index) in [
        ("col-lookup", "map(\"x\": 1)", "\"absent\"", 0),
        ("col-lookup", "map(1: 2)", "1/2", 1),
        ("col-lookup", "list(1)", "0", 0),
        ("col-contains", "record(a: 1)", "\"a\"", 0),
        ("col-contains", "map(1: 2)", "list()", 1),
    ] {
        let (outcome, _) = run(
            &Request::new(op, "", input).with_operand("key", key),
            Limits::new(),
        );
        let err = error(&outcome);
        assert_fault(err, FaultKind::Unsupported, None);
        assert_eq!(frames(err), [(op, op_index)]);
    }

    // Truth::Unknown key fails with Unsupported at operand 1.
    let mut session = Session::new();
    define_in(
        &mut session,
        "u",
        Request::new("col-equal", "", "x").with_operand("right", "y"),
    );
    for op in ["col-lookup", "col-contains"] {
        let (outcome, _) = session_run(
            &mut session,
            Request::new(op, "", "map(true: 1)").with_operand("key", "u"),
            Limits::new(),
        );
        let err = error(&outcome);
        assert_fault(err, FaultKind::Unsupported, None);
        assert_eq!(frames(err), [(op, 1)]);
    }
}

// ---------------------------------------------------------------------------
// 3. literal positive, negative, comparison, and extra co-signed edge cases

#[test]
fn literal_evaluates_collections_bound_values_empty_tuple_conditioned_elements_and_errors() {
    // Positive collection literals.
    let (outcome, _) = run(&Request::new("literal", "", "[1, 2]"), Limits::new());
    assert_answer_value_display(&outcome, "list", "list(1, 2)");

    let (outcome, _) = run(
        &Request::new("literal", "", "record(a: true)"),
        Limits::new(),
    );
    assert_answer_value_display(&outcome, "record", "record(a: true)");

    let (outcome, _) = run(&Request::new("literal", "", "map(2: \"é\")"), Limits::new());
    assert_answer_value_display(&outcome, "map", "map(2: \"é\")");

    // Empty tuple literal `()`.
    let (outcome, _) = run(&Request::new("literal", "", "()"), Limits::new());
    let Answer::Tuple(val) = answer(&outcome) else {
        panic!("expected Answer::Tuple, got {:?}", answer(&outcome));
    };
    assert_eq!(val.as_tuple().expect("tuple payload").len(), 0);
    assert_eq!(line(&outcome), "answer\t0\t0\t0\ttuple\ttuple()\t-\t-\n");

    // Term results write `value` lines; compare `literal`, `simplify`, and `eval`.
    for (input, expected_text) in [("x + 1", "1 + x"), ("unknown", "unknown")] {
        let (lit_out, _) = run(&Request::new("literal", "", input), Limits::new());
        let (simp_out, _) = run(&Request::new("simplify", "", input), Limits::new());
        let (eval_out, _) = run(&Request::new("eval", "", input), Limits::new());
        assert_eq!(line(&lit_out), format!("value\t0\t0\t0\t{expected_text}\n"));
        assert_eq!(line(&lit_out), line(&simp_out));
        assert_fault(error(&eval_out), FaultKind::UnknownSymbol, None);
    }
    let (lit_true, _) = run(&Request::new("literal", "", "true"), Limits::new());
    let (simp_true, _) = run(&Request::new("simplify", "", "true"), Limits::new());
    let (eval_true, _) = run(&Request::new("eval", "", "true"), Limits::new());
    assert_answer_truth(&lit_true, Truth::True);
    assert_eq!(line(&lit_true), "answer\t0\t0\t0\ttruth\ttrue\t-\t-\n");
    assert_eq!(line(&simp_true), "value\t0\t0\t0\ttrue\n");
    assert_fault(error(&eval_true), FaultKind::UnknownSymbol, None);

    // Bare bound names in a session preserve exact stored kinds, while `true`
    // and `false` always stay truth values even if a session binds `true = 5`
    // and `false = 5`.
    let mut session = Session::new();
    define_in(
        &mut session,
        "rf",
        Request::new("rat-diff", "x", "1/(x + 1)"),
    );
    define_in(&mut session, "fac", Request::new("factor", "x", "x^2 - 1"));
    define_in(
        &mut session,
        "sqf",
        Request::new("squarefree", "x", "(x - 1)^2*(x + 1)"),
    );
    define_in(&mut session, "r", Request::new("literal", "", "[1, 2]"));
    define_in(&mut session, "true", Request::new("eval", "", "5"));
    define_in(&mut session, "false", Request::new("eval", "", "5"));

    let (outcome, _) = session_run(
        &mut session,
        Request::new("literal", "", "rf"),
        Limits::new(),
    );
    assert!(matches!(answer(&outcome), Answer::RationalFunction(_)));

    let (outcome, _) = session_run(
        &mut session,
        Request::new("literal", "", "fac"),
        Limits::new(),
    );
    assert!(matches!(answer(&outcome), Answer::Factorization(_)));

    let (outcome, _) = session_run(
        &mut session,
        Request::new("literal", "", "sqf"),
        Limits::new(),
    );
    assert!(matches!(answer(&outcome), Answer::Squarefree(_)));

    let (outcome, _) = session_run(
        &mut session,
        Request::new("literal", "", "r"),
        Limits::new(),
    );
    assert!(matches!(answer(&outcome), Answer::List(_)));

    for name in ["rf", "fac", "sqf", "r"] {
        let (literal, _) = session_run(
            &mut session,
            Request::new("literal", "", name),
            Limits::new(),
        );
        let (stored, _) = session_run(
            &mut session,
            Request::new("session-get", "", "").with_operand("name", name),
            Limits::new(),
        );
        assert_eq!(line(&literal), line(&stored), "{name}");
    }

    let (outcome, _) = session_run(
        &mut session,
        Request::new("literal", "", "true"),
        Limits::new(),
    );
    assert_answer_truth(&outcome, Truth::True);

    let (outcome, _) = session_run(
        &mut session,
        Request::new("literal", "", "false"),
        Limits::new(),
    );
    assert_answer_truth(&outcome, Truth::False);

    let (outcome, _) = session_run(
        &mut session,
        Request::new("literal", "", "[true, false]"),
        Limits::new(),
    );
    assert_answer_value_display(&outcome, "list", "list(true, false)");

    // Parenthesized bound list `(r)` fails as an expression.
    let (outcome, _) = session_run(
        &mut session,
        Request::new("literal", "", "(r)"),
        Limits::new(),
    );
    assert_fault(error(&outcome), FaultKind::Unsupported, None);

    // `session-set` with `operation=literal` writes a `committed` line and
    // stores the value for later retrieval.
    let set_req = Request::new("session-set", "", "record(a: r, b: true)")
        .with_operand("name", "saved")
        .with_operand("operation", "literal");
    let (committed, _) = session_run(&mut session, set_req, Limits::new());
    let committed_line = line(&committed);
    let cols = fields(&committed_line);
    assert_eq!(cols[0], "committed");
    assert_eq!(cols[5], "record");
    assert_eq!(cols[6], "record(a: list(1, 2), b: true)");

    let (fetched, _) = session_run(
        &mut session,
        Request::new("literal", "", "saved"),
        Limits::new(),
    );
    assert_answer_value_display(&fetched, "record", "record(a: list(1, 2), b: true)");

    // Conditioned FunctionValue inside a collection: `literal [f]` hides
    // element conditions in the collection line (`-`, `-`), while `col-elem`
    // extracts the original FunctionValue with its `x != 0` condition intact.
    let mut cond_session = Session::new();
    define_in(
        &mut cond_session,
        "f",
        Request::new("fexpr", "x", "0*log(x)"),
    );
    let (list_out, _) = session_run(
        &mut cond_session,
        Request::new("literal", "", "[f]"),
        Limits::new(),
    );
    assert_eq!(line(&list_out), "answer\t0\t1\t0\tlist\tlist(0)\t-\t-\n");
    let (elem_out, _) = session_run(
        &mut cond_session,
        Request::new("col-elem", "", "[f]").with_operand("position", "0"),
        Limits::new(),
    );
    assert!(matches!(answer(&elem_out), Answer::FunctionValue(_)));
    let elem_line = line(&elem_out);
    let elem_cols = fields(&elem_line);
    assert_eq!(elem_cols[4], "function-value");
    assert_eq!(elem_cols[5], "0");
    assert_eq!(elem_cols[6], "x != 0");

    // `literal "[x/y]"` under `max_depth = 3` reports Depth with span `1..4`.
    let (depth_out, _) = run(
        &Request::new("literal", "", "[x/y]"),
        Limits::new().with_max_depth(3),
    );
    let depth_err = error(&depth_out);
    assert_limit(depth_err, LimitField::Depth);
    assert_eq!(depth_err.span(), Span::new(1, 4));
    assert_eq!(frames(depth_err), [("literal", 0)]);

    // Negative literal cases.
    let (outcome, _) = run(&Request::new("literal", "", "true+1"), Limits::new());
    assert_eq!(
        error(&outcome).kind(),
        ErrorKind::Fault(FaultKind::Unsupported)
    );
    assert_eq!(frames(error(&outcome)), [("literal", 0)]);

    for bad in ["[", ""] {
        let (outcome, _) = run(&Request::new("literal", "", bad), Limits::new());
        assert_eq!(error(&outcome).kind(), ErrorKind::Fault(FaultKind::Syntax));
        assert_eq!(frames(error(&outcome)), [("literal", 0)]);
    }

    let (outcome, _) = run(
        &Request::new("literal", "", "1").with_operand("extra", "2"),
        Limits::new(),
    );
    assert_fault(error(&outcome), FaultKind::Unsupported, None);
    assert_eq!(frames(error(&outcome)), [("literal", 1)]);
}

// ---------------------------------------------------------------------------
// 4. Session-bound operands and immediate unbound bare-name rejection

#[test]
fn session_operands_and_unbound_bare_names_follow_reading_order() {
    let mut session = Session::new();
    define_in(
        &mut session,
        "xs",
        Request::new("literal", "", "[10, 20, 30]"),
    );
    define_in(&mut session, "ys", Request::new("literal", "", "[40]"));
    define_in(&mut session, "idx", Request::new("eval", "", "1"));
    define_in(&mut session, "end_idx", Request::new("eval", "", "3"));
    define_in(
        &mut session,
        "rec",
        Request::new("literal", "", "record(a: 7)"),
    );
    define_in(
        &mut session,
        "mp",
        Request::new("literal", "", "map(\"k\": 9)"),
    );
    define_in(&mut session, "mk", Request::new("literal", "", "\"k\""));
    define_in(&mut session, "sym_a", Request::new("simplify", "", "x"));

    // By-name invocation of all 9 operations.
    let (out, _) = session_run(
        &mut session,
        Request::new("col-len", "", "xs"),
        Limits::new(),
    );
    assert_answer_term_text(&out, "3");

    let (out, _) = session_run(
        &mut session,
        Request::new("col-elem", "", "xs").with_operand("position", "idx"),
        Limits::new(),
    );
    assert_answer_term_text(&out, "20");

    let (out, _) = session_run(
        &mut session,
        Request::new("col-slice", "", "xs")
            .with_operand("start", "idx")
            .with_operand("end", "end_idx"),
        Limits::new(),
    );
    assert_answer_value_display(&out, "list", "list(20, 30)");

    let (out, _) = session_run(
        &mut session,
        Request::new("col-concat", "", "xs").with_operand("right", "ys"),
        Limits::new(),
    );
    assert_answer_value_display(&out, "list", "list(10, 20, 30, 40)");

    let (out, _) = session_run(
        &mut session,
        Request::new("col-equal", "", "xs").with_operand("right", "xs"),
        Limits::new(),
    );
    assert_answer_truth(&out, Truth::True);

    let (out, _) = session_run(
        &mut session,
        Request::new("col-field", "", "rec").with_operand("field", "a"),
        Limits::new(),
    );
    assert_answer_term_text(&out, "7");

    let (out, _) = session_run(
        &mut session,
        Request::new("col-lookup", "", "mp").with_operand("key", "mk"),
        Limits::new(),
    );
    assert_answer_term_text(&out, "9");

    let (out, _) = session_run(
        &mut session,
        Request::new("col-contains", "", "mp").with_operand("key", "mk"),
        Limits::new(),
    );
    assert_answer_truth(&out, Truth::True);

    let (out, _) = session_run(
        &mut session,
        Request::new("literal", "", "rec"),
        Limits::new(),
    );
    assert_answer_value_display(&out, "record", "record(a: 7)");

    // Immediate UnknownSymbol without span at exact operand index in stateless
    // execute, an empty Session, and a non-empty Session, across all 13
    // `literal_input` operands of the collection commands that require a bound
    // symbol.
    let mut empty_session = Session::new();
    let unbound_cases: [(&str, Request, u64); 15] = [
        ("col-len", Request::new("col-len", "", "missing"), 0),
        ("col-len", Request::new("col-len", "", "  missing  "), 0),
        ("col-len", Request::new("col-len", "", "\tmissing\n"), 0),
        (
            "col-elem",
            Request::new("col-elem", "", "missing").with_operand("position", "0"),
            0,
        ),
        (
            "col-elem",
            Request::new("col-elem", "", "1").with_operand("position", "missing"),
            1,
        ),
        (
            "col-slice",
            Request::new("col-slice", "", "missing")
                .with_operand("start", "0")
                .with_operand("end", "1"),
            0,
        ),
        (
            "col-slice",
            Request::new("col-slice", "", "list(1)")
                .with_operand("start", "missing")
                .with_operand("end", "1"),
            1,
        ),
        (
            "col-slice",
            Request::new("col-slice", "", "list(1)")
                .with_operand("start", "0")
                .with_operand("end", "missing"),
            2,
        ),
        (
            "col-concat",
            Request::new("col-concat", "", "missing").with_operand("right", "1 +"),
            0,
        ),
        (
            "col-concat",
            Request::new("col-concat", "", "list(1)").with_operand("right", "missing"),
            1,
        ),
        (
            "col-field",
            Request::new("col-field", "", "missing").with_operand("field", "a"),
            0,
        ),
        (
            "col-lookup",
            Request::new("col-lookup", "", "missing").with_operand("key", "1"),
            0,
        ),
        (
            "col-lookup",
            Request::new("col-lookup", "", "map(1: 2)").with_operand("key", "missing"),
            1,
        ),
        (
            "col-contains",
            Request::new("col-contains", "", "missing").with_operand("key", "1"),
            0,
        ),
        (
            "col-contains",
            Request::new("col-contains", "", "map(1: 2)").with_operand("key", "missing"),
            1,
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

        let (session_out, _) = session_run(&mut session, req, Limits::new());
        let err = error(&session_out);
        assert_fault(err, FaultKind::UnknownSymbol, None);
        assert_eq!(frames(err), [(op, op_index)]);
    }

    // Session-bound map lookup with unbound bare key name.
    let (out, _) = session_run(
        &mut session,
        Request::new("col-lookup", "", "mp").with_operand("key", "missing"),
        Limits::new(),
    );
    let err = error(&out);
    assert_fault(err, FaultKind::UnknownSymbol, None);
    assert_eq!(frames(err), [("col-lookup", 1)]);

    // Stateless `col-len missing` under `max_depth = 0` fails with Depth and 0 work.
    let (out, ctx) = run(
        &Request::new("col-len", "", "missing"),
        Limits::new().with_max_depth(0),
    );
    assert_limit(error(&out), LimitField::Depth);
    assert_eq!(ctx.work_used(), 0);

    // Any-value operands preserve unbound bare symbols as Term symbols.
    let (out, _) = run(
        &Request::new("col-equal", "", "x").with_operand("right", "y"),
        Limits::new(),
    );
    assert_answer_truth(&out, Truth::Unknown);

    let (out, _) = run(
        &Request::new("col-equal", "", "missing").with_operand("right", "1 +"),
        Limits::new(),
    );
    let err = error(&out);
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Syntax));
    assert_eq!(frames(err), [("col-equal", 1)]);

    let (out, _) = run(&Request::new("literal", "", "z"), Limits::new());
    assert_answer_term_text(&out, "z");

    // Parenthesized unbound name, truth literals, and a bound symbol holding
    // `Term::symbol("x")` fail with Unsupported rather than UnknownSymbol.
    for input in ["(missing)", "true", "false"] {
        let (out, _) = run(&Request::new("col-len", "", input), Limits::new());
        let err = error(&out);
        assert_fault(err, FaultKind::Unsupported, None);
        assert_eq!(frames(err), [("col-len", 0)]);
    }

    let (out, _) = session_run(
        &mut session,
        Request::new("col-len", "", "sym_a"),
        Limits::new(),
    );
    let err = error(&out);
    assert_fault(err, FaultKind::Unsupported, None);
    assert_eq!(frames(err), [("col-len", 0)]);
}

// ---------------------------------------------------------------------------
// 5. Parenthesized six forms and embedded bound-value depth exclusion

#[test]
fn parenthesized_names_evaluate_as_expressions_and_embedded_values_skip_max_depth() {
    let mut session = Session::new();
    define_in(&mut session, "r", Request::new("literal", "", "list(1, 2)"));
    define_in(&mut session, "n", Request::new("eval", "", "5"));

    // Unparenthesized slot copies the whole collection value.
    let (out, _) = session_run(
        &mut session,
        Request::new("literal", "", "list(r)"),
        Limits::new(),
    );
    assert_answer_value_display(&out, "list", "list(list(1, 2))");

    // All six parenthesized forms evaluate the name as an expression:
    // list binding fails with Unsupported; numeric binding yields 5.
    let forms = [
        ("list((r))", "list((n))", "list", "list(5)"),
        ("[(r)]", "[(n)]", "list", "list(5)"),
        ("((r))", "((n))", "term", "5"),
        ("record(a: (r))", "record(a: (n))", "record", "record(a: 5)"),
        ("list( ( r ) )", "list( ( n ) )", "list", "list(5)"),
        ("[ ( r ) ]", "[ ( n ) ]", "list", "list(5)"),
        ("(r)", "(n)", "term", "5"),
    ];
    for (for_list, for_num, kind, expected) in forms {
        let (list_out, _) = session_run(
            &mut session,
            Request::new("literal", "", for_list),
            Limits::new(),
        );
        assert_fault(error(&list_out), FaultKind::Unsupported, None);

        let (num_out, _) = session_run(
            &mut session,
            Request::new("literal", "", for_num),
            Limits::new(),
        );
        if kind == "term" {
            assert_answer_term_text(&num_out, expected);
        } else {
            assert_answer_value_display(&num_out, kind, expected);
        }
    }

    // Build a bound list `d` nested 12 levels deep, then embed it in `list(d)`
    // under `max_depth = 3`: the embedded bound value does not count toward
    // `max_depth`.
    define_in(&mut session, "d", Request::new("literal", "", "list()"));
    for _ in 0..12 {
        define_in(&mut session, "d", Request::new("literal", "", "list(d)"));
    }
    let (out, _) = session_run(
        &mut session,
        Request::new("literal", "", "list(d)"),
        Limits::new().with_max_depth(3),
    );
    assert!(matches!(answer(&out), Answer::List(_)));
}

// ---------------------------------------------------------------------------
// 6. Ported binding, shadowing, and position validation rules

#[test]
fn ported_collection_binding_and_position_rules() {
    // Unbound symbol inside a container literal stays a symbol term.
    let (out, _) = run(&Request::new("literal", "", "list(z)"), Limits::new());
    assert_answer_value_display(&out, "list", "list(z)");

    // `list` and `tuple` remain ordinary binding names alongside constructor syntax.
    let mut session = Session::new();
    define_in(&mut session, "r", Request::new("literal", "", "list(1, 2)"));
    for input in ["[r + 1]", "r + 1"] {
        let (out, _) = session_run(
            &mut session,
            Request::new("literal", "", input),
            Limits::new(),
        );
        let err = error(&out);
        assert_fault(err, FaultKind::Unsupported, None);
        assert_eq!(frames(err), [("literal", 0)], "input={input}");
    }

    define_in(&mut session, "list", Request::new("eval", "", "3"));
    define_in(&mut session, "tuple", Request::new("eval", "", "4"));
    let (out, _) = session_run(
        &mut session,
        Request::new("literal", "", "list(list, tuple(tuple), list + 1)"),
        Limits::new(),
    );
    assert_answer_value_display(&out, "list", "list(3, tuple(4), 4)");

    // Bare symbol errors vs compound expression errors.
    let (out, _) = session_run(
        &mut session,
        Request::new("col-elem", "", "1").with_operand("position", "x"),
        Limits::new(),
    );
    let err = error(&out);
    assert_fault(err, FaultKind::UnknownSymbol, None);
    assert_eq!(frames(err), [("col-elem", 1)]);

    let (out, _) = session_run(
        &mut session,
        Request::new("col-len", "", "x"),
        Limits::new(),
    );
    let err = error(&out);
    assert_fault(err, FaultKind::UnknownSymbol, None);
    assert_eq!(frames(err), [("col-len", 0)]);

    let (out, _) = session_run(
        &mut session,
        Request::new("col-len", "", "x + 1"),
        Limits::new(),
    );
    let err = error(&out);
    assert_fault(err, FaultKind::Unsupported, None);
    assert_eq!(frames(err), [("col-len", 0)]);

    // Position checks: sequence kind checked before position; large integers
    // never truncate to small indices.
    define_in(
        &mut session,
        "L",
        Request::new("literal", "", "list(5, 7, \"a\")"),
    );

    let (out, _) = session_run(
        &mut session,
        Request::new("col-elem", "", "1").with_operand("position", "1/2"),
        Limits::new(),
    );
    let err = error(&out);
    assert_fault(err, FaultKind::Unsupported, None);
    assert_eq!(frames(err), [("col-elem", 0)]);

    for bad_pos in ["1/2", "2^64", "2^200", "L", "\"1\""] {
        let (out, _) = session_run(
            &mut session,
            Request::new("col-elem", "", "L").with_operand("position", bad_pos),
            Limits::new(),
        );
        let err = error(&out);
        assert_fault(err, FaultKind::Unsupported, None);
        assert_eq!(frames(err), [("col-elem", 1)], "pos={bad_pos}");
    }

    for (start, end, op_index) in [("-1", "1", 1), ("0", "1/3", 2)] {
        let (out, _) = session_run(
            &mut session,
            Request::new("col-slice", "", "L")
                .with_operand("start", start)
                .with_operand("end", end),
            Limits::new(),
        );
        let err = error(&out);
        assert_fault(err, FaultKind::Unsupported, None);
        assert_eq!(frames(err), [("col-slice", op_index)]);
    }
}

#[test]
fn call_expression_literal_depth_error_after_replacement_has_no_span() {
    let mut session = Session::new();
    // `sin(sin(sin(y)))` has term depth 4; written in the place of `t` in
    // `derivative(t, y, 1)` it gives a term of depth 5. The call then binds
    // `y_`, since the value has the symbol `y`, and needs no `substitute`,
    // since the text writes no `y` there. Wrapping the call in `[...]` reaches
    // total depth 6. Under `max_depth = 5` the call is built, and literal
    // building reports Depth without a source span.
    define_in(
        &mut session,
        "t",
        Request::new("simplify", "", "sin(sin(sin(y)))"),
    );

    let (fail_out, _) = session_run(
        &mut session,
        Request::new("literal", "", "[derivative(t, y, 1)]"),
        Limits::new().with_max_depth(5),
    );
    let err = error(&fail_out);
    assert_limit(err, LimitField::Depth);
    assert!(
        err.span().is_none(),
        "depth error of a value with a bound name must not have a source span: {:?}",
        err.span()
    );
    assert_eq!(frames(err), [("literal", 0)]);

    let (ok_out, _) = session_run(
        &mut session,
        Request::new("literal", "", "[derivative(t, y, 1)]"),
        Limits::new().with_max_depth(6),
    );
    assert!(matches!(answer(&ok_out), Answer::List(_)));
}

// ---------------------------------------------------------------------------
// 7. Unicode formatting/control characters, determinism, and output bounds

#[test]
fn unicode_formatting_and_control_characters_serialize_and_round_trip() {
    let input = "\"\u{202E}\u{2028}\u{200B}\\u{85}\"";
    let expected_display = "\"\u{202E}\u{2028}\u{200B}\\u{85}\"";

    // Stateless `answer` line.
    let (outcome, _) = run(&Request::new("literal", "", input), Limits::new());
    let Answer::Text(original) = answer(&outcome) else {
        panic!("expected Answer::Text");
    };
    let rendered = line(&outcome);
    assert!(!rendered.contains('\u{0085}'));
    assert!(
        rendered
            .chars()
            .all(|ch| ch == '\t' || ch == '\n' || !ch.is_control()),
        "raw control character found in line: {rendered:?}"
    );
    let cols = fields(&rendered);
    assert_eq!(cols[0], "answer");
    assert_eq!(cols[4], "text");
    assert_eq!(cols[5], expected_display);
    let mut ctx = context(wide());
    let reparsed = parse_literal(cols[5], &mut ctx).expect("reparse display text");
    assert!(original.stored_eq(&reparsed, &mut ctx).unwrap());

    // Session `committed` line.
    let mut session = Session::new();
    let (committed, _) = session_run(
        &mut session,
        Request::new("session-set", "", input)
            .with_operand("name", "u")
            .with_operand("operation", "literal"),
        Limits::new(),
    );
    let rendered = line(&committed);
    assert!(!rendered.contains('\u{0085}'));
    assert!(
        rendered
            .chars()
            .all(|ch| ch == '\t' || ch == '\n' || !ch.is_control()),
        "raw control character found in committed line: {rendered:?}"
    );
    let cols = fields(&rendered);
    assert_eq!(cols[0], "committed");
    assert_eq!(cols[5], "text");
    assert_eq!(cols[6], expected_display);
    let reparsed = parse_literal(cols[6], &mut ctx).expect("reparse committed display text");
    assert!(original.stored_eq(&reparsed, &mut ctx).unwrap());
}

#[test]
fn collection_and_truth_answers_serialize_deterministically_within_output_bounds() {
    // Determinism across repeated runs and scrambled key construction orders.
    let pairs = [
        (
            Request::new("literal", "", "record(z: 1, a: 2, m: list(3, 4))"),
            Request::new("literal", "", "record(a: 2, m: list(3, 4), z: 1)"),
        ),
        (
            Request::new("literal", "", "map(\"b\": 1, 2: 3, false: 4)"),
            Request::new("literal", "", "map(false: 4, 2: 3, \"b\": 1)"),
        ),
    ];
    for (left_req, right_req) in pairs {
        let (left_a, _) = run(&left_req, Limits::new());
        let (left_b, _) = run(&left_req, Limits::new());
        let (right_a, _) = run(&right_req, Limits::new());
        let bytes_a = line(&left_a).into_bytes();
        let bytes_b = line(&left_b).into_bytes();
        let bytes_r = line(&right_a).into_bytes();
        assert_eq!(bytes_a, bytes_b);
        assert_eq!(bytes_a, bytes_r);
    }

    // Exact and exact - 1 max_output_bytes on all five new Answer variants
    // (Truth, Text, Tuple, Record, Map), both stateless and committed.
    let cases = [
        (
            "truth",
            Request::new("col-equal", "", "1").with_operand("right", "1"),
        ),
        ("text", Request::new("literal", "", "\"aé😀\"")),
        ("tuple", Request::new("literal", "", "tuple(1, \"x\")")),
        (
            "record",
            Request::new("literal", "", "record(a: 1, b: true)"),
        ),
        (
            "map",
            Request::new("literal", "", "map(1: \"one\", false: 2)"),
        ),
    ];

    let mut session = Session::new();
    for (label, req) in cases {
        let (outcome, _) = run(&req, Limits::new());
        let full = serialize(&outcome, &mut context(wide())).expect("full stateless line");
        let exact = full.len() as u64;

        let mut ok_ctx = context(Limits::new().with_max_output_bytes(exact));
        let ok_bytes = serialize(&outcome, &mut ok_ctx).expect("exact output bytes must pass");
        assert_eq!(ok_bytes, full, "{label} stateless exact");
        assert_eq!(ok_ctx.retained(), Storage::ZERO);

        let mut fail_ctx = context(Limits::new().with_max_output_bytes(exact - 1));
        let err = serialize(&outcome, &mut fail_ctx).expect_err("exact - 1 must fail");
        assert_limit(&err, LimitField::OutputBytes);
        assert_eq!(fail_ctx.retained(), Storage::ZERO);

        // Same check for committed session-set lines.
        let mut set_req = Request::new("session-set", "", &req.input)
            .with_operand("name", label)
            .with_operand("operation", &req.operation);
        set_req.operands.extend_from_slice(&req.operands);
        let (committed, _) = session_run(&mut session, set_req, Limits::new());
        let full_c = serialize(&committed, &mut context(wide())).expect("full committed line");
        let exact_c = full_c.len() as u64;

        let mut ok_c = context(Limits::new().with_max_output_bytes(exact_c));
        let ok_c_bytes = serialize(&committed, &mut ok_c).expect("exact committed bytes must pass");
        assert_eq!(ok_c_bytes, full_c, "{label} committed exact");
        assert_eq!(ok_c.retained(), Storage::ZERO);

        let mut fail_c = context(Limits::new().with_max_output_bytes(exact_c - 1));
        let err_c = serialize(&committed, &mut fail_c).expect_err("exact - 1 committed must fail");
        assert_limit(&err_c, LimitField::OutputBytes);
        assert_eq!(fail_c.retained(), Storage::ZERO);
    }
}

// ---------------------------------------------------------------------------
// 8. Value-model registry and checked construction invariants

#[test]
fn collection_and_truth_values_use_checked_construction_and_registry() {
    let mut ctx = context(wide());
    let one = Value::from_term(
        Term::number(Rational::from(1_i64), &mut ctx).unwrap(),
        &mut ctx,
    )
    .unwrap();
    let two = Value::from_term(
        Term::number(Rational::from(2_i64), &mut ctx).unwrap(),
        &mut ctx,
    )
    .unwrap();

    let expected: [(&str, Request, Value); 6] = [
        (
            "truth",
            Request::new("col-equal", "", "1").with_operand("right", "1"),
            Value::from_truth(Truth::True, &mut ctx).unwrap(),
        ),
        (
            "text",
            Request::new("literal", "", "\"hi\""),
            Value::from_text(Text::new("hi", &mut ctx).unwrap(), &mut ctx).unwrap(),
        ),
        (
            "list",
            Request::new("literal", "", "[1, 2]"),
            Value::from_list(
                List::from_values(&[one.clone(), two.clone()], &mut ctx).unwrap(),
                &mut ctx,
            )
            .unwrap(),
        ),
        (
            "tuple",
            Request::new("literal", "", "tuple(1, 2)"),
            Value::from_tuple(
                Tuple::from_values(&[one.clone(), two.clone()], &mut ctx).unwrap(),
                &mut ctx,
            )
            .unwrap(),
        ),
        (
            "record",
            Request::new("literal", "", "record(a: 1)"),
            Value::from_record(
                Record::from_entries(&[("a".to_owned(), one)], &mut ctx).unwrap(),
                &mut ctx,
            )
            .unwrap(),
        ),
        (
            "map",
            Request::new("literal", "", "map(1: 2)"),
            Value::from_map(
                Map::from_entries(&[(MapKey::Integer(Integer::from(1_i64)), two)], &mut ctx)
                    .unwrap(),
                &mut ctx,
            )
            .unwrap(),
        ),
    ];

    let mut session = Session::new();
    for (kind_name, req, made) in expected {
        define_in(&mut session, kind_name, req);
        let stored = session
            .get(kind_name, session.version(), &mut ctx)
            .unwrap()
            .unwrap();
        let registered = find_kind(kind_name).expect("kind registered in VALUE_KINDS");
        assert_eq!(stored.descriptor(), registered);
        assert_eq!(stored.kind_id(), registered.id());
        assert_eq!(stored.kind_tag(), registered.tag());
        assert_eq!(stored.storage(), made.storage());
        assert!(stored.stored_eq(&made, &mut ctx).unwrap());
    }

    // KindDescriptor::extension rejects built-in tags 0x00..=0x5F and built-in names.
    for tag in 0x00_u8..=0x5F_u8 {
        let err = KindDescriptor::extension("custom-ext", tag, false)
            .expect_err("built-in tag range must be rejected");
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::InvalidEncoding));
    }
    for builtin in ["truth", "text", "list", "tuple", "record", "map"] {
        let err = KindDescriptor::extension(builtin, 0x60, false)
            .expect_err("built-in name must be rejected");
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::InvalidBinding));
    }

    // Verify docs/architecture.md collection row names the collection commands
    // and leaves the value-model row intact.
    let collection_row = ARCHITECTURE
        .lines()
        .find(|line| line.starts_with("| Collection values and controlled iteration:"))
        .expect("collection values architecture row");
    assert!(collection_row.contains("the collection commands"));

    let value_model_row = ARCHITECTURE
        .lines()
        .find(|line| line.starts_with("| Value model:"))
        .expect("value model architecture row");
    assert!(value_model_row.contains("extensible value-kind registry"));
}

// ---------------------------------------------------------------------------
// 9. Pinned resource, cancellation, rollback, and deadline tests

#[test]
fn pre_charge_malformed_string_and_eval_token_respect_first_charge_point() {
    // Under a pre-cancelled flag: `"a` fails before the first charge point with
    // Syntax and span 0..2; `["a` charges `[` first and stops with Cancelled.
    for op in ["literal", "col-len"] {
        let flag = CancelFlag::new();
        flag.cancel();
        let mut ctx = Context::new(Limits::new(), flag);
        let outcome = execute(&Request::new(op, "", "\"a"), &mut ctx);
        let err = error(&outcome);
        assert_fault(err, FaultKind::Syntax, Span::new(0, 2));
        assert_eq!(frames(err), [(op, 0)]);
        assert_eq!(ctx.work_used(), 0);
        assert_eq!(ctx.retained(), Storage::ZERO);

        let flag = CancelFlag::new();
        flag.cancel();
        let mut ctx = Context::new(Limits::new(), flag);
        let outcome = execute(&Request::new(op, "", "[\"a"), &mut ctx);
        assert_eq!(error(&outcome).kind(), ErrorKind::Cancelled);
        assert_eq!(ctx.retained(), Storage::ZERO);
        assert_eq!(
            serialize(&outcome, &mut ctx).unwrap_err().kind(),
            ErrorKind::Cancelled
        );
    }

    // Under an expired injected clock: `"a` still fails pre-charge with Syntax
    // and span 0..2; `["a` stops at the first charge point with DeadlineExceeded.
    for op in ["literal", "col-len"] {
        let probe = CountingProbe::never();
        let clock = FakeClock::at(10);
        let mut ctx = observed(Limits::new(), clock, &probe).with_deadline(10);
        let outcome = execute(&Request::new(op, "", "\"a"), &mut ctx);
        let err = error(&outcome);
        assert_fault(err, FaultKind::Syntax, Span::new(0, 2));
        assert_eq!(frames(err), [(op, 0)]);
        assert_eq!(ctx.work_used(), 0);
        assert_eq!(ctx.retained(), Storage::ZERO);

        let clock = FakeClock::at(10);
        let mut ctx = observed(Limits::new(), clock, &probe).with_deadline(10);
        let outcome = execute(&Request::new(op, "", "[\"a"), &mut ctx);
        assert_eq!(error(&outcome).kind(), ErrorKind::DeadlineExceeded);
        assert_eq!(ctx.retained(), Storage::ZERO);
        assert_eq!(
            serialize(&outcome, &mut ctx).unwrap_err().kind(),
            ErrorKind::DeadlineExceeded
        );
    }

    // `eval` under a pre-cancelled flag: `=1` charges `=` and stops with
    // Cancelled; `@` is unrecognized by the lexer and fails pre-charge with
    // Syntax at span 0..1 and 0 work.
    let flag = CancelFlag::new();
    flag.cancel();
    let mut ctx = Context::new(Limits::new(), flag);
    let outcome = execute(&Request::new("eval", "", "=1"), &mut ctx);
    assert_eq!(error(&outcome).kind(), ErrorKind::Cancelled);
    assert_eq!(ctx.retained(), Storage::ZERO);

    let flag = CancelFlag::new();
    flag.cancel();
    let mut ctx = Context::new(Limits::new(), flag);
    let outcome = execute(&Request::new("eval", "", "@"), &mut ctx);
    let err = error(&outcome);
    assert_fault(err, FaultKind::Syntax, Span::new(0, 1));
    assert_eq!(ctx.work_used(), 0);
    assert_eq!(ctx.retained(), Storage::ZERO);
}

#[test]
fn collection_and_literal_commands_observe_limits_and_cancellation_at_every_charge_point() {
    let stateless_cases: [(&str, Request); 9] = [
        (
            "col-len",
            Request::new("col-len", "", "list(1, \"aé\", true)"),
        ),
        (
            "col-elem",
            Request::new("col-elem", "", "list(5, 7, \"aé\")").with_operand("position", "2"),
        ),
        (
            "col-slice",
            Request::new("col-slice", "", "list(1, 2, 3, 4)")
                .with_operand("start", "1")
                .with_operand("end", "3"),
        ),
        (
            "col-concat",
            Request::new("col-concat", "", "list(1, 2)").with_operand("right", "list(3, \"x\")"),
        ),
        (
            "col-equal",
            Request::new("col-equal", "", "record(a: list(1, true), b: \"x\")")
                .with_operand("right", "record(b: \"x\", a: list(1, true))"),
        ),
        (
            "col-field",
            Request::new("col-field", "", "record(z: 7, a: list(1, 2))").with_operand("field", "a"),
        ),
        (
            "col-lookup",
            Request::new("col-lookup", "", "map(true: 1, 2: \"two\", \"k\": list(3))")
                .with_operand("key", "2"),
        ),
        (
            "col-contains",
            Request::new("col-contains", "", "map(false: 0, -5: 1, \"k\": 2)")
                .with_operand("key", "false"),
        ),
        (
            "literal-stateless",
            Request::new("literal", "", "list(1, \"aé\", true)"),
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

        // Cancel at every charge point 1..=total_polls.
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
        }
        let pass_probe = CountingProbe::after(total_polls);
        let mut ctx = observed(wide(), FakeClock::at(0), &pass_probe);
        assert!(execute(&req, &mut ctx).result().is_ok());
    }

    // Session `literal` with `r = list(2, 3)` and input `record(a: r)`.
    let mut session = Session::new();
    define_in(&mut session, "r", Request::new("literal", "", "list(2, 3)"));
    let session_req =
        Request::new("literal", "", "record(a: r)").with_context_version(session.version());

    let probe = CountingProbe::never();
    let mut measure_ctx = observed(wide(), FakeClock::at(0), &probe);
    let full = session.execute(&session_req, &mut measure_ctx);
    assert!(full.result().is_ok());
    assert_eq!(measure_ctx.retained(), Storage::ZERO);
    let exact_work = measure_ctx.work_used();
    let total_polls = probe.polls();

    let (ok_work, _) = session_run(
        &mut session,
        Request::new("literal", "", "record(a: r)"),
        wide().with_max_work(exact_work),
    );
    assert!(ok_work.result().is_ok());
    let (fail_work, _) = session_run(
        &mut session,
        Request::new("literal", "", "record(a: r)"),
        wide().with_max_work(exact_work - 1),
    );
    assert_limit(error(&fail_work), LimitField::Work);
    assert_eq!(session.version(), 1);

    let exact_nodes = find_min_limit(|limit| {
        session_run(
            &mut session,
            Request::new("literal", "", "record(a: r)"),
            wide().with_max_nodes(limit),
        )
        .0
    });
    let (fail_nodes, _) = session_run(
        &mut session,
        Request::new("literal", "", "record(a: r)"),
        wide().with_max_nodes(exact_nodes - 1),
    );
    assert_limit(error(&fail_nodes), LimitField::Nodes);
    assert_eq!(session.version(), 1);

    let exact_bytes = find_min_limit(|limit| {
        session_run(
            &mut session,
            Request::new("literal", "", "record(a: r)"),
            wide().with_max_storage_bytes(limit),
        )
        .0
    });
    let (fail_bytes, _) = session_run(
        &mut session,
        Request::new("literal", "", "record(a: r)"),
        wide().with_max_storage_bytes(exact_bytes - 1),
    );
    assert_limit(error(&fail_bytes), LimitField::StorageBytes);
    assert_eq!(session.version(), 1);

    for point in 1..=total_polls {
        let cancel_probe = CountingProbe::after(point - 1);
        let mut ctx = observed(wide(), FakeClock::at(0), &cancel_probe);
        let outcome = session.execute(&session_req, &mut ctx);
        assert_eq!(
            error(&outcome).kind(),
            ErrorKind::Cancelled,
            "session literal cancel point {point}/{total_polls}"
        );
        assert_eq!(ctx.retained(), Storage::ZERO);
        assert_eq!(session.version(), 1);
        assert_eq!(
            serialize(&outcome, &mut ctx).unwrap_err().kind(),
            ErrorKind::Cancelled
        );
    }
    let mut check_ctx = context(wide());
    let bound_r = session.get("r", 1, &mut check_ctx).unwrap().unwrap();
    assert_eq!(bound_r.display(&mut check_ctx).unwrap(), "list(2, 3)");
}

#[test]
fn session_set_rolls_back_collection_and_literal_commands_on_limit_and_cancellation() {
    let make_session = || {
        let mut session = Session::new();
        define_in(&mut session, "keep", Request::new("eval", "", "17"));
        session
    };

    let assert_keep_unchanged = |session: &Session| {
        assert_eq!(session.version(), 1);
        let mut ctx = context(wide());
        let val = session.get("keep", 1, &mut ctx).unwrap().unwrap();
        assert_eq!(val.display(&mut ctx).unwrap(), "17");
    };

    let cases: [(&str, Request); 2] = [
        (
            "col-concat",
            Request::new("session-set", "", "list(1, 2)")
                .with_operand("name", "keep")
                .with_operand("operation", "col-concat")
                .with_operand("right", "list(3, \"x\")"),
        ),
        (
            "literal",
            Request::new("session-set", "", "record(a: keep, b: list(1, 2))")
                .with_operand("name", "keep")
                .with_operand("operation", "literal"),
        ),
    ];

    for (label, base_req) in cases {
        let req = base_req.with_context_version(1);

        // Measure exact work and total cancellation polls on a fresh session.
        let mut measure_session = make_session();
        let probe = CountingProbe::never();
        let mut measure_ctx = observed(wide(), FakeClock::at(0), &probe);
        let full = measure_session.execute(&req, &mut measure_ctx);
        assert!(full.result().is_ok(), "{label} full: {:?}", full.result());
        assert_eq!(measure_session.version(), 2);
        let exact_work = measure_ctx.work_used();
        let total_polls = probe.polls();

        // Exact - 1 work rolls back cleanly.
        let mut session = make_session();
        let mut ctx = context(wide().with_max_work(exact_work - 1));
        let out = session.execute(&req, &mut ctx);
        assert_limit(error(&out), LimitField::Work);
        assert_eq!(ctx.retained(), Storage::ZERO);
        assert_keep_unchanged(&session);

        // Exact and exact - 1 nodes.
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

        // Exact and exact - 1 storage bytes.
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
                "{label} cancel point {point}/{total_polls}"
            );
            assert_eq!(ctx.retained(), Storage::ZERO);
            assert_keep_unchanged(&session);
            assert_eq!(
                serialize(&out, &mut ctx).unwrap_err().kind(),
                ErrorKind::Cancelled
            );
        }
    }
}

#[test]
fn collection_and_literal_commands_observe_a_deadline_on_an_injected_clock() {
    // Build inputs large enough to trigger multiple clock readings so mid-request
    // deadline expiry is observed cleanly after partial work.
    let elems: Vec<String> = (1..=40).map(|n| n.to_string()).collect();
    let big_list = format!("list({})", elems.join(", "));
    let concat_req = Request::new("col-concat", "", &big_list).with_operand("right", &big_list);
    let literal_req = Request::new("literal", "", &big_list);

    // Stateless: expired at 0 and mid-request.
    for (label, req) in [("col-concat", &concat_req), ("literal", &literal_req)] {
        let probe = CountingProbe::never();

        // Already expired at start.
        let mut ctx = observed(wide(), FakeClock::at(10), &probe).with_deadline(10);
        let out = execute(req, &mut ctx);
        assert_eq!(
            error(&out).kind(),
            ErrorKind::DeadlineExceeded,
            "{label} at 0"
        );
        assert_eq!(ctx.work_used(), 0);
        assert_eq!(ctx.retained(), Storage::ZERO);
        assert_eq!(
            serialize(&out, &mut ctx).unwrap_err().kind(),
            ErrorKind::DeadlineExceeded
        );

        // Measure full clock readings with a TickingClock.
        let full_clock = TickingClock::default();
        let mut full_ctx = observed(wide(), full_clock.clone(), &probe).with_deadline(u64::MAX);
        let full_out = execute(req, &mut full_ctx);
        assert!(full_out.result().is_ok(), "{label} full");
        let total_reads = full_clock.reads();
        assert!(
            total_reads >= 2,
            "{label} needs >= 2 clock readings, got {total_reads}"
        );

        // Expire mid-request on the second clock reading.
        let mid_clock = TickingClock::default();
        let mut mid_ctx = observed(wide(), mid_clock.clone(), &probe).with_deadline(2);
        let mid_out = execute(req, &mut mid_ctx);
        assert_eq!(
            error(&mid_out).kind(),
            ErrorKind::DeadlineExceeded,
            "{label} mid"
        );
        assert_eq!(mid_clock.reads(), 2);
        assert!(mid_ctx.work_used() > 0 && mid_ctx.work_used() < full_ctx.work_used());
        assert_eq!(mid_ctx.retained(), Storage::ZERO);
        assert_eq!(
            serialize(&mid_out, &mut mid_ctx).unwrap_err().kind(),
            ErrorKind::DeadlineExceeded
        );
    }

    // Session: expired at 0 and mid-request for both `col-concat` and `literal`,
    // leaving the session version and bindings unchanged.
    let mut session = Session::new();
    define_in(&mut session, "big", Request::new("literal", "", &big_list));
    let session_concat = Request::new("session-set", "", "big")
        .with_operand("name", "big")
        .with_operand("operation", "col-concat")
        .with_operand("right", &big_list)
        .with_context_version(1);
    let session_literal =
        Request::new("session-set", "", &format!("record(a: big, b: {big_list})"))
            .with_operand("name", "big")
            .with_operand("operation", "literal")
            .with_context_version(1);

    for (label, req) in [
        ("session-col-concat", &session_concat),
        ("session-literal", &session_literal),
    ] {
        let probe = CountingProbe::never();

        // Already expired at start.
        let mut ctx = observed(wide(), FakeClock::at(10), &probe).with_deadline(10);
        let out = session.execute(req, &mut ctx);
        assert_eq!(
            error(&out).kind(),
            ErrorKind::DeadlineExceeded,
            "{label} at 0"
        );
        assert_eq!(ctx.work_used(), 0);
        assert_eq!(ctx.retained(), Storage::ZERO);
        assert_eq!(session.version(), 1);
        assert_eq!(
            serialize(&out, &mut ctx).unwrap_err().kind(),
            ErrorKind::DeadlineExceeded
        );

        // Mid-request expiry.
        let mid_clock = TickingClock::default();
        let mut mid_ctx = observed(wide(), mid_clock.clone(), &probe).with_deadline(2);
        let mid_out = session.execute(req, &mut mid_ctx);
        assert_eq!(
            error(&mid_out).kind(),
            ErrorKind::DeadlineExceeded,
            "{label} mid"
        );
        assert_eq!(mid_clock.reads(), 2);
        assert!(mid_ctx.work_used() > 0);
        assert_eq!(mid_ctx.retained(), Storage::ZERO);
        assert_eq!(session.version(), 1);
        assert_eq!(
            serialize(&mid_out, &mut mid_ctx).unwrap_err().kind(),
            ErrorKind::DeadlineExceeded
        );
    }

    let mut check_ctx = context(wide());
    let still_big = session.get("big", 1, &mut check_ctx).unwrap().unwrap();
    assert_eq!(still_big.as_list().expect("list").len(), 40);
}

// ---------------------------------------------------------------------------
// 10. Deep nested lists on a 2 MiB thread stack and default max_nodes budget

#[test]
fn deep_nested_lists_stay_within_two_mib_stack_and_default_node_budget() {
    let handle = std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            // 1. Stateless literal of 1,000 nested lists under raised max_depth.
            let deep_input = format!("{}0{}", "list(".repeat(1_000), ")".repeat(1_000));
            let deep_limits = Limits::new()
                .with_max_depth(2_048)
                .with_max_nodes(65_536)
                .with_max_storage_bytes(4 << 20)
                .with_max_work(10_000_000);
            let (out, ctx) = run(&Request::new("literal", "", &deep_input), deep_limits);
            assert!(matches!(answer(&out), Answer::List(_)));
            assert_eq!(ctx.retained(), Storage::ZERO);

            // 2. Repeated session definitions `x = list(x)` to 1,000 levels.
            let mut session = Session::new();
            let mut ctx = context(deep_limits);
            let init = session.define("x", &Request::new("literal", "", "list()"), &mut ctx);
            assert!(init.result().is_ok());
            assert_eq!(ctx.retained(), Storage::ZERO);
            for _ in 1..1_000 {
                let mut step_ctx = context(deep_limits);
                let req =
                    Request::new("literal", "", "list(x)").with_context_version(session.version());
                let out = session.define("x", &req, &mut step_ctx);
                assert!(
                    out.result().is_ok(),
                    "session nesting failed at {}",
                    session.version()
                );
                assert_eq!(step_ctx.retained(), Storage::ZERO);
            }
            assert_eq!(session.version(), 1_000);

            // 3. Default `max_nodes = 8,192` nesting limit: starting from
            // `list()` (1 node), the n-th definition builds a value of n nodes
            // while holding the previous value of n - 1 nodes, so 2n - 1 <= 8,192
            // permits exactly 4,096 levels before failing with Nodes.
            let default_node_limits = Limits::new();
            assert_eq!(default_node_limits.max_nodes, 8_192);
            let mut node_session = Session::new();
            let mut init_ctx = context(default_node_limits);
            let init =
                node_session.define("x", &Request::new("literal", "", "list()"), &mut init_ctx);
            assert!(init.result().is_ok());

            let mut succeeded_levels = 1_usize;
            let mut limit_error = None;
            for _ in 2..=5_000 {
                let mut step_ctx = context(default_node_limits);
                let req = Request::new("literal", "", "list(x)")
                    .with_context_version(node_session.version());
                let out = node_session.define("x", &req, &mut step_ctx);
                assert_eq!(step_ctx.retained(), Storage::ZERO);
                match out.result() {
                    Ok(_) => succeeded_levels += 1,
                    Err(err) => {
                        limit_error = Some(err.clone());
                        break;
                    }
                }
            }
            let err = limit_error.expect("default max_nodes must stop deep nesting");
            assert_limit(&err, LimitField::Nodes);
            assert_eq!(succeeded_levels, 4_096);
            assert_eq!(node_session.version(), 4_096);
        })
        .expect("spawn 2 MiB stack thread");

    handle.join().expect("2 MiB stack thread panicked");
}

// ---------------------------------------------------------------------------
// 11. Span stripping over bound names, stateless error wording, cross-op checks,
//     expression parity, and pre-copy/key-length charge assertions

#[test]
fn an_error_of_a_part_with_a_bound_name_has_no_span() {
    let mut session = Session::new();
    define_in(&mut session, "n", Request::new("simplify", "", "2"));
    define_in(&mut session, "r", Request::new("literal", "", "[1, 2, 3]"));

    // The container opens before the building comes to the bound name.
    for input in ["[n]", "(n,)", "{a: n}", "[n + 1]", "[[n], 1]"] {
        let (out, _) = session_run(
            &mut session,
            Request::new("literal", "", input),
            Limits::new().with_max_storage_bytes(8),
        );
        let err = error(&out);
        assert_limit(err, LimitField::StorageBytes);
        assert_eq!(err.span(), None, "{input}");
        assert_eq!(frames(err), [("literal", 0)], "{input}");
    }

    // Tight storage limits on containers holding a bound collection (including
    // inner container opening at 41 bytes and a role operand on `col-equal`).
    let mut session_r = Session::new();
    define_in(
        &mut session_r,
        "r",
        Request::new("literal", "", "[1, 2, 3]"),
    );
    for (input, bytes) in [
        ("[1, r, 2]", 33),
        ("[r, 1]", 33),
        ("[[r], 5]", 33),
        ("[[r], 5]", 41),
    ] {
        let (out, _) = session_run(
            &mut session_r,
            Request::new("literal", "", input),
            Limits::new().with_max_storage_bytes(bytes),
        );
        let err = error(&out);
        assert_limit(err, LimitField::StorageBytes);
        assert_eq!(err.span(), None, "{input} bytes={bytes}");
        assert_eq!(frames(err), [("literal", 0)], "{input} bytes={bytes}");
    }

    let (out, _) = session_run(
        &mut session_r,
        Request::new("col-equal", "", "1").with_operand("right", "[1, r]"),
        Limits::new().with_max_storage_bytes(33),
    );
    let err = error(&out);
    assert_limit(err, LimitField::StorageBytes);
    assert_eq!(err.span(), None);
    assert_eq!(frames(err), [("col-equal", 1)]);

    // A collection literal used as an operand of an expression.
    for input in ["[n]+1", "[[n]+1]", "sin([n])", "(n,1)*2", "{a: n}+n"] {
        let (out, _) = session_run(
            &mut session,
            Request::new("literal", "", input),
            Limits::new(),
        );
        assert_fault(error(&out), FaultKind::Unsupported, None);
    }

    // Without a bound name in the failing part, the span stays.
    let (out, _) = session_run(
        &mut session,
        Request::new("literal", "", "[[1]+1, n]"),
        Limits::new(),
    );
    assert_fault(error(&out), FaultKind::Unsupported, Span::new(1, 4));

    // It is the same inside `derivative`: the part with the error has no bound
    // name in the first of these texts, and one in the others, where the list
    // is what cannot stand in an expression, whatever its element is.
    let (out, _) = session_run(
        &mut session,
        Request::new("literal", "", "[derivative(n*(1/0), y, 1)]"),
        Limits::new(),
    );
    assert_fault(error(&out), FaultKind::DivisionByZero, Span::new(15, 18));

    let (out, _) = session_run(
        &mut session,
        Request::new("literal", "", "derivative([n], x, 1)"),
        Limits::new(),
    );
    assert_fault(error(&out), FaultKind::Unsupported, None);

    let (out, _) = session_run(
        &mut session,
        Request::new("literal", "", "derivative([r], x, 1)"),
        Limits::new(),
    );
    assert_fault(error(&out), FaultKind::Unsupported, None);
}

#[test]
fn stateless_and_session_unbound_bare_names_agree_on_kind_span_and_frame() {
    let req = Request::new("col-len", "", "missing");

    let (stateless_out, _) = run(&req, Limits::new());
    let stateless_err = error(&stateless_out);
    assert_fault(stateless_err, FaultKind::UnknownSymbol, None);
    assert_eq!(frames(stateless_err), [("col-len", 0)]);

    let mut empty_session = Session::new();
    let (empty_out, _) = session_run(&mut empty_session, req.clone(), Limits::new());
    let empty_err = error(&empty_out);
    assert_fault(empty_err, FaultKind::UnknownSymbol, None);
    assert_eq!(frames(empty_err), [("col-len", 0)]);

    let (get_out, _) = session_run(
        &mut empty_session,
        Request::new("session-get", "", "").with_operand("name", "missing"),
        Limits::new(),
    );
    let get_err = error(&get_out);
    assert_fault(get_err, FaultKind::UnknownSymbol, None);

    let mut populated = Session::new();
    define_in(&mut populated, "k", Request::new("eval", "", "1"));
    let (populated_out, _) = session_run(&mut populated, req, Limits::new());
    let populated_err = error(&populated_out);
    assert_fault(populated_err, FaultKind::UnknownSymbol, None);
    assert_eq!(frames(populated_err), [("col-len", 0)]);

    // Empty and non-empty sessions share `session-get`'s message, while the
    // stateless entry uses its own no-session wording.
    assert_eq!(empty_err.message(), get_err.message());
    assert_eq!(populated_err.message(), get_err.message());
    assert_ne!(stateless_err.message(), empty_err.message());
    assert!(!stateless_err.message().is_empty());
}

#[test]
fn other_operations_refuse_a_bound_collection_or_truth_value() {
    let mut session = Session::new();
    let bound = [
        ("tv", "true"),
        ("te", "\"a\""),
        ("li", "[1]"),
        ("tu", "(1,)"),
        ("re", "{a: 1}"),
        ("ma", "{1: 2}"),
    ];
    for (name, text) in bound {
        define_in(&mut session, name, Request::new("literal", "", text));
    }
    for (name, _) in bound {
        let requests = [
            (Request::new("eval", "", name), 0),
            (Request::new("diff", "x", name), 0),
            (Request::new("set", "", name), 0),
            (
                Request::new("series-coeff", "", name).with_operand("power", "1"),
                0,
            ),
            (
                Request::new("contains", "", "Icc(0, 2)").with_operand("point", name),
                1,
            ),
            (
                Request::new("subs", "", "x + 1").with_operand("binding", &format!("x = {name}")),
                1,
            ),
            (
                Request::new("f-refine", "", "sqrt(x^2)").with_operand("scope", name),
                1,
            ),
        ];
        for (request, index) in requests {
            let operation = request.operation.clone();
            let (out, _) = session_run(&mut session, request, Limits::new());
            assert_fault(error(&out), FaultKind::Unsupported, None);
            assert_eq!(frames(error(&out)), [(operation.as_str(), index)], "{name}");
        }
    }
}

#[test]
fn literal_matches_simplify_on_session_expressions_and_hiding_scopes() {
    let mut session = Session::new();
    define_in(&mut session, "r", Request::new("literal", "", "[1, 2]"));
    define_in(&mut session, "n", Request::new("eval", "", "2"));
    define_in(&mut session, "f", Request::new("fexpr", "x", "0*log(x)"));
    define_in(&mut session, "x", Request::new("literal", "", "[7]"));
    define_in(&mut session, "t", Request::new("simplify", "", "y + 1"));

    let cases = [
        (
            "1/0 + r",
            Some((FaultKind::DivisionByZero, Span::new(0, 3))),
        ),
        ("r + 1/0", Some((FaultKind::Unsupported, None))),
        ("f + 1", Some((FaultKind::Unsupported, None))),
        ("(f)", Some((FaultKind::Unsupported, None))),
        ("substitute(x^2, x = 3)", None),
        (
            "derivative(x^2, x, 1)",
            Some((FaultKind::Unsupported, None)),
        ),
        ("root(x^2 - 2, 1)", None),
        ("croot(x^2 + 1, 1)", None),
        ("substitute(y, y = n)", None),
        ("derivative(t, y, 1)", None),
    ];
    for (expr, expected_fault) in cases {
        let (lit_out, _) = session_run(
            &mut session,
            Request::new("literal", "", expr),
            Limits::new(),
        );
        let (simp_out, _) = session_run(
            &mut session,
            Request::new("simplify", "", expr),
            Limits::new(),
        );
        match expected_fault {
            Some((kind, span)) => {
                let lit_err = error(&lit_out);
                let simp_err = error(&simp_out);
                assert_fault(lit_err, kind, span);
                assert_eq!(lit_err.kind(), simp_err.kind(), "{expr}");
                assert_eq!(lit_err.span(), simp_err.span(), "{expr}");
                assert_eq!(lit_err.message(), simp_err.message(), "{expr}");
            }
            None => {
                assert!(lit_out.result().is_ok(), "{expr}");
                assert_eq!(line(&lit_out), line(&simp_out), "{expr}");
            }
        }
    }
}

#[test]
fn embedded_bound_value_charges_before_copy_and_key_lengths_add_exact_work() {
    // Embedded bound value pre-charge: a 3,000-byte string inside `[te]` hits
    // `max_work = 1,000` before copying, leaving `work_used() < 100`, while
    // default limits charge at least 3,000 units.
    let mut session = Session::new();
    let long_str = format!("\"{}\"", "a".repeat(3_000));
    define_in(&mut session, "te", Request::new("literal", "", &long_str));

    let (tight_out, tight_ctx) = session_run(
        &mut session,
        Request::new("literal", "", "[te]"),
        Limits::new().with_max_work(1_000),
    );
    assert_limit(error(&tight_out), LimitField::Work);
    assert!(
        tight_ctx.work_used() < 100,
        "expected pre-copy rejection with work < 100, got {}",
        tight_ctx.work_used()
    );

    let (full_out, full_ctx) = session_run(
        &mut session,
        Request::new("literal", "", "[te]"),
        Limits::new(),
    );
    assert!(matches!(answer(&full_out), Answer::List(_)));
    assert!(
        full_ctx.work_used() >= 3_000,
        "expected work >= 3000, got {}",
        full_ctx.work_used()
    );

    // Field-name length charge: `" a "` charges 2 units more than `"a"`.
    let (short_field_out, short_field_ctx) = run(
        &Request::new("col-field", "", "{a: 1}").with_operand("field", "a"),
        Limits::new(),
    );
    assert_answer_term_text(&short_field_out, "1");
    let (padded_field_out, padded_field_ctx) = run(
        &Request::new("col-field", "", "{a: 1}").with_operand("field", " a "),
        Limits::new(),
    );
    assert_answer_term_text(&padded_field_out, "1");
    assert_eq!(
        padded_field_ctx.work_used() - short_field_ctx.work_used(),
        2
    );

    // Map-key length charge in `col-contains`: a 101-byte string key adds 100
    // extra units beyond the literal-reading difference over a 1-byte key.
    let key1 = "\"a\"";
    let key101 = format!("\"{}\"", "a".repeat(101));
    let (lit1, lit1_ctx) = run(&Request::new("literal", "", key1), Limits::new());
    let (lit101, lit101_ctx) = run(&Request::new("literal", "", &key101), Limits::new());
    assert!(matches!(answer(&lit1), Answer::Text(_)));
    assert!(matches!(answer(&lit101), Answer::Text(_)));
    let lit_diff = lit101_ctx.work_used() - lit1_ctx.work_used();

    let (c1, c1_ctx) = run(
        &Request::new("col-contains", "", "{}").with_operand("key", key1),
        Limits::new(),
    );
    let (c101, c101_ctx) = run(
        &Request::new("col-contains", "", "{}").with_operand("key", &key101),
        Limits::new(),
    );
    assert_answer_truth(&c1, Truth::False);
    assert_answer_truth(&c101, Truth::False);
    let contains_diff = c101_ctx.work_used() - c1_ctx.work_used();
    assert_eq!(contains_diff - lit_diff, 100);
}
