//! Integration tests for the `collections` slice, adapted from the 51
//! carried-over tests of `tests/environment/collections.rs` and the 12 carried-over
//! tests of `tests/environment/iterators_commands.rs` in
//! `cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78`, together with an
//! inventory completeness check covering all 80 rows of the slice in
//! `vectors/integration_tests.tsv`.
//!
//! All tests run through the public `kalyx` library and CLI interfaces, using
//! injected `FakeClock` deadlines rather than wall-clock time, checking errors
//! by `ErrorKind`, `LimitField`, and `Span` rather than message text, and
//! comparing values by `Value::stored_eq`.

#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "integration test helpers unwrap outcomes and panic on assertion failures"
)]

#[allow(
    dead_code,
    reason = "the test support module also serves other integration test files"
)]
mod support;

use std::collections::{BTreeMap, BTreeSet};
use std::process::Command;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use kalyx::command::{Answer, operation};
use kalyx::context::{CancelFlag, Clock, Storage, StorageCost};
use kalyx::number::Rational;
use kalyx::session::Session;
use kalyx::syntax::parse_literal;
use kalyx::term::Term;
use kalyx::value::{List, Map, MapKey, Record, Tuple, Value};
use kalyx::{
    Context, Error, ErrorKind, FaultKind, LimitAmount, LimitField, LimitId, LimitScope, Limits,
    MathState, Outcome, Request, Settled, Span, Truth, execute,
};

use support::{Sequence, case};

/// The list of the specification's witness, which costs four nodes and 31
/// bytes.
const WITNESS: &str = "list(5, 7, \"a\")";

/// A 2 MiB thread stack for deep-nesting tests.
const STACK: usize = 2 * 1024 * 1024;

// ---------------------------------------------------------------------------
// Deterministic fake clock and context helpers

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

fn context(limits: Limits) -> Context {
    Context::new(limits, CancelFlag::new())
}

fn context_with_clock(limits: Limits, clock: FakeClock) -> Context {
    Context::with_observers(limits, Box::new(clock), Box::new(CancelFlag::new()))
}

fn generous() -> Limits {
    Limits::new().with_max_work(10_000_000)
}

fn wide() -> Limits {
    Limits::new()
        .with_max_work(100_000_000)
        .with_max_nodes(1_000_000)
        .with_max_storage_bytes(64 << 20)
        .with_max_depth(250_000)
        .with_max_input_bytes(4 << 20)
        .with_max_output_bytes(4 << 20)
        .with_max_integer_bits(10_000)
}

fn wide_ctx() -> Context {
    context(wide())
}

fn num(n: i64) -> Value {
    let mut ctx = wide_ctx();
    let term = Term::number(Rational::from(n), &mut ctx).unwrap();
    Value::from_term(term, &mut ctx).unwrap()
}

fn lit(source: &str) -> Value {
    parse_literal(source, &mut wide_ctx()).unwrap()
}

fn same_value(a: &Value, b: &Value) -> bool {
    a.stored_eq(b, &mut wide_ctx()).unwrap()
}

fn value_display(value: &Value) -> String {
    value.display(&mut wide_ctx()).unwrap()
}

fn value_text(value: &Value) -> &str {
    value
        .as_text()
        .unwrap_or_else(|| panic!("expected string, got {value:?}"))
        .as_str()
}

fn answer_to_value(answer: &Answer) -> Value {
    let mut ctx = wide_ctx();
    match answer {
        Answer::Term(term) => Value::from_term(term.clone(), &mut ctx).unwrap(),
        Answer::Truth(truth) => Value::from_truth(*truth, &mut ctx).unwrap(),
        Answer::Text(v)
        | Answer::List(v)
        | Answer::Tuple(v)
        | Answer::Record(v)
        | Answer::Map(v)
        | Answer::Iterator(v) => v.clone_checked(&mut ctx).unwrap(),
        other => panic!("unexpected answer variant for direct value extraction: {other:?}"),
    }
}

fn answer_display(answer: &Answer) -> String {
    let mut ctx = wide_ctx();
    match answer {
        Answer::Term(term) => term.display(&mut ctx).unwrap(),
        Answer::Truth(truth) => truth_str(*truth).to_owned(),
        Answer::Text(v)
        | Answer::List(v)
        | Answer::Tuple(v)
        | Answer::Record(v)
        | Answer::Map(v)
        | Answer::Iterator(v) => v.display(&mut ctx).unwrap(),
        Answer::RealSet(set) => set.format_display(&mut ctx).unwrap(),
        Answer::Query(query) => truth_str(query.truth()).to_owned(),
        other => panic!("unexpected answer variant for display: {other:?}"),
    }
}

fn truth_str(truth: Truth) -> &'static str {
    match truth {
        Truth::True => "true",
        Truth::False => "false",
        Truth::Unknown => "unknown",
        other => panic!("unexpected truth variant: {other:?}"),
    }
}

fn assert_limit(err: &Error, field: LimitField) {
    assert_eq!(err.kind(), ErrorKind::ResourceLimit, "{err:?}");
    let exceeded = err.exceeded().expect("ResourceLimit must carry exceeded");
    assert_eq!(exceeded.id(), &LimitId::Field(field), "{err:?}");
}

// ---------------------------------------------------------------------------
// Request builders and session helpers

fn literal_req(input: &str) -> Request {
    Request::new("literal", "", input)
}

fn col_len(input: &str) -> Request {
    Request::new("col-len", "", input)
}

fn col_elem(input: &str, position: &str) -> Request {
    Request::new("col-elem", "", input).with_operand("position", position)
}

fn col_slice(input: &str, start: &str, end: &str) -> Request {
    Request::new("col-slice", "", input)
        .with_operand("start", start)
        .with_operand("end", end)
}

fn col_concat(left: &str, right: &str) -> Request {
    Request::new("col-concat", "", left).with_operand("right", right)
}

fn col_equal(left: &str, right: &str) -> Request {
    Request::new("col-equal", "", left).with_operand("right", right)
}

fn col_field(input: &str, field: &str) -> Request {
    Request::new("col-field", "", input).with_operand("field", field)
}

fn col_lookup(input: &str, key: &str) -> Request {
    Request::new("col-lookup", "", input).with_operand("key", key)
}

fn col_contains(input: &str, key: &str) -> Request {
    Request::new("col-contains", "", input).with_operand("key", key)
}

fn iter_range(start: &str, end: &str, step: Option<&str>) -> Request {
    let req = Request::new("iter-range", "", start).with_operand("end", end);
    match step {
        Some(s) => req.with_operand("step", s),
        None => req,
    }
}

fn iter_counter(start: &str, step: Option<&str>) -> Request {
    let req = Request::new("iter-counter", "", start);
    match step {
        Some(s) => req.with_operand("step", s),
        None => req,
    }
}

fn iter_repeat(input: &str) -> Request {
    Request::new("iter-repeat", "", input)
}

fn iter_list(input: &str) -> Request {
    Request::new("iter-list", "", input)
}

fn iter_map(source: &str, function: &str) -> Request {
    Request::new("iter-map", "", source).with_operand("function", function)
}

fn iter_filter(source: &str, function: &str) -> Request {
    Request::new("iter-filter", "", source).with_operand("function", function)
}

fn iter_zip(left: &str, right: &str) -> Request {
    Request::new("iter-zip", "", left).with_operand("right", right)
}

fn iter_product(sources: &[&str]) -> Request {
    let mut req = Request::new("iter-product", "", "");
    for &src in sources {
        req = req.with_operand("source", src);
    }
    req
}

fn iter_permutations(input: &str, count: &str) -> Request {
    Request::new("iter-permutations", "", input).with_operand("count", count)
}

fn iter_combinations(input: &str, count: &str) -> Request {
    Request::new("iter-combinations", "", input).with_operand("count", count)
}

fn iter_collect(input: &str) -> Request {
    Request::new("iter-collect", "", input)
}

fn iter_step(input: &str) -> Request {
    Request::new("iter-step", "", input)
}

fn snapshot(session: &Session) -> (u64, Vec<(String, Value)>) {
    let version = session.version();
    let mut ctx = wide_ctx();
    let names = session.list_names(version, &mut ctx).unwrap();
    let bindings = names
        .into_iter()
        .map(|name| {
            let value = session.get(&name, version, &mut ctx).unwrap().unwrap();
            (name, value)
        })
        .collect();
    (version, bindings)
}

fn same_snapshot(left: &(u64, Vec<(String, Value)>), right: &(u64, Vec<(String, Value)>)) -> bool {
    if left.0 != right.0 || left.1.len() != right.1.len() {
        return false;
    }
    left.1
        .iter()
        .zip(&right.1)
        .all(|((ln, lv), (rn, rv))| ln == rn && same_value(lv, rv))
}

fn define_with(
    session: &mut Session,
    name: &str,
    request: Request,
    limits: Limits,
) -> (Outcome, Context) {
    let req = request.with_context_version(session.version());
    let mut ctx = context(limits);
    let out = session.define(name, &req, &mut ctx);
    assert_eq!(ctx.retained(), Storage::ZERO);
    (out, ctx)
}

fn exec_with(session: &mut Session, request: Request, limits: Limits) -> (Outcome, Context) {
    let req = request.with_context_version(session.version());
    let mut ctx = context(limits);
    let out = session.execute(&req, &mut ctx);
    assert_eq!(ctx.retained(), Storage::ZERO);
    (out, ctx)
}

fn define_ok(session: &mut Session, name: &str, request: Request) -> Value {
    let (out, _) = define_with(session, name, request, generous());
    assert!(
        out.result().is_ok(),
        "define {name} failed: {:?}",
        out.result()
    );
    let mut ctx = wide_ctx();
    session
        .get(name, session.version(), &mut ctx)
        .unwrap()
        .unwrap()
}

fn exec_answer(session: &mut Session, request: Request) -> Answer {
    let (out, _) = exec_with(session, request, generous());
    match out.result() {
        Ok(Settled::Value(answer)) => answer.clone(),
        other => panic!("expected value outcome, got {other:?}"),
    }
}

fn exec_val(session: &mut Session, request: Request) -> Value {
    answer_to_value(&exec_answer(session, request))
}

fn exec_shown(session: &mut Session, request: Request) -> String {
    answer_display(&exec_answer(session, request))
}

fn exec_fail(session: &mut Session, request: Request) -> Error {
    let before = snapshot(session);
    let (out, _) = exec_with(session, request, generous());
    let err = out
        .result()
        .as_ref()
        .expect_err("expected request to fail")
        .clone();
    assert!(
        same_snapshot(&snapshot(session), &before),
        "failed request mutated session"
    );
    err
}

fn define_fail(session: &mut Session, name: &str, request: Request) -> Error {
    let before = snapshot(session);
    let (out, _) = define_with(session, name, request, generous());
    let err = out
        .result()
        .as_ref()
        .expect_err("expected define to fail")
        .clone();
    assert!(
        same_snapshot(&snapshot(session), &before),
        "failed define mutated session"
    );
    err
}

/// Binds the functions `sources`, each after the one before it.
fn define_functions(session: &mut Session, sources: &[&str]) {
    for source in sources {
        let version = session.version();
        let (out, _) = exec_with(session, Request::new("fn", "", *source), generous());
        assert!(out.result().is_ok(), "{source}: {:?}", out.result());
        assert_eq!(session.version(), version + 1, "{source}");
    }
}

fn stateless_val(request: &Request, limits: Limits) -> (Result<Value, Error>, u64) {
    let mut ctx = context(limits);
    let out = execute(request, &mut ctx);
    assert_eq!(ctx.retained(), Storage::ZERO);
    let work = ctx.work_used();
    match out.result() {
        Ok(Settled::Value(answer)) => (Ok(answer_to_value(answer)), work),
        Ok(other) => panic!("unexpected non-value settled outcome: {other:?}"),
        Err(err) => (Err(err.clone()), work),
    }
}

fn on_stack(size: usize, check: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(size)
        .spawn(check)
        .unwrap()
        .join()
        .unwrap();
}

// ---------------------------------------------------------------------------
// Independent shallow model for property and equality tests

#[derive(Clone, Debug, PartialEq)]
enum Model {
    Number(i64),
    Symbol(&'static str),
    Text(String),
    List(Vec<Model>),
    Tuple(Vec<Model>),
    Record(Vec<(String, Model)>),
    Map(Vec<(String, Model)>),
}

fn symbols_session() -> Session {
    let mut session = Session::new();
    define_ok(&mut session, "p", Request::new("simplify", "", "x"));
    define_ok(&mut session, "q", Request::new("simplify", "", "y"));
    session
}

fn write_text(text: &str, out: &mut String) {
    out.push('"');
    for character in text.chars() {
        match character {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            other if other.is_control() => {
                out.push_str(&format!("\\u{{{:04X}}}", u32::from(other)));
            }
            other => out.push(other),
        }
    }
    out.push('"');
}

fn model_source(model: &Model) -> String {
    fn write(model: &Model, out: &mut String) {
        let items = |head: &str, items: &[Model], out: &mut String| {
            out.push_str(head);
            for (index, item) in items.iter().enumerate() {
                if index > 0 {
                    out.push_str(", ");
                }
                write(item, out);
            }
            out.push(')');
        };
        match model {
            Model::Number(n) => out.push_str(&n.to_string()),
            Model::Symbol(name) => out.push_str(name),
            Model::Text(text) => write_text(text, out),
            Model::List(elements) => items("list(", elements, out),
            Model::Tuple(elements) => items("tuple(", elements, out),
            Model::Record(entries) | Model::Map(entries) => {
                let is_record = matches!(model, Model::Record(_));
                out.push_str(if is_record { "record(" } else { "map(" });
                for (index, (key, value)) in entries.iter().enumerate() {
                    if index > 0 {
                        out.push_str(", ");
                    }
                    if is_record {
                        out.push_str(key);
                    } else {
                        write_text(key, out);
                    }
                    out.push_str(": ");
                    write(value, out);
                }
                out.push(')');
            }
        }
    }
    let mut out = String::new();
    write(model, &mut out);
    out
}

fn model_value(session: &mut Session, model: &Model) -> Value {
    match model {
        Model::Number(n) => num(*n),
        Model::Symbol(name) => {
            let mut ctx = wide_ctx();
            session
                .get(name, session.version(), &mut ctx)
                .unwrap()
                .unwrap()
        }
        other => exec_val(session, literal_req(&model_source(other))),
    }
}

const CHARACTERS: [&str; 22] = [
    "a", "Z", "0", " ", ";", "|", "{", ")", ",", "\"", "\\", "\n", "\t", "\r", "\u{1}", "\u{7f}",
    "\u{85}", "é", "ß", "€", "\u{4e2d}", "😀",
];

fn generated_text(sequence: &mut Sequence) -> String {
    let length = sequence.next_in(0, 6);
    (0..length).map(|_| *sequence.pick(&CHARACTERS)).collect()
}

fn generate(sequence: &mut Sequence, depth: u32, atoms: bool) -> Model {
    let low = if atoms { 0 } else { 2 };
    let high = if depth == 0 { 2 } else { 4 };
    match sequence.next_in(low, high) {
        0 => Model::Number(sequence.next_in(-20, 20)),
        1 => Model::Symbol(if sequence.next_in(0, 1) == 0 {
            "p"
        } else {
            "q"
        }),
        2 => Model::Text(generated_text(sequence)),
        3 => Model::List(generate_items(sequence, depth - 1, atoms)),
        _ => Model::Tuple(generate_items(sequence, depth - 1, atoms)),
    }
}

fn generate_items(sequence: &mut Sequence, depth: u32, atoms: bool) -> Vec<Model> {
    let width = sequence.next_in(0, 4);
    (0..width)
        .map(|_| generate(sequence, depth, atoms))
        .collect()
}

fn perturb(sequence: &mut Sequence, model: &Model) -> Model {
    match model {
        Model::Number(n) => Model::Number(n + sequence.next_in(0, 1)),
        Model::Symbol(name) => match sequence.next_in(0, 2) {
            0 => Model::Symbol(if *name == "p" { "q" } else { "p" }),
            1 => Model::Number(0),
            _ => Model::Symbol(name),
        },
        Model::Text(text) => match sequence.next_in(0, 2) {
            0 => Model::Text(text.clone()),
            1 => Model::Text(format!("{text}a")),
            _ => Model::Number(sequence.next_in(0, 3)),
        },
        Model::Record(_) | Model::Map(_) => model.clone(),
        Model::List(items) | Model::Tuple(items) => {
            let mut items = items.clone();
            match sequence.next_in(0, 3) {
                0 if !items.is_empty() => {
                    let k = sequence.index(items.len());
                    items[k] = perturb(sequence, &items[k]);
                }
                1 => items.push(Model::Number(0)),
                _ => {}
            }
            let swap = sequence.next_in(0, 4) == 0;
            match (model, swap) {
                (Model::List(_), false) | (Model::Tuple(_), true) => Model::List(items),
                _ => Model::Tuple(items),
            }
        }
    }
}

fn without_symbols(model: &Model) -> Model {
    match model {
        Model::Symbol(_) => Model::Number(-1),
        Model::List(items) => Model::List(items.iter().map(without_symbols).collect()),
        Model::Tuple(items) => Model::Tuple(items.iter().map(without_symbols).collect()),
        Model::Record(entries) => Model::Record(
            entries
                .iter()
                .map(|(key, item)| (key.clone(), without_symbols(item)))
                .collect(),
        ),
        Model::Map(entries) => Model::Map(
            entries
                .iter()
                .map(|(key, item)| (key.clone(), without_symbols(item)))
                .collect(),
        ),
        other => other.clone(),
    }
}

fn reference(a: &Model, b: &Model) -> Truth {
    let decided = |equal: bool| if equal { Truth::True } else { Truth::False };
    match (a, b) {
        (Model::Number(x), Model::Number(y)) => decided(x == y),
        (Model::Symbol(x), Model::Symbol(y)) if x == y => Truth::True,
        (Model::Number(_) | Model::Symbol(_), Model::Number(_) | Model::Symbol(_)) => {
            Truth::Unknown
        }
        (Model::Text(x), Model::Text(y)) => decided(x == y),
        (Model::Record(xs), Model::Record(ys)) | (Model::Map(xs), Model::Map(ys)) => {
            let left: BTreeMap<_, _> = xs.iter().map(|(k, v)| (k, v)).collect();
            let right: BTreeMap<_, _> = ys.iter().map(|(k, v)| (k, v)).collect();
            if left.keys().ne(right.keys()) {
                return Truth::False;
            }
            let mut answer = Truth::True;
            for (x, y) in left.values().zip(right.values()) {
                match reference(x, y) {
                    Truth::False => return Truth::False,
                    Truth::Unknown => answer = Truth::Unknown,
                    Truth::True => {}
                    other => panic!("unexpected truth variant: {other:?}"),
                }
            }
            answer
        }
        (Model::List(xs), Model::List(ys)) | (Model::Tuple(xs), Model::Tuple(ys)) => {
            if xs.len() != ys.len() {
                return Truth::False;
            }
            let mut answer = Truth::True;
            for (x, y) in xs.iter().zip(ys) {
                match reference(x, y) {
                    Truth::False => return Truth::False,
                    Truth::Unknown => answer = Truth::Unknown,
                    Truth::True => {}
                    other => panic!("unexpected truth variant: {other:?}"),
                }
            }
            answer
        }
        _ => Truth::False,
    }
}

fn model_cost(model: &Model) -> (u64, u64) {
    match model {
        Model::Text(text) => (1, 8 + text.len() as u64),
        Model::List(items) | Model::Tuple(items) => {
            items.iter().fold((1, 8), |(nodes, bytes), item| {
                let (n, b) = model_cost(item);
                (nodes + n, bytes + b)
            })
        }
        Model::Record(entries) | Model::Map(entries) => {
            entries.iter().fold((1, 8), |(nodes, bytes), (key, item)| {
                let (n, b) = model_cost(item);
                (nodes + n, bytes + key.len() as u64 + b)
            })
        }
        other => panic!("no cost formula for {other:?}"),
    }
}

fn generated_keyed(sequence: &mut Sequence, depth: u32) -> Model {
    if depth == 0 {
        return generate(sequence, 0, true);
    }
    let is_record = sequence.next_in(0, 1) == 0;
    let keys = if is_record {
        ["x", "z", "a", "_", "then"]
    } else {
        ["", "é", "e\u{301}", "a\0", "😀"]
    };
    let width = usize::try_from(sequence.next_in(0, 4)).unwrap();
    let shift = usize::try_from(sequence.next_in(0, 4)).unwrap();
    let entries = (0..width)
        .map(|i| {
            let key = keys[(shift + keys.len() - i) % keys.len()].to_owned();
            let child = if sequence.next_in(0, 2) == 0 {
                Model::List(vec![generated_keyed(sequence, depth - 1)])
            } else {
                generated_keyed(sequence, depth - 1)
            };
            (key, child)
        })
        .collect();
    if is_record {
        Model::Record(entries)
    } else {
        Model::Map(entries)
    }
}

fn nested(depth: usize) -> String {
    format!("{}1{}", "list(".repeat(depth), ")".repeat(depth))
}

fn measured_session() -> Session {
    let mut session = Session::new();
    define_ok(&mut session, "L", literal_req(WITNESS));
    define_ok(
        &mut session,
        "S",
        literal_req(&format!("\"{}\"", "aé".repeat(20))),
    );
    session
}

fn saved_session() -> Session {
    let mut session = Session::new();
    define_ok(&mut session, "keep", literal_req("\"\""));
    define_ok(&mut session, "saved", literal_req("\"\""));
    session
}

fn assert_step_record(session: &mut Session, record: &str, status: &str, item: Option<&str>) {
    assert_eq!(
        exec_shown(session, col_field(record, "status")),
        format!("\"{status}\"")
    );
    let next = exec_val(session, col_field(record, "next"));
    assert!(
        next.as_iterator().is_some(),
        "expected iterator, got {next:?}"
    );
    assert_eq!(
        exec_shown(session, col_len(record)),
        if item.is_some() { "3" } else { "2" }
    );
    match item {
        Some(expected) => {
            assert_eq!(exec_shown(session, col_field(record, "value")), expected);
        }
        None => {
            let err = exec_fail(session, col_field(record, "value"));
            assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Unsupported));
        }
    }
}

// ---------------------------------------------------------------------------
// Examples (7 of 7)

#[test]
fn ex1_length_element_and_slice_of_a_list() {
    let mut session = Session::new();
    let defined = define_ok(&mut session, "L", literal_req(WITNESS));
    assert_eq!(value_display(&defined), WITNESS);
    let list = defined.as_list().expect("expected list");
    assert_eq!((list.len(), list.is_empty()), (3, false));
    assert!(same_value(&exec_val(&mut session, col_len("L")), &num(3)));
    assert!(same_value(
        &exec_val(&mut session, col_elem("L", "0")),
        &num(5)
    ));
    assert!(same_value(
        &exec_val(&mut session, col_elem("L", "1")),
        &num(7)
    ));
    assert_eq!(exec_shown(&mut session, col_elem("L", "2")), "\"a\"");
    let tail = exec_val(&mut session, col_slice("L", "1", "3"));
    assert_eq!(value_display(&tail), "list(7, \"a\")");
    assert!(same_value(&tail, &lit("list(7, \"a\")")));
    assert!(same_value(
        &defined.slice(1, 3, &mut wide_ctx()).unwrap(),
        &tail
    ));
}

#[test]
fn ex2_strings_count_unicode_scalar_values() {
    let mut session = Session::new();
    let defined = define_ok(&mut session, "s", literal_req("\"aé\""));
    assert_eq!(
        (value_text(&defined), value_text(&defined).len()),
        ("aé", 3)
    );
    assert!(same_value(&exec_val(&mut session, col_len("s")), &num(2)));
    assert_eq!(value_text(&exec_val(&mut session, col_elem("s", "1"))), "é");
    assert_eq!(value_text(&exec_val(&mut session, col_elem("s", "0"))), "a");
    assert_eq!(
        value_text(&exec_val(&mut session, col_slice("s", "1", "2"))),
        "é"
    );
    assert_eq!(
        value_text(&exec_val(&mut session, col_slice("s", "0", "0"))),
        ""
    );
}

#[test]
fn ex3_concatenation_and_display() {
    let mut session = Session::new();
    assert_eq!(
        exec_shown(&mut session, col_concat("list(5, 7)", "list(\"a\")")),
        WITNESS
    );
    assert!(same_value(
        &exec_val(&mut session, col_concat("list(5, 7)", "list(\"a\")")),
        &lit(WITNESS)
    ));
    assert_eq!(
        value_text(&exec_val(&mut session, col_concat("\"a\"", "\"é\""))),
        "aé"
    );
    assert_eq!(
        exec_shown(&mut session, col_concat("tuple(5)", "tuple()")),
        "tuple(5)"
    );
    let empty = exec_val(&mut session, col_concat("list()", "list()"));
    assert_eq!(value_display(&empty), "list()");
    assert!(empty.as_list().expect("expected list").is_empty());
    let tuple = exec_val(&mut session, literal_req("tuple(5)"));
    assert_eq!(tuple.as_tuple().expect("expected tuple").len(), 1);
    assert_eq!(
        exec_shown(
            &mut session,
            literal_req("list(tuple(5), list(), \"x\", tuple())")
        ),
        "list(tuple(5), list(), \"x\", tuple())"
    );
}

#[test]
fn ex4_out_of_range_positions_invalid_slices_and_kinds_are_rejected() {
    let mut session = Session::new();
    define_ok(&mut session, "L", literal_req(WITNESS));
    assert_eq!(
        exec_fail(&mut session, col_elem("L", "3")).kind(),
        ErrorKind::Fault(FaultKind::Unsupported)
    );
    assert_eq!(
        exec_fail(&mut session, col_slice("L", "2", "1")).kind(),
        ErrorKind::Fault(FaultKind::InvalidInterval)
    );
    assert_eq!(
        exec_fail(&mut session, col_concat("L", "tuple(1)")).kind(),
        ErrorKind::Fault(FaultKind::Unsupported)
    );
    assert_eq!(
        define_fail(&mut session, "L", col_elem("L", "5")).kind(),
        ErrorKind::Fault(FaultKind::Unsupported)
    );
}

#[test]
fn ex5_definitions_store_query_and_roll_back() {
    let mut session = Session::new();
    let req = literal_req(WITNESS).with_input_version(3);
    let (out, _) = define_with(&mut session, "L", req, generous());
    assert_eq!(out.input_version(), 3);
    assert_eq!(out.committed_context_version(), Some(1));
    let defined = match out.result() {
        Ok(Settled::Value(answer)) => answer_to_value(answer),
        other => panic!("expected value, got {other:?}"),
    };
    let queried = session
        .get("L", 1, &mut context(generous()))
        .unwrap()
        .unwrap();
    assert!(queried.as_list().is_some());
    assert!(same_value(&queried, &defined));

    // A failed redefinition and an exhausted work budget change nothing.
    define_fail(&mut session, "L", col_slice("L", "0", "9"));
    let (out, _) = define_with(
        &mut session,
        "L",
        literal_req("list(1)"),
        Limits::new().with_max_work(3),
    );
    assert_limit(out.result().as_ref().unwrap_err(), LimitField::Work);
    assert_eq!(session.version(), 1);
    let snap = snapshot(&session);
    assert_eq!(snap.0, 1);
    assert_eq!(snap.1.len(), 1);
    assert_eq!(snap.1[0].0, "L");
    assert!(same_value(&snap.1[0].1, &defined));

    // A copy keeps the kind, and removing the original keeps the copy.
    define_ok(&mut session, "M", literal_req("L"));
    assert!(session.remove("L", 2, &mut context(generous())).unwrap());
    assert_eq!(exec_shown(&mut session, literal_req("M")), WITNESS);
    assert_eq!(session.clear(3, &mut context(generous())).unwrap(), 1);
    assert!(session.is_empty());
}

#[test]
fn ex6_the_witness_fits_its_exact_cost_and_no_less() {
    // The witness costs (4, 31); binding "L" adds 1 byte -> (4, 32).
    for (limits, fits, expected_field) in [
        (generous().with_max_storage_bytes(32), true, None),
        (
            generous().with_max_storage_bytes(31),
            false,
            Some(LimitField::StorageBytes),
        ),
        (generous().with_max_nodes(4), true, None),
        (generous().with_max_nodes(3), false, Some(LimitField::Nodes)),
    ] {
        let mut session = Session::new();
        let (out, _) = define_with(&mut session, "L", literal_req(WITNESS), limits);
        if fits {
            let val = match out.result() {
                Ok(Settled::Value(answer)) => answer_to_value(answer),
                other => panic!("expected ok, got {other:?}"),
            };
            assert_eq!(value_display(&val), WITNESS);
            assert_eq!(session.version(), 1);
        } else {
            assert_limit(out.result().as_ref().unwrap_err(), expected_field.unwrap());
            assert!(session.is_empty());
            assert_eq!(session.version(), 0);
        }
    }

    // Stateless literal fits at (4, 31) and fails at one node or one byte less.
    for (limits, fits, expected_field) in [
        (generous().with_max_storage_bytes(31), true, None),
        (
            generous().with_max_storage_bytes(30),
            false,
            Some(LimitField::StorageBytes),
        ),
        (generous().with_max_nodes(4), true, None),
        (generous().with_max_nodes(3), false, Some(LimitField::Nodes)),
    ] {
        let (res, _) = stateless_val(&literal_req(WITNESS), limits);
        if fits {
            assert_eq!(value_display(&res.unwrap()), WITNESS);
        } else {
            assert_limit(&res.unwrap_err(), expected_field.unwrap());
        }
    }
}

#[test]
fn ex7_equality_is_three_valued() {
    let mut session = symbols_session();
    define_ok(&mut session, "L", literal_req(WITNESS));
    assert_eq!(
        exec_shown(&mut session, col_equal("list(5)", "tuple(5)")),
        "false"
    );
    assert_eq!(
        exec_shown(&mut session, col_equal("list(p)", "list(q)")),
        "unknown"
    );
    assert_eq!(
        exec_shown(&mut session, col_equal("list(p, 1)", "list(q, 2)")),
        "false"
    );
    assert_eq!(
        exec_shown(&mut session, col_equal("list(p)", "list(p)")),
        "true"
    );
    assert_eq!(exec_shown(&mut session, col_equal("L", WITNESS)), "true");
    assert_eq!(exec_shown(&mut session, col_equal("L", "5")), "false");
}

// ---------------------------------------------------------------------------
// Properties (4 of 4)

#[test]
fn strings_count_slice_and_join_by_characters() {
    let mut sequence = Sequence::new(0x5_7219);
    for _ in 0..150 {
        let characters = generated_text(&mut sequence);
        let mut written = String::new();
        write_text(&characters, &mut written);
        let string = lit(&written);
        assert_eq!(value_text(&string), characters);
        let chars: Vec<char> = characters.chars().collect();
        let n = chars.len();
        assert_eq!(string.length(&mut wide_ctx()).unwrap(), n);
        for (k, character) in chars.iter().enumerate() {
            let found = string.element(k, &mut wide_ctx()).unwrap();
            assert_eq!(value_text(&found), character.to_string());
        }
        let lo = usize::try_from(sequence.next_in(0, n as i64)).unwrap();
        let hi = usize::try_from(sequence.next_in(lo as i64, n as i64)).unwrap();
        let part = string.slice(lo, hi, &mut wide_ctx()).unwrap();
        assert_eq!(value_text(&part), chars[lo..hi].iter().collect::<String>());
        assert!(same_value(
            &string.slice(0, n, &mut wide_ctx()).unwrap(),
            &string
        ));
        let other = lit(&{
            let mut out = String::new();
            write_text(&generated_text(&mut sequence), &mut out);
            out
        });
        let joined = string.concatenate(&other, &mut wide_ctx()).unwrap();
        assert_eq!(
            value_text(&joined),
            format!("{characters}{}", value_text(&other))
        );
        assert!(same_value(&lit(&value_display(&string)), &string));
    }
}

#[test]
fn slices_and_concatenations_follow_the_elements() {
    let mut session = symbols_session();
    let mut sequence = Sequence::new(0x51_1ce5);
    for _ in 0..80 {
        let items = generate_items(&mut sequence, 2, true);
        let more = generate_items(&mut sequence, 2, true);
        let tuple = sequence.next_in(0, 1) == 1;
        let wrap = |items: &[Model]| {
            if tuple {
                Model::Tuple(items.to_vec())
            } else {
                Model::List(items.to_vec())
            }
        };
        let whole = model_value(&mut session, &wrap(&items));
        let n = items.len();
        assert_eq!(whole.length(&mut wide_ctx()).unwrap(), n);
        for (k, item) in items.iter().enumerate() {
            let found = whole.element(k, &mut wide_ctx()).unwrap();
            let expected = model_value(&mut session, item);
            assert!(same_value(&found, &expected), "element {k}");
        }
        let mut ends = [0, 0, 0].map(|_| usize::try_from(sequence.next_in(0, n as i64)).unwrap());
        ends.sort_unstable();
        let [a, b, c] = ends;
        let part = whole.slice(a, c, &mut wide_ctx()).unwrap();
        let expected_part = model_value(&mut session, &wrap(&items[a..c]));
        assert!(same_value(&part, &expected_part));
        assert_eq!(part.length(&mut wide_ctx()).unwrap(), c - a);
        assert!(same_value(
            &whole.slice(0, n, &mut wide_ctx()).unwrap(),
            &whole
        ));
        let left = whole.slice(a, b, &mut wide_ctx()).unwrap();
        let right = whole.slice(b, c, &mut wide_ctx()).unwrap();
        assert!(same_value(
            &left.concatenate(&right, &mut wide_ctx()).unwrap(),
            &part
        ));
        let other = model_value(&mut session, &wrap(&more));
        let joined = whole.concatenate(&other, &mut wide_ctx()).unwrap();
        let all: Vec<Model> = items.iter().chain(&more).cloned().collect();
        let expected_all = model_value(&mut session, &wrap(&all));
        assert!(same_value(&joined, &expected_all));
        assert_eq!(joined.length(&mut wide_ctx()).unwrap(), n + more.len());
    }
}

#[test]
fn equality_agrees_with_a_recursive_reference() {
    let mut session = symbols_session();
    let mut sequence = Sequence::new(0xe9_a1);
    for _ in 0..200 {
        let a = generate(&mut sequence, 3, true);
        let b = if sequence.next_in(0, 3) == 0 {
            generate(&mut sequence, 3, true)
        } else {
            perturb(&mut sequence, &a)
        };
        let x = model_value(&mut session, &a);
        let y = model_value(&mut session, &b);
        case(
            format!("{} and {}", model_source(&a), model_source(&b)),
            || {
                assert_eq!(x.equal(&y, &mut wide_ctx()).unwrap(), reference(&a, &b));
                assert_eq!(y.equal(&x, &mut wide_ctx()).unwrap(), reference(&b, &a));
                assert_eq!(same_value(&x, &y), a == b);
                assert_eq!(x.equal(&x, &mut wide_ctx()).unwrap(), reference(&a, &a));
            },
        );
    }
}

#[test]
fn displays_of_strings_numbers_and_containers_read_back() {
    let mut session = Session::new();
    let mut sequence = Sequence::new(0xd15_b1a7);
    for _ in 0..120 {
        let items = generate_items(&mut sequence, 3, true);
        let model = without_symbols(&if sequence.next_in(0, 1) == 0 {
            Model::List(items)
        } else {
            Model::Tuple(items)
        });
        let built = model_value(&mut session, &model);
        let display = value_display(&built);
        case(&display, || {
            let parsed = lit(&display);
            assert!(same_value(&parsed, &built));
            assert_eq!(value_display(&parsed), display);
        });
    }
    let wide_model = Model::List((0..200).map(Model::Number).collect());
    let deep_model = (0..40).fold(Model::Text("é".into()), |inner, level| {
        if level % 2 == 0 {
            Model::List(vec![inner])
        } else {
            Model::Tuple(vec![inner, Model::Number(level)])
        }
    });
    for model in [wide_model, deep_model] {
        let built = lit(&model_source(&model));
        assert!(same_value(&lit(&value_display(&built)), &built));
    }
}

// ---------------------------------------------------------------------------
// Constructions (2 of 2)

#[test]
fn every_entry_point_builds_the_same_value() {
    let mut session = Session::new();
    let expected = lit(WITNESS);
    let five = define_ok(&mut session, "five", Request::new("eval", "", "5"));
    let a = define_ok(&mut session, "a", literal_req("\"a\""));
    let seven = num(7);
    let from_values = Value::from_list(
        List::from_values(&[five, seven.clone(), a], &mut wide_ctx()).unwrap(),
        &mut wide_ctx(),
    )
    .unwrap();
    assert!(same_value(&from_values, &expected));
    assert!(same_value(
        &exec_val(&mut session, literal_req("list(five, 7, a)")),
        &expected
    ));
    assert!(same_value(
        &exec_val(&mut session, literal_req("list(10/2, 3+4, \"a\")")),
        &expected
    ));
    let half = lit("1/2");
    let kilo = lit("1024");
    let expected_tuple = Value::from_tuple(
        Tuple::from_values(&[half, kilo], &mut wide_ctx()).unwrap(),
        &mut wide_ctx(),
    )
    .unwrap();
    assert!(same_value(&lit("tuple(1/3 + 1/6, 2^10)"), &expected_tuple));
    assert!(same_value(
        &expected.clone_checked(&mut wide_ctx()).unwrap(),
        &expected
    ));
    let l_val = define_ok(&mut session, "L", literal_req(WITNESS));
    assert!(same_value(
        &exec_val(&mut session, literal_req("L")),
        &expected
    ));
    let wrapped = Value::from_tuple(
        Tuple::from_values(&[l_val], &mut wide_ctx()).unwrap(),
        &mut wide_ctx(),
    )
    .unwrap();
    assert!(same_value(&wrapped, &lit(&format!("tuple({WITNESS})"))));
    let empty_list = Value::from_list(
        List::from_values(&[], &mut wide_ctx()).unwrap(),
        &mut wide_ctx(),
    )
    .unwrap();
    assert!(same_value(&empty_list, &lit("list()")));
    // `literal` reads scalar numbers as terms.
    let seven_lit = exec_val(&mut session, literal_req("7"));
    assert!(same_value(&seven_lit, &seven));
}

#[test]
fn bound_names_are_copied_whole_with_their_types() {
    let mut session = Session::new();
    // `expand` returns a canonical term; replace the frozen matrix element with
    // a typed non-term value of release 0.3 (`RealSet`).
    define_ok(&mut session, "P", Request::new("expand", "x", "(x+1)^2"));
    define_ok(&mut session, "S", Request::new("set", "", "Icc(1, 2)"));
    define_ok(&mut session, "k", Request::new("simplify", "", "2"));
    define_ok(&mut session, "j", Request::new("eval", "", "2"));
    define_ok(&mut session, "L", literal_req(WITNESS));
    let built = exec_val(&mut session, literal_req("list(P, S, k, j, L)"));
    assert_eq!(
        value_display(&built),
        "list(1 + 2*x + x^2, Icc(1, 2), 2, 2, list(5, 7, \"a\"))"
    );
    let kinds: Vec<_> = (0..5)
        .map(|index| built.element(index, &mut wide_ctx()).unwrap())
        .collect();
    assert!(kinds[0].as_term().is_some(), "{:?}", kinds[0]);
    assert_eq!(value_display(&kinds[0]), "1 + 2*x + x^2");
    assert_eq!(kinds[1].kind_name(), "real-set");
    assert_eq!(value_display(&kinds[1]), "Icc(1, 2)");
    assert!(kinds[2].as_term().is_some(), "{:?}", kinds[2]);
    assert!(same_value(&kinds[2], &num(2)));
    assert!(same_value(&kinds[3], &num(2)));
    assert!(kinds[4].as_list().is_some(), "{:?}", kinds[4]);
    // Symbolic expressions and numbers share `term`, so both compare equal.
    assert_eq!(
        exec_shown(&mut session, col_equal("list(k)", "list(2)")),
        "true"
    );
    assert_eq!(exec_shown(&mut session, col_equal("k", "2")), "true");
    assert_eq!(
        exec_shown(&mut session, col_equal("list(j)", "list(2)")),
        "true"
    );
    assert_eq!(
        exec_shown(&mut session, literal_req("list(j + 1)")),
        "list(3)"
    );
    assert_eq!(
        exec_fail(&mut session, literal_req("list(L + 1)")).kind(),
        ErrorKind::Fault(FaultKind::Unsupported)
    );
}

// ---------------------------------------------------------------------------
// Boundaries (12 of 12)

// The name of the operation and the operand that an error is about are in its frame.
#[test]
fn every_error_row_names_its_operation() {
    let mut session = Session::new();
    define_ok(&mut session, "L", literal_req(WITNESS));
    define_ok(&mut session, "M", literal_req("[[1]]"));
    define_functions(&mut session, &["fn f(x) = x"]);
    define_ok(&mut session, "e", literal_req("x + 1"));
    let mismatch = FaultKind::Unsupported;
    for (request, kind, operand) in [
        (col_len("5"), mismatch, 0),
        (col_elem("5", "0"), mismatch, 0),
        (col_len("f"), mismatch, 0),
        (col_elem("f", "0"), mismatch, 0),
        (col_slice("f", "0", "0"), mismatch, 0),
        (col_len("e"), mismatch, 0),
        (col_elem("L", "L"), mismatch, 1),
        (col_elem("L", "1/2"), mismatch, 1),
        (col_elem("L", "-1"), mismatch, 1),
        (col_elem("L", "2^64"), mismatch, 1),
        (col_slice("L", "0", "4"), mismatch, 0),
        (col_slice("L", "-1", "2"), mismatch, 1),
        (col_slice("L", "3", "2"), FaultKind::InvalidInterval, 0),
        (col_concat("\"a\"", "list()"), mismatch, 0),
        (col_concat("1", "2"), mismatch, 0),
    ] {
        let err = exec_fail(&mut session, request.clone());
        assert_eq!(err.kind(), ErrorKind::Fault(kind), "{request:?}");
        let frames = err.frames().iter();
        let frames: Vec<_> = frames.map(|f| (f.name(), f.operand_index())).collect();
        let named = (request.operation.as_str(), operand);
        assert_eq!(frames, [named], "{request:?}");
    }
    // `[[1]]` is a list with one element here, and no matrix.
    assert_eq!(
        exec_shown(&mut session, col_slice("M", "0", "1")),
        "list(list(1))"
    );
}

#[test]
fn positions_are_evaluated_as_closed_scalar_expressions() {
    let mut session = Session::new();
    define_ok(&mut session, "L", literal_req(WITNESS));
    // `i` is a reserved name and cannot be bound.
    assert_eq!(
        define_fail(&mut session, "i", Request::new("simplify", "", "1")).kind(),
        ErrorKind::Fault(FaultKind::Unsupported)
    );
    define_ok(&mut session, "idx", Request::new("simplify", "", "1"));
    define_ok(&mut session, "n", Request::new("eval", "", "1"));
    define_ok(&mut session, "k", Request::new("simplify", "", "1"));
    define_ok(&mut session, "one", Request::new("eval", "", "1"));
    assert!(same_value(
        &exec_val(&mut session, col_elem("L", "idx")),
        &num(7)
    ));
    assert!(same_value(
        &exec_val(&mut session, col_elem("L", "n")),
        &num(7)
    ));
    assert_eq!(exec_shown(&mut session, col_elem("L", "k+1")), "\"a\"");
    assert_eq!(
        exec_shown(&mut session, col_slice("L", "k-1", "2*k")),
        "list(5, 7)"
    );
    assert!(same_value(
        &exec_val(&mut session, col_elem("L", "2 - one")),
        &num(7)
    ));
    assert_eq!(
        exec_fail(&mut session, col_elem("L", "missing")).kind(),
        ErrorKind::Fault(FaultKind::UnknownSymbol)
    );
    let err = exec_fail(&mut session, col_slice("L", "0", "L"));
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Unsupported));
    assert_eq!(err.frames()[0].operand_index(), 2);
    assert_eq!(
        exec_fail(&mut session, col_elem("L", "1+")).kind(),
        ErrorKind::Fault(FaultKind::Syntax)
    );
}

#[test]
fn errors_follow_their_priorities() {
    let mut session = Session::new();
    define_ok(&mut session, "L", literal_req(WITNESS));
    // The kind of the input is judged before the position.
    let err = exec_fail(&mut session, col_elem("1", "99"));
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Unsupported));
    assert_eq!(err.frames()[0].operand_index(), 0);
    assert_eq!(
        exec_fail(&mut session, col_slice("L", "5", "4")).kind(),
        ErrorKind::Fault(FaultKind::Unsupported)
    );
    assert_eq!(
        exec_fail(&mut session, col_elem("1", "missing")).kind(),
        ErrorKind::Fault(FaultKind::UnknownSymbol)
    );
    assert_eq!(
        exec_fail(&mut session, col_concat("missing", "1+")).kind(),
        ErrorKind::Fault(FaultKind::UnknownSymbol)
    );
    assert_eq!(
        exec_fail(&mut session, col_concat("list(1", "missing")).kind(),
        ErrorKind::Fault(FaultKind::Syntax)
    );

    // A list and a tuple are a type mismatch even when their concatenation
    // would exceed the storage budget, tested both in a session and statelessly.
    let big_text = "a".repeat(20_000);
    let list_src = format!("list(\"{big_text}\")");
    let tuple_src = format!("tuple(\"{big_text}\")");

    let mut big = Session::new();
    let a_val = define_ok(&mut big, "A", literal_req(&list_src));
    let b_val = define_ok(&mut big, "B", literal_req(&tuple_src));
    let session_bytes = a_val.storage().bytes + 1 + b_val.storage().bytes + 1;
    let session_limits = generous().with_max_storage_bytes(session_bytes + 30_000);
    let (mismatch_out, _) = exec_with(&mut big, col_concat("A", "B"), session_limits);
    assert_eq!(
        mismatch_out.result().as_ref().unwrap_err().kind(),
        ErrorKind::Fault(FaultKind::Unsupported)
    );
    let (limit_out, _) = exec_with(&mut big, col_concat("A", "A"), session_limits);
    assert_limit(
        limit_out.result().as_ref().unwrap_err(),
        LimitField::StorageBytes,
    );

    let stateless_limits = generous().with_max_storage_bytes(30_000);
    let (res, _) = stateless_val(&col_concat(&list_src, &tuple_src), stateless_limits);
    assert_eq!(
        res.unwrap_err().kind(),
        ErrorKind::Fault(FaultKind::Unsupported)
    );
    let (res, _) = stateless_val(&col_concat(&list_src, &list_src), stateless_limits);
    assert_limit(&res.unwrap_err(), LimitField::StorageBytes);
}

#[test]
fn empty_values_and_empty_slices() {
    let mut session = Session::new();
    define_ok(&mut session, "L", literal_req(WITNESS));
    assert!(same_value(
        &exec_val(&mut session, col_len("list()")),
        &num(0)
    ));
    assert!(same_value(
        &exec_val(&mut session, col_len("\"\"")),
        &num(0)
    ));
    for k in 0..=3 {
        let pos = k.to_string();
        assert_eq!(
            exec_shown(&mut session, col_slice("L", &pos, &pos)),
            "list()"
        );
    }
    assert_eq!(
        exec_shown(&mut session, col_slice("tuple()", "0", "0")),
        "tuple()"
    );
    assert_eq!(exec_shown(&mut session, col_concat("\"\"", "\"\"")), "\"\"");
    assert_eq!(
        exec_fail(&mut session, col_elem("list()", "0")).kind(),
        ErrorKind::Fault(FaultKind::Unsupported)
    );
    assert_eq!(
        exec_fail(&mut session, col_elem("\"\"", "0")).kind(),
        ErrorKind::Fault(FaultKind::Unsupported)
    );
}

#[test]
fn displays_determine_the_kind() {
    let mut session = Session::new();
    // Bracket syntax parses as nested lists.
    let nested_list = exec_val(&mut session, literal_req("list(list(1, 2), list(3, 4))"));
    let bracket_list = exec_val(&mut session, literal_req("[[1, 2], [3, 4]]"));
    assert_eq!(value_display(&nested_list), "list(list(1, 2), list(3, 4))");
    assert_eq!(value_display(&nested_list), value_display(&bracket_list));
    assert!(same_value(&nested_list, &bracket_list));
    assert_eq!(
        exec_shown(
            &mut session,
            col_equal("list(list(1, 2), list(3, 4))", "[[1, 2], [3, 4]]")
        ),
        "true"
    );

    // Distinct value kinds have distinct displays and compare false.
    let l = define_ok(&mut session, "L", literal_req("list(1, 2)"));
    let s = define_ok(&mut session, "S", Request::new("set", "", "Icc(1, 2)"));
    assert_eq!(value_display(&l), "list(1, 2)");
    assert_ne!(value_display(&l), value_display(&s));
    assert!(!same_value(&l, &s));
    assert_eq!(exec_shown(&mut session, col_equal("L", "S")), "false");

    let t = define_ok(&mut session, "T", literal_req("tuple(5)"));
    let n = define_ok(&mut session, "N", Request::new("eval", "", "(5)"));
    assert_eq!(value_display(&t), "tuple(5)");
    assert_ne!(value_display(&t), value_display(&n));
    assert!(!same_value(&t, &n));
    assert_eq!(exec_shown(&mut session, col_equal("T", "N")), "false");

    let string = exec_val(&mut session, literal_req("\"list(1, 2)\""));
    assert_eq!(value_display(&string), "\"list(1, 2)\"");
    assert!(!same_value(&string, &l));
    assert_eq!(
        exec_shown(&mut session, col_equal("\"list(1, 2)\"", "list(1, 2)")),
        "false"
    );

    let kinds = ["\"\"", "list()", "tuple()"];
    for (i, a) in kinds.iter().enumerate() {
        for b in &kinds[i + 1..] {
            assert_eq!(
                exec_shown(&mut session, col_equal(a, b)),
                "false",
                "{a} and {b}"
            );
        }
    }
}

#[test]
fn string_escapes_read_back_as_their_characters() {
    let mut session = Session::new();
    for (source, characters, display) in [
        (r#""a\"b""#, "a\"b", r#""a\"b""#),
        (r#""a\\b""#, "a\\b", r#""a\\b""#),
        (r#""line\nbreak""#, "line\nbreak", r#""line\nbreak""#),
        (r#""\r\t""#, "\r\t", r#""\r\t""#),
        (
            r#""\u{1}\u{7F}\u{9f}""#,
            "\u{1}\u{7f}\u{9f}",
            r#""\u{1}\u{7f}\u{9f}""#,
        ),
        (r#""\u{e9}\u{1F600}""#, "é😀", "\"é😀\""),
        (r#""\\u{41}""#, "\\u{41}", r#""\\u{41}""#),
    ] {
        let built = exec_val(&mut session, literal_req(source));
        assert_eq!(value_text(&built), characters, "{source}");
        assert_eq!(value_display(&built), display, "{source}");
        let round_trip = exec_val(&mut session, literal_req(display));
        assert!(same_value(&round_trip, &built), "{display}");
    }
}

#[test]
fn malformed_literals_are_syntax_errors() {
    let mut session = Session::new();
    for source in [
        "list(1, 2",
        "tuple(list(1)",
        "\"abc",
        r#""a\qb""#,
        r#""\u{D800}""#,
        "\"a\u{1}b\"",
        "list(1) x",
        "list(1,)",
    ] {
        let err = exec_fail(&mut session, literal_req(source));
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Syntax), "{source}");
    }
    assert!(session.is_empty());
}

#[test]
fn matrix_and_set_literals_and_zeros_keep_their_meaning() {
    let mut session = Session::new();
    // Bracket literals parse as nested lists.
    let nested_list = exec_answer(&mut session, literal_req("[[1, 2], [3, 4]]"));
    assert!(matches!(nested_list, Answer::List(_)));
    assert_eq!(answer_display(&nested_list), "list(list(1, 2), list(3, 4))");

    assert_eq!(
        exec_shown(&mut session, Request::new("set", "", "Icc(1, 2)")),
        "Icc(1, 2)"
    );
    let membership = exec_answer(
        &mut session,
        Request::new("contains", "", "Icc(1, 2)").with_operand("point", "3/2"),
    );
    let Answer::Query(query) = membership else {
        panic!("expected Answer::Query, got {membership:?}");
    };
    assert_eq!(query.truth(), Truth::True);
    assert_eq!(
        exec_shown(&mut session, Request::new("eval", "", "(1+2)*3")),
        "9"
    );
}

#[test]
fn list_and_tuple_remain_binding_names() {
    let mut session = Session::new();
    define_ok(&mut session, "list", Request::new("eval", "", "3"));
    assert_eq!(
        exec_shown(&mut session, Request::new("eval", "", "list")),
        "3"
    );
    assert_eq!(
        exec_shown(&mut session, Request::new("eval", "", "list + 1")),
        "4"
    );
    define_ok(&mut session, "tuple", Request::new("eval", "", "2"));
    assert_eq!(
        exec_shown(&mut session, Request::new("eval", "", "tuple*tuple")),
        "4"
    );
    assert_eq!(
        exec_shown(&mut session, literal_req("list(list, tuple)")),
        "list(3, 2)"
    );
    assert_eq!(
        exec_shown(&mut session, literal_req("tuple(list)")),
        "tuple(3)"
    );
}

#[test]
fn the_text_of_a_string_is_never_parsed() {
    let mut session = Session::new();
    for (source, characters) in [
        (r#""1/0""#, "1/0"),
        (r#""a;b""#, "a;b"),
        (r#""a|b""#, "a|b"),
        (r#""x --work 1""#, "x --work 1"),
        (r#""{""#, "{"),
        (r#""p then q""#, "p then q"),
        (r#""a\";b""#, "a\";b"),
        (r#""list(1, 2)""#, "list(1, 2)"),
        (r#""missing""#, "missing"),
    ] {
        assert_eq!(
            value_text(&exec_val(&mut session, literal_req(source))),
            characters,
            "{source}"
        );
        let elem = exec_val(&mut session, col_elem(&format!("list({source})"), "0"));
        assert_eq!(value_text(&elem), characters, "{source}");
        let len = exec_val(&mut session, col_len(source));
        assert!(
            same_value(&len, &num(characters.chars().count() as i64)),
            "{source}"
        );
    }
}

#[test]
fn values_pass_between_requests_as_values() {
    let mut session = symbols_session();
    define_ok(&mut session, "S", Request::new("set", "", "Icc(1, 2)"));
    let defined = define_ok(
        &mut session,
        "L",
        literal_req("list(p, S, \"a, b\", tuple(1/3))"),
    );
    let display = value_display(&defined);
    assert_eq!(display, "list(x, Icc(1, 2), \"a, b\", tuple(1/3))");

    let queried = session
        .get("L", session.version(), &mut wide_ctx())
        .unwrap()
        .unwrap();
    assert!(same_value(&queried, &defined));

    // The display of the real set cannot be read back as a literal; the parser
    // rejects `Icc` with a syntax error at bytes 8..11.
    let parse_err = parse_literal(&display, &mut wide_ctx()).unwrap_err();
    assert_eq!(parse_err.kind(), ErrorKind::Fault(FaultKind::Syntax));
    assert_eq!(parse_err.span(), Span::new(8, 11));
    let (cmd_res, _) = stateless_val(&literal_req(&display), generous());
    let cmd_err = cmd_res.unwrap_err();
    assert_eq!(cmd_err.kind(), ErrorKind::Fault(FaultKind::Syntax));
    assert_eq!(cmd_err.span(), Span::new(8, 11));

    // Passing `L` by name within the session carries the stored value whole.
    let passed = exec_val(&mut session, literal_req("L"));
    assert!(same_value(&passed, &defined));
    assert!(same_value(&exec_val(&mut session, col_len("L")), &num(4)));
    assert_eq!(exec_shown(&mut session, col_equal("L", "L")), "true");
    let copied = define_ok(&mut session, "M", literal_req("L"));
    assert!(same_value(&copied, &defined));
}

#[test]
fn session_rules_apply_to_collection_values() {
    let mut session = Session::new();
    let err = define_fail(&mut session, "1L", literal_req(WITNESS));
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::InvalidBinding));

    // Binding name validation runs before value storage checks.
    let (out, _) = define_with(
        &mut session,
        "a b",
        literal_req(WITNESS),
        generous().with_max_storage_bytes(1),
    );
    assert_eq!(
        out.result().as_ref().unwrap_err().kind(),
        ErrorKind::Fault(FaultKind::InvalidBinding)
    );

    let long_name = "n".repeat(usize::try_from(Limits::new().max_input_bytes).unwrap() + 1);
    let err = define_fail(&mut session, &long_name, literal_req(WITNESS));
    assert_limit(&err, LimitField::InputBytes);

    // `a` and `b` hold 64 bytes; `WITNESS` needs 31 more while it is computed.
    // A new name adds one byte at commit, while replacement releases the old value:
    // 94 rejects both `c` and replacing `a`; 95 rejects `c` (`Required(96)`) while
    // admitting replacement of `a`; 96 admits `c`.
    let room_tight = generous().with_max_storage_bytes(94);
    let room = generous().with_max_storage_bytes(95);
    let room_wide = generous().with_max_storage_bytes(96);
    for name in ["a", "b"] {
        let (out, _) = define_with(&mut session, name, literal_req(WITNESS), room);
        assert!(out.result().is_ok());
    }
    let before_c = snapshot(&session);
    for name in ["c", "a"] {
        let (out, _) = define_with(&mut session, name, literal_req(WITNESS), room_tight);
        assert_limit(out.result().as_ref().unwrap_err(), LimitField::StorageBytes);
        assert_eq!(session.version(), 2);
        assert!(same_snapshot(&before_c, &snapshot(&session)));
    }
    let (out, _) = define_with(&mut session, "c", literal_req(WITNESS), room);
    let err = out.result().as_ref().unwrap_err();
    assert_limit(err, LimitField::StorageBytes);
    assert_eq!(
        err.exceeded().unwrap().amount(),
        LimitAmount::Required(96),
        "{err:?}"
    );
    assert_eq!(session.version(), 2);
    assert!(same_snapshot(&before_c, &snapshot(&session)));
    let (out, _) = define_with(&mut session, "a", literal_req(WITNESS), room);
    assert!(out.result().is_ok());
    assert_eq!((session.len(), session.version()), (2, 3));
    let (out, _) = define_with(&mut session, "c", literal_req(WITNESS), room_wide);
    assert!(out.result().is_ok());
    assert_eq!((session.len(), session.version()), (3, 4));
}

// ---------------------------------------------------------------------------
// Resources (12 of 12)

#[test]
fn each_limit_of_the_value_budget_is_exact() {
    let mut sequence = Sequence::new(0xb0d_9e7);
    for _ in 0..60 {
        let model = Model::List(generate_items(&mut sequence, 3, false));
        let src = model_source(&model);
        let built = lit(&src);
        let (nodes, bytes) = model_cost(&model);
        case(&src, || {
            for (fits, above, field) in [
                (
                    generous().with_max_nodes(nodes),
                    generous().with_max_nodes(nodes - 1),
                    LimitField::Nodes,
                ),
                (
                    generous().with_max_storage_bytes(bytes),
                    generous().with_max_storage_bytes(bytes - 1),
                    LimitField::StorageBytes,
                ),
            ] {
                let cloned = built.clone_checked(&mut context(fits)).unwrap();
                assert!(same_value(&cloned, &built));
                let err = built.clone_checked(&mut context(above)).unwrap_err();
                assert_limit(&err, field);
                let parsed = parse_literal(&src, &mut context(fits)).unwrap();
                assert!(same_value(&parsed, &built));
                let err = parse_literal(&src, &mut context(above)).unwrap_err();
                assert_limit(&err, field);
            }
        });
    }
}

#[test]
fn concatenations_cost_their_operands_less_one_container() {
    let mut sequence = Sequence::new(0xc0_7ca7);
    for _ in 0..60 {
        let a = generate_items(&mut sequence, 2, false);
        let b = generate_items(&mut sequence, 2, false);
        let (an, ab) = model_cost(&Model::Tuple(a.clone()));
        let (bn, bb) = model_cost(&Model::Tuple(b.clone()));
        let joined: Vec<Model> = a.iter().chain(&b).cloned().collect();
        let (nodes, bytes) = model_cost(&Model::Tuple(joined));
        assert_eq!((nodes, bytes), (an + bn - 1, ab + bb - 8));
        let x = lit(&model_source(&Model::Tuple(a)));
        let y = lit(&model_source(&Model::Tuple(b)));
        let fits = generous()
            .with_max_storage_bytes(bytes)
            .with_max_nodes(nodes);
        assert!(x.concatenate(&y, &mut context(fits)).is_ok());
        if bytes > ab.max(bb) {
            let err = x
                .concatenate(
                    &y,
                    &mut context(generous().with_max_storage_bytes(bytes - 1)),
                )
                .unwrap_err();
            assert_limit(&err, LimitField::StorageBytes);
        }
        if nodes > an.max(bn) {
            let err = x
                .concatenate(&y, &mut context(generous().with_max_nodes(nodes - 1)))
                .unwrap_err();
            assert_limit(&err, LimitField::Nodes);
        }
    }
}

// The string costs one node and 20,008 bytes, its concatenation with itself 40,008
// bytes; the frame of the call holds the parameter.
#[test]
fn concatenations_inside_calls_count_the_active_frames() {
    let mut session = Session::new();
    let a = "a".repeat(20_000);
    define_ok(&mut session, "long", literal_req(&format!("\"{a}\"")));
    define_functions(&mut session, &["fn twice(s) := { run col-concat(s, s) }"]);
    let mut call = |bytes: u64| {
        let limits = generous().with_max_storage_bytes(bytes);
        let request = Request::new("call", "", "call twice(long)");
        exec_with(&mut session, request, limits).0
    };
    for (bytes, scope) in [
        // Too little for the value, and enough for it but not beside the frame and the
        // operands that wait.
        (30_000, LimitScope::Temporary),
        (50_000, LimitScope::Temporary),
    ] {
        let outcome = call(bytes);
        let err = outcome.result().as_ref().unwrap_err();
        assert_limit(err, LimitField::StorageBytes);
        let found = err.exceeded().unwrap().scope();
        assert_eq!(found, Some(scope), "{bytes}");
    }
    let outcome = call(150_000);
    let Ok(Settled::Value(answer)) = outcome.result() else {
        panic!("{outcome:?}");
    };
    assert_eq!(value_text(&answer_to_value(answer)), a.repeat(2));
}

// Each copy of the parameter fits beside the frame, but not all three arguments that
// wait for the call.
#[test]
fn pending_values_inside_calls_count_toward_the_totals() {
    let mut session = Session::new();
    let a = "a".repeat(20_000);
    define_ok(&mut session, "long", literal_req(&format!("\"{a}\"")));
    define_functions(
        &mut session,
        &[
            "fn three(x, y, z) := { run col-len(x) }",
            "fn spread(s) := { call three(s, s, s) }",
        ],
    );
    let mut call = |bytes: u64| {
        let limits = generous().with_max_storage_bytes(bytes);
        let request = Request::new("call", "", "call spread(long)");
        exec_with(&mut session, request, limits).0
    };
    let outcome = call(70_000);
    let err = outcome.result().as_ref().unwrap_err();
    assert_limit(err, LimitField::StorageBytes);
    let outcome = call(150_000);
    let Ok(Settled::Value(answer)) = outcome.result() else {
        panic!("{outcome:?}");
    };
    assert_eq!(answer_display(answer), "20000");
}

#[test]
fn the_aggregate_budget_counts_every_binding_with_replacement_credit() {
    // Each binding of a one-letter name to `"abc"` costs 1 node and 1 + 8 + 3 = 12 bytes.
    let limits = generous().with_max_nodes(2).with_max_storage_bytes(24);
    let mut session = Session::new();
    let (out, _) = define_with(&mut session, "a", literal_req("\"abc\""), limits);
    assert!(out.result().is_ok());
    let (out, _) = define_with(&mut session, "b", literal_req("\"abc\""), limits);
    assert!(out.result().is_ok());
    let before = snapshot(&session);

    let (out, _) = define_with(&mut session, "c", literal_req("\"\""), limits);
    assert_eq!(
        out.result().as_ref().unwrap_err().kind(),
        ErrorKind::ResourceLimit
    );
    let (out, _) = define_with(&mut session, "a", literal_req("\"abcd\""), limits);
    assert_eq!(
        out.result().as_ref().unwrap_err().kind(),
        ErrorKind::ResourceLimit
    );
    // Replacement holds old and new values during evaluation (no replacement credit).
    let (out, _) = define_with(&mut session, "a", literal_req("\"xyz\""), limits);
    assert_eq!(
        out.result().as_ref().unwrap_err().kind(),
        ErrorKind::ResourceLimit
    );
    assert!(same_snapshot(&snapshot(&session), &before));

    // Exact replacement boundary: old total (2, 24) + new value (1, 11) = (3, 35).
    let (out, _) = define_with(
        &mut session,
        "a",
        literal_req("\"xyz\""),
        generous().with_max_nodes(2).with_max_storage_bytes(35),
    );
    assert_limit(out.result().as_ref().unwrap_err(), LimitField::Nodes);
    let (out, _) = define_with(
        &mut session,
        "a",
        literal_req("\"xyz\""),
        generous().with_max_nodes(3).with_max_storage_bytes(34),
    );
    assert_limit(out.result().as_ref().unwrap_err(), LimitField::StorageBytes);
    assert!(same_snapshot(&snapshot(&session), &before));

    let (out, _) = define_with(
        &mut session,
        "a",
        literal_req("\"xyz\""),
        generous().with_max_nodes(3).with_max_storage_bytes(35),
    );
    assert!(out.result().is_ok());

    // Replacing `b` with `list()` (1, 8): old total (2, 24) + (1, 8) = (3, 32).
    let (out, _) = define_with(
        &mut session,
        "b",
        literal_req("list()"),
        generous().with_max_nodes(3).with_max_storage_bytes(31),
    );
    assert_limit(out.result().as_ref().unwrap_err(), LimitField::StorageBytes);
    let (out, _) = define_with(
        &mut session,
        "b",
        literal_req("list()"),
        generous().with_max_nodes(3).with_max_storage_bytes(32),
    );
    assert!(out.result().is_ok());
    assert_eq!(session.version(), 4);
}

#[test]
fn stored_values_are_revalidated_under_the_receiving_limits() {
    let mut session = Session::new();
    let l_val = define_ok(&mut session, "L", literal_req("list(1, tuple(2^100))"));
    let s_val = define_ok(
        &mut session,
        "S",
        literal_req(&format!("\"{}\"", "a".repeat(500))),
    );
    assert_eq!(session.version(), 2);

    // Unused bindings are not revalidated against `max_integer_bits`.
    for bits in [101_u64, 100] {
        let limits = generous().with_max_integer_bits(bits);
        let (out, _) = exec_with(&mut session, Request::new("simplify", "", "1"), limits);
        assert!(out.result().is_ok(), "bits={bits}");
        assert!(session.get("L", 2, &mut context(limits)).unwrap().is_some());
    }

    // Aggregate session storage counts both bindings plus the result term `1` (5 bytes).
    let total_bytes = l_val.storage().bytes + 1 + s_val.storage().bytes + 1;
    let one_bytes = num(1).storage().bytes;
    let (ok_out, _) = exec_with(
        &mut session,
        Request::new("simplify", "", "1"),
        generous().with_max_storage_bytes(total_bytes + one_bytes),
    );
    assert!(ok_out.result().is_ok());
    let (fail_out, _) = exec_with(
        &mut session,
        Request::new("simplify", "", "1"),
        generous().with_max_storage_bytes(total_bytes + one_bytes - 1),
    );
    assert_limit(
        fail_out.result().as_ref().unwrap_err(),
        LimitField::StorageBytes,
    );

    // `Session::get` checks only the read binding's own storage.
    let l_bytes = l_val.storage().bytes;
    assert!(
        session
            .get(
                "L",
                2,
                &mut context(generous().with_max_storage_bytes(l_bytes))
            )
            .unwrap()
            .is_some()
    );
    let err = session
        .get(
            "L",
            2,
            &mut context(generous().with_max_storage_bytes(l_bytes - 1)),
        )
        .unwrap_err();
    assert_limit(&err, LimitField::StorageBytes);
    assert_eq!(session.version(), 2);
}

#[test]
fn every_insufficient_budget_fails_and_the_exact_budget_succeeds() {
    let requests = [
        (
            "nested literal",
            literal_req("list(5, 7, \"aé\", tuple(\"b\", list()))"),
        ),
        ("concat", col_concat("L", "list(\"c\", 9)")),
        ("slice", col_slice("S", "3", "30")),
        ("elem", col_elem("L", "1+1")),
        ("len", col_len("S")),
        ("equal", col_equal("L", WITNESS)),
        ("copy S", literal_req("S")),
    ];

    for (label, req) in requests {
        let mut measured = measured_session();
        let (out, ctx) = define_with(&mut measured, "R", req.clone(), generous());
        let expected = match out.result() {
            Ok(Settled::Value(answer)) => answer_to_value(answer),
            other => panic!("{label}: expected ok, got {other:?}"),
        };
        let needed = ctx.work_used();
        assert!(needed > 0, "{label}");

        let mut session = measured_session();
        let before = snapshot(&session);
        for budget in 0..needed {
            for armed in [false, true] {
                let limits = generous().with_max_work(budget);
                let mut req_ctx = if armed {
                    context_with_clock(limits, FakeClock::at(10)).with_deadline(1_000_000)
                } else {
                    context(limits)
                };
                let stamped = req.clone().with_context_version(session.version());
                let out = session.define("R", &stamped, &mut req_ctx);
                assert_eq!(req_ctx.retained(), Storage::ZERO);
                assert!(req_ctx.work_used() <= budget, "{label} at {budget}");
                assert_limit(out.result().as_ref().unwrap_err(), LimitField::Work);
            }
        }
        assert!(same_snapshot(&snapshot(&session), &before), "{label}");

        for budget in [needed, needed + 1, 2 * needed] {
            let mut session = measured_session();
            let (out, ctx) = define_with(
                &mut session,
                "R",
                req.clone(),
                generous().with_max_work(budget),
            );
            let actual = match out.result() {
                Ok(Settled::Value(answer)) => answer_to_value(answer),
                other => panic!("{label} at {budget}: expected ok, got {other:?}"),
            };
            assert!(same_value(&actual, &expected), "{label}");
            assert_eq!(ctx.work_used(), needed, "{label}");
            assert_eq!(session.version(), 3);
        }
    }
}

#[test]
fn cancelled_and_expired_contexts_fail_at_the_first_charge() {
    let mut session = measured_session();
    let before = snapshot(&session);
    for req in [literal_req(WITNESS), col_len("S"), literal_req("L")] {
        for expired in [false, true] {
            let mut req_ctx = if expired {
                context_with_clock(Limits::new(), FakeClock::at(10)).with_deadline(10)
            } else {
                let flag = CancelFlag::new();
                flag.cancel();
                Context::new(Limits::new(), flag)
            };
            let stamped = req.clone().with_context_version(2);
            let out = session.execute(&stamped, &mut req_ctx);
            let expected_kind = if expired {
                ErrorKind::DeadlineExceeded
            } else {
                ErrorKind::Cancelled
            };
            assert_eq!(out.result().as_ref().unwrap_err().kind(), expected_kind);
            assert_eq!(req_ctx.work_used(), 0);
            assert_eq!(req_ctx.retained(), Storage::ZERO);
        }
    }
    assert!(same_snapshot(&snapshot(&session), &before));
}

#[test]
fn copies_are_charged_their_cost_and_failures_keep_the_operands() {
    let mut session = Session::new();
    let s = define_ok(
        &mut session,
        "S",
        literal_req(&format!("\"{}\"", "b".repeat(10_000))),
    );
    let l = define_ok(&mut session, "L", literal_req("list(S, S)"));

    // `literal S` and `Value::clone_checked` share reference-counted storage.
    let (lit_s_out, lit_s_ctx) = exec_with(&mut session, literal_req("S"), generous());
    let lit_s = match lit_s_out.result() {
        Ok(Settled::Value(answer)) => answer_to_value(answer),
        other => panic!("expected ok, got {other:?}"),
    };
    assert!(same_value(&lit_s, &s));
    assert!(
        lit_s_ctx.work_used() < 1_000,
        "work={}",
        lit_s_ctx.work_used()
    );

    let mut clone_ctx = context(generous());
    let cloned_s = s.clone_checked(&mut clone_ctx).unwrap();
    assert!(same_value(&cloned_s, &s));
    assert!(
        clone_ctx.work_used() < 1_000,
        "work={}",
        clone_ctx.work_used()
    );

    // Building a container copy or concatenating charges at least the full copy cost.
    let mut list_ctx = context(generous());
    let wrapped = List::from_values(std::slice::from_ref(&s), &mut list_ctx).unwrap();
    assert_eq!(wrapped.len(), 1);
    assert!(
        list_ctx.work_used() >= 10_009,
        "List::from_values work={}",
        list_ctx.work_used()
    );

    let (lit_list_out, lit_list_ctx) = exec_with(&mut session, literal_req("list(S)"), generous());
    assert!(lit_list_out.result().is_ok());
    assert!(
        lit_list_ctx.work_used() >= 10_009,
        "literal list(S) work={}",
        lit_list_ctx.work_used()
    );

    let (concat_out, concat_ctx) = exec_with(&mut session, col_concat("S", "\"\""), generous());
    assert!(concat_out.result().is_ok());
    assert!(
        concat_ctx.work_used() >= 10_009,
        "col-concat work={}",
        concat_ctx.work_used()
    );

    // Failing `col-concat L L` keeps both `L` and the session unchanged.
    let before = snapshot(&session);
    let kept = l.clone_checked(&mut wide_ctx()).unwrap();
    let (ok_out, ok_ctx) = exec_with(&mut session, col_concat("L", "L"), generous());
    assert!(ok_out.result().is_ok());
    let needed = ok_ctx.work_used();
    for budget in [0, needed / 2, needed - 1] {
        let (fail_out, _) = exec_with(
            &mut session,
            col_concat("L", "L"),
            generous().with_max_work(budget),
        );
        assert_limit(fail_out.result().as_ref().unwrap_err(), LimitField::Work);
    }
    assert!(same_value(&l, &kept));
    assert!(same_snapshot(&snapshot(&session), &before));
}

fn handle_deep_value(depth: usize, limits: Limits) {
    let text = nested(depth);
    let reading = limits
        .with_max_depth(depth as u64 + 2)
        .with_max_input_bytes(text.len() as u64 + 8);
    let mut session = Session::new();
    let (out, _) = define_with(&mut session, "D", literal_req(&text), reading);
    let defined = match out.result() {
        Ok(Settled::Value(answer)) => answer_to_value(answer),
        other => panic!("define depth {depth} failed: {other:?}"),
    };
    let queried = session.get("D", 1, &mut context(limits)).unwrap().unwrap();
    assert!(queried.stored_eq(&defined, &mut context(limits)).unwrap());
    let copy = defined.clone_checked(&mut context(limits)).unwrap();
    assert!(copy.stored_eq(&defined, &mut context(limits)).unwrap());
    assert!(defined.display(&mut context(limits)).unwrap() == text);
    let debug = format!("{defined:?}");
    assert!(debug.contains("list"), "{debug}");
    assert!(debug.len() < 256, "Debug must stay shallow: {debug}");

    let (eq_out, _) = exec_with(&mut session, col_equal("D", "D"), limits);
    assert_eq!(
        answer_display(match eq_out.result() {
            Ok(Settled::Value(a)) => a,
            other => panic!("col-equal depth {depth}: {other:?}"),
        }),
        "true"
    );
    let (len_out, _) = exec_with(&mut session, col_len("D"), limits);
    assert_eq!(
        answer_display(match len_out.result() {
            Ok(Settled::Value(a)) => a,
            other => panic!("col-len depth {depth}: {other:?}"),
        }),
        "1"
    );
    let (elem_out, _) = exec_with(&mut session, col_elem("D", "0"), limits);
    let inner = match elem_out.result() {
        Ok(Settled::Value(a)) => answer_to_value(a),
        other => panic!("col-elem depth {depth}: {other:?}"),
    };
    assert!(inner.display(&mut context(limits)).unwrap() == nested(depth - 1));

    let (slice_out, slice_ctx) = exec_with(&mut session, col_slice("D", "0", "1"), limits);
    let sliced = match slice_out.result() {
        Ok(Settled::Value(a)) => answer_to_value(a),
        other => panic!("col-slice depth {depth}: {other:?}"),
    };
    assert!(sliced.stored_eq(&defined, &mut context(limits)).unwrap());

    let (concat_out, _) = exec_with(&mut session, col_concat("D", "list()"), limits);
    let joined = match concat_out.result() {
        Ok(Settled::Value(a)) => answer_to_value(a),
        other => panic!("col-concat depth {depth}: {other:?}"),
    };
    assert!(joined.stored_eq(&defined, &mut context(limits)).unwrap());

    let rebuilt = Value::from_list(
        List::from_values(std::slice::from_ref(&inner), &mut context(limits)).unwrap(),
        &mut context(limits),
    )
    .unwrap();
    assert!(rebuilt.stored_eq(&defined, &mut context(limits)).unwrap());

    // Scalar operations reject a collection binding without recursing.
    let (sum_out, _) = exec_with(&mut session, Request::new("simplify", "", "D + 1"), limits);
    assert_eq!(
        sum_out.result().as_ref().unwrap_err().kind(),
        ErrorKind::Fault(FaultKind::Unsupported)
    );

    // A slice one work unit short fails cleanly and discards partial work.
    let slice_work = slice_ctx.work_used();
    let (short_out, _) = exec_with(
        &mut session,
        col_slice("D", "0", "1"),
        limits.with_max_work(slice_work - 1),
    );
    assert_limit(short_out.result().as_ref().unwrap_err(), LimitField::Work);

    assert!(session.remove("D", 1, &mut context(limits)).unwrap());
    drop((defined, queried, copy, inner, sliced, joined, rebuilt));
}

#[test]
fn deep_values_are_handled_without_native_recursion() {
    on_stack(STACK, || {
        handle_deep_value(2, generous());

        // Single-value admission of 8,191 nested lists around `1` (8,192 nodes)
        // fits the default `max_nodes = 8,192` on an empty session.
        let text_8191 = nested(8_191);
        let default_nodes = generous()
            .with_max_depth(8_193)
            .with_max_input_bytes(text_8191.len() as u64 + 8);
        assert_eq!(default_nodes.max_nodes, 8_192);
        let mut single = Session::new();
        let (out, _) = define_with(&mut single, "D", literal_req(&text_8191), default_nodes);
        assert!(out.result().is_ok());
        drop(single);

        // Operating on `D` inside the same session retains `D` alongside the
        // new result, so raise `max_nodes` and `max_storage_bytes` accordingly.
        handle_deep_value(
            8_191,
            generous()
                .with_max_depth(8_193)
                .with_max_nodes(20_000)
                .with_max_storage_bytes(200_000),
        );
        handle_deep_value(
            100_000,
            Limits::new()
                .with_max_depth(100_002)
                .with_max_nodes(300_000)
                .with_max_storage_bytes(3_000_000)
                .with_max_output_bytes(1_000_000)
                .with_max_work(100_000_000),
        );
    });
}

fn discard_failed_definitions(depth: usize) -> u64 {
    let text = nested(depth);
    let reading = generous()
        .with_max_depth(depth as u64 + 2)
        .with_max_input_bytes(text.len() as u64 + 8)
        .with_max_nodes(depth as u64 + 2)
        .with_max_storage_bytes(1 << 20);
    let mut measured = Session::new();
    let (out, ctx) = define_with(&mut measured, "D", literal_req(&text), reading);
    let defined = match out.result() {
        Ok(Settled::Value(answer)) => answer_to_value(answer),
        other => panic!("measured define depth {depth} failed: {other:?}"),
    };
    let needed = ctx.work_used();
    let value_bytes = defined.storage().bytes;
    if depth == 8_191 {
        assert_eq!(value_bytes, 65_533);
    }
    drop((defined, measured));

    // Commit-stage failure: setting `max_storage_bytes = value_bytes` allows
    // the full deep value to build, then fails at commit when `"D"` adds 1 byte.
    let commit_limits = reading.with_max_storage_bytes(value_bytes);
    let mut commit_session = Session::new();
    let (commit_out, commit_ctx) =
        define_with(&mut commit_session, "D", literal_req(&text), commit_limits);
    let commit_err = commit_out.result().as_ref().unwrap_err();
    assert_limit(commit_err, LimitField::StorageBytes);
    assert_eq!(
        commit_err.exceeded().unwrap().amount(),
        LimitAmount::Required(value_bytes + 1)
    );
    assert_eq!(commit_ctx.work_used(), needed);
    assert!(commit_session.is_empty());

    // Work-limit failure one unit short of completing the deep definition.
    let work_limits = reading.with_max_work(needed - 1);
    let mut work_session = Session::new();
    let (work_out, _) = define_with(&mut work_session, "D", literal_req(&text), work_limits);
    assert_limit(work_out.result().as_ref().unwrap_err(), LimitField::Work);
    assert!(work_session.is_empty());

    needed
}

#[test]
fn failed_definitions_discard_deep_values_on_the_same_thread() {
    on_stack(STACK, || {
        discard_failed_definitions(2);
        assert!(discard_failed_definitions(8_191) > Limits::new().max_work);
    });
}

fn nest_by_definitions(depth: usize, limits: Limits) {
    let mut session = Session::new();
    let (out, _) = define_with(&mut session, "a", literal_req("list()"), limits);
    assert!(out.result().is_ok());
    for _ in 1..depth {
        let (out, _) = define_with(&mut session, "a", literal_req("list(a)"), limits);
        assert!(
            out.result().is_ok(),
            "failed at version {}",
            session.version()
        );
    }
    let (out, _) = exec_with(&mut session, literal_req("a"), limits);
    let built = match out.result() {
        Ok(Settled::Value(answer)) => answer_to_value(answer),
        other => panic!("read nested depth {depth}: {other:?}"),
    };
    let expected = format!("{}{}", "list(".repeat(depth), ")".repeat(depth));
    assert!(built.display(&mut context(limits)).unwrap() == expected);
    let (inner_out, _) = exec_with(&mut session, col_elem("a", "0"), limits);
    let inner = match inner_out.result() {
        Ok(Settled::Value(answer)) => answer_to_value(answer),
        other => panic!("col-elem depth {depth}: {other:?}"),
    };
    let rebuilt = Value::from_list(
        List::from_values(std::slice::from_ref(&inner), &mut context(limits)).unwrap(),
        &mut context(limits),
    )
    .unwrap();
    assert!(rebuilt.stored_eq(&built, &mut context(limits)).unwrap());
}

#[test]
fn repeated_definitions_nest_lists_without_native_recursion() {
    on_stack(STACK, || {
        nest_by_definitions(2, Limits::new());
        nest_by_definitions(1_000, Limits::new());
    });
}

#[test]
fn repeated_definitions_nest_lists_to_the_default_node_budget() {
    on_stack(STACK, || {
        // Under default `max_nodes = 8,192`, replacing `a` holds old (n - 1)
        // and new (n) nodes together, so 2n - 1 <= 8,192 permits exactly 4,096
        // levels and level 4,097 fails with `Nodes`.
        let default_limits = Limits::new();
        assert_eq!(default_limits.max_nodes, 8_192);
        let mut session = Session::new();
        let (init_out, _) = define_with(&mut session, "a", literal_req("list()"), default_limits);
        assert!(init_out.result().is_ok());
        for level in 2..=4_096 {
            let (out, _) = define_with(&mut session, "a", literal_req("list(a)"), default_limits);
            assert!(out.result().is_ok(), "unexpected failure at level {level}");
        }
        assert_eq!(session.version(), 4_096);
        let before_overflow = snapshot(&session);
        let (overflow_out, _) =
            define_with(&mut session, "a", literal_req("list(a)"), default_limits);
        assert_limit(
            overflow_out.result().as_ref().unwrap_err(),
            LimitField::Nodes,
        );
        assert_eq!(session.version(), 4_096);
        assert!(same_snapshot(&before_overflow, &snapshot(&session)));
        drop(session);

        // With raised limits, repeated definitions reach 8,191 levels on the
        // same 2 MiB stack without native recursion.
        let raised = Limits::new()
            .with_max_nodes(20_000)
            .with_max_storage_bytes(4 << 20)
            .with_max_work(10_000_000)
            .with_max_depth(10_000)
            .with_max_output_bytes(100_000);
        nest_by_definitions(2, raised);
        nest_by_definitions(8_191, raised);
    });
}

// ---------------------------------------------------------------------------
// Keyed values (9 of 9)

#[test]
fn records_and_maps_sort_keys_without_changing_associations() {
    let mut session = Session::new();
    for (source, expected) in [
        ("record(z: 7, a: list(1, 2))", "record(a: list(1, 2), z: 7)"),
        (
            r#"map("é": 3, "": 0, "a": 1, "😀": 4)"#,
            r#"map("": 0, "a": 1, "é": 3, "😀": 4)"#,
        ),
        ("record()", "record()"),
        ("map()", "map()"),
    ] {
        let built = exec_val(&mut session, literal_req(source));
        assert_eq!(value_display(&built), expected);
        assert!(same_value(&lit(expected), &built));
    }
    let a = lit("record(z: 7, a: list(1, 2))");
    let b = lit("record(a: list(1, 2), z: 7)");
    assert!(same_value(&a, &b));
    assert_eq!(a.equal(&b, &mut wide_ctx()).unwrap(), Truth::True);
    assert_eq!(
        lit("record(a: 1)")
            .equal(&lit(r#"map("a": 1)"#), &mut wide_ctx())
            .unwrap(),
        Truth::False
    );
    let record = a.as_record().expect("record payload");
    assert_eq!(record.keys(), &["a", "z"]);
    assert_eq!(record.len(), 2);
    assert!(!record.is_empty());
}

#[test]
fn key_domain_errors_precede_result_admission_but_not_input_charges() {
    for (source, expected_fault) in [
        (r#"map("x": 1, "x": 2)"#, FaultKind::InvalidBinding),
        (r#"map("é": 1, "\u{e9}": 2)"#, FaultKind::InvalidBinding),
        ("record(a: 1, a: 2)", FaultKind::InvalidBinding),
        ("record(a: unknown, a: 0)", FaultKind::InvalidBinding),
        (r#"record("9x": 1)"#, FaultKind::Syntax),
        (r#"record(a: "\q", a: 0)"#, FaultKind::Syntax),
    ] {
        let req = literal_req(source);
        for bytes in [0_u64, 1, 8, 12] {
            let (res, _) = stateless_val(&req, generous().with_max_storage_bytes(bytes));
            assert_eq!(
                res.unwrap_err().kind(),
                ErrorKind::Fault(expected_fault),
                "{source}, bytes={bytes}"
            );
        }
        let (res, _) = stateless_val(&req, generous().with_max_work(0));
        assert_limit(&res.unwrap_err(), LimitField::Work);
    }
}

#[test]
fn receiving_input_checks_precede_key_domain_errors() {
    let mut session = Session::new();
    define_ok(&mut session, "big", literal_req("list(1, 2)"));

    // Under `max_nodes = 1`, literal parsing hits the node limit before
    // duplicate-key validation runs.
    let (out, _) = exec_with(
        &mut session,
        literal_req("record(a: big, a: 0)"),
        generous().with_max_nodes(1),
    );
    assert_limit(out.result().as_ref().unwrap_err(), LimitField::Nodes);

    // Duplicate keys are checked while reading the literal, ahead of
    // `max_storage_bytes`, whereas a valid single-entry record hits storage.
    let (dup_out, _) = exec_with(
        &mut session,
        literal_req("record(a: big, a: 0)"),
        generous().with_max_storage_bytes(10),
    );
    assert_eq!(
        dup_out.result().as_ref().unwrap_err().kind(),
        ErrorKind::Fault(FaultKind::InvalidBinding)
    );
    let (single_out, _) = exec_with(
        &mut session,
        literal_req("record(a: big)"),
        generous().with_max_storage_bytes(10),
    );
    assert_limit(
        single_out.result().as_ref().unwrap_err(),
        LimitField::StorageBytes,
    );

    // Direct construction checks duplicate keys before cost admission.
    let one = num(1);
    let entries = vec![("a".to_owned(), one.clone()), ("a".to_owned(), one)];
    let err =
        Record::from_entries(&entries, &mut context(generous().with_max_nodes(1))).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::InvalidBinding));
}

#[test]
fn arbitrary_input_orders_agree_with_a_separate_sorted_map() {
    let keys = ["", "z", "a", "é", "e\u{301}", "😀", "a\0", "aa"];
    let values: Vec<_> = (0..keys.len()).map(|i| num(i as i64)).collect();
    let expected: BTreeMap<_, _> = keys.iter().copied().zip(values.iter()).collect();

    for shift in 0..keys.len() {
        let entries: Vec<_> = (0..keys.len())
            .map(|i| {
                let index = (shift + keys.len() - i) % keys.len();
                (MapKey::Text(keys[index].to_owned()), values[index].clone())
            })
            .collect();
        let map = Value::from_map(
            Map::from_entries(&entries, &mut wide_ctx()).unwrap(),
            &mut wide_ctx(),
        )
        .unwrap();
        let payload = map.as_map().expect("map");
        let actual_keys: Vec<&str> = payload
            .keys()
            .iter()
            .map(|key| match key {
                MapKey::Text(text) => text.as_str(),
                other => panic!("expected text key, got {other:?}"),
            })
            .collect();
        assert_eq!(actual_keys, expected.keys().copied().collect::<Vec<_>>());
        for (key, expected_val) in &expected {
            let found = map
                .lookup(&MapKey::Text((*key).to_owned()), &mut wide_ctx())
                .unwrap();
            assert!(same_value(&found, expected_val), "key={key:?}");
        }
    }
}

#[test]
fn keyed_library_construction_and_access_use_typed_values() {
    let one = num(1);
    let nested = lit("tuple(2, list(3))");
    let rec_entries = vec![
        ("z".to_owned(), nested.clone()),
        ("a".to_owned(), one.clone()),
    ];
    let map_entries = vec![
        (MapKey::Text("z".to_owned()), nested.clone()),
        (MapKey::Text("a".to_owned()), one),
    ];
    let record = Value::from_record(
        Record::from_entries(&rec_entries, &mut wide_ctx()).unwrap(),
        &mut wide_ctx(),
    )
    .unwrap();
    let map = Value::from_map(
        Map::from_entries(&map_entries, &mut wide_ctx()).unwrap(),
        &mut wide_ctx(),
    )
    .unwrap();

    assert!(same_value(
        &record.field("z", &mut wide_ctx()).unwrap(),
        &nested
    ));
    let key = MapKey::Text("z".to_owned());
    assert!(same_value(
        &map.lookup(&key, &mut wide_ctx()).unwrap(),
        &nested
    ));
    assert!(map.contains_key(&key, &mut wide_ctx()).unwrap());
    assert!(
        !map.contains_key(&MapKey::Text("absent".to_owned()), &mut wide_ctx())
            .unwrap()
    );
    assert_eq!(record.length(&mut wide_ctx()).unwrap(), 2);
    assert_eq!(map.length(&mut wide_ctx()).unwrap(), 2);

    for val in [&record, &map] {
        assert_eq!(
            val.element(0, &mut wide_ctx()).unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::Unsupported)
        );
        assert_eq!(
            val.slice(0, 1, &mut wide_ctx()).unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::Unsupported)
        );
        assert_eq!(
            val.concatenate(val, &mut wide_ctx()).unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::Unsupported)
        );
    }
}

#[test]
fn keyed_errors_and_failed_definitions_preserve_environment() {
    let mut session = Session::new();
    define_ok(&mut session, "saved", literal_req("record(a: 5)"));
    for (source, expected_fault) in [
        ("record(a: 1, a: 2)", FaultKind::InvalidBinding),
        (r#"map("é": 1, "\u{e9}": 2)"#, FaultKind::InvalidBinding),
        ("record(9x: 1)", FaultKind::Syntax),
    ] {
        let err = define_fail(&mut session, "saved", literal_req(source));
        assert_eq!(err.kind(), ErrorKind::Fault(expected_fault), "{source}");
    }
    for (req, expected_fault) in [
        (col_field("saved", "missing"), FaultKind::Unsupported),
        (col_lookup("map()", "\"missing\""), FaultKind::Unsupported),
        (col_contains("record()", "\"x\""), FaultKind::Unsupported),
        (col_lookup("map()", "1"), FaultKind::Unsupported),
        (col_field("1", "x"), FaultKind::Unsupported),
        (literal_req("map(unquoted: 1)"), FaultKind::Syntax),
        (literal_req("record(a: 1,)"), FaultKind::Syntax),
        (literal_req(r#"map("a": 1,)"#), FaultKind::Syntax),
        (literal_req("record(: 1)"), FaultKind::Syntax),
    ] {
        let err = exec_fail(&mut session, req);
        assert_eq!(err.kind(), ErrorKind::Fault(expected_fault));
    }
    assert_eq!(
        exec_shown(&mut session, literal_req("saved")),
        "record(a: 5)"
    );
    assert_eq!(
        exec_shown(&mut session, col_contains(r#"map("x": 1)"#, "\"x\"")),
        "true"
    );
    assert_eq!(
        exec_shown(&mut session, col_lookup(r#"map("x": 1)"#, "\"x\"")),
        "1"
    );
}

#[test]
fn key_bytes_and_the_result_are_checked_before_environment_adoption() {
    // One map container (1, 8), one empty string (1, 8), and the key `"é"` (2 bytes)
    // give value cost (2, 18).
    let empty_text = lit("\"\"");
    let entries = vec![(MapKey::Text("é".to_owned()), empty_text)];
    let built = Value::from_map(
        Map::from_entries(&entries, &mut wide_ctx()).unwrap(),
        &mut wide_ctx(),
    )
    .unwrap();
    assert_eq!(built.storage(), Storage::new(2, 18));

    // Value-only node boundary (2 ok / 1 fails) and byte boundary (18 ok / 17 fails).
    assert!(
        Map::from_entries(
            &entries,
            &mut context(generous().with_max_storage_bytes(18))
        )
        .is_ok()
    );
    assert_limit(
        &Map::from_entries(
            &entries,
            &mut context(generous().with_max_storage_bytes(17)),
        )
        .unwrap_err(),
        LimitField::StorageBytes,
    );
    assert!(Map::from_entries(&entries, &mut context(generous().with_max_nodes(2))).is_ok());
    assert_limit(
        &Map::from_entries(&entries, &mut context(generous().with_max_nodes(1))).unwrap_err(),
        LimitField::Nodes,
    );
    assert!(
        built
            .clone_checked(&mut context(generous().with_max_nodes(2)))
            .is_ok()
    );
    assert_limit(
        &built
            .clone_checked(&mut context(generous().with_max_nodes(1)))
            .unwrap_err(),
        LimitField::Nodes,
    );

    // Literal reading counts syntax key/entry nodes: exact `max_nodes` is 4 (3 fails).
    let req = literal_req(r#"map("é": "")"#);
    let (res, _) = stateless_val(&req, generous().with_max_storage_bytes(18));
    assert!(res.is_ok());
    let (res, _) = stateless_val(&req, generous().with_max_storage_bytes(17));
    assert_limit(&res.unwrap_err(), LimitField::StorageBytes);
    let (res, _) = stateless_val(&req, generous().with_max_nodes(4));
    assert!(res.is_ok());
    let (res, _) = stateless_val(&req, generous().with_max_nodes(3));
    assert_limit(&res.unwrap_err(), LimitField::Nodes);
    let (res, work) = stateless_val(&req, generous());
    assert!(res.is_ok());
    assert!(work > 0);
    let (res, _) = stateless_val(&req, generous().with_max_work(work - 1));
    assert_limit(&res.unwrap_err(), LimitField::Work);

    // Replacement holds `saved = 5` (12 bytes) alongside the new map (18 bytes) -> 30 / 29.
    let mut session = Session::new();
    define_ok(&mut session, "saved", Request::new("eval", "", "5"));
    let before = snapshot(&session);
    let (fail_out, _) = define_with(
        &mut session,
        "saved",
        req.clone(),
        generous().with_max_storage_bytes(29),
    );
    assert_limit(
        fail_out.result().as_ref().unwrap_err(),
        LimitField::StorageBytes,
    );
    assert!(same_snapshot(&snapshot(&session), &before));
    let (ok_out, _) = define_with(
        &mut session,
        "saved",
        req,
        generous().with_max_storage_bytes(30),
    );
    assert!(ok_out.result().is_ok());
}

#[test]
fn keyed_literals_escape_keys_and_round_trip_nested_kinds() {
    let mut session = Session::new();
    let source = r#"list(record(z: map("a;| then --work 0": tuple("\n", 2)), a: "é"), map("\"\\\u{0}": record(x: 3)))"#;
    let built = exec_val(&mut session, literal_req(source));
    assert!(same_value(&lit(&value_display(&built)), &built));
    assert!(same_value(&built.clone(), &built));
    let elements = built.as_list().unwrap();
    let kind = |i: usize| elements.get(i, &mut wide_ctx()).unwrap().kind_name();
    assert_eq!(kind(0), "record");
    assert_eq!(kind(1), "map");
    let program = format!("program {{ let m = {source}; run col-len(m) }}");
    let length = exec_shown(&mut session, Request::new("program", "", &program));
    assert_eq!(length, "2");
}

#[test]
fn nested_records_and_maps_do_not_use_native_recursion() {
    on_stack(STACK, || {
        let depth = 1_000_usize;
        let source = format!(
            "{}0{}",
            "record(a: map(\"k\": ".repeat(depth),
            "))".repeat(depth)
        );
        let base_limits = generous()
            .with_max_depth(2 * depth as u64 + 2)
            .with_max_input_bytes(source.len() as u64 + 8)
            .with_max_output_bytes(1 << 20)
            .with_max_storage_bytes(1 << 20);
        // Literal reading counts syntax key/entry nodes: exact boundary is 6,001 (6,000 fails).
        let (too_few, _) = stateless_val(&literal_req(&source), base_limits.with_max_nodes(6_000));
        assert_limit(&too_few.unwrap_err(), LimitField::Nodes);
        let limits = base_limits.with_max_nodes(6_001);
        let (built_res, _) = stateless_val(&literal_req(&source), limits);
        let built = built_res.unwrap();
        assert_eq!(built.display(&mut context(limits)).unwrap(), source);
        let clone = built.clone_checked(&mut context(limits)).unwrap();
        assert!(clone.stored_eq(&built, &mut context(limits)).unwrap());
        let debug = format!("{built:?}");
        assert!(debug.contains("record"), "{debug}");
        assert!(debug.len() < 256, "Debug must stay shallow: {debug}");
        assert_eq!(
            built.equal(&clone, &mut context(limits)).unwrap(),
            Truth::True
        );
        drop(clone);
        drop(built);
    });
}

// ---------------------------------------------------------------------------
// Keyed admission (4 of 4)

fn keyed_work_session() -> Session {
    let mut session = saved_session();
    define_ok(&mut session, "e", literal_req("\"\""));
    define_ok(&mut session, "t", literal_req("tuple(\"é\", list(\"\"))"));
    define_ok(
        &mut session,
        "rec",
        literal_req("record(a: tuple(\"é\", list(\"\")), z: \"\")"),
    );
    define_ok(
        &mut session,
        "mp",
        literal_req("map(\"é\": tuple(\"é\", list(\"\")), \"\": \"\")"),
    );
    define_ok(&mut session, "k", literal_req("\"é\""));
    define_ok(&mut session, "absent", literal_req("\"missing\""));
    session
}

fn assert_same_outcome(actual: &Outcome, expected: &Outcome, label: &str) {
    match (actual.result(), expected.result()) {
        (Ok(Settled::Value(a)), Ok(Settled::Value(b))) => {
            assert!(
                same_value(&answer_to_value(a), &answer_to_value(b)),
                "{label}"
            );
        }
        (Err(a), Err(b)) => {
            assert_eq!(a.kind(), b.kind(), "{label}");
            assert_eq!(a.span(), b.span(), "{label}");
        }
        (a, b) => panic!("{label}: {a:?} differs from {b:?}"),
    }
}

#[test]
fn every_keyed_operation_sweeps_work_and_preserves_failed_assignments() {
    let operations = [
        ("record entries", literal_req("record(z: e, a: t)")),
        ("map entries", literal_req("map(\"é\": t, \"\": e)")),
        (
            "record literal",
            literal_req("record(z: \"\", a: tuple(\"é\", list(\"\")))"),
        ),
        (
            "map literal",
            literal_req("map(\"é\": tuple(\"é\", list(\"\")), \"\": \"\")"),
        ),
        ("field", col_field("rec", "a")),
        ("missing field", col_field("rec", "missing")),
        ("lookup", col_lookup("mp", "k")),
        ("missing lookup", col_lookup("mp", "absent")),
        ("contains", col_contains("mp", "k")),
        ("absent membership", col_contains("mp", "absent")),
        ("duplicate record", literal_req("record(a: e, a: t)")),
        ("duplicate map", literal_req("map(\"a\": e, \"a\": t)")),
    ];

    for (label, req) in operations {
        let mut measured = keyed_work_session();
        let (expected, measured_ctx) = define_with(&mut measured, "saved", req.clone(), generous());
        let needed = measured_ctx.work_used();
        assert!(needed > 0, "{label}");

        for budget in 0..needed {
            for armed in [false, true] {
                let mut session = keyed_work_session();
                let before = snapshot(&session);
                let limits = generous().with_max_work(budget);
                let mut req_ctx = if armed {
                    context_with_clock(limits, FakeClock::at(10)).with_deadline(1_000_000)
                } else {
                    context(limits)
                };
                let stamped = req.clone().with_context_version(session.version());
                let out = session.define("saved", &stamped, &mut req_ctx);
                assert_eq!(req_ctx.retained(), Storage::ZERO);
                assert_limit(out.result().as_ref().unwrap_err(), LimitField::Work);
                assert!(req_ctx.work_used() <= budget, "{label}: budget={budget}");
                assert!(
                    same_snapshot(&snapshot(&session), &before),
                    "{label}: budget={budget}"
                );
            }
        }

        for budget in [needed, needed + 1, needed * 2] {
            let mut session = keyed_work_session();
            let before = snapshot(&session);
            let (actual, ctx) = define_with(
                &mut session,
                "saved",
                req.clone(),
                generous().with_max_work(budget),
            );
            if actual.result().is_err() {
                assert!(same_snapshot(&snapshot(&session), &before), "{label}");
            }
            assert_same_outcome(&actual, &expected, label);
            assert_eq!(ctx.work_used(), needed, "{label}");
        }

        for expired in [false, true] {
            let mut session = keyed_work_session();
            let before = snapshot(&session);
            let mut req_ctx = if expired {
                context_with_clock(generous(), FakeClock::at(10)).with_deadline(10)
            } else {
                let flag = CancelFlag::new();
                flag.cancel();
                Context::new(generous(), flag)
            };
            let stamped = req.clone().with_context_version(session.version());
            let out = session.define("saved", &stamped, &mut req_ctx);
            assert_eq!(
                out.result().as_ref().unwrap_err().kind(),
                if expired {
                    ErrorKind::DeadlineExceeded
                } else {
                    ErrorKind::Cancelled
                }
            );
            assert_eq!(req_ctx.work_used(), 0);
            assert_eq!(req_ctx.retained(), Storage::ZERO);
            assert!(same_snapshot(&snapshot(&session), &before));
        }
    }
}

#[test]
fn keyed_costs_fit_each_exact_value_limit_and_no_less() {
    let tuple = lit("tuple(\"\")");
    let child_map = lit("map(\"é\": \"x\")");
    let child_record = lit("record(a: \"x\")");
    let rec_entries = vec![("z".to_owned(), tuple.clone()), ("a".to_owned(), child_map)];
    let map_entries = vec![
        (MapKey::Text("é".to_owned()), child_record),
        (MapKey::Text(String::new()), tuple),
    ];

    let record_src = "record(z: tuple(\"\"), a: map(\"é\": \"x\"))";
    let map_src = "map(\"é\": record(a: \"x\"), \"\": tuple(\"\"))";

    // Value-only limits via `from_entries` and `clone_checked`: (5, 45) and (5, 44).
    let record_val = Value::from_record(
        Record::from_entries(&rec_entries, &mut wide_ctx()).unwrap(),
        &mut wide_ctx(),
    )
    .unwrap();
    let map_val = Value::from_map(
        Map::from_entries(&map_entries, &mut wide_ctx()).unwrap(),
        &mut wide_ctx(),
    )
    .unwrap();
    assert_eq!(record_val.storage(), Storage::new(5, 45));
    assert_eq!(map_val.storage(), Storage::new(5, 44));

    assert!(Record::from_entries(&rec_entries, &mut context(generous().with_max_nodes(5))).is_ok());
    assert_limit(
        &Record::from_entries(&rec_entries, &mut context(generous().with_max_nodes(4)))
            .unwrap_err(),
        LimitField::Nodes,
    );
    assert!(
        Record::from_entries(
            &rec_entries,
            &mut context(generous().with_max_storage_bytes(45))
        )
        .is_ok()
    );
    assert_limit(
        &Record::from_entries(
            &rec_entries,
            &mut context(generous().with_max_storage_bytes(44)),
        )
        .unwrap_err(),
        LimitField::StorageBytes,
    );
    assert!(
        record_val
            .clone_checked(&mut context(generous().with_max_nodes(5)))
            .is_ok()
    );
    assert_limit(
        &record_val
            .clone_checked(&mut context(generous().with_max_nodes(4)))
            .unwrap_err(),
        LimitField::Nodes,
    );

    assert!(Map::from_entries(&map_entries, &mut context(generous().with_max_nodes(5))).is_ok());
    assert_limit(
        &Map::from_entries(&map_entries, &mut context(generous().with_max_nodes(4))).unwrap_err(),
        LimitField::Nodes,
    );
    assert!(
        Map::from_entries(
            &map_entries,
            &mut context(generous().with_max_storage_bytes(44))
        )
        .is_ok()
    );
    assert_limit(
        &Map::from_entries(
            &map_entries,
            &mut context(generous().with_max_storage_bytes(43)),
        )
        .unwrap_err(),
        LimitField::StorageBytes,
    );
    assert!(
        map_val
            .clone_checked(&mut context(generous().with_max_nodes(5)))
            .is_ok()
    );
    assert_limit(
        &map_val
            .clone_checked(&mut context(generous().with_max_nodes(4)))
            .unwrap_err(),
        LimitField::Nodes,
    );

    // Literal reading counts syntax key/entry nodes: exact `max_nodes` is 11 (10 fails),
    // and exact `max_storage_bytes` is 45 (44 fails) / 44 (43 fails).
    for (src, expected_val, bytes) in [
        (record_src, &record_val, 45_u64),
        (map_src, &map_val, 44_u64),
    ] {
        let req = literal_req(src);
        let (ok_nodes, _) = stateless_val(&req, generous().with_max_nodes(11));
        assert!(same_value(&ok_nodes.unwrap(), expected_val));
        let (fail_nodes, _) = stateless_val(&req, generous().with_max_nodes(10));
        assert_limit(&fail_nodes.unwrap_err(), LimitField::Nodes);

        let (ok_bytes, _) = stateless_val(&req, generous().with_max_storage_bytes(bytes));
        assert!(same_value(&ok_bytes.unwrap(), expected_val));
        let (fail_bytes, _) = stateless_val(&req, generous().with_max_storage_bytes(bytes - 1));
        assert_limit(&fail_bytes.unwrap_err(), LimitField::StorageBytes);
    }

    // Stateless command access with literal containers enforces 45/44 and 44/43.
    let (res, _) = stateless_val(
        &col_field(record_src, "a"),
        generous().with_max_storage_bytes(45),
    );
    assert!(res.is_ok());
    let (res, _) = stateless_val(
        &col_field(record_src, "a"),
        generous().with_max_storage_bytes(44),
    );
    assert_limit(&res.unwrap_err(), LimitField::StorageBytes);

    let (res, _) = stateless_val(
        &col_lookup(map_src, "\"é\""),
        generous().with_max_storage_bytes(44),
    );
    assert!(res.is_ok());
    let (res, _) = stateless_val(
        &col_lookup(map_src, "\"é\""),
        generous().with_max_storage_bytes(43),
    );
    assert_limit(&res.unwrap_err(), LimitField::StorageBytes);

    // Library `Value::field` and `Value::lookup` check the extracted value
    // without revalidating the container, so 44 and 43 still succeed.
    assert!(
        record_val
            .field("a", &mut context(generous().with_max_storage_bytes(44)))
            .is_ok()
    );
    assert!(
        map_val
            .lookup(
                &MapKey::Text("é".to_owned()),
                &mut context(generous().with_max_storage_bytes(43))
            )
            .is_ok()
    );
}

#[test]
fn keyed_replacement_totals_include_names_and_keep_replacement_credit() {
    // `keep = ""` costs (1, 12) and `saved = ""` costs (1, 13): total (2, 25).
    // Replacing `saved` holds the old bindings alongside the new literal:
    // bytes 25 + 45 = 70 (69 fails) and 25 + 44 = 69 (68 fails);
    // literal nodes 2 + 11 = 13 (12 fails).
    for (source, byte_threshold, node_threshold) in [
        (
            "record(z: tuple(\"\"), a: map(\"é\": \"x\"))",
            70_u64,
            13_u64,
        ),
        (
            "map(\"é\": record(a: \"x\"), \"\": tuple(\"\"))",
            69_u64,
            13_u64,
        ),
    ] {
        for (limits, admitted, field) in [
            (
                generous().with_max_storage_bytes(byte_threshold),
                true,
                None,
            ),
            (
                generous().with_max_storage_bytes(byte_threshold - 1),
                false,
                Some(LimitField::StorageBytes),
            ),
            (generous().with_max_nodes(node_threshold), true, None),
            (
                generous().with_max_nodes(node_threshold - 1),
                false,
                Some(LimitField::Nodes),
            ),
        ] {
            let mut session = saved_session();
            let before = snapshot(&session);
            let (out, _) = define_with(&mut session, "saved", literal_req(source), limits);
            if admitted {
                let actual = match out.result() {
                    Ok(Settled::Value(answer)) => answer_to_value(answer),
                    other => panic!("expected ok, got {other:?}"),
                };
                assert!(same_value(&actual, &lit(source)));
                assert_eq!(session.version(), before.0 + 1);
                assert_eq!(exec_shown(&mut session, literal_req("keep")), "\"\"");
            } else {
                assert_limit(out.result().as_ref().unwrap_err(), field.unwrap());
                assert!(same_snapshot(&snapshot(&session), &before));
            }
        }
    }
}

#[test]
fn keyed_three_valued_equality_agrees_with_the_shallow_reference() {
    let mut session = symbols_session();
    let p = Model::Symbol("p");
    let q = Model::Symbol("q");
    let keyed = |is_record: bool, entries: Vec<(&str, Model)>| {
        let entries = entries
            .into_iter()
            .map(|(key, value)| (key.to_owned(), value))
            .collect();
        if is_record {
            Model::Record(entries)
        } else {
            Model::Map(entries)
        }
    };
    let mut models = Vec::new();
    for is_record in [false, true] {
        let left = keyed(is_record, vec![("a", p.clone()), ("b", Model::Number(0))]);
        let unknown = keyed(is_record, vec![("b", Model::Number(0)), ("a", q.clone())]);
        let different = keyed(is_record, vec![("a", q.clone()), ("b", Model::Number(1))]);
        let other_keys = keyed(is_record, vec![("a", p.clone()), ("c", Model::Number(0))]);
        assert_eq!(reference(&left, &unknown), Truth::Unknown);
        assert_eq!(reference(&left, &different), Truth::False);
        assert_eq!(reference(&left, &other_keys), Truth::False);
        models.extend([
            left,
            unknown,
            different,
            other_keys,
            keyed(is_record, vec![]),
        ]);
    }
    let mut sequence = Sequence::new(0x1319_8a2e_0370_7344);
    for _ in 0..36 {
        let generated = generated_keyed(&mut sequence, 2);
        let mut permuted = generated.clone();
        match &mut permuted {
            Model::Record(entries) | Model::Map(entries) => entries.reverse(),
            other => panic!("expected keyed model, got {other:?}"),
        }
        models.extend([generated, permuted]);
    }
    let values: Vec<_> = models
        .iter()
        .map(|model| model_value(&mut session, model))
        .collect();
    let mut answers = [0_usize; 3];
    for (i, left) in models.iter().enumerate() {
        for (j, right) in models.iter().enumerate() {
            let expected = reference(left, right);
            let actual = values[i].equal(&values[j], &mut wide_ctx()).unwrap();
            assert_eq!(actual, expected, "models {i}, {j}: {left:?}, {right:?}");
            answers[match actual {
                Truth::False => 0,
                Truth::Unknown => 1,
                Truth::True => 2,
                other => panic!("unexpected truth variant: {other:?}"),
            }] += 1;
        }
    }
    assert!(answers.into_iter().all(|count| count > 0));
}

// ---------------------------------------------------------------------------
// Iterator commands (12 of 12)

#[test]
fn integer_ranges_follow_the_half_open_progression() {
    let mut session = Session::new();
    for (req, expected) in [
        (iter_range("0", "7", Some("3")), "list(0, 3, 6)"),
        (iter_range("5", "0", Some("-2")), "list(5, 3, 1)"),
        (iter_range("-2", "2", None), "list(-2, -1, 0, 1)"),
        (iter_range("1+1", "9", Some("3")), "list(2, 5, 8)"),
        (iter_range("7", "0", Some("3")), "list()"),
        (iter_range("0", "7", Some("-3")), "list()"),
        (iter_range("2", "2", None), "list()"),
    ] {
        define_ok(&mut session, "source", req);
        assert_eq!(exec_shown(&mut session, iter_collect("source")), expected);
    }
    define_ok(&mut session, "lo", Request::new("eval", "", "-3"));
    define_ok(&mut session, "hi", Request::new("eval", "", "3"));
    define_ok(&mut session, "stride", Request::new("eval", "", "2"));
    define_ok(
        &mut session,
        "source",
        iter_range("lo", "hi", Some("stride")),
    );
    assert_eq!(
        exec_shown(&mut session, iter_collect("source")),
        "list(-3, -1, 1)"
    );
}

#[test]
fn ex8_an_iterator_snapshot_advances_explicitly() {
    let mut session = Session::new();
    define_ok(&mut session, "source", iter_range("0", "7", Some("3")));
    let before = snapshot(&session);
    assert_eq!(
        exec_shown(&mut session, iter_collect("source")),
        "list(0, 3, 6)"
    );
    assert!(same_snapshot(&snapshot(&session), &before));
    define_ok(&mut session, "first", iter_step("source"));
    assert_step_record(&mut session, "first", "yield", Some("0"));
    define_ok(&mut session, "rest", col_field("first", "next"));
    assert_eq!(exec_shown(&mut session, iter_collect("rest")), "list(3, 6)");
}

#[test]
fn stepping_returns_a_successor_and_only_an_explicit_assignment_advances_it() {
    let mut session = Session::new();
    define_ok(&mut session, "cursor", iter_range("0", "2", None));
    let before = snapshot(&session);
    let (first, _) = exec_with(
        &mut session,
        iter_step("cursor").with_input_version(71),
        generous(),
    );
    assert!(first.result().is_ok());
    assert_eq!(first.input_version(), 71);
    assert_eq!(first.context_version(), before.0);
    assert_eq!(first.committed_context_version(), None);
    assert!(same_snapshot(&snapshot(&session), &before));

    define_ok(&mut session, "transition", iter_step("cursor"));
    assert_step_record(&mut session, "transition", "yield", Some("0"));
    define_ok(&mut session, "repeated", iter_step("cursor"));
    assert_step_record(&mut session, "repeated", "yield", Some("0"));
    assert_eq!(
        exec_shown(&mut session, iter_collect("cursor")),
        "list(0, 1)"
    );
    define_ok(&mut session, "cursor", col_field("transition", "next"));
    define_ok(&mut session, "transition", iter_step("cursor"));
    assert_step_record(&mut session, "transition", "yield", Some("1"));
    define_ok(&mut session, "cursor", col_field("transition", "next"));
    define_ok(&mut session, "transition", iter_step("cursor"));
    assert_step_record(&mut session, "transition", "done", None);
    define_ok(&mut session, "cursor", col_field("transition", "next"));
    assert_eq!(exec_shown(&mut session, iter_collect("cursor")), "list()");
    define_ok(&mut session, "transition", iter_step("cursor"));
    assert_step_record(&mut session, "transition", "done", None);
}

#[test]
fn zip_takes_three_steps_for_two_singletons_and_preserves_nested_pairs() {
    let mut session = Session::new();
    define_ok(&mut session, "left", iter_list("list(1)"));
    define_ok(&mut session, "right", iter_list("list(7)"));
    define_ok(&mut session, "paired", iter_zip("left", "right"));
    for (status, item) in [
        ("skip", None),
        ("yield", Some("tuple(1, 7)")),
        ("done", None),
    ] {
        define_ok(&mut session, "transition", iter_step("paired"));
        assert_step_record(&mut session, "transition", status, item);
        define_ok(&mut session, "paired", col_field("transition", "next"));
    }
    define_ok(&mut session, "left", iter_list("list(1, 2, 3)"));
    define_ok(&mut session, "right", iter_list("list(7, 8)"));
    define_ok(&mut session, "paired", iter_zip("left", "right"));
    assert_eq!(
        exec_shown(&mut session, iter_collect("paired")),
        "list(tuple(1, 7), tuple(2, 8))"
    );
    define_ok(&mut session, "third", iter_list("list(9)"));
    define_ok(&mut session, "nested", iter_zip("paired", "third"));
    assert_eq!(
        exec_shown(&mut session, iter_collect("nested")),
        "list(tuple(tuple(1, 7), 9))"
    );
}

#[test]
fn map_and_filter_call_owned_user_functions_with_their_captures() {
    let mut session = Session::new();
    define_ok(&mut session, "offset", literal_req("10"));
    define_functions(&mut session, &["fn add(x) := { x + offset }"]);
    define_ok(&mut session, "source", iter_range("0", "3", None));
    define_ok(&mut session, "mapped", iter_map("source", "add"));
    define_ok(&mut session, "offset", literal_req("100"));
    define_functions(&mut session, &["fn add(x) := { x + offset }"]);
    assert_eq!(
        exec_shown(&mut session, iter_collect("mapped")),
        "list(10, 11, 12)"
    );

    define_functions(&mut session, &["fn is_two(x) := { run col-equal(x, 2) }"]);
    define_ok(&mut session, "selected", iter_filter("source", "is_two"));
    assert_eq!(
        exec_shown(&mut session, iter_collect("selected")),
        "list(2)"
    );
    for (status, item) in [("skip", None), ("skip", None), ("yield", Some("2"))] {
        define_ok(&mut session, "transition", iter_step("selected"));
        assert_step_record(&mut session, "transition", status, item);
        define_ok(&mut session, "selected", col_field("transition", "next"));
    }

    define_functions(&mut session, &["fn wrap(x) := { (x, \"semi;colon\") }"]);
    define_ok(&mut session, "wrapped", iter_map("source", "wrap"));
    assert_eq!(
        exec_shown(&mut session, iter_collect("wrapped")),
        "list(tuple(0, \"semi;colon\"), tuple(1, \"semi;colon\"), tuple(2, \"semi;colon\"))"
    );
    define_functions(
        &mut session,
        &["fn collected() := { let local = run iter-map(source, add); run iter-collect(local) }"],
    );
    assert_eq!(
        exec_shown(&mut session, Request::new("call", "", "call collected()")),
        "list(100, 101, 102)"
    );
}

#[test]
fn zip_keeps_the_left_value_across_right_skips_and_does_not_consult_after_done() {
    let mut session = Session::new();
    define_functions(&mut session, &["fn is_two(x) := { run col-equal(x, 2) }"]);
    define_ok(&mut session, "left", iter_list("list(7)"));
    define_ok(&mut session, "source", iter_list("list(1, 2)"));
    define_ok(&mut session, "right", iter_filter("source", "is_two"));
    define_ok(&mut session, "paired", iter_zip("left", "right"));
    for (status, item) in [
        ("skip", None),
        ("skip", None),
        ("yield", Some("tuple(7, 2)")),
        ("done", None),
    ] {
        define_ok(&mut session, "transition", iter_step("paired"));
        assert_step_record(&mut session, "transition", status, item);
        define_ok(&mut session, "paired", col_field("transition", "next"));
    }

    define_functions(&mut session, &["fn fail(x) := { 1/0 }"]);
    define_ok(&mut session, "empty", iter_list("list()"));
    define_ok(&mut session, "failing", iter_map("source", "fail"));
    define_ok(&mut session, "paired", iter_zip("empty", "failing"));
    assert_eq!(exec_shown(&mut session, iter_collect("paired")), "list()");
    define_ok(&mut session, "paired", iter_zip("failing", "empty"));
    let err = exec_fail(&mut session, iter_collect("paired"));
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));
}

// A predicate without a decision is a state here and no error, and a value of another
// kind than `truth` is `Unsupported`.
#[test]
fn collection_errors_propagate_without_committing_a_partial_list() {
    let mut session = Session::new();
    define_ok(&mut session, "result", literal_req("list(99)"));
    define_functions(&mut session, &["fn reciprocal(x) := { 1/x }"]);
    define_ok(&mut session, "source", iter_list("list(1, 0)"));
    define_ok(&mut session, "mapped", iter_map("source", "reciprocal"));
    let err = define_fail(&mut session, "result", iter_collect("mapped"));
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));
    assert_eq!(exec_shown(&mut session, literal_req("result")), "list(99)");
    assert_eq!(
        exec_shown(&mut session, iter_collect("source")),
        "list(1, 0)"
    );

    define_functions(
        &mut session,
        &["fn predicate(x) := { run col-equal(z, 1) }"],
    );
    define_ok(&mut session, "selected", iter_filter("source", "predicate"));
    let before = snapshot(&session);
    let (out, _) = define_with(&mut session, "result", iter_collect("selected"), generous());
    assert!(matches!(
        out.result(),
        Ok(Settled::State(MathState::Undecided))
    ));
    assert!(same_snapshot(&snapshot(&session), &before));
    define_functions(&mut session, &["fn predicate(x) := { 1 }"]);
    define_ok(&mut session, "selected", iter_filter("source", "predicate"));
    let err = define_fail(&mut session, "result", iter_collect("selected"));
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Unsupported));

    define_functions(&mut session, &["fn wrong(x, y) := { x }"]);
    define_ok(&mut session, "mapped", iter_map("source", "wrong"));
    let err = exec_fail(&mut session, iter_collect("mapped"));
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::InvalidBinding));

    // The forecast of a `map` is that of its source, which is refused before a call.
    define_ok(&mut session, "source", iter_range("0", "1000000", None));
    define_functions(&mut session, &["fn fail(x) := { 1/0 }"]);
    define_ok(&mut session, "mapped", iter_map("source", "fail"));
    let err = define_fail(&mut session, "result", iter_collect("mapped"));
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
}

#[test]
fn combinatorial_commands_follow_source_positions_including_duplicate_values() {
    let mut session = Session::new();
    for (req, expected) in [
        (
            iter_combinations("list(1, 2, 3)", "2"),
            "list(tuple(1, 2), tuple(1, 3), tuple(2, 3))",
        ),
        (
            iter_permutations("list(1, 2, 3)", "2"),
            "list(tuple(1, 2), tuple(1, 3), tuple(2, 1), tuple(2, 3), tuple(3, 1), tuple(3, 2))",
        ),
        (
            iter_product(&["list(0, 1)", "list(0, 1)"]),
            "list(tuple(0, 0), tuple(0, 1), tuple(1, 0), tuple(1, 1))",
        ),
        (
            iter_combinations("list(7, 7, 9)", "2"),
            "list(tuple(7, 7), tuple(7, 9), tuple(7, 9))",
        ),
        (
            iter_permutations("list(7, 7)", "2"),
            "list(tuple(7, 7), tuple(7, 7))",
        ),
        (iter_product(&[]), "list(tuple())"),
        (iter_product(&["list(1)", "list()"]), "list()"),
        (iter_combinations("list()", "0"), "list(tuple())"),
        (iter_permutations("list()", "0"), "list(tuple())"),
        (iter_combinations("list(1)", "2"), "list()"),
        (iter_permutations("list(1)", "2"), "list()"),
    ] {
        define_ok(&mut session, "source", req);
        assert_eq!(exec_shown(&mut session, iter_collect("source")), expected);
    }
}

#[test]
fn known_infinite_iterators_step_but_never_materialize() {
    let mut session = Session::new();
    define_ok(&mut session, "source", iter_counter("-2", Some("3")));
    define_ok(&mut session, "transition", iter_step("source"));
    assert_step_record(&mut session, "transition", "yield", Some("-2"));
    define_ok(&mut session, "source", col_field("transition", "next"));
    define_ok(&mut session, "transition", iter_step("source"));
    assert_step_record(&mut session, "transition", "yield", Some("1"));
    assert_limit(
        &exec_fail(&mut session, iter_collect("source")),
        LimitField::Nodes,
    );

    define_ok(&mut session, "source", iter_counter("4", None));
    define_ok(&mut session, "transition", iter_step("source"));
    define_ok(&mut session, "source", col_field("transition", "next"));
    define_ok(&mut session, "transition", iter_step("source"));
    assert_step_record(&mut session, "transition", "yield", Some("5"));

    define_ok(
        &mut session,
        "source",
        iter_repeat(r#"list("a;b", tuple(3))"#),
    );
    define_ok(&mut session, "transition", iter_step("source"));
    assert_step_record(
        &mut session,
        "transition",
        "yield",
        Some(r#"list("a;b", tuple(3))"#),
    );
    assert_limit(
        &exec_fail(&mut session, iter_collect("source")),
        LimitField::Nodes,
    );
}

#[test]
fn argument_errors_keep_the_prior_binding_and_version() {
    let mut session = Session::new();
    define_ok(&mut session, "keep", Request::new("eval", "", "17"));
    define_ok(&mut session, "source", iter_range("0", "2", None));

    // 14 domain and type errors.
    for (req, expected_fault) in [
        (iter_range("0", "2", Some("0")), FaultKind::InvalidInterval),
        (iter_range("1/2", "2", None), FaultKind::Unsupported),
        (iter_range("0", "\"2\"", None), FaultKind::Unsupported),
        (iter_list("tuple(1)"), FaultKind::Unsupported),
        (iter_map("source", "1"), FaultKind::Unsupported),
        (iter_filter("source", "1"), FaultKind::Unsupported),
        (iter_zip("source", "list(1)"), FaultKind::Unsupported),
        (iter_product(&["tuple(1)"]), FaultKind::Unsupported),
        (iter_combinations("list(1)", "-1"), FaultKind::Unsupported),
        (iter_permutations("list(1)", "1/2"), FaultKind::Unsupported),
        (iter_collect("list(1)"), FaultKind::Unsupported),
        (iter_step("1"), FaultKind::Unsupported),
        (iter_collect("absent"), FaultKind::UnknownSymbol),
        (iter_map("source", "absent"), FaultKind::UnknownSymbol),
    ] {
        let err = define_fail(&mut session, "keep", req);
        assert_eq!(err.kind(), ErrorKind::Fault(expected_fault));
    }

    // 13 syntax errors (missing required roles, empty inputs, duplicate roles,
    // and malformed string literal).
    for req in [
        Request::new("iter-range", "", ""),
        Request::new("iter-range", "", "0"),
        Request::new("iter-range", "", "0")
            .with_operand("end", "1")
            .with_operand("step", "2")
            .with_operand("step", "3"),
        Request::new("iter-counter", "", ""),
        Request::new("iter-list", "", ""),
        Request::new("iter-map", "", "source"),
        iter_filter("source", ""),
        iter_zip("", "source"),
        iter_product(&["list(1)", ""]),
        Request::new("iter-permutations", "", "list(1)"),
        Request::new("iter-combinations", "", "list(1)")
            .with_operand("count", "1")
            .with_operand("count", "2"),
        Request::new("iter-step", "", ""),
        iter_repeat("\"unclosed; text"),
    ] {
        let err = define_fail(&mut session, "keep", req);
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Syntax));
    }

    // 2 extra-operand cases: operations that take only `input` reject unknown
    // operand roles with `Unsupported`.
    for req in [
        iter_repeat("1").with_operand("extra", "2"),
        iter_collect("source").with_operand("extra", "source"),
    ] {
        let err = define_fail(&mut session, "keep", req);
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Unsupported));
    }

    assert_eq!(
        exec_shown(&mut session, Request::new("eval", "", "keep")),
        "17"
    );
}

#[test]
fn stale_work_and_cancellation_failures_do_not_commit_iterator_assignments() {
    let mut session = Session::new();
    define_ok(&mut session, "keep", Request::new("eval", "", "17"));
    define_ok(&mut session, "source", iter_range("0", "3", None));
    let before = snapshot(&session);
    let version = session.version();

    let stale_req = Request::new("iter-range", "", "malformed")
        .with_input_version(72)
        .with_context_version(version - 1);
    let mut ctx = context(generous());
    let stale_out = session.define("keep", &stale_req, &mut ctx);
    assert_eq!(
        stale_out.result().as_ref().unwrap_err().kind(),
        ErrorKind::Fault(FaultKind::StaleEnvironment)
    );
    assert!(same_snapshot(&snapshot(&session), &before));

    let (work_out, work_ctx) = define_with(
        &mut session,
        "keep",
        iter_step("source"),
        Limits::new().with_max_work(0),
    );
    assert_limit(work_out.result().as_ref().unwrap_err(), LimitField::Work);
    assert_eq!(work_ctx.work_used(), 0);
    assert!(same_snapshot(&snapshot(&session), &before));

    let flag = CancelFlag::new();
    flag.cancel();
    let mut cancelled_ctx = Context::new(Limits::new(), flag);
    let req = iter_collect("source").with_context_version(session.version());
    let cancelled_out = session.define("keep", &req, &mut cancelled_ctx);
    assert_eq!(
        cancelled_out.result().as_ref().unwrap_err().kind(),
        ErrorKind::Cancelled
    );
    assert!(same_snapshot(&snapshot(&session), &before));
}

#[test]
fn single_command_dispatch_uses_one_operand_per_argument_and_work_options() {
    for name in [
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
    ] {
        assert!(operation(name).is_some(), "{name} must be registered");
    }

    let run_cli = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_kalyx"))
            .args(args)
            .output()
            .expect("spawn kalyx binary")
    };

    for args in [
        &["--operand", "end=3", "iter-range", "0"][..],
        &["iter-counter", "0"],
        &["iter-repeat", r#""a;b""#],
        &["iter-list", "list(1, 2)"],
        &["iter-product"],
        &["--operand", "count=2", "iter-permutations", "list(1, 2)"],
        &["--operand", "count=1", "iter-combinations", "list(1, 2)"],
    ] {
        let output = run_cli(args);
        assert_eq!(
            output.status.code(),
            Some(0),
            "{args:?}: stderr={}",
            String::from_utf8_lossy(&output.stderr)
        );
    }

    // Options precede the operation; `--work 0` fails the request (exit 1),
    // invalid `--work`, trailing options, unroled operands, or missing
    // required operands are usage errors (exit 2).
    assert_eq!(
        run_cli(&["--work", "0", "--operand", "end=3", "iter-range", "0"])
            .status
            .code(),
        Some(1)
    );
    assert_eq!(
        run_cli(&["--work", "bad", "--operand", "end=3", "iter-range", "0"])
            .status
            .code(),
        Some(2)
    );
    // A trailing option is not read as an option.
    assert_eq!(
        run_cli(&["--operand", "end=3", "iter-range", "0", "--work", "0"])
            .status
            .code(),
        Some(2)
    );
    // The second operand requires its `--operand` role.
    assert_eq!(run_cli(&["iter-range", "0", "3"]).status.code(), Some(2));
    assert_eq!(run_cli(&["iter-range"]).status.code(), Some(2));
}

// ---------------------------------------------------------------------------
// Inventory completeness check (all 80 rows of the collections slice)

#[test]
fn every_inventory_row_of_the_collections_slice_has_its_disposition() {
    let source = include_str!("collections_slice.rs");
    assert!(!source.contains(concat!("#[", "ignore")));
    assert!(!source.contains(concat!("#[", "cfg")));

    let rows: Vec<&str> = include_str!("../vectors/integration_tests.tsv")
        .lines()
        .map(|line| line.split('\t').next().unwrap())
        .filter(|id| {
            id.starts_with("environment::collections::")
                || id.starts_with("environment::iterators_commands::")
                || id.starts_with("environment::arrays_commands::")
                || id.starts_with("environment::data_commands::")
        })
        .collect();
    let known: BTreeSet<&str> = rows.iter().copied().collect();
    assert_eq!((rows.len(), known.len()), (80, 80));
    assert_eq!(
        rows.iter()
            .filter(|id| id.starts_with("environment::collections::"))
            .count(),
        51
    );
    assert_eq!(
        rows.iter()
            .filter(|id| id.starts_with("environment::iterators_commands::"))
            .count(),
        12
    );
    assert_eq!(
        rows.iter()
            .filter(|id| id.starts_with("environment::arrays_commands::"))
            .count(),
        10
    );
    assert_eq!(
        rows.iter()
            .filter(|id| id.starts_with("environment::data_commands::"))
            .count(),
        7
    );

    let mut replayed = 0_usize;
    let mut arrays = 0_usize;
    let mut data = 0_usize;

    for id in rows {
        let leaf = id.rsplit("::").next().unwrap();
        let exists = source.contains(&format!("#[test]\nfn {leaf}() {{"));
        if id.starts_with("environment::arrays_commands::") {
            assert!(!exists, "deferred arrays row should not be replayed: {id}");
            arrays += 1;
        } else if id.starts_with("environment::data_commands::") {
            assert!(!exists, "deferred data row should not be replayed: {id}");
            data += 1;
        } else {
            assert!(exists, "missing top-level replayed test for {id}");
            replayed += 1;
        }
    }

    assert_eq!((replayed, arrays, data), (63, 10, 7));
}
