//! The command entry, as code outside the library sees it: the dispatch
//! operations, the rejected requests and their order, the operand table and
//! the cause frames of errors, the versions that an outcome echoes, the line
//! bytes of outcomes and their bounded output, the representative lines at
//! their limits, the deadline and cancellation, a property test of the
//! determinism of lines, and the replay of every case of `vectors/r02.tsv`
//! with its comparison.
//! The rules are those of `docs/components/command/contract.md` and of the
//! output lines of `docs/semantics.md`. Errors are compared by kind, span,
//! cause frames and exceeded limit, and no message is compared with a fixed
//! text; a few tests ask only that the message of a missing role ends with the
//! name of the role and that the message about a reserved name does not say
//! what an earlier release said.

#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "the helpers of the tests unwrap their results and panic on a malformed case, as the tests do"
)]

use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use kalyx::algebra::{
    Factorization, MultivariateDivision, MultivariateFactorization, PartialFractions,
    RationalFunction, SquarefreeDecomposition,
};
use kalyx::assumptions::{Assumptions, Property};
use kalyx::coefficient::Rationals;
use kalyx::command::{
    Answer, DivremAnswer, GcdexAnswer, MultivariatePolynomialAnswer, OperationMeta, QueryAnswer,
    RolePresence, Settings, operations, serialize,
};
use kalyx::context::{CancelFlag, CancelProbe, Clock, Storage};
use kalyx::functions::{FunctionValue, SeriesExpansion};
use kalyx::multivariate::{MonomialOrder, MultivariatePolynomial, MultivariateRing};
use kalyx::number::Rational;
use kalyx::polynomial::{Polynomial, PolynomialRing};
use kalyx::real_roots::{
    ComplexAlgebraic, RealRoots, RootCount, count_real_roots, evaluate_algebraic_term,
    evaluate_complex_term,
};
use kalyx::real_sets::RealSet;
use kalyx::session::Session;
use kalyx::syntax::{parse, parse_condition, parse_real_set, parse_scope};
use kalyx::term::{CallClass, Term, TermKind};
use kalyx::value::{Value, find_kind};
use kalyx::{
    Completeness, Context, Error, ErrorKind, Evidence, FaultKind, LimitAmount, LimitExceeded,
    LimitField, LimitId, LimitScope, Limits, Outcome, Request, Settled, Span, Truth, execute,
};

mod requests;

const VECTORS: &str = include_str!("../vectors/r02.tsv");

/// The input syntax and semantics, with the examples of the output lines.
const SEMANTICS: &str = include_str!("../docs/semantics.md");

/// The contract of the command entry, which states the bound $d$ of the
/// nested frames of an error.
const CONTRACT: &str = include_str!("../docs/components/command/contract.md");

/// The most nested frames of an error, the bound $d$ as the contract of the
/// command entry states it, `$d = <n>$`, the same wherever it does; a unit
/// test of the command entry checks that this is the constant of the
/// library.
fn nested_frames() -> usize {
    let stated: Vec<usize> = CONTRACT
        .split("$d = ")
        .skip(1)
        .map(|rest| rest.split_once('$').unwrap().0.parse().unwrap())
        .collect();
    assert!(!stated.is_empty(), "the contract states d");
    assert!(
        stated.windows(2).all(|pair| pair[0] == pair[1]),
        "{stated:?}"
    );
    stated[0]
}

/// The representative request of the operation `name`, with its limits; an
/// operation of the dispatch table without one fails the test that asks for it.
fn representative(name: &str) -> (Request, Limits) {
    requests::forms()
        .iter()
        .map(requests::request)
        .find(|(request, _)| request.operation == name)
        .unwrap_or_else(|| panic!("no request for {name} in tests/requests/mod.rs"))
}

/// Every operation of the dispatch table that needs no session, with its
/// representative request and the limits of it.
fn stateless_operations() -> Vec<(&'static OperationMeta, Request, Limits)> {
    let stateless: Vec<_> = operations()
        .iter()
        .filter(|meta| !meta.requires_session())
        .map(|meta| {
            let (request, limits) = representative(meta.name());
            (meta, request, limits)
        })
        .collect();
    assert_eq!(stateless.len() + SESSION_OPERATIONS, operations().len());
    stateless
}

/// The operations that need a session, `session-set`, `session-get`,
/// `session-vars`, `session-clear`, `assume`, `assumptions`, `series-coeff`, `fn`
/// and `call`.
const SESSION_OPERATIONS: usize = 9;

/// Whether `operation` requires a role of the operand table.
fn requires_a_role(operation: &OperationMeta) -> bool {
    operation.roles().iter().any(|role| {
        matches!(
            role.presence(),
            RolePresence::Required | RolePresence::RequiredRepeatable
        )
    })
}

/// Whether `operation` reads its input, and its roles that are conditions,
/// through the nested category `ineq`.
fn enters_ineq(operation: &str) -> bool {
    matches!(operation, "rel-and" | "rel-or" | "rel-not")
}

/// A session that binds `a` to 1, `T` to a series and `f` to a function, at version 3.
fn session_with_a_name() -> Session {
    let mut session = Session::new();
    let outcome = session.define("a", &Request::new("eval", "", "1"), &mut context(wide()));
    assert!(outcome.result().is_ok());
    let series = Request::new("f-series", "x", "sin(x)")
        .with_operand("center", "0")
        .with_operand("order", "5")
        .with_context_version(1);
    let outcome = session.define("T", &series, &mut context(wide()));
    assert!(outcome.result().is_ok());
    let function = Request::new("fn", "", "fn f(x) = a*x").with_context_version(2);
    let outcome = session.execute(&function, &mut context(wide()));
    assert!(outcome.result().is_ok());
    assert_eq!(session.version(), 3);
    session
}

// ---------------------------------------------------------------------------
// Fakes and helpers

/// A clock whose reading the test sets, counting its readings.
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

    fn reads(&self) -> u64 {
        self.reads.load(Ordering::SeqCst)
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

/// A clock that advances by one nanosecond at every reading, from 1.
#[derive(Clone, Default)]
struct TickingClock {
    reads: Arc<AtomicU64>,
}

impl Clock for TickingClock {
    fn now(&mut self) -> u64 {
        self.reads.fetch_add(1, Ordering::SeqCst) + 1
    }

    fn fork(&self) -> Box<dyn Clock> {
        Box::new(self.clone())
    }
}

/// A probe that counts its polls and reports cancellation from the poll
/// after the first `cancel_after` polls on, as a flag set between two polls
/// does.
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

/// Limits raised far beyond every request of these tests, for reading
/// answers and for writing the lines of large results.
fn wide() -> Limits {
    Limits::new()
        .with_max_work(u64::MAX)
        .with_max_depth(1 << 20)
        .with_max_nodes(1 << 40)
        .with_max_storage_bytes(1 << 40)
        .with_max_output_bytes(u64::MAX)
        .with_max_exponent(1 << 20)
        .with_max_integer_bits(1 << 20)
}

/// The outcome of `request` under `limits`, with the context it charged.
fn run(request: &Request, limits: Limits) -> (Outcome, Context) {
    let mut c = context(limits);
    let outcome = execute(request, &mut c);
    (outcome, c)
}

/// The term of the outcome, which must be a value.
fn value(outcome: &Outcome) -> &Term {
    match outcome.result() {
        Ok(Settled::Value(Answer::Term(term))) => term,
        Ok(Settled::Value(_)) => panic!("expected Answer::Term value"),
        Ok(Settled::State(state)) => panic!("expected Answer::Term value, got state {state:?}"),
        Ok(_) => panic!("expected Answer::Term value, got unhandled settled variant"),
        Err(error) => panic!("expected Answer::Term value, got error {:?}", error.kind()),
    }
}

/// The error of the outcome, which must be an error.
fn error(outcome: &Outcome) -> &Error {
    match outcome.result() {
        Err(error) => error,
        Ok(Settled::Value(_)) => panic!("expected error, got settled value"),
        Ok(Settled::State(state)) => panic!("expected error, got state {state:?}"),
        Ok(_) => panic!("expected error, got unhandled settled variant"),
    }
}

/// Whether `term` is the term of `source`, read under wide limits.
fn is(term: &Term, source: &str) -> bool {
    let c = &mut context(wide());
    let expected = parse(source, c).expect(source);
    term.equals(&expected, c).unwrap()
}

/// The line of `outcome`, written under wide limits, as text.
fn line(outcome: &Outcome) -> String {
    let c = &mut context(wide());
    let bytes = serialize(outcome, c).unwrap();
    assert_eq!(
        c.output_used(),
        bytes.len() as u64,
        "every byte is charged once"
    );
    String::from_utf8(bytes).expect("a line is UTF-8")
}

/// The fields of a line, without its line feed.
fn fields(line: &str) -> Vec<&str> {
    line.strip_suffix('\n')
        .expect("a line ends with a line feed")
        .split('\t')
        .collect()
}

fn assert_fault(error: &Error, fault: FaultKind, span: Option<Span>) {
    assert_eq!(error.kind(), ErrorKind::Fault(fault), "{error}");
    assert_eq!(error.span(), span, "{error}");
}

/// The cause frames of `error`, each as its name and operand index.
fn frames(error: &Error) -> Vec<(&str, u64)> {
    error
        .frames()
        .iter()
        .map(|frame| (frame.name(), frame.operand_index()))
        .collect()
}

fn assert_limit(error: &Error, field: LimitField) {
    assert_eq!(error.kind(), ErrorKind::ResourceLimit, "{error}");
    assert_eq!(
        error.exceeded().unwrap().id(),
        &LimitId::Field(field),
        "{error}"
    );
}

// ---------------------------------------------------------------------------
// The three operations

// `eval` gives the exact number of its input, as a term.
#[test]
fn eval_gives_the_exact_number_of_the_input() {
    for (input, answer) in [
        ("1/3 + 1/6", "1/2"),
        ("0.1 + 0.2", "3/10"),
        ("-2^2 + 2^3^2", "508"),
        ("(2/3)^(-5)", "243/32"),
        (
            "18446744073709551616^2",
            "340282366920938463463374607431768211456",
        ),
    ] {
        let (outcome, _) = run(&Request::new("eval", "x", input), Limits::new());
        assert!(is(value(&outcome), answer), "{input}");
        assert_eq!(line(&outcome), format!("value\t0\t0\t0\t{answer}\n"));
    }
}

// `expand` gives the polynomial of its input in the variable, converted back
// to a term.
#[test]
fn expand_gives_the_polynomial_of_the_input_as_a_term() {
    let request = Request::new("expand", "x", "(x+1)^5");
    let (outcome, _) = run(&request, Limits::new());
    assert!(is(
        value(&outcome),
        "x^5 + 5*x^4 + 10*x^3 + 10*x^2 + 5*x + 1"
    ));
    assert_eq!(
        line(&outcome),
        "value\t0\t0\t0\t1 + 5*x + 10*x^2 + 10*x^3 + 5*x^4 + x^5\n"
    );
    let request = Request::new("expand", "t", "(t-1)*(t+1) - t^2");
    let (outcome, _) = run(&request, Limits::new());
    assert!(is(value(&outcome), "-1"));
}

// `diff` gives the derivative by the variable of the polynomial of its
// input.
#[test]
fn diff_gives_the_derivative_by_the_variable() {
    let request = Request::new("diff", "t", "(t^3-2*t)/3");
    let (outcome, _) = run(&request, Limits::new());
    assert!(is(value(&outcome), "t^2 - 2/3"));
    assert_eq!(line(&outcome), "value\t0\t0\t0\t-2/3 + t^2\n");
    let request = Request::new("diff", "x", "7");
    let (outcome, _) = run(&request, Limits::new());
    assert!(is(value(&outcome), "0"));
}

// ---------------------------------------------------------------------------
// Rejected requests

// An operation that the dispatch table does not hold fails with
// `Unsupported`, without a span, before any work: names are compared byte
// for byte.
#[test]
fn an_unknown_operation_is_unsupported_before_any_work() {
    for name in [
        "solve",
        "",
        "EVAL",
        "Expand",
        "eval ",
        " diff",
        "diff\n",
        "integrate",
        "évaluer",
    ] {
        let request = Request::new(name, "x", "x + 1");
        let (outcome, c) = run(&request, Limits::new());
        assert_fault(error(&outcome), FaultKind::Unsupported, None);
        assert_eq!(c.work_used(), 0, "{name:?}");
        let text = line(&outcome);
        assert_eq!(
            fields(&text)[..10].join(" "),
            "error 0 0 0 Unsupported - - - - -"
        );
    }
}

// A missing operand, an input that is empty or holds only whitespace, fails
// with `Syntax` and the empty span at the end of the input, for every
// operation that reads the input, with the operands by role that it requires.
// `poly-ring` and `iter-product` read no input, so each gives the same value
// for every blank input. Of the operations of a session, `session-set`, which
// reads its input as the operation that it runs does, `assume`,
// `series-coeff`, `fn` and `call` read theirs.
#[test]
fn a_missing_operand_is_a_syntax_error_at_the_end_of_the_input() {
    let blanks = ["", " ", "\t", "\n\r\u{c} \t"];
    let mut read = 0;
    for (meta, mut request, limits) in stateless_operations() {
        let (whole, _) = run(&request, limits);
        for input in blanks {
            request.input = input.to_owned();
            let (outcome, _) = run(&request, limits);
            if !meta.reads_input() {
                assert!(matches!(meta.name(), "poly-ring" | "iter-product"));
                assert_eq!(line(&outcome), line(&whole));
                continue;
            }
            let end = input.len();
            assert_fault(error(&outcome), FaultKind::Syntax, Span::new(end, end));
            let text = line(&outcome);
            let span = format!("{end}..{end}");
            assert_eq!(fields(&text)[4..6], ["Syntax", span.as_str()]);
        }
        read += usize::from(meta.reads_input());
    }
    assert_eq!(read, 92);

    let mut session = session_with_a_name();
    let of_a_session = ["session-set", "assume", "series-coeff", "fn", "call"]
        .map(|name| representative(name).0)
        .into_iter()
        .chain([Request::new("assume", "", "")]);
    for mut request in of_a_session {
        request.context_version = 3;
        for input in blanks {
            request.input = input.to_owned();
            let outcome = session.execute(&request, &mut context(Limits::new()));
            let end = input.len();
            assert_fault(error(&outcome), FaultKind::Syntax, Span::new(end, end));
            assert_eq!(session.version(), 3, "nothing is committed");
        }
    }
}

// The earlier implementation read a request line whose command word had no
// operand, such as `eval`, as an expression: the command fell back to
// simplification of the word itself, which succeeded with the symbol `eval`.
// Here the operation and its operand are separate fields of the request, an
// operation without an operand fails with `Syntax` and never gives a value,
// and an unknown operation never falls back to another operation.
#[test]
fn an_operation_without_an_operand_never_falls_back_to_a_result() {
    let mut without_a_role = 0;
    for (meta, mut request, limits) in stateless_operations() {
        // Without the operands by role that it requires, an operation fails
        // before it reads anything, so its error has no span and no frame.
        if requires_a_role(meta) {
            let bare = Request::new(meta.name(), &request.variable, &request.input);
            let (outcome, _) = run(&bare, limits);
            assert_fault(error(&outcome), FaultKind::Syntax, None);
            assert!(error(&outcome).frames().is_empty(), "{bare:?}");
            assert_eq!(fields(&line(&outcome))[0], "error");
            without_a_role += 1;
        }
        if !meta.reads_input() {
            continue;
        }
        request.input.clear();
        let (outcome, _) = run(&request, limits);
        assert_fault(error(&outcome), FaultKind::Syntax, Span::new(0, 0));
        // Every field but the message: a syntax error at the start of the
        // empty input, so the operation did not become an operand.
        let text = line(&outcome);
        let first = if enters_ineq(meta.name()) {
            assert_eq!(fields(&text)[11], "0>ineq#0");
            "error-at"
        } else {
            "error"
        };
        assert_eq!(
            fields(&text)[..10].join("\t"),
            format!("{first}\t0\t0\t0\tSyntax\t0..0\t-\t-\t-\t-")
        );
    }
    assert_eq!(without_a_role, 53);
    // Of the operations of a session, `session-set`, `session-get` and
    // `series-coeff` require roles; `session-vars`, `fn` and `call` have no role,
    // and those of the others are optional.
    for operation in ["session-set", "session-get", "series-coeff"] {
        let request = Request::new(operation, "x", "1").with_context_version(3);
        let outcome = session_with_a_name().execute(&request, &mut context(Limits::new()));
        assert_fault(error(&outcome), FaultKind::Syntax, None);
        assert!(error(&outcome).frames().is_empty(), "{request:?}");
    }
    for (operation, input) in [("solve", "eval"), ("", "expand"), ("eval x", "")] {
        let (outcome, _) = run(&Request::new(operation, "x", input), Limits::new());
        assert_fault(error(&outcome), FaultKind::Unsupported, None);
    }
}

// An entry of the operand table whose role the operation does not read is
// an unknown role: the entry first charges one unit, then fails with
// `Unsupported`, without a span, with the frame of the operation at the index
// of the entry, and its line is an `error-at` line with that index as its
// location. The table comes before the check of the required roles and before
// the variable, so neither a missing role nor a malformed variable is seen.
#[test]
fn an_unknown_role_is_unsupported_at_its_index() {
    const UNKNOWN: &str = "no_such_role";
    for (meta, _, _) in stateless_operations() {
        let operation = meta.name();
        assert!(meta.roles().iter().all(|role| role.name() != UNKNOWN));
        for variable in ["x", "1x"] {
            let request = Request::new(operation, variable, "1")
                .with_operand(UNKNOWN, "x: real")
                .with_operand(UNKNOWN, "x: positive");
            let (outcome, c) = run(&request, Limits::new());
            let error = error(&outcome);
            assert_fault(error, FaultKind::Unsupported, None);
            assert_eq!(frames(error), [(operation, 1)], "{request:?}");
            assert_eq!(c.work_used(), 1, "one unit for the entry: {request:?}");
            let text = line(&outcome);
            let found = fields(&text);
            assert_eq!(found.len(), 12, "{text:?}");
            assert_eq!(
                (found[0], found[4], found[5], found[11]),
                ("error-at", "Unsupported", "-", "1")
            );
            assert_shape(&text, &outcome);
        }
    }
    // A role is compared byte for byte with those that the operation reads,
    // here `scope`.
    let scoped = |role: &str| {
        let request = Request::new("fexpr", "", "x").with_operand(role, "x: real");
        run(&request, Limits::new()).0
    };
    assert!(scoped("scope").result().is_ok());
    for role in ["", "input", "variable", "Scope", "scope ", "scop"] {
        let outcome = scoped(role);
        assert_fault(error(&outcome), FaultKind::Unsupported, None);
        assert_eq!(frames(error(&outcome)), [("fexpr", 1)], "{role:?}");
    }
    // In a session the comparison of the versions charges one unit before the
    // entries. `session-set` takes the roles of the operation that it runs, so
    // it knows that a role is unknown only once it has read that name.
    for operation in [
        "session-get",
        "session-vars",
        "session-clear",
        "assume",
        "assumptions",
        "series-coeff",
        "fn",
        "call",
    ] {
        let request = Request::new(operation, "", "")
            .with_context_version(3)
            .with_operand(UNKNOWN, "a");
        let c = &mut context(Limits::new());
        let outcome = session_with_a_name().execute(&request, c);
        assert_fault(error(&outcome), FaultKind::Unsupported, None);
        assert_eq!(frames(error(&outcome)), [(operation, 1)]);
        assert_eq!(c.work_used(), 2, "{operation}");
    }
    let (request, _) = representative("session-set");
    let request = request.with_context_version(3).with_operand(UNKNOWN, "a");
    let outcome = session_with_a_name().execute(&request, &mut context(Limits::new()));
    assert_fault(error(&outcome), FaultKind::Unsupported, None);
    assert_eq!(frames(error(&outcome)), [("session-set", 3)]);
}

/// For each way to read a role, as the metadata of the dispatch table names
/// it, a text that it reads, with the other ways whose texts it reads too. No
/// two ways read the same of these texts, so what a role reads and rejects
/// shows how it is read.
const WITNESSES: [(&str, &str, &[&str]); 18] = [
    (
        "input",
        "0 + 1",
        &[
            "property",
            "monomial_order",
            "u32",
            "usize",
            "rounding",
            "symbol",
            "operation",
            "assume_mode",
            "identifier",
        ],
    ),
    ("scope_input", "x: real", &[]),
    ("property", "positive", &[]),
    (
        "symbols",
        "x, y",
        &[
            "property",
            "monomial_order",
            "rounding",
            "symbol",
            "operation",
            "assume_mode",
            "identifier",
        ],
    ),
    ("monomial_order", "lex", &[]),
    ("binding", "x = 1", &[]),
    ("set_input", "Icc(0, 1)", &[]),
    ("condition_input", "x > 0", &[]),
    ("field_input", "field(x^2 + 1, 1)", &[]),
    ("u32", "8", &[]),
    ("usize", "4294967296", &["u32"]),
    ("rounding", "down", &[]),
    (
        "precision",
        "bits: 30; rounding: nearest; abs: 1/1000; rel: 1/1000; guards: 8..16; iterations: 100",
        &["u32"],
    ),
    (
        "symbol",
        "a",
        &[
            "property",
            "monomial_order",
            "rounding",
            "operation",
            "assume_mode",
        ],
    ),
    ("operation", "eval", &[]),
    ("assume_mode", "merge", &[]),
    (
        "literal_input",
        "[1, 2]",
        &[
            "input",
            "property",
            "monomial_order",
            "u32",
            "usize",
            "rounding",
            "symbol",
            "operation",
            "assume_mode",
            "identifier",
        ],
    ),
    (
        "identifier",
        " a ",
        &[
            "property",
            "monomial_order",
            "rounding",
            "symbol",
            "operation",
            "assume_mode",
        ],
    ),
];

// The start symbol that the metadata gives for a role is how the operation
// reads it. Each role takes the text of every way in turn, in a request that
// is otherwise valid: the ways whose texts it reads must be those of its start
// symbol. A text is rejected when the error names the operand of the role and
// says that its form is wrong; any other error comes from what the text means.
// In a session a scope may be a name, so one that no scope is bound to is
// rejected as a name and not for its form.
#[test]
fn every_role_is_read_as_its_metadata_says() {
    let mut accepted = std::collections::BTreeSet::new();
    for (symbol, _, others) in WITNESSES {
        let reads: std::collections::BTreeSet<&str> =
            others.iter().copied().chain([symbol]).collect();
        assert!(accepted.insert(reads), "{symbol} reads what another does");
    }

    let rows: Vec<(Request, Limits)> = requests::forms()
        .iter()
        .chain(&requests::REQUESTS)
        .map(requests::request)
        .collect();
    let session_with_iterators = || {
        let mut session = Session::new();
        let first = Request::new("iter-list", "", "[1, 2]");
        assert!(
            session
                .define("it1", &first, &mut context(wide()))
                .result()
                .is_ok()
        );
        let second = Request::new("iter-list", "", "[3, 4]").with_context_version(1);
        assert!(
            session
                .define("it2", &second, &mut context(wide()))
                .result()
                .is_ok()
        );
        let function = Request::new("fn", "", "fn f(x) = x").with_context_version(2);
        assert!(
            session
                .execute(&function, &mut context(wide()))
                .result()
                .is_ok()
        );
        assert_eq!(session.version(), 3);
        session
    };
    const NEEDS_STORED_ITERATOR: [&str; 5] = [
        "iter-map",
        "iter-filter",
        "iter-zip",
        "iter-collect",
        "iter-step",
    ];
    let mut checked = [0, 0];
    for meta in operations() {
        if meta.roles().is_empty() {
            continue;
        }
        let needs_iterator = NEEDS_STORED_ITERATOR.contains(&meta.name());
        let execute = |request: &Request, limits: Limits| {
            if meta.requires_session() {
                let request = request.clone().with_context_version(3);
                session_with_a_name().execute(&request, &mut context(limits))
            } else if needs_iterator {
                let request = request.clone().with_context_version(3);
                session_with_iterators().execute(&request, &mut context(limits))
            } else {
                run(request, limits).0
            }
        };
        // The valid request of the operation that gives the most of its roles.
        let holds = |request: &Request, role: &str| {
            let mut operands = request.operands.iter();
            operands.any(|operand| operand.role == role)
        };
        let (base, limits) = if needs_iterator {
            let req = match meta.name() {
                "iter-zip" => Request::new("iter-zip", "", "it1").with_operand("right", "it2"),
                "iter-map" | "iter-filter" => {
                    Request::new(meta.name(), "", "it1").with_operand("function", "f")
                }
                other => Request::new(other, "", "it1"),
            };
            assert!(execute(&req, Limits::new()).result().is_ok());
            (req, Limits::new())
        } else {
            let (base, limits) = rows
                .iter()
                .filter(|(request, _)| request.operation == meta.name())
                .filter(|(request, limits)| execute(request, *limits).result().is_ok())
                .max_by_key(|(request, _)| {
                    let roles = meta.roles().iter();
                    roles.filter(|role| holds(request, role.name())).count()
                })
                .unwrap();
            (base.clone(), *limits)
        };
        for role in meta.roles() {
            let (name, symbol) = (role.name(), role.start_symbol());
            let (_, _, others) = WITNESSES
                .into_iter()
                .find(|(way, _, _)| *way == symbol)
                .unwrap_or_else(|| panic!("no text for {symbol}"));
            for (way, text, _) in WITNESSES {
                let mut request = base.clone();
                if !holds(&request, name) {
                    request = request.with_operand(name, text);
                }
                let position = request
                    .operands
                    .iter()
                    .position(|operand| operand.role == name)
                    .unwrap();
                request.operands[position].text = text.to_owned();
                let outcome = execute(&request, limits);
                let read = match outcome.result() {
                    Ok(_) => true,
                    Err(error) => {
                        let form = matches!(
                            error.kind(),
                            ErrorKind::Fault(FaultKind::Syntax | FaultKind::InvalidBinding)
                        ) || (symbol == "operation"
                            && error.kind() == ErrorKind::Fault(FaultKind::Unsupported))
                            || (symbol == "scope_input"
                                && meta.requires_session()
                                && matches!(
                                    error.kind(),
                                    ErrorKind::Fault(
                                        FaultKind::UnknownSymbol | FaultKind::Unsupported
                                    )
                                ));
                        let operand = error.frames().first().map(|frame| frame.operand_index());
                        !(form && operand == Some(position as u64 + 1))
                    }
                };
                assert_eq!(
                    read,
                    way == symbol || others.contains(&way),
                    "{} {name}, read as {symbol}: {text}",
                    meta.name()
                );
            }
            checked[usize::from(meta.requires_session())] += 1;
        }
    }
    assert_eq!(checked, [92, 7]);
}

// The command entry adds the entry frame, the operation of the request and
// the index of the operand, to the errors of the entries of the table, of
// the reading of the input and of the operation itself, whose operand is
// the input: `eval` of `1/0` has the frame `(eval, 0)` and keeps the error
// line of release 0.1, and an unknown role the frame `(eval, 1)`. A request
// failure at a charge has the frame of its step: under a cancelled flag, a
// request with a table fails at its first entry with `(eval, 1)`, and its
// fallback line is an `error-at` line with the location 1; without a table
// it fails in the reading of its input, with `(eval, 0)` and an `error`
// line, and so does a charge of the parser beyond `max_work`.
#[test]
fn the_entry_frame_names_the_operation_and_the_operand() {
    let (outcome, _) = run(&Request::new("eval", "x", "1/0"), Limits::new());
    assert_fault(error(&outcome), FaultKind::DivisionByZero, Span::new(0, 3));
    assert_eq!(frames(error(&outcome)), [("eval", 0)]);
    let text = line(&outcome);
    assert_eq!(
        fields(&text)[..10],
        [
            "error",
            "0",
            "0",
            "0",
            "DivisionByZero",
            "0..3",
            "-",
            "-",
            "-",
            "-"
        ]
    );
    assert_eq!(fields(&text).len(), 11);
    for (operation, input, fault) in [
        ("eval", "x", FaultKind::UnknownSymbol),
        ("expand", "x^(-1)", FaultKind::NotPolynomial),
        ("diff", "y", FaultKind::UnknownSymbol),
        ("expand", "1 +", FaultKind::Syntax),
    ] {
        let (outcome, _) = run(&Request::new(operation, "x", input), Limits::new());
        assert_eq!(error(&outcome).kind(), ErrorKind::Fault(fault), "{input}");
        assert_eq!(frames(error(&outcome)), [(operation, 0)], "{input}");
        assert_eq!(fields(&line(&outcome)).len(), 11, "{input}");
    }
    let request = Request::new("eval", "x", "1").with_operand("scope", "x: real");
    let (outcome, _) = run(&request, Limits::new());
    assert_eq!(frames(error(&outcome)), [("eval", 1)]);

    let flag = CancelFlag::new();
    flag.cancel();
    let own = &mut Context::new(Limits::new(), flag.clone());
    let outcome = execute(&request, own);
    assert_eq!(error(&outcome).kind(), ErrorKind::Cancelled);
    assert_eq!(frames(error(&outcome)), [("eval", 1)]);
    let text = assert_fallback_line(&outcome, own, ErrorKind::Cancelled);
    assert_eq!(fields(&text)[0], "error-at");
    assert_eq!(fields(&text)[11], "1");

    let own = &mut Context::new(Limits::new(), flag);
    let outcome = execute(&Request::new("eval", "x", "1"), own);
    assert_eq!(error(&outcome).kind(), ErrorKind::Cancelled);
    assert_eq!(frames(error(&outcome)), [("eval", 0)]);
    let text = assert_fallback_line(&outcome, own, ErrorKind::Cancelled);
    assert_eq!(fields(&text)[..5], ["error", "0", "0", "0", "Cancelled"]);
    assert_eq!(fields(&text).len(), 11);

    let (outcome, mut own) = run(
        &Request::new("eval", "x", "1 + 2"),
        Limits::new().with_max_work(1),
    );
    assert_limit(error(&outcome), LimitField::Work);
    assert_eq!(frames(error(&outcome)), [("eval", 0)]);
    assert_eq!(fields(&line(&outcome)).len(), 11);
    assert_eq!(
        serialize(&outcome, &mut own).unwrap_err().kind(),
        ErrorKind::ResourceLimit
    );
}

// The errors outside the operands have no frame: an unknown operation, a
// variable that is not a symbol name or is reserved, and the request
// failures of the charge of the variable, which comes before the input is
// read. Settings, missing roles and the byte sum of the operands, which no
// request of this release reaches with a frame either, are checked in
// `src/command/tests.rs`.
#[test]
fn errors_outside_the_operands_have_no_frame() {
    let flag = CancelFlag::new();
    flag.cancel();
    for (request, limits, cancel) in [
        (Request::new("solve", "x", "1"), Limits::new(), false),
        (Request::new("expand", "1x", "x"), Limits::new(), false),
        (Request::new("diff", "pi", "x"), Limits::new(), false),
        (
            Request::new("expand", "x", "x"),
            Limits::new().with_max_work(0),
            false,
        ),
        (Request::new("diff", "x", "x"), Limits::new(), true),
    ] {
        let mut c = if cancel {
            Context::new(limits, flag.clone())
        } else {
            context(limits)
        };
        let outcome = execute(&request, &mut c);
        assert!(error(&outcome).frames().is_empty(), "{request:?}");
        assert_eq!(fields(&line(&outcome)).len(), 11, "{request:?}");
    }
}

// Settings other than the default fail with `Unsupported`. The settings of
// this release have no field, so code outside the library can build only the
// default, as the `compile_fail` documentation test of `Settings` shows, and
// the default is accepted for every operation, with any settings version;
// the rejection itself is tested in `src/command/tests.rs` with a settings
// record that has a field.
#[test]
fn the_default_settings_are_the_only_settings_and_are_accepted() {
    assert_eq!(Settings::new(), Settings::default());
    assert_eq!(Request::new("eval", "x", "1").settings, Settings::new());
    let same_but_for_the_version = |given: &Outcome, plain: &Outcome, expect_ok: bool| {
        if expect_ok {
            assert!(given.result().is_ok(), "{}", line(given));
        }
        assert_eq!(given.settings_version(), u64::MAX);
        let (given, plain) = (line(given), line(plain));
        let (mut given, plain) = (fields(&given), fields(&plain));
        assert_eq!(given[3], u64::MAX.to_string());
        given[3] = plain[3];
        assert_eq!(given, plain);
    };
    for (meta, request, limits) in stateless_operations() {
        let expect_ok = !matches!(
            meta.name(),
            "iter-map" | "iter-filter" | "iter-zip" | "iter-collect" | "iter-step"
        );
        let (plain, _) = run(&request, limits);
        for settings in [Settings::new(), Settings::default()] {
            let request = request
                .clone()
                .with_settings(settings)
                .with_settings_version(u64::MAX);
            let (outcome, _) = run(&request, limits);
            same_but_for_the_version(&outcome, &plain, expect_ok);
        }
    }
    let session_with_iterators = || {
        let mut session = Session::new();
        let first = Request::new("iter-list", "", "[1, 2]");
        assert!(
            session
                .define("it1", &first, &mut context(wide()))
                .result()
                .is_ok()
        );
        let second = Request::new("iter-list", "", "[3, 4]").with_context_version(1);
        assert!(
            session
                .define("it2", &second, &mut context(wide()))
                .result()
                .is_ok()
        );
        let function = Request::new("fn", "", "fn f(x) = x").with_context_version(2);
        assert!(
            session
                .execute(&function, &mut context(wide()))
                .result()
                .is_ok()
        );
        assert_eq!(session.version(), 3);
        session
    };
    for request in [
        Request::new("iter-map", "", "it1")
            .with_operand("function", "f")
            .with_context_version(3),
        Request::new("iter-filter", "", "it1")
            .with_operand("function", "f")
            .with_context_version(3),
        Request::new("iter-zip", "", "it1")
            .with_operand("right", "it2")
            .with_context_version(3),
        Request::new("iter-collect", "", "it1").with_context_version(3),
        Request::new("iter-step", "", "it1").with_context_version(3),
    ] {
        let execute = |request: &Request| {
            session_with_iterators().execute(request, &mut context(Limits::new()))
        };
        let plain = execute(&request);
        for settings in [Settings::new(), Settings::default()] {
            let given = request
                .clone()
                .with_settings(settings)
                .with_settings_version(u64::MAX);
            same_but_for_the_version(&execute(&given), &plain, true);
        }
    }
    let of_a_session: Vec<&str> = operations()
        .iter()
        .filter(|meta| meta.requires_session())
        .map(OperationMeta::name)
        .collect();
    assert_eq!(of_a_session.len(), SESSION_OPERATIONS);
    for operation in of_a_session {
        let (request, limits) = representative(operation);
        let request = request.with_context_version(3);
        let execute =
            |request: &Request| session_with_a_name().execute(request, &mut context(limits));
        let given = request.clone().with_settings_version(u64::MAX);
        same_but_for_the_version(&execute(&given), &execute(&request), true);
    }
}

// A session without a binding and without assumptions runs every operation as
// the stateless entry does: the line is the same, and the work is one unit
// more, that of the version check.
#[test]
fn an_empty_session_runs_every_stateless_operation_at_one_unit_more() {
    for (meta, request, limits) in stateless_operations() {
        let (stateless, plain) = run(&request, limits);
        let mut session = Session::new();
        let c = &mut context(limits);
        let outcome = session.execute(&request, c);
        assert_eq!(line(&outcome), line(&stateless), "{}", meta.name());
        assert_eq!(c.work_used(), plain.work_used() + 1, "{}", meta.name());
        assert_eq!((session.version(), session.len()), (0, 0));
    }
}

// The variable of `expand` and `diff` follows the rule of symbol names: a
// malformed name fails with `Syntax` and a reserved name with `Unsupported`,
// without a span, since a span points into the input, and before the input
// is read or anything is charged. `eval` does not read the variable.
#[test]
fn the_variable_of_expand_and_diff_follows_the_rule_of_symbol_names() {
    for operation in ["expand", "diff"] {
        for (variable, fault) in [
            ("", FaultKind::Syntax),
            ("1x", FaultKind::Syntax),
            ("x y", FaultKind::Syntax),
            ("x-1", FaultKind::Syntax),
            ("é", FaultKind::Syntax),
            ("pi", FaultKind::Unsupported),
            ("i", FaultKind::Unsupported),
            ("undefined", FaultKind::Unsupported),
        ] {
            // The input is missing as well; the variable comes first.
            let (outcome, c) = run(&Request::new(operation, variable, ""), Limits::new());
            assert_fault(error(&outcome), fault, None);
            assert_eq!(c.work_used(), 0, "{variable:?}");
        }
    }
    for variable in ["", "1x", "pi"] {
        let (outcome, _) = run(&Request::new("eval", variable, "2"), Limits::new());
        assert!(is(value(&outcome), "2"));
    }
}

// The charge of the variable, one unit and one per byte of the name, is a
// request failure when it does not fit the work, and stays one: a
// `ResourceLimit` naming `max_work`, without a span, with nothing charged.
#[test]
fn the_charge_of_the_variable_fails_as_a_resource_limit() {
    for operation in ["expand", "diff"] {
        let (outcome, c) = run(
            &Request::new(operation, "x", "1"),
            Limits::new().with_max_work(1),
        );
        let e = error(&outcome);
        assert_limit(e, LimitField::Work);
        assert_eq!(e.exceeded().unwrap().amount(), LimitAmount::Required(2));
        assert_eq!(e.span(), None);
        assert_eq!(c.work_used(), 0);
    }
}

// `eval` reads the canonical term of its input: a number is its value, and a
// term that is not a number holds a symbol, which has no value, so it fails
// with `UnknownSymbol`, without a span. `x - x` and `0*x` are the number 0,
// while `x/x` keeps its witness of $x^{-1}$ and a power of a sum is not
// expanded.
#[test]
fn eval_of_a_term_with_a_symbol_is_an_unknown_symbol() {
    for input in [
        "x",
        "x + 1",
        "x/x",
        "0*x^(-1)",
        "2*y",
        "(x+1)^2 - x^2 - 2*x - 1",
    ] {
        let (outcome, _) = run(&Request::new("eval", "x", input), Limits::new());
        assert_fault(error(&outcome), FaultKind::UnknownSymbol, None);
    }
    for input in ["x - x", "0*x", "(x - x)^0"] {
        let (outcome, _) = run(&Request::new("eval", "x", input), Limits::new());
        assert!(
            is(
                value(&outcome),
                if input == "(x - x)^0" { "1" } else { "0" }
            ),
            "{input}"
        );
    }
}

// Names are case-sensitive: `X` is not the variable `x`.
#[test]
fn names_are_case_sensitive() {
    let (outcome, _) = run(&Request::new("expand", "x", "X + 1"), Limits::new());
    assert_fault(error(&outcome), FaultKind::UnknownSymbol, None);
    let (outcome, _) = run(&Request::new("expand", "X", "x"), Limits::new());
    assert_fault(error(&outcome), FaultKind::UnknownSymbol, None);
    let (outcome, _) = run(&Request::new("diff", "X", "X^2"), Limits::new());
    assert!(is(value(&outcome), "2*X"));
}

// One context accumulates the work of every step of a request: the work of
// `expand` is the sum of the work of the ring, the parser, the expansion and
// the conversion back to a term, each run on a context of its own, and
// writing the line on the same context adds the work of the line.
#[test]
fn one_context_accumulates_the_work_of_every_step() {
    let request = Request::new("expand", "x", "(x/2 + 1)^3 - x");
    let (outcome, mut c) = run(&request, Limits::new());
    let mut steps = Vec::new();
    let step = &mut context(Limits::new());
    let ring = PolynomialRing::new(Rationals, "x", step).unwrap();
    steps.push(step.work_used());
    let step = &mut context(Limits::new());
    let term = parse(&request.input, step).unwrap();
    steps.push(step.work_used());
    let step = &mut context(Limits::new());
    let polynomial = ring.expand(&term, step).unwrap();
    steps.push(step.work_used());
    let step = &mut context(Limits::new());
    let back = ring.to_term(&polynomial, step).unwrap();
    steps.push(step.work_used());
    assert!(back.equals(value(&outcome), step).unwrap());
    assert!(steps.iter().all(|work| *work > 0), "{steps:?}");
    assert_eq!(c.work_used(), steps.iter().sum::<u64>());
    let alone = &mut context(Limits::new());
    serialize(&outcome, alone).unwrap();
    let before = c.work_used();
    serialize(&outcome, &mut c).unwrap();
    assert_eq!(c.work_used(), before + alone.work_used());
}

// A sum of 2,000 quotients $x/3$ expands to one monomial.
#[test]
fn a_sum_of_two_thousand_quotients_expands_to_one_monomial() {
    let input = vec!["x/3"; 2_000].join("+");
    let (outcome, _) = run(&Request::new("expand", "x", &input), wide());
    assert!(is(value(&outcome), "2000/3*x"));
    assert_eq!(line(&outcome), "value\t0\t0\t0\t2000/3*x\n");
}

// ---------------------------------------------------------------------------
// Versions

// The outcome echoes the three versions of its request, for a value, a
// fault, a rejected request and a request failure, and its line writes them
// after its first field.
#[test]
fn the_outcome_echoes_the_versions_of_its_request() {
    for (input_version, context_version, settings_version) in
        [(7, 11, 13), (u64::MAX, 0, u64::MAX), (0, u64::MAX, 1)]
    {
        let flag = CancelFlag::new();
        flag.cancel();
        let requests = [
            (
                Request::new("eval", "x", "1/3 + 1/6"),
                Context::new(Limits::new(), CancelFlag::new()),
            ),
            (
                Request::new("eval", "x", "1/0"),
                Context::new(Limits::new(), CancelFlag::new()),
            ),
            (
                Request::new("solve", "x", "1"),
                Context::new(Limits::new(), CancelFlag::new()),
            ),
            (
                Request::new("diff", "x", "x^2"),
                Context::new(Limits::new(), flag),
            ),
        ];
        for (index, (request, mut c)) in requests.into_iter().enumerate() {
            let request = request
                .with_input_version(input_version)
                .with_context_version(context_version)
                .with_settings_version(settings_version);
            let outcome = execute(&request, &mut c);
            assert_eq!(
                (
                    outcome.input_version(),
                    outcome.context_version(),
                    outcome.settings_version()
                ),
                (input_version, context_version, settings_version)
            );
            let text = line(&outcome);
            let versions = [
                input_version.to_string(),
                context_version.to_string(),
                settings_version.to_string(),
            ];
            assert_eq!(fields(&text)[1..4], versions, "{text:?}");
            let kind = match outcome.into_result() {
                Ok(Settled::Value(_)) => "value",
                Err(error) => match error.kind() {
                    ErrorKind::Cancelled => "Cancelled",
                    ErrorKind::Fault(FaultKind::DivisionByZero) => "DivisionByZero",
                    ErrorKind::Fault(FaultKind::Unsupported) => "Unsupported",
                    other => panic!("unexpected kind {other:?}"),
                },
                Ok(other) => panic!("unexpected {other:?}"),
            };
            assert_eq!(
                kind,
                ["value", "DivisionByZero", "Unsupported", "Cancelled"][index]
            );
        }
    }
}

// ---------------------------------------------------------------------------
// The lines

// Error lines carry the kind, the span into the input, the limit with its
// scope, the allowed value and the amount.
#[test]
fn error_lines_carry_the_kind_the_span_and_the_limit() {
    let exponent = Limits::new().with_max_exponent(256);
    let bits = Limits::new().with_max_integer_bits(4096);
    let nodes = Limits::new().with_max_nodes(12);
    for (request, limits, expected) in [
        (
            Request::new("eval", "x", "0*(1/0)"),
            Limits::new(),
            ["DivisionByZero", "3..6", "-", "-", "-", "-"],
        ),
        (
            Request::new("eval", "x", "2^(1/2)"),
            Limits::new(),
            ["NonIntegerExponent", "2..7", "-", "-", "-", "-"],
        ),
        (
            Request::new("eval", "x", "1.2.3"),
            Limits::new(),
            ["Syntax", "3..4", "-", "-", "-", "-"],
        ),
        (
            Request::new("eval", "x", "sin(x)"),
            Limits::new(),
            ["UnknownSymbol", "-", "-", "-", "-", "-"],
        ),
        (
            Request::new("expand", "x", "x^257"),
            exponent,
            [
                "ResourceLimit",
                "2..5",
                "Field(max_exponent)",
                "-",
                "256",
                "Required(257)",
            ],
        ),
        (
            Request::new("eval", "x", "2^4096"),
            bits,
            [
                "ResourceLimit",
                "0..6",
                "Field(max_integer_bits)",
                "-",
                "4096",
                "Required(4097)",
            ],
        ),
        (
            Request::new("expand", "x", "(x+1)^5"),
            nodes,
            [
                "ResourceLimit",
                "-",
                "Field(max_nodes)",
                "Value",
                "12",
                "Required(17)",
            ],
        ),
        (
            Request::new("expand", "x", "x + y"),
            Limits::new(),
            ["UnknownSymbol", "-", "-", "-", "-", "-"],
        ),
        (
            Request::new("expand", "x", "(x^2-1)/(x-1)"),
            Limits::new(),
            ["NotPolynomial", "-", "-", "-", "-", "-"],
        ),
    ] {
        let (outcome, _) = run(&request, limits);
        let text = line(&outcome);
        let found = fields(&text);
        assert_eq!(found.len(), 11, "{text:?}");
        assert_eq!(found[4..10], expected, "{}: {text:?}", request.input);
        let error = error(&outcome);
        assert_eq!(found[10], escaped(error.message()));
    }
}

/// The escaping of the format: a backslash, a tab, a line feed and a
/// carriage return by their letters, every other control character as
/// `\xhh`.
fn escaped(text: &str) -> String {
    let mut escaped = String::new();
    for character in text.chars() {
        match character {
            '\\' => escaped.push_str("\\\\"),
            '\t' => escaped.push_str("\\t"),
            '\n' => escaped.push_str("\\n"),
            '\r' => escaped.push_str("\\r"),
            '\u{0}'..='\u{1f}' | '\u{7f}' => {
                escaped.push_str(&format!("\\x{:02x}", u32::from(character)));
            }
            other => escaped.push(other),
        }
    }
    escaped
}

// A line that does not fit `max_output_bytes` fails with `ResourceLimit`
// naming that field and returns no bytes; the same line fits exactly its own
// length. The output charged never exceeds the limit.
#[test]
fn a_line_over_max_output_bytes_fails_with_a_resource_limit_and_no_output() {
    for request in [
        Request::new("expand", "x", "(x+1)^5"),
        Request::new("eval", "x", "1/0"),
        Request::new("eval", "x", "1").with_operand("scope", "x: real"),
    ] {
        let (outcome, _) = run(&request, Limits::new());
        let full = line(&outcome);
        let length = full.len() as u64;
        let c = &mut context(Limits::new().with_max_output_bytes(length));
        assert_eq!(serialize(&outcome, c).unwrap(), full.as_bytes());
        assert_eq!(c.output_used(), length);
        for allowed in [length - 1, length / 2, 0] {
            let c = &mut context(Limits::new().with_max_output_bytes(allowed));
            let error = serialize(&outcome, c).unwrap_err();
            assert_limit(&error, LimitField::OutputBytes);
            let exceeded = error.exceeded().unwrap();
            assert_eq!(exceeded.scope(), None);
            assert_eq!(exceeded.allowed(), allowed);
            assert!(c.output_used() <= allowed);
            let LimitAmount::Required(needed) = exceeded.amount() else {
                panic!("the output needed is exact: {exceeded:?}");
            };
            assert!(needed > allowed && needed <= length);
        }
        // A line also fails under too little work, and leaves no output.
        let c = &mut context(Limits::new().with_max_work(length / 2));
        assert_limit(&serialize(&outcome, c).unwrap_err(), LimitField::Work);
    }
}

/// The location of an error with cause frames, as an `error-at` line
/// writes it: the operand index of the entry frame, then `>name#index` for
/// each nested frame; `None` for an error without frames or with only the
/// entry frame of the input, which an `error` line writes.
fn location(error: &Error) -> Option<String> {
    let (entry, nested) = error.frames().split_first()?;
    if nested.is_empty() && entry.operand_index() == 0 {
        return None;
    }
    let mut text = entry.operand_index().to_string();
    for frame in nested {
        text.push_str(&format!(">{}#{}", frame.name(), frame.operand_index()));
    }
    Some(text)
}

/// The representative requests of the serialization, with their limits and
/// the start of their lines: three values, two errors of release 0.1 and
/// the unknown role of a request with an operand table.
fn representative_requests() -> [(Request, Limits, &'static str); 6] {
    [
        (
            Request::new("eval", "x", "1/3 + 1/6"),
            Limits::new(),
            "value\t0\t0\t0\t1/2\n",
        ),
        (
            Request::new("expand", "x", "(x+1)^5"),
            Limits::new(),
            "value\t0\t0\t0\t1 + 5*x + 10*x^2 + 10*x^3 + 5*x^4 + x^5\n",
        ),
        (
            Request::new("diff", "x", "(x+1)^5"),
            Limits::new(),
            "value\t0\t0\t0\t5 + 20*x + 30*x^2 + 20*x^3 + 5*x^4\n",
        ),
        (
            Request::new("eval", "x", "0*(1/0)"),
            Limits::new(),
            "error\t0\t0\t0\tDivisionByZero\t3..6\t-\t-\t-\t-\t",
        ),
        (
            Request::new("expand", "x", "x^257"),
            Limits::new().with_max_exponent(256),
            "error\t0\t0\t0\tResourceLimit\t2..5\tField(max_exponent)\t-\t256\tRequired(257)\t",
        ),
        (
            Request::new("eval", "x", "1").with_operand("scope", "x: real"),
            Limits::new(),
            "error-at\t0\t0\t0\tUnsupported\t-\t-\t-\t-\t-\t",
        ),
    ]
}

/// The charge points of writing the line of `outcome`, with that line.
fn line_charge_points(outcome: &Outcome) -> (u64, Vec<u8>) {
    let probe = CountingProbe::never();
    let bytes = serialize(
        outcome,
        &mut observed(Limits::new(), FakeClock::at(0), &probe),
    )
    .unwrap();
    (probe.polls(), bytes)
}

// The lines of the representative requests, at their limits: under
// `max_output_bytes` and `max_work` at exactly what the line needs, it is
// written with the same bytes; one less fails with `ResourceLimit` naming
// that field and gives no bytes; and the retained storage of the context
// stays as it was. The errors of release 0.1 keep their `error` lines, with
// twelve charge points, and the unknown role has an `error-at` line, with
// thirteen.
#[test]
fn representative_lines_pass_at_their_exact_limits_and_fail_one_below() {
    for (request, limits, start) in representative_requests() {
        let (outcome, _) = run(&request, limits);
        let c = &mut context(Limits::new());
        let bytes = serialize(&outcome, c).unwrap();
        let text = String::from_utf8(bytes.clone()).unwrap();
        assert!(text.starts_with(start), "{text:?}");
        assert_shape(&text, &outcome);
        let (work, length) = (c.work_used(), bytes.len() as u64);
        let (points, _) = line_charge_points(&outcome);
        println!(
            "{} {:?}: a line of {length} bytes, {work} work units and {points} charge points",
            request.operation, request.input
        );
        match outcome.result() {
            Ok(_) => assert_eq!(c.output_used(), length),
            Err(error) => {
                let index = if request.operands.is_empty() { 0 } else { 1 };
                assert_eq!(frames(error), [(request.operation.as_str(), index)]);
                assert_eq!(work, length, "an error line charges its bytes");
                let fields = if text.starts_with("error-at") { 12 } else { 11 };
                assert_eq!(points, fields + 1);
            }
        }
        for (field, at, below) in [
            (
                LimitField::OutputBytes,
                Limits::new().with_max_output_bytes(length),
                Limits::new().with_max_output_bytes(length - 1),
            ),
            (
                LimitField::Work,
                Limits::new().with_max_work(work),
                Limits::new().with_max_work(work - 1),
            ),
        ] {
            assert_eq!(serialize(&outcome, &mut context(at)).unwrap(), bytes);
            let c = &mut context(below);
            let retained = c.retained();
            assert_limit(&serialize(&outcome, c).unwrap_err(), field);
            assert_eq!(c.retained(), retained);
            assert!(c.output_used() < length);
        }
    }
}

// The representative requests, cancelled at each charge point of the
// request and of its line: a cancelled request has no line under its own
// context and its fallback line is whole, with the frame of the step that
// charged, and a line cancelled at any of its charge points gives
// `Cancelled` and no bytes and leaves the retained storage as it was. The
// unknown role, cancelled at its entry, has the frame `(eval, 1)`, so its
// fallback line is an `error-at` line.
#[test]
fn representative_lines_cancelled_at_every_charge_point_leave_nothing() {
    for (request, limits, _) in representative_requests() {
        let probe = CountingProbe::never();
        let c = &mut observed(limits, FakeClock::at(0), &probe);
        let outcome = execute(&request, c);
        let request_points = probe.polls();
        for k in 0..request_points {
            let probe = CountingProbe::after(k);
            let own = &mut observed(limits, FakeClock::at(0), &probe);
            let cancelled = execute(&request, own);
            assert_eq!(error(&cancelled).kind(), ErrorKind::Cancelled, "poll {k}");
            let text = assert_fallback_line(&cancelled, own, ErrorKind::Cancelled);
            assert_shape(&text, &cancelled);
            if !request.operands.is_empty() {
                assert_eq!(frames(error(&cancelled)), [("eval", 1)]);
                assert_eq!(fields(&text)[11], "1");
            }
        }
        let (line_points, whole) = line_charge_points(&outcome);
        for k in 0..line_points {
            let probe = CountingProbe::after(k);
            let c = &mut observed(Limits::new(), FakeClock::at(0), &probe);
            let retained = c.retained();
            let error = serialize(&outcome, c).unwrap_err();
            assert_eq!(error.kind(), ErrorKind::Cancelled, "charge point {}", k + 1);
            assert_eq!(probe.polls(), k + 1);
            assert!(c.output_used() < whole.len() as u64);
            assert_eq!(c.retained(), retained);
        }
        println!(
            "{} {:?}: {request_points} charge points of the request, {line_points} of its line",
            request.operation, request.input
        );
    }
}

/// Asserts that `text`, the line of `outcome`, has the documented shape: a
/// value has 5 fields, an error 11 and an error with a location 12, the line
/// ends with its only line feed and holds no other control character than
/// the tabs between its fields, its versions are decimal numbers, the text
/// of a value reads back as its term, and the fields of an error are those
/// of the error, with its location last.
fn assert_shape(text: &str, outcome: &Outcome) {
    let found = fields(text);
    let control = text
        .bytes()
        .filter(|byte| (*byte < 0x20 && *byte != b'\t') || *byte == 0x7f)
        .count();
    assert_eq!(
        control,
        1,
        "only the line feed (len={}, fields={})",
        text.len(),
        found.len()
    );
    for (idx, version) in found[1..4].iter().enumerate() {
        assert!(
            version == &"0" || (!version.starts_with('0') && version.parse::<u64>().is_ok()),
            "invalid version field at index {} (len={})",
            idx + 1,
            version.len()
        );
    }
    match outcome.result() {
        Ok(Settled::Value(Answer::Term(term))) => {
            assert_eq!((found[0], found.len()), ("value", 5), "{text:?}");
            let c = &mut context(wide());
            let read = parse(found[4], c).expect(found[4]);
            assert!(read.equals(term, c).unwrap(), "{text:?}");
        }
        Ok(Settled::Value(Answer::Divrem(_)))
        | Ok(Settled::Value(Answer::Gcdex(_)))
        | Ok(Settled::Value(Answer::Squarefree(_)))
        | Ok(Settled::Value(Answer::Roots(_)))
        | Ok(Settled::Value(Answer::RootCount(_)))
        | Ok(Settled::Value(Answer::Factorization(_)))
        | Ok(Settled::Value(Answer::MultivariateRing(_)))
        | Ok(Settled::Value(Answer::MultivariatePolynomial(_)))
        | Ok(Settled::Value(Answer::MultivariateDivision(_)))
        | Ok(Settled::Value(Answer::MultivariateFactorization(_))) => {
            assert!(
                found[0] == "answer" && found.len() == 8,
                "expected 8-field answer line, got {} fields",
                found.len()
            );
            let expected_kind = match outcome.result() {
                Ok(Settled::Value(Answer::Divrem(_))) => "divrem",
                Ok(Settled::Value(Answer::Gcdex(_))) => "gcdex",
                Ok(Settled::Value(Answer::Squarefree(_))) => "squarefree",
                Ok(Settled::Value(Answer::Roots(_))) => "roots",
                Ok(Settled::Value(Answer::RootCount(_))) => "root-count",
                Ok(Settled::Value(Answer::Factorization(_))) => "factorization",
                Ok(Settled::Value(Answer::MultivariateRing(_))) => "multivariate-ring",
                Ok(Settled::Value(Answer::MultivariatePolynomial(_))) => "multivariate-polynomial",
                Ok(Settled::Value(Answer::MultivariateDivision(_))) => "multivariate-division",
                _ => "multivariate-factorization",
            };
            assert!(found[4] == expected_kind, "unexpected answer kind");
            assert!(
                found[6] == "-" && found[7] == "-",
                "expected `-` condition and assumptions"
            );
            for (idx, field) in found[4..8].iter().enumerate() {
                assert!(
                    field.bytes().all(|byte| (0x20..0x7f).contains(&byte)),
                    "non-printable byte in field {}",
                    idx + 4
                );
            }
        }
        Ok(Settled::Value(Answer::PartialFractions(_)))
        | Ok(Settled::Value(Answer::RationalFunction(_))) => {
            assert!(
                found[0] == "answer" && found.len() == 8,
                "expected 8-field answer line, got {} fields",
                found.len()
            );
            let expected_kind = match outcome.result() {
                Ok(Settled::Value(Answer::PartialFractions(_))) => "partial-fractions",
                _ => "rational-function",
            };
            assert!(found[4] == expected_kind, "unexpected answer kind");
            assert!(found[7] == "-", "expected `-` assumptions");
            for (idx, field) in found[4..8].iter().enumerate() {
                assert!(
                    field.bytes().all(|byte| (0x20..0x7f).contains(&byte)),
                    "non-printable byte in field {}",
                    idx + 4
                );
            }
        }
        Ok(Settled::Value(Answer::FunctionValue(fv))) => {
            assert_eq!((found[0], found.len()), ("answer", 8), "{text:?}");
            assert_eq!(found[4], "function-value", "{text:?}");
            assert_eq!(found[7] == "-", fv.assumptions().is_empty(), "{text:?}");
            for field in &found[4..8] {
                assert!(
                    field.bytes().all(|byte| (0x20..0x7f).contains(&byte)),
                    "{field:?}"
                );
            }
        }
        Ok(Settled::Value(Answer::Query(q))) => {
            assert!(
                found[0] == "answer" && found.len() == 8,
                "expected 8-field query answer line, got {} fields",
                found.len()
            );
            assert!(found[4] == "query", "unexpected answer kind");
            assert!(
                (found[6] == "-") == q.condition().is_none(),
                "condition column presence mismatch"
            );
            assert!(
                (found[7] == "-") == q.scope().is_empty(),
                "scope column presence mismatch"
            );
            for (idx, field) in found[4..8].iter().enumerate() {
                assert!(
                    field.bytes().all(|byte| (0x20..0x7f).contains(&byte)),
                    "non-printable byte in query field {}",
                    idx + 4
                );
            }
        }
        Ok(Settled::Value(Answer::Series(se))) => {
            assert!(
                found[0] == "answer" && found.len() == 8,
                "expected 8-field series answer line, got {} fields",
                found.len()
            );
            assert!(found[4] == "series", "unexpected answer kind");
            assert!(
                (found[7] == "-") == se.assumptions().is_empty(),
                "scope column presence mismatch"
            );
            for (idx, field) in found[4..8].iter().enumerate() {
                assert!(
                    field.bytes().all(|byte| (0x20..0x7f).contains(&byte)),
                    "non-printable byte in series field {}",
                    idx + 4
                );
            }
        }
        Ok(Settled::State(state)) => {
            assert!(
                found[0] == "state" && found.len() == 5,
                "expected 5-field state line for {state:?}, got {} fields",
                found.len()
            );
        }
        Ok(Settled::Value(_)) => panic!("unhandled Answer variant in assert_shape"),
        Ok(_) => panic!("unhandled Settled variant in assert_shape"),
        Err(error) => {
            match location(error) {
                None => assert_eq!((found[0], found.len()), ("error", 11), "{text:?}"),
                Some(location) => {
                    assert_eq!((found[0], found.len()), ("error-at", 12), "{text:?}");
                    assert_eq!(found[11], location, "{text:?}");
                }
            }
            let span = match error.span() {
                Some(span) => format!("{}..{}", span.start(), span.end()),
                None => "-".to_owned(),
            };
            assert_eq!(found[5], span);
            match error.exceeded() {
                Some(exceeded) => {
                    let id = match exceeded.id() {
                        LimitId::Field(field) => format!("Field({})", field.name()),
                        other => panic!("no request parameter in this release: {other:?}"),
                    };
                    let scope = match exceeded.scope() {
                        Some(LimitScope::Value) => "Value",
                        Some(LimitScope::Frame) => "Frame",
                        Some(LimitScope::Temporary) => "Temporary",
                        None => "-",
                        Some(other) => panic!("unexpected scope {other:?}"),
                    };
                    let amount = match exceeded.amount() {
                        LimitAmount::Used(n) => format!("Used({n})"),
                        LimitAmount::Required(n) => format!("Required({n})"),
                        LimitAmount::Bound(n) => format!("Bound({n})"),
                        other => panic!("unexpected amount {other:?}"),
                    };
                    let allowed = exceeded.allowed().to_string();
                    assert_eq!(found[4], "ResourceLimit");
                    assert_eq!(
                        found[6..10],
                        [id.as_str(), scope, allowed.as_str(), amount.as_str()]
                    );
                }
                None => assert_eq!(found[6..10], ["-", "-", "-", "-"], "{text:?}"),
            }
            assert_eq!(found[10], escaped(error.message()));
        }
    }
}

// ---------------------------------------------------------------------------
// Determinism of lines: a property test

/// SplitMix64, a fixed-seed generator written here; the tests use no
/// external generator.
struct SplitMix64(u64);

impl SplitMix64 {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn below(&mut self, bound: u64) -> u64 {
        self.next() % bound
    }

    fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        items[self.below(items.len() as u64) as usize]
    }
}

/// The cases of the property.
const CASES: u64 = 1_000;

const DETERMINISM_SEED: u64 = 0x5EED_0000_0000_0201;

/// The operations of the property that swaps two operands of the input: three
/// that read a polynomial and require no role. They are a sample, not the
/// dispatch table; another list would change the cases of the seed.
const POLYNOMIAL_OPERATIONS: [&str; 3] = ["eval", "expand", "diff"];

/// A random expression of the grammar, with symbols, numbers, every
/// operator and parentheses, and now and then a fault: a division by zero,
/// an exponent that is not an integer or a stray character.
fn expression(random: &mut SplitMix64, depth: u32) -> String {
    if depth == 0 || random.below(4) == 0 {
        return random
            .pick(&[
                "x", "t", "y", "X", "1", "2", "3", "1/2", "0.5", "12", "0", "x_1",
            ])
            .to_owned();
    }
    let left = expression(random, depth - 1);
    match random.below(9) {
        0 => format!("-{left}"),
        1 => format!("({left})"),
        2 => format!("{left}^{}", random.pick(&["2", "3", "0", "(-1)", "5"])),
        3 => format!("{left}^{}", random.pick(&["x", "(1/2)", "300"])),
        4 => format!("{left}/{}", random.pick(&["0", "2", "(x-x)", "x"])),
        5 => format!("{left} {}", random.pick(&["2", "$", "y"])),
        _ => {
            let operator = random.pick(&[" + ", "-", "*", " - ", "+"]);
            format!("{left}{operator}{}", expression(random, depth - 1))
        }
    }
}

/// A random operand of a sum or a product whose order the property swaps:
/// numbers, mostly, the variable `x`, and their sums, products, differences
/// and small powers, in parentheses, so that every operation reads it.
fn operand(random: &mut SplitMix64, depth: u32) -> String {
    if depth == 0 || random.below(3) == 0 {
        return random
            .pick(&["x", "1", "2", "3", "1/2", "-4", "0", "x", "7/3"])
            .to_owned();
    }
    let left = operand(random, depth - 1);
    let right = operand(random, depth - 1);
    match random.below(4) {
        0 => format!("({left})^{}", random.pick(&["0", "2", "3"])),
        1 => format!("({left}) - ({right})"),
        2 => format!("({left})*({right})"),
        _ => format!("({left}) + ({right})"),
    }
}

/// A request of the property: an operation, mostly of the table, a variable,
/// mostly valid, an input and random versions.
fn random_request(random: &mut SplitMix64) -> Request {
    let operation = random.pick(&["eval", "expand", "diff", "eval", "expand", "diff", "solve"]);
    let variable = random.pick(&["x", "x", "t", "X", "", "pi"]);
    let input = match random.below(20) {
        0 => String::new(),
        1 => "  ".to_owned(),
        _ => expression(random, 4),
    };
    let version = |random: &mut SplitMix64| match random.below(3) {
        0 => 0,
        1 => random.below(1_000),
        _ => random.next(),
    };
    Request::new(operation, variable, &input)
        .with_input_version(version(random))
        .with_context_version(version(random))
        .with_settings_version(version(random))
}

/// `request`, now and then with an entry of the operand table, drawn from
/// `random`.
fn with_random_operand(request: Request, random: &mut SplitMix64) -> Request {
    if random.below(8) == 0 {
        let role = random.pick(&["scope", "order", "variables", "", "Input"]);
        request.with_operand(role, &expression(random, 2))
    } else {
        request
    }
}

/// Whether `outcome` ended with a `ResourceLimit` on `max_work`, the one
/// error that the order of the operands of a sum or a product may change.
fn exhausts_work(outcome: &Outcome) -> bool {
    matches!(
        outcome.result(),
        Err(error) if error
            .exceeded()
            .is_some_and(|exceeded| *exceeded.id() == LimitId::Field(LimitField::Work))
    )
}

/// The limits of a case: the defaults, or the defaults with one small field.
fn random_limits(random: &mut SplitMix64) -> Limits {
    match random.below(8) {
        0 => Limits::new().with_max_work(random.below(400)),
        1 => Limits::new().with_max_nodes(random.below(30)),
        2 => Limits::new().with_max_storage_bytes(random.below(200)),
        3 => Limits::new().with_max_exponent(random.below(6)),
        4 => Limits::new().with_max_integer_bits(random.below(12)),
        5 => Limits::new().with_max_depth(random.below(6)),
        _ => Limits::new(),
    }
}

// The same outcome is written as the same bytes: written twice, written
// from a clone, which shares its nodes, and written from the outcome of the
// same request run again in a fresh context, which builds its own nodes;
// under contexts with and without a deadline, on clocks at different
// readings. Each writing charges exactly its bytes as output and the same
// work, and every line has the documented shape. A sum or a product built in
// the other order of its operands is the same canonical term, so its value
// has the same line and its error the same kind, and the same line when
// neither order gives the error a span; only the work may depend on the
// order, so one order alone may exhaust `max_work`. 1,000 cases from a fixed
// seed; every kind of line, an `error-at` line of a request with an operand
// table included, and the main kinds of error occur.
#[test]
fn the_same_outcome_is_written_as_the_same_bytes() {
    let mut random = SplitMix64(DETERMINISM_SEED);
    // A second stream from the same seed draws the operand tables and the
    // swapped operands, so the requests of the first stream stay as they
    // are.
    let mut extra = SplitMix64(DETERMINISM_SEED.rotate_left(32));
    let mut kinds = std::collections::BTreeSet::new();
    let mut reordered = 0;
    let mut unplaced = 0;
    for index in 0..CASES {
        let request = with_random_operand(random_request(&mut random), &mut extra);
        let limits = random_limits(&mut random);
        let (first, first_context) = run(&request, limits);
        let (again, again_context) = run(&request, limits);
        assert_eq!(
            first_context.work_used(),
            again_context.work_used(),
            "case {index}: {request:?}"
        );
        let clone = first.clone();
        let mut lines = Vec::new();
        let mut works = Vec::new();
        for (outcome, clock) in [
            (&first, None),
            (&first, Some(0)),
            (&clone, Some(1_000_000_000)),
            (&again, None),
        ] {
            let probe = CountingProbe::never();
            let c = &mut match clock {
                None => observed(wide(), FakeClock::at(0), &probe),
                Some(now) => observed(wide(), FakeClock::at(now), &probe).with_deadline(u64::MAX),
            };
            let bytes = serialize(outcome, c).unwrap();
            assert_eq!(c.output_used(), bytes.len() as u64);
            works.push(c.work_used());
            lines.push(bytes);
        }
        assert!(
            lines.windows(2).all(|pair| pair[0] == pair[1]),
            "case {index}: {request:?}"
        );
        assert!(works.windows(2).all(|pair| pair[0] == pair[1]));
        let text = String::from_utf8(lines.swap_remove(0)).unwrap();
        assert_shape(&text, &first);
        let found = fields(&text);
        kinds.insert(if found[0] == "error" {
            found[4].to_owned()
        } else {
            found[0].to_owned()
        });
        let (a, b) = (operand(&mut extra, 3), operand(&mut extra, 3));
        let operator = extra.pick(&[" + ", "*"]);
        let operation = extra.pick(&POLYNOMIAL_OPERATIONS);
        let (one, _) = run(
            &Request::new(operation, "x", &format!("({a}){operator}({b})")),
            Limits::new(),
        );
        let (other, _) = run(
            &Request::new(operation, "x", &format!("({b}){operator}({a})")),
            Limits::new(),
        );
        let pair = format!("case {index}: {operation} of ({a}){operator}({b})");
        let work = exhausts_work(&one) || exhausts_work(&other);
        match (one.result(), other.result()) {
            (Ok(_), Ok(_)) => {
                assert_eq!(line(&one), line(&other), "{pair}");
                reordered += 1;
            }
            (Err(first), Err(second)) => {
                assert!(work || first.kind() == second.kind(), "{pair}");
                if !work && first.span().is_none() && second.span().is_none() {
                    assert_eq!(line(&one), line(&other), "{pair}");
                    unplaced += 1;
                }
            }
            _ => assert!(work, "{pair}: a value in one order only"),
        }
    }
    assert!(reordered >= 200, "{reordered} values in both orders");
    assert!(
        unplaced >= 100,
        "{unplaced} errors without a span in both orders"
    );
    for kind in [
        "value",
        "error-at",
        "Syntax",
        "Unsupported",
        "UnknownSymbol",
        "NotPolynomial",
        "DivisionByZero",
        "NonIntegerExponent",
        "ResourceLimit",
    ] {
        assert!(kinds.contains(kind), "no {kind} among {kinds:?}");
    }
}

// ---------------------------------------------------------------------------
// The deadline and cancellation

// Cancellation is observed at the next charge point: when the probe reports
// cancellation from its poll k + 1 on, the request ends with `Cancelled` at
// that very poll, for every k before the end of the request, and the outcome
// still echoes the versions; writing a line ends in the same way and returns
// no bytes.
#[test]
fn cancellation_is_observed_at_the_next_charge_point() {
    let request = Request::new("diff", "x", "(x+1)^3 - x").with_input_version(9);
    let probe = CountingProbe::never();
    let c = &mut observed(Limits::new(), FakeClock::at(0), &probe);
    let outcome = execute(&request, c);
    value(&outcome);
    let polls = probe.polls();
    assert!(polls > 10, "{polls}");
    for k in 0..polls {
        let probe = CountingProbe::after(k);
        let c = &mut observed(Limits::new(), FakeClock::at(0), &probe);
        let cancelled = execute(&request, c);
        assert_eq!(error(&cancelled).kind(), ErrorKind::Cancelled, "poll {k}");
        assert_eq!(probe.polls(), k + 1, "observed at the next charge point");
        assert_eq!(cancelled.input_version(), 9);
    }
    let probe = CountingProbe::never();
    let c = &mut observed(Limits::new(), FakeClock::at(0), &probe);
    let bytes = serialize(&outcome, c).unwrap();
    let polls = probe.polls();
    assert!(polls >= 6, "a poll at every field: {polls}");
    // An error line has eleven fields and a line feed, each its own charge
    // point, and a cancellation at each of these charge points leaves no
    // bytes.
    let (failed, _) = run(&Request::new("eval", "x", "1/0"), Limits::new());
    let counted = CountingProbe::never();
    let plain = serialize(
        &failed,
        &mut observed(Limits::new(), FakeClock::at(0), &counted),
    )
    .unwrap();
    assert_eq!(
        counted.polls(),
        12,
        "a poll at every field and the line feed"
    );
    for k in 0..12 {
        let probe = CountingProbe::after(k);
        let c = &mut observed(Limits::new(), FakeClock::at(0), &probe);
        let error = serialize(&failed, c).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Cancelled, "poll {k}");
        assert_eq!(probe.polls(), k + 1);
        assert!(c.output_used() < plain.len() as u64);
    }
    // An `error-at` line has twelve fields and a line feed, and a
    // cancellation at each of these charge points leaves no bytes.
    let (located, _) = run(
        &Request::new("eval", "x", "1").with_operand("scope", "x: real"),
        Limits::new(),
    );
    let counted = CountingProbe::never();
    let whole = serialize(
        &located,
        &mut observed(Limits::new(), FakeClock::at(0), &counted),
    )
    .unwrap();
    assert_eq!(counted.polls(), 13);
    for k in 0..13 {
        let probe = CountingProbe::after(k);
        let c = &mut observed(Limits::new(), FakeClock::at(0), &probe);
        let error = serialize(&located, c).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Cancelled, "poll {k}");
        assert_eq!(probe.polls(), k + 1);
        assert!(c.output_used() < whole.len() as u64);
    }
    for k in 0..polls {
        let probe = CountingProbe::after(k);
        let c = &mut observed(Limits::new(), FakeClock::at(0), &probe);
        let error = serialize(&outcome, c).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Cancelled, "poll {k}");
        assert_eq!(probe.polls(), k + 1);
        assert!(c.output_used() < bytes.len() as u64);
    }
}

/// The line that a host publishes for `outcome` by the fallback step of the
/// contract, and the errors of its request. The line is written under `own`,
/// the context of the request; when that fails and the outcome is an error,
/// of any kind, it is written again under a fresh context, with a fresh flag
/// and no deadline. A value or a state is never written again. The errors are
/// the error of the outcome and the error of `serialize` under `own`.
fn publish(outcome: &Outcome, own: &mut Context) -> (Option<Vec<u8>>, Vec<ErrorKind>) {
    let mut errors = Vec::new();
    if let Err(e) = outcome.result() {
        errors.push(e.kind());
    }
    let line = match serialize(outcome, own) {
        Ok(bytes) => Some(bytes),
        Err(e) => {
            errors.push(e.kind());
            match outcome.result() {
                Err(_) => {
                    let fresh = &mut Context::new(Limits::new(), CancelFlag::new());
                    Some(serialize(outcome, fresh).expect("an error line fits a fresh context"))
                }
                Ok(_) => None,
            }
        }
    };
    (line, errors)
}

/// Asserts that `outcome` has no line under `own`, the context of its
/// request, failing there with `kind`, and that the host publishes its line
/// under a fresh context: the bytes of its line under wide limits.
fn assert_fallback_line(outcome: &Outcome, own: &mut Context, kind: ErrorKind) -> String {
    let full = line(outcome);
    let output = own.output_used();
    let (published, errors) = publish(outcome, own);
    assert!(own.output_used() < output + full.len() as u64);
    assert_eq!(errors, [error(outcome).kind(), kind], "{full:?}");
    assert_eq!(published.unwrap(), full.as_bytes());
    full
}

// The outcome of a request that ended with `Cancelled` or `DeadlineExceeded`
// never has a line under the request's own context: `serialize` polls the
// same probe, which keeps reporting the cancellation, and observes the same
// expiry, which is final, so it fails with the same error. The host publishes
// the line that it writes under a fresh context, with a fresh flag and no
// deadline.
#[test]
fn cancelled_and_expired_outcomes_have_no_line_under_their_own_context() {
    let flag = CancelFlag::new();
    flag.cancel();
    let c = &mut Context::new(Limits::new(), flag);
    let outcome = execute(&Request::new("eval", "x", "1"), c);
    assert_eq!(error(&outcome).kind(), ErrorKind::Cancelled);
    let text = assert_fallback_line(&outcome, c, ErrorKind::Cancelled);
    assert_eq!(fields(&text)[4], "Cancelled");
    assert_eq!(c.output_used(), 0);

    let probe = CountingProbe::never();
    let clock = FakeClock::at(0);
    let c = &mut observed(Limits::new(), clock.clone(), &probe).with_deadline(10);
    clock.set(10);
    let outcome = execute(
        &Request::new("expand", "x", "(x+1)^5").with_input_version(4),
        c,
    );
    assert_eq!(error(&outcome).kind(), ErrorKind::DeadlineExceeded);
    let text = assert_fallback_line(&outcome, c, ErrorKind::DeadlineExceeded);
    assert_eq!(
        fields(&text)[..5],
        ["error", "4", "0", "0", "DeadlineExceeded"]
    );
    assert_eq!(c.output_used(), 0);
}

// One case in which another outcome has no line under the request's own
// context: the work or the output that the request has left is less than its
// line needs.
// The outcomes of `expand` of `(x+1)^5` that exhaust `max_work` below 400
// have too little work left; so has the fault of `eval` of `0*(1/0)` under
// `max_work = 24`, which charged all 24 units before its division by zero.
// The host publishes the line of each under a fresh context.
#[test]
fn an_outcome_has_no_line_under_its_own_context_when_too_little_is_left() {
    let mut exhausted = 0;
    for max_work in 1..400 {
        let (outcome, mut c) = run(
            &Request::new("expand", "x", "(x+1)^5"),
            Limits::new().with_max_work(max_work),
        );
        let Err(e) = outcome.result() else {
            continue;
        };
        assert_limit(e, LimitField::Work);
        assert_limit(&serialize(&outcome, &mut c).unwrap_err(), LimitField::Work);
        let (outcome, mut c) = run(
            &Request::new("expand", "x", "(x+1)^5"),
            Limits::new().with_max_work(max_work),
        );
        let text = assert_fallback_line(&outcome, &mut c, ErrorKind::ResourceLimit);
        assert_eq!(fields(&text)[6], "Field(max_work)");
        exhausted += 1;
    }
    assert!(exhausted > 100, "{exhausted}");

    let (outcome, mut c) = run(
        &Request::new("eval", "x", "0*(1/0)"),
        Limits::new().with_max_work(24),
    );
    assert_fault(error(&outcome), FaultKind::DivisionByZero, Span::new(3, 6));
    assert_eq!(c.work_used(), 24);
    let (outcome_again, mut again) = run(
        &Request::new("eval", "x", "0*(1/0)"),
        Limits::new().with_max_work(24),
    );
    assert_limit(
        &serialize(&outcome_again, &mut again).unwrap_err(),
        LimitField::Work,
    );
    let text = assert_fallback_line(&outcome, &mut c, ErrorKind::ResourceLimit);
    assert_eq!(fields(&text)[4..6], ["DivisionByZero", "3..6"]);

    // A line over the output left fails as well, and falls back.
    let (outcome, _) = run(&Request::new("eval", "x", "1/0"), Limits::new());
    let c = &mut context(Limits::new().with_max_output_bytes(10));
    assert_fallback_line(&outcome, c, ErrorKind::ResourceLimit);
}

// A failed charge does not change the work charged so far, so an outcome of
// `ResourceLimit` on `max_work` has its line under its own context when the
// work left is enough: `diff` in a variable of 300 letters `a` needs 301
// units for the variable, fails under `max_work = 200` with nothing charged,
// and its line of 98 bytes is written under the context of the request.
#[test]
fn an_exhausted_max_work_has_its_line_when_the_work_left_is_enough() {
    let variable = "a".repeat(300);
    let (outcome, mut c) = run(
        &Request::new("diff", &variable, "x"),
        Limits::new().with_max_work(200),
    );
    let e = error(&outcome);
    assert_limit(e, LimitField::Work);
    let exceeded = e.exceeded().unwrap();
    assert_eq!(
        (exceeded.allowed(), exceeded.amount()),
        (200, LimitAmount::Required(301))
    );
    assert_eq!(c.work_used(), 0);
    let full = line(&outcome);
    assert_eq!(full.len(), 98);
    assert_eq!(
        fields(&full)[..10].join("\t"),
        "error\t0\t0\t0\tResourceLimit\t-\tField(max_work)\t-\t200\tRequired(301)"
    );
    let (published, errors) = publish(&outcome, &mut c);
    assert_eq!(published.unwrap(), full.as_bytes());
    assert_eq!(errors, [ErrorKind::ResourceLimit]);
    assert_eq!((c.work_used(), c.output_used()), (98, 98));
}

// The fallback step rewrites only errors: a value whose line does not fit
// the output or the integer bits of its request has no line, since its line
// under another context would escape those limits, and the failure of its
// line is an error of the request.
#[test]
fn a_value_is_never_written_again_under_another_context() {
    let (outcome, _) = run(&Request::new("eval", "x", "2^100"), Limits::new());
    for limits in [
        Limits::new().with_max_output_bytes(12),
        Limits::new().with_max_integer_bits(64),
    ] {
        let c = &mut context(limits);
        let (published, errors) = publish(&outcome, c);
        assert_eq!(published, None);
        assert_eq!(errors, [ErrorKind::ResourceLimit]);
    }
}

/// The terminal states of a job of krepi.
#[derive(Debug, PartialEq, Eq)]
enum JobState {
    Completed,
    Failed,
    Cancelled,
    ResourceExhausted,
}

/// A host that runs `requests` as one job, by the rule of the contract for a
/// job of several requests: one `clock` shared by the contexts of all its
/// requests with the deadline `deadline` of the job, cancellation and the
/// deadline checked between two requests, the line of every request that ran
/// published with the fallback step, and one terminal state. `flag` is the
/// cancel request of the job; when `poll` is false the contexts of the
/// requests poll a probe that never reports it, as a worker that does not
/// poll the job service during a request.
fn host_job<C: Clock + Clone + 'static>(
    requests: &[(Request, Limits)],
    clock: &C,
    deadline: u64,
    flag: &CancelFlag,
    poll: bool,
) -> (Vec<Vec<u8>>, JobState) {
    let mut lines = Vec::new();
    let mut failed = false;
    for (request, limits) in requests {
        if flag.is_cancelled() {
            return (lines, JobState::Cancelled);
        }
        if clock.clone().now() >= deadline {
            return (lines, JobState::ResourceExhausted);
        }
        let probe: Box<dyn CancelProbe> = if poll {
            Box::new(flag.clone())
        } else {
            Box::new(CountingProbe::never())
        };
        let mut c = Context::with_observers(*limits, Box::new(clock.clone()), probe)
            .with_deadline(deadline);
        let outcome = execute(request, &mut c);
        let (line, errors) = publish(&outcome, &mut c);
        lines.extend(line);
        let cancelled = errors.contains(&ErrorKind::Cancelled);
        if cancelled || errors.contains(&ErrorKind::DeadlineExceeded) {
            let state = if cancelled || flag.is_cancelled() {
                JobState::Cancelled
            } else {
                JobState::ResourceExhausted
            };
            return (lines, state);
        }
        failed |= !errors.is_empty();
    }
    let state = if failed {
        JobState::Failed
    } else {
        JobState::Completed
    };
    (lines, state)
}

/// A ticking clock that cancels `flag` from its reading `at` on, as a cancel
/// request that arrives during a request.
#[derive(Clone)]
struct CancellingClock {
    ticking: TickingClock,
    flag: CancelFlag,
    at: u64,
}

impl Clock for CancellingClock {
    fn now(&mut self) -> u64 {
        let now = self.ticking.now();
        if now >= self.at {
            self.flag.cancel();
        }
        now
    }

    fn fork(&self) -> Box<dyn Clock> {
        Box::new(self.clone())
    }
}

/// The kinds of the lines `lines`: the first field of a value line, the kind
/// of an error line.
fn kinds(lines: &[Vec<u8>]) -> Vec<String> {
    lines
        .iter()
        .map(|bytes| {
            let text = std::str::from_utf8(bytes).unwrap();
            let found = fields(text);
            if found[0] == "error" {
                found[4]
            } else {
                found[0]
            }
            .to_owned()
        })
        .collect()
}

// A job of several requests publishes the line of every request that ran,
// fallback lines included, and ends in one terminal state. A fault and a
// `ResourceLimit` fail the job without stopping it; cancellation and a passed
// deadline stop it, seen between two requests or reported by a request, and
// the stop decides the terminal state over every earlier fault; a job whose
// cancellation was requested ends cancelled even when a request reported
// `DeadlineExceeded`.
#[test]
fn a_job_of_several_requests_ends_by_the_stop_rule() {
    let eval = |input: &str| (Request::new("eval", "x", input), Limits::new());
    let far = u64::MAX;

    // Values only: completed.
    let flag = CancelFlag::new();
    let (lines, state) = host_job(&[eval("1"), eval("2")], &FakeClock::at(0), far, &flag, true);
    assert_eq!(
        (kinds(&lines), state),
        (vec!["value".into(), "value".into()], JobState::Completed)
    );

    // Faults and request limits, the counterexamples of the fallback step
    // among them, fail the job, and every request runs and has its line.
    let requests = [
        eval("1/0"),
        (
            Request::new("diff", &"a".repeat(300), "x"),
            Limits::new().with_max_work(200),
        ),
        (
            Request::new("eval", "x", "0*(1/0)"),
            Limits::new().with_max_work(24),
        ),
        (
            Request::new("expand", "x", "(x+1)^5"),
            Limits::new().with_max_work(100),
        ),
        eval("1/2"),
    ];
    let (lines, state) = host_job(&requests, &FakeClock::at(0), far, &flag, true);
    assert_eq!(state, JobState::Failed);
    assert_eq!(
        kinds(&lines),
        [
            "DivisionByZero",
            "ResourceLimit",
            "DivisionByZero",
            "ResourceLimit",
            "value"
        ]
    );

    // Cancelled before the job starts: no request runs.
    let cancelled = CancelFlag::new();
    cancelled.cancel();
    let (lines, state) = host_job(&requests, &FakeClock::at(0), far, &cancelled, true);
    assert_eq!((lines.len(), state), (0, JobState::Cancelled));

    // The deadline of the job passes between the first request and the
    // second: the clock reads the deadline at the check before the second.
    let one = TickingClock::default();
    host_job(&[eval("1/3")], &one, far, &flag, true);
    let deadline = one.reads.load(Ordering::SeqCst) + 1;
    let (lines, state) = host_job(
        &[eval("1/3"), eval("1/0")],
        &TickingClock::default(),
        deadline,
        &flag,
        true,
    );
    assert_eq!(
        (kinds(&lines), state),
        (vec!["value".into()], JobState::ResourceExhausted)
    );

    // The deadline passes in the middle of the second request: the job stops
    // there, after the fault of the first, with the fallback line of the
    // second, and the third does not run.
    let one = TickingClock::default();
    host_job(&[eval("1/0")], &one, far, &flag, true);
    let deadline = one.reads.load(Ordering::SeqCst) + 21;
    let requests = [
        eval("1/0"),
        (Request::new("expand", "x", "(x+1)^60"), Limits::new()),
        eval("1"),
    ];
    let (lines, state) = host_job(&requests, &TickingClock::default(), deadline, &flag, true);
    assert_eq!(state, JobState::ResourceExhausted);
    assert_eq!(kinds(&lines), ["DivisionByZero", "DeadlineExceeded"]);

    // The same, with a cancel request that arrives during the second request
    // and that its context does not poll: the job ends cancelled.
    let late = CancelFlag::new();
    let clock = CancellingClock {
        ticking: TickingClock::default(),
        flag: late.clone(),
        at: deadline - 10,
    };
    let (lines, state) = host_job(&requests, &clock, deadline, &late, false);
    assert_eq!(state, JobState::Cancelled);
    assert_eq!(kinds(&lines), ["DivisionByZero", "DeadlineExceeded"]);

    // A cancellation that the context of the second request polls ends it
    // with `Cancelled`, and the job is cancelled.
    let late = CancelFlag::new();
    let clock = CancellingClock {
        ticking: TickingClock::default(),
        flag: late.clone(),
        at: deadline - 10,
    };
    let (lines, state) = host_job(&requests, &clock, far, &late, true);
    assert_eq!(state, JobState::Cancelled);
    assert_eq!(kinds(&lines), ["DivisionByZero", "Cancelled"]);

    // A cancel request that arrives during the first request, which its
    // context does not poll, is seen between the first request and the
    // second: the job stops cancelled, over the fault of the first, with the
    // line of the first only.
    let between = CancelFlag::new();
    let clock = CancellingClock {
        ticking: TickingClock::default(),
        flag: between.clone(),
        at: 2,
    };
    let (lines, state) = host_job(
        &[eval("1/0"), eval("1"), eval("2")],
        &clock,
        far,
        &between,
        false,
    );
    assert_eq!(
        (kinds(&lines), state),
        (vec!["DivisionByZero".into()], JobState::Cancelled)
    );
}

// A request that fails before its first charge point reports its own error
// also when its job has been cancelled or its deadline has passed, but the
// line of that error fails there. So the job publishes the fallback line of the
// error, stops with the terminal state of the stop and runs no later request.
#[test]
fn a_job_stops_after_a_request_that_failed_before_its_first_charge() {
    let own_errors = [
        (
            Request::new("solve", "x", "1"),
            Limits::new(),
            "Unsupported",
        ),
        (Request::new("diff", "1x", "x"), Limits::new(), "Syntax"),
        (
            Request::new("expand", "pi", "x"),
            Limits::new(),
            "Unsupported",
        ),
        (
            Request::new("eval", "x", "12345"),
            Limits::new().with_max_input_bytes(4),
            "ResourceLimit",
        ),
        (
            Request::new("eval", "x", "1"),
            Limits::new().with_max_depth(0),
            "ResourceLimit",
        ),
        (Request::new("eval", "x", "@"), Limits::new(), "Syntax"),
    ];
    let one = || (Request::new("eval", "x", "1"), Limits::new());
    // A cancel request that arrives at the reading `at` of the clock.
    let cancelling = |at: u64| {
        let flag = CancelFlag::new();
        let clock = CancellingClock {
            ticking: TickingClock::default(),
            flag: flag.clone(),
            at,
        };
        (flag, clock)
    };
    for (request, limits, kind) in own_errors {
        let job = [(request, limits), one()];
        // The check before the request reads the clock once, and the cancel
        // request arrives there.
        let (flag, clock) = cancelling(1);
        let (lines, state) = host_job(&job, &clock, u64::MAX, &flag, true);
        assert_eq!(
            (kinds(&lines), state),
            (vec![kind.into()], JobState::Cancelled)
        );

        // The deadline passes between that check and the line.
        let flag = CancelFlag::new();
        let (lines, state) = host_job(&job, &TickingClock::default(), 2, &flag, true);
        assert_eq!(
            (kinds(&lines), state),
            (vec![kind.into()], JobState::ResourceExhausted)
        );

        // Both: the job ends cancelled, though its contexts do not poll the
        // flag.
        let (flag, clock) = cancelling(1);
        let (lines, state) = host_job(&job, &clock, 2, &flag, false);
        assert_eq!(
            (kinds(&lines), state),
            (vec![kind.into()], JobState::Cancelled)
        );
    }

    // The stop decides over the fault of an earlier request.
    let ticking = TickingClock::default();
    let failing = (Request::new("eval", "x", "1/0"), Limits::new());
    host_job(
        std::slice::from_ref(&failing),
        &ticking,
        u64::MAX,
        &CancelFlag::new(),
        true,
    );
    let (flag, clock) = cancelling(ticking.reads.load(Ordering::SeqCst) + 1);
    let job = [
        failing,
        (Request::new("eval", "x", "@"), Limits::new()),
        one(),
    ];
    let (lines, state) = host_job(&job, &clock, u64::MAX, &flag, true);
    assert_eq!(state, JobState::Cancelled);
    assert_eq!(kinds(&lines), ["DivisionByZero", "Syntax"]);

    // An input that is too long comes after the charge of the variable, so
    // this request reports the stop itself.
    let small = Limits::new().with_max_input_bytes(4);
    let job = [(Request::new("expand", "x", "12345"), small), one()];
    let (flag, clock) = cancelling(1);
    let (lines, state) = host_job(&job, &clock, u64::MAX, &flag, true);
    assert_eq!(
        (kinds(&lines), state),
        (vec!["Cancelled".into()], JobState::Cancelled)
    );
    let flag = CancelFlag::new();
    let (lines, state) = host_job(&job, &TickingClock::default(), 2, &flag, true);
    assert_eq!(
        (kinds(&lines), state),
        (vec!["DeadlineExceeded".into()], JobState::ResourceExhausted)
    );
}

// A request that fails before its first charge point reports that error and
// not the cancellation of its context: an unknown operation, a malformed
// variable and an input over `max_input_bytes`. So a host checks
// cancellation between two requests itself. With a nonempty operand table
// the first charge point is its first entry: an unknown operation still
// fails before it, while a malformed variable, read after the table, gives
// `Cancelled` there, with the frame of the entry. The three tests after this
// one hold the first charge point of every operation of the table.
#[test]
fn a_request_that_fails_before_its_first_charge_reports_its_own_error() {
    let flag = CancelFlag::new();
    flag.cancel();
    for (request, limits, kind) in [
        (
            Request::new("solve", "x", "1"),
            Limits::new(),
            ErrorKind::Fault(FaultKind::Unsupported),
        ),
        (
            Request::new("diff", "1x", "x"),
            Limits::new(),
            ErrorKind::Fault(FaultKind::Syntax),
        ),
        (
            Request::new("expand", "pi", "x"),
            Limits::new(),
            ErrorKind::Fault(FaultKind::Unsupported),
        ),
        (
            Request::new("eval", "x", "12345"),
            Limits::new().with_max_input_bytes(4),
            ErrorKind::ResourceLimit,
        ),
    ] {
        let c = &mut Context::new(limits, flag.clone());
        let outcome = execute(&request, c);
        assert_eq!(error(&outcome).kind(), kind, "{request:?}");
        assert_eq!(c.work_used(), 0);
    }
    let c = &mut Context::new(Limits::new().with_max_input_bytes(4), flag.clone());
    let outcome = execute(&Request::new("eval", "x", "12345"), c);
    assert_limit(error(&outcome), LimitField::InputBytes);
    let request = Request::new("solve", "x", "1").with_operand("scope", "x: real");
    let c = &mut Context::new(Limits::new(), flag.clone());
    let outcome = execute(&request, c);
    assert_fault(error(&outcome), FaultKind::Unsupported, None);
    assert!(error(&outcome).frames().is_empty());
    assert_eq!(c.work_used(), 0);
    let request = Request::new("diff", "1x", "x").with_operand("scope", "x: real");
    let c = &mut Context::new(Limits::new(), flag);
    let outcome = execute(&request, c);
    assert_eq!(error(&outcome).kind(), ErrorKind::Cancelled);
    assert_eq!(frames(error(&outcome)), [("diff", 1)]);
    assert_eq!(c.work_used(), 0);
}

/// The stop that a request meets at its first charge point: a cancelled flag,
/// or a deadline that has passed on a clock whose readings the test counts.
fn stopped(limits: Limits, stop: ErrorKind) -> (Context, FakeClock) {
    let clock = FakeClock::at(100);
    let probe = CountingProbe::after(if stop == ErrorKind::Cancelled {
        0
    } else {
        u64::MAX
    });
    let c = observed(limits, clock.clone(), &probe);
    (
        c.with_deadline(if stop == ErrorKind::Cancelled {
            u64::MAX
        } else {
            100
        }),
        clock,
    )
}

// Which failures come before the first charge point depends on what the
// operation reads first, and every stateless operation of the table is in one
// of four groups. The first charge of an operation that reads its input and
// neither the variable nor a required role is that of the first token, or of
// the end, of its input: an input that is too long, a `max_depth` of 0, also
// for an empty input, and a first character that starts no token come before
// it, also under a cancelled flag and after the deadline.
#[test]
fn an_operation_without_a_variable_fails_on_its_input_before_a_stop() {
    let mut checked = 0;
    for (meta, _, _) in stateless_operations() {
        let name = meta.name();
        if meta.reads_variable() || requires_a_role(meta) || !meta.reads_input() {
            continue;
        }
        checked += 1;
        let small = Limits::new().with_max_input_bytes(4);
        let flat = Limits::new().with_max_depth(0);
        for stop in [ErrorKind::Cancelled, ErrorKind::DeadlineExceeded] {
            for (input, limits, exceeded, span) in [
                ("@", Limits::new(), None, Some((0, 1))),
                (" @", Limits::new(), None, Some((1, 2))),
                ("1", flat, Some(LimitField::Depth), None),
                ("", flat, Some(LimitField::Depth), None),
                ("12345", small, Some(LimitField::InputBytes), Some((0, 5))),
            ] {
                let (mut c, clock) = stopped(limits, stop);
                let outcome = execute(&Request::new(name, "x", input), &mut c);
                let e = error(&outcome);
                match exceeded {
                    Some(field) => assert_limit(e, field),
                    None => assert_eq!(e.kind(), ErrorKind::Fault(FaultKind::Syntax), "{name}"),
                }
                if let Some((start, end)) = span {
                    assert_eq!(e.span(), Span::new(start, end), "{name} {input:?}");
                }
                assert_eq!((c.work_used(), clock.reads()), (0, 0), "{name} {input:?}");
                // The line of the error meets the stop instead.
                assert_fallback_line(&outcome, &mut c, stop);
            }
            // The first token and the end of an empty input are charged.
            for input in ["1", ""] {
                let (mut c, _) = stopped(Limits::new(), stop);
                let outcome = execute(&Request::new(name, "x", input), &mut c);
                assert_eq!(error(&outcome).kind(), stop, "{name} {input:?}");
                assert_eq!(c.work_used(), 0);
            }
        }
    }
    assert_eq!(checked, 25);
}

// An operation that reads the variable, and requires no role, charges it
// first, so only a variable that is malformed or reserved comes before the
// stop, and every failure of the input comes after it.
#[test]
fn an_operation_with_a_variable_stops_before_it_reads_its_input() {
    let mut checked = 0;
    for (meta, _, _) in stateless_operations() {
        let name = meta.name();
        if !meta.reads_variable() || requires_a_role(meta) {
            continue;
        }
        checked += 1;
        let small = Limits::new().with_max_input_bytes(4);
        let flat = Limits::new().with_max_depth(0);
        for stop in [ErrorKind::Cancelled, ErrorKind::DeadlineExceeded] {
            for (input, limits) in [
                ("12345", small),
                ("@", Limits::new()),
                ("1", flat),
                ("", flat),
                ("", Limits::new()),
            ] {
                let (mut c, _) = stopped(limits, stop);
                let outcome = execute(&Request::new(name, "x", input), &mut c);
                assert_eq!(error(&outcome).kind(), stop, "{name} {input:?}");
                assert!(error(&outcome).frames().is_empty(), "{name} {input:?}");
                assert_eq!(c.work_used(), 0);
            }
            for (variable, fault) in [
                ("1x", FaultKind::Syntax),
                ("", FaultKind::Syntax),
                ("pi", FaultKind::Unsupported),
            ] {
                let (mut c, clock) = stopped(Limits::new(), stop);
                let outcome = execute(&Request::new(name, variable, "x"), &mut c);
                assert_fault(error(&outcome), fault, None);
                assert_eq!((c.work_used(), clock.reads()), (0, 0), "{name}");
            }
        }
        // Without a stop the input that is too long fails with the bytes of
        // the variable and one unit charged.
        let (outcome, c) = run(&Request::new(name, "xyz", "12345"), small);
        assert_limit(error(&outcome), LimitField::InputBytes);
        assert_eq!(error(&outcome).span(), Span::new(0, 5), "{name}");
        assert_eq!(c.work_used(), 4, "{name}");
    }
    assert_eq!(checked, 15);
}

// An operation that requires a role charges the first entry of its operand
// table or, when that is empty, the first role that it requires, so nothing
// but the settings and the name of the operation comes before the stop, not
// even a malformed variable.
#[test]
fn an_operation_with_a_required_role_stops_before_it_reads_anything() {
    let mut checked = 0;
    for (meta, request, _) in stateless_operations() {
        let name = meta.name();
        if !requires_a_role(meta) {
            continue;
        }
        checked += 1;
        for stop in [ErrorKind::Cancelled, ErrorKind::DeadlineExceeded] {
            for variable in ["x", "1x"] {
                let bare = Request::new(name, variable, "@");
                let (mut c, _) = stopped(Limits::new(), stop);
                let outcome = execute(&bare, &mut c);
                assert_eq!(error(&outcome).kind(), stop, "{bare:?}");
                assert!(error(&outcome).frames().is_empty(), "{bare:?}");
                assert_eq!(c.work_used(), 0);

                let mut request = request.clone();
                request.variable = variable.to_owned();
                let (mut c, _) = stopped(Limits::new(), stop);
                let outcome = execute(&request, &mut c);
                assert_eq!(error(&outcome).kind(), stop, "{request:?}");
                assert_eq!(frames(error(&outcome)), [(name, 1)]);
                assert_eq!(c.work_used(), 0);
            }
        }
    }
    // With the 25, the 15 and the 1 of the other three groups, every operation
    // that needs no session.
    assert_eq!(checked, 53);
    assert_eq!(25 + 15 + 53 + 1 + SESSION_OPERATIONS, operations().len());
}

// An operation that reads neither the variable nor the input and requires no
// role (`iter-product`) reaches its first charge directly when its operand
// table is empty, so cancellation or an expired deadline stops it even with a
// malformed variable, invalid input, small `max_input_bytes`, or `max_depth = 0`.
#[test]
fn an_operation_without_variable_input_or_required_role_stops_at_its_first_charge() {
    let mut checked = 0;
    for (meta, _, _) in stateless_operations() {
        let name = meta.name();
        if meta.reads_variable() || meta.reads_input() || requires_a_role(meta) {
            continue;
        }
        checked += 1;
        let small = Limits::new().with_max_input_bytes(4);
        let flat = Limits::new().with_max_depth(0);
        for stop in [ErrorKind::Cancelled, ErrorKind::DeadlineExceeded] {
            for (variable, input, limits) in [
                ("1x", "@", Limits::new()),
                ("1x", "@", small),
                ("1x", "@", flat),
                ("1x", "12345", small),
                ("", "", flat),
            ] {
                let (mut c, _) = stopped(limits, stop);
                let outcome = execute(&Request::new(name, variable, input), &mut c);
                assert_eq!(
                    error(&outcome).kind(),
                    stop,
                    "{name} {variable:?} {input:?}"
                );
                assert_eq!(frames(error(&outcome)), [(name, 0)]);
                assert_eq!(c.work_used(), 0);
                assert_fallback_line(&outcome, &mut c, stop);
            }
        }
    }
    assert_eq!(checked, 1);
}

// The display of a value is charged to the context of the line: its steps as
// work, beyond the output of its bytes, and its numbers against that
// context's `max_integer_bits`.
#[test]
fn the_display_of_a_value_is_charged_to_the_context_of_the_line() {
    let (outcome, _) = run(&Request::new("eval", "x", "2^100"), Limits::new());
    assert!(is(value(&outcome), "1267650600228229401496703205376"));
    let c = &mut context(Limits::new().with_max_integer_bits(64));
    assert_limit(
        &serialize(&outcome, c).unwrap_err(),
        LimitField::IntegerBits,
    );
    let c = &mut context(Limits::new());
    let bytes = serialize(&outcome, c).unwrap();
    assert_eq!(c.output_used(), bytes.len() as u64);
    assert!(c.work_used() > c.output_used(), "{}", c.work_used());
}

// A caller that cancels between two requests stops the second at its first
// charge point, with nothing charged, as a host that checks cancellation
// between two evaluations does.
#[test]
fn a_flag_cancelled_between_two_requests_stops_the_second() {
    let flag = CancelFlag::new();
    let request = Request::new("expand", "x", "(x+1)^4");
    let mut first = Context::new(Limits::new(), flag.clone());
    value(&execute(&request, &mut first));
    flag.cancel();
    let mut second = Context::new(Limits::new(), flag.clone());
    let outcome = execute(&request, &mut second);
    assert_eq!(error(&outcome).kind(), ErrorKind::Cancelled);
    assert_eq!(second.work_used(), 0);
    assert_eq!(fields(&line(&outcome))[4], "Cancelled");
}

// The deadline comes with the context on an injected clock: a request whose
// deadline has passed ends with `DeadlineExceeded` at its first charge, a
// deadline that passes in the middle of a request ends it there, and a line
// is not written once the deadline has passed. A deadline far away on the
// monotonic clock changes nothing.
#[test]
fn a_deadline_on_an_injected_clock_ends_the_request() {
    let request = Request::new("expand", "x", "(x+1)^60").with_context_version(5);
    let probe = CountingProbe::never();
    let clock = FakeClock::at(0);
    let c = &mut observed(Limits::new(), clock.clone(), &probe).with_deadline(100);
    clock.set(100);
    let outcome = execute(&request, c);
    assert_eq!(error(&outcome).kind(), ErrorKind::DeadlineExceeded);
    assert_eq!(
        (c.work_used(), clock.reads(), outcome.context_version()),
        (0, 1, 5)
    );
    assert_eq!(fields(&line(&outcome))[4], "DeadlineExceeded");

    // The clock passes the deadline after its 50th reading.
    let (full, full_context) = run(&request, Limits::new());
    value(&full);
    let ticking = TickingClock::default();
    let c = &mut observed(Limits::new(), ticking.clone(), &probe).with_deadline(50);
    let outcome = execute(&request, c);
    assert_eq!(error(&outcome).kind(), ErrorKind::DeadlineExceeded);
    assert_eq!(ticking.reads.load(Ordering::SeqCst), 50);
    assert!(c.work_used() < full_context.work_used());

    let clock = FakeClock::at(0);
    let c = &mut observed(Limits::new(), clock.clone(), &probe).with_deadline(10);
    clock.set(10);
    let error = serialize(&full, c).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::DeadlineExceeded);
    assert_eq!(c.output_used(), 0);

    let c = &mut Context::new(Limits::new(), CancelFlag::new()).with_timeout(3_600_000_000_000);
    let outcome = execute(&request, c);
    assert_eq!(line(&outcome), line(&full));
}

// A deep input adds no frame: nesting inside an operand is shown by the
// span alone, so an error deep inside 1,000 levels of parentheses, under a
// `max_depth` raised for them, has the entry frame of its operand and no
// nested frame but that of `ineq` for the three operations whose operands it
// reads, at most the bound $d$ that the contract states. The levels stand in
// the input: as an expression, as one side of a condition or as an end of a
// set; and in a role for `precision` and `ball`, whose input is a number of
// bits. `poly-ring` reads no expression.
#[test]
fn a_deep_input_has_no_more_than_d_nested_frames() {
    let deep = format!("{}1/0{}", "(".repeat(1_000), ")".repeat(1_000));
    let mut checked = 0;
    for (meta, request, limits) in stateless_operations() {
        let operation = meta.name();
        let mut request = request;
        let (operand, start) = match operation {
            "poly-ring" => continue,
            "precision" => {
                request = request
                    .with_operand("abs_tolerance", &deep)
                    .with_operand("rel_tolerance", "0");
                (2, 1_000)
            }
            "ball" | "iter-product" => {
                request.operands[0].text.clone_from(&deep);
                (1, 1_000)
            }
            "ineq" | "rel-and" | "rel-or" | "rel-not" => {
                request.input = format!("{deep} > 0");
                (0, 1_000)
            }
            "interval" | "set" | "set-union" | "set-intersect" | "set-difference"
            | "set-complement" | "contains" => {
                request.input = format!("Icc({deep}, 1)");
                (0, 1_004)
            }
            "program" => {
                request.input = format!("{{ {deep} }}");
                (0, 1_002)
            }
            _ => {
                request.input.clone_from(&deep);
                (0, 1_000)
            }
        };
        let (outcome, _) = run(&request, limits.with_max_depth(2_000));
        let error = error(&outcome);
        // An error while a program runs has no span.
        let span = Span::new(start, start + 3).filter(|_| operation != "program");
        assert_fault(error, FaultKind::DivisionByZero, span);
        let mut expected = vec![(operation, operand)];
        if enters_ineq(operation) {
            expected.push(("ineq", 0));
        }
        assert_eq!(frames(error), expected);
        assert!(error.frames().len() - 1 <= nested_frames());
        let count = if operand == 0 && !enters_ineq(operation) {
            11
        } else {
            12
        };
        assert_eq!(fields(&line(&outcome)).len(), count, "{operation}");
        checked += 1;
    }
    assert_eq!(checked, 93);
}

/// The operands by role of a request, each its role and its text.
type Operands = &'static [(&'static str, &'static str)];

/// Requests, each with its operation, its variable, its input, its operands by
/// role and the most frames that are open at one time while it runs. The last
/// four enter the four nested categories and open none.
const FRAMES: [(&str, &str, &str, Operands, u64); 11] = [
    ("gcd", "x", "x^2 - 1", &[("right", "x^2 - 2*x + 1")], 1),
    (
        "mgcd",
        "",
        "x^2 - y^2",
        &[
            ("variables", "x, y"),
            ("monomial_order", "lex"),
            ("right", "x + y"),
        ],
        3,
    ),
    (
        "mgcd",
        "",
        "(x + y)*(y + z)",
        &[
            ("variables", "x, y, z"),
            ("monomial_order", "lex"),
            ("right", "(x + z)*(y + z)"),
        ],
        4,
    ),
    (
        "mfactor",
        "",
        "(x + y)*(y + 1)",
        &[("variables", "x, y"), ("monomial_order", "lex")],
        2,
    ),
    (
        "mfactor",
        "",
        "(x + y)^2*(y + 1)",
        &[("variables", "x, y"), ("monomial_order", "lex")],
        4,
    ),
    ("roots", "x", "x^2 - 2", &[], 1),
    (
        "alg-at",
        "t",
        "t^2 + 1",
        &[("point", "root(t^2 - 2, 1)")],
        1,
    ),
    ("rel-and", "x", "x <= 2", &[("right", "x > 0")], 0),
    ("alg-at", "t", "t^2 + 1", &[("point", "2")], 0),
    ("contains", "", "Icc(0, 1)", &[("point", "1/2")], 0),
    ("field-value", "", "a", &[("field", "field(x - 2, 0)")], 0),
];

// The frames that an operation opens in its own steps and in the reading of
// its operands count against `max_frames`: with as many as it needs a request
// passes, and with one less it fails naming that limit. The `root` that
// `alg-at` reads as its operand 1 opens its frame in that reading, so the
// error is in that operand; the other frames are of the steps of the
// operations, whose errors have the index 0. Entering a nested category opens
// no frame, so such a request passes under a limit of 0.
#[test]
fn max_frames_bounds_the_frames_that_an_operation_opens_itself() {
    let mut nested = 0;
    for (operation, variable, input, operands, needed) in FRAMES {
        let mut request = Request::new(operation, variable, input);
        for (role, text) in operands {
            request = request.with_operand(role, text);
        }
        let (free, _) = run(&request, Limits::new());
        let (outcome, _) = run(&request, Limits::new().with_max_frames(needed));
        assert!(outcome.result().is_ok(), "{request:?}");
        assert_eq!(line(&outcome), line(&free), "{request:?}");
        if needed == 0 {
            nested += 1;
            continue;
        }
        let (outcome, c) = run(&request, Limits::new().with_max_frames(needed - 1));
        assert_limit(error(&outcome), LimitField::Frames);
        let operand = u64::from(operation == "alg-at");
        assert_eq!(
            frames(error(&outcome)),
            [(operation, operand)],
            "{request:?}"
        );
        assert_eq!(c.retained(), Storage::ZERO, "{request:?}");
    }
    assert_eq!((FRAMES.len(), nested), (11, 4));
}

// The command-line program places an error in the line of its request by the
// operand of the entry frame alone. That is right for a nested frame of
// `ineq`, whose span counts bytes of the operand of the entry frame, and the
// errors of the other three nested categories have no span. One that had a
// span would fail here, and the program would then have to place it.
#[test]
fn only_the_nested_category_ineq_gives_a_span() {
    let requests = [
        Request::new("alg-at", "t", "(t^2 + 1)/(t - 3)").with_operand("point", "root(t^2 - 2, 1)"),
        Request::new("alg-at", "t", "1/(t - 2)").with_operand("point", "2"),
        Request::new("contains", "", "Icc(0, root(x^2 - 2, 1))")
            .with_operand("point", "root(x^2 - 3, 1)"),
        Request::new("field-value", "", "a^2 + a").with_operand("field", "field(t^2 + 1, 1)"),
        Request::new("rel-and", "x", "x <= 1").with_operand("right", "x > 1/0"),
    ];
    let mut placed = std::collections::BTreeSet::new();
    let mut unplaced = std::collections::BTreeSet::new();
    for request in requests {
        let (_, whole) = run(&request, Limits::new());
        // About 500 of the units at which the work of the request can end.
        let step = whole.work_used() as usize / 500 + 1;
        let by_work = (0..=whole.work_used())
            .step_by(step)
            .map(|work| Limits::new().with_max_work(work));
        let small = (0..80).flat_map(|value| {
            [
                Limits::new().with_max_storage_bytes(value),
                Limits::new().with_max_nodes(value),
                Limits::new().with_max_integer_bits(value),
                Limits::new().with_max_exponent(value),
                Limits::new().with_max_depth(value),
                Limits::new().with_max_frames(value),
            ]
        });
        for limits in by_work.chain(small) {
            let (outcome, _) = run(&request, limits);
            let Err(error) = outcome.result() else {
                continue;
            };
            let [_, nested, rest @ ..] = error.frames() else {
                continue;
            };
            assert!(rest.is_empty());
            let name = nested.name().to_owned();
            if error.span().is_some() {
                assert_eq!((name.as_str(), nested.operand_index()), ("ineq", 0));
                placed.insert(name);
            } else {
                unplaced.insert(name);
            }
        }
    }
    assert_eq!(placed.into_iter().collect::<Vec<_>>(), ["ineq"]);
    for category in ["algebraic-evaluation", "complex-embedding", "membership"] {
        assert!(unplaced.contains(category), "{category}");
    }
}

// ---------------------------------------------------------------------------
// The answer vectors

/// One case of the vector file: its seven columns.
#[derive(Clone, Copy)]
struct Case<'a> {
    id: &'a str,
    operation: &'a str,
    variable: &'a str,
    input: &'a str,
    result: &'a str,
    answer: &'a str,
    limits: &'a str,
}

/// The cases of `vectors/r02.tsv`, in their order, after the header row.
fn cases() -> Vec<Case<'static>> {
    VECTORS
        .lines()
        .skip(1)
        .map(|line| {
            let columns: [&str; 7] = line.split('\t').collect::<Vec<_>>().try_into().expect(line);
            let [id, operation, variable, input, result, answer, limits] = columns;
            Case {
                id,
                operation,
                variable,
                input,
                result,
                answer,
                limits,
            }
        })
        .collect()
}

/// The case `id` of `vectors/r02.tsv`.
fn case(id: &str) -> Case<'static> {
    cases().into_iter().find(|case| case.id == id).expect(id)
}

/// The field of `Limits` named `name`.
fn limit_field(name: &str) -> LimitField {
    match name {
        "max_work" => LimitField::Work,
        "max_input_bytes" => LimitField::InputBytes,
        "max_output_bytes" => LimitField::OutputBytes,
        "max_depth" => LimitField::Depth,
        "max_nodes" => LimitField::Nodes,
        "max_storage_bytes" => LimitField::StorageBytes,
        "max_integer_bits" => LimitField::IntegerBits,
        "max_exponent" => LimitField::Exponent,
        "max_frames" => LimitField::Frames,
        other => panic!("not a field of Limits: {other}"),
    }
}

/// The limits of a case, the defaults with the settings of its `limits`
/// column, and the fields that it sets.
fn case_limits(case: &Case<'_>) -> (Limits, Vec<LimitField>) {
    let mut limits = Limits::new();
    let mut fields = Vec::new();
    if case.limits == "-" {
        return (limits, fields);
    }
    for setting in case.limits.split(';') {
        let (name, value) = setting.split_once('=').unwrap();
        let value: u64 = value.parse().unwrap();
        let field = limit_field(name);
        limits = match field {
            LimitField::Work => limits.with_max_work(value),
            LimitField::InputBytes => limits.with_max_input_bytes(value),
            LimitField::OutputBytes => limits.with_max_output_bytes(value),
            LimitField::Depth => limits.with_max_depth(value),
            LimitField::Nodes => limits.with_max_nodes(value),
            LimitField::StorageBytes => limits.with_max_storage_bytes(value),
            LimitField::IntegerBits => limits.with_max_integer_bits(value),
            LimitField::Exponent => limits.with_max_exponent(value),
            _ => limits.with_max_frames(value),
        };
        fields.push(field);
    }
    (limits, fields)
}

/// The error kind that the `result` column names, or `None` for `ok` and
/// for a name outside the table of result kinds.
fn result_kind(name: &str) -> Option<ErrorKind> {
    Some(match name {
        "ResourceLimit" => ErrorKind::ResourceLimit,
        "Cancelled" => ErrorKind::Cancelled,
        "DeadlineExceeded" => ErrorKind::DeadlineExceeded,
        "Syntax" => ErrorKind::Fault(FaultKind::Syntax),
        "UnknownSymbol" => ErrorKind::Fault(FaultKind::UnknownSymbol),
        "DivisionByZero" => ErrorKind::Fault(FaultKind::DivisionByZero),
        "NonIntegerExponent" => ErrorKind::Fault(FaultKind::NonIntegerExponent),
        "NotPolynomial" => ErrorKind::Fault(FaultKind::NotPolynomial),
        "Unsupported" => ErrorKind::Fault(FaultKind::Unsupported),
        "Internal" => ErrorKind::Fault(FaultKind::Internal),
        "OutsideDomain" => ErrorKind::Fault(FaultKind::OutsideDomain),
        "VariableMismatch" => ErrorKind::Fault(FaultKind::VariableMismatch),
        "InvalidInterval" => ErrorKind::Fault(FaultKind::InvalidInterval),
        "ContradictoryAssumptions" => ErrorKind::Fault(FaultKind::ContradictoryAssumptions),
        "InvalidBinding" => ErrorKind::Fault(FaultKind::InvalidBinding),
        "StaleEnvironment" => ErrorKind::Fault(FaultKind::StaleEnvironment),
        "DimensionMismatch" => ErrorKind::Fault(FaultKind::DimensionMismatch),
        "InvalidEncoding" => ErrorKind::Fault(FaultKind::InvalidEncoding),
        "VerificationFailure" => ErrorKind::Fault(FaultKind::VerificationFailure),
        _ => return None,
    })
}

/// Compares the outcome of a case with its expectation, by structure only,
/// never by display text or work: for `ok`, the outcome must be a value
/// whose term equals the answer read under the default limits, so both are
/// in canonical form; for an error kind, the outcome must be an error of that
/// kind, and a `ResourceLimit` must name, as `LimitId::Field`, the one field
/// that the limits column sets. Returns how they differ.
fn compare_case(case: &Case<'_>, outcome: &Outcome) -> Result<(), String> {
    let id = case.id;
    match (case.result, outcome.result()) {
        ("ok", Ok(Settled::Value(Answer::Term(term)))) => {
            let c = &mut context(Limits::new());
            let expected = parse(case.answer, c)
                .map_err(|error| format!("{id}: the answer does not parse: {error}"))?;
            let equal = term
                .equals(&expected, c)
                .map_err(|error| format!("{id}: the comparison failed: {error}"))?;
            if equal {
                Ok(())
            } else {
                Err(format!("{id}: the value is not the answer {}", case.answer))
            }
        }
        ("ok", other) => Err(format!("{id}: expected a value, found {other:?}")),
        (name, Err(error)) => {
            let Some(kind) = result_kind(name) else {
                return Err(format!("{id}: {name} is not a result kind"));
            };
            if error.kind() != kind {
                return Err(format!("{id}: expected {kind:?}, found {:?}", error.kind()));
            }
            if kind != ErrorKind::ResourceLimit {
                return Ok(());
            }
            let (_, set) = case_limits(case);
            let [field] = set.as_slice() else {
                return Err(format!("{id}: a ResourceLimit case sets one field"));
            };
            match error.exceeded() {
                Some(exceeded) if exceeded.id() == &LimitId::Field(*field) => Ok(()),
                other => Err(format!(
                    "{id}: expected the limit {field:?}, found {:?}",
                    other.map(LimitExceeded::id)
                )),
            }
        }
        (name, other) => Err(format!("{id}: expected {name}, found {other:?}")),
    }
}

// Every case of `vectors/r02.tsv` runs as one request through the command
// entry under the limits of its limits column, set explicitly on top of the
// defaults, and `compare_case` compares its outcome with the case: an answer
// by canonical form, an error by its kind and a `ResourceLimit` also by the
// field that the limits column sets; never by display text or work. The
// line of every case fits the limits of the case: written under the context
// of its request, as a host writes it, it has the same bytes as under wide
// limits, and the documented shape.
#[test]
fn every_vector_of_r02_replays_through_the_command_entry() {
    let cases = cases();
    assert_eq!(cases.len(), 58);
    let (mut answered, mut failed, mut limited) = (0, 0, 0);
    for case in &cases {
        let (limits, set) = case_limits(case);
        let request = Request::new(case.operation, case.variable, case.input);
        let (outcome, mut c) = run(&request, limits);
        assert_eq!(c.limits(), &limits, "{}", case.id);
        if let Err(difference) = compare_case(case, &outcome) {
            panic!("{difference}");
        }
        match case.result {
            "ok" => answered += 1,
            "ResourceLimit" => {
                limited += 1;
                failed += 1;
                assert_eq!(set.len(), 1, "{}", case.id);
            }
            _ => failed += 1,
        }
        let text = line(&outcome);
        let own = serialize(&outcome, &mut c).expect(case.id);
        assert_eq!(own, text.as_bytes(), "{}", case.id);
        assert_shape(&text, &outcome);
    }
    assert_eq!((answered, failed, limited), (49, 9, 4));
}

// The value of `rational_sum_1024`, run through `execute` under the default
// limits of the case, equals its answer read under the default limits: two
// equal rationals of 2049 and 2048 bits, whose difference would need 4098.
#[test]
fn the_value_of_rational_sum_1024_equals_its_answer_under_the_default_limits() {
    let case = case("rational_sum_1024");
    assert_eq!(case.limits, "-");
    let request = Request::new(case.operation, case.variable, case.input);
    let (outcome, _) = run(&request, Limits::new());
    let c = &mut context(Limits::new());
    let answer = parse(case.answer, c).unwrap();
    assert!(value(&outcome).equals(&answer, c).unwrap());
    assert!(answer.equals(value(&outcome), c).unwrap());
}

// The comparison fails for a case whose expectation is corrupted: an
// answer changed from 1/2 to 1/3, an error kind changed from
// `DivisionByZero` to `Syntax`, and the limit of `degree_limit_1` changed
// from `max_exponent` to `max_integer_bits`, each compared with the outcome
// of the request of the true case, which passes.
#[test]
fn a_corrupted_expectation_fails_the_comparison() {
    let outcome = |case: &Case<'_>| {
        let request = Request::new(case.operation, case.variable, case.input);
        run(&request, case_limits(case).0).0
    };
    for (id, corrupted) in [
        (
            "rational_sum",
            Case {
                answer: "1/3",
                ..case("rational_sum")
            },
        ),
        (
            "zero_division_1",
            Case {
                result: "Syntax",
                ..case("zero_division_1")
            },
        ),
        (
            "degree_limit_1",
            Case {
                limits: "max_integer_bits=256",
                ..case("degree_limit_1")
            },
        ),
    ] {
        let found = outcome(&case(id));
        assert_eq!(compare_case(&case(id), &found), Ok(()), "{id}");
        let difference = compare_case(&corrupted, &found).unwrap_err();
        assert!(difference.starts_with(id), "{difference}");
    }
}

// The examples of the output lines in `docs/semantics.md`, with the requests
// that they name: every field but the message, whose wording is not part of
// the interface, both as the test writes it and as the example in the page
// writes it. The state line, the answer lines and the `error-at` lines of
// nested and later operations among the examples are written by the unit
// tests in `src/command/tests.rs`, since no request of this release writes
// them.
#[test]
fn the_examples_of_the_output_lines_hold() {
    let versions = Request::new("expand", "x", "x^257")
        .with_input_version(3)
        .with_context_version(2)
        .with_settings_version(1);
    let cases = [
        (
            Request::new("eval", "x", "1/3 + 1/6"),
            Limits::new(),
            "value\t0\t0\t0\t1/2",
        ),
        (
            Request::new("expand", "x", "(x+1)^5").with_input_version(7),
            Limits::new(),
            "value\t7\t0\t0\t1 + 5*x + 10*x^2 + 10*x^3 + 5*x^4 + x^5",
        ),
        (
            Request::new("eval", "x", ""),
            Limits::new(),
            "error\t0\t0\t0\tSyntax\t0..0\t-\t-\t-\t-",
        ),
        (
            Request::new("eval", "x", "0*(1/0)"),
            Limits::new(),
            "error\t0\t0\t0\tDivisionByZero\t3..6\t-\t-\t-\t-",
        ),
        (
            versions,
            Limits::new().with_max_exponent(256),
            "error\t3\t2\t1\tResourceLimit\t2..5\tField(max_exponent)\t-\t256\tRequired(257)",
        ),
        (
            Request::new("expand", "x", "(x+1)^5"),
            Limits::new().with_max_nodes(12),
            "error\t0\t0\t0\tResourceLimit\t-\tField(max_nodes)\tValue\t12\tRequired(17)",
        ),
        (
            Request::new("eval", "x", "x"),
            Limits::new(),
            "error\t0\t0\t0\tUnknownSymbol\t-\t-\t-\t-\t-",
        ),
        (
            Request::new("solve", "x", "x"),
            Limits::new(),
            "error\t0\t0\t0\tUnsupported\t-\t-\t-\t-\t-",
        ),
        (
            Request::new("eval", "x", "1").with_operand("scope", "x: real"),
            Limits::new(),
            "error-at\t0\t0\t0\tUnsupported\t-\t-\t-\t-\t-\t1",
        ),
    ];
    // Every field of a line but the message, the field 11 of an `error` line
    // and of an `error-at` line.
    let without_message = |found: &[&str]| -> String {
        match found[0] {
            "error" => found[..10].join("\t"),
            "error-at" => [&found[..10], &found[11..]].concat().join("\t"),
            _ => found.join("\t"),
        }
    };
    let documented: Vec<String> = SEMANTICS
        .lines()
        .filter(|line| {
            ["value⇥", "error⇥", "error-at⇥"]
                .iter()
                .any(|kind| line.starts_with(kind))
        })
        .map(|line| without_message(&line.split('⇥').collect::<Vec<&str>>()))
        .collect();
    for (request, limits, expected) in cases {
        let (outcome, _) = run(&request, limits);
        let text = line(&outcome);
        let found = without_message(&fields(&text));
        assert_eq!(found, expected, "{request:?}");
        assert!(documented.contains(&found), "{found:?} in {documented:?}");
    }
}

// ---------------------------------------------------------------------------
// Rational univariate algebra operations and new value kinds

fn divrem_value(outcome: &Outcome) -> &DivremAnswer {
    match outcome.result() {
        Ok(Settled::Value(Answer::Divrem(answer))) => answer,
        other => panic!("expected Answer::Divrem, got {other:?}"),
    }
}

fn gcdex_value(outcome: &Outcome) -> &GcdexAnswer {
    match outcome.result() {
        Ok(Settled::Value(Answer::Gcdex(answer))) => answer,
        other => panic!("expected Answer::Gcdex, got {other:?}"),
    }
}

fn squarefree_value(outcome: &Outcome) -> &SquarefreeDecomposition {
    match outcome.result() {
        Ok(Settled::Value(Answer::Squarefree(answer))) => answer,
        other => panic!("expected Answer::Squarefree, got {other:?}"),
    }
}

fn assert_poly_same(found: &Polynomial<Rationals>, expected: &Polynomial<Rationals>, label: &str) {
    assert_eq!(found.degrees(), expected.degrees(), "{label}");
    assert_eq!(found.coefficients(), expected.coefficients(), "{label}");
}

/// Parses `"quotient: <q>; remainder: <r>"` into canonical terms.
fn parse_divrem_display(text: &str, c: &mut Context) -> Result<(Term, Term), String> {
    let rest = text
        .strip_prefix("quotient: ")
        .ok_or_else(|| format!("missing `quotient: ` prefix in {text:?}"))?;
    let (q_str, r_str) = rest
        .split_once("; remainder: ")
        .ok_or_else(|| format!("missing `; remainder: ` separator in {text:?}"))?;
    let q = parse(q_str, c).map_err(|e| format!("bad quotient {q_str:?}: {e}"))?;
    let r = parse(r_str, c).map_err(|e| format!("bad remainder {r_str:?}: {e}"))?;
    Ok((q, r))
}

/// Parses `"left: <s>; right: <t>; gcd: <g>"` into canonical terms.
fn parse_gcdex_display(text: &str, c: &mut Context) -> Result<(Term, Term, Term), String> {
    let rest = text
        .strip_prefix("left: ")
        .ok_or_else(|| format!("missing `left: ` prefix in {text:?}"))?;
    let (s_str, rest) = rest
        .split_once("; right: ")
        .ok_or_else(|| format!("missing `; right: ` separator in {text:?}"))?;
    let (t_str, g_str) = rest
        .split_once("; gcd: ")
        .ok_or_else(|| format!("missing `; gcd: ` separator in {text:?}"))?;
    let s = parse(s_str, c).map_err(|e| format!("bad left cofactor {s_str:?}: {e}"))?;
    let t = parse(t_str, c).map_err(|e| format!("bad right cofactor {t_str:?}: {e}"))?;
    let g = parse(g_str, c).map_err(|e| format!("bad gcd {g_str:?}: {e}"))?;
    Ok((s, t, g))
}

/// Splits `text` on top-level `*` outside parentheses.
fn split_top_level_stars(text: &str) -> Result<Vec<&str>, String> {
    let mut parts = Vec::new();
    let mut depth = 0_usize;
    let mut start = 0_usize;
    for (idx, ch) in text.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                if depth == 0 {
                    return Err(format!("unbalanced `)` in {text:?}"));
                }
                depth -= 1;
            }
            '*' if depth == 0 => {
                if start == idx {
                    return Err(format!("empty factor in {text:?}"));
                }
                parts.push(&text[start..idx]);
                start = idx + 1;
            }
            _ => {}
        }
    }
    if depth != 0 {
        return Err(format!("unclosed `(` in {text:?}"));
    }
    if start >= text.len() {
        return Err(format!("trailing `*` or empty input in {text:?}"));
    }
    parts.push(&text[start..]);
    Ok(parts)
}

/// Parses a single `factor-power`: `"(<poly>)"` or `"(<poly>)^<m>"` with `m >= 1`.
fn parse_factor_power(
    segment: &str,
    ring: &PolynomialRing<Rationals>,
    c: &mut Context,
) -> Result<(Polynomial<Rationals>, u64), String> {
    let inner = segment
        .strip_prefix('(')
        .ok_or_else(|| format!("expected `(` in factor {segment:?}"))?;
    let mut depth = 1_usize;
    let mut close = None;
    for (idx, ch) in inner.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    close = Some(idx);
                    break;
                }
            }
            _ => {}
        }
    }
    let close = close.ok_or_else(|| format!("unclosed `(` in factor {segment:?}"))?;
    let poly_str = &inner[..close];
    let tail = &inner[close + 1..];
    let multiplicity = if tail.is_empty() {
        1
    } else if let Some(exp_str) = tail.strip_prefix('^') {
        let m: u64 = exp_str
            .parse()
            .map_err(|_| format!("invalid multiplicity {exp_str:?} in {segment:?}"))?;
        if m == 0 {
            return Err(format!("zero multiplicity in {segment:?}"));
        }
        m
    } else {
        return Err(format!("unexpected trailing text {tail:?} in {segment:?}"));
    };
    let term = parse(poly_str, c).map_err(|e| format!("bad factor {poly_str:?}: {e}"))?;
    let poly = ring
        .expand(&term, c)
        .map_err(|e| format!("factor {poly_str:?} not polynomial: {e}"))?;
    Ok((poly, multiplicity))
}

/// Parsed square-free decomposition: leading coefficient and `(factor, multiplicity)` list.
type ParsedSquarefree = (Rational, Vec<(Polynomial<Rationals>, u64)>);

/// Parses the `squarefree` display grammar into `(leading, Vec<(factor, multiplicity)>)`.
fn parse_squarefree_display(
    text: &str,
    variable: &str,
    c: &mut Context,
) -> Result<ParsedSquarefree, String> {
    let ring = PolynomialRing::new(Rationals, variable, c)
        .map_err(|e| format!("invalid variable {variable:?}: {e}"))?;
    let parts = split_top_level_stars(text)?;
    if parts.len() == 1 {
        if text.starts_with('(') {
            let (factor, mult) = parse_factor_power(text, &ring, c)?;
            return Ok((Rational::from(1_i64), vec![(factor, mult)]));
        }
        let term = parse(text, c).map_err(|e| format!("bad squarefree display {text:?}: {e}"))?;
        if let Some(num) = term.as_number() {
            return Ok((num.clone(), Vec::new()));
        }
        let poly = ring
            .expand(&term, c)
            .map_err(|e| format!("squarefree factor not polynomial {text:?}: {e}"))?;
        return Ok((Rational::from(1_i64), vec![(poly, 1)]));
    }

    let first_is_factor = parts[0].starts_with('(');
    let any_factor_syntax = first_is_factor || parts[1..].iter().any(|seg| seg.starts_with('('));
    if !any_factor_syntax {
        let term = parse(text, c).map_err(|e| format!("bad squarefree display {text:?}: {e}"))?;
        let poly = ring
            .expand(&term, c)
            .map_err(|e| format!("squarefree factor not polynomial {text:?}: {e}"))?;
        return Ok((Rational::from(1_i64), vec![(poly, 1)]));
    }

    let (leading, factor_parts) = if first_is_factor {
        (Rational::from(1_i64), &parts[..])
    } else {
        let lead_term =
            parse(parts[0], c).map_err(|e| format!("bad leading {:?}: {e}", parts[0]))?;
        let lead = lead_term
            .as_number()
            .ok_or_else(|| format!("leading {:?} is not a rational", parts[0]))?
            .clone();
        (lead, &parts[1..])
    };
    let mut factors = Vec::with_capacity(factor_parts.len());
    for seg in factor_parts {
        factors.push(parse_factor_power(seg, &ring, c)?);
    }
    Ok((leading, factors))
}

#[test]
fn command_entry_positive_examples_for_all_seven_operations() {
    let (outcome, _) = run(
        &Request::new("divrem", "t", "t^2").with_operand("divisor", "t + 1"),
        Limits::new(),
    );
    let dr = divrem_value(&outcome);
    assert!(is(dr.quotient(), "t - 1"));
    assert!(is(dr.remainder(), "1"));
    assert_eq!(
        line(&outcome),
        "answer\t0\t0\t0\tdivrem\tquotient: -1 + t; remainder: 1\t-\t-\n"
    );
    assert_shape(&line(&outcome), &outcome);

    let (outcome, _) = run(
        &Request::new("gcd", "x", "x^2 - 1").with_operand("right", "x^2 - 2*x + 1"),
        Limits::new(),
    );
    assert!(is(value(&outcome), "x - 1"));
    assert_eq!(line(&outcome), "value\t0\t0\t0\t-1 + x\n");
    assert_shape(&line(&outcome), &outcome);

    let (outcome, _) = run(
        &Request::new("gcdex", "x", "x^2 - 1").with_operand("right", "x - 1"),
        Limits::new(),
    );
    let gx = gcdex_value(&outcome);
    assert!(is(gx.left(), "0"));
    assert!(is(gx.right(), "1"));
    assert!(is(gx.gcd(), "x - 1"));
    assert_eq!(
        line(&outcome),
        "answer\t0\t0\t0\tgcdex\tleft: 0; right: 1; gcd: -1 + x\t-\t-\n"
    );
    assert_shape(&line(&outcome), &outcome);

    let (outcome, _) = run(
        &Request::new("resultant", "x", "x^2 - 2").with_operand("right", "x - 1"),
        Limits::new(),
    );
    assert!(is(value(&outcome), "-1"));
    assert_eq!(line(&outcome), "value\t0\t0\t0\t-1\n");
    assert_shape(&line(&outcome), &outcome);

    let (outcome, _) = run(
        &Request::new("discriminant", "t", "3*t^2 + t + 1"),
        Limits::new(),
    );
    assert!(is(value(&outcome), "-11"));
    assert_eq!(line(&outcome), "value\t0\t0\t0\t-11\n");
    assert_shape(&line(&outcome), &outcome);

    let (outcome, _) = run(
        &Request::new("compose", "x", "x^2").with_operand("inner", "x + 1"),
        Limits::new(),
    );
    assert!(is(value(&outcome), "1 + 2*x + x^2"));
    assert_eq!(line(&outcome), "value\t0\t0\t0\t1 + 2*x + x^2\n");
    assert_shape(&line(&outcome), &outcome);

    let (outcome, _) = run(
        &Request::new("squarefree", "x", "(2*x + 1)^2*(3*x - 2)^3"),
        Limits::new(),
    );
    let sqf = squarefree_value(&outcome);
    assert_eq!(sqf.leading(), &Rational::from(108_i64));
    assert_eq!(sqf.factors().len(), 2);
    assert_eq!(
        line(&outcome),
        "answer\t0\t0\t0\tsquarefree\t108*(1/2 + x)^2*(-2/3 + x)^3\t-\t-\n"
    );
    assert_shape(&line(&outcome), &outcome);

    let (outcome, _) = run(&Request::new("squarefree", "u", "4*u^2 - 4"), Limits::new());
    assert_eq!(
        line(&outcome),
        "answer\t0\t0\t0\tsquarefree\t4*(-1 + u^2)\t-\t-\n"
    );
    assert_shape(&line(&outcome), &outcome);
}

#[test]
fn command_entry_negative_examples_for_all_seven_operations() {
    let binary_ops = [
        ("divrem", "divisor"),
        ("gcd", "right"),
        ("gcdex", "right"),
        ("resultant", "right"),
        ("compose", "inner"),
    ];
    let unary_ops = ["discriminant", "squarefree"];

    // Missing, duplicate, and unknown roles, plus operand-0 vs operand-1 fault attribution.
    for (op, role) in binary_ops {
        let (outcome, _) = run(&Request::new(op, "x", "x"), Limits::new());
        let err = error(&outcome);
        assert_fault(err, FaultKind::Syntax, None);
        assert!(err.frames().is_empty(), "{op}");
        assert!(err.message().ends_with(role), "{op}: {}", err.message());

        // Duplicate required role fails at index 2.
        let dup = Request::new(op, "x", "x")
            .with_operand(role, "1")
            .with_operand(role, "2");
        let (outcome, _) = run(&dup, Limits::new());
        assert_fault(error(&outcome), FaultKind::Syntax, None);
        assert_eq!(frames(error(&outcome)), [(op, 2)]);

        // Unknown role after the required role fails with Unsupported at index 2.
        let wrong_role = Request::new(op, "x", "x")
            .with_operand(role, "1")
            .with_operand("extra", "2");
        let (outcome, _) = run(&wrong_role, Limits::new());
        assert_fault(error(&outcome), FaultKind::Unsupported, None);
        assert_eq!(frames(error(&outcome)), [(op, 2)]);

        for (bad_input, expected_fault, expected_span) in [
            ("y", FaultKind::UnknownSymbol, None),
            ("1/x", FaultKind::NotPolynomial, None),
            ("x^(1/2)", FaultKind::NonIntegerExponent, Span::new(2, 7)),
        ] {
            // Fault in input (operand 0) carries index 0.
            let bad_zero = Request::new(op, "x", bad_input).with_operand(role, "1");
            let (outcome, _) = run(&bad_zero, Limits::new());
            assert_fault(error(&outcome), expected_fault, expected_span);
            assert_eq!(frames(error(&outcome)), [(op, 0)], "{op}: {bad_input}");

            // Fault in role operand (operand 1) carries index 1.
            let bad_one = Request::new(op, "x", "x").with_operand(role, bad_input);
            let (outcome, _) = run(&bad_one, Limits::new());
            assert_fault(error(&outcome), expected_fault, expected_span);
            assert_eq!(frames(error(&outcome)), [(op, 1)], "{op}: {bad_input}");
            let serialized = line(&outcome);
            assert!(serialized.starts_with("error-at\t"), "{serialized}");
            assert!(serialized.ends_with("\t1\n"), "{serialized}");
        }
    }

    // Division by zero in divrem.
    let (outcome, _) = run(
        &Request::new("divrem", "x", "1").with_operand("divisor", "0"),
        Limits::new(),
    );
    assert_fault(error(&outcome), FaultKind::DivisionByZero, None);
    assert_eq!(frames(error(&outcome)), [("divrem", 0)]);

    // Unary operations reject foreign symbols, non-polynomials, non-integer exponents, and unknown roles.
    for op in unary_ops {
        for (bad_input, expected_fault, expected_span) in [
            ("x + y", FaultKind::UnknownSymbol, None),
            ("1/x", FaultKind::NotPolynomial, None),
            ("x^(-1)", FaultKind::NotPolynomial, None),
            ("x^(1/2)", FaultKind::NonIntegerExponent, Span::new(2, 7)),
        ] {
            let (outcome, _) = run(&Request::new(op, "x", bad_input), Limits::new());
            assert_fault(error(&outcome), expected_fault, expected_span);
            assert_eq!(frames(error(&outcome)), [(op, 0)], "{op}: {bad_input}");
        }

        let (outcome, _) = run(
            &Request::new(op, "x", "x").with_operand("right", "x"),
            Limits::new(),
        );
        assert_fault(error(&outcome), FaultKind::Unsupported, None);
        assert_eq!(frames(error(&outcome)), [(op, 1)]);
    }

    // All seven operations validate variable name before reading operands.
    for op in [
        "divrem",
        "gcd",
        "gcdex",
        "resultant",
        "discriminant",
        "compose",
        "squarefree",
    ] {
        let req_for = |var: &str| match op {
            "divrem" => Request::new(op, var, "1").with_operand("divisor", "1"),
            "gcd" | "gcdex" | "resultant" => Request::new(op, var, "1").with_operand("right", "1"),
            "compose" => Request::new(op, var, "1").with_operand("inner", "1"),
            _ => Request::new(op, var, "1"),
        };
        let (outcome, _) = run(&req_for("1x"), Limits::new());
        assert_fault(error(&outcome), FaultKind::Syntax, None);
        assert!(error(&outcome).frames().is_empty(), "{op}");

        let (outcome, _) = run(&req_for("pi"), Limits::new());
        assert_fault(error(&outcome), FaultKind::Unsupported, None);
        assert!(error(&outcome).frames().is_empty(), "{op}");

        // Empty or whitespace-only inputs fail with Syntax at end..end and frame (op, 0).
        for empty in ["", " "] {
            let req_empty_in = match op {
                "divrem" => Request::new(op, "x", empty).with_operand("divisor", "1"),
                "gcd" | "gcdex" | "resultant" => {
                    Request::new(op, "x", empty).with_operand("right", "1")
                }
                "compose" => Request::new(op, "x", empty).with_operand("inner", "1"),
                _ => Request::new(op, "x", empty),
            };
            let (outcome, _) = run(&req_empty_in, Limits::new());
            let end = empty.len();
            assert_fault(error(&outcome), FaultKind::Syntax, Span::new(end, end));
            assert_eq!(frames(error(&outcome)), [(op, 0)], "{op}: {empty:?}");
        }
    }

    // Empty or whitespace-only role operands fail with Syntax at end..end and frame (op, 1).
    for (op, role) in binary_ops {
        for empty in ["", " "] {
            let (outcome, _) = run(
                &Request::new(op, "x", "x").with_operand(role, empty),
                Limits::new(),
            );
            let end = empty.len();
            assert_fault(error(&outcome), FaultKind::Syntax, Span::new(end, end));
            assert_eq!(frames(error(&outcome)), [(op, 1)], "{op}: {empty:?}");
            let serialized = line(&outcome);
            assert!(serialized.starts_with("error-at\t"), "{serialized}");
            assert!(serialized.ends_with("\t1\n"), "{serialized}");
        }
    }
}

#[test]
fn new_value_kinds_display_deterministically_and_charge_output_bytes() {
    let pairs = [
        (
            Request::new("divrem", "x", "(x + 1)^3 + 5").with_operand("divisor", "x + 2"),
            Request::new("divrem", "x", "6 + 3*x + 3*x^2 + x^3").with_operand("divisor", "2 + x"),
        ),
        (
            Request::new("gcdex", "x", "(x + 1)*(x - 1)").with_operand("right", "x - 1"),
            Request::new("gcdex", "x", "-1 + x^2").with_operand("right", "-1 + x"),
        ),
        (
            Request::new("squarefree", "x", "(x + 1)^2"),
            Request::new("squarefree", "x", "x^2 + 2*x + 1"),
        ),
        (
            Request::new("squarefree", "x", "(2*x + 1)^2*(3*x - 2)^3"),
            Request::new("squarefree", "x", "(-2 + 3*x)^3*(1 + 2*x)^2"),
        ),
    ];

    for (req_a, req_b) in pairs {
        let (out_a, _) = run(&req_a, Limits::new());
        let (out_b, _) = run(&req_b, Limits::new());

        let display_of = |outcome: &Outcome, ctx: &mut Context| match outcome.result() {
            Ok(Settled::Value(Answer::Divrem(d))) => d.format_display(ctx),
            Ok(Settled::Value(Answer::Gcdex(g))) => g.format_display(ctx),
            Ok(Settled::Value(Answer::Squarefree(s))) => s.format_display(ctx),
            other => panic!("unexpected answer: {other:?}"),
        };

        let c1 = &mut context(Limits::new());
        let text1 = display_of(&out_a, c1).unwrap();
        assert_eq!(c1.output_used(), text1.len() as u64);

        let c2 = &mut context(Limits::new());
        let text2 = display_of(&out_a, c2).unwrap();
        assert_eq!(text1, text2);

        let c3 = &mut context(Limits::new());
        let text3 = display_of(&out_b, c3).unwrap();
        assert_eq!(text1, text3);

        // Exceeding max_output_bytes in format_display fails with ResourceLimit(OutputBytes).
        let text_len = text1.len() as u64;
        let exact = &mut context(Limits::new().with_max_output_bytes(text_len));
        assert_eq!(display_of(&out_a, exact).unwrap(), text1);
        for allowed in [0, text_len / 2, text_len - 1] {
            let small = &mut context(Limits::new().with_max_output_bytes(allowed));
            let retained_before = small.retained();
            let err = display_of(&out_a, small).unwrap_err();
            assert_limit(&err, LimitField::OutputBytes);
            assert!(small.output_used() <= allowed);
            assert_eq!(small.retained(), retained_before);
        }

        // Exact serialization line boundary + cancellation at every charge point.
        let c_line = &mut context(Limits::new());
        let full_line = serialize(&out_a, c_line).unwrap();
        assert_eq!(c_line.output_used(), full_line.len() as u64);
        assert_eq!(
            serialize(&out_b, &mut context(Limits::new())).unwrap(),
            full_line
        );

        let line_len = full_line.len() as u64;
        assert_eq!(
            serialize(
                &out_a,
                &mut context(Limits::new().with_max_output_bytes(line_len))
            )
            .unwrap(),
            full_line
        );
        let below = &mut context(Limits::new().with_max_output_bytes(line_len - 1));
        let retained_before = below.retained();
        let err = serialize(&out_a, below).unwrap_err();
        assert_limit(&err, LimitField::OutputBytes);
        assert!(below.output_used() < line_len);
        assert_eq!(below.retained(), retained_before);

        let probe = CountingProbe::never();
        let counted_ctx = &mut observed(Limits::new(), FakeClock::at(0), &probe);
        serialize(&out_a, counted_ctx).unwrap();
        let line_points = probe.polls();
        for k in 0..line_points {
            let p = CountingProbe::after(k);
            let c_cancel = &mut observed(Limits::new(), FakeClock::at(0), &p);
            let err = serialize(&out_a, c_cancel).unwrap_err();
            assert_eq!(err.kind(), ErrorKind::Cancelled, "poll {k}");
            assert!(c_cancel.output_used() < line_len);
        }
    }
}

#[test]
fn new_value_kinds_display_grammar_parses_back() {
    let c = &mut context(wide());
    let serialized_display = |outcome: &Outcome, ctx: &mut Context| -> String {
        let line_bytes = serialize(outcome, ctx).unwrap();
        let line_str = std::str::from_utf8(&line_bytes).unwrap();
        assert_shape(line_str, outcome);
        fields(line_str)[5].to_owned()
    };

    // divrem round-trip from serialized answer line
    for (num, den) in [("x^3 + 1", "x + 1"), ("t^2", "t + 1"), ("0", "x + 1")] {
        let var = if num.contains('t') { "t" } else { "x" };
        let (out, _) = run(
            &Request::new("divrem", var, num).with_operand("divisor", den),
            Limits::new(),
        );
        let dr = divrem_value(&out);
        let line_text = serialized_display(&out, c);
        assert_eq!(line_text, dr.format_display(c).unwrap());
        let (q, r) = parse_divrem_display(&line_text, c).unwrap();
        assert!(q.equals(dr.quotient(), c).unwrap(), "{line_text}");
        assert!(r.equals(dr.remainder(), c).unwrap(), "{line_text}");
    }

    // gcdex round-trip from serialized answer line
    for (lhs, rhs) in [("x^2 - 1", "x - 1"), ("x^3 - 1", "x^2 - 1"), ("0", "0")] {
        let (out, _) = run(
            &Request::new("gcdex", "x", lhs).with_operand("right", rhs),
            Limits::new(),
        );
        let gx = gcdex_value(&out);
        let line_text = serialized_display(&out, c);
        assert_eq!(line_text, gx.format_display(c).unwrap());
        let (s, t, g) = parse_gcdex_display(&line_text, c).unwrap();
        assert!(s.equals(gx.left(), c).unwrap(), "{line_text}");
        assert!(t.equals(gx.right(), c).unwrap(), "{line_text}");
        assert!(g.equals(gx.gcd(), c).unwrap(), "{line_text}");
    }

    // squarefree round-trip from serialized answer line across all grammar forms
    for input in [
        "0",
        "-2/3",
        "x^2 + 1",
        "2*x + 4",
        "x^2 + 2*x",
        "x^2",
        "2*x^2",
        "(2*x + 1)^2*(3*x - 2)^3",
        "(x + 1)*(x^2 + 1)^2",
    ] {
        let (out, _) = run(&Request::new("squarefree", "x", input), Limits::new());
        let sqf = squarefree_value(&out);
        let line_text = serialized_display(&out, c);
        assert_eq!(line_text, sqf.format_display(c).unwrap());
        let (lead, factors) = parse_squarefree_display(&line_text, sqf.variable(), c).unwrap();
        assert_eq!(&lead, sqf.leading(), "{input}: {line_text}");
        assert_eq!(factors.len(), sqf.factors().len(), "{input}: {line_text}");
        for ((parsed_poly, parsed_mult), expected) in factors.iter().zip(sqf.factors()) {
            assert_eq!(
                *parsed_mult,
                expected.multiplicity(),
                "{input}: {line_text}"
            );
            assert_poly_same(parsed_poly, expected.factor(), &line_text);
        }
    }

    // Negative grammar checks
    assert!(parse_divrem_display("quotient: x; x", c).is_err());
    assert!(parse_gcdex_display("left: 0; right: 1", c).is_err());
    assert!(parse_squarefree_display("", "x", c).is_err());
    assert!(parse_squarefree_display("108*(x + 1/2)^0", "x", c).is_err());
    assert!(parse_squarefree_display("108*(x + 1/2)^", "x", c).is_err());
}

// ---------------------------------------------------------------------------
// Real roots and root count display determinism, charging, and round-trip

fn roots_value(outcome: &Outcome) -> &RealRoots {
    match outcome.result() {
        Ok(Settled::Value(Answer::Roots(answer))) => answer,
        other => panic!("expected Answer::Roots, got {other:?}"),
    }
}

fn root_count_value(outcome: &Outcome) -> RootCount {
    match outcome.result() {
        Ok(Settled::Value(Answer::RootCount(answer))) => *answer,
        other => panic!("expected Answer::RootCount, got {other:?}"),
    }
}

#[derive(Debug)]
enum ParsedRootEntry {
    Rational(Rational, u64),
    Irrational(Polynomial<Rationals>, Rational, Rational, u64),
}

fn parse_rational_text(text: &str, c: &mut Context) -> Result<Rational, String> {
    let term = parse(text, c).map_err(|e| format!("bad rational {text:?}: {e}"))?;
    term.as_number()
        .cloned()
        .ok_or_else(|| format!("expected rational number, got {text:?}"))
}

/// Parses a canonical non-negative decimal `usize` without signs or leading zeros.
fn parse_canonical_usize(s: &str, label: &str) -> Result<usize, String> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) || (s.len() > 1 && s.starts_with('0'))
    {
        return Err(format!("invalid {label} {s:?}"));
    }
    s.parse::<usize>()
        .map_err(|_| format!("invalid {label} {s:?}"))
}

/// Parses `"distinct: <N>; with multiplicity: <M>"`.
fn parse_root_count_display(text: &str) -> Result<(usize, usize), String> {
    let rest = text
        .strip_prefix("distinct: ")
        .ok_or_else(|| format!("missing `distinct: ` prefix in {text:?}"))?;
    let (distinct_str, mult_str) = rest
        .split_once("; with multiplicity: ")
        .ok_or_else(|| format!("missing `; with multiplicity: ` in {text:?}"))?;
    let distinct = parse_canonical_usize(distinct_str, "distinct count")?;
    let with_multiplicity = parse_canonical_usize(mult_str, "multiplicity count")?;
    Ok((distinct, with_multiplicity))
}

/// Parses the `roots` single-line ASCII display grammar into structured entries.
fn parse_roots_display(
    text: &str,
    variable: &str,
    c: &mut Context,
) -> Result<Vec<ParsedRootEntry>, String> {
    if text == "[]" {
        return Ok(Vec::new());
    }
    let ring = PolynomialRing::new(Rationals, variable, c)
        .map_err(|e| format!("invalid variable {variable:?}: {e}"))?;
    let parts: Vec<&str> = text.split("; ").collect();
    if !parts.len().is_multiple_of(2) || parts.is_empty() {
        return Err(format!("malformed roots display {text:?}"));
    }
    let mut entries = Vec::with_capacity(parts.len() / 2);
    for pair in parts.as_chunks::<2>().0 {
        let value_part = pair[0];
        let mult_str = pair[1]
            .strip_prefix("multiplicity: ")
            .ok_or_else(|| format!("missing `multiplicity: ` in {:?}", pair[1]))?;
        let mult = mult_str
            .parse::<u64>()
            .map_err(|_| format!("invalid multiplicity {mult_str:?}"))?;
        if mult == 0 {
            return Err(format!("zero multiplicity in {text:?}"));
        }
        if let Some(inner) = value_part.strip_prefix("root(") {
            let inner = inner
                .strip_suffix(')')
                .ok_or_else(|| format!("missing closing `)` in {value_part:?}"))?;
            let (poly_str, interval_str) = inner
                .rsplit_once(", (")
                .ok_or_else(|| format!("missing `, (` interval in {value_part:?}"))?;
            let interval_inner = interval_str
                .strip_suffix(')')
                .ok_or_else(|| format!("missing interval `)` in {value_part:?}"))?;
            let (lower_str, upper_str) = interval_inner
                .split_once(", ")
                .ok_or_else(|| format!("missing `, ` in interval {interval_inner:?}"))?;
            let poly_term =
                parse(poly_str, c).map_err(|e| format!("bad polynomial {poly_str:?}: {e}"))?;
            let poly = ring
                .expand(&poly_term, c)
                .map_err(|e| format!("non-polynomial {poly_str:?}: {e}"))?;
            let lower = parse_rational_text(lower_str, c)?;
            let upper = parse_rational_text(upper_str, c)?;
            if lower
                .compare(&upper, c)
                .map_err(|e| format!("interval compare failed: {e}"))?
                != std::cmp::Ordering::Less
            {
                return Err(format!("open interval not ordered in {value_part:?}"));
            }
            entries.push(ParsedRootEntry::Irrational(poly, lower, upper, mult));
        } else {
            let r = parse_rational_text(value_part, c)?;
            entries.push(ParsedRootEntry::Rational(r, mult));
        }
    }
    Ok(entries)
}

#[test]
fn roots_and_root_count_display_deterministically_and_charge_output_bytes() {
    let pairs = [
        (
            Request::new("roots", "x", "x^2 + 1"),
            Request::new("roots", "x", "1 + x^2"),
        ),
        (
            Request::new("roots", "x", "(x - 1)*(x + 2)"),
            Request::new("roots", "x", "x^2 + x - 2"),
        ),
        (
            Request::new("roots", "x", "(x^2 - 2)*(x - 1)"),
            Request::new("roots", "x", "(x - 1)*(x^2 - 2)"),
        ),
        (
            Request::new("roots", "t", "(t^2 - 2)^2*(t - 1)"),
            Request::new("roots", "t", "(t - 1)*(t^2 - 2)^2"),
        ),
        (
            Request::new("refine", "x", "x^2 - 2").with_operand("width", "1/100"),
            Request::new("refine", "x", "-2 + x^2").with_operand("width", "1/100"),
        ),
        (
            Request::new("count-roots", "x", "(x - 1)^2*(x + 1)")
                .with_operand("lower", "-1")
                .with_operand("upper", "1"),
            Request::new("count-roots", "x", "(x^2 - 1)*(x - 1)")
                .with_operand("upper", "1")
                .with_operand("lower", "-1"),
        ),
        (
            Request::new("count-roots", "x", "x^2 - 2"),
            Request::new("count-roots", "x", "-2 + x^2"),
        ),
    ];

    for (req_a, req_b) in pairs {
        let (out_a, _) = run(&req_a, Limits::new());
        let (out_b, _) = run(&req_b, Limits::new());

        let display_of = |outcome: &Outcome, ctx: &mut Context| match outcome.result() {
            Ok(Settled::Value(Answer::Roots(r))) => r.format_display(ctx),
            Ok(Settled::Value(Answer::RootCount(rc))) => rc.format_display(ctx),
            other => panic!("unexpected answer: {other:?}"),
        };

        let c1 = &mut context(Limits::new());
        let text1 = display_of(&out_a, c1).unwrap();
        assert_eq!(c1.output_used(), text1.len() as u64);
        assert!(
            text1.bytes().all(|b| (0x20..0x7f).contains(&b)),
            "{text1:?}"
        );

        let c2 = &mut context(Limits::new());
        let text2 = display_of(&out_a, c2).unwrap();
        assert_eq!(text1, text2);

        // Repeated calls on the same context accumulate charge_output bytes.
        let text1_again = display_of(&out_a, c1).unwrap();
        assert_eq!(text1_again, text1);
        assert_eq!(c1.output_used(), 2 * text1.len() as u64);

        let c3 = &mut context(Limits::new());
        let text3 = display_of(&out_b, c3).unwrap();
        assert_eq!(text1, text3);

        let text_len = text1.len() as u64;
        let exact = &mut context(Limits::new().with_max_output_bytes(text_len));
        assert_eq!(display_of(&out_a, exact).unwrap(), text1);
        for allowed in [0, text_len / 2, text_len - 1] {
            let small = &mut context(Limits::new().with_max_output_bytes(allowed));
            let retained_before = small.retained();
            let err = display_of(&out_a, small).unwrap_err();
            assert_limit(&err, LimitField::OutputBytes);
            assert!(small.output_used() <= allowed);
            assert_eq!(small.retained(), retained_before);
        }

        let c_line = &mut context(Limits::new());
        let full_line = serialize(&out_a, c_line).unwrap();
        assert_eq!(c_line.output_used(), full_line.len() as u64);
        let full_line_again = serialize(&out_a, c_line).unwrap();
        assert_eq!(full_line_again, full_line);
        assert_eq!(c_line.output_used(), 2 * full_line.len() as u64);
        assert_eq!(
            serialize(&out_b, &mut context(Limits::new())).unwrap(),
            full_line
        );

        let line_len = full_line.len() as u64;
        assert_eq!(
            serialize(
                &out_a,
                &mut context(Limits::new().with_max_output_bytes(line_len))
            )
            .unwrap(),
            full_line
        );
        let below = &mut context(Limits::new().with_max_output_bytes(line_len - 1));
        let retained_before = below.retained();
        let err = serialize(&out_a, below).unwrap_err();
        assert_limit(&err, LimitField::OutputBytes);
        assert!(below.output_used() < line_len);
        assert_eq!(below.retained(), retained_before);

        let probe = CountingProbe::never();
        let counted_ctx = &mut observed(Limits::new(), FakeClock::at(0), &probe);
        serialize(&out_a, counted_ctx).unwrap();
        let line_points = probe.polls();
        for k in 0..line_points {
            let p = CountingProbe::after(k);
            let c_cancel = &mut observed(Limits::new(), FakeClock::at(0), &p);
            let err = serialize(&out_a, c_cancel).unwrap_err();
            assert_eq!(err.kind(), ErrorKind::Cancelled, "poll {k}");
            assert!(c_cancel.output_used() < line_len);
        }
    }
}

#[test]
fn roots_and_root_count_display_grammar_parses_back() {
    let c = &mut context(wide());
    let serialized_display = |outcome: &Outcome, ctx: &mut Context| -> String {
        let line_bytes = serialize(outcome, ctx).unwrap();
        let line_str = std::str::from_utf8(&line_bytes).unwrap();
        assert_shape(line_str, outcome);
        fields(line_str)[5].to_owned()
    };

    for req in [
        Request::new("roots", "x", "x^2 + 1"),
        Request::new("roots", "x", "5"),
        Request::new("roots", "x", "x - 3/2"),
        Request::new("roots", "x", "(x + 1/2)^2*(x - 3)"),
        Request::new("roots", "x", "(x^2 - 2)*(x^2 - 3)"),
        Request::new("roots", "x", "(x^2 - 2)*(x - 1)"),
        Request::new("roots", "t", "(t^2 - 2)^2*(t - 1)"),
        Request::new("refine", "x", "x^2 - 2").with_operand("width", "1/1000"),
    ] {
        let (out, _) = run(&req, Limits::new());
        let expected = roots_value(&out);
        let line_text = serialized_display(&out, c);
        assert_eq!(line_text, expected.format_display(c).unwrap());
        let parsed = parse_roots_display(&line_text, expected.variable(), c).unwrap();
        assert_eq!(parsed.len(), expected.roots().len(), "{line_text}");
        for (entry, root) in parsed.iter().zip(expected.roots()) {
            match (entry, root.defining_polynomial()) {
                (ParsedRootEntry::Rational(r, m), None) => {
                    assert_eq!(Some(r), root.rational(), "{line_text}");
                    assert_eq!(*m, root.multiplicity(), "{line_text}");
                }
                (ParsedRootEntry::Irrational(poly, l, u, m), Some(exp_poly)) => {
                    assert_poly_same(poly, exp_poly, &line_text);
                    assert_eq!((l, u), root.interval(), "{line_text}");
                    assert_eq!(*m, root.multiplicity(), "{line_text}");
                    let bracket = count_real_roots(poly, Some(l), Some(u), c).unwrap();
                    assert_eq!(bracket.distinct(), 1, "{line_text}");
                }
                other => panic!("entry shape mismatch: {other:?} in {line_text}"),
            }
        }
    }

    for req in [
        Request::new("count-roots", "x", "x^2 + 1"),
        Request::new("count-roots", "x", "x^2 - 2"),
        Request::new("count-roots", "x", "(x - 1)^2*(x + 1)")
            .with_operand("lower", "-1")
            .with_operand("upper", "1"),
        Request::new("count-roots", "t", "t^3 - t").with_operand("lower", "0"),
    ] {
        let (out, _) = run(&req, Limits::new());
        let expected = root_count_value(&out);
        let line_text = serialized_display(&out, c);
        assert_eq!(line_text, expected.format_display(c).unwrap());
        let (d, m) = parse_root_count_display(&line_text).unwrap();
        assert_eq!((d, m), (expected.distinct(), expected.with_multiplicity()));
    }

    assert!(parse_roots_display("", "x", c).is_err());
    assert!(parse_roots_display("1", "x", c).is_err());
    assert!(parse_roots_display("root(-2 + x^2, (0, 1)); multiplicity: 0", "x", c).is_err());
    assert!(parse_root_count_display("distinct: 1").is_err());
    assert!(parse_root_count_display("distinct: +1; with multiplicity: 1").is_err());
    assert!(parse_root_count_display("distinct: 01; with multiplicity: 1").is_err());
    assert!(parse_root_count_display("distinct: 1; with multiplicity: x").is_err());
}

#[test]
fn command_entry_positive_examples_for_roots_count_roots_and_refine() {
    let c = &mut context(wide());

    // `roots`: empty list
    let (outcome, _) = run(&Request::new("roots", "x", "x^2 + 1"), Limits::new());
    let empty = roots_value(&outcome);
    assert!(empty.roots().is_empty());
    assert_eq!(
        (empty.count().distinct(), empty.count().with_multiplicity()),
        (0, 0)
    );
    assert_eq!(empty.completeness(), Completeness::Complete);
    assert_eq!(line(&outcome), "answer\t0\t0\t0\troots\t[]\t-\t-\n");
    assert_shape(&line(&outcome), &outcome);

    // `roots`: rational-only with multiplicities
    let (outcome, _) = run(
        &Request::new("roots", "x", "(2*x + 1)^2*(x - 3)"),
        Limits::new(),
    );
    let rational_only = roots_value(&outcome);
    assert_eq!(rational_only.roots().len(), 2);
    assert_eq!(
        (
            rational_only.count().distinct(),
            rational_only.count().with_multiplicity()
        ),
        (2, 3)
    );
    assert_eq!(
        line(&outcome),
        "answer\t0\t0\t0\troots\t-1/2; multiplicity: 2; 3; multiplicity: 1\t-\t-\n"
    );
    assert_shape(&line(&outcome), &outcome);

    // `roots`: mixed rational and irrational with custom variable
    let (outcome, _) = run(
        &Request::new("roots", "t", "(t^2 - 2)^2*(t - 1)"),
        Limits::new(),
    );
    let mixed = roots_value(&outcome);
    assert_eq!(mixed.variable(), "t");
    assert_eq!(
        (mixed.count().distinct(), mixed.count().with_multiplicity()),
        (3, 5)
    );
    assert_eq!(mixed.roots()[1].rational(), Some(&Rational::from(1_i64)));
    assert_eq!(mixed.roots()[1].multiplicity(), 1);
    let text = line(&outcome);
    assert_shape(&text, &outcome);
    let parsed = parse_roots_display(fields(&text)[5], "t", c).unwrap();
    assert_eq!(parsed.len(), 3);

    // `count-roots`: closed interval
    let (outcome, _) = run(
        &Request::new("count-roots", "x", "(x - 1)^2*(x + 1)")
            .with_operand("lower", "-1")
            .with_operand("upper", "1"),
        Limits::new(),
    );
    let closed = root_count_value(&outcome);
    assert_eq!((closed.distinct(), closed.with_multiplicity()), (2, 3));
    assert_eq!(
        line(&outcome),
        "answer\t0\t0\t0\troot-count\tdistinct: 2; with multiplicity: 3\t-\t-\n"
    );
    assert_shape(&line(&outcome), &outcome);

    // `count-roots`: point interval [1, 1]
    let (outcome, _) = run(
        &Request::new("count-roots", "x", "(x - 1)^2*(x + 1)")
            .with_operand("lower", "1")
            .with_operand("upper", "1"),
        Limits::new(),
    );
    let point = root_count_value(&outcome);
    assert_eq!((point.distinct(), point.with_multiplicity()), (1, 2));
    assert_eq!(
        line(&outcome),
        "answer\t0\t0\t0\troot-count\tdistinct: 1; with multiplicity: 2\t-\t-\n"
    );
    assert_shape(&line(&outcome), &outcome);

    // `count-roots`: upper bound omitted
    let (outcome, _) = run(
        &Request::new("count-roots", "t", "t^3 - t").with_operand("lower", "0"),
        Limits::new(),
    );
    let lower_only = root_count_value(&outcome);
    assert_eq!(
        (lower_only.distinct(), lower_only.with_multiplicity()),
        (2, 2)
    );
    assert_eq!(
        line(&outcome),
        "answer\t0\t0\t0\troot-count\tdistinct: 2; with multiplicity: 2\t-\t-\n"
    );
    assert_shape(&line(&outcome), &outcome);

    // `count-roots`: lower bound omitted
    let (outcome, _) = run(
        &Request::new("count-roots", "t", "t^3 - t").with_operand("upper", "0"),
        Limits::new(),
    );
    let upper_only = root_count_value(&outcome);
    assert_eq!(
        (upper_only.distinct(), upper_only.with_multiplicity()),
        (2, 2)
    );
    assert_shape(&line(&outcome), &outcome);

    // `count-roots`: both bounds omitted
    let (outcome, _) = run(&Request::new("count-roots", "x", "x^2 - 2"), Limits::new());
    let unbounded = root_count_value(&outcome);
    assert_eq!(
        (unbounded.distinct(), unbounded.with_multiplicity()),
        (2, 2)
    );
    assert_eq!(
        line(&outcome),
        "answer\t0\t0\t0\troot-count\tdistinct: 2; with multiplicity: 2\t-\t-\n"
    );
    assert_shape(&line(&outcome), &outcome);

    // `refine`: irrational roots within width bound
    let width = parse_rational_text("1/1000", c).unwrap();
    let (outcome, _) = run(
        &Request::new("refine", "x", "x^2 - 2").with_operand("width", "1/1000"),
        Limits::new(),
    );
    let refined = roots_value(&outcome);
    assert_eq!(refined.roots().len(), 2);
    for root in refined.roots() {
        let (l, u) = root.interval();
        let diff = u.subtract(l, c).unwrap();
        assert_ne!(
            diff.compare(&width, c).unwrap(),
            std::cmp::Ordering::Greater
        );
    }
    assert_shape(&line(&outcome), &outcome);

    // `refine`: custom variable `--var t` with mixed rational and irrational roots
    let width_t = parse_rational_text("1/64", c).unwrap();
    let (outcome, _) = run(
        &Request::new("refine", "t", "(t^2 - 2)*(t - 1)").with_operand("width", "1/64"),
        Limits::new(),
    );
    let refined_t = roots_value(&outcome);
    assert_eq!(refined_t.variable(), "t");
    assert_eq!(refined_t.roots().len(), 3);
    assert_eq!(
        refined_t.roots()[1].rational(),
        Some(&Rational::from(1_i64))
    );
    for root in refined_t.roots() {
        let (l, u) = root.interval();
        let diff = u.subtract(l, c).unwrap();
        assert_ne!(
            diff.compare(&width_t, c).unwrap(),
            std::cmp::Ordering::Greater
        );
    }
    assert_shape(&line(&outcome), &outcome);

    // `refine`: empty root list
    let (outcome, _) = run(
        &Request::new("refine", "x", "x^2 + 1").with_operand("width", "1/10"),
        Limits::new(),
    );
    assert!(roots_value(&outcome).roots().is_empty());
    assert_eq!(line(&outcome), "answer\t0\t0\t0\troots\t[]\t-\t-\n");
    assert_shape(&line(&outcome), &outcome);
}

#[test]
fn command_entry_negative_examples_for_roots_count_roots_and_refine() {
    // Missing required `width` on `refine`.
    let (outcome, _) = run(&Request::new("refine", "x", "x^2 - 2"), Limits::new());
    let err = error(&outcome);
    assert_fault(err, FaultKind::Syntax, None);
    assert!(err.frames().is_empty());
    assert!(err.message().ends_with("width"), "{}", err.message());

    // Unknown roles across all three commands.
    for (req, expected_index) in [
        (
            Request::new("roots", "x", "x").with_operand("extra", "1"),
            1,
        ),
        (
            Request::new("count-roots", "x", "x").with_operand("extra", "1"),
            1,
        ),
        (
            Request::new("count-roots", "x", "x")
                .with_operand("lower", "0")
                .with_operand("extra", "1"),
            2,
        ),
        (
            Request::new("refine", "x", "x")
                .with_operand("width", "1")
                .with_operand("extra", "1"),
            2,
        ),
    ] {
        let op = req.operation.as_str();
        let (outcome, _) = run(&req, Limits::new());
        assert_fault(error(&outcome), FaultKind::Unsupported, None);
        assert_eq!(frames(error(&outcome)), [(op, expected_index)]);
    }

    // Duplicate optional and required roles.
    for req in [
        Request::new("count-roots", "x", "x")
            .with_operand("lower", "0")
            .with_operand("lower", "1"),
        Request::new("count-roots", "x", "x")
            .with_operand("upper", "0")
            .with_operand("upper", "1"),
        Request::new("refine", "x", "x")
            .with_operand("width", "1")
            .with_operand("width", "1/2"),
    ] {
        let op = req.operation.as_str();
        let (outcome, _) = run(&req, Limits::new());
        assert_fault(error(&outcome), FaultKind::Syntax, None);
        assert_eq!(frames(error(&outcome)), [(op, 2)]);
    }

    // Reversed bounds on `count-roots` -> InvalidInterval.
    let (outcome, _) = run(
        &Request::new("count-roots", "x", "x")
            .with_operand("lower", "1")
            .with_operand("upper", "-1"),
        Limits::new(),
    );
    assert_fault(error(&outcome), FaultKind::InvalidInterval, None);
    assert_eq!(frames(error(&outcome)), [("count-roots", 0)]);

    // Zero and negative `width` on `refine` -> InvalidInterval.
    for bad_width in ["0", "-1/2"] {
        let (outcome, _) = run(
            &Request::new("refine", "x", "x^2 - 2").with_operand("width", bad_width),
            Limits::new(),
        );
        assert_fault(error(&outcome), FaultKind::InvalidInterval, None);
        assert_eq!(frames(error(&outcome)), [("refine", 0)]);
    }

    // Zero polynomial -> OutsideDomain across `roots`, `count-roots` (including point interval), and `refine`.
    for req in [
        Request::new("roots", "x", "0"),
        Request::new("count-roots", "x", "0"),
        Request::new("count-roots", "x", "0")
            .with_operand("lower", "1")
            .with_operand("upper", "1"),
        Request::new("refine", "x", "0").with_operand("width", "1"),
    ] {
        let op = req.operation.as_str();
        let (outcome, _) = run(&req, Limits::new());
        assert_fault(error(&outcome), FaultKind::OutsideDomain, None);
        assert_eq!(frames(error(&outcome)), [(op, 0)]);
    }

    // Operand-0 expansion and syntax faults across all three commands.
    for op in ["roots", "count-roots", "refine"] {
        let make_req = |input: &str| {
            if op == "refine" {
                Request::new(op, "x", input).with_operand("width", "1")
            } else {
                Request::new(op, "x", input)
            }
        };
        for (bad_input, expected_fault, expected_span) in [
            ("y", FaultKind::UnknownSymbol, None),
            ("x/x", FaultKind::NotPolynomial, None),
            ("1/x", FaultKind::NotPolynomial, None),
            ("x^(-1)", FaultKind::NotPolynomial, None),
            ("x^(1/2)", FaultKind::NonIntegerExponent, Span::new(2, 7)),
            ("", FaultKind::Syntax, Span::new(0, 0)),
            ("(", FaultKind::Syntax, Span::new(1, 1)),
        ] {
            let (outcome, _) = run(&make_req(bad_input), Limits::new());
            assert_fault(error(&outcome), expected_fault, expected_span);
            assert_eq!(frames(error(&outcome)), [(op, 0)], "{op}: {bad_input}");
        }

        // Invalid variable fails before operand reading, with no cause frame.
        let make_var_req = |var: &str| {
            if op == "refine" {
                Request::new(op, var, "x").with_operand("width", "1")
            } else {
                Request::new(op, var, "x")
            }
        };
        let (outcome, _) = run(&make_var_req("1x"), Limits::new());
        assert_fault(error(&outcome), FaultKind::Syntax, None);
        assert!(error(&outcome).frames().is_empty(), "{op}");

        let (outcome, _) = run(&make_var_req("pi"), Limits::new());
        assert_fault(error(&outcome), FaultKind::Unsupported, None);
        assert!(error(&outcome).frames().is_empty(), "{op}");
    }

    // `UnknownSymbol` and `Syntax` inside role operands (`lower`, `upper`, `width`) carry operand index frames.
    for (req, expected_fault, expected_span, expected_index) in [
        (
            Request::new("count-roots", "x", "x").with_operand("lower", "y"),
            FaultKind::UnknownSymbol,
            None,
            1,
        ),
        (
            Request::new("count-roots", "x", "x").with_operand("lower", "x"),
            FaultKind::UnknownSymbol,
            None,
            1,
        ),
        (
            Request::new("count-roots", "x", "x").with_operand("upper", "y"),
            FaultKind::UnknownSymbol,
            None,
            1,
        ),
        (
            Request::new("count-roots", "x", "x")
                .with_operand("lower", "0")
                .with_operand("upper", "y"),
            FaultKind::UnknownSymbol,
            None,
            2,
        ),
        (
            Request::new("refine", "x", "x").with_operand("width", "y"),
            FaultKind::UnknownSymbol,
            None,
            1,
        ),
        (
            Request::new("refine", "x", "x").with_operand("width", "x"),
            FaultKind::UnknownSymbol,
            None,
            1,
        ),
        (
            Request::new("count-roots", "x", "x").with_operand("lower", ""),
            FaultKind::Syntax,
            Span::new(0, 0),
            1,
        ),
        (
            Request::new("count-roots", "x", "x")
                .with_operand("lower", "0")
                .with_operand("upper", "("),
            FaultKind::Syntax,
            Span::new(1, 1),
            2,
        ),
        (
            Request::new("count-roots", "x", "x")
                .with_operand("upper", "0")
                .with_operand("lower", "a"),
            FaultKind::UnknownSymbol,
            None,
            2,
        ),
        (
            Request::new("count-roots", "x", "x")
                .with_operand("upper", "b")
                .with_operand("lower", "a"),
            FaultKind::UnknownSymbol,
            None,
            2,
        ),
        (
            Request::new("refine", "x", "x").with_operand("width", " "),
            FaultKind::Syntax,
            Span::new(1, 1),
            1,
        ),
    ] {
        let op = req.operation.as_str();
        let (outcome, _) = run(&req, Limits::new());
        assert_fault(error(&outcome), expected_fault, expected_span);
        assert_eq!(frames(error(&outcome)), [(op, expected_index)]);
        let serialized = line(&outcome);
        assert!(serialized.starts_with("error-at\t"), "{serialized}");
        assert!(
            serialized.ends_with(&format!("\t{expected_index}\n")),
            "{serialized}"
        );
    }
}

fn function_value(outcome: &Outcome) -> &FunctionValue {
    match outcome.result() {
        Ok(Settled::Value(Answer::FunctionValue(fv))) => fv,
        other => panic!("expected Answer::FunctionValue, got {other:?}"),
    }
}

fn fallback_bound() -> usize {
    let bounds: Vec<usize> = CONTRACT
        .split("$B = ")
        .skip(1)
        .filter_map(|after| {
            let (token, _) = after.split_once('$')?;
            token.parse().ok()
        })
        .collect();
    assert!(!bounds.is_empty(), "command contract states numeric $B");
    assert!(
        bounds.windows(2).all(|pair| pair[0] == pair[1]),
        "{bounds:?}"
    );
    bounds[0]
}

#[test]
fn eleven_functions_construct_via_library_and_fexpr() {
    let c = &mut context(Limits::new());
    let empty = Assumptions::new();
    let x_real = parse_scope("x: real", c).unwrap();

    let cases = [
        ("sin(x)", "sin(x)", "true"),
        ("cos(x)", "cos(x)", "true"),
        ("tan(x)", "tan(x)", "cos(x) != 0"),
        ("asin(x)", "asin(x)", "and(x <= 1, x >= -1, is_real(x))"),
        ("acos(x)", "acos(x)", "and(x <= 1, x >= -1, is_real(x))"),
        ("atan(x)", "atan(x)", "is_real(x)"),
        ("exp(x)", "exp(x)", "true"),
        ("log(x)", "log(x)", "x != 0"),
        ("sqrt(x)", "sqrt(x)", "true"),
        ("rootn(x, 3)", "rootn(x, 3)", "true"),
        ("rootn(x, 1 + 2)", "rootn(x, 3)", "true"),
        ("rootn(x, n)", "rootn(x, n)", "and(n >= 1, is_integer(n))"),
        ("abs(x)", "abs(x)", "true"),
    ];

    for (src, expected_term, expected_cond) in cases {
        let lib_fv = FunctionValue::parse(src, empty.clone(), c)
            .unwrap_or_else(|e| panic!("library parse failed for `{src}`: {e}"));
        let (outcome, _) = run(&Request::new("fexpr", "", src), Limits::new());
        let cmd_fv = function_value(&outcome);
        assert!(
            cmd_fv.equals(&lib_fv, c).unwrap(),
            "library vs fexpr mismatch for `{src}`"
        );
        assert!(is(cmd_fv.term(), expected_term), "{src}");
        let exp_c = parse_condition(expected_cond, c).unwrap();
        assert!(cmd_fv.condition().equals(&exp_c, c).unwrap(), "{src}");
        assert!(cmd_fv.assumptions().is_empty(), "{src}");

        let serialized = line(&outcome);
        let cols = fields(&serialized);
        assert_eq!(cols.len(), 8, "{src}: {serialized}");
        assert_eq!(cols[0], "answer");
        assert_eq!(cols[4], "function-value");
        assert_eq!(cols[7], "-");
        assert_shape(&serialized, &outcome);

        // With explicit `scope`, `fexpr` preserves scope as premise without rewriting.
        let lib_scoped = FunctionValue::parse(src, x_real.clone(), c).unwrap();
        let (scoped_outcome, _) = run(
            &Request::new("fexpr", "", src).with_operand("scope", "x: real"),
            Limits::new(),
        );
        let cmd_scoped = function_value(&scoped_outcome);
        assert!(cmd_scoped.equals(&lib_scoped, c).unwrap(), "scoped `{src}`");
        assert_eq!(cmd_scoped.assumptions(), &x_real, "scoped `{src}`");
        let scoped_line = line(&scoped_outcome);
        let scoped_cols = fields(&scoped_line);
        assert_eq!(scoped_cols.len(), 8);
        assert_eq!(scoped_cols[7], "x: real");
    }
}

#[test]
fn six_restricted_domain_functions_and_rootn_degree_negatives() {
    let c = &mut context(Limits::new());
    let empty = Assumptions::new();

    // All six restricted-domain functions reject exact out-of-domain inputs via
    // both library `FunctionValue::parse` and `fexpr`.
    for src in [
        "tan(pi/2)",
        "tan(3*pi/2)",
        "asin(2)",
        "asin(pi)",
        "asin(i)",
        "acos(-2)",
        "acos(pi)",
        "acos(i)",
        "atan(i)",
        "atan(2*i)",
        "log(0)",
        "log(0*x^(-1))",
        "rootn(x, 0)",
    ] {
        let lib_err = FunctionValue::parse(src, empty.clone(), c).unwrap_err();
        assert_eq!(
            lib_err.kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain),
            "library `{src}`: {lib_err}"
        );
        assert!(lib_err.span().is_some(), "library `{src}` span");

        let (outcome, _) = run(&Request::new("fexpr", "", src), Limits::new());
        let cmd_err = error(&outcome);
        assert_eq!(
            cmd_err.kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain),
            "fexpr `{src}`: {cmd_err}"
        );
        assert!(cmd_err.span().is_some(), "fexpr `{src}` span");
        assert_eq!(frames(cmd_err), [("fexpr", 0)], "fexpr `{src}` frames");
    }

    // `rootn` degree negatives by value category: non-positive, non-integer,
    // `pi`, `i` -> `OutsideDomain`; exceeding `max_exponent` -> `ResourceLimit`.
    for deg in ["0", "-1", "-5", "2.5", "1/2", "pi", "i"] {
        let src = format!("rootn(x, {deg})");
        let lib_err = FunctionValue::parse(&src, empty.clone(), c).unwrap_err();
        assert_eq!(
            lib_err.kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain),
            "library `{src}`: {lib_err}"
        );
        assert!(lib_err.span().is_some(), "library `{src}` span");

        let (outcome, _) = run(&Request::new("fexpr", "", &src), Limits::new());
        let cmd_err = error(&outcome);
        assert_eq!(
            cmd_err.kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain),
            "fexpr `{src}`: {cmd_err}"
        );
        assert!(cmd_err.span().is_some(), "fexpr `{src}` span");
        assert_eq!(frames(cmd_err), [("fexpr", 0)], "fexpr `{src}` frames");
    }

    let lib_exp_err = FunctionValue::parse("rootn(x, 4097)", empty, c).unwrap_err();
    assert_limit(&lib_exp_err, LimitField::Exponent);
    assert!(lib_exp_err.span().is_some());

    let (outcome, _) = run(&Request::new("fexpr", "", "rootn(x, 4097)"), Limits::new());
    let cmd_exp_err = error(&outcome);
    assert_limit(cmd_exp_err, LimitField::Exponent);
    assert!(cmd_exp_err.span().is_some());
    assert_eq!(frames(cmd_exp_err), [("fexpr", 0)]);
}

#[test]
fn five_total_domain_functions_have_negative_examples() {
    let c = &mut context(Limits::new());
    let empty = Assumptions::new();

    for src in ["sin(x, y)", "cos()", "exp(1, 2)", "sqrt(x, 2)", "abs(x, y)"] {
        let lib_err = FunctionValue::parse(src, empty.clone(), c).unwrap_err();
        assert_eq!(
            lib_err.kind(),
            ErrorKind::Fault(FaultKind::Syntax),
            "library `{src}`: {lib_err}"
        );
        assert!(lib_err.span().is_some(), "library `{src}` span");

        let (outcome, _) = run(&Request::new("fexpr", "", src), Limits::new());
        let cmd_err = error(&outcome);
        assert_eq!(
            cmd_err.kind(),
            ErrorKind::Fault(FaultKind::Syntax),
            "fexpr `{src}`: {cmd_err}"
        );
        assert!(cmd_err.span().is_some(), "fexpr `{src}` span");
        assert_eq!(frames(cmd_err), [("fexpr", 0)], "fexpr `{src}` frames");
    }
}

#[test]
fn simplify_normalizes_only_and_matches_release_0_1_canonical_form() {
    let c = &mut context(Limits::new());

    let cases = [
        ("2*x + 3*x + y", "5*x + y", false),
        ("x/x", "x*x^(-1)", true),
        ("1 + 1/x - 1/x", "1 + 0*x^(-1)", true),
        ("0*x^(-1)", "0*x^(-1)", true),
        ("x^2*x^(-1)", "x^2*x^(-1)", true),
    ];

    for (src, expected_display, expect_neg_power) in cases {
        let (outcome, _) = run(&Request::new("simplify", "x", src), Limits::new());
        let term = value(&outcome);
        let parsed = parse(src, c).unwrap();
        assert!(term.equals(&parsed, c).unwrap(), "{src}");
        assert_eq!(term.has_negative_power(), expect_neg_power, "{src}");
        assert_eq!(term.display(c).unwrap(), expected_display, "{src}");

        let serialized = line(&outcome);
        let cols = fields(&serialized);
        assert_eq!(cols.len(), 5, "{src}: {serialized}");
        assert_eq!(cols[0], "value");
        assert_eq!(cols[4], expected_display);
        assert_shape(&serialized, &outcome);
    }

    // `simplify` ignores `variable` completely, even empty, malformed, or reserved.
    for var in ["", "1x", "pi", "i", "undefined"] {
        let (outcome, _) = run(
            &Request::new("simplify", var, "2*x + 3*x + y"),
            Limits::new(),
        );
        assert!(is(value(&outcome), "5*x + y"), "var={var:?}");
    }
}

#[test]
fn eval_handles_constants_calls_and_closed_formal_nodes() {
    // Positives: constants, closed calls, lazy `piecewise`, and closed formal nodes.
    let positives = [
        ("i^3", "-i"),
        ("sin(1)", "sin(1)"),
        ("sqrt(2)", "sqrt(2)"),
        ("piecewise(true, 7, 1/0)", "7"),
        ("substitute(x^2, x = 2)", "substitute(x^2, x = 2)"),
        (
            "substitute(x + y, x = 2, y = pi)",
            "substitute(x + y, x = 2, y = pi)",
        ),
        ("piecewise(pi > 0, 1, 2)", "piecewise(pi > 0, 1, 2)"),
        ("derivative(pi, x, 1)", "derivative(pi, x, 1)"),
    ];
    for (src, expected) in positives {
        let (outcome, _) = run(&Request::new("eval", "", src), Limits::new());
        let term = value(&outcome);
        assert!(is(term, expected), "`{src}` != `{expected}`");
        let serialized = line(&outcome);
        let cols = fields(&serialized);
        assert_eq!(cols.len(), 5, "{src}: {serialized}");
        assert_eq!(cols[0], "value");
        assert_shape(&serialized, &outcome);
    }

    // Negatives: free symbols (including `true` in value position and unbound
    // symbols in `substitute`/`derivative`) fail with `UnknownSymbol` at `("eval", 0)`.
    for src in [
        "sin(x)",
        "substitute(x + y, x = 2)",
        "substitute(x^2, x = y)",
        "derivative(x^2, x, 1)",
        "true",
    ] {
        let (outcome, _) = run(&Request::new("eval", "", src), Limits::new());
        let err = error(&outcome);
        assert_fault(err, FaultKind::UnknownSymbol, None);
        assert_eq!(frames(err), [("eval", 0)], "{src}");
    }

    // Exact out-of-domain call in `eval` fails with `OutsideDomain` at `("eval", 0)`.
    let (outcome, _) = run(&Request::new("eval", "", "log(0)"), Limits::new());
    let err = error(&outcome);
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
    assert!(err.span().is_some());
    assert_eq!(frames(err), [("eval", 0)]);
}

#[test]
fn new_commands_missing_or_bad_operands_do_not_fall_back() {
    // Missing or whitespace-only `input` for `fexpr` and `simplify` fails with
    // `Syntax` at end of input, never falling back.
    for op in ["fexpr", "simplify"] {
        for (input, end) in [("", 0), ("   ", 3)] {
            let (outcome, _) = run(&Request::new(op, "", input), Limits::new());
            let err = error(&outcome);
            assert_fault(err, FaultKind::Syntax, Span::new(end, end));
            assert_eq!(frames(err), [(op, 0)], "{op}: {input:?}");
        }
    }

    // Unknown roles fail with `Unsupported` and `error-at` index.
    for (req, expected_index) in [
        (
            Request::new("fexpr", "", "x").with_operand("extra", "1"),
            1_u64,
        ),
        (
            Request::new("fexpr", "", "x")
                .with_operand("scope", "x: real")
                .with_operand("extra", "1"),
            2,
        ),
        (
            Request::new("simplify", "", "x").with_operand("scope", "x: real"),
            1,
        ),
    ] {
        let op = req.operation.as_str();
        let (outcome, _) = run(&req, Limits::new());
        let err = error(&outcome);
        assert_fault(err, FaultKind::Unsupported, None);
        assert_eq!(frames(err), [(op, expected_index)]);
        let serialized = line(&outcome);
        assert!(serialized.starts_with("error-at\t"), "{serialized}");
        assert!(
            serialized.ends_with(&format!("\t{expected_index}\n")),
            "{serialized}"
        );
    }

    // Duplicate `scope` on `fexpr` fails with `Syntax` and `error-at` index 2.
    let dup = Request::new("fexpr", "", "x")
        .with_operand("scope", "x: real")
        .with_operand("scope", "x: positive");
    let (outcome, _) = run(&dup, Limits::new());
    let err = error(&outcome);
    assert_fault(err, FaultKind::Syntax, None);
    assert_eq!(frames(err), [("fexpr", 2)]);
    let serialized = line(&outcome);
    assert!(serialized.starts_with("error-at\t"), "{serialized}");
    assert!(serialized.ends_with("\t2\n"), "{serialized}");

    // Bad or contradictory `scope` on `fexpr` fails with `error-at` index 1 and span.
    for (bad_scope, expected_fault) in [
        ("", FaultKind::Syntax),
        ("x: unknown_prop", FaultKind::Syntax),
        ("pi: real", FaultKind::Unsupported),
        (
            "x: positive, x: negative",
            FaultKind::ContradictoryAssumptions,
        ),
    ] {
        let req = Request::new("fexpr", "", "x").with_operand("scope", bad_scope);
        let (outcome, _) = run(&req, Limits::new());
        let err = error(&outcome);
        assert_eq!(
            err.kind(),
            ErrorKind::Fault(expected_fault),
            "scope `{bad_scope}`: {err}"
        );
        assert!(err.span().is_some(), "scope `{bad_scope}` lacks span");
        assert_eq!(frames(err), [("fexpr", 1)], "scope `{bad_scope}`");
        let serialized = line(&outcome);
        assert!(serialized.starts_with("error-at\t"), "{serialized}");
        assert!(serialized.ends_with("\t1\n"), "{serialized}");
    }

    // `fexpr` and `simplify` ignore `variable` (even empty or reserved names).
    for op in ["fexpr", "simplify"] {
        for var in ["", "1x", "pi", "i", "undefined"] {
            let (outcome, _) = run(&Request::new(op, var, "x + 1"), Limits::new());
            assert!(outcome.result().is_ok(), "{op} var={var:?}");
        }
    }

    // Reserved variable names (`pi`, `i`, `undefined`) on `expand` and `diff`
    // fail with `Unsupported` without outdated release wording.
    for op in ["expand", "diff"] {
        for var in ["pi", "i", "undefined"] {
            let (outcome, _) = run(&Request::new(op, var, "x"), Limits::new());
            let err = error(&outcome);
            assert_fault(err, FaultKind::Unsupported, None);
            assert!(err.frames().is_empty(), "{op} var={var}");
            assert!(
                !err.message().contains("of a later release"),
                "{op} var={var}: {}",
                err.message()
            );
        }
    }
}

#[test]
fn new_function_expression_value_kinds_display_and_roundtrip() {
    let check_serialize_bounds = |outcome: &Outcome, expected_line: &str| {
        let mut c1 = context(Limits::new());
        let b1 = serialize(outcome, &mut c1).unwrap();
        let mut c2 = context(Limits::new());
        let b2 = serialize(outcome, &mut c2).unwrap();
        assert_eq!(b1, b2, "serialize must be byte-identical across runs");
        assert_eq!(String::from_utf8(b1.clone()).unwrap(), expected_line);
        assert_eq!(c1.output_used(), b1.len() as u64);
        assert_eq!(c2.output_used(), b2.len() as u64);

        let full = b1.len() as u64;
        let mut exact_ctx = context(Limits::new().with_max_output_bytes(full));
        let exact = serialize(outcome, &mut exact_ctx).unwrap();
        assert_eq!(exact, b1);
        assert_eq!(exact_ctx.output_used(), full);

        // Zero, one-below, and field-boundary byte limits reject with no partial output.
        let mut boundary_limits = vec![0_u64, full - 1];
        for (pos, &byte) in b1.iter().enumerate() {
            if byte == b'\t' && (pos as u64) > 0 && (pos as u64) < full {
                boundary_limits.push(pos as u64);
            }
        }
        for limit in boundary_limits {
            let mut short_ctx = context(Limits::new().with_max_output_bytes(limit));
            let err = serialize(outcome, &mut short_ctx).unwrap_err();
            assert_limit(&err, LimitField::OutputBytes);
            assert!(short_ctx.output_used() <= limit);
        }
    };

    let check_term_display_bounds = |term: &Term| -> String {
        let mut c1 = context(Limits::new());
        let t1 = term.display(&mut c1).unwrap();
        let mut c2 = context(Limits::new());
        let t2 = term.display(&mut c2).unwrap();
        assert_eq!(t1, t2);
        assert_eq!(c1.output_used(), t1.len() as u64);

        let full = t1.len() as u64;
        let mut exact_ctx = context(Limits::new().with_max_output_bytes(full));
        assert_eq!(term.display(&mut exact_ctx).unwrap(), t1);
        assert_eq!(exact_ctx.output_used(), full);

        for limit in [0_u64, full - 1] {
            let mut short_ctx = context(Limits::new().with_max_output_bytes(limit));
            let err = term.display(&mut short_ctx).unwrap_err();
            assert_limit(&err, LimitField::OutputBytes);
            assert!(short_ctx.output_used() <= limit);
        }
        t1
    };

    let c = &mut context(Limits::new());

    // 1. `function-value` (`Answer::FunctionValue`): empty scope, non-empty scope,
    // all 14 positive-intersection `Assumptions` masks, multi-symbol order invariance,
    // and full roundtrip via `parse`, `parse_condition`, `parse_scope`, `FunctionValue::new`.
    let (plain_out, _) = run(&Request::new("fexpr", "", "sin(x)"), Limits::new());
    check_serialize_bounds(
        &plain_out,
        "answer\t0\t0\t0\tfunction-value\tsin(x)\ttrue\t-\n",
    );

    let (compound_a, _) = run(
        &Request::new("fexpr", "", "log(x) + tan(y)").with_operand("scope", "y: real, x: positive"),
        Limits::new(),
    );
    let (compound_b, _) = run(
        &Request::new("fexpr", "", "tan(y) + log(x)").with_operand("scope", "x: positive, y: real"),
        Limits::new(),
    );
    let compound_line = line(&compound_a);
    assert_eq!(compound_line, line(&compound_b));
    check_serialize_bounds(&compound_a, &compound_line);
    let cols = fields(&compound_line);
    assert_eq!(cols.len(), 8);
    assert_eq!(cols[4], "function-value");
    assert_eq!(cols[7], "x: positive, y: real");
    let rt_fv = FunctionValue::new(
        parse(cols[5], c).unwrap(),
        parse_condition(cols[6], c).unwrap(),
        parse_scope(cols[7], c).unwrap(),
        c,
    )
    .unwrap();
    assert!(function_value(&compound_a).equals(&rt_fv, c).unwrap());

    let fourteen_masks = [
        ("x: zero", "x: zero"),
        ("x: positive, x: integer", "x: integer, x: positive"),
        ("x: integer, x: positive", "x: integer, x: positive"),
        ("x: nonnegative, x: integer", "x: integer, x: nonnegative"),
        ("x: negative, x: integer", "x: integer, x: negative"),
        ("x: nonpositive, x: integer", "x: integer, x: nonpositive"),
        ("x: nonzero, x: integer", "x: integer, x: nonzero"),
        ("x: integer", "x: integer"),
        ("x: positive", "x: positive"),
        ("x: nonnegative", "x: nonnegative"),
        ("x: negative", "x: negative"),
        ("x: nonpositive", "x: nonpositive"),
        ("x: nonzero, x: real", "x: real, x: nonzero"),
        ("x: real", "x: real"),
        ("x: nonzero", "x: nonzero"),
    ];
    for (scope_in, expected_scope) in fourteen_masks {
        let (out, _) = run(
            &Request::new("fexpr", "", "log(x)").with_operand("scope", scope_in),
            Limits::new(),
        );
        let expected_line =
            format!("answer\t0\t0\t0\tfunction-value\tlog(x)\tx != 0\t{expected_scope}\n");
        check_serialize_bounds(&out, &expected_line);
        let cols = fields(&expected_line);
        let rt_scope = parse_scope(cols[7], c).unwrap();
        assert_eq!(&rt_scope, function_value(&out).assumptions());
    }

    // 2. `condition` (`TermKind::Condition`): truth literals, comparisons
    // (including `(true) == x`), properties, `defined`, `not`, `and`, `or`,
    // and order invariance.
    for src in [
        "true",
        "false",
        "x > 0",
        "x <= 1",
        "(true) == x",
        "is_real(x)",
        "is_positive(x)",
        "is_integer(n)",
        "defined(1/x)",
        "not(x > 0)",
        "and(x != 0, y > 0)",
        "or(x == 1, y < 0)",
    ] {
        let cond = parse_condition(src, c).unwrap();
        assert_eq!(cond.kind(), TermKind::Condition, "{src}");
        let displayed = check_term_display_bounds(&cond);
        let reparsed = parse_condition(&displayed, c).unwrap();
        assert!(cond.equals(&reparsed, c).unwrap(), "{src} -> {displayed}");
    }
    let and_a = parse_condition("and(y > 0, x != 0)", c).unwrap();
    let and_b = parse_condition("and(x != 0, y > 0)", c).unwrap();
    assert_eq!(and_a.display(c).unwrap(), and_b.display(c).unwrap());

    // 3. `piecewise` (`TermKind::Call`, `CallClass::Formal` `piecewise`).
    let (pw_a, _) = run(
        &Request::new("simplify", "", "piecewise(x > 0, x + y, 1)"),
        Limits::new(),
    );
    let (pw_b, _) = run(
        &Request::new("simplify", "", "piecewise(x > 0, y + x, 1)"),
        Limits::new(),
    );
    let pw_line = line(&pw_a);
    assert_eq!(pw_line, line(&pw_b));
    assert_eq!(value(&pw_a).kind(), TermKind::Call);
    assert_eq!(value(&pw_a).call_class(), Some(CallClass::Formal));
    check_serialize_bounds(&pw_a, &pw_line);
    let pw_text = check_term_display_bounds(value(&pw_a));
    assert!(parse(&pw_text, c).unwrap().equals(value(&pw_a), c).unwrap());

    // 4. `formal-call` (`derivative`, `substitute` with multi-binding sorting).
    let (deriv_a, _) = run(
        &Request::new("simplify", "", "derivative(sin(x) + y, x, 2)"),
        Limits::new(),
    );
    let (deriv_b, _) = run(
        &Request::new("simplify", "", "derivative(y + sin(x), x, 2)"),
        Limits::new(),
    );
    let deriv_line = line(&deriv_a);
    assert_eq!(deriv_line, line(&deriv_b));
    assert_eq!(value(&deriv_a).call_class(), Some(CallClass::Formal));
    check_serialize_bounds(&deriv_a, &deriv_line);
    let deriv_text = check_term_display_bounds(value(&deriv_a));
    assert!(
        parse(&deriv_text, c)
            .unwrap()
            .equals(value(&deriv_a), c)
            .unwrap()
    );

    let (sub_a, _) = run(
        &Request::new("simplify", "", "substitute(x + y, y = 2, x = 1)"),
        Limits::new(),
    );
    let (sub_b, _) = run(
        &Request::new("simplify", "", "substitute(y + x, x = 1, y = 2)"),
        Limits::new(),
    );
    let sub_line = line(&sub_a);
    assert_eq!(sub_line, line(&sub_b));
    assert_eq!(value(&sub_a).call_class(), Some(CallClass::Formal));
    check_serialize_bounds(&sub_a, &sub_line);
    let sub_text = check_term_display_bounds(value(&sub_a));
    assert_eq!(sub_text, "substitute(x + y, x = 1, y = 2)");
    assert!(
        parse(&sub_text, c)
            .unwrap()
            .equals(value(&sub_a), c)
            .unwrap()
    );

    // 5. `constant` (`TermKind::Constant`: `pi`, `i`).
    for src in ["pi", "i"] {
        let (out, _) = run(&Request::new("eval", "", src), Limits::new());
        assert_eq!(value(&out).kind(), TermKind::Constant, "{src}");
        check_serialize_bounds(&out, &format!("value\t0\t0\t0\t{src}\n"));
        let text = check_term_display_bounds(value(&out));
        assert!(parse(&text, c).unwrap().equals(value(&out), c).unwrap());
    }
    let (const_a, _) = run(&Request::new("eval", "", "pi + i"), Limits::new());
    let (const_b, _) = run(&Request::new("eval", "", "i + pi"), Limits::new());
    assert_eq!(line(&const_a), line(&const_b));

    // 6. `call` (`TermKind::Call`, `CallClass::Registered`: `sin(x)`, `rootn(x, 3)`).
    for (src_a, src_b) in [
        ("sin(x + y)", "sin(y + x)"),
        ("rootn(x, 3)", "rootn(x, 1 + 2)"),
    ] {
        let (out_a, _) = run(&Request::new("simplify", "", src_a), Limits::new());
        let (out_b, _) = run(&Request::new("simplify", "", src_b), Limits::new());
        let call_line = line(&out_a);
        assert_eq!(call_line, line(&out_b));
        assert_eq!(value(&out_a).kind(), TermKind::Call);
        assert_eq!(value(&out_a).call_class(), Some(CallClass::Registered));
        check_serialize_bounds(&out_a, &call_line);
        let text = check_term_display_bounds(value(&out_a));
        assert!(parse(&text, c).unwrap().equals(value(&out_a), c).unwrap());
    }
}

#[test]
fn deep_1000_level_condition_has_at_most_d_nested_frames() {
    let max_nested = nested_frames();
    let max_fallback = fallback_bound();

    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(move || {
            let raised = Limits::new()
                .with_max_depth(2_048)
                .with_max_work(50_000_000)
                .with_max_nodes(500_000)
                .with_max_storage_bytes(64 << 20)
                .with_max_input_bytes(1 << 20)
                .with_max_output_bytes(1 << 20);

            // 1,000-level nested `not(...)` condition inside `piecewise`.
            let deep_not = format!(
                "piecewise({}x > 0{}, 1, 2)",
                "not(".repeat(1_000),
                ")".repeat(1_000)
            );
            // 1,000-level nested alternating `and`/`or` condition inside `piecewise`.
            let mut deep_bool = String::from("x > 0");
            for level in 0..1_000_usize {
                if level % 2 == 0 {
                    deep_bool = format!("and(x != 0, {deep_bool})");
                } else {
                    deep_bool = format!("or(x < 0, {deep_bool})");
                }
            }
            let deep_and_or = format!("piecewise({deep_bool}, 1, 2)");
            // Failing 1,000-level nested condition with inner `log(0)`.
            let deep_failing = format!(
                "piecewise({}log(0) > 0{}, 1, 2)",
                "not(".repeat(1_000),
                ")".repeat(1_000)
            );

            // Raised `max_depth`: well-defined variants succeed; inner `log(0)` fails
            // cleanly with `OutsideDomain`, nested frames <= d, and fallback line <= B.
            for src in [&deep_not, &deep_and_or] {
                let (outcome, _) = run(&Request::new("fexpr", "", src), raised);
                let _ = function_value(&outcome);
                let mut ser_ctx = context(raised);
                let bytes = serialize(&outcome, &mut ser_ctx).unwrap();
                assert_eq!(bytes.last(), Some(&b'\n'));
            }

            let (fail_out, _) = run(&Request::new("fexpr", "", &deep_failing), raised);
            let fail_err = error(&fail_out);
            assert_eq!(fail_err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
            assert_eq!(frames(fail_err), [("fexpr", 0)]);
            assert!(fail_err.frames().len().saturating_sub(1) <= max_nested);
            let fallback = serialize(&fail_out, &mut context(Limits::new())).unwrap();
            assert!(
                fallback.len() <= max_fallback,
                "fallback {} > {max_fallback}",
                fallback.len()
            );

            // Default `max_depth = 128`: all three variants fail with
            // `ResourceLimit(Field(max_depth))`, nested frames <= d, and fallback <= B.
            let default_depth_limits = Limits::new().with_max_input_bytes(1 << 20);
            for src in [&deep_not, &deep_and_or, &deep_failing] {
                let (outcome, _) = run(&Request::new("fexpr", "", src), default_depth_limits);
                let err = error(&outcome);
                assert_limit(err, LimitField::Depth);
                assert_eq!(frames(err), [("fexpr", 0)]);
                assert!(err.frames().len().saturating_sub(1) <= max_nested);
                let fallback = serialize(&outcome, &mut context(Limits::new())).unwrap();
                assert!(
                    fallback.len() <= max_fallback,
                    "fallback {} > {max_fallback}",
                    fallback.len()
                );
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

// ---------------------------------------------------------------------------
// Complete univariate factorization and partial fractions command entry

fn factorization_value(outcome: &Outcome) -> &Factorization {
    match outcome.result() {
        Ok(Settled::Value(Answer::Factorization(answer))) => answer,
        _ => panic!("expected Answer::Factorization"),
    }
}

fn partial_fractions_value(outcome: &Outcome) -> &PartialFractions {
    match outcome.result() {
        Ok(Settled::Value(Answer::PartialFractions(answer))) => answer,
        _ => panic!("expected Answer::PartialFractions"),
    }
}

fn assert_poly_eq_safe(
    found: &Polynomial<Rationals>,
    expected: &Polynomial<Rationals>,
    label: &str,
) {
    assert!(
        found.degrees() == expected.degrees(),
        "{label}: degree count mismatch ({} vs {})",
        found.degrees().len(),
        expected.degrees().len()
    );
    assert!(
        found.coefficients() == expected.coefficients(),
        "{label}: coefficient mismatch (term_count={})",
        found.coefficients().len()
    );
}

fn parse_poly_in(
    ring: &PolynomialRing<Rationals>,
    source: &str,
    c: &mut Context,
) -> Polynomial<Rationals> {
    let term = parse(source, c).unwrap();
    ring.expand(&term, c).unwrap()
}

/// Finds the byte index in `s` of the `)` matching a leading `(` that was
/// already stripped.
fn matching_close_paren(s: &str) -> Option<usize> {
    let mut depth = 1_usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(idx);
                }
            }
            _ => {}
        }
    }
    None
}

/// Parses the `factorization` display grammar into `(leading, Vec<(factor, multiplicity)>)`,
/// returning only static error labels.
fn parse_factorization_display(
    text: &str,
    variable: &str,
    c: &mut Context,
) -> Result<ParsedSquarefree, &'static str> {
    parse_squarefree_display(text, variable, c).map_err(|_| "invalid factorization display")
}

/// Parsed partial fraction decomposition: `(polynomial, Vec<(numerator, denominator_base, power)>)`.
type ParsedPartialFractions = (
    Polynomial<Rationals>,
    Vec<(Polynomial<Rationals>, Polynomial<Rationals>, u64)>,
);

/// Parses the `partial-fractions` single-line ASCII display grammar:
/// `"polynomial: <q>; terms: none"` or
/// `"polynomial: <q>; terms: (<n_1>)/(<b_1>)^<e_1>, ..."`.
fn parse_partial_fractions_display(
    text: &str,
    variable: &str,
    c: &mut Context,
) -> Result<ParsedPartialFractions, &'static str> {
    let ring = PolynomialRing::new(Rationals, variable, c).map_err(|_| "invalid variable")?;
    let rest = text
        .strip_prefix("polynomial: ")
        .ok_or("missing polynomial prefix")?;
    let (poly_str, terms_str) = rest
        .split_once("; terms: ")
        .ok_or("missing terms separator")?;
    let poly_term = parse(poly_str, c).map_err(|_| "invalid polynomial term")?;
    let poly = ring
        .expand(&poly_term, c)
        .map_err(|_| "non-polynomial part")?;
    if terms_str == "none" {
        return Ok((poly, Vec::new()));
    }
    if terms_str.is_empty() {
        return Err("empty terms section");
    }
    let mut parsed_terms = Vec::new();
    for item in terms_str.split(", ") {
        let after_num_open = item
            .strip_prefix('(')
            .ok_or("missing numerator open paren")?;
        let num_close = matching_close_paren(after_num_open).ok_or("unclosed numerator paren")?;
        let num_str = &after_num_open[..num_close];
        let after_num = &after_num_open[num_close + 1..];
        let after_den_open = after_num
            .strip_prefix("/(")
            .ok_or("missing denominator separator")?;
        let den_close = matching_close_paren(after_den_open).ok_or("unclosed denominator paren")?;
        let base_str = &after_den_open[..den_close];
        let tail = &after_den_open[den_close + 1..];
        let power_str = tail.strip_prefix('^').ok_or("missing power caret")?;
        let power: u64 = power_str.parse().map_err(|_| "invalid power")?;
        if power == 0 {
            return Err("zero power");
        }
        let num_term = parse(num_str, c).map_err(|_| "invalid term numerator")?;
        let num_poly = ring
            .expand(&num_term, c)
            .map_err(|_| "non-polynomial numerator")?;
        let base_term = parse(base_str, c).map_err(|_| "invalid denominator base")?;
        let base_poly = ring
            .expand(&base_term, c)
            .map_err(|_| "non-polynomial denominator base")?;
        parsed_terms.push((num_poly, base_poly, power));
    }
    Ok((poly, parsed_terms))
}

/// Parses the `rational-function` single-line ASCII display grammar:
/// bare `<term-text>` (unit denominator) or `"(<num>)/(<den>)"`.
fn parse_rational_function_display(
    text: &str,
    variable: &str,
    c: &mut Context,
) -> Result<(Polynomial<Rationals>, Polynomial<Rationals>), &'static str> {
    if text.is_empty() {
        return Err("empty rational-function display");
    }
    let ring = PolynomialRing::new(Rationals, variable, c).map_err(|_| "invalid variable")?;
    if let Some(after_open) = text.strip_prefix('(') {
        let num_close = matching_close_paren(after_open).ok_or("unclosed numerator paren")?;
        let after_num = &after_open[num_close + 1..];
        if let Some(after_slash_open) = after_num.strip_prefix("/(") {
            let den_close =
                matching_close_paren(after_slash_open).ok_or("unclosed denominator paren")?;
            if den_close + 1 != after_slash_open.len() {
                return Err("trailing characters after denominator");
            }
            let num_str = &after_open[..num_close];
            let den_str = &after_slash_open[..den_close];
            let num_term = parse(num_str, c).map_err(|_| "invalid numerator")?;
            let den_term = parse(den_str, c).map_err(|_| "invalid denominator")?;
            let num_poly = ring
                .expand(&num_term, c)
                .map_err(|_| "non-polynomial numerator")?;
            let den_poly = ring
                .expand(&den_term, c)
                .map_err(|_| "non-polynomial denominator")?;
            if den_poly.is_zero() {
                return Err("zero denominator");
            }
            return Ok((num_poly, den_poly));
        }
        if !after_num.is_empty() {
            return Err("unexpected trailing characters after parenthesized term");
        }
    }
    let term = parse(text, c).map_err(|_| "invalid bare rational-function term")?;
    let num_poly = ring
        .expand(&term, c)
        .map_err(|_| "non-polynomial bare rational-function term")?;
    let one = ring.one(c).map_err(|_| "failed to construct unit")?;
    Ok((num_poly, one))
}

#[test]
fn command_entry_positive_examples_for_factor_and_apart() {
    struct FactorPositiveCase {
        variable: &'static str,
        input: &'static str,
        versions: (u64, u64, u64),
        expected_lead: &'static str,
        expected_count: usize,
        expected_line: &'static str,
    }

    struct ApartPositiveCase {
        variable: &'static str,
        input: &'static str,
        versions: (u64, u64, u64),
        expected_terms: usize,
        expected_conds: usize,
        expected_display: &'static str,
        expected_cond_col: &'static str,
    }

    let check_ctx = &mut context(wide());

    // 1. Positive `factor` examples: default variable `x`, non-default `--var t`,
    //    zero, rational constant, repeated non-monic, and irreducible quartic.
    let factor_cases = [
        FactorPositiveCase {
            variable: "x",
            input: "x^2 - 1",
            versions: (0, 0, 0),
            expected_lead: "1",
            expected_count: 2,
            expected_line: "answer\t0\t0\t0\tfactorization\t(-1 + x)*(1 + x)\t-\t-\n",
        },
        FactorPositiveCase {
            variable: "t",
            input: "t^4 - 1",
            versions: (3, 2, 1),
            expected_lead: "1",
            expected_count: 3,
            expected_line: "answer\t3\t2\t1\tfactorization\t(-1 + t)*(1 + t)*(1 + t^2)\t-\t-\n",
        },
        FactorPositiveCase {
            variable: "x",
            input: "0",
            versions: (0, 0, 0),
            expected_lead: "0",
            expected_count: 0,
            expected_line: "answer\t0\t0\t0\tfactorization\t0\t-\t-\n",
        },
        FactorPositiveCase {
            variable: "x",
            input: "-7/3",
            versions: (0, 0, 0),
            expected_lead: "-7/3",
            expected_count: 0,
            expected_line: "answer\t0\t0\t0\tfactorization\t-7/3\t-\t-\n",
        },
        FactorPositiveCase {
            variable: "x",
            input: "(2*x + 1)^2*(3*x - 2)^3",
            versions: (0, 0, 0),
            expected_lead: "108",
            expected_count: 2,
            expected_line: "answer\t0\t0\t0\tfactorization\t108*(-2/3 + x)^3*(1/2 + x)^2\t-\t-\n",
        },
        FactorPositiveCase {
            variable: "x",
            input: "x^4 - 10*x^2 + 1",
            versions: (0, 0, 0),
            expected_lead: "1",
            expected_count: 1,
            expected_line: "answer\t0\t0\t0\tfactorization\t1 - 10*x^2 + x^4\t-\t-\n",
        },
    ];

    for case in &factor_cases {
        let (iv, cv, sv) = case.versions;
        let request = Request::new("factor", case.variable, case.input)
            .with_input_version(iv)
            .with_context_version(cv)
            .with_settings_version(sv);
        let mut ctx = context(Limits::new());
        let outcome = execute(&request, &mut ctx);
        assert_eq!(
            ctx.retained(),
            Storage::ZERO,
            "factor retained after execute"
        );
        assert_eq!(
            (
                outcome.input_version(),
                outcome.context_version(),
                outcome.settings_version()
            ),
            (iv, cv, sv)
        );
        let fac = factorization_value(&outcome);
        assert!(fac.variable() == case.variable, "factor variable mismatch");
        let expected_lead = parse(case.expected_lead, check_ctx)
            .unwrap()
            .as_number()
            .unwrap()
            .clone();
        assert!(fac.leading() == &expected_lead, "factor leading mismatch");
        assert_eq!(fac.factors().len(), case.expected_count);

        let bytes = serialize(&outcome, &mut ctx).unwrap();
        assert_eq!(ctx.output_used(), bytes.len() as u64);
        assert_eq!(
            ctx.retained(),
            Storage::ZERO,
            "factor retained after serialize"
        );
        let text = String::from_utf8(bytes).expect("utf-8 answer line");
        assert!(
            text == case.expected_line,
            "factor serialized line mismatch (len={} vs expected_len={})",
            text.len(),
            case.expected_line.len()
        );
        assert_shape(&text, &outcome);
    }

    // 2. Positive `apart` examples: trivial condition (`true`), single condition,
    //    non-default variable `t`, repeated + quadratic denominator, and multiple /
    //    removable-hole conditions (`and(...)`).
    let apart_cases = [
        ApartPositiveCase {
            variable: "x",
            input: "x^2 + 1",
            versions: (0, 0, 0),
            expected_terms: 0,
            expected_conds: 0,
            expected_display: "polynomial: 1 + x^2; terms: none",
            expected_cond_col: "true",
        },
        ApartPositiveCase {
            variable: "x",
            input: "0",
            versions: (0, 0, 0),
            expected_terms: 0,
            expected_conds: 0,
            expected_display: "polynomial: 0; terms: none",
            expected_cond_col: "true",
        },
        ApartPositiveCase {
            variable: "x",
            input: "(x + 1)/(x - 1)",
            versions: (5, 4, 3),
            expected_terms: 1,
            expected_conds: 1,
            expected_display: "polynomial: 1; terms: (2)/(-1 + x)^1",
            expected_cond_col: "-1 + x != 0",
        },
        ApartPositiveCase {
            variable: "t",
            input: "(t + 1)/(t - 1)",
            versions: (0, 0, 0),
            expected_terms: 1,
            expected_conds: 1,
            expected_display: "polynomial: 1; terms: (2)/(-1 + t)^1",
            expected_cond_col: "-1 + t != 0",
        },
        ApartPositiveCase {
            variable: "x",
            input: "((x + 1)/(x - 1))*(x - 11)/(x - 11)",
            versions: (0, 0, 0),
            expected_terms: 1,
            expected_conds: 2,
            expected_display: "polynomial: 1; terms: (2)/(-1 + x)^1",
            expected_cond_col: "and(-11 + x != 0, -1 + x != 0)",
        },
        ApartPositiveCase {
            variable: "x",
            input: "(2*x^3 + x + 1)/((x - 1)^2*(x^2 + 1))",
            versions: (0, 0, 0),
            expected_terms: 3,
            expected_conds: 2,
            expected_display: "polynomial: 0; terms: (3/2)/(-1 + x)^1, (2)/(-1 + x)^2, (1/2 + 1/2*x)/(1 + x^2)^1",
            expected_cond_col: "and(-1 + x != 0, 1 + x^2 != 0)",
        },
        ApartPositiveCase {
            variable: "x",
            input: "1/(x - 1) + 1/(x^2 + 1)",
            versions: (0, 0, 0),
            expected_terms: 2,
            expected_conds: 2,
            expected_display: "polynomial: 0; terms: (1)/(-1 + x)^1, (1)/(1 + x^2)^1",
            expected_cond_col: "and(-1 + x != 0, 1 + x^2 != 0)",
        },
    ];

    for case in &apart_cases {
        let (iv, cv, sv) = case.versions;
        let request = Request::new("apart", case.variable, case.input)
            .with_input_version(iv)
            .with_context_version(cv)
            .with_settings_version(sv);
        let mut ctx = context(Limits::new());
        let outcome = execute(&request, &mut ctx);
        assert_eq!(
            ctx.retained(),
            Storage::ZERO,
            "apart retained after execute"
        );
        let pf = partial_fractions_value(&outcome);
        assert!(pf.variable() == case.variable, "apart variable mismatch");
        assert_eq!(pf.terms().len(), case.expected_terms);
        assert_eq!(pf.conditions().len(), case.expected_conds);

        let bytes = serialize(&outcome, &mut ctx).unwrap();
        assert_eq!(ctx.output_used(), bytes.len() as u64);
        assert_eq!(
            ctx.retained(),
            Storage::ZERO,
            "apart retained after serialize"
        );
        let text = String::from_utf8(bytes).expect("utf-8 answer line");
        let expected_line = format!(
            "answer\t{iv}\t{cv}\t{sv}\tpartial-fractions\t{}\t{}\t-\n",
            case.expected_display, case.expected_cond_col
        );
        assert!(
            text == expected_line,
            "apart serialized line mismatch (len={} vs expected_len={})",
            text.len(),
            expected_line.len()
        );
        let cols = fields(&text);
        assert_eq!(cols.len(), 8);
        assert!(cols[0] == "answer", "apart tag mismatch");
        assert!(cols[4] == "partial-fractions", "apart kind mismatch");
        assert!(
            cols[6] == case.expected_cond_col,
            "apart condition column mismatch"
        );
        assert!(cols[7] == "-", "apart assumptions mismatch");
        assert_shape(&text, &outcome);
    }
}

#[test]
fn command_entry_negative_examples_for_factor_and_apart() {
    // 1. Invalid and reserved variable names fail without span or frames and with zero work.
    for op in ["factor", "apart"] {
        for (var, expected_fault) in [
            ("", FaultKind::Syntax),
            ("1x", FaultKind::Syntax),
            ("bad-name", FaultKind::Syntax),
            ("pi", FaultKind::Unsupported),
            ("i", FaultKind::Unsupported),
            ("undefined", FaultKind::Unsupported),
        ] {
            let (outcome, ctx) = run(&Request::new(op, var, "x"), Limits::new());
            let err = error(&outcome);
            assert_fault(err, expected_fault, None);
            assert!(
                err.frames().is_empty(),
                "{op}: invalid var must have no frames"
            );
            assert_eq!(ctx.work_used(), 0, "{op}: invalid var charges zero work");
            assert_eq!(ctx.retained(), Storage::ZERO);
        }

        // Empty and whitespace-only input fail with Syntax at end..end and frame (op, 0).
        for empty in ["", "   "] {
            let (outcome, ctx) = run(&Request::new(op, "x", empty), Limits::new());
            let err = error(&outcome);
            let end = empty.len();
            assert_fault(err, FaultKind::Syntax, Span::new(end, end));
            assert_eq!(frames(err), [(op, 0)]);
            assert_eq!(ctx.retained(), Storage::ZERO);
        }

        // Foreign symbol fails with UnknownSymbol and frame (op, 0).
        for foreign in ["y", "x + y"] {
            let (outcome, ctx) = run(&Request::new(op, "x", foreign), Limits::new());
            let err = error(&outcome);
            assert_fault(err, FaultKind::UnknownSymbol, None);
            assert_eq!(frames(err), [(op, 0)]);
            assert_eq!(ctx.retained(), Storage::ZERO);
        }

        // Unexpected operand role fails with Unsupported and `error-at` frame (op, 1).
        for role in ["right", "scope"] {
            let req = Request::new(op, "x", "x").with_operand(role, "x");
            let (outcome, ctx) = run(&req, Limits::new());
            let err = error(&outcome);
            assert_fault(err, FaultKind::Unsupported, None);
            assert_eq!(frames(err), [(op, 1)]);
            assert_eq!(ctx.retained(), Storage::ZERO);
            let serialized = line(&outcome);
            assert!(
                serialized.starts_with("error-at\t"),
                "expected error-at tag"
            );
            assert!(
                serialized.ends_with("\t1\n"),
                "expected error-at location 1"
            );
            assert_shape(&serialized, &outcome);
        }
    }

    // 2. Fraction and non-polynomial inputs to `factor` fail with NotPolynomial at frame 0.
    for input in ["x/x", "1/x", "x^(-1)", "sin(x)", "pi"] {
        let (outcome, ctx) = run(&Request::new("factor", "x", input), Limits::new());
        let err = error(&outcome);
        assert_fault(err, FaultKind::NotPolynomial, None);
        assert_eq!(frames(err), [("factor", 0)]);
        assert_eq!(ctx.retained(), Storage::ZERO);
    }

    // 3. Zero and algebraically-zero denominators in `apart` fail with DivisionByZero at frame 0.
    for (input, expected_span) in [
        ("1/0", Span::new(0, 3)),
        ("1/(x - x)", Span::new(0, 9)),
        ("1/((x + 1)^2 - x^2 - 2*x - 1)", None),
    ] {
        let (outcome, ctx) = run(&Request::new("apart", "x", input), Limits::new());
        let err = error(&outcome);
        assert_fault(err, FaultKind::DivisionByZero, expected_span);
        assert_eq!(frames(err), [("apart", 0)]);
        assert_eq!(ctx.retained(), Storage::ZERO);
    }

    // 4. Foreign symbol in denominator and non-polynomial calls/constants/conditions in `apart`.
    {
        let (outcome, ctx) = run(
            &Request::new("apart", "x", "(x + 1)/(y - 1)"),
            Limits::new(),
        );
        let err = error(&outcome);
        assert_fault(err, FaultKind::UnknownSymbol, None);
        assert_eq!(frames(err), [("apart", 0)]);
        assert_eq!(ctx.retained(), Storage::ZERO);
    }
    for input in ["sin(x)", "pi", "piecewise(x > 0, 1, 2)"] {
        let (outcome, ctx) = run(&Request::new("apart", "x", input), Limits::new());
        let err = error(&outcome);
        assert_fault(err, FaultKind::NotPolynomial, None);
        assert_eq!(frames(err), [("apart", 0)]);
        assert_eq!(ctx.retained(), Storage::ZERO);
    }
}

#[test]
fn factorization_and_rational_value_kinds_display_and_parse_back() {
    let check_format_bounds =
        |format_fn: &dyn Fn(&mut Context) -> kalyx::Result<String>, label: &str| -> String {
            let mut c1 = context(Limits::new());
            let t1 = format_fn(&mut c1).unwrap();
            let exact = u64::try_from(t1.len()).unwrap();
            assert_eq!(c1.output_used(), exact, "{label}: output_used mismatch");
            assert_eq!(c1.retained(), Storage::ZERO, "{label}: retained c1");
            assert!(
                t1.bytes().all(|b| (0x20..=0x7E).contains(&b)),
                "{label}: non-printable ASCII (len={exact})"
            );

            let mut c2 = context(Limits::new());
            let t2 = format_fn(&mut c2).unwrap();
            assert!(t1 == t2, "{label}: non-deterministic display (len={exact})");
            assert_eq!(c2.output_used(), exact);
            assert_eq!(c2.retained(), Storage::ZERO, "{label}: retained c2");

            let mut c_exact = context(Limits::new().with_max_output_bytes(exact));
            let t_exact = format_fn(&mut c_exact).unwrap();
            assert!(t_exact == t1, "{label}: exact output limit mismatch");
            assert_eq!(c_exact.output_used(), exact);
            assert_eq!(c_exact.retained(), Storage::ZERO);

            for allowed in [0_u64, exact / 2, exact.saturating_sub(1)] {
                if allowed >= exact {
                    continue;
                }
                let mut c_short = context(Limits::new().with_max_output_bytes(allowed));
                let err = format_fn(&mut c_short).unwrap_err();
                assert_limit(&err, LimitField::OutputBytes);
                assert!(c_short.output_used() <= allowed);
                assert_eq!(c_short.retained(), Storage::ZERO, "{label}: retained short");
            }
            t1
        };

    let check_serialize_bounds = |outcome: &Outcome, label: &str| -> String {
        let mut c1 = context(Limits::new());
        let b1 = serialize(outcome, &mut c1).unwrap();
        let full = u64::try_from(b1.len()).unwrap();
        assert_eq!(c1.output_used(), full, "{label}: line output_used");
        assert_eq!(c1.retained(), Storage::ZERO, "{label}: line retained c1");

        let mut c2 = context(Limits::new());
        let b2 = serialize(outcome, &mut c2).unwrap();
        assert!(
            b1 == b2,
            "{label}: non-deterministic serialize (len={full})"
        );
        assert_eq!(c2.output_used(), full);
        assert_eq!(c2.retained(), Storage::ZERO);

        let mut c_exact = context(Limits::new().with_max_output_bytes(full));
        let b_exact = serialize(outcome, &mut c_exact).unwrap();
        assert!(b_exact == b1, "{label}: exact line limit mismatch");
        assert_eq!(c_exact.output_used(), full);
        assert_eq!(c_exact.retained(), Storage::ZERO);

        let mut tight_limits = vec![0_u64, full - 1];
        for (pos, &byte) in b1.iter().enumerate() {
            if byte == b'\t' && pos > 0 && (pos as u64) < full {
                tight_limits.push(pos as u64);
            }
        }
        for allowed in tight_limits {
            let mut c_short = context(Limits::new().with_max_output_bytes(allowed));
            let err = serialize(outcome, &mut c_short).unwrap_err();
            assert_limit(&err, LimitField::OutputBytes);
            assert!(c_short.output_used() <= allowed);
            assert_eq!(c_short.retained(), Storage::ZERO);
        }

        // Cancellation at every charge point during serialize returns Cancelled and no partial output.
        let probe = CountingProbe::never();
        let mut counted = observed(Limits::new(), FakeClock::at(0), &probe);
        let _ = serialize(outcome, &mut counted).unwrap();
        let total_polls = probe.polls();
        for k in 0..total_polls {
            let p = CountingProbe::after(k);
            let mut c_cancel = observed(Limits::new(), FakeClock::at(0), &p);
            let err = serialize(outcome, &mut c_cancel).unwrap_err();
            assert_eq!(err.kind(), ErrorKind::Cancelled, "{label}: poll {k}");
            assert!(c_cancel.output_used() < full);
            assert_eq!(c_cancel.retained(), Storage::ZERO);
        }

        let text = String::from_utf8(b1).expect("utf-8 answer line");
        assert_shape(&text, outcome);
        text
    };

    let parse_ctx = &mut context(wide());

    // -----------------------------------------------------------------------
    // 1. `factorization` (`Answer::Factorization`)
    let factor_pairs = [
        ("t", "t^4 - 1", "(t^2 + 1)*(t + 1)*(t - 1)"),
        ("x", "(2*x + 1)^2*(3*x - 2)^3", "(-2 + 3*x)^3*(1 + 2*x)^2"),
        ("x", "x^4 - 10*x^2 + 1", "1 + x^4 - 10*x^2"),
        ("x", "0", "x - x"),
        ("x", "-7/3", "-14/6"),
        ("x", "x", "x + 0"),
    ];
    for &(var, src_a, src_b) in &factor_pairs {
        let (out_a, _) = run(&Request::new("factor", var, src_a), Limits::new());
        let (out_b, _) = run(&Request::new("factor", var, src_b), Limits::new());
        let fac_a = factorization_value(&out_a);
        let fac_b = factorization_value(&out_b);

        let disp_a = check_format_bounds(&|c| fac_a.format_display(c), "factorization-a");
        let disp_b = check_format_bounds(&|c| fac_b.format_display(c), "factorization-b");
        assert!(
            disp_a == disp_b,
            "factorization construction-order mismatch (len={})",
            disp_a.len()
        );

        let line_a = check_serialize_bounds(&out_a, "factorization-line-a");
        let line_b = check_serialize_bounds(&out_b, "factorization-line-b");
        assert!(
            line_a == line_b,
            "factorization serialized construction-order mismatch (len={})",
            line_a.len()
        );
        let cols = fields(&line_a);
        assert_eq!(cols.len(), 8);
        assert!(cols[4] == "factorization", "factorization kind mismatch");
        assert!(cols[5] == disp_a, "factorization TEXT column mismatch");
        assert!(cols[6] == "-", "factorization CONDITION column mismatch");
        assert!(cols[7] == "-", "factorization ASSUMPTIONS column mismatch");

        let (parsed_lead, parsed_factors) =
            parse_factorization_display(cols[5], fac_a.variable(), parse_ctx).unwrap();
        assert!(
            &parsed_lead == fac_a.leading(),
            "factorization readback leading mismatch"
        );
        assert_eq!(parsed_factors.len(), fac_a.factors().len());
        for (idx, ((p_poly, p_mult), expected)) in
            parsed_factors.iter().zip(fac_a.factors()).enumerate()
        {
            assert_eq!(*p_mult, expected.multiplicity(), "factor {idx} mult");
            assert_poly_eq_safe(p_poly, expected.factor(), "factorization readback factor");
        }
    }

    // -----------------------------------------------------------------------
    // 2. `partial-fractions` (`Answer::PartialFractions`)
    let apart_pairs = [
        ("x", "x^2 + 1", "1 + x^2"),
        ("x", "(x + 1)/(x - 1)", "1 + 2/(x - 1)"),
        (
            "x",
            "((x + 1)/(x - 1))*(x - 11)/(x - 11)",
            "(x - 11)/(x - 11)*((x + 1)/(x - 1))",
        ),
        (
            "x",
            "(1/(x - 1) + 2/(x - 1)^2 + (x + 1)/(x^2 + 1))*(x - 11)/(x - 11)",
            "((x + 1)/(x^2 + 1) + 2/(x - 1)^2 + 1/(x - 1))*(x - 11)/(x - 11)",
        ),
        (
            "t",
            "(2*t^3 + t + 1)/((t - 1)^2*(t^2 + 1))",
            "(1 + t + 2*t^3)/((1 + t^2)*(-1 + t)^2)",
        ),
    ];
    for &(var, src_a, src_b) in &apart_pairs {
        let (out_a, _) = run(&Request::new("apart", var, src_a), Limits::new());
        let (out_b, _) = run(&Request::new("apart", var, src_b), Limits::new());
        let pf_a = partial_fractions_value(&out_a);
        let pf_b = partial_fractions_value(&out_b);

        let disp_a = check_format_bounds(&|c| pf_a.format_display(c), "pf-display-a");
        let disp_b = check_format_bounds(&|c| pf_b.format_display(c), "pf-display-b");
        assert!(
            disp_a == disp_b,
            "partial-fractions display construction-order mismatch (len={})",
            disp_a.len()
        );

        let cond_a = check_format_bounds(&|c| pf_a.format_conditions(c), "pf-cond-a");
        let cond_b = check_format_bounds(&|c| pf_b.format_conditions(c), "pf-cond-b");
        assert!(
            cond_a == cond_b,
            "partial-fractions condition construction-order mismatch (len={})",
            cond_a.len()
        );

        let line_a = check_serialize_bounds(&out_a, "pf-line-a");
        let line_b = check_serialize_bounds(&out_b, "pf-line-b");
        assert!(
            line_a == line_b,
            "partial-fractions line construction-order mismatch (len={})",
            line_a.len()
        );
        let cols = fields(&line_a);
        assert_eq!(cols.len(), 8);
        assert!(cols[4] == "partial-fractions", "apart kind mismatch");
        assert!(cols[5] == disp_a, "partial-fractions TEXT column mismatch");
        assert!(
            cols[6] == cond_a,
            "partial-fractions CONDITION column mismatch"
        );
        assert!(cols[7] == "-", "apart ASSUMPTIONS column mismatch");

        // Display-grammar readback to structurally equal polynomial and terms.
        let (parsed_poly, parsed_terms) =
            parse_partial_fractions_display(cols[5], pf_a.variable(), parse_ctx).unwrap();
        assert_poly_eq_safe(&parsed_poly, pf_a.polynomial(), "pf readback poly");
        assert_eq!(parsed_terms.len(), pf_a.terms().len());
        for (idx, ((p_num, p_base, p_pow), expected)) in
            parsed_terms.iter().zip(pf_a.terms()).enumerate()
        {
            assert_eq!(*p_pow, expected.power(), "pf readback term {idx} power");
            assert_poly_eq_safe(p_num, expected.numerator(), "pf readback term num");
            assert_poly_eq_safe(p_base, expected.denominator_base(), "pf readback term base");
        }

        // `parse_condition` reads `format_conditions` back cleanly.
        let parsed_cond = parse_condition(cols[6], parse_ctx).unwrap();
        assert_eq!(parsed_cond.kind(), TermKind::Condition);
        let cond_redisplay = parsed_cond.display(parse_ctx).unwrap();
        let reparsed_cond = parse_condition(&cond_redisplay, parse_ctx).unwrap();
        assert!(
            parsed_cond.equals(&reparsed_cond, parse_ctx).unwrap(),
            "pf condition roundtrip mismatch"
        );
    }

    // -----------------------------------------------------------------------
    // 3. `rational-function` (`Answer::RationalFunction` / `RationalFunction`)
    let ring_x = PolynomialRing::new(Rationals, "x", parse_ctx).unwrap();
    let rf_pairs = [
        ("0", "x - x"),
        ("(x^2 - 1)/(x - 1)", "(x + 1)*(x - 1)/(x - 1)"),
        ("(x + 1)/(x - 1)", "1 + 2/(x - 1)"),
        (
            "((x + 1)/(x - 1))*(x - 11)/(x - 11)",
            "(x - 11)/(x - 11)*(1 + 2/(x - 1))",
        ),
        ("(1/(x - 1) + 1/(x^2 + 1))", "(1/(x^2 + 1) + 1/(x - 1))"),
    ];
    for &(src_a, src_b) in &rf_pairs {
        let term_a = parse(src_a, parse_ctx).unwrap();
        let term_b = parse(src_b, parse_ctx).unwrap();
        let rf_a = RationalFunction::from_term(&ring_x, &term_a, parse_ctx).unwrap();
        let rf_b = RationalFunction::from_term(&ring_x, &term_b, parse_ctx).unwrap();

        let disp_a = check_format_bounds(&|c| rf_a.format_display(c), "rf-display-a");
        let disp_b = check_format_bounds(&|c| rf_b.format_display(c), "rf-display-b");
        assert!(
            disp_a == disp_b,
            "rational-function display order mismatch (len={})",
            disp_a.len()
        );

        let cond_a = check_format_bounds(&|c| rf_a.format_conditions(c), "rf-cond-a");
        let cond_b = check_format_bounds(&|c| rf_b.format_conditions(c), "rf-cond-b");
        assert!(
            cond_a == cond_b,
            "rational-function condition order mismatch (len={})",
            cond_a.len()
        );

        // Display-grammar readback to structurally equal numerator and denominator.
        let (parsed_num, parsed_den) =
            parse_rational_function_display(&disp_a, rf_a.variable(), parse_ctx).unwrap();
        assert_poly_eq_safe(&parsed_num, rf_a.numerator(), "rf readback num");
        assert_poly_eq_safe(&parsed_den, rf_a.denominator(), "rf readback den");

        // `parse_condition` reads `format_conditions` back cleanly.
        let parsed_cond = parse_condition(&cond_a, parse_ctx).unwrap();
        assert_eq!(parsed_cond.kind(), TermKind::Condition);
        let cond_redisplay = parsed_cond.display(parse_ctx).unwrap();
        let reparsed_cond = parse_condition(&cond_redisplay, parse_ctx).unwrap();
        assert!(
            parsed_cond.equals(&reparsed_cond, parse_ctx).unwrap(),
            "rf condition roundtrip mismatch"
        );
    }

    // `RationalFunction::from_polynomials` with differently ordered, scaled, and
    // duplicated conditions produces byte-identical display and condition text.
    {
        let num = parse_poly_in(&ring_x, "2*x + 2", parse_ctx);
        let den = parse_poly_in(&ring_x, "2*x - 2", parse_ctx);
        let c_a = parse_poly_in(&ring_x, "x - 11", parse_ctx);
        let c_b = parse_poly_in(&ring_x, "3*x^2 + 3", parse_ctx);
        let c_dup = parse_poly_in(&ring_x, "5*x - 55", parse_ctx);
        let c_const = parse_poly_in(&ring_x, "7/2", parse_ctx);
        let rf_fwd = RationalFunction::from_polynomials(
            &ring_x,
            &num,
            &den,
            &[c_a.clone(), c_b.clone()],
            parse_ctx,
        )
        .unwrap();
        let rf_rev = RationalFunction::from_polynomials(
            &ring_x,
            &num,
            &den,
            &[c_b, c_const, c_dup, c_a],
            parse_ctx,
        )
        .unwrap();
        let disp_fwd = check_format_bounds(&|c| rf_fwd.format_display(c), "rf-poly-fwd-disp");
        let disp_rev = check_format_bounds(&|c| rf_rev.format_display(c), "rf-poly-rev-disp");
        assert!(
            disp_fwd == disp_rev,
            "from_polynomials display order mismatch (len={})",
            disp_fwd.len()
        );
        let cond_fwd = check_format_bounds(&|c| rf_fwd.format_conditions(c), "rf-poly-fwd-cond");
        let cond_rev = check_format_bounds(&|c| rf_rev.format_conditions(c), "rf-poly-rev-cond");
        assert!(
            cond_fwd == cond_rev,
            "from_polynomials condition order mismatch (len={})",
            cond_fwd.len()
        );
        let parsed_cond = parse_condition(&cond_fwd, parse_ctx).unwrap();
        assert_eq!(parsed_cond.kind(), TermKind::Condition);
    }

    // Truth-keyword variable (`true`) in `format_conditions` parenthesizes bare left-hand side
    // so `parse_condition` reads it back cleanly.
    {
        let ring_true = PolynomialRing::new(Rationals, "true", parse_ctx).unwrap();
        let num = parse_poly_in(&ring_true, "1", parse_ctx);
        let den = parse_poly_in(&ring_true, "true", parse_ctx);
        let rf_truth =
            RationalFunction::from_polynomials(&ring_true, &num, &den, &[], parse_ctx).unwrap();
        let cond_text = check_format_bounds(&|c| rf_truth.format_conditions(c), "rf-truth-cond");
        assert!(
            cond_text == "(true) != 0",
            "truth-keyword condition mismatch (len={})",
            cond_text.len()
        );
        let parsed_cond = parse_condition(&cond_text, parse_ctx).unwrap();
        assert_eq!(parsed_cond.kind(), TermKind::Condition);
    }

    // Negative display-grammar parser checks.
    assert!(parse_factorization_display("", "x", parse_ctx).is_err());
    assert!(parse_factorization_display("108*(x + 1/2)^0", "x", parse_ctx).is_err());
    assert!(parse_partial_fractions_display("polynomial: 1", "x", parse_ctx).is_err());
    assert!(parse_partial_fractions_display("polynomial: 1; terms: ", "x", parse_ctx).is_err());
    assert!(
        parse_partial_fractions_display("polynomial: 0; terms: (2)/(x - 1)^0", "x", parse_ctx)
            .is_err()
    );
    assert!(parse_rational_function_display("", "x", parse_ctx).is_err());
    assert!(parse_rational_function_display("(x + 1)/(0)", "x", parse_ctx).is_err());
    assert!(parse_rational_function_display("(x + 1)/(x - 1", "x", parse_ctx).is_err());
}

// ---------------------------------------------------------------------------
// Scoped refinement and assumption query commands (`f-refine`, `ask`, `f-ask`)

// Every operation with the role `scope` takes negated properties. The seven
// that answer with a scope write it so that it reads back, and `approx` holds
// its bindings to it.
#[test]
fn negated_scopes_reach_every_operation_with_a_scope() {
    let request = |operation: &str, input: &str, scope: &str, roles: &[(&str, &str)]| {
        let variable = if matches!(operation, "f-diff" | "f-series") {
            "x"
        } else {
            ""
        };
        roles.iter().fold(
            Request::new(operation, variable, input).with_operand("scope", scope),
            |request, (role, text)| request.with_operand(role, text),
        )
    };
    let c = &mut context(Limits::new());
    for (operation, input, scope, roles, answer, written) in [
        (
            "fexpr",
            "x + 1",
            "x: complex&!real",
            &[][..],
            "1 + x",
            "x: !real",
        ),
        (
            "f-refine",
            "sqrt(x^2)",
            "x: !integer & positive",
            &[],
            "x",
            "x: positive, x: !integer",
        ),
        (
            "ask",
            "x",
            "x: real&!integer",
            &[("property", "integer")],
            "false; evidence: refuted",
            "x: real, x: !integer",
        ),
        (
            "f-ask",
            "log(x)",
            "x: positive&!integer",
            &[("property", "real")],
            "true; evidence: proved",
            "x: positive, x: !integer",
        ),
        (
            "f-diff",
            "x^2*y",
            "y: negative&!integer, x: !real",
            &[],
            "2*x*y",
            "x: !real, y: negative, y: !integer",
        ),
        (
            "f-series",
            "x*y",
            "y: !nonnegative",
            &[("center", "0"), ("order", "2")],
            "series(x, center: 0, order: 2; coefficients: [1: y]; O((x-(0))^2))",
            "y: !nonnegative",
        ),
        (
            "f-subs",
            "x + y",
            "x: real&!integer, y: !positive&!negative",
            &[("binding", "x = 1/2")],
            "1/2 + y",
            "y: !positive, y: !negative",
        ),
    ] {
        let (outcome, _) = run(&request(operation, input, scope, roles), Limits::new());
        let line = line(&outcome);
        let columns = fields(&line);
        assert_eq!(columns[5], answer, "{operation}");
        assert_eq!(columns[7], written, "{operation}");
        let read_back = parse_scope(columns[7], c).unwrap();
        let mut expected = parse_scope(scope, c).unwrap();
        if operation == "f-subs" {
            // The name that the binding replaces is out of the scope.
            expected = parse_scope("y: !positive&!negative", c).unwrap();
        }
        assert_eq!(read_back, expected, "{operation}");
    }

    let approx = |scope: &str, binding: &str| {
        let roles = [("precision", "32"), ("binding", binding)];
        run(&request("approx", "sin(x)", scope, &roles), Limits::new()).0
    };
    assert!(approx("x: positive&!integer", "x=1/2").result().is_ok());
    for (scope, binding) in [
        ("x: !integer", "x=2"),
        ("x: positive&!integer", "x=-1/2"),
        ("x: !real", "x=1/2"),
    ] {
        let outcome = approx(scope, binding);
        let kind = error(&outcome).kind();
        assert_eq!(kind, ErrorKind::Fault(FaultKind::OutsideDomain), "{scope}");
    }
}

fn query_value(outcome: &Outcome) -> &QueryAnswer {
    match outcome.result() {
        Ok(Settled::Value(Answer::Query(q))) => q,
        Ok(Settled::Value(_)) => panic!("expected Answer::Query value"),
        Ok(Settled::State(state)) => panic!("expected Answer::Query value, got state {state:?}"),
        Ok(_) => panic!("expected Answer::Query value, got unhandled settled variant"),
        Err(err) => panic!("expected Answer::Query value, got error {:?}", err.kind()),
    }
}

fn function_value_ref(outcome: &Outcome) -> &FunctionValue {
    match outcome.result() {
        Ok(Settled::Value(Answer::FunctionValue(fv))) => fv,
        Ok(Settled::Value(_)) => panic!("expected Answer::FunctionValue"),
        Ok(Settled::State(state)) => {
            panic!("expected Answer::FunctionValue, got state {state:?}")
        }
        Ok(_) => panic!("expected Answer::FunctionValue, got unhandled settled variant"),
        Err(err) => panic!("expected Answer::FunctionValue, got error {:?}", err.kind()),
    }
}

fn assert_fault_safe(err: &Error, fault: FaultKind, expected_span: Option<Span>, case_idx: usize) {
    assert!(
        err.kind() == ErrorKind::Fault(fault),
        "fault kind mismatch at case={case_idx}: got {:?}",
        err.kind()
    );
    assert!(
        err.span() == expected_span,
        "span mismatch at case={case_idx}: got {:?} want {:?}",
        err.span(),
        expected_span
    );
}

fn assert_limit_safe(err: &Error, field: LimitField, case_idx: usize) {
    assert!(
        err.kind() == ErrorKind::ResourceLimit,
        "expected ResourceLimit at case={case_idx}, got {:?}",
        err.kind()
    );
    let id = err.exceeded().map(|e| e.id().clone());
    assert!(
        id == Some(LimitId::Field(field)),
        "limit field mismatch at case={case_idx}: got {id:?}"
    );
}

/// Parses the `<truth>; evidence: <evidence>` display grammar of `QueryAnswer`
/// back into `(Truth, Evidence)`.
fn parse_query_display(text: &str) -> Result<(Truth, Evidence), &'static str> {
    let (truth_str, ev_str) = text
        .split_once("; evidence: ")
        .ok_or("missing `; evidence: ` separator")?;
    let truth = match truth_str {
        "true" => Truth::True,
        "false" => Truth::False,
        "unknown" => Truth::Unknown,
        _ => return Err("unknown truth keyword"),
    };
    let evidence = match ev_str {
        "proved" => Evidence::Proved,
        "refuted" => Evidence::Refuted,
        "numeric-evidence" => Evidence::NumericEvidence,
        "unknown" => Evidence::Unknown,
        _ => return Err("unknown evidence keyword"),
    };
    Ok((truth, evidence))
}

#[test]
fn command_entry_positive_examples_for_f_refine_ask_and_f_ask() {
    let mut check_ctx = context(wide());

    // 1. `f-refine` without and with literal `scope`.
    let refine_cases = [
        (
            Request::new("f-refine", "", "sin(2*pi + x)")
                .with_input_version(3)
                .with_context_version(1)
                .with_settings_version(2),
            "sin(x)",
            "true",
            None,
            "answer\t3\t1\t2\tfunction-value\tsin(x)\ttrue\t-\n",
        ),
        (
            Request::new("f-refine", "", "exp(log(x))"),
            "x",
            "x != 0",
            None,
            "answer\t0\t0\t0\tfunction-value\tx\tx != 0\t-\n",
        ),
        (
            Request::new("f-refine", "", "sqrt(x^2)").with_operand("scope", "x: positive"),
            "x",
            "true",
            Some("x: positive"),
            "answer\t0\t0\t0\tfunction-value\tx\ttrue\tx: positive\n",
        ),
        (
            Request::new("f-refine", "", "sin(2*pi + exp(log(x)))")
                .with_operand("scope", "x: positive"),
            "sin(x)",
            "true",
            Some("x: positive"),
            "answer\t0\t0\t0\tfunction-value\tsin(x)\ttrue\tx: positive\n",
        ),
        (
            Request::new("f-refine", "", "piecewise(x > 0, sqrt(x^2), abs(x))")
                .with_operand("scope", "x: real"),
            "abs(x)",
            "true",
            Some("x: real"),
            "answer\t0\t0\t0\tfunction-value\tabs(x)\ttrue\tx: real\n",
        ),
    ];

    for (idx, (req, want_term, want_cond, want_scope, want_line)) in refine_cases.iter().enumerate()
    {
        let (outcome, ctx) = run(req, Limits::new());
        assert_eq!(ctx.retained(), Storage::ZERO, "refine retained case={idx}");
        let fv = function_value_ref(&outcome);
        let exp_term = parse(want_term, &mut check_ctx).unwrap();
        let exp_cond = parse_condition(want_cond, &mut check_ctx).unwrap();
        let exp_scope = match want_scope {
            Some(s) => parse_scope(s, &mut check_ctx).unwrap(),
            None => Assumptions::new(),
        };
        assert!(
            fv.term().equals(&exp_term, &mut check_ctx).unwrap(),
            "refine term mismatch at case={idx}"
        );
        assert!(
            fv.condition().equals(&exp_cond, &mut check_ctx).unwrap(),
            "refine condition mismatch at case={idx}"
        );
        assert!(
            fv.assumptions() == &exp_scope,
            "refine scope mismatch at case={idx}"
        );
        let got_line = line(&outcome);
        assert!(
            got_line == *want_line,
            "refine line mismatch at case={idx} got_len={} want_len={}",
            got_line.len(),
            want_line.len()
        );
        assert_shape(&got_line, &outcome);
    }

    // 2. `ask` across true/proved, false/refuted, unknown/unknown, with and without scope.
    let ask_cases = [
        (
            Request::new("ask", "", "exp(x) + 1")
                .with_operand("property", "positive")
                .with_operand("scope", "x: real")
                .with_input_version(5)
                .with_context_version(2)
                .with_settings_version(1),
            Truth::True,
            Evidence::Proved,
            Some("x: real"),
            "answer\t5\t2\t1\tquery\ttrue; evidence: proved\t-\tx: real\n",
        ),
        (
            Request::new("ask", "", "exp(i)").with_operand("property", "  nonzero\t"),
            Truth::True,
            Evidence::Proved,
            None,
            "answer\t0\t0\t0\tquery\ttrue; evidence: proved\t-\t-\n",
        ),
        (
            Request::new("ask", "", "-1 - x^2")
                .with_operand("property", "positive")
                .with_operand("scope", "x: real"),
            Truth::False,
            Evidence::Refuted,
            Some("x: real"),
            "answer\t0\t0\t0\tquery\tfalse; evidence: refuted\t-\tx: real\n",
        ),
        (
            Request::new("ask", "", "x").with_operand("property", "positive"),
            Truth::Unknown,
            Evidence::Unknown,
            None,
            "answer\t0\t0\t0\tquery\tunknown; evidence: unknown\t-\t-\n",
        ),
    ];

    for (idx, (req, want_truth, want_ev, want_scope, want_line)) in ask_cases.iter().enumerate() {
        let (outcome, ctx) = run(req, Limits::new());
        assert_eq!(ctx.retained(), Storage::ZERO, "ask retained case={idx}");
        let q = query_value(&outcome);
        assert!(q.truth() == *want_truth, "ask truth mismatch at case={idx}");
        assert!(
            q.evidence() == *want_ev,
            "ask evidence mismatch at case={idx}"
        );
        assert!(q.condition().is_none(), "ask must have None condition");
        let exp_scope = match want_scope {
            Some(s) => parse_scope(s, &mut check_ctx).unwrap(),
            None => Assumptions::new(),
        };
        assert!(q.scope() == &exp_scope, "ask scope mismatch at case={idx}");
        let got_line = line(&outcome);
        assert!(
            got_line == *want_line,
            "ask line mismatch at case={idx} got_len={} want_len={}",
            got_line.len(),
            want_line.len()
        );
        assert_shape(&got_line, &outcome);
    }

    // 3. `f-ask` preserves domain condition `C` and keeps the no-auto-rewrite boundary.
    let f_ask_cases = [
        (
            Request::new("f-ask", "", "log(x)")
                .with_operand("property", "real")
                .with_operand("scope", "x: positive")
                .with_input_version(9),
            Truth::True,
            Evidence::Proved,
            "x != 0",
            Some("x: positive"),
            "answer\t9\t0\t0\tquery\ttrue; evidence: proved\tx != 0\tx: positive\n",
        ),
        (
            Request::new("f-ask", "", "sqrt(x^2)")
                .with_operand("property", "positive")
                .with_operand("scope", "x: positive"),
            Truth::True,
            Evidence::Proved,
            "true",
            Some("x: positive"),
            "answer\t0\t0\t0\tquery\ttrue; evidence: proved\ttrue\tx: positive\n",
        ),
        (
            // `f-ask` does not auto-rewrite `exp(log(x)) -> x`; keeps `x != 0` and answers unknown.
            Request::new("f-ask", "", "exp(log(x))")
                .with_operand("property", "positive")
                .with_operand("scope", "x: negative"),
            Truth::Unknown,
            Evidence::Unknown,
            "x != 0",
            Some("x: negative"),
            "answer\t0\t0\t0\tquery\tunknown; evidence: unknown\tx != 0\tx: negative\n",
        ),
        (
            // `f-ask` does not auto-rewrite `log(exp(x)) -> x`; keeps `exp(x) != 0` and answers unknown.
            Request::new("f-ask", "", "log(exp(x))")
                .with_operand("property", "positive")
                .with_operand("scope", "x: positive"),
            Truth::Unknown,
            Evidence::Unknown,
            "exp(x) != 0",
            Some("x: positive"),
            "answer\t0\t0\t0\tquery\tunknown; evidence: unknown\texp(x) != 0\tx: positive\n",
        ),
        (
            Request::new("f-ask", "", "x")
                .with_operand("property", "positive")
                .with_operand("scope", "x: negative"),
            Truth::False,
            Evidence::Refuted,
            "true",
            Some("x: negative"),
            "answer\t0\t0\t0\tquery\tfalse; evidence: refuted\ttrue\tx: negative\n",
        ),
    ];

    for (idx, (req, want_truth, want_ev, want_cond, want_scope, want_line)) in
        f_ask_cases.iter().enumerate()
    {
        let (outcome, ctx) = run(req, Limits::new());
        assert_eq!(ctx.retained(), Storage::ZERO, "f-ask retained case={idx}");
        let q = query_value(&outcome);
        assert!(
            q.truth() == *want_truth,
            "f-ask truth mismatch at case={idx}"
        );
        assert!(
            q.evidence() == *want_ev,
            "f-ask evidence mismatch at case={idx}"
        );
        let cond = q.condition().expect("f-ask must carry Some(condition)");
        let exp_cond = parse_condition(want_cond, &mut check_ctx).unwrap();
        assert!(
            cond.equals(&exp_cond, &mut check_ctx).unwrap(),
            "f-ask condition mismatch at case={idx}"
        );
        let exp_scope = match want_scope {
            Some(s) => parse_scope(s, &mut check_ctx).unwrap(),
            None => Assumptions::new(),
        };
        assert!(
            q.scope() == &exp_scope,
            "f-ask scope mismatch at case={idx}"
        );
        let got_line = line(&outcome);
        assert!(
            got_line == *want_line,
            "f-ask line mismatch at case={idx} got_len={} want_len={}",
            got_line.len(),
            want_line.len()
        );
        assert_shape(&got_line, &outcome);
    }
}

#[test]
fn command_entry_negative_examples_for_f_refine_ask_and_f_ask() {
    // 1. Missing or whitespace-only `input` -> Syntax at end span, frame `(op, 0)`.
    for (op_idx, op) in ["f-refine", "ask", "f-ask"].iter().enumerate() {
        for (in_idx, (input, end)) in [("", 0_usize), ("   ", 3_usize)].iter().enumerate() {
            let mut req = Request::new(op, "", input);
            if *op != "f-refine" {
                req = req.with_operand("property", "real");
            }
            let (outcome, ctx) = run(&req, Limits::new());
            let err = error(&outcome);
            assert_fault_safe(
                err,
                FaultKind::Syntax,
                Span::new(*end, *end),
                op_idx * 10 + in_idx,
            );
            assert!(
                frames(err) == [(*op, 0)],
                "empty input frame mismatch at case={}",
                op_idx * 10 + in_idx
            );
            assert_eq!(ctx.retained(), Storage::ZERO);
        }
    }

    // 2. Missing required `property` on `ask` and `f-ask` -> Syntax, no frame, no span.
    for (idx, req) in [
        Request::new("ask", "", "x"),
        Request::new("ask", "", "x").with_operand("scope", "x: real"),
        Request::new("f-ask", "", "log(x)"),
        Request::new("f-ask", "", "log(x)").with_operand("scope", "x: positive"),
    ]
    .iter()
    .enumerate()
    {
        let (outcome, ctx) = run(req, Limits::new());
        let err = error(&outcome);
        assert_fault_safe(err, FaultKind::Syntax, None, 100 + idx);
        assert!(
            frames(err).is_empty(),
            "missing property should have no frames at case={idx}"
        );
        assert_eq!(ctx.retained(), Storage::ZERO);
    }

    // 3. Empty, whitespace-only, and invalid `property` -> Syntax with frame `(op, entry_idx)` and exact byte span.
    let bad_properties = [
        ("", 0_usize, 0_usize),
        ("   ", 3, 3),
        ("bogus", 0, 5),
        ("  bogus  ", 2, 7),
        ("POSITIVE", 0, 8),
        ("real, positive", 0, 14),
        ("  \u{03c0}  ", 2, 4),
    ];
    for (op_idx, op) in ["ask", "f-ask"].iter().enumerate() {
        for (p_idx, &(prop, start, end)) in bad_properties.iter().enumerate() {
            // `property` at operand index 1.
            let req1 = Request::new(op, "", "x").with_operand("property", prop);
            let (out1, ctx1) = run(&req1, Limits::new());
            let err1 = error(&out1);
            assert_fault_safe(
                err1,
                FaultKind::Syntax,
                Span::new(start, end),
                200 + op_idx * 20 + p_idx,
            );
            assert!(
                frames(err1) == [(*op, 1)],
                "bad property frame1 mismatch at case={}",
                op_idx * 20 + p_idx
            );
            assert_eq!(ctx1.retained(), Storage::ZERO);

            // `scope` at index 1, `property` at index 2.
            let req2 = Request::new(op, "", "x")
                .with_operand("scope", "x: real")
                .with_operand("property", prop);
            let (out2, ctx2) = run(&req2, Limits::new());
            let err2 = error(&out2);
            assert_fault_safe(
                err2,
                FaultKind::Syntax,
                Span::new(start, end),
                300 + op_idx * 20 + p_idx,
            );
            assert!(
                frames(err2) == [(*op, 2)],
                "bad property frame2 mismatch at case={}",
                op_idx * 20 + p_idx
            );
            assert_eq!(ctx2.retained(), Storage::ZERO);
        }
    }

    // 4. Duplicate `property` or `scope` -> Syntax, no span, frame `(op, second_idx)`.
    let duplicate_cases = [
        (
            Request::new("f-refine", "", "x")
                .with_operand("scope", "x: real")
                .with_operand("scope", "x: positive"),
            "f-refine",
            2_u64,
        ),
        (
            Request::new("ask", "", "x")
                .with_operand("property", "real")
                .with_operand("property", "positive"),
            "ask",
            2_u64,
        ),
        (
            Request::new("f-ask", "", "x")
                .with_operand("property", "real")
                .with_operand("scope", "x: real")
                .with_operand("scope", "x: positive"),
            "f-ask",
            3_u64,
        ),
    ];
    for (idx, (req, op, second_idx)) in duplicate_cases.iter().enumerate() {
        let (outcome, ctx) = run(req, Limits::new());
        let err = error(&outcome);
        assert_fault_safe(err, FaultKind::Syntax, None, 400 + idx);
        assert!(
            frames(err) == [(*op, *second_idx)],
            "duplicate role frame mismatch at case={idx}"
        );
        assert_eq!(ctx.retained(), Storage::ZERO);
    }

    // 5. Unknown role -> Unsupported, no span, frame `(op, idx)`.
    let unknown_role_cases = [
        (
            Request::new("f-refine", "", "x").with_operand("property", "real"),
            "f-refine",
            1_u64,
        ),
        (
            Request::new("ask", "", "x")
                .with_operand("property", "real")
                .with_operand("extra", "1"),
            "ask",
            2_u64,
        ),
        (
            Request::new("f-ask", "", "x")
                .with_operand("order", "1")
                .with_operand("property", "real"),
            "f-ask",
            1_u64,
        ),
    ];
    for (idx, (req, op, bad_idx)) in unknown_role_cases.iter().enumerate() {
        let (outcome, ctx) = run(req, Limits::new());
        let err = error(&outcome);
        assert_fault_safe(err, FaultKind::Unsupported, None, 500 + idx);
        assert!(
            frames(err) == [(*op, *bad_idx)],
            "unknown role frame mismatch at case={idx}"
        );
        assert_eq!(ctx.retained(), Storage::ZERO);
    }

    // 6. Contradictory `scope` -> ContradictoryAssumptions with frame `(op, scope_idx)`.
    for (op_idx, op) in ["f-refine", "ask", "f-ask"].iter().enumerate() {
        for (s_idx, scope_src) in ["x: positive, x: negative", "x: zero, x: nonzero"]
            .iter()
            .enumerate()
        {
            let (req, scope_idx) = if *op == "f-refine" {
                (
                    Request::new(op, "", "x").with_operand("scope", scope_src),
                    1_u64,
                )
            } else {
                (
                    Request::new(op, "", "x")
                        .with_operand("property", "real")
                        .with_operand("scope", scope_src),
                    2_u64,
                )
            };
            let (outcome, ctx) = run(&req, Limits::new());
            let err = error(&outcome);
            assert!(
                err.kind() == ErrorKind::Fault(FaultKind::ContradictoryAssumptions),
                "expected ContradictoryAssumptions at case={}",
                op_idx * 10 + s_idx
            );
            assert!(
                frames(err) == [(*op, scope_idx)],
                "contradictory scope frame mismatch at case={}",
                op_idx * 10 + s_idx
            );
            assert_eq!(ctx.retained(), Storage::ZERO);
        }
    }

    // 7. Non-literal / stored-scope name in `scope` -> Syntax with frame and byte span.
    for (op_idx, op) in ["f-refine", "ask", "f-ask"].iter().enumerate() {
        for (s_idx, scope_src) in ["stored_scope", "{x: positive}", "$s", "x: bogus", ""]
            .iter()
            .enumerate()
        {
            let (req, scope_idx) = if *op == "f-refine" {
                (
                    Request::new(op, "", "x").with_operand("scope", scope_src),
                    1_u64,
                )
            } else {
                (
                    Request::new(op, "", "x")
                        .with_operand("property", "real")
                        .with_operand("scope", scope_src),
                    2_u64,
                )
            };
            let (outcome, ctx) = run(&req, Limits::new());
            let err = error(&outcome);
            assert!(
                err.kind() == ErrorKind::Fault(FaultKind::Syntax),
                "expected Syntax for non-literal scope at case={}",
                op_idx * 10 + s_idx
            );
            assert!(
                frames(err) == [(*op, scope_idx)],
                "non-literal scope frame mismatch at case={}",
                op_idx * 10 + s_idx
            );
            let sp = err
                .span()
                .expect("non-literal scope syntax error carries span");
            assert!(
                sp.end() <= scope_src.len(),
                "non-literal scope span out of bounds at case={}",
                op_idx * 10 + s_idx
            );
            assert_eq!(ctx.retained(), Storage::ZERO);
        }
    }

    // 8. Refuted domain condition in `f-refine` -> OutsideDomain at frame `("f-refine", 0)`.
    for (idx, req) in [
        Request::new("f-refine", "", "log(x)").with_operand("scope", "x: zero"),
        Request::new("f-refine", "", "tan(pi/2)"),
        Request::new("f-refine", "", "asin(x)").with_operand("scope", "x: zero, y: positive"),
        Request::new("f-refine", "", "piecewise(x > 0, log(x), undefined)")
            .with_operand("scope", "x: negative"),
    ]
    .iter()
    .enumerate()
    {
        if idx == 2 {
            // Sanity check: `asin(0)` is inside domain, whereas `asin(2)` is outside domain.
            let (ok_out, _) = run(req, Limits::new());
            assert!(ok_out.result().is_ok(), "asin(x) under x: zero is defined");
            let (bad_out, bad_ctx) = run(&Request::new("f-refine", "", "asin(2)"), Limits::new());
            let err = error(&bad_out);
            assert!(err.kind() == ErrorKind::Fault(FaultKind::OutsideDomain));
            assert!(frames(err) == [("f-refine", 0)]);
            assert_eq!(bad_ctx.retained(), Storage::ZERO);
            continue;
        }
        let (outcome, ctx) = run(req, Limits::new());
        let err = error(&outcome);
        assert!(
            err.kind() == ErrorKind::Fault(FaultKind::OutsideDomain),
            "expected OutsideDomain at case={idx}, got {:?}",
            err.kind()
        );
        assert!(
            frames(err) == [("f-refine", 0)],
            "OutsideDomain frame mismatch at case={idx}"
        );
        assert_eq!(ctx.retained(), Storage::ZERO);
    }

    // 9. `variable` is ignored even when empty, malformed, or reserved for all three commands.
    for (v_idx, bad_var) in ["", "1x", "pi", "i", "undefined", "x y"].iter().enumerate() {
        let r_ref =
            Request::new("f-refine", bad_var, "sqrt(x^2)").with_operand("scope", "x: positive");
        let (o_ref, _) = run(&r_ref, Limits::new());
        assert!(
            o_ref.result().is_ok(),
            "f-refine should ignore variable at idx={v_idx}"
        );

        let r_ask = Request::new("ask", bad_var, "x")
            .with_operand("property", "positive")
            .with_operand("scope", "x: positive");
        let (o_ask, _) = run(&r_ask, Limits::new());
        assert!(
            o_ask.result().is_ok(),
            "ask should ignore variable at idx={v_idx}"
        );

        let r_fask = Request::new("f-ask", bad_var, "log(x)")
            .with_operand("property", "real")
            .with_operand("scope", "x: positive");
        let (o_fask, _) = run(&r_fask, Limits::new());
        assert!(
            o_fask.result().is_ok(),
            "f-ask should ignore variable at idx={v_idx}"
        );
    }
}

#[test]
fn ask_and_f_ask_never_upgrade_numeric_evidence_or_unknown() {
    let inputs = [
        "0",
        "2",
        "-3/2",
        "pi",
        "i",
        "x",
        "x + 1",
        "x^2",
        "exp(x)",
        "exp(x) + 1",
        "log(x)",
        "sin(x)",
        "sqrt(x)",
        "abs(x)",
        "piecewise(x > 0, x, 1)",
        "derivative(sin(x), x, 1)",
        "substitute(x^2, x = y)",
    ];
    let scopes: [Option<&str>; 6] = [
        None,
        Some("x: real"),
        Some("x: positive"),
        Some("x: negative"),
        Some("x: integer"),
        Some("x: zero"),
    ];

    let mut true_count = 0_u64;
    let mut false_count = 0_u64;
    let mut unknown_count = 0_u64;

    for (op_idx, op) in ["ask", "f-ask"].iter().enumerate() {
        for (in_idx, input) in inputs.iter().enumerate() {
            for (sc_idx, scope) in scopes.iter().enumerate() {
                for (p_idx, prop) in Property::ALL.iter().enumerate() {
                    let prop_name = prop.to_string();
                    let mut req = Request::new(op, "", input).with_operand("property", &prop_name);
                    if let Some(s) = scope {
                        req = req.with_operand("scope", s);
                    }
                    let (outcome, ctx) = run(&req, Limits::new());
                    assert_eq!(ctx.retained(), Storage::ZERO);
                    let q = query_value(&outcome);
                    let case_id = op_idx * 10_000 + in_idx * 100 + sc_idx * 10 + p_idx;
                    assert!(
                        q.evidence().truth() == q.truth(),
                        "evidence/truth mismatch at case={case_id}"
                    );
                    assert!(
                        q.evidence() != Evidence::NumericEvidence,
                        "NumericEvidence must never be returned at case={case_id}"
                    );
                    match (q.truth(), q.evidence()) {
                        (Truth::True, Evidence::Proved) => true_count += 1,
                        (Truth::False, Evidence::Refuted) => false_count += 1,
                        (Truth::Unknown, Evidence::Unknown) => unknown_count += 1,
                        _ => panic!("inconsistent (truth, evidence) pair at case={case_id}"),
                    }
                }
            }
        }
    }

    assert!(true_count > 0, "expected at least one True/Proved answer");
    assert!(
        false_count > 0,
        "expected at least one False/Refuted answer"
    );
    assert!(
        unknown_count > 0,
        "expected at least one Unknown/Unknown answer"
    );
}

#[test]
fn ask_f_ask_and_f_refine_call_assumptions_query_truth_and_evidence() {
    let mut check_ctx = context(wide());

    // Public `ask` and `f-ask` return `Answer::Query` carrying `Truth` and `Evidence`.
    let ask_proved = run(
        &Request::new("ask", "", "exp(x) + 1")
            .with_operand("property", "positive")
            .with_operand("scope", "x: real"),
        Limits::new(),
    )
    .0;
    let q1 = query_value(&ask_proved);
    assert!(q1.truth() == Truth::True && q1.evidence() == Evidence::Proved);

    let ask_refuted = run(
        &Request::new("ask", "", "x")
            .with_operand("property", "positive")
            .with_operand("scope", "x: negative"),
        Limits::new(),
    )
    .0;
    let q2 = query_value(&ask_refuted);
    assert!(q2.truth() == Truth::False && q2.evidence() == Evidence::Refuted);

    let f_ask_unknown = run(
        &Request::new("f-ask", "", "log(x)").with_operand("property", "positive"),
        Limits::new(),
    )
    .0;
    let q3 = query_value(&f_ask_unknown);
    assert!(q3.truth() == Truth::Unknown && q3.evidence() == Evidence::Unknown);
    assert!(q3.condition().is_some());

    // Public `f-refine` differentiates outcomes strictly according to `Assumptions::query`.
    for (idx, (scope, want)) in [
        (Some("x: positive"), "x"),
        (Some("x: real"), "abs(x)"),
        (None, "sqrt(x^2)"),
    ]
    .iter()
    .enumerate()
    {
        let mut req = Request::new("f-refine", "", "sqrt(x^2)");
        if let Some(s) = scope {
            req = req.with_operand("scope", s);
        }
        let (out, _) = run(&req, Limits::new());
        let fv = function_value_ref(&out);
        let exp = parse(want, &mut check_ctx).unwrap();
        assert!(
            fv.term().equals(&exp, &mut check_ctx).unwrap(),
            "f-refine scope dispatch mismatch at idx={idx}"
        );
    }

    // Verify `docs/architecture.md` component table records implemented callers for
    // the function registry, shared result types (`Evidence`, `Truth`), and assumption system.
    let arch = include_str!("../docs/architecture.md");
    let find_row = |prefix: &str| -> &str {
        arch.lines()
            .find(|line| line.starts_with(prefix))
            .expect("architecture component table row exists")
    };
    let registry_row = find_row("| Function registry:");
    assert!(
        registry_row.contains("f-refine")
            && registry_row.contains("ask")
            && registry_row.contains("f-ask"),
        "Function registry row must record f-refine, ask, and f-ask callers"
    );
    let shared_row = find_row("| Shared result types:");
    assert!(
        shared_row.contains("Evidence")
            && shared_row.contains("Truth")
            && shared_row.contains("ask")
            && shared_row.contains("f-ask")
            && shared_row.contains("f-refine"),
        "Shared result types row must record Evidence/Truth callers"
    );
    let assumptions_row = find_row("| Assumption system");
    assert!(
        assumptions_row.contains("f-refine")
            && assumptions_row.contains("ask")
            && assumptions_row.contains("f-ask"),
        "Assumption system row must record f-refine, ask, and f-ask callers"
    );
}

#[test]
fn query_truth_and_evidence_value_kinds_display_and_parse_back() {
    let parse_ctx = &mut context(wide());
    let held = Storage::new(2, 16);

    let check_query_display_bounds = |q: &QueryAnswer, case_idx: usize| -> String {
        let mut c1 = context(Limits::new());
        let g1 = c1.reserve(held).unwrap();
        let d1 = q.format_display(&mut c1).unwrap();
        let exact = u64::try_from(d1.len()).unwrap();
        assert_eq!(
            c1.output_used(),
            exact,
            "display output_used case={case_idx}"
        );
        assert_eq!(c1.retained(), held, "display retained c1 case={case_idx}");
        c1.release(g1);
        assert!(
            d1.bytes().all(|b| (0x20..=0x7E).contains(&b)),
            "non-printable ASCII in display case={case_idx} len={exact}"
        );

        let mut c2 = context(Limits::new());
        let d2 = q.format_display(&mut c2).unwrap();
        assert!(
            d1 == d2,
            "non-deterministic format_display case={case_idx} len={exact}"
        );
        assert_eq!(c2.output_used(), exact);
        assert_eq!(c2.retained(), Storage::ZERO);

        let mut c_exact = context(Limits::new().with_max_output_bytes(exact));
        let d_exact = q.format_display(&mut c_exact).unwrap();
        assert!(
            d_exact == d1,
            "exact output limit mismatch case={case_idx} len={exact}"
        );
        assert_eq!(c_exact.output_used(), exact);

        for allowed in [0_u64, exact / 2, exact.saturating_sub(1)] {
            if allowed >= exact {
                continue;
            }
            let mut c_short = context(Limits::new().with_max_output_bytes(allowed));
            let g = c_short.reserve(held).unwrap();
            let err = q.format_display(&mut c_short).unwrap_err();
            assert_limit_safe(&err, LimitField::OutputBytes, case_idx);
            assert!(c_short.output_used() <= allowed);
            assert_eq!(c_short.retained(), held, "short retained case={case_idx}");
            c_short.release(g);
        }

        // Cancellation at every charge point of `format_display`.
        let probe = CountingProbe::never();
        let mut counted = observed(Limits::new(), FakeClock::at(0), &probe);
        let _ = q.format_display(&mut counted).unwrap();
        let total_polls = probe.polls();
        for k in 0..total_polls {
            let p = CountingProbe::after(k);
            let mut c_cancel = observed(Limits::new(), FakeClock::at(0), &p);
            let g = c_cancel.reserve(held).unwrap();
            let err = q.format_display(&mut c_cancel).unwrap_err();
            assert!(
                err.kind() == ErrorKind::Cancelled,
                "format_display cancel case={case_idx} poll={k}"
            );
            assert_eq!(c_cancel.retained(), held);
            c_cancel.release(g);
        }
        d1
    };

    let check_serialize_bounds = |outcome: &Outcome, case_idx: usize| -> String {
        let mut c1 = context(Limits::new());
        let g1 = c1.reserve(held).unwrap();
        let b1 = serialize(outcome, &mut c1).unwrap();
        let full = u64::try_from(b1.len()).unwrap();
        assert_eq!(c1.output_used(), full, "line output_used case={case_idx}");
        assert_eq!(c1.retained(), held, "line retained c1 case={case_idx}");
        c1.release(g1);

        let mut c2 = context(Limits::new());
        let b2 = serialize(outcome, &mut c2).unwrap();
        assert!(
            b1 == b2,
            "non-deterministic serialize case={case_idx} len={full}"
        );

        let mut c_exact = context(Limits::new().with_max_output_bytes(full));
        let b_exact = serialize(outcome, &mut c_exact).unwrap();
        assert!(
            b_exact == b1,
            "exact line output limit mismatch case={case_idx} len={full}"
        );
        assert_eq!(c_exact.output_used(), full);

        let mut tight_limits = vec![0_u64, full - 1];
        for (pos, &byte) in b1.iter().enumerate() {
            if byte == b'\t' && pos > 0 && (pos as u64) < full {
                tight_limits.push(pos as u64);
            }
        }
        for allowed in tight_limits {
            let mut c_short = context(Limits::new().with_max_output_bytes(allowed));
            let g = c_short.reserve(held).unwrap();
            let err = serialize(outcome, &mut c_short).unwrap_err();
            assert_limit_safe(&err, LimitField::OutputBytes, 100 + case_idx);
            assert!(c_short.output_used() <= allowed);
            assert_eq!(c_short.retained(), held);
            c_short.release(g);
        }

        let probe = CountingProbe::never();
        let mut counted = observed(Limits::new(), FakeClock::at(0), &probe);
        let _ = serialize(outcome, &mut counted).unwrap();
        let total_polls = probe.polls();
        for k in 0..total_polls {
            let p = CountingProbe::after(k);
            let mut c_cancel = observed(Limits::new(), FakeClock::at(0), &p);
            let g = c_cancel.reserve(held).unwrap();
            let err = serialize(outcome, &mut c_cancel).unwrap_err();
            assert!(
                err.kind() == ErrorKind::Cancelled,
                "serialize cancel case={case_idx} poll={k}"
            );
            assert!(c_cancel.output_used() < full);
            assert_eq!(c_cancel.retained(), held);
            c_cancel.release(g);
        }

        let text = String::from_utf8(b1).expect("utf-8 answer line");
        assert_shape(&text, outcome);
        text
    };

    // Pairs of equivalent requests constructed with distinct operand/scope insertion orders.
    let pairs = [
        (
            Request::new("ask", "", "exp(x) + 1")
                .with_operand("property", "positive")
                .with_operand("scope", "x: real, y: positive"),
            Request::new("ask", "", "1 + exp(x)")
                .with_operand("scope", "y: positive, x: real")
                .with_operand("property", "positive"),
        ),
        (
            Request::new("ask", "", "x")
                .with_operand("property", "positive")
                .with_operand("scope", "x: real, x: negative"),
            Request::new("ask", "", "x")
                .with_operand("scope", "x: negative")
                .with_operand("property", "positive"),
        ),
        (
            Request::new("ask", "", "x").with_operand("property", "positive"),
            Request::new("ask", "", "x + 0").with_operand("property", " positive "),
        ),
        (
            Request::new("f-ask", "", "log(x)")
                .with_operand("property", "real")
                .with_operand("scope", "y: integer, x: positive"),
            Request::new("f-ask", "", "log(x)")
                .with_operand("scope", "x: real, x: positive, y: integer")
                .with_operand("property", "real"),
        ),
        (
            Request::new("f-ask", "", "tan(x)")
                .with_operand("property", "real")
                .with_operand("scope", "x: real"),
            Request::new("f-ask", "", "tan(x)")
                .with_operand("scope", "x: real")
                .with_operand("property", "real"),
        ),
    ];

    for (idx, (req_a, req_b)) in pairs.iter().enumerate() {
        let (out_a, _) = run(req_a, Limits::new());
        let (out_b, _) = run(req_b, Limits::new());
        let q_a = query_value(&out_a);
        let q_b = query_value(&out_b);

        let disp_a = check_query_display_bounds(q_a, idx * 2);
        let disp_b = check_query_display_bounds(q_b, idx * 2 + 1);
        assert!(
            disp_a == disp_b,
            "query display order mismatch at pair={idx} got_len={} want_len={}",
            disp_a.len(),
            disp_b.len()
        );

        let line_a = check_serialize_bounds(&out_a, idx * 2);
        let line_b = check_serialize_bounds(&out_b, idx * 2 + 1);
        assert!(
            line_a == line_b,
            "query line order mismatch at pair={idx} got_len={} want_len={}",
            line_a.len(),
            line_b.len()
        );

        // Parse-back roundtrip of TEXT, CONDITION, and SCOPE columns.
        let cols = fields(&line_a);
        assert_eq!(cols.len(), 8);
        assert!(cols[0] == "answer" && cols[4] == "query");
        assert!(
            cols[5] == disp_a,
            "query TEXT column mismatch at pair={idx} len={}",
            cols[5].len()
        );
        let (parsed_truth, parsed_ev) =
            parse_query_display(cols[5]).expect("valid query display grammar");
        assert!(
            parsed_truth == q_a.truth() && parsed_ev == q_a.evidence(),
            "query parse-back mismatch at pair={idx}"
        );
        match q_a.condition() {
            None => assert!(cols[6] == "-", "ask CONDITION must be `-` at pair={idx}"),
            Some(cond) => {
                let parsed_cond = parse_condition(cols[6], parse_ctx).unwrap();
                assert!(
                    parsed_cond.equals(cond, parse_ctx).unwrap(),
                    "f-ask CONDITION roundtrip mismatch at pair={idx}"
                );
            }
        }
        if q_a.scope().is_empty() {
            assert!(cols[7] == "-", "empty SCOPE must be `-` at pair={idx}");
        } else {
            let parsed_scope = parse_scope(cols[7], parse_ctx).unwrap();
            assert!(
                parsed_scope == *q_a.scope(),
                "SCOPE roundtrip mismatch at pair={idx}"
            );
        }
    }

    // Grammar parse-back covers all 3 `Truth` and all 4 `Evidence` keywords, including `numeric-evidence`.
    for (idx, (sample, want_truth, want_ev)) in [
        ("true; evidence: proved", Truth::True, Evidence::Proved),
        ("false; evidence: refuted", Truth::False, Evidence::Refuted),
        (
            "unknown; evidence: numeric-evidence",
            Truth::Unknown,
            Evidence::NumericEvidence,
        ),
        (
            "unknown; evidence: unknown",
            Truth::Unknown,
            Evidence::Unknown,
        ),
    ]
    .iter()
    .enumerate()
    {
        let (t, e) = parse_query_display(sample).expect("keyword sample parses");
        assert!(
            t == *want_truth && e == *want_ev && e.truth() == t,
            "keyword parse-back mismatch at idx={idx}"
        );
    }

    // Negative parse-back checks for malformed query display text.
    for (idx, bad) in [
        "",
        "true",
        "True; evidence: proved",
        "true; evidence: Proved",
        "true; evidence: numeric_evidence",
        "unknown; evidence: unknown ",
    ]
    .iter()
    .enumerate()
    {
        assert!(
            parse_query_display(bad).is_err(),
            "malformed query display accepted at idx={idx}"
        );
    }
}

#[test]
fn representative_f_refine_ask_and_f_ask_inputs_obey_limits_and_cancellation() {
    let find_min_limit = |req: &Request, mut hi: u64, make_limits: &dyn Fn(u64) -> Limits| -> u64 {
        let mut lo = 0_u64;
        while lo + 1 < hi {
            let mid = lo + (hi - lo) / 2;
            let mut c = context(make_limits(mid));
            if execute(req, &mut c).result().is_ok() {
                hi = mid;
            } else {
                lo = mid;
            }
        }
        hi
    };

    let cases = [
        (
            Request::new("f-refine", "", "sqrt(x^2)").with_operand("scope", "x: positive"),
            "answer\t0\t0\t0\tfunction-value\tx\ttrue\tx: positive\n",
        ),
        (
            Request::new("f-refine", "", "sin(2*pi + exp(log(x)))")
                .with_operand("scope", "x: positive"),
            "answer\t0\t0\t0\tfunction-value\tsin(x)\ttrue\tx: positive\n",
        ),
        (
            Request::new("f-refine", "", "piecewise(x > 0, sqrt(x^2), abs(x))")
                .with_operand("scope", "x: real"),
            "answer\t0\t0\t0\tfunction-value\tabs(x)\ttrue\tx: real\n",
        ),
        (
            Request::new("ask", "", "exp(x) + 1")
                .with_operand("property", "positive")
                .with_operand("scope", "x: real"),
            "answer\t0\t0\t0\tquery\ttrue; evidence: proved\t-\tx: real\n",
        ),
        (
            Request::new("ask", "", "x").with_operand("property", "positive"),
            "answer\t0\t0\t0\tquery\tunknown; evidence: unknown\t-\t-\n",
        ),
        (
            Request::new("f-ask", "", "log(x)")
                .with_operand("property", "real")
                .with_operand("scope", "x: positive"),
            "answer\t0\t0\t0\tquery\ttrue; evidence: proved\tx != 0\tx: positive\n",
        ),
    ];

    let held = Storage::new(2, 16);

    for (idx, (req, want_line)) in cases.iter().enumerate() {
        let req_snapshot = req.clone();

        // Baseline execution probe + work.
        let exec_probe = CountingProbe::never();
        let mut exec_ctx = observed(Limits::new(), FakeClock::at(0), &exec_probe);
        let outcome = execute(req, &mut exec_ctx);
        assert!(
            outcome.result().is_ok(),
            "baseline execute failed at case={idx}"
        );
        let exact_work = exec_ctx.work_used();
        let total_polls = exec_probe.polls();
        assert!(exact_work > 0, "expected positive work at case={idx}");
        assert!(total_polls > 0, "expected positive polls at case={idx}");

        // Baseline serialization probe + byte length.
        let ser_probe = CountingProbe::never();
        let mut ser_ctx = observed(Limits::new(), FakeClock::at(0), &ser_probe);
        let line_bytes = serialize(&outcome, &mut ser_ctx).unwrap();
        let line_len = line_bytes.len() as u64;
        let ser_polls = ser_probe.polls();
        assert!(
            line_bytes == want_line.as_bytes(),
            "serialized line mismatch at case={idx} got_len={} want_len={}",
            line_bytes.len(),
            want_line.len()
        );
        assert_eq!(ser_ctx.output_used(), line_len, "output_used case={idx}");
        let line_text = String::from_utf8(line_bytes.clone()).unwrap();
        assert_shape(&line_text, &outcome);

        // Exact `max_work` succeeds; `exact_work - 1` fails with `ResourceLimit(Work)`.
        let mut ok_work = context(Limits::new().with_max_work(exact_work));
        let g = ok_work.reserve(held).unwrap();
        let ok_out = execute(req, &mut ok_work);
        assert!(ok_out.result().is_ok(), "exact work failed at case={idx}");
        assert_eq!(ok_work.retained(), held, "exact work retained case={idx}");
        ok_work.release(g);

        let mut fail_work = context(Limits::new().with_max_work(exact_work - 1));
        let g = fail_work.reserve(held).unwrap();
        let fail_out = execute(req, &mut fail_work);
        assert_limit_safe(error(&fail_out), LimitField::Work, idx);
        assert_eq!(fail_work.retained(), held, "work fail retained case={idx}");
        fail_work.release(g);

        // Tight `max_nodes` boundary (`min_nodes` succeeds, `min_nodes - 1` fails with `Nodes`).
        let min_nodes = find_min_limit(req, Limits::new().max_nodes, &|n| {
            Limits::new().with_max_nodes(n)
        });
        assert!(min_nodes > 0, "expected positive min_nodes at case={idx}");
        let mut ok_nodes = context(Limits::new().with_max_nodes(min_nodes));
        assert!(
            execute(req, &mut ok_nodes).result().is_ok(),
            "min_nodes failed at case={idx}"
        );
        let mut fail_nodes = context(Limits::new().with_max_nodes(min_nodes - 1));
        let g = fail_nodes.reserve(Storage::ZERO).unwrap();
        let fail_nodes_out = execute(req, &mut fail_nodes);
        assert_limit_safe(error(&fail_nodes_out), LimitField::Nodes, 10 + idx);
        assert_eq!(fail_nodes.retained(), Storage::ZERO);
        fail_nodes.release(g);

        // Tight `max_storage_bytes` boundary (`min_storage` succeeds, `min_storage - 1` fails with `StorageBytes`).
        let min_storage = find_min_limit(req, Limits::new().max_storage_bytes, &|b| {
            Limits::new().with_max_storage_bytes(b)
        });
        assert!(
            min_storage > 0,
            "expected positive min_storage_bytes at case={idx}"
        );
        let mut ok_storage = context(Limits::new().with_max_storage_bytes(min_storage));
        assert!(
            execute(req, &mut ok_storage).result().is_ok(),
            "min_storage failed at case={idx}"
        );
        let mut fail_storage = context(Limits::new().with_max_storage_bytes(min_storage - 1));
        let g = fail_storage.reserve(Storage::ZERO).unwrap();
        let fail_storage_out = execute(req, &mut fail_storage);
        assert_limit_safe(error(&fail_storage_out), LimitField::StorageBytes, 20 + idx);
        assert_eq!(fail_storage.retained(), Storage::ZERO);
        fail_storage.release(g);

        // `serialize` at `line_len` succeeds; `line_len - 1` fails with `OutputBytes` and zero partial output.
        let mut ok_out_ctx = context(Limits::new().with_max_output_bytes(line_len));
        let g = ok_out_ctx.reserve(held).unwrap();
        let ok_bytes = serialize(&outcome, &mut ok_out_ctx).unwrap();
        assert!(
            ok_bytes == line_bytes,
            "exact output limit bytes mismatch at case={idx}"
        );
        assert_eq!(ok_out_ctx.retained(), held);
        ok_out_ctx.release(g);

        let mut fail_out_ctx = context(Limits::new().with_max_output_bytes(line_len - 1));
        let g = fail_out_ctx.reserve(held).unwrap();
        let err = serialize(&outcome, &mut fail_out_ctx).unwrap_err();
        assert_limit_safe(&err, LimitField::OutputBytes, 30 + idx);
        assert!(fail_out_ctx.output_used() < line_len);
        assert_eq!(fail_out_ctx.retained(), held);
        fail_out_ctx.release(g);

        // Inject cancellation at EVERY charge point `1..=total_polls` of `execute`.
        for k in 1..=total_polls {
            let probe = CountingProbe::after(k - 1);
            let mut cancel_ctx = observed(Limits::new(), FakeClock::at(0), &probe);
            let g = cancel_ctx.reserve(held).unwrap();
            let cancel_out = execute(req, &mut cancel_ctx);
            assert!(
                error(&cancel_out).kind() == ErrorKind::Cancelled,
                "expected Cancelled at case={idx} poll={k}"
            );
            assert_eq!(probe.polls(), k, "poll count mismatch at case={idx} k={k}");
            assert_eq!(
                cancel_ctx.retained(),
                held,
                "retained drift after cancel at case={idx} k={k}"
            );
            cancel_ctx.release(g);
        }

        // Inject cancellation at EVERY charge point `1..=ser_polls` of `serialize`.
        for k in 1..=ser_polls {
            let probe = CountingProbe::after(k - 1);
            let mut cancel_ctx = observed(Limits::new(), FakeClock::at(0), &probe);
            let g = cancel_ctx.reserve(held).unwrap();
            let err = serialize(&outcome, &mut cancel_ctx).unwrap_err();
            assert!(
                err.kind() == ErrorKind::Cancelled,
                "expected serialize Cancelled at case={idx} poll={k}"
            );
            assert_eq!(cancel_ctx.retained(), held);
            cancel_ctx.release(g);
        }

        assert!(req == &req_snapshot, "request mutated at case={idx}");
        println!(
            "case={idx} exact_work={exact_work} total_polls={total_polls} min_nodes={min_nodes} min_storage_bytes={min_storage} line_bytes={line_len} ser_polls={ser_polls}"
        );
    }
}

// ---------------------------------------------------------------------------
// Multivariate polynomial commands (`poly-ring`, `mpoly`, `mdiv`, `mgcd`,
// `mfactor`, `mp-at`, `msubs`, `mdiff`)

fn mring_value(outcome: &Outcome) -> &MultivariateRing<Rationals> {
    match outcome.result() {
        Ok(Settled::Value(Answer::MultivariateRing(ring))) => ring,
        Ok(Settled::Value(_)) => panic!("expected Answer::MultivariateRing"),
        Ok(Settled::State(state)) => {
            panic!("expected Answer::MultivariateRing, got state {state:?}")
        }
        Ok(_) => panic!("expected Answer::MultivariateRing, got unhandled settled variant"),
        Err(err) => panic!(
            "expected Answer::MultivariateRing, got error {:?}",
            err.kind()
        ),
    }
}

fn mpoly_value(outcome: &Outcome) -> &MultivariatePolynomialAnswer {
    match outcome.result() {
        Ok(Settled::Value(Answer::MultivariatePolynomial(poly))) => poly,
        Ok(Settled::Value(_)) => panic!("expected Answer::MultivariatePolynomial"),
        Ok(Settled::State(state)) => {
            panic!("expected Answer::MultivariatePolynomial, got state {state:?}")
        }
        Ok(_) => panic!("expected Answer::MultivariatePolynomial, got unhandled settled variant"),
        Err(err) => panic!(
            "expected Answer::MultivariatePolynomial, got error {:?}",
            err.kind()
        ),
    }
}

fn mdiv_value(outcome: &Outcome) -> &MultivariateDivision {
    match outcome.result() {
        Ok(Settled::Value(Answer::MultivariateDivision(div))) => div,
        Ok(Settled::Value(_)) => panic!("expected Answer::MultivariateDivision"),
        Ok(Settled::State(state)) => {
            panic!("expected Answer::MultivariateDivision, got state {state:?}")
        }
        Ok(_) => panic!("expected Answer::MultivariateDivision, got unhandled settled variant"),
        Err(err) => panic!(
            "expected Answer::MultivariateDivision, got error {:?}",
            err.kind()
        ),
    }
}

fn mfactor_value(outcome: &Outcome) -> &MultivariateFactorization {
    match outcome.result() {
        Ok(Settled::Value(Answer::MultivariateFactorization(fac))) => fac,
        Ok(Settled::Value(_)) => panic!("expected Answer::MultivariateFactorization"),
        Ok(Settled::State(state)) => {
            panic!("expected Answer::MultivariateFactorization, got state {state:?}")
        }
        Ok(_) => {
            panic!("expected Answer::MultivariateFactorization, got unhandled settled variant")
        }
        Err(err) => panic!(
            "expected Answer::MultivariateFactorization, got error {:?}",
            err.kind()
        ),
    }
}

fn assert_mpoly_eq(
    actual: &MultivariatePolynomial<Rationals>,
    expected: &MultivariatePolynomial<Rationals>,
    label: &str,
) {
    assert_eq!(actual.monomials(), expected.monomials(), "{label}");
    assert_eq!(actual.coefficients(), expected.coefficients(), "{label}");
}

fn expand_mpoly_in(
    ring: &MultivariateRing<Rationals>,
    source: &str,
    ctx: &mut Context,
) -> MultivariatePolynomial<Rationals> {
    let term = parse(source, ctx).expect(source);
    ring.expand(&term, ctx).expect(source)
}

fn is_ascii_ident(text: &str) -> bool {
    let mut bytes = text.bytes();
    bytes
        .next()
        .is_some_and(|first| first.is_ascii_alphabetic() || first == b'_')
        && bytes.all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
}

/// Parses the display grammar of `multivariate-ring`:
/// `Q[<v1>,<v2>]; order: <order>` (or `Q[]; order: <order>`).
fn parse_multivariate_ring_display(
    text: &str,
    ctx: &mut Context,
) -> Result<MultivariateRing<Rationals>, String> {
    if !text.bytes().all(|b| (0x20..=0x7E).contains(&b)) {
        return Err("non-printable byte in multivariate-ring display".to_owned());
    }
    let rest = text
        .strip_prefix("Q[")
        .ok_or_else(|| "missing `Q[` prefix".to_owned())?;
    let (vars_str, order_str) = rest
        .split_once("]; order: ")
        .ok_or_else(|| "missing `]; order: ` separator".to_owned())?;
    let vars: Vec<&str> = if vars_str.is_empty() {
        Vec::new()
    } else {
        let mut names = Vec::new();
        for name in vars_str.split(',') {
            if !is_ascii_ident(name) {
                return Err(format!("invalid variable name {name:?}"));
            }
            names.push(name);
        }
        names
    };
    let order = match order_str {
        "lex" => MonomialOrder::Lex,
        "grlex" => MonomialOrder::GradedLex,
        "grevlex" => MonomialOrder::GradedReverseLex,
        other => return Err(format!("unknown monomial order {other:?}")),
    };
    MultivariateRing::new(Rationals, &vars, order, ctx)
        .map_err(|err| format!("ring construction failed: {:?}", err.kind()))
}

/// Parses the display grammar of `multivariate-polynomial` in `ring`.
fn parse_multivariate_polynomial_display(
    ring: &MultivariateRing<Rationals>,
    text: &str,
    ctx: &mut Context,
) -> Result<MultivariatePolynomial<Rationals>, String> {
    if text.is_empty() || !text.bytes().all(|b| (0x20..=0x7E).contains(&b)) {
        return Err("empty or non-printable multivariate-polynomial display".to_owned());
    }
    let term = parse(text, ctx).map_err(|err| format!("parse failed: {:?}", err.kind()))?;
    ring.expand(&term, ctx)
        .map_err(|err| format!("expand failed: {:?}", err.kind()))
}

type ParsedMultivariateDivisionDisplay = (
    Vec<MultivariatePolynomial<Rationals>>,
    MultivariatePolynomial<Rationals>,
);

/// Parses the display grammar of `multivariate-division`:
/// `quotients: [<q_1>; <q_2>]; remainder: <r>` (or `quotients: []; remainder: <r>`).
fn parse_multivariate_division_display(
    ring: &MultivariateRing<Rationals>,
    text: &str,
    ctx: &mut Context,
) -> Result<ParsedMultivariateDivisionDisplay, String> {
    if !text.bytes().all(|b| (0x20..=0x7E).contains(&b)) {
        return Err("non-printable byte in multivariate-division display".to_owned());
    }
    let rest = text
        .strip_prefix("quotients: [")
        .ok_or_else(|| "missing `quotients: [` prefix".to_owned())?;
    let (quots_str, rem_str) = rest
        .split_once("]; remainder: ")
        .ok_or_else(|| "missing `]; remainder: ` separator".to_owned())?;
    let mut quotients = Vec::new();
    if !quots_str.is_empty() {
        for piece in quots_str.split("; ") {
            quotients.push(parse_multivariate_polynomial_display(ring, piece, ctx)?);
        }
    }
    let remainder = parse_multivariate_polynomial_display(ring, rem_str, ctx)?;
    Ok((quotients, remainder))
}

type ParsedMultivariateFactorizationDisplay = (
    MultivariateRing<Rationals>,
    Rational,
    Vec<(MultivariatePolynomial<Rationals>, u64)>,
);

/// Parses the display grammar of `multivariate-factorization`:
/// `ring: <ring>; coefficient: <c>; factors: none` or
/// `ring: <ring>; coefficient: <c>; factors: (<f_1>)^<m_1>, ...`.
fn parse_multivariate_factorization_display(
    text: &str,
    ctx: &mut Context,
) -> Result<ParsedMultivariateFactorizationDisplay, String> {
    if !text.bytes().all(|b| (0x20..=0x7E).contains(&b)) {
        return Err("non-printable byte in multivariate-factorization display".to_owned());
    }
    let rest = text
        .strip_prefix("ring: ")
        .ok_or_else(|| "missing `ring: ` prefix".to_owned())?;
    let (ring_str, rest) = rest
        .split_once("; coefficient: ")
        .ok_or_else(|| "missing `; coefficient: ` separator".to_owned())?;
    let ring = parse_multivariate_ring_display(ring_str, ctx)?;
    let (coeff_str, factors_str) = rest
        .split_once("; factors: ")
        .ok_or_else(|| "missing `; factors: ` separator".to_owned())?;
    let leading = parse_rational_text(coeff_str, ctx)?;
    if factors_str == "none" {
        return Ok((ring, leading, Vec::new()));
    }
    if factors_str.is_empty() {
        return Err("empty factors list".to_owned());
    }
    let mut factors = Vec::new();
    for item in factors_str.split(", ") {
        let inner = item
            .strip_prefix('(')
            .ok_or_else(|| format!("factor missing `(`: {item:?}"))?;
        let close = matching_close_paren(inner)
            .ok_or_else(|| format!("factor missing closing `)`: {item:?}"))?;
        let poly = parse_multivariate_polynomial_display(&ring, &inner[..close], ctx)?;
        let mult_str = inner[close + 1..]
            .strip_prefix('^')
            .ok_or_else(|| format!("factor missing `^`: {item:?}"))?;
        let mult: u64 = mult_str
            .parse()
            .map_err(|_| format!("invalid factor multiplicity {mult_str:?}"))?;
        if mult == 0 {
            return Err("zero multiplicity".to_owned());
        }
        factors.push((poly, mult));
    }
    Ok((ring, leading, factors))
}

/// Builds a minimal valid request for any of the eight multivariate commands
/// using the supplied `variables` and `monomial_order` role texts.
fn base_multivariate_request(op: &str, vars: &str, order: &str, input: &str) -> Request {
    let var = if op == "mdiff" { "x" } else { "" };
    let req = Request::new(op, var, input)
        .with_operand("variables", vars)
        .with_operand("monomial_order", order);
    match op {
        "mgcd" => req.with_operand("right", "1"),
        _ => req,
    }
}

const MULTIVARIATE_OPS: [&str; 8] = [
    "poly-ring",
    "mpoly",
    "mdiv",
    "mgcd",
    "mfactor",
    "mp-at",
    "msubs",
    "mdiff",
];

#[test]
fn multivariate_ring_and_order_request_fields_and_errors() {
    // 1. Empty variable ring `Q[]` (`""` and whitespace-only `"   "`) across all 8 commands.
    for vars in ["", "   "] {
        for op in MULTIVARIATE_OPS {
            let input = if op == "poly-ring" { "" } else { "3/2" };
            let req = base_multivariate_request(op, vars, "lex", input);
            let (outcome, _) = run(&req, Limits::new());
            if op == "mdiff" {
                // `mdiff` parses `Q[]` cleanly and then rejects `variable = "x"` as not in `Q[]`.
                let err = error(&outcome);
                assert_fault(err, FaultKind::UnknownSymbol, None);
                assert!(err.frames().is_empty(), "{:?}", err.frames());
            } else {
                assert!(
                    outcome.result().is_ok(),
                    "empty ring Q[] failed for op={op} vars={vars:?}: {:?}",
                    outcome.result()
                );
                let text = line(&outcome);
                assert_shape(&text, &outcome);
            }
        }
    }

    // 2. All three monomial orders (`lex`, `grlex`, `grevlex`, plus trimmed) across all 8 commands.
    for (order_text, expected_order) in [
        ("lex", MonomialOrder::Lex),
        ("grlex", MonomialOrder::GradedLex),
        ("grevlex", MonomialOrder::GradedReverseLex),
        ("  grlex  ", MonomialOrder::GradedLex),
    ] {
        for op in MULTIVARIATE_OPS {
            let mut req = base_multivariate_request(op, "x, y", order_text, "x + y");
            if op == "mp-at" {
                req = req.with_operand("value", "1").with_operand("value", "2");
            }
            let (outcome, _) = run(&req, Limits::new());
            assert!(
                outcome.result().is_ok(),
                "order {order_text:?} failed for op={op}"
            );
            match outcome.result() {
                Ok(Settled::Value(Answer::MultivariateRing(r))) => {
                    assert_eq!(r.order(), expected_order);
                    assert_eq!(r.variables(), ["x", "y"]);
                }
                Ok(Settled::Value(Answer::MultivariatePolynomial(mp))) => {
                    assert_eq!(mp.ring().order(), expected_order);
                }
                Ok(Settled::Value(Answer::MultivariateDivision(d))) => {
                    assert_eq!(d.ring().order(), expected_order);
                }
                Ok(Settled::Value(Answer::MultivariateFactorization(f))) => {
                    assert_eq!(f.ring().order(), expected_order);
                }
                Ok(Settled::Value(Answer::Term(t))) => {
                    assert_eq!(op, "mp-at");
                    assert!(is(t, "3"));
                }
                other => panic!("unexpected outcome for {op}: {other:?}"),
            }
        }
    }

    // 3. Missing required roles (`variables` or `monomial_order`) -> Syntax, no span/frame.
    for op in MULTIVARIATE_OPS {
        let var = if op == "mdiff" { "x" } else { "" };
        for req in [
            Request::new(op, var, "x").with_operand("monomial_order", "lex"),
            Request::new(op, var, "x").with_operand("variables", "x"),
            Request::new(op, var, "x"),
        ] {
            let (outcome, _) = run(&req, Limits::new());
            let err = error(&outcome);
            assert_fault(err, FaultKind::Syntax, None);
            assert!(err.frames().is_empty(), "{op}: {:?}", err.frames());
            let serialized = line(&outcome);
            assert!(serialized.starts_with("error\t"), "{serialized}");
        }
    }

    // 4. Duplicate non-repeatable roles -> Syntax with operand frame.
    for op in MULTIVARIATE_OPS {
        let dup_vars =
            base_multivariate_request(op, "x", "lex", "x").with_operand("variables", "y");
        let expected_idx = dup_vars.operands.len() as u64;
        let (outcome, _) = run(&dup_vars, Limits::new());
        let err = error(&outcome);
        assert_fault(err, FaultKind::Syntax, None);
        assert_eq!(frames(err), [(op, expected_idx)]);
        let serialized = line(&outcome);
        assert!(serialized.starts_with("error-at\t"), "{serialized}");
        assert!(
            serialized.ends_with(&format!("\t{expected_idx}\n")),
            "{serialized}"
        );

        let dup_order =
            base_multivariate_request(op, "x", "lex", "x").with_operand("monomial_order", "grlex");
        let expected_idx = dup_order.operands.len() as u64;
        let (outcome, _) = run(&dup_order, Limits::new());
        let err = error(&outcome);
        assert_fault(err, FaultKind::Syntax, None);
        assert_eq!(frames(err), [(op, expected_idx)]);
    }

    // 5. Unknown roles -> Unsupported with operand frame.
    for op in MULTIVARIATE_OPS {
        let req = base_multivariate_request(op, "x", "lex", "x").with_operand("scope", "x: real");
        let expected_idx = req.operands.len() as u64;
        let (outcome, _) = run(&req, Limits::new());
        let err = error(&outcome);
        assert_fault(err, FaultKind::Unsupported, None);
        assert_eq!(frames(err), [(op, expected_idx)]);
        let serialized = line(&outcome);
        assert!(serialized.starts_with("error-at\t"), "{serialized}");
        assert!(
            serialized.ends_with(&format!("\t{expected_idx}\n")),
            "{serialized}"
        );
    }

    // 6. Repeated, invalid, and empty-segment variable names -> Syntax; reserved names -> Unsupported.
    let bad_vars = [
        ("x,x", FaultKind::Syntax, Span::new(2, 3)),
        ("2x", FaultKind::Syntax, Span::new(0, 1)),
        ("x,", FaultKind::Syntax, Span::new(2, 2)),
        (",x", FaultKind::Syntax, Span::new(0, 0)),
        ("x,,y", FaultKind::Syntax, Span::new(2, 2)),
        ("pi", FaultKind::Unsupported, Span::new(0, 2)),
        ("i", FaultKind::Unsupported, Span::new(0, 1)),
        ("undefined", FaultKind::Unsupported, Span::new(0, 9)),
        ("x, pi", FaultKind::Unsupported, Span::new(3, 5)),
    ];
    for op in MULTIVARIATE_OPS {
        for (vars, expected_kind, expected_span) in bad_vars {
            let req = base_multivariate_request(op, vars, "lex", "x");
            let (outcome, _) = run(&req, Limits::new());
            let err = error(&outcome);
            assert_fault(err, expected_kind, expected_span);
            assert_eq!(frames(err), [(op, 1)], "op={op} vars={vars:?}");
        }
    }

    // 7. Unknown monomial orders -> Syntax with exact trimmed span & frame.
    let bad_orders = [
        ("bogus", Span::new(0, 5)),
        ("", Span::new(0, 0)),
        ("   ", Span::new(3, 3)),
        ("block", Span::new(0, 5)),
        ("  bogus  ", Span::new(2, 7)),
    ];
    for op in MULTIVARIATE_OPS {
        for (order_text, expected_span) in bad_orders {
            let req = base_multivariate_request(op, "x, y", order_text, "x");
            let (outcome, _) = run(&req, Limits::new());
            let err = error(&outcome);
            assert_fault(err, FaultKind::Syntax, expected_span);
            assert_eq!(frames(err), [(op, 2)], "op={op} order={order_text:?}");
        }
    }
}

#[test]
fn command_entry_positive_examples_for_all_eight_multivariate_commands() {
    let check_ctx = &mut context(wide());

    // 1. `poly-ring`
    let req = Request::new("poly-ring", "", "")
        .with_operand("variables", "x,y")
        .with_operand("monomial_order", "grevlex")
        .with_input_version(3);
    let (outcome, _) = run(&req, Limits::new());
    let ring = mring_value(&outcome);
    assert_eq!(ring.variables(), ["x", "y"]);
    assert_eq!(ring.order(), MonomialOrder::GradedReverseLex);
    let serialized = line(&outcome);
    assert_shape(&serialized, &outcome);
    assert_eq!(
        serialized,
        "answer\t3\t0\t0\tmultivariate-ring\tQ[x,y]; order: grevlex\t-\t-\n"
    );

    // 2. `mpoly`
    let req = Request::new("mpoly", "", "(x + y)^2")
        .with_operand("variables", "x, y")
        .with_operand("monomial_order", "lex");
    let (outcome, _) = run(&req, Limits::new());
    let mp = mpoly_value(&outcome);
    let exp = expand_mpoly_in(mp.ring(), "x^2 + 2*x*y + y^2", check_ctx);
    assert_mpoly_eq(mp.polynomial(), &exp, "mpoly (x+y)^2");
    let serialized = line(&outcome);
    assert_shape(&serialized, &outcome);
    assert_eq!(
        serialized,
        "answer\t0\t0\t0\tmultivariate-polynomial\tx^2 + 2*x*y + y^2\t-\t-\n"
    );

    // 3. `mdiv` (0 divisors and 2 divisors)
    let req0 = Request::new("mdiv", "", "x^2 + 1")
        .with_operand("variables", "x, y")
        .with_operand("monomial_order", "lex");
    let (out0, _) = run(&req0, Limits::new());
    let div0 = mdiv_value(&out0);
    assert!(div0.quotients().is_empty());
    let exp_r0 = expand_mpoly_in(div0.ring(), "x^2 + 1", check_ctx);
    assert_mpoly_eq(div0.remainder(), &exp_r0, "mdiv 0 divisors");
    let line0 = line(&out0);
    assert_shape(&line0, &out0);
    assert_eq!(
        line0,
        "answer\t0\t0\t0\tmultivariate-division\tquotients: []; remainder: x^2 + 1\t-\t-\n"
    );

    let req2 = Request::new("mdiv", "", "x*y^2 + y^3 + 1")
        .with_operand("variables", "x, y")
        .with_operand("monomial_order", "lex")
        .with_operand("divisor", "x*y - 1")
        .with_operand("divisor", "y^2 - 1");
    let (out2, _) = run(&req2, Limits::new());
    let div2 = mdiv_value(&out2);
    assert_eq!(div2.quotients().len(), 2);
    let exp_y = expand_mpoly_in(div2.ring(), "y", check_ctx);
    let exp_rem = expand_mpoly_in(div2.ring(), "2*y + 1", check_ctx);
    assert_mpoly_eq(&div2.quotients()[0], &exp_y, "mdiv q0");
    assert_mpoly_eq(&div2.quotients()[1], &exp_y, "mdiv q1");
    assert_mpoly_eq(div2.remainder(), &exp_rem, "mdiv rem");
    let line2 = line(&out2);
    assert_shape(&line2, &out2);
    assert_eq!(
        line2,
        "answer\t0\t0\t0\tmultivariate-division\tquotients: [y; y]; remainder: 2*y + 1\t-\t-\n"
    );

    // 4. `mgcd`
    let req = Request::new("mgcd", "", "x^2 - y^2")
        .with_operand("variables", "x, y")
        .with_operand("monomial_order", "lex")
        .with_operand("right", "x + y");
    let (outcome, _) = run(&req, Limits::new());
    let gcd = mpoly_value(&outcome);
    let exp_gcd = expand_mpoly_in(gcd.ring(), "x + y", check_ctx);
    assert_mpoly_eq(gcd.polynomial(), &exp_gcd, "mgcd x^2-y^2, x+y");
    let serialized = line(&outcome);
    assert_shape(&serialized, &outcome);
    assert_eq!(
        serialized,
        "answer\t0\t0\t0\tmultivariate-polynomial\tx + y\t-\t-\n"
    );

    // 5. `mfactor`
    let req = Request::new("mfactor", "", "6*(x + y)^2*(x - y)")
        .with_operand("variables", "x, y")
        .with_operand("monomial_order", "lex");
    let (outcome, _) = run(&req, Limits::new());
    let fac = mfactor_value(&outcome);
    assert_eq!(fac.leading(), &Rational::from(6_i64));
    assert_eq!(fac.factors().len(), 2);
    let exp_f0 = expand_mpoly_in(fac.ring(), "x - y", check_ctx);
    let exp_f1 = expand_mpoly_in(fac.ring(), "x + y", check_ctx);
    assert_mpoly_eq(fac.factors()[0].factor(), &exp_f0, "mfactor f0");
    assert_eq!(fac.factors()[0].multiplicity(), 1);
    assert_mpoly_eq(fac.factors()[1].factor(), &exp_f1, "mfactor f1");
    assert_eq!(fac.factors()[1].multiplicity(), 2);
    let serialized = line(&outcome);
    assert_shape(&serialized, &outcome);
    assert_eq!(
        serialized,
        "answer\t0\t0\t0\tmultivariate-factorization\tring: Q[x,y]; order: lex; coefficient: 6; factors: (x - y)^1, (x + y)^2\t-\t-\n"
    );

    // 6. `mp-at` (`Q[]` and `Q[x,y]`)
    let req_empty = Request::new("mp-at", "", "1/2")
        .with_operand("variables", "")
        .with_operand("monomial_order", "lex");
    let (out_empty, _) = run(&req_empty, Limits::new());
    assert!(is(value(&out_empty), "1/2"));
    let line_empty = line(&out_empty);
    assert_shape(&line_empty, &out_empty);
    assert_eq!(line_empty, "value\t0\t0\t0\t1/2\n");

    let req_pt = Request::new("mp-at", "", "(x + y)^3")
        .with_operand("variables", "x, y")
        .with_operand("monomial_order", "lex")
        .with_operand("value", "1/2")
        .with_operand("value", "-2/3");
    let (out_pt, _) = run(&req_pt, Limits::new());
    assert!(is(value(&out_pt), "-1/216"));
    let line_pt = line(&out_pt);
    assert_shape(&line_pt, &out_pt);
    assert_eq!(line_pt, "value\t0\t0\t0\t-1/216\n");

    // 7. `msubs` (simultaneous swap `x=y`, `y=x`)
    let req = Request::new("msubs", "", "x + 2*y")
        .with_operand("variables", "x, y")
        .with_operand("monomial_order", "lex")
        .with_operand("binding", "x = y")
        .with_operand("binding", "y = x");
    let (outcome, _) = run(&req, Limits::new());
    let sub = mpoly_value(&outcome);
    let exp_sub = expand_mpoly_in(sub.ring(), "2*x + y", check_ctx);
    assert_mpoly_eq(sub.polynomial(), &exp_sub, "msubs simultaneous swap");
    let serialized = line(&outcome);
    assert_shape(&serialized, &outcome);
    assert_eq!(
        serialized,
        "answer\t0\t0\t0\tmultivariate-polynomial\t2*x + y\t-\t-\n"
    );

    // 8. `mdiff`
    let req = Request::new("mdiff", "x", "x^2*y + 3*y^3")
        .with_operand("variables", "x, y")
        .with_operand("monomial_order", "lex");
    let (outcome, _) = run(&req, Limits::new());
    let deriv = mpoly_value(&outcome);
    let exp_deriv = expand_mpoly_in(deriv.ring(), "2*x*y", check_ctx);
    assert_mpoly_eq(deriv.polynomial(), &exp_deriv, "mdiff x^2*y + 3*y^3");
    let serialized = line(&outcome);
    assert_shape(&serialized, &outcome);
    assert_eq!(
        serialized,
        "answer\t0\t0\t0\tmultivariate-polynomial\t2*x*y\t-\t-\n"
    );
}

#[test]
fn command_entry_negative_examples_for_all_eight_multivariate_commands() {
    // 1. `poly-ring`: duplicate/malformed/reserved variables & unknown order
    let dup = Request::new("poly-ring", "", "")
        .with_operand("variables", "x,x")
        .with_operand("monomial_order", "lex");
    let (outcome, _) = run(&dup, Limits::new());
    let err = error(&outcome);
    assert_fault(err, FaultKind::Syntax, Span::new(2, 3));
    assert_eq!(frames(err), [("poly-ring", 1)]);
    assert_shape(&line(&outcome), &outcome);

    let bad_ident = Request::new("poly-ring", "", "")
        .with_operand("variables", "1x")
        .with_operand("monomial_order", "lex");
    let (outcome, _) = run(&bad_ident, Limits::new());
    let err = error(&outcome);
    assert_fault(err, FaultKind::Syntax, Span::new(0, 1));
    assert_eq!(frames(err), [("poly-ring", 1)]);
    assert_shape(&line(&outcome), &outcome);

    let reserved_in_ring = Request::new("poly-ring", "", "")
        .with_operand("variables", "x, pi")
        .with_operand("monomial_order", "lex");
    let (outcome, _) = run(&reserved_in_ring, Limits::new());
    let err = error(&outcome);
    assert_fault(err, FaultKind::Unsupported, Span::new(3, 5));
    assert_eq!(frames(err), [("poly-ring", 1)]);
    assert_shape(&line(&outcome), &outcome);

    let bad_ord = Request::new("poly-ring", "", "")
        .with_operand("variables", "x,y")
        .with_operand("monomial_order", "bogus");
    let (outcome, _) = run(&bad_ord, Limits::new());
    let err = error(&outcome);
    assert_fault(err, FaultKind::Syntax, Span::new(0, 5));
    assert_eq!(frames(err), [("poly-ring", 2)]);

    // 2. `mpoly`: unknown symbol & non-polynomial (`1/x`)
    let unk = Request::new("mpoly", "", "z + 1")
        .with_operand("variables", "x, y")
        .with_operand("monomial_order", "lex");
    let (outcome, _) = run(&unk, Limits::new());
    let err = error(&outcome);
    assert_fault(err, FaultKind::UnknownSymbol, None);
    assert_eq!(frames(err), [("mpoly", 0)]);

    let nonpoly = Request::new("mpoly", "", "1/x")
        .with_operand("variables", "x, y")
        .with_operand("monomial_order", "lex");
    let (outcome, _) = run(&nonpoly, Limits::new());
    let err = error(&outcome);
    assert_fault(err, FaultKind::NotPolynomial, None);
    assert_eq!(frames(err), [("mpoly", 0)]);

    // 3. `mdiv`: zero divisor -> DivisionByZero
    let zero_div = Request::new("mdiv", "", "x^2")
        .with_operand("variables", "x, y")
        .with_operand("monomial_order", "lex")
        .with_operand("divisor", "0");
    let (outcome, _) = run(&zero_div, Limits::new());
    let err = error(&outcome);
    assert_fault(err, FaultKind::DivisionByZero, None);
    assert_eq!(frames(err), [("mdiv", 0)]);

    // 4. `mgcd`: missing `right` -> Syntax (no frame); non-polynomial `right` -> NotPolynomial at operand 3
    let missing_right = Request::new("mgcd", "", "x + y")
        .with_operand("variables", "x, y")
        .with_operand("monomial_order", "lex");
    let (outcome, _) = run(&missing_right, Limits::new());
    let err = error(&outcome);
    assert_fault(err, FaultKind::Syntax, None);
    assert!(err.frames().is_empty());

    let nonpoly_right = Request::new("mgcd", "", "x + y")
        .with_operand("variables", "x, y")
        .with_operand("monomial_order", "lex")
        .with_operand("right", "1/y");
    let (outcome, _) = run(&nonpoly_right, Limits::new());
    let err = error(&outcome);
    assert_fault(err, FaultKind::NotPolynomial, None);
    assert_eq!(frames(err), [("mgcd", 3)]);

    // 5. `mfactor`: non-polynomial & `--work 0` (`ResourceLimit(Work)`)
    let nonpoly_fac = Request::new("mfactor", "", "1/x")
        .with_operand("variables", "x, y")
        .with_operand("monomial_order", "lex");
    let (outcome, _) = run(&nonpoly_fac, Limits::new());
    let err = error(&outcome);
    assert_fault(err, FaultKind::NotPolynomial, None);
    assert_eq!(frames(err), [("mfactor", 0)]);

    let zero_work = Request::new("mfactor", "", "x + y")
        .with_operand("variables", "x, y")
        .with_operand("monomial_order", "lex");
    let (outcome, _) = run(&zero_work, Limits::new().with_max_work(0));
    assert_limit(error(&outcome), LimitField::Work);

    // 6. `mp-at`: wrong value count (`OutsideDomain`) & symbolic value (`UnknownSymbol` with `value` frame)
    let bad_count = Request::new("mp-at", "", "x + y")
        .with_operand("variables", "x, y")
        .with_operand("monomial_order", "lex")
        .with_operand("value", "1");
    let (outcome, _) = run(&bad_count, Limits::new());
    let err = error(&outcome);
    assert_fault(err, FaultKind::OutsideDomain, None);
    assert_eq!(frames(err), [("mp-at", 0)]);

    let sym_val = Request::new("mp-at", "", "x + y")
        .with_operand("variables", "x, y")
        .with_operand("monomial_order", "lex")
        .with_operand("value", "1")
        .with_operand("value", "y");
    let (outcome, _) = run(&sym_val, Limits::new());
    let err = error(&outcome);
    assert_fault(err, FaultKind::UnknownSymbol, None);
    assert_eq!(frames(err), [("mp-at", 4)]);

    // 7. `msubs`: all binding shape errors -> `FaultKind::InvalidBinding` with `binding` frame & exact span
    let invalid_bindings = [
        ("x", Span::new(0, 1)),
        ("  x  ", Span::new(2, 3)),
        ("=1", Span::new(0, 0)),
        ("2x=1", Span::new(0, 2)),
        ("pi=1", Span::new(0, 2)),
        ("i=1", Span::new(0, 1)),
        ("undefined=1", Span::new(0, 9)),
        ("x=", Span::new(2, 2)),
        ("x =   ", Span::new(6, 6)),
        ("x==1", Span::new(1, 3)),
        ("x!=1", Span::new(1, 3)),
        ("x<=1", Span::new(1, 3)),
        ("x>=1", Span::new(1, 3)),
    ];
    for (binding, expected_span) in invalid_bindings {
        let req = Request::new("msubs", "", "x + y")
            .with_operand("variables", "x, y")
            .with_operand("monomial_order", "lex")
            .with_operand("binding", binding);
        let (outcome, _) = run(&req, Limits::new());
        let err = error(&outcome);
        assert_fault(err, FaultKind::InvalidBinding, expected_span);
        assert_eq!(frames(err), [("msubs", 3)], "binding={binding:?}");
        let serialized = line(&outcome);
        assert!(serialized.starts_with("error-at\t"), "{serialized}");
        assert!(serialized.contains("\tInvalidBinding\t"), "{serialized}");
        assert!(serialized.ends_with("\t3\n"), "{serialized}");
    }

    // Duplicate binding -> InvalidBinding at second binding operand (index 4)
    let dup_bind = Request::new("msubs", "", "x")
        .with_operand("variables", "x, y")
        .with_operand("monomial_order", "lex")
        .with_operand("binding", "x=1")
        .with_operand("binding", "x=2");
    let (outcome, _) = run(&dup_bind, Limits::new());
    let err = error(&outcome);
    assert_fault(err, FaultKind::InvalidBinding, Span::new(0, 1));
    assert_eq!(frames(err), [("msubs", 4)]);

    // Non-empty RHS errors with shifted spans & operand frame
    let rhs_div0_span = {
        let mut c = context(Limits::new());
        parse("1/0", &mut c)
            .unwrap_err()
            .span()
            .and_then(|s| Span::new(s.start() + 4, s.end() + 4))
    };
    let rhs_div0 = Request::new("msubs", "", "x")
        .with_operand("variables", "x, y")
        .with_operand("monomial_order", "lex")
        .with_operand("binding", "x = 1/0");
    let (outcome, _) = run(&rhs_div0, Limits::new());
    let err = error(&outcome);
    assert_fault(err, FaultKind::DivisionByZero, rhs_div0_span);
    assert_eq!(frames(err), [("msubs", 3)]);

    let rhs_syn = Request::new("msubs", "", "x")
        .with_operand("variables", "x, y")
        .with_operand("monomial_order", "lex")
        .with_operand("binding", "x = 1 +");
    let (outcome, _) = run(&rhs_syn, Limits::new());
    let err = error(&outcome);
    assert_fault(err, FaultKind::Syntax, Span::new(7, 7));
    assert_eq!(frames(err), [("msubs", 3)]);

    let rhs_nonpoly = Request::new("msubs", "", "x")
        .with_operand("variables", "x, y")
        .with_operand("monomial_order", "lex")
        .with_operand("binding", "x = y^(-1)");
    let (outcome, _) = run(&rhs_nonpoly, Limits::new());
    let err = error(&outcome);
    assert_fault(err, FaultKind::NotPolynomial, None);
    assert_eq!(frames(err), [("msubs", 3)]);

    // Unbound ring symbol on LHS -> UnknownSymbol with operand frame
    let unbound = Request::new("msubs", "", "x")
        .with_operand("variables", "x, y")
        .with_operand("monomial_order", "lex")
        .with_operand("binding", "z = 1");
    let (outcome, _) = run(&unbound, Limits::new());
    let err = error(&outcome);
    assert_fault(err, FaultKind::UnknownSymbol, None);
    assert_eq!(frames(err), [("msubs", 3)]);

    // 8. `mdiff`: malformed/reserved `Request.variable` at step 5 (no span/frame) and unknown ring symbol
    for bad_var in ["", "1x", "x y"] {
        let req = Request::new("mdiff", bad_var, "x")
            .with_operand("variables", "x, y")
            .with_operand("monomial_order", "lex");
        let (outcome, _) = run(&req, Limits::new());
        let err = error(&outcome);
        assert_fault(err, FaultKind::Syntax, None);
        assert!(err.frames().is_empty(), "mdiff bad_var={bad_var:?}");
    }
    for reserved in ["pi", "i", "undefined"] {
        let req = Request::new("mdiff", reserved, "x")
            .with_operand("variables", "x, y")
            .with_operand("monomial_order", "lex");
        let (outcome, _) = run(&req, Limits::new());
        let err = error(&outcome);
        assert_fault(err, FaultKind::Unsupported, None);
        assert!(err.frames().is_empty(), "mdiff reserved={reserved:?}");
    }
    // Steps 3 and 4 charge 4 work units for the two required operands; `max_work = 5`
    // fails specifically at step 5's `request.variable` charge ("x", cost 2), unframed.
    let step5_work_mdiff = Request::new("mdiff", "x", "x + y")
        .with_operand("variables", "x, y")
        .with_operand("monomial_order", "lex");
    let (outcome, _) = run(&step5_work_mdiff, Limits::new().with_max_work(5));
    let err = error(&outcome);
    assert_limit(err, LimitField::Work);
    assert_eq!(err.span(), None);
    assert!(err.frames().is_empty());

    let not_in_ring = Request::new("mdiff", "z", "x + y")
        .with_operand("variables", "x, y")
        .with_operand("monomial_order", "lex");
    let (outcome, _) = run(&not_in_ring, Limits::new());
    let err = error(&outcome);
    assert_fault(err, FaultKind::UnknownSymbol, None);
    assert!(err.frames().is_empty());

    let not_in_ring_before_input = Request::new("mdiff", "z", "1/0")
        .with_operand("variables", "x, y")
        .with_operand("monomial_order", "lex");
    let (outcome, _) = run(&not_in_ring_before_input, Limits::new());
    let err = error(&outcome);
    assert_fault(err, FaultKind::UnknownSymbol, None);
    assert!(err.frames().is_empty());
}

#[test]
fn mp_at_value_count_mismatch_reports_outside_domain() {
    let cases: [(&str, &str, &[&str]); 4] = [
        ("x, y", "x + y", &[]),
        ("x, y", "x + y", &["1"]),
        ("x, y", "x + y", &["1", "2", "3"]),
        ("", "1/2", &["1"]),
    ];
    for (idx, (vars, input, vals)) in cases.iter().enumerate() {
        let mut req = Request::new("mp-at", "", input)
            .with_operand("variables", vars)
            .with_operand("monomial_order", "lex");
        for val in *vals {
            req = req.with_operand("value", val);
        }
        let (outcome, _) = run(&req, Limits::new());
        let err = error(&outcome);
        assert_fault_safe(err, FaultKind::OutsideDomain, None, idx);
        assert_eq!(frames(err), [("mp-at", 0)], "case={idx}");
        let serialized = line(&outcome);
        assert_shape(&serialized, &outcome);
        assert!(serialized.contains("\tOutsideDomain\t"), "{serialized}");
    }
}

#[test]
fn multivariate_value_kinds_display_and_parse_back() {
    let parse_ctx = &mut context(wide());
    let held = Storage::new(2, 16);

    let check_serialize_p0 = |outcome: &Outcome, case_idx: usize| -> String {
        let mut c1 = context(Limits::new());
        let g1 = c1.reserve(held).unwrap();
        let b1 = serialize(outcome, &mut c1).unwrap();
        let full = u64::try_from(b1.len()).unwrap();
        assert_eq!(c1.output_used(), full, "output_used case={case_idx}");
        assert_eq!(c1.retained(), held, "retained c1 case={case_idx}");
        c1.release(g1);

        let mut c2 = context(Limits::new());
        let b2 = serialize(outcome, &mut c2).unwrap();
        assert_eq!(b1, b2, "non-deterministic serialize case={case_idx}");
        assert_eq!(c2.output_used(), full);
        assert_eq!(c2.retained(), Storage::ZERO);

        // Exact `max_output_bytes == len` succeeds.
        let mut c_exact = context(Limits::new().with_max_output_bytes(full));
        let b_exact = serialize(outcome, &mut c_exact).unwrap();
        assert_eq!(b_exact, b1, "exact output limit mismatch case={case_idx}");
        assert_eq!(c_exact.output_used(), full);
        assert_eq!(c_exact.retained(), Storage::ZERO);

        // `0`, tab boundaries, and `len - 1` fail with `ResourceLimit(OutputBytes)`,
        // returning no partial output and leaving `retained()` unchanged.
        let mut tight_limits = vec![0_u64, full - 1];
        for (pos, &byte) in b1.iter().enumerate() {
            if byte == b'\t' && pos > 0 && (pos as u64) < full {
                tight_limits.push(pos as u64);
            }
        }
        for allowed in tight_limits {
            let mut c_short = context(Limits::new().with_max_output_bytes(allowed));
            let err = serialize(outcome, &mut c_short).unwrap_err();
            assert_limit_safe(&err, LimitField::OutputBytes, case_idx);
            assert!(c_short.output_used() <= allowed);
            assert_eq!(c_short.retained(), Storage::ZERO);
        }

        // Cancellation at every charge point `1..=K` during `serialize`.
        let probe = CountingProbe::never();
        let mut counted = observed(Limits::new(), FakeClock::at(0), &probe);
        let _ = serialize(outcome, &mut counted).unwrap();
        let total_polls = probe.polls();
        assert!(total_polls > 0, "expected serialize polls case={case_idx}");
        for k in 1..=total_polls {
            let p = CountingProbe::after(k - 1);
            let mut c_cancel = observed(Limits::new(), FakeClock::at(0), &p);
            let err = serialize(outcome, &mut c_cancel).unwrap_err();
            assert_eq!(
                err.kind(),
                ErrorKind::Cancelled,
                "serialize cancel case={case_idx} poll={k}"
            );
            assert_eq!(c_cancel.retained(), Storage::ZERO);
        }

        let text = String::from_utf8(b1).expect("UTF-8 line");
        assert_shape(&text, outcome);
        text
    };

    // 1. `multivariate-ring`: Q[], Q[x,y] across orders & construction-order invariance.
    let ring_pairs = [
        (
            Request::new("poly-ring", "", "")
                .with_operand("variables", "")
                .with_operand("monomial_order", "lex"),
            Request::new("poly-ring", "", "")
                .with_operand("monomial_order", " lex ")
                .with_operand("variables", "   "),
        ),
        (
            Request::new("poly-ring", "", "")
                .with_operand("variables", "x,y")
                .with_operand("monomial_order", "grevlex"),
            Request::new("poly-ring", "", "")
                .with_operand("monomial_order", "grevlex")
                .with_operand("variables", " x , y "),
        ),
        (
            Request::new("poly-ring", "", "")
                .with_operand("variables", "x,y,z")
                .with_operand("monomial_order", "grlex"),
            Request::new("poly-ring", "", "")
                .with_operand("variables", "x, y, z")
                .with_operand("monomial_order", "grlex"),
        ),
    ];
    for (idx, (req_a, req_b)) in ring_pairs.iter().enumerate() {
        let (out_a, _) = run(req_a, Limits::new());
        let (out_b, _) = run(req_b, Limits::new());
        let line_a = check_serialize_p0(&out_a, idx);
        let line_b = check_serialize_p0(&out_b, 10 + idx);
        assert_eq!(line_a, line_b, "ring construction order mismatch idx={idx}");
        let cols = fields(&line_a);
        assert_eq!(cols[4], "multivariate-ring");
        let parsed = parse_multivariate_ring_display(cols[5], parse_ctx).unwrap();
        let orig = mring_value(&out_a);
        assert_eq!(parsed.variables(), orig.variables());
        assert_eq!(parsed.order(), orig.order());
    }

    // 2. `multivariate-polynomial`: zero `0`, constant in `Q[]`, multi-variable & construction-order invariance.
    let poly_pairs = [
        (
            Request::new("mpoly", "", "0")
                .with_operand("variables", "x, y")
                .with_operand("monomial_order", "lex"),
            Request::new("mpoly", "", "x*y - y*x")
                .with_operand("variables", "x, y")
                .with_operand("monomial_order", "lex"),
        ),
        (
            Request::new("mpoly", "", "-3/4")
                .with_operand("variables", "")
                .with_operand("monomial_order", "lex"),
            Request::new("mpoly", "", "-1/2 - 1/4")
                .with_operand("variables", "")
                .with_operand("monomial_order", "lex"),
        ),
        (
            Request::new("mpoly", "", "(x + y)^2")
                .with_operand("variables", "x, y")
                .with_operand("monomial_order", "lex"),
            Request::new("mpoly", "", "y^2 + 2*x*y + x^2")
                .with_operand("variables", "x, y")
                .with_operand("monomial_order", "lex"),
        ),
        (
            Request::new("mpoly", "", "x^2*y + y^3 - 3/2*x*z + 1")
                .with_operand("variables", "x, y, z")
                .with_operand("monomial_order", "grevlex"),
            Request::new("mpoly", "", "1 - 3/2*z*x + y^3 + y*x^2")
                .with_operand("variables", "x, y, z")
                .with_operand("monomial_order", "grevlex"),
        ),
    ];
    for (idx, (req_a, req_b)) in poly_pairs.iter().enumerate() {
        let (out_a, _) = run(req_a, Limits::new());
        let (out_b, _) = run(req_b, Limits::new());
        let line_a = check_serialize_p0(&out_a, 20 + idx);
        let line_b = check_serialize_p0(&out_b, 30 + idx);
        assert_eq!(line_a, line_b, "poly construction order mismatch idx={idx}");
        let cols = fields(&line_a);
        assert_eq!(cols[4], "multivariate-polynomial");
        let orig = mpoly_value(&out_a);
        let parsed =
            parse_multivariate_polynomial_display(orig.ring(), cols[5], parse_ctx).unwrap();
        assert_mpoly_eq(&parsed, orig.polynomial(), "mpoly parse-back");
    }

    // 3. `multivariate-division`: 0 divisors (`quotients: []; remainder: ...`) and 2 divisors.
    let div_pairs = [
        (
            Request::new("mdiv", "", "(x + y)*(x - y)")
                .with_operand("variables", "x, y")
                .with_operand("monomial_order", "lex"),
            Request::new("mdiv", "", "x^2 - y^2")
                .with_operand("variables", "x, y")
                .with_operand("monomial_order", "lex"),
        ),
        (
            Request::new("mdiv", "", "x*y^2 + y^3 + 1")
                .with_operand("variables", "x, y")
                .with_operand("monomial_order", "lex")
                .with_operand("divisor", "x*y - 1")
                .with_operand("divisor", "y^2 - 1"),
            Request::new("mdiv", "", "1 + y^3 + y^2*x")
                .with_operand("variables", "x, y")
                .with_operand("monomial_order", "lex")
                .with_operand("divisor", "-1 + y*x")
                .with_operand("divisor", "-1 + y^2"),
        ),
    ];
    for (idx, (req_a, req_b)) in div_pairs.iter().enumerate() {
        let (out_a, _) = run(req_a, Limits::new());
        let (out_b, _) = run(req_b, Limits::new());
        let line_a = check_serialize_p0(&out_a, 40 + idx);
        let line_b = check_serialize_p0(&out_b, 50 + idx);
        assert_eq!(line_a, line_b, "div construction order mismatch idx={idx}");
        let cols = fields(&line_a);
        assert_eq!(cols[4], "multivariate-division");
        let orig = mdiv_value(&out_a);
        let (parsed_quots, parsed_rem) =
            parse_multivariate_division_display(orig.ring(), cols[5], parse_ctx).unwrap();
        assert_eq!(parsed_quots.len(), orig.quotients().len());
        for (p_q, o_q) in parsed_quots.iter().zip(orig.quotients()) {
            assert_mpoly_eq(p_q, o_q, "mdiv quotient parse-back");
        }
        assert_mpoly_eq(&parsed_rem, orig.remainder(), "mdiv remainder parse-back");
    }

    // 4. `multivariate-factorization`: zero, constant (`factors: none`), multi-factor/multi-variable.
    let fac_pairs = [
        (
            Request::new("mfactor", "", "0")
                .with_operand("variables", "x, y")
                .with_operand("monomial_order", "lex"),
            Request::new("mfactor", "", "x - x")
                .with_operand("variables", "x, y")
                .with_operand("monomial_order", "lex"),
        ),
        (
            Request::new("mfactor", "", "-5/2")
                .with_operand("variables", "")
                .with_operand("monomial_order", "grevlex"),
            Request::new("mfactor", "", "-2 - 1/2")
                .with_operand("variables", "")
                .with_operand("monomial_order", "grevlex"),
        ),
        (
            Request::new("mfactor", "", "6*(x + y)^2*(x - y)")
                .with_operand("variables", "x, y")
                .with_operand("monomial_order", "lex"),
            Request::new("mfactor", "", "6*(x - y)*(y + x)^2")
                .with_operand("variables", "x, y")
                .with_operand("monomial_order", "lex"),
        ),
    ];
    for (idx, (req_a, req_b)) in fac_pairs.iter().enumerate() {
        let (out_a, _) = run(req_a, Limits::new());
        let (out_b, _) = run(req_b, Limits::new());
        let line_a = check_serialize_p0(&out_a, 60 + idx);
        let line_b = check_serialize_p0(&out_b, 70 + idx);
        assert_eq!(line_a, line_b, "fac construction order mismatch idx={idx}");
        let cols = fields(&line_a);
        assert_eq!(cols[4], "multivariate-factorization");
        let orig = mfactor_value(&out_a);
        let (parsed_ring, parsed_lead, parsed_factors) =
            parse_multivariate_factorization_display(cols[5], parse_ctx).unwrap();
        assert_eq!(parsed_ring.variables(), orig.ring().variables());
        assert_eq!(parsed_ring.order(), orig.ring().order());
        assert_eq!(&parsed_lead, orig.leading());
        assert_eq!(parsed_factors.len(), orig.factors().len());
        for ((p_f, p_m), o_entry) in parsed_factors.iter().zip(orig.factors()) {
            assert_eq!(*p_m, o_entry.multiplicity());
            assert_mpoly_eq(p_f, o_entry.factor(), "mfactor factor parse-back");
        }
    }

    // Negative display-grammar parse-back checks.
    assert!(parse_multivariate_ring_display("Z[x]; order: lex", parse_ctx).is_err());
    assert!(parse_multivariate_ring_display("Q[x]; order: bogus", parse_ctx).is_err());
    assert!(parse_multivariate_factorization_display("ring: Q[x]; order: lex", parse_ctx).is_err());
}

#[test]
fn representative_multivariate_command_inputs_obey_exact_limits_and_cancellation() {
    let find_min_limit = |req: &Request, mut hi: u64, make_limits: &dyn Fn(u64) -> Limits| -> u64 {
        let mut c0 = context(make_limits(0));
        if execute(req, &mut c0).result().is_ok() {
            return 0;
        }
        let mut lo = 0_u64;
        while lo + 1 < hi {
            let mid = lo + (hi - lo) / 2;
            let mut c = context(make_limits(mid));
            if execute(req, &mut c).result().is_ok() {
                hi = mid;
            } else {
                lo = mid;
            }
        }
        hi
    };

    let cases: [(Request, &str); 8] = [
        (
            Request::new("poly-ring", "", "")
                .with_operand("variables", "x,y")
                .with_operand("monomial_order", "grevlex"),
            "answer\t0\t0\t0\tmultivariate-ring\tQ[x,y]; order: grevlex\t-\t-\n",
        ),
        (
            Request::new("mpoly", "", "(x + y)^3")
                .with_operand("variables", "x,y")
                .with_operand("monomial_order", "lex"),
            "answer\t0\t0\t0\tmultivariate-polynomial\tx^3 + 3*x^2*y + 3*x*y^2 + y^3\t-\t-\n",
        ),
        (
            Request::new("mdiv", "", "x*y^2 + y^3 + 1")
                .with_operand("variables", "x,y")
                .with_operand("monomial_order", "lex")
                .with_operand("divisor", "x*y - 1")
                .with_operand("divisor", "y^2 - 1"),
            "answer\t0\t0\t0\tmultivariate-division\tquotients: [y; y]; remainder: 2*y + 1\t-\t-\n",
        ),
        (
            Request::new("mgcd", "", "(x + y + 1)*(x + 2*y + 3)")
                .with_operand("variables", "x,y")
                .with_operand("monomial_order", "lex")
                .with_operand("right", "(x + y + 1)*(x + 2*y + 5)"),
            "answer\t0\t0\t0\tmultivariate-polynomial\tx + y + 1\t-\t-\n",
        ),
        (
            Request::new("mfactor", "", "6*(x + y)^2*(x - y)")
                .with_operand("variables", "x,y")
                .with_operand("monomial_order", "lex"),
            "answer\t0\t0\t0\tmultivariate-factorization\tring: Q[x,y]; order: lex; coefficient: 6; factors: (x - y)^1, (x + y)^2\t-\t-\n",
        ),
        (
            Request::new("mp-at", "", "(x + y)^3")
                .with_operand("variables", "x,y")
                .with_operand("monomial_order", "lex")
                .with_operand("value", "1/2")
                .with_operand("value", "-2/3"),
            "value\t0\t0\t0\t-1/216\n",
        ),
        (
            Request::new("msubs", "", "x + 2*y")
                .with_operand("variables", "x,y")
                .with_operand("monomial_order", "lex")
                .with_operand("binding", "x = y + 1")
                .with_operand("binding", "y = x - 1"),
            "answer\t0\t0\t0\tmultivariate-polynomial\t2*x + y - 1\t-\t-\n",
        ),
        (
            Request::new("mdiff", "x", "x^3*y^2 + 2*x*y + y^3")
                .with_operand("variables", "x,y")
                .with_operand("monomial_order", "lex"),
            "answer\t0\t0\t0\tmultivariate-polynomial\t3*x^2*y^2 + 2*y\t-\t-\n",
        ),
    ];

    let check_ctx = &mut context(wide());
    let held = Storage::new(2, 16);

    for (idx, (req, expected_line)) in cases.iter().enumerate() {
        let op = req.operation.as_str();
        let req_snapshot = req.clone();

        // 1. Measure baseline work, charge points, and serialized line.
        let exec_probe = CountingProbe::never();
        let mut exec_ctx = observed(Limits::new(), FakeClock::at(0), &exec_probe);
        let outcome = execute(req, &mut exec_ctx);
        assert!(
            outcome.result().is_ok(),
            "case={idx} ({op}) baseline failed"
        );
        assert_eq!(
            exec_ctx.retained(),
            Storage::ZERO,
            "case={idx} baseline retained"
        );
        let work = exec_ctx.work_used();
        let points = exec_probe.polls();
        assert!(work > 0, "case={idx} expected positive work");
        assert!(points > 0, "case={idx} expected positive charge points");

        let baseline_line = line(&outcome);
        assert_shape(&baseline_line, &outcome);
        assert_eq!(
            baseline_line, *expected_line,
            "case={idx} serialized mismatch"
        );

        // Verify structural answer for each representative case.
        match idx {
            0 => {
                let r = mring_value(&outcome);
                assert_eq!(r.variables(), ["x", "y"]);
                assert_eq!(r.order(), MonomialOrder::GradedReverseLex);
            }
            1 => {
                let mp = mpoly_value(&outcome);
                let exp = expand_mpoly_in(mp.ring(), "x^3 + 3*x^2*y + 3*x*y^2 + y^3", check_ctx);
                assert_mpoly_eq(mp.polynomial(), &exp, op);
            }
            2 => {
                let div = mdiv_value(&outcome);
                assert_eq!(div.quotients().len(), 2);
                let y = expand_mpoly_in(div.ring(), "y", check_ctx);
                let rem = expand_mpoly_in(div.ring(), "2*y + 1", check_ctx);
                assert_mpoly_eq(&div.quotients()[0], &y, "mdiv q0");
                assert_mpoly_eq(&div.quotients()[1], &y, "mdiv q1");
                assert_mpoly_eq(div.remainder(), &rem, "mdiv rem");
            }
            3 => {
                let mp = mpoly_value(&outcome);
                let exp = expand_mpoly_in(mp.ring(), "x + y + 1", check_ctx);
                assert_mpoly_eq(mp.polynomial(), &exp, op);
            }
            4 => {
                let fac = mfactor_value(&outcome);
                assert_eq!(fac.leading(), &Rational::from(6_i64));
                assert_eq!(fac.factors().len(), 2);
                let recomposed = fac.recompose(check_ctx).unwrap();
                let orig = expand_mpoly_in(fac.ring(), "6*(x + y)^2*(x - y)", check_ctx);
                assert_mpoly_eq(&recomposed, &orig, "mfactor recompose");
            }
            5 => assert!(is(value(&outcome), "-1/216")),
            6 => {
                let mp = mpoly_value(&outcome);
                let exp = expand_mpoly_in(mp.ring(), "2*x + y - 1", check_ctx);
                assert_mpoly_eq(mp.polynomial(), &exp, op);
            }
            7 => {
                let mp = mpoly_value(&outcome);
                let exp = expand_mpoly_in(mp.ring(), "3*x^2*y^2 + 2*y", check_ctx);
                assert_mpoly_eq(mp.polynomial(), &exp, op);
            }
            other => panic!("unexpected representative case index {other}"),
        }

        // Measure tight `max_nodes` and `max_storage_bytes` bounds.
        let peak_nodes = find_min_limit(req, Limits::new().max_nodes, &|n| {
            Limits::new().with_max_nodes(n)
        });
        let peak_bytes = find_min_limit(req, Limits::new().max_storage_bytes, &|b| {
            Limits::new().with_max_storage_bytes(b)
        });

        println!(
            "case={idx} op={op} work={work} peak_nodes={peak_nodes} peak_bytes={peak_bytes} points={points}"
        );

        // 2. Exact `max_work == work` succeeds with same answer; `work - 1` fails with `ResourceLimit(Work)`.
        let mut ok_work = context(Limits::new().with_max_work(work));
        let ok_work_guard = ok_work.reserve(held).unwrap();
        let ok_out = execute(req, &mut ok_work);
        assert!(ok_out.result().is_ok(), "case={idx} exact work failed");
        assert_eq!(line(&ok_out), baseline_line, "case={idx} exact work answer");
        assert_eq!(ok_work.retained(), held, "case={idx} exact work retained");
        ok_work.release(ok_work_guard);
        assert_eq!(ok_work.retained(), Storage::ZERO);

        let mut fail_work = context(Limits::new().with_max_work(work - 1));
        let fail_work_guard = fail_work.reserve(held).unwrap();
        let fail_out = execute(req, &mut fail_work);
        assert_limit_safe(error(&fail_out), LimitField::Work, idx);
        assert_eq!(fail_work.retained(), held, "case={idx} work - 1 retained");
        fail_work.release(fail_work_guard);
        assert_eq!(fail_work.retained(), Storage::ZERO);

        // 3. Exact `max_nodes` and `max_storage_bytes` pass; `-1` fails when peak > 0.
        let mut ok_nodes = context(Limits::new().with_max_nodes(peak_nodes + held.nodes));
        let ok_nodes_guard = ok_nodes.reserve(held).unwrap();
        let ok_nodes_out = execute(req, &mut ok_nodes);
        assert!(
            ok_nodes_out.result().is_ok(),
            "case={idx} exact peak_nodes failed"
        );
        assert_eq!(ok_nodes.retained(), held);
        ok_nodes.release(ok_nodes_guard);
        assert_eq!(ok_nodes.retained(), Storage::ZERO);
        if peak_nodes > 0 {
            let mut fail_nodes = context(Limits::new().with_max_nodes(peak_nodes + held.nodes - 1));
            let fail_nodes_guard = fail_nodes.reserve(held).unwrap();
            let fail_nodes_out = execute(req, &mut fail_nodes);
            assert_limit_safe(error(&fail_nodes_out), LimitField::Nodes, 10 + idx);
            assert_eq!(fail_nodes.retained(), held);
            fail_nodes.release(fail_nodes_guard);
            assert_eq!(fail_nodes.retained(), Storage::ZERO);
        }

        let mut ok_bytes = context(Limits::new().with_max_storage_bytes(peak_bytes + held.bytes));
        let ok_bytes_guard = ok_bytes.reserve(held).unwrap();
        let ok_bytes_out = execute(req, &mut ok_bytes);
        assert!(
            ok_bytes_out.result().is_ok(),
            "case={idx} exact peak_bytes failed"
        );
        assert_eq!(ok_bytes.retained(), held);
        ok_bytes.release(ok_bytes_guard);
        assert_eq!(ok_bytes.retained(), Storage::ZERO);
        if peak_bytes > 0 {
            let mut fail_bytes =
                context(Limits::new().with_max_storage_bytes(peak_bytes + held.bytes - 1));
            let fail_bytes_guard = fail_bytes.reserve(held).unwrap();
            let fail_bytes_out = execute(req, &mut fail_bytes);
            assert_limit_safe(error(&fail_bytes_out), LimitField::StorageBytes, 20 + idx);
            assert_eq!(fail_bytes.retained(), held);
            fail_bytes.release(fail_bytes_guard);
            assert_eq!(fail_bytes.retained(), Storage::ZERO);
        }

        // 4. Exact `max_output_bytes` passes; `-1` fails with `OutputBytes` and zero partial output.
        let line_len = baseline_line.len() as u64;
        let mut ok_out_ctx = context(Limits::new().with_max_output_bytes(line_len));
        let ok_out_guard = ok_out_ctx.reserve(held).unwrap();
        let ok_bytes_line = serialize(&outcome, &mut ok_out_ctx).unwrap();
        assert_eq!(ok_bytes_line, baseline_line.as_bytes());
        assert_eq!(ok_out_ctx.retained(), held);
        ok_out_ctx.release(ok_out_guard);
        assert_eq!(ok_out_ctx.retained(), Storage::ZERO);

        let mut fail_out_ctx = context(Limits::new().with_max_output_bytes(line_len - 1));
        let fail_out_guard = fail_out_ctx.reserve(held).unwrap();
        let err_out = serialize(&outcome, &mut fail_out_ctx).unwrap_err();
        assert_limit_safe(&err_out, LimitField::OutputBytes, 30 + idx);
        assert_eq!(fail_out_ctx.retained(), held);
        fail_out_ctx.release(fail_out_guard);
        assert_eq!(fail_out_ctx.retained(), Storage::ZERO);

        // 5. Cancellation at every charge point `1..=points`: fails with `Cancelled`,
        //    preserves caller-held storage without over-release, leaves request unchanged,
        //    and `serialize` on the same cancelled context fails with `Cancelled` leaving
        //    no partial line.
        for k in 1..=points {
            let probe = CountingProbe::after(k - 1);
            let mut cancel_ctx = observed(Limits::new(), FakeClock::at(0), &probe);
            let cancel_guard = cancel_ctx.reserve(held).unwrap();
            let cancel_out = execute(req, &mut cancel_ctx);
            assert_eq!(
                error(&cancel_out).kind(),
                ErrorKind::Cancelled,
                "case={idx} cancel execute poll={k}/{points}"
            );
            assert_eq!(probe.polls(), k, "case={idx} cancel poll count k={k}");
            assert_eq!(cancel_ctx.retained(), held, "case={idx} cancel retained");
            assert_eq!(req, &req_snapshot, "case={idx} request mutated");

            let ser_err = serialize(&cancel_out, &mut cancel_ctx).unwrap_err();
            assert_eq!(
                ser_err.kind(),
                ErrorKind::Cancelled,
                "case={idx} cancel serialize poll={k}"
            );
            assert_eq!(
                cancel_ctx.output_used(),
                0,
                "case={idx} partial output on cancel"
            );
            assert_eq!(cancel_ctx.retained(), held);
            cancel_ctx.release(cancel_guard);
            assert_eq!(cancel_ctx.retained(), Storage::ZERO);
        }
    }
}

// ---------------------------------------------------------------------------
// Function and rational differentiation (`f-diff` and `rat-diff`)

fn rational_function_value(outcome: &Outcome) -> &RationalFunction {
    match outcome.result() {
        Ok(Settled::Value(Answer::RationalFunction(answer))) => answer,
        other => panic!("expected Answer::RationalFunction, got {other:?}"),
    }
}

fn assert_cond_is(cond: &Term, expected: &str, label: &str) {
    let c = &mut context(wide());
    let exp = parse_condition(expected, c).unwrap_or_else(|e| panic!("{label}: {e}"));
    assert!(
        cond.equals(&exp, c).unwrap(),
        "{label}: expected condition `{expected}`, got `{}`",
        cond.display(c).unwrap()
    );
}

#[test]
fn command_entry_positive_and_negative_examples_for_f_diff_and_rat_diff() {
    let check_ctx = &mut context(wide());

    // 1. Positive `f-diff` cases: default order 1, order 0, order 4, partial,
    //    scopes, piecewise, formal fallback, zero-product condition retention,
    //    no auto-refinement, answer line shape, and version echoing.
    let (out, ctx) = run(
        &Request::new("f-diff", "x", "sin(x^2 + 1)").with_operand("scope", "x: real"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(ctx.open_frames(), 0);
    let fv = function_value_ref(&out);
    assert!(is(fv.term(), "2*x*cos(1 + x^2)"));
    assert_cond_is(fv.condition(), "true", "f-diff default order");
    assert_eq!(
        fv.assumptions(),
        &parse_scope("x: real", check_ctx).unwrap()
    );
    let serialized = line(&out);
    assert_shape(&serialized, &out);
    let cols = fields(&serialized);
    assert_eq!(cols.len(), 8);
    assert_eq!(cols[0], "answer");
    assert_eq!(cols[4], "function-value");
    assert_eq!(cols[6], "true");
    assert_eq!(cols[7], "x: real");

    // `order = 0` preserves expression and domain without auto-refinement.
    let (out, _) = run(
        &Request::new("f-diff", "x", "sqrt(x^2) + log(x)")
            .with_operand("scope", "x: positive")
            .with_operand("order", "0"),
        Limits::new(),
    );
    let fv = function_value_ref(&out);
    assert!(is(fv.term(), "log(x) + sqrt(x^2)"));
    assert_cond_is(fv.condition(), "x != 0", "f-diff order 0");
    assert_eq!(
        fv.assumptions(),
        &parse_scope("x: positive", check_ctx).unwrap()
    );

    // `f-diff` order 1 also does not auto-refine `sqrt(x^2)` under `x: positive`.
    let (out, _) = run(
        &Request::new("f-diff", "x", "sqrt(x^2)").with_operand("scope", "x: positive"),
        Limits::new(),
    );
    let fv = function_value_ref(&out);
    assert!(is(fv.term(), "x*sqrt(x^2)^(-1)"));
    assert_cond_is(fv.condition(), "true", "f-diff no auto-refine");

    // Higher-order `order = 4`: `x^4 -> 24`.
    let mut ver_req = Request::new("f-diff", "x", "x^4")
        .with_operand("scope", "x: real")
        .with_operand("order", "4");
    ver_req.input_version = 7;
    ver_req.context_version = 11;
    ver_req.settings_version = 13;
    let (out, _) = run(&ver_req, Limits::new());
    let fv = function_value_ref(&out);
    assert!(is(fv.term(), "24"));
    assert_cond_is(fv.condition(), "true", "f-diff order 4");
    let serialized = line(&out);
    assert_shape(&serialized, &out);
    assert_eq!(
        serialized,
        "answer\t7\t11\t13\tfunction-value\t24\ttrue\tx: real\n"
    );

    // Partial derivative w.r.t. `x` holding `y` constant.
    let (out, _) = run(
        &Request::new("f-diff", "x", "exp(x*y) + cos(y)")
            .with_operand("scope", "x: real, y: real")
            .with_operand("order", "1"),
        Limits::new(),
    );
    let fv = function_value_ref(&out);
    assert!(is(fv.term(), "y*exp(x*y)"));
    assert_cond_is(fv.condition(), "true", "f-diff partial");

    // Piecewise differentiation under `x: real`.
    let (out, _) = run(
        &Request::new("f-diff", "x", "piecewise(x > 0, x^2, -x^2)")
            .with_operand("scope", "x: real"),
        Limits::new(),
    );
    let fv = function_value_ref(&out);
    assert!(is(
        fv.term(),
        "piecewise(x != 0, piecewise(x > 0, 2*x, -2*x), derivative(piecewise(x > 0, x^2, -x^2), x, 1))"
    ));
    assert_cond_is(
        fv.condition(),
        "or(x != 0, and(not(x != 0), defined(derivative(piecewise(x > 0, x^2, -x^2), x, 1))))",
        "f-diff piecewise",
    );

    // Formal `derivative` fallback without real assumption.
    let (out, _) = run(
        &Request::new("f-diff", "x", "log(x) + sqrt(x)"),
        Limits::new(),
    );
    let fv = function_value_ref(&out);
    assert!(is(
        fv.term(),
        "derivative(log(x), x, 1) + derivative(sqrt(x), x, 1)"
    ));
    assert_cond_is(
        fv.condition(),
        "and(x != 0, defined(derivative(log(x), x, 1)), defined(derivative(sqrt(x), x, 1)))",
        "f-diff formal fallback",
    );

    // Zero-product existence condition retention (`y*log(x)` w.r.t. `z`).
    let (out, _) = run(&Request::new("f-diff", "z", "y*log(x)"), Limits::new());
    let fv = function_value_ref(&out);
    assert!(is(fv.term(), "0"));
    assert_cond_is(fv.condition(), "x != 0", "f-diff zero-product condition");
    let serialized = line(&out);
    assert_eq!(
        serialized,
        "answer\t0\t0\t0\tfunction-value\t0\tx != 0\t-\n"
    );

    // 2. Negative `f-diff` cases.
    // Empty/whitespace input -> Syntax at end..end with frame ("f-diff", 0).
    for empty in ["", "  "] {
        let (out, ctx) = run(&Request::new("f-diff", "x", empty), Limits::new());
        assert_eq!(ctx.retained(), Storage::ZERO);
        assert_eq!(ctx.open_frames(), 0);
        let err = error(&out);
        assert_fault(err, FaultKind::Syntax, Span::new(empty.len(), empty.len()));
        assert_eq!(frames(err), [("f-diff", 0)]);
    }

    // Malformed/empty variable -> Syntax, no span, no frame.
    for bad_var in ["", "1x", "x y"] {
        let (out, ctx) = run(&Request::new("f-diff", bad_var, "x"), Limits::new());
        assert_eq!(ctx.retained(), Storage::ZERO);
        assert_eq!(ctx.open_frames(), 0);
        let err = error(&out);
        assert_fault(err, FaultKind::Syntax, None);
        assert!(err.frames().is_empty(), "bad_var={bad_var:?}");
    }

    // Reserved variable -> Unsupported, no span, no frame.
    for reserved in ["pi", "i", "undefined"] {
        let (out, ctx) = run(&Request::new("f-diff", reserved, "x"), Limits::new());
        assert_eq!(ctx.retained(), Storage::ZERO);
        assert_eq!(ctx.open_frames(), 0);
        let err = error(&out);
        assert_fault(err, FaultKind::Unsupported, None);
        assert!(err.frames().is_empty(), "reserved={reserved:?}");
    }

    // Unknown role -> Unsupported at entry index, `error-at`.
    let (out, _) = run(
        &Request::new("f-diff", "x", "x")
            .with_operand("scope", "x: real")
            .with_operand("extra", "1"),
        Limits::new(),
    );
    let err = error(&out);
    assert_fault(err, FaultKind::Unsupported, None);
    assert_eq!(frames(err), [("f-diff", 2)]);
    let serialized = line(&out);
    assert!(serialized.starts_with("error-at\t"), "{serialized}");
    assert!(serialized.ends_with("\t2\n"), "{serialized}");

    // Duplicate `scope` -> Syntax at 2nd index, `error-at`.
    let (out, _) = run(
        &Request::new("f-diff", "x", "x")
            .with_operand("scope", "x: real")
            .with_operand("scope", "y: real"),
        Limits::new(),
    );
    let err = error(&out);
    assert_fault(err, FaultKind::Syntax, None);
    assert_eq!(frames(err), [("f-diff", 2)]);
    assert!(line(&out).starts_with("error-at\t"));

    // Duplicate `order` -> Syntax at 2nd index, `error-at`.
    let (out, _) = run(
        &Request::new("f-diff", "x", "x")
            .with_operand("order", "1")
            .with_operand("order", "2"),
        Limits::new(),
    );
    let err = error(&out);
    assert_fault(err, FaultKind::Syntax, None);
    assert_eq!(frames(err), [("f-diff", 2)]);
    assert!(line(&out).starts_with("error-at\t"));

    // Contradictory `scope` -> ContradictoryAssumptions at scope index, `error-at`.
    let (out, _) = run(
        &Request::new("f-diff", "x", "x").with_operand("scope", "x: positive, x: negative"),
        Limits::new(),
    );
    let err = error(&out);
    assert_fault(err, FaultKind::ContradictoryAssumptions, Span::new(13, 24));
    assert_eq!(frames(err), [("f-diff", 1)]);
    let serialized = line(&out);
    assert!(serialized.starts_with("error-at\t"), "{serialized}");
    assert!(serialized.ends_with("\t1\n"), "{serialized}");

    // Condition text in `order` -> Syntax at order index, `error-at`.
    let (out, _) = run(
        &Request::new("f-diff", "x", "x")
            .with_operand("scope", "x: real")
            .with_operand("order", "x > 0"),
        Limits::new(),
    );
    let err = error(&out);
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Syntax));
    assert_eq!(frames(err), [("f-diff", 2)]);
    let serialized = line(&out);
    assert!(serialized.starts_with("error-at\t"), "{serialized}");
    assert!(serialized.ends_with("\t2\n"), "{serialized}");

    // Non-number, negative, non-integer, symbolic, and piecewise `order` -> OutsideDomain.
    for bad_order in ["-1", "1/2", "x", "pi", "sin(1)", "piecewise(x > 0, 1, 2)"] {
        let (out, ctx) = run(
            &Request::new("f-diff", "x", "x^2")
                .with_operand("scope", "x: real")
                .with_operand("order", bad_order),
            Limits::new(),
        );
        assert_eq!(ctx.retained(), Storage::ZERO);
        assert_eq!(ctx.open_frames(), 0);
        let err = error(&out);
        assert_fault(err, FaultKind::OutsideDomain, None);
        assert_eq!(frames(err), [("f-diff", 2)], "bad_order={bad_order:?}");
        let serialized = line(&out);
        assert!(serialized.starts_with("error-at\t"), "{serialized}");
        assert!(serialized.ends_with("\t2\n"), "{serialized}");
    }

    // `order > max_exponent` -> ResourceLimit(Exponent) with Required(k) at order index.
    let (out, ctx) = run(
        &Request::new("f-diff", "x", "x^2").with_operand("order", "10"),
        Limits::new().with_max_exponent(5),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(ctx.open_frames(), 0);
    let err = error(&out);
    assert_limit(err, LimitField::Exponent);
    assert_eq!(err.exceeded().unwrap().allowed(), 5);
    assert_eq!(err.exceeded().unwrap().amount(), LimitAmount::Required(10));
    assert_eq!(frames(err), [("f-diff", 1)]);
    let serialized = line(&out);
    assert!(serialized.starts_with("error-at\t"), "{serialized}");
    assert!(serialized.ends_with("\t1\n"), "{serialized}");

    // `order = 2^100` -> ResourceLimit(Exponent) with Bound(u64::MAX) even when max_exponent == u64::MAX.
    for huge_order in ["2^100", "1267650600228229401496703205376"] {
        let (out, ctx) = run(
            &Request::new("f-diff", "x", "x^2").with_operand("order", huge_order),
            Limits::new().with_max_exponent(u64::MAX),
        );
        assert_eq!(ctx.retained(), Storage::ZERO);
        assert_eq!(ctx.open_frames(), 0);
        let err = error(&out);
        assert_limit(err, LimitField::Exponent);
        assert_eq!(err.exceeded().unwrap().allowed(), u64::MAX);
        assert_eq!(
            err.exceeded().unwrap().amount(),
            LimitAmount::Bound(u64::MAX)
        );
        assert_eq!(frames(err), [("f-diff", 1)], "huge_order={huge_order}");
        let serialized = line(&out);
        assert!(serialized.starts_with("error-at\t"), "{serialized}");
        assert!(serialized.ends_with("\t1\n"), "{serialized}");
    }

    // 3. Positive `rat-diff` cases.
    let mut rat_ver = Request::new("rat-diff", "t", "t^2");
    rat_ver.input_version = 7;
    rat_ver.context_version = 11;
    rat_ver.settings_version = 13;
    let (out, ctx) = run(&rat_ver, Limits::new());
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(ctx.open_frames(), 0);
    let rf = rational_function_value(&out);
    assert_eq!(rf.variable(), "t");
    assert!(rf.conditions().is_empty());
    let serialized = line(&out);
    assert_shape(&serialized, &out);
    let cols = fields(&serialized);
    assert_eq!(cols.len(), 8);
    assert_eq!(
        serialized,
        "answer\t7\t11\t13\trational-function\t2*t\ttrue\t-\n"
    );

    // Removable hole preserved: `(x^2 - 1)/(x - 1) -> 1` with `x - 1 != 0`.
    let (out, _) = run(
        &Request::new("rat-diff", "x", "(x^2 - 1)/(x - 1)"),
        Limits::new(),
    );
    let rf = rational_function_value(&out);
    assert_eq!(rf.conditions().len(), 1);
    let ring_x = PolynomialRing::new(Rationals, "x", check_ctx).unwrap();
    let expected_hole = ring_x
        .expand(&parse("x - 1", check_ctx).unwrap(), check_ctx)
        .unwrap();
    assert_poly_same(&rf.conditions()[0], &expected_hole, "rat-diff hole");
    let serialized = line(&out);
    assert_shape(&serialized, &out);
    assert_eq!(
        serialized,
        "answer\t0\t0\t0\trational-function\t1\t-1 + x != 0\t-\n"
    );

    // Self-quotient: `x/x -> 0` with `x != 0`.
    let (out, _) = run(&Request::new("rat-diff", "x", "x/x"), Limits::new());
    let rf = rational_function_value(&out);
    assert!(rf.numerator().is_zero());
    assert_eq!(rf.conditions().len(), 1);
    let serialized = line(&out);
    assert_shape(&serialized, &out);
    assert_eq!(
        serialized,
        "answer\t0\t0\t0\trational-function\t0\tx != 0\t-\n"
    );

    // Proper rational: `1/(x^2 + 1) -> -2*x/(1 + 2*x^2 + x^4)` with `1 + x^2 != 0`.
    let (out, _) = run(&Request::new("rat-diff", "x", "1/(x^2 + 1)"), Limits::new());
    let rf = rational_function_value(&out);
    let exp_num = ring_x
        .expand(&parse("-2*x", check_ctx).unwrap(), check_ctx)
        .unwrap();
    let exp_den = ring_x
        .expand(&parse("(x^2 + 1)^2", check_ctx).unwrap(), check_ctx)
        .unwrap();
    let exp_cond = ring_x
        .expand(&parse("x^2 + 1", check_ctx).unwrap(), check_ctx)
        .unwrap();
    assert_poly_same(rf.numerator(), &exp_num, "rat-diff proper num");
    assert_poly_same(rf.denominator(), &exp_den, "rat-diff proper den");
    assert_eq!(rf.conditions().len(), 1);
    assert_poly_same(&rf.conditions()[0], &exp_cond, "rat-diff proper cond");
    let serialized = line(&out);
    assert_shape(&serialized, &out);
    assert_eq!(fields(&serialized)[4], "rational-function");

    // 4. Negative `rat-diff` cases.
    for (bad_input, expected_fault) in [
        ("1/0", FaultKind::DivisionByZero),
        ("sin(x)", FaultKind::NotPolynomial),
        ("x + y", FaultKind::UnknownSymbol),
    ] {
        let (out, ctx) = run(&Request::new("rat-diff", "x", bad_input), Limits::new());
        assert_eq!(ctx.retained(), Storage::ZERO);
        assert_eq!(ctx.open_frames(), 0);
        let err = error(&out);
        assert_eq!(
            err.kind(),
            ErrorKind::Fault(expected_fault),
            "rat-diff bad_input={bad_input}"
        );
        assert_eq!(frames(err), [("rat-diff", 0)]);
    }

    for extra_role in ["scope", "order"] {
        let (out, _) = run(
            &Request::new("rat-diff", "x", "x").with_operand(extra_role, "1"),
            Limits::new(),
        );
        let err = error(&out);
        assert_fault(err, FaultKind::Unsupported, None);
        assert_eq!(frames(err), [("rat-diff", 1)]);
        let serialized = line(&out);
        assert!(serialized.starts_with("error-at\t"), "{serialized}");
        assert!(serialized.ends_with("\t1\n"), "{serialized}");
    }

    for bad_var in ["", "1x", "x y"] {
        let (out, _) = run(&Request::new("rat-diff", bad_var, "x"), Limits::new());
        let err = error(&out);
        assert_fault(err, FaultKind::Syntax, None);
        assert!(err.frames().is_empty(), "rat-diff bad_var={bad_var:?}");
    }
    for reserved in ["pi", "i", "undefined"] {
        let (out, _) = run(&Request::new("rat-diff", reserved, "x"), Limits::new());
        let err = error(&out);
        assert_fault(err, FaultKind::Unsupported, None);
        assert!(err.frames().is_empty(), "rat-diff reserved={reserved:?}");
    }

    // 5. Release 0.1 `diff` semantics remain unchanged.
    let (out, _) = run(&Request::new("diff", "x", "x^3 - 2*x + 7"), Limits::new());
    assert!(is(value(&out), "-2 + 3*x^2"));
    assert_eq!(line(&out), "value\t0\t0\t0\t-2 + 3*x^2\n");

    let (out, _) = run(&Request::new("diff", "x", "1/x"), Limits::new());
    let err = error(&out);
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::NotPolynomial));
    assert!(line(&out).starts_with("error\t"));
}

#[test]
fn representative_f_diff_and_rat_diff_inputs_obey_exact_limits_and_cancellation() {
    let find_min_limit = |req: &Request, mut hi: u64, make_limits: &dyn Fn(u64) -> Limits| -> u64 {
        let mut c0 = context(make_limits(0));
        if execute(req, &mut c0).result().is_ok() {
            return 0;
        }
        let mut lo = 0_u64;
        while lo + 1 < hi {
            let mid = lo + (hi - lo) / 2;
            let mut c = context(make_limits(mid));
            if execute(req, &mut c).result().is_ok() {
                hi = mid;
            } else {
                lo = mid;
            }
        }
        hi
    };

    let cases: [Request; 7] = [
        Request::new("f-diff", "x", "sin(x^2 + 1)")
            .with_operand("scope", "x: real")
            .with_operand("order", "1"),
        Request::new("f-diff", "x", "x^4")
            .with_operand("scope", "x: real")
            .with_operand("order", "4"),
        Request::new("f-diff", "x", "exp(x*y) + cos(y)")
            .with_operand("scope", "x: real, y: real")
            .with_operand("order", "1"),
        Request::new("f-diff", "x", "log(x) + sqrt(x)").with_operand("order", "1"),
        Request::new("f-diff", "x", "abs(x^2 - 1)")
            .with_operand("scope", "x: real")
            .with_operand("order", "1"),
        Request::new("f-diff", "z", "y*log(x)").with_operand("order", "1"),
        Request::new("rat-diff", "x", "(x^2 - 1)/(x - 1) + 1/(x + 2)"),
    ];

    let check_ctx = &mut context(wide());
    let ring_x = PolynomialRing::new(Rationals, "x", check_ctx).unwrap();
    let held = Storage::new(2, 16);

    for (idx, req) in cases.iter().enumerate() {
        let op = req.operation.as_str();
        let req_snapshot = req.clone();

        // 1. Baseline execution, structural verification, and serialized line.
        let exec_probe = CountingProbe::never();
        let mut exec_ctx = observed(Limits::new(), FakeClock::at(0), &exec_probe);
        let outcome = execute(req, &mut exec_ctx);
        assert!(
            outcome.result().is_ok(),
            "case={idx} ({op}) baseline failed: {:?}",
            outcome.result()
        );
        assert_eq!(exec_ctx.retained(), Storage::ZERO, "case={idx} retained");
        assert_eq!(exec_ctx.open_frames(), 0, "case={idx} open_frames");
        let work = exec_ctx.work_used();
        let points = exec_probe.polls();
        assert!(work > 0, "case={idx} positive work");
        assert!(points > 0, "case={idx} positive charge points");

        let baseline_line = line(&outcome);
        assert_shape(&baseline_line, &outcome);

        match idx {
            0 => {
                let fv = function_value_ref(&outcome);
                assert!(is(fv.term(), "2*x*cos(x^2 + 1)"));
                assert_cond_is(fv.condition(), "true", "case 0 cond");
                assert_eq!(
                    fv.assumptions(),
                    &parse_scope("x: real", check_ctx).unwrap()
                );
            }
            1 => {
                let fv = function_value_ref(&outcome);
                assert!(is(fv.term(), "24"));
                assert_cond_is(fv.condition(), "true", "case 1 cond");
                assert_eq!(
                    fv.assumptions(),
                    &parse_scope("x: real", check_ctx).unwrap()
                );
            }
            2 => {
                let fv = function_value_ref(&outcome);
                assert!(is(fv.term(), "y*exp(x*y)"));
                assert_cond_is(fv.condition(), "true", "case 2 cond");
                assert_eq!(
                    fv.assumptions(),
                    &parse_scope("x: real, y: real", check_ctx).unwrap()
                );
            }
            3 => {
                let fv = function_value_ref(&outcome);
                assert!(is(
                    fv.term(),
                    "derivative(log(x), x, 1) + derivative(sqrt(x), x, 1)"
                ));
                assert_cond_is(
                    fv.condition(),
                    "and(x != 0, defined(derivative(log(x), x, 1)), defined(derivative(sqrt(x), x, 1)))",
                    "case 3 cond",
                );
                assert!(fv.assumptions().is_empty());
            }
            4 => {
                let fv = function_value_ref(&outcome);
                assert!(is(
                    fv.term(),
                    "piecewise(-1 + x^2 > 0, 2*x, piecewise(-1 + x^2 < 0, -2*x, derivative(abs(-1 + x^2), x, 1)))"
                ));
                assert_cond_is(
                    fv.condition(),
                    "or(-1 + x^2 > 0, and(not(-1 + x^2 > 0), or(-1 + x^2 < 0, and(not(-1 + x^2 < 0), defined(derivative(abs(-1 + x^2), x, 1))))))",
                    "case 4 cond",
                );
                assert_eq!(
                    fv.assumptions(),
                    &parse_scope("x: real", check_ctx).unwrap()
                );
            }
            5 => {
                let fv = function_value_ref(&outcome);
                assert!(is(fv.term(), "0"));
                assert_cond_is(fv.condition(), "x != 0", "case 5 cond");
                assert!(fv.assumptions().is_empty());
            }
            6 => {
                let rf = rational_function_value(&outcome);
                let exp_num = ring_x
                    .expand(&parse("x^2 + 4*x + 3", check_ctx).unwrap(), check_ctx)
                    .unwrap();
                let exp_den = ring_x
                    .expand(&parse("x^2 + 4*x + 4", check_ctx).unwrap(), check_ctx)
                    .unwrap();
                let exp_c0 = ring_x
                    .expand(&parse("x - 1", check_ctx).unwrap(), check_ctx)
                    .unwrap();
                let exp_c1 = ring_x
                    .expand(&parse("x + 2", check_ctx).unwrap(), check_ctx)
                    .unwrap();
                assert_poly_same(rf.numerator(), &exp_num, "case 6 num");
                assert_poly_same(rf.denominator(), &exp_den, "case 6 den");
                assert_eq!(rf.conditions().len(), 2);
                assert_poly_same(&rf.conditions()[0], &exp_c0, "case 6 cond 0");
                assert_poly_same(&rf.conditions()[1], &exp_c1, "case 6 cond 1");
            }
            other => panic!("unexpected representative index {other}"),
        }

        // Measure tight `max_nodes` and `max_storage_bytes` bounds.
        let peak_nodes = find_min_limit(req, Limits::new().max_nodes, &|n| {
            Limits::new().with_max_nodes(n)
        });
        let peak_bytes = find_min_limit(req, Limits::new().max_storage_bytes, &|b| {
            Limits::new().with_max_storage_bytes(b)
        });
        let line_len = baseline_line.len() as u64;

        println!(
            "diff-case={idx} op={op} work={work} peak_nodes={peak_nodes} peak_bytes={peak_bytes} line_len={line_len} points={points}"
        );

        // 2. Exact `max_work` passes; `work - 1` fails with `ResourceLimit(Work)`.
        let mut ok_work = context(Limits::new().with_max_work(work));
        let ok_work_guard = ok_work.reserve(held).unwrap();
        let ok_out = execute(req, &mut ok_work);
        assert!(ok_out.result().is_ok(), "case={idx} exact work failed");
        assert_eq!(line(&ok_out), baseline_line, "case={idx} exact work answer");
        assert_eq!(ok_work.retained(), held);
        assert_eq!(ok_work.open_frames(), 0);
        ok_work.release(ok_work_guard);
        assert_eq!(ok_work.retained(), Storage::ZERO);

        let mut fail_work = context(Limits::new().with_max_work(work - 1));
        let fail_work_guard = fail_work.reserve(held).unwrap();
        let fail_out = execute(req, &mut fail_work);
        assert_limit_safe(error(&fail_out), LimitField::Work, idx);
        assert_eq!(fail_work.retained(), held);
        assert_eq!(fail_work.open_frames(), 0);
        assert_eq!(req, &req_snapshot);
        fail_work.release(fail_work_guard);
        assert_eq!(fail_work.retained(), Storage::ZERO);

        // 3. Exact `max_nodes` passes; `peak_nodes - 1` fails with `ResourceLimit(Nodes)`.
        let mut ok_nodes = context(Limits::new().with_max_nodes(peak_nodes + held.nodes));
        let ok_nodes_guard = ok_nodes.reserve(held).unwrap();
        let ok_nodes_out = execute(req, &mut ok_nodes);
        assert!(
            ok_nodes_out.result().is_ok(),
            "case={idx} exact peak_nodes failed"
        );
        assert_eq!(ok_nodes.retained(), held);
        assert_eq!(ok_nodes.open_frames(), 0);
        ok_nodes.release(ok_nodes_guard);
        assert_eq!(ok_nodes.retained(), Storage::ZERO);
        assert!(peak_nodes > 0, "case={idx} expected positive peak_nodes");
        {
            let mut fail_nodes = context(Limits::new().with_max_nodes(peak_nodes + held.nodes - 1));
            let fail_nodes_guard = fail_nodes.reserve(held).unwrap();
            let fail_nodes_out = execute(req, &mut fail_nodes);
            assert_limit_safe(error(&fail_nodes_out), LimitField::Nodes, 10 + idx);
            assert_eq!(fail_nodes.retained(), held);
            assert_eq!(fail_nodes.open_frames(), 0);
            assert_eq!(req, &req_snapshot);
            fail_nodes.release(fail_nodes_guard);
            assert_eq!(fail_nodes.retained(), Storage::ZERO);
        }

        // 4. Exact `max_storage_bytes` passes; `peak_bytes - 1` fails with `ResourceLimit(StorageBytes)`.
        let mut ok_bytes = context(Limits::new().with_max_storage_bytes(peak_bytes + held.bytes));
        let ok_bytes_guard = ok_bytes.reserve(held).unwrap();
        let ok_bytes_out = execute(req, &mut ok_bytes);
        assert!(
            ok_bytes_out.result().is_ok(),
            "case={idx} exact peak_bytes failed"
        );
        assert_eq!(ok_bytes.retained(), held);
        assert_eq!(ok_bytes.open_frames(), 0);
        ok_bytes.release(ok_bytes_guard);
        assert_eq!(ok_bytes.retained(), Storage::ZERO);
        assert!(peak_bytes > 0, "case={idx} expected positive peak_bytes");
        {
            let mut fail_bytes =
                context(Limits::new().with_max_storage_bytes(peak_bytes + held.bytes - 1));
            let fail_bytes_guard = fail_bytes.reserve(held).unwrap();
            let fail_bytes_out = execute(req, &mut fail_bytes);
            assert_limit_safe(error(&fail_bytes_out), LimitField::StorageBytes, 20 + idx);
            assert_eq!(fail_bytes.retained(), held);
            assert_eq!(fail_bytes.open_frames(), 0);
            assert_eq!(req, &req_snapshot);
            fail_bytes.release(fail_bytes_guard);
            assert_eq!(fail_bytes.retained(), Storage::ZERO);
        }

        // 5. Exact `max_output_bytes` passes; `line_len - 1` fails with `OutputBytes` and zero partial line.
        let mut ok_out_ctx = context(Limits::new().with_max_output_bytes(line_len));
        let ok_out_guard = ok_out_ctx.reserve(held).unwrap();
        let ok_bytes_line = serialize(&outcome, &mut ok_out_ctx).unwrap();
        assert_eq!(ok_bytes_line, baseline_line.as_bytes());
        assert_eq!(ok_out_ctx.output_used(), line_len);
        assert_eq!(ok_out_ctx.retained(), held);
        assert_eq!(ok_out_ctx.open_frames(), 0);
        ok_out_ctx.release(ok_out_guard);
        assert_eq!(ok_out_ctx.retained(), Storage::ZERO);

        let mut fail_out_ctx = context(Limits::new().with_max_output_bytes(line_len - 1));
        let fail_out_guard = fail_out_ctx.reserve(held).unwrap();
        let err_out = serialize(&outcome, &mut fail_out_ctx).unwrap_err();
        assert_limit_safe(&err_out, LimitField::OutputBytes, 30 + idx);
        assert!(fail_out_ctx.output_used() < line_len);
        assert_eq!(fail_out_ctx.retained(), held);
        assert_eq!(fail_out_ctx.open_frames(), 0);
        fail_out_ctx.release(fail_out_guard);
        assert_eq!(fail_out_ctx.retained(), Storage::ZERO);

        // 6. Cancellation at every charge point `1..=points` during `execute`.
        for k in 1..=points {
            let probe = CountingProbe::after(k - 1);
            let mut cancel_ctx = observed(Limits::new(), FakeClock::at(0), &probe);
            let cancel_guard = cancel_ctx.reserve(held).unwrap();
            let cancel_out = execute(req, &mut cancel_ctx);
            assert_eq!(
                error(&cancel_out).kind(),
                ErrorKind::Cancelled,
                "case={idx} cancel execute poll={k}/{points}"
            );
            assert_eq!(probe.polls(), k, "case={idx} cancel poll count k={k}");
            assert_eq!(cancel_ctx.retained(), held, "case={idx} cancel retained");
            assert_eq!(cancel_ctx.open_frames(), 0, "case={idx} cancel open_frames");
            assert_eq!(req, &req_snapshot, "case={idx} request mutated");

            let ser_err = serialize(&cancel_out, &mut cancel_ctx).unwrap_err();
            assert_eq!(
                ser_err.kind(),
                ErrorKind::Cancelled,
                "case={idx} cancel serialize poll={k}"
            );
            assert_eq!(cancel_ctx.output_used(), 0);
            assert_eq!(cancel_ctx.retained(), held);
            assert_eq!(cancel_ctx.open_frames(), 0);
            cancel_ctx.release(cancel_guard);
            assert_eq!(cancel_ctx.retained(), Storage::ZERO);
        }

        // 7. Cancellation at every charge point `1..=ser_points` during `serialize`.
        let ser_probe = CountingProbe::never();
        let mut ser_count_ctx = observed(Limits::new(), FakeClock::at(0), &ser_probe);
        let _ = serialize(&outcome, &mut ser_count_ctx).unwrap();
        let ser_points = ser_probe.polls();
        assert!(
            ser_points > 0,
            "case={idx} expected positive serialize polls"
        );
        for k in 1..=ser_points {
            let probe = CountingProbe::after(k - 1);
            let mut cancel_ser = observed(Limits::new(), FakeClock::at(0), &probe);
            let cancel_guard = cancel_ser.reserve(held).unwrap();
            let ser_err = serialize(&outcome, &mut cancel_ser).unwrap_err();
            assert_eq!(
                ser_err.kind(),
                ErrorKind::Cancelled,
                "case={idx} serialize cancel poll={k}/{ser_points}"
            );
            assert_eq!(cancel_ser.retained(), held);
            assert_eq!(cancel_ser.open_frames(), 0);
            cancel_ser.release(cancel_guard);
            assert_eq!(cancel_ser.retained(), Storage::ZERO);
        }
    }
}

#[test]
fn deep_f_diff_and_rat_diff_commands_pass_on_a_2_mib_stack() {
    let handle = std::thread::Builder::new()
        .name("diff-2mib-stack".to_owned())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            // 1. 500-layer nested `sin(sin(...sin(x)...))` through `execute("f-diff")`.
            let mut deep_sin = String::with_capacity(500 * 5 + 1);
            for _ in 0..500 {
                deep_sin.push_str("sin(");
            }
            deep_sin.push('x');
            for _ in 0..500 {
                deep_sin.push(')');
            }
            let sin_req = Request::new("f-diff", "x", &deep_sin)
                .with_operand("scope", "x: real")
                .with_operand("order", "1");

            // Default `max_depth` fails cleanly with `ResourceLimit(Depth)`.
            let mut default_ctx = context(Limits::new());
            let bounded_out = execute(&sin_req, &mut default_ctx);
            assert_limit(error(&bounded_out), LimitField::Depth);
            assert_eq!(default_ctx.retained(), Storage::ZERO);
            assert_eq!(default_ctx.open_frames(), 0);

            // Raised limits succeed and serialize cleanly without stack overflow.
            let raised = Limits::new()
                .with_max_depth(2_048)
                .with_max_work(u64::MAX)
                .with_max_nodes(5_000_000)
                .with_max_storage_bytes(512 << 20)
                .with_max_input_bytes(1 << 20)
                .with_max_output_bytes(16 << 20);
            let mut sin_ctx = context(raised);
            let sin_out = execute(&sin_req, &mut sin_ctx);
            assert!(
                sin_out.result().is_ok(),
                "500-layer f-diff failed: {:?}",
                sin_out.result()
            );
            assert_eq!(sin_ctx.retained(), Storage::ZERO);
            assert_eq!(sin_ctx.open_frames(), 0);
            let sin_bytes = serialize(&sin_out, &mut sin_ctx).unwrap();
            assert_eq!(sin_ctx.retained(), Storage::ZERO);
            assert_eq!(sin_ctx.open_frames(), 0);
            let sin_line = String::from_utf8(sin_bytes).unwrap();
            assert_shape(&sin_line, &sin_out);
            assert_eq!(fields(&sin_line)[4], "function-value");

            // 2. Deep nested rational continued fraction (>400 nesting levels) through `execute("rat-diff")`.
            let layers = 210_usize;
            let mut deep_rat = String::with_capacity(layers * 8 + 1);
            for _ in 0..layers {
                deep_rat.push_str("1 + 1/(");
            }
            deep_rat.push('x');
            for _ in 0..layers {
                deep_rat.push(')');
            }
            let rat_req = Request::new("rat-diff", "x", &deep_rat);

            // Default `max_depth` fails cleanly with `ResourceLimit(Depth)`.
            let mut default_rat_ctx = context(Limits::new());
            let bounded_rat = execute(&rat_req, &mut default_rat_ctx);
            assert_limit(error(&bounded_rat), LimitField::Depth);
            assert_eq!(default_rat_ctx.retained(), Storage::ZERO);
            assert_eq!(default_rat_ctx.open_frames(), 0);

            // Raised limits succeed and serialize cleanly without stack overflow.
            let rat_limits = raised.with_max_work(50_000_000);
            let mut rat_ctx = context(rat_limits);
            let rat_out = execute(&rat_req, &mut rat_ctx);
            assert!(
                rat_out.result().is_ok(),
                "deep rat-diff failed: {:?}",
                rat_out.result()
            );
            assert_eq!(rat_ctx.retained(), Storage::ZERO);
            assert_eq!(rat_ctx.open_frames(), 0);
            let rf = rational_function_value(&rat_out);
            assert!(!rf.numerator().is_zero());
            assert_eq!(rf.denominator().degree(), Some(2));
            let rat_bytes = serialize(&rat_out, &mut rat_ctx).unwrap();
            assert_eq!(rat_ctx.retained(), Storage::ZERO);
            assert_eq!(rat_ctx.open_frames(), 0);
            let rat_line = String::from_utf8(rat_bytes).unwrap();
            assert_shape(&rat_line, &rat_out);
            assert_eq!(fields(&rat_line)[4], "rational-function");
        })
        .expect("spawn 2 MiB stack thread");

    handle
        .join()
        .expect("deep f-diff and rat-diff 2 MiB stack thread panicked");
}

// ---------------------------------------------------------------------------
// Series value kind display and display-grammar round-trip test

fn series_value(outcome: &Outcome) -> &SeriesExpansion {
    match outcome.result() {
        Ok(Settled::Value(Answer::Series(answer))) => answer,
        _ => panic!("expected Answer::Series"),
    }
}

/// Finds the byte offset of `needle` inside `haystack` at parenthesis depth 0.
fn find_top_level(haystack: &str, needle: &str) -> Option<usize> {
    let mut depth = 0_usize;
    let bytes = haystack.as_bytes();
    let needle_bytes = needle.as_bytes();
    if needle_bytes.is_empty() || needle_bytes.len() > bytes.len() {
        return None;
    }
    let mut i = 0_usize;
    while i + needle_bytes.len() <= bytes.len() {
        if depth == 0 && &bytes[i..i + needle_bytes.len()] == needle_bytes {
            return Some(i);
        }
        match bytes[i] {
            b'(' => depth += 1,
            b')' => depth = depth.checked_sub(1)?,
            _ => {}
        }
        i += 1;
    }
    None
}

/// Splits `s` on `", "` strictly at parenthesis depth 0 so nested calls like
/// `rootn(2, 3)` stay intact.
fn split_top_level_commas(s: &str) -> Result<Vec<&str>, &'static str> {
    let mut parts = Vec::new();
    let mut depth = 0_usize;
    let mut start = 0_usize;
    let bytes = s.as_bytes();
    let mut i = 0_usize;
    while i < bytes.len() {
        match bytes[i] {
            b'(' => depth += 1,
            b')' => {
                depth = depth.checked_sub(1).ok_or("unbalanced close paren")?;
            }
            b',' if depth == 0 => {
                if bytes.get(i + 1) != Some(&b' ') {
                    return Err("expected space after comma");
                }
                parts.push(&s[start..i]);
                i += 2;
                start = i;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    if depth != 0 {
        return Err("unclosed paren in coefficient list");
    }
    parts.push(&s[start..]);
    Ok(parts)
}

/// Parsed fields of the `series` display grammar.
struct ParsedSeriesDisplay {
    variable: String,
    center: Term,
    order: u64,
    coefficients: Option<Vec<(i64, Term)>>,
}

/// Parses the `series` single-line ASCII display grammar:
/// - Evaluated:
///   `series(<var>, center: <C>, order: <N>; coefficients: [<k1>: <t1>, ...]; O((<var>-(<C>))^<N>))`
/// - Unevaluated:
///   `series(<var>, center: <C>, order: <N>; unevaluated)`
fn parse_series_display(text: &str, c: &mut Context) -> Result<ParsedSeriesDisplay, &'static str> {
    let inner = text
        .strip_prefix("series(")
        .and_then(|s| s.strip_suffix(')'))
        .ok_or("missing series(...) wrapper")?;
    let (var_str, rest) = inner
        .split_once(", center: ")
        .ok_or("missing center section")?;
    if var_str.is_empty() {
        return Err("empty variable");
    }
    let order_sep = find_top_level(rest, ", order: ").ok_or("missing order section")?;
    let center_str = &rest[..order_sep];
    let after_center = &rest[order_sep + ", order: ".len()..];
    let semi_pos = find_top_level(after_center, "; ").ok_or("missing body separator")?;
    let order_str = &after_center[..semi_pos];
    let tail = &after_center[semi_pos + "; ".len()..];

    let order: u64 = order_str.parse().map_err(|_| "invalid order integer")?;
    let center = parse(center_str, c).map_err(|_| "invalid center term")?;

    let coefficients = if tail == "unevaluated" {
        None
    } else {
        let after_coeffs_open = tail
            .strip_prefix("coefficients: [")
            .ok_or("missing coefficients prefix")?;
        let rem_sep =
            find_top_level(after_coeffs_open, "]; O((").ok_or("missing remainder section")?;
        let coeffs_str = &after_coeffs_open[..rem_sep];
        let rem_str = &after_coeffs_open[rem_sep + "]; O((".len()..];
        let expected_rem = format!("{var_str}-({center_str}))^{order_str})");
        if rem_str != expected_rem {
            return Err("remainder term does not match variable, center, and order");
        }
        let mut parsed = Vec::new();
        if !coeffs_str.is_empty() {
            let mut prev_k: Option<i64> = None;
            for entry in split_top_level_commas(coeffs_str)? {
                let (k_str, t_str) = entry.split_once(": ").ok_or("missing power-coeff colon")?;
                let k: i64 = k_str.parse().map_err(|_| "invalid exponent integer")?;
                if let Some(prev) = prev_k
                    && k <= prev
                {
                    return Err("exponents not strictly ascending");
                }
                if order <= i64::MAX as u64 && k >= order as i64 {
                    return Err("coefficient exponent not below remainder order");
                }
                prev_k = Some(k);
                let term = parse(t_str, c).map_err(|_| "invalid coefficient term")?;
                parsed.push((k, term));
            }
        }
        Some(parsed)
    };

    Ok(ParsedSeriesDisplay {
        variable: var_str.to_owned(),
        center,
        order,
        coefficients,
    })
}

#[test]
fn series_value_kind_display_and_roundtrip_parse_test() {
    struct SeriesDisplayCase {
        input: &'static str,
        center: &'static str,
        order: &'static str,
        scope: Option<&'static str>,
        expect_evaluated: bool,
        expect_empty_coeffs: bool,
        expect_trivial_cond: bool,
    }

    let cases = [
        // Evaluated Taylor series: exp(x)*sin(x) at 0, order 6.
        SeriesDisplayCase {
            input: "exp(x)*sin(x)",
            center: "0",
            order: "6",
            scope: None,
            expect_evaluated: true,
            expect_empty_coeffs: false,
            expect_trivial_cond: true,
        },
        // Evaluated Laurent series: 1/sin(x) at 0, order 4 (uncancelled negative power keeps `true` condition).
        SeriesDisplayCase {
            input: "1/sin(x)",
            center: "0",
            order: "4",
            scope: None,
            expect_evaluated: true,
            expect_empty_coeffs: false,
            expect_trivial_cond: true,
        },
        // Evaluated Laurent series with non-trivial condition: tan(x) at pi/2, order 4 (`cos(x) != 0`).
        SeriesDisplayCase {
            input: "tan(x)",
            center: "pi/2",
            order: "4",
            scope: None,
            expect_evaluated: true,
            expect_empty_coeffs: false,
            expect_trivial_cond: false,
        },
        // Evaluated with nested-parenthesis coefficients: rootn(x, 3) at 2, order 3.
        SeriesDisplayCase {
            input: "rootn(x, 3)",
            center: "2",
            order: "3",
            scope: None,
            expect_evaluated: true,
            expect_empty_coeffs: false,
            expect_trivial_cond: true,
        },
        // order == 0 empty coefficient list: sin(x) at 0, order 0.
        SeriesDisplayCase {
            input: "sin(x)",
            center: "0",
            order: "0",
            scope: None,
            expect_evaluated: true,
            expect_empty_coeffs: true,
            expect_trivial_cond: true,
        },
        // Unevaluated with non-trivial condition and non-empty scope: log(x) at 0, order 4, scope x: real.
        SeriesDisplayCase {
            input: "log(x)",
            center: "0",
            order: "4",
            scope: Some("x: real"),
            expect_evaluated: false,
            expect_empty_coeffs: false,
            expect_trivial_cond: false,
        },
        // Evaluated real-support function at nonzero center with scope: atan(x) at 1, order 3, scope x: real.
        SeriesDisplayCase {
            input: "atan(x)",
            center: "1",
            order: "3",
            scope: Some("x: real"),
            expect_evaluated: true,
            expect_empty_coeffs: false,
            expect_trivial_cond: true,
        },
        // Unevaluated real-support function when scope is omitted: atan(x) at 1, order 3 (`is_real(x)`).
        SeriesDisplayCase {
            input: "atan(x)",
            center: "1",
            order: "3",
            scope: None,
            expect_evaluated: false,
            expect_empty_coeffs: false,
            expect_trivial_cond: false,
        },
    ];

    let c = &mut context(Limits::new());

    for (idx, case) in cases.iter().enumerate() {
        let mut req = Request::new("f-series", "x", case.input)
            .with_operand("center", case.center)
            .with_operand("order", case.order)
            .with_input_version(7)
            .with_context_version(3)
            .with_settings_version(1);
        if let Some(scope_text) = case.scope {
            req = req.with_operand("scope", scope_text);
        }

        // Double-run byte identity.
        let (out1, _) = run(&req, Limits::new());
        let (out2, _) = run(&req, Limits::new());
        let mut ser1 = context(Limits::new());
        let bytes1 = serialize(&out1, &mut ser1).unwrap();
        let mut ser2 = context(Limits::new());
        let bytes2 = serialize(&out2, &mut ser2).unwrap();
        assert_eq!(bytes1, bytes2, "case {idx}: double-run mismatch");
        assert_eq!(
            ser1.output_used(),
            bytes1.len() as u64,
            "case {idx}: exact output_used"
        );
        assert_eq!(ser1.retained(), Storage::ZERO, "case {idx}: retained");

        // Single-line visible ASCII check: ends with single `\n`, every other byte is `\t` or 0x20..=0x7E.
        assert_eq!(bytes1.last(), Some(&b'\n'), "case {idx}: trailing LF");
        assert!(
            bytes1[..bytes1.len() - 1]
                .iter()
                .all(|&b| b == b'\t' || (0x20..=0x7e).contains(&b)),
            "case {idx}: non-visible-ASCII byte in line"
        );

        let text_line = String::from_utf8(bytes1.clone()).unwrap();
        let cols = fields(&text_line);
        assert_eq!(cols.len(), 8, "case {idx}: expected 8 fields");
        assert_eq!(cols[0], "answer", "case {idx}");
        assert_eq!(cols[1], "7", "case {idx}");
        assert_eq!(cols[2], "3", "case {idx}");
        assert_eq!(cols[3], "1", "case {idx}");
        assert_eq!(cols[4], "series", "case {idx}");

        // Tight max_output_bytes: exact len passes, len - 1 fails with ResourceLimit(OutputBytes),
        // zero partial output, and caller-held storage remains intact.
        let full = bytes1.len() as u64;
        let mut exact_ctx = context(Limits::new().with_max_output_bytes(full));
        let exact_bytes = serialize(&out1, &mut exact_ctx).unwrap();
        assert_eq!(exact_bytes, bytes1, "case {idx}: exact limit bytes");
        assert_eq!(exact_ctx.output_used(), full, "case {idx}: exact used");

        let mut short_ctx = context(Limits::new().with_max_output_bytes(full - 1));
        let held = parse("x + 1", &mut short_ctx).unwrap();
        let before_retained = short_ctx.retained();
        let err = serialize(&out1, &mut short_ctx).unwrap_err();
        assert_limit(&err, LimitField::OutputBytes);
        assert_eq!(
            short_ctx.retained(),
            before_retained,
            "case {idx}: caller-held storage intact after limit failure"
        );
        drop(held);

        // Display-grammar round-trip parse and structural comparison against `SeriesExpansion`.
        let expansion = series_value(&out1);
        assert_eq!(
            expansion.is_evaluated(),
            case.expect_evaluated,
            "case {idx}: is_evaluated"
        );
        if case.expect_empty_coeffs {
            assert_eq!(
                expansion.coefficients().unwrap().len(),
                0,
                "case {idx}: expected empty coefficient list"
            );
        }

        let parsed = parse_series_display(cols[5], c)
            .unwrap_or_else(|reason| panic!("case {idx}: parse failed ({reason}): {}", cols[5]));
        assert_eq!(parsed.variable, expansion.variable(), "case {idx}: var");
        assert_eq!(parsed.order, expansion.order(), "case {idx}: order");
        assert!(
            parsed.center.equals(expansion.center(), c).unwrap(),
            "case {idx}: center"
        );
        match (&parsed.coefficients, expansion.coefficients()) {
            (None, None) => {}
            (Some(got), Some(want)) => {
                assert_eq!(got.len(), want.len(), "case {idx}: coeff len");
                for ((gk, gt), (wk, wt)) in got.iter().zip(want.iter()) {
                    assert_eq!(gk, wk, "case {idx}: coeff power");
                    assert!(gt.equals(wt, c).unwrap(), "case {idx}: coeff term k={wk}");
                }
            }
            _ => panic!("case {idx}: evaluated mismatch"),
        }

        let parsed_cond = parse_condition(cols[6], c).unwrap();
        assert!(
            parsed_cond.equals(expansion.condition(), c).unwrap(),
            "case {idx}: condition round-trip"
        );
        if case.expect_trivial_cond {
            assert_eq!(cols[6], "true", "case {idx}: trivial condition");
        } else {
            assert_ne!(cols[6], "true", "case {idx}: non-trivial condition");
        }

        if case.scope.is_none() {
            assert_eq!(cols[7], "-", "case {idx}: empty scope column");
            assert!(expansion.assumptions().is_empty(), "case {idx}");
        } else {
            let parsed_scope = parse_scope(cols[7], c).unwrap();
            assert_eq!(
                &parsed_scope,
                expansion.assumptions(),
                "case {idx}: scope round-trip"
            );
        }
    }

    // Construction-order independence across evaluated, `order == 0`, and
    // unevaluated expansions with permuted sums and multi-symbol scopes.
    let (ord_a, _) = run(
        &Request::new("f-series", "x", "sin(x) + exp(x)")
            .with_operand("scope", "y: real, x: positive")
            .with_operand("center", "0")
            .with_operand("order", "5"),
        Limits::new(),
    );
    let (ord_b, _) = run(
        &Request::new("f-series", "x", "exp(x) + sin(x)")
            .with_operand("scope", "x: positive, y: real")
            .with_operand("center", "0")
            .with_operand("order", "5"),
        Limits::new(),
    );
    assert_eq!(
        serialize(&ord_a, &mut context(Limits::new())).unwrap(),
        serialize(&ord_b, &mut context(Limits::new())).unwrap(),
        "construction-order independence for evaluated f-series"
    );

    let (ord0_a, _) = run(
        &Request::new("f-series", "x", "sin(x) + exp(x)")
            .with_operand("scope", "y: real, x: positive")
            .with_operand("center", "0")
            .with_operand("order", "0"),
        Limits::new(),
    );
    let (ord0_b, _) = run(
        &Request::new("f-series", "x", "exp(x) + sin(x)")
            .with_operand("scope", "x: positive, y: real")
            .with_operand("center", "0")
            .with_operand("order", "0"),
        Limits::new(),
    );
    assert_eq!(
        serialize(&ord0_a, &mut context(Limits::new())).unwrap(),
        serialize(&ord0_b, &mut context(Limits::new())).unwrap(),
        "construction-order independence for order-0 f-series"
    );

    let (uneval_a, _) = run(
        &Request::new("f-series", "x", "log(x) + sqrt(x)")
            .with_operand("scope", "y: real, x: real")
            .with_operand("center", "0")
            .with_operand("order", "4"),
        Limits::new(),
    );
    let (uneval_b, _) = run(
        &Request::new("f-series", "x", "sqrt(x) + log(x)")
            .with_operand("scope", "x: real, y: real")
            .with_operand("center", "0")
            .with_operand("order", "4"),
        Limits::new(),
    );
    assert_eq!(
        serialize(&uneval_a, &mut context(Limits::new())).unwrap(),
        serialize(&uneval_b, &mut context(Limits::new())).unwrap(),
        "construction-order independence for unevaluated f-series"
    );
}

fn assert_series_coeffs(
    expansion: &SeriesExpansion,
    expected: &[(i64, &str)],
    c: &mut Context,
    label: &str,
) {
    assert!(expansion.is_evaluated(), "{label}: expected evaluated");
    let got = expansion.coefficients().unwrap();
    assert_eq!(
        got.len(),
        expected.len(),
        "{label}: expected {} coefficients, got {}",
        expected.len(),
        got.len()
    );
    for ((gk, gt), (ek, et_str)) in got.iter().zip(expected.iter()) {
        assert_eq!(gk, ek, "{label}: exponent mismatch");
        let exp_term = parse(et_str, c).unwrap();
        assert!(
            gt.equals(&exp_term, c).unwrap(),
            "{label}: coefficient mismatch at k={ek}, got {}",
            gt.display(c).unwrap()
        );
    }
}

#[test]
fn command_entry_positive_and_negative_examples_for_f_series() {
    let check_ctx = &mut context(wide());

    // 1. Positive `f-series` cases: Taylor, Laurent, order = 0 (regular, pole,
    //    branch point), scoped real-path calls, version echoing, 8-field answer
    //    line with KIND = series, and strict separation from auto-refinement.

    // Taylor: `exp(x) * sin(x)` at `0`, order `6`, with version echoing.
    let taylor_req = Request::new("f-series", "x", "exp(x) * sin(x)")
        .with_operand("center", "0")
        .with_operand("order", "6")
        .with_input_version(7)
        .with_context_version(11)
        .with_settings_version(13);
    let (out, ctx) = run(&taylor_req, Limits::new());
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(ctx.open_frames(), 0);
    let se = series_value(&out);
    assert_eq!(se.variable(), "x");
    assert!(is(se.center(), "0"));
    assert_eq!(se.order(), 6);
    assert_series_coeffs(
        se,
        &[(1, "1"), (2, "1"), (3, "1/3"), (5, "-1/30")],
        check_ctx,
        "f-series exp(x)*sin(x)",
    );
    assert_cond_is(se.condition(), "true", "f-series Taylor cond");
    assert!(se.assumptions().is_empty());
    let serialized = line(&out);
    assert_shape(&serialized, &out);
    let cols = fields(&serialized);
    assert_eq!(cols.len(), 8);
    assert_eq!(cols[0], "answer");
    assert_eq!(cols[1], "7");
    assert_eq!(cols[2], "11");
    assert_eq!(cols[3], "13");
    assert_eq!(cols[4], "series");
    assert_eq!(cols[6], "true");
    assert_eq!(cols[7], "-");
    // Ensure request itself is untouched and reusable.
    assert_eq!(taylor_req.input_version, 7);

    // Laurent: `1/sin(x)` at `0`, order `4`.
    let (out, ctx) = run(
        &Request::new("f-series", "x", "1/sin(x)")
            .with_operand("center", "0")
            .with_operand("order", "4"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(ctx.open_frames(), 0);
    let se = series_value(&out);
    assert_series_coeffs(
        se,
        &[(-1, "1"), (1, "1/6"), (3, "7/360")],
        check_ctx,
        "f-series 1/sin(x)",
    );
    assert_cond_is(se.condition(), "true", "f-series 1/sin(x) cond");
    assert_shape(&line(&out), &out);

    // Laurent with non-trivial condition: `tan(x)` at `pi/2`, order `3`.
    let (out, _) = run(
        &Request::new("f-series", "x", "tan(x)")
            .with_operand("center", "pi/2")
            .with_operand("order", "3"),
        Limits::new(),
    );
    let se = series_value(&out);
    assert!(is(se.center(), "pi/2"));
    assert_eq!(se.order(), 3);
    assert_series_coeffs(se, &[(-1, "-1"), (1, "1/3")], check_ctx, "f-series tan(x)");
    assert_cond_is(se.condition(), "cos(x) != 0", "f-series tan(x) cond");
    let tan_line = line(&out);
    let cols = fields(&tan_line);
    assert_eq!(cols[4], "series");
    assert_eq!(cols[6], "cos(x) != 0");

    // `order = 0`: regular (`sin(x)` at `0` -> empty `[]`, `O((x-(0))^0)`).
    let (out, _) = run(
        &Request::new("f-series", "x", "sin(x)")
            .with_operand("center", "0")
            .with_operand("order", "0"),
        Limits::new(),
    );
    let se = series_value(&out);
    assert_series_coeffs(se, &[], check_ctx, "f-series sin(x) order 0");
    assert_eq!(
        fields(&line(&out))[5],
        "series(x, center: 0, order: 0; coefficients: []; O((x-(0))^0))"
    );

    // `order = 0`: pole (`1/sin(x)` at `0` -> keeps `[-1: 1]`, `O((x-(0))^0)`).
    let (out, _) = run(
        &Request::new("f-series", "x", "1/sin(x)")
            .with_operand("center", "0")
            .with_operand("order", "0"),
        Limits::new(),
    );
    let se = series_value(&out);
    assert_series_coeffs(se, &[(-1, "1")], check_ctx, "f-series 1/sin(x) order 0");
    assert_eq!(
        fields(&line(&out))[5],
        "series(x, center: 0, order: 0; coefficients: [-1: 1]; O((x-(0))^0))"
    );

    // `order = 0`: branch point (`log(x)` at `0` -> unevaluated).
    let (out, _) = run(
        &Request::new("f-series", "x", "log(x)")
            .with_operand("center", "0")
            .with_operand("order", "0"),
        Limits::new(),
    );
    let se = series_value(&out);
    assert!(!se.is_evaluated());
    assert!(se.coefficients().is_none());
    assert_cond_is(se.condition(), "x != 0", "f-series log(x) order 0 cond");
    assert_eq!(
        fields(&line(&out))[5],
        "series(x, center: 0, order: 0; unevaluated)"
    );

    // Scoped real-path calls (`{x: real}`): `asin(x)`, `acos(x/2)`, `atan(x)`,
    // `abs(x)` at `1`, and `abs(x)` at `-2`.
    struct RealSeriesCase {
        expr: &'static str,
        center: &'static str,
        order: &'static str,
        want: &'static [(i64, &'static str)],
    }
    let real_scope = parse_scope("x: real", check_ctx).unwrap();
    let real_cases = [
        RealSeriesCase {
            expr: "asin(x)",
            center: "0",
            order: "4",
            want: &[(1, "1"), (3, "1/6")],
        },
        RealSeriesCase {
            expr: "acos(x/2)",
            center: "0",
            order: "4",
            want: &[(0, "pi/2"), (1, "-1/2"), (3, "-1/48")],
        },
        RealSeriesCase {
            expr: "atan(x)",
            center: "0",
            order: "4",
            want: &[(1, "1"), (3, "-1/3")],
        },
        RealSeriesCase {
            expr: "abs(x)",
            center: "1",
            order: "3",
            want: &[(0, "1"), (1, "1")],
        },
        RealSeriesCase {
            expr: "abs(x)",
            center: "-2",
            order: "3",
            want: &[(0, "2"), (1, "-1")],
        },
    ];
    for case in real_cases {
        let (out, _) = run(
            &Request::new("f-series", "x", case.expr)
                .with_operand("scope", "x: real")
                .with_operand("center", case.center)
                .with_operand("order", case.order),
            Limits::new(),
        );
        let se = series_value(&out);
        assert_series_coeffs(se, case.want, check_ctx, case.expr);
        assert_eq!(se.assumptions(), &real_scope, "scope for {}", case.expr);
        let serialized = line(&out);
        assert_shape(&serialized, &out);
        assert_eq!(fields(&serialized)[7], "x: real");
    }

    // Strict separation from scoped auto-refinement: `cos(x + 2*pi)` and
    // `log(exp(x))` under `x: real` do not rewrite value terms before expansion.
    let (out, _) = run(
        &Request::new("f-series", "x", "cos(x + 2*pi)")
            .with_operand("scope", "x: real")
            .with_operand("center", "1")
            .with_operand("order", "3"),
        Limits::new(),
    );
    assert_series_coeffs(
        series_value(&out),
        &[
            (0, "cos(1 + 2*pi)"),
            (1, "-sin(1 + 2*pi)"),
            (2, "-1/2*cos(1 + 2*pi)"),
        ],
        check_ctx,
        "f-series cos(x + 2*pi) no auto-refine",
    );

    let (out, _) = run(
        &Request::new("f-series", "x", "log(exp(x))")
            .with_operand("scope", "x: real")
            .with_operand("center", "1")
            .with_operand("order", "3"),
        Limits::new(),
    );
    assert_series_coeffs(
        series_value(&out),
        &[(0, "log(exp(1))"), (1, "1")],
        check_ctx,
        "f-series log(exp(x)) no auto-refine",
    );

    // 2. Negative `f-series` cases.

    // Missing `center` -> Syntax, no span, no frame, message ends with `center`.
    let (out, ctx) = run(
        &Request::new("f-series", "x", "sin(x)").with_operand("order", "3"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(ctx.open_frames(), 0);
    let err = error(&out);
    assert_fault(err, FaultKind::Syntax, None);
    assert!(err.frames().is_empty());
    assert!(
        err.message().ends_with("center"),
        "expected message ending with `center`, got {:?}",
        err.message()
    );

    // Missing `order` -> Syntax, no span, no frame, message ends with `order`.
    let (out, ctx) = run(
        &Request::new("f-series", "x", "sin(x)").with_operand("center", "0"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(ctx.open_frames(), 0);
    let err = error(&out);
    assert_fault(err, FaultKind::Syntax, None);
    assert!(err.frames().is_empty());
    assert!(
        err.message().ends_with("order"),
        "expected message ending with `order`, got {:?}",
        err.message()
    );

    // Missing / whitespace `input` -> Syntax at end..end with frame ("f-series", 0).
    for empty in ["", "   "] {
        let (out, ctx) = run(
            &Request::new("f-series", "x", empty)
                .with_operand("center", "0")
                .with_operand("order", "3"),
            Limits::new(),
        );
        assert_eq!(ctx.retained(), Storage::ZERO);
        assert_eq!(ctx.open_frames(), 0);
        let err = error(&out);
        assert_fault(err, FaultKind::Syntax, Span::new(empty.len(), empty.len()));
        assert_eq!(frames(err), [("f-series", 0)]);
    }

    // Duplicate `scope`, `center`, and `order` -> Syntax at duplicate index.
    let (out, _) = run(
        &Request::new("f-series", "x", "sin(x)")
            .with_operand("scope", "x: real")
            .with_operand("scope", "y: real")
            .with_operand("center", "0")
            .with_operand("order", "3"),
        Limits::new(),
    );
    assert_fault(error(&out), FaultKind::Syntax, None);
    assert_eq!(frames(error(&out)), [("f-series", 2)]);
    assert!(line(&out).starts_with("error-at\t"));

    let (out, _) = run(
        &Request::new("f-series", "x", "sin(x)")
            .with_operand("center", "0")
            .with_operand("center", "1")
            .with_operand("order", "3"),
        Limits::new(),
    );
    assert_fault(error(&out), FaultKind::Syntax, None);
    assert_eq!(frames(error(&out)), [("f-series", 2)]);
    assert!(line(&out).starts_with("error-at\t"));

    let (out, _) = run(
        &Request::new("f-series", "x", "sin(x)")
            .with_operand("center", "0")
            .with_operand("order", "3")
            .with_operand("order", "4"),
        Limits::new(),
    );
    assert_fault(error(&out), FaultKind::Syntax, None);
    assert_eq!(frames(error(&out)), [("f-series", 3)]);
    assert!(line(&out).starts_with("error-at\t"));

    // Unknown role -> Unsupported at role index.
    let (out, _) = run(
        &Request::new("f-series", "x", "sin(x)")
            .with_operand("center", "0")
            .with_operand("order", "3")
            .with_operand("extra", "1"),
        Limits::new(),
    );
    assert_fault(error(&out), FaultKind::Unsupported, None);
    assert_eq!(frames(error(&out)), [("f-series", 3)]);
    let serialized = line(&out);
    assert!(serialized.starts_with("error-at\t"), "{serialized}");
    assert!(serialized.ends_with("\t3\n"), "{serialized}");

    // Free-symbol `center` -> Fault(UnknownSymbol) framed at ("f-series", center_index).
    for free_center in ["x", "y + 1", "substitute(x, x = y)"] {
        let (out, ctx) = run(
            &Request::new("f-series", "x", "sin(x)")
                .with_operand("scope", "x: real")
                .with_operand("center", free_center)
                .with_operand("order", "3"),
            Limits::new(),
        );
        assert_eq!(ctx.retained(), Storage::ZERO);
        assert_eq!(ctx.open_frames(), 0);
        let err = error(&out);
        assert_fault(err, FaultKind::UnknownSymbol, None);
        assert_eq!(frames(err), [("f-series", 2)], "center={free_center:?}");
        let serialized = line(&out);
        assert!(serialized.starts_with("error-at\t"), "{serialized}");
        assert!(serialized.ends_with("\t2\n"), "{serialized}");
    }

    // Contrast closed formal `center` (`substitute(x, x = 1)`): passes free-symbol
    // check and yields an unevaluated `SeriesExpansion` because center is formal.
    let (out, ctx) = run(
        &Request::new("f-series", "x", "sin(x)")
            .with_operand("center", "substitute(x, x = 1)")
            .with_operand("order", "3"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(ctx.open_frames(), 0);
    let se = series_value(&out);
    assert!(!se.is_evaluated());
    assert!(is(se.center(), "substitute(x, x = 1)"));

    // Condition `center` -> Fault(Syntax) framed at ("f-series", center_index).
    let (out, _) = run(
        &Request::new("f-series", "x", "sin(x)")
            .with_operand("center", "x > 0")
            .with_operand("order", "3"),
        Limits::new(),
    );
    assert_eq!(error(&out).kind(), ErrorKind::Fault(FaultKind::Syntax));
    assert_eq!(frames(error(&out)), [("f-series", 1)]);
    let serialized = line(&out);
    assert!(serialized.starts_with("error-at\t"), "{serialized}");
    assert!(serialized.ends_with("\t1\n"), "{serialized}");

    // Bad `order` values -> Fault(OutsideDomain) framed at ("f-series", order_index).
    for bad_order in [
        "-1",
        "1/2",
        "-3/2",
        "x",
        "pi",
        "i",
        "sin(1)",
        "piecewise(x > 0, 1, 2)",
    ] {
        let (out, ctx) = run(
            &Request::new("f-series", "x", "sin(x)")
                .with_operand("center", "0")
                .with_operand("order", bad_order),
            Limits::new(),
        );
        assert_eq!(ctx.retained(), Storage::ZERO);
        assert_eq!(ctx.open_frames(), 0);
        let err = error(&out);
        assert_fault(err, FaultKind::OutsideDomain, None);
        assert_eq!(frames(err), [("f-series", 2)], "order={bad_order:?}");
        let serialized = line(&out);
        assert!(serialized.starts_with("error-at\t"), "{serialized}");
        assert!(serialized.ends_with("\t2\n"), "{serialized}");
    }

    // Condition `order` -> Fault(Syntax) at order index.
    let (out, _) = run(
        &Request::new("f-series", "x", "sin(x)")
            .with_operand("center", "0")
            .with_operand("order", "x > 0"),
        Limits::new(),
    );
    assert_eq!(error(&out).kind(), ErrorKind::Fault(FaultKind::Syntax));
    assert_eq!(frames(error(&out)), [("f-series", 2)]);

    // `order > max_exponent` -> ResourceLimit(Exponent) framed at ("f-series", order_index).
    let (out, ctx) = run(
        &Request::new("f-series", "x", "sin(x)")
            .with_operand("center", "0")
            .with_operand("order", "10"),
        Limits::new().with_max_exponent(5),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(ctx.open_frames(), 0);
    let err = error(&out);
    assert_limit(err, LimitField::Exponent);
    assert_eq!(err.exceeded().unwrap().allowed(), 5);
    assert_eq!(err.exceeded().unwrap().amount(), LimitAmount::Required(10));
    assert_eq!(frames(err), [("f-series", 2)]);

    // `order > (i64::MAX / 8) as u64` under `max_exponent = u64::MAX` -> ResourceLimit(Exponent).
    let series_cap = (i64::MAX / 8) as u64;
    let over_cap = (series_cap + 1).to_string();
    let (out, ctx) = run(
        &Request::new("f-series", "x", "sin(x)")
            .with_operand("center", "0")
            .with_operand("order", &over_cap),
        Limits::new().with_max_exponent(u64::MAX),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(ctx.open_frames(), 0);
    let err = error(&out);
    assert_limit(err, LimitField::Exponent);
    assert_eq!(err.exceeded().unwrap().allowed(), series_cap);
    assert_eq!(
        err.exceeded().unwrap().amount(),
        LimitAmount::Required(series_cap + 1)
    );
    assert_eq!(frames(err), [("f-series", 2)]);

    // `order = 2^100` (> u64::MAX) under `max_exponent = u64::MAX` -> ResourceLimit(Exponent).
    for huge_order in ["2^100", "1267650600228229401496703205376"] {
        let (out, ctx) = run(
            &Request::new("f-series", "x", "sin(x)")
                .with_operand("center", "0")
                .with_operand("order", huge_order),
            Limits::new().with_max_exponent(u64::MAX),
        );
        assert_eq!(ctx.retained(), Storage::ZERO);
        assert_eq!(ctx.open_frames(), 0);
        let err = error(&out);
        assert_limit(err, LimitField::Exponent);
        assert_eq!(err.exceeded().unwrap().allowed(), series_cap);
        assert_eq!(
            err.exceeded().unwrap().amount(),
            LimitAmount::Bound(u64::MAX)
        );
        assert_eq!(frames(err), [("f-series", 2)], "huge_order={huge_order}");
    }

    // Malformed `variable` -> Syntax, no span, no frame (step 5).
    for bad_var in ["", "1x", "x y"] {
        let (out, ctx) = run(
            &Request::new("f-series", bad_var, "sin(x)")
                .with_operand("center", "0")
                .with_operand("order", "3"),
            Limits::new(),
        );
        assert_eq!(ctx.retained(), Storage::ZERO);
        assert_eq!(ctx.open_frames(), 0);
        let err = error(&out);
        assert_fault(err, FaultKind::Syntax, None);
        assert!(err.frames().is_empty(), "bad_var={bad_var:?}");
    }

    // Reserved `variable` -> Unsupported, no span, no frame (step 5).
    for reserved in ["pi", "i", "undefined"] {
        let (out, ctx) = run(
            &Request::new("f-series", reserved, "sin(x)")
                .with_operand("center", "0")
                .with_operand("order", "3"),
            Limits::new(),
        );
        assert_eq!(ctx.retained(), Storage::ZERO);
        assert_eq!(ctx.open_frames(), 0);
        let err = error(&out);
        assert_fault(err, FaultKind::Unsupported, None);
        assert!(err.frames().is_empty(), "reserved={reserved:?}");
    }

    // Contradictory `scope` -> ContradictoryAssumptions at scope index.
    let (out, ctx) = run(
        &Request::new("f-series", "x", "sin(x)")
            .with_operand("scope", "x: positive, x: negative")
            .with_operand("center", "0")
            .with_operand("order", "3"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(ctx.open_frames(), 0);
    let err = error(&out);
    assert_fault(err, FaultKind::ContradictoryAssumptions, Span::new(13, 24));
    assert_eq!(frames(err), [("f-series", 1)]);
    let serialized = line(&out);
    assert!(serialized.starts_with("error-at\t"), "{serialized}");
    assert!(serialized.ends_with("\t1\n"), "{serialized}");
}

#[test]
fn representative_f_series_inputs_obey_exact_limits_and_cancellation() {
    let find_min_limit = |req: &Request, mut hi: u64, make_limits: &dyn Fn(u64) -> Limits| -> u64 {
        let mut c0 = context(make_limits(0));
        if execute(req, &mut c0).result().is_ok() {
            return 0;
        }
        let mut lo = 0_u64;
        while lo + 1 < hi {
            let mid = lo + (hi - lo) / 2;
            let mut c = context(make_limits(mid));
            if execute(req, &mut c).result().is_ok() {
                hi = mid;
            } else {
                lo = mid;
            }
        }
        hi
    };

    let cases: [Request; 7] = [
        Request::new("f-series", "x", "exp(x) * sin(x)")
            .with_operand("center", "0")
            .with_operand("order", "6"),
        Request::new("f-series", "x", "1/sin(x)")
            .with_operand("center", "0")
            .with_operand("order", "4"),
        Request::new("f-series", "x", "asin(x) + acos(x/2) + atan(x)")
            .with_operand("scope", "x: real")
            .with_operand("center", "0")
            .with_operand("order", "5"),
        Request::new("f-series", "x", "exp(sin(x)) / (x * cos(x))")
            .with_operand("center", "0")
            .with_operand("order", "5"),
        Request::new("f-series", "x", "log(x) + sqrt(x)")
            .with_operand("center", "0")
            .with_operand("order", "4"),
        Request::new("f-series", "x", "sin(x)")
            .with_operand("center", "0")
            .with_operand("order", "0"),
        Request::new("f-series", "x", "x / (exp(x) - 1)")
            .with_operand("center", "0")
            .with_operand("order", "9"),
    ];

    let check_ctx = &mut context(wide());
    let held = Storage::new(2, 16);

    // Companion checks required alongside the pole and unevaluated representative cases:
    // `tan(x)` at `pi/2`, order `3` -> `[-1: -1, 1: 1/3]`, and hidden-zero
    // `1/(sin(1)^2 + cos(1)^2 - 1 + x)` at `0`, order `3` -> `unevaluated`.
    let (tan_out, tan_ctx) = run(
        &Request::new("f-series", "x", "tan(x)")
            .with_operand("center", "pi/2")
            .with_operand("order", "3"),
        Limits::new(),
    );
    assert_eq!(tan_ctx.retained(), Storage::ZERO);
    assert_eq!(tan_ctx.open_frames(), 0);
    let tan_se = series_value(&tan_out);
    assert_series_coeffs(tan_se, &[(-1, "-1"), (1, "1/3")], check_ctx, "tan(x) pi/2");
    assert_cond_is(tan_se.condition(), "cos(x) != 0", "tan(x) pi/2 cond");

    let (hz_out, hz_ctx) = run(
        &Request::new("f-series", "x", "1/(sin(1)^2 + cos(1)^2 - 1 + x)")
            .with_operand("center", "0")
            .with_operand("order", "3"),
        Limits::new(),
    );
    assert_eq!(hz_ctx.retained(), Storage::ZERO);
    assert_eq!(hz_ctx.open_frames(), 0);
    let hz_se = series_value(&hz_out);
    assert!(
        !hz_se.is_evaluated(),
        "hidden-zero denominator must stay unevaluated"
    );
    assert!(hz_se.coefficients().is_none());

    for (idx, req) in cases.iter().enumerate() {
        let req_snapshot = req.clone();

        // 1. Baseline execution, structural verification, and serialized line.
        let exec_probe = CountingProbe::never();
        let mut exec_ctx = observed(Limits::new(), FakeClock::at(0), &exec_probe);
        let outcome = execute(req, &mut exec_ctx);
        assert!(
            outcome.result().is_ok(),
            "series-case={idx} baseline failed: {:?}",
            outcome.result()
        );
        assert_eq!(
            exec_ctx.retained(),
            Storage::ZERO,
            "series-case={idx} retained"
        );
        assert_eq!(exec_ctx.open_frames(), 0, "series-case={idx} open_frames");
        let work = exec_ctx.work_used();
        let points = exec_probe.polls();
        assert!(work > 0, "series-case={idx} positive work");
        assert!(points > 0, "series-case={idx} positive charge points");

        let baseline_line = line(&outcome);
        assert_shape(&baseline_line, &outcome);
        assert_eq!(fields(&baseline_line)[4], "series");

        let se = series_value(&outcome);
        match idx {
            0 => {
                assert_series_coeffs(
                    se,
                    &[(1, "1"), (2, "1"), (3, "1/3"), (5, "-1/30")],
                    check_ctx,
                    "series-case=0",
                );
                assert_cond_is(se.condition(), "true", "series-case=0 cond");
            }
            1 => {
                assert_series_coeffs(
                    se,
                    &[(-1, "1"), (1, "1/6"), (3, "7/360")],
                    check_ctx,
                    "series-case=1",
                );
                assert_cond_is(se.condition(), "true", "series-case=1 cond");
            }
            2 => {
                assert_series_coeffs(
                    se,
                    &[(0, "1/2*pi"), (1, "3/2"), (3, "-3/16")],
                    check_ctx,
                    "series-case=2",
                );
                assert_eq!(
                    se.assumptions(),
                    &parse_scope("x: real", check_ctx).unwrap()
                );
            }
            3 => {
                assert_series_coeffs(
                    se,
                    &[
                        (-1, "1"),
                        (0, "1"),
                        (1, "1"),
                        (2, "1/2"),
                        (3, "1/3"),
                        (4, "17/120"),
                    ],
                    check_ctx,
                    "series-case=3",
                );
                assert_cond_is(se.condition(), "true", "series-case=3 cond");
            }
            4 => {
                assert!(!se.is_evaluated(), "series-case=4 must be unevaluated");
                assert!(se.coefficients().is_none());
                assert_cond_is(se.condition(), "x != 0", "series-case=4 cond");
            }
            5 => {
                assert_series_coeffs(se, &[], check_ctx, "series-case=5");
                assert_eq!(
                    fields(&baseline_line)[5],
                    "series(x, center: 0, order: 0; coefficients: []; O((x-(0))^0))"
                );
            }
            6 => {
                assert_series_coeffs(
                    se,
                    &[
                        (0, "1"),
                        (1, "-1/2"),
                        (2, "1/12"),
                        (4, "-1/720"),
                        (6, "1/30240"),
                        (8, "-1/1209600"),
                    ],
                    check_ctx,
                    "series-case=6",
                );
                assert_cond_is(se.condition(), "true", "series-case=6 cond");
            }
            other => panic!("unexpected series representative index {other}"),
        }

        // Measure tight `max_nodes`, `max_storage_bytes`, and serialize polls.
        let peak_nodes = find_min_limit(req, Limits::new().max_nodes, &|n| {
            Limits::new().with_max_nodes(n)
        });
        let peak_bytes = find_min_limit(req, Limits::new().max_storage_bytes, &|b| {
            Limits::new().with_max_storage_bytes(b)
        });
        let line_len = baseline_line.len() as u64;

        let ser_probe = CountingProbe::never();
        let mut ser_count_ctx = observed(Limits::new(), FakeClock::at(0), &ser_probe);
        let _ = serialize(&outcome, &mut ser_count_ctx).unwrap();
        let ser_points = ser_probe.polls();
        assert!(
            ser_points > 0,
            "series-case={idx} expected positive serialize polls"
        );

        println!(
            "series-case={idx} work={work} peak_nodes={peak_nodes} peak_bytes={peak_bytes} line_len={line_len} points={points} ser_points={ser_points}"
        );

        // 2. Exact `max_work` passes; `work - 1` fails with `ResourceLimit(Work)`.
        let mut ok_work = context(Limits::new().with_max_work(work));
        let ok_work_guard = ok_work.reserve(held).unwrap();
        let ok_out = execute(req, &mut ok_work);
        assert!(
            ok_out.result().is_ok(),
            "series-case={idx} exact work failed"
        );
        assert_eq!(
            line(&ok_out),
            baseline_line,
            "series-case={idx} exact work answer"
        );
        assert_eq!(ok_work.retained(), held);
        assert_eq!(ok_work.open_frames(), 0);
        ok_work.release(ok_work_guard);
        assert_eq!(ok_work.retained(), Storage::ZERO);

        let mut fail_work = context(Limits::new().with_max_work(work - 1));
        let fail_work_guard = fail_work.reserve(held).unwrap();
        let fail_out = execute(req, &mut fail_work);
        assert_limit_safe(error(&fail_out), LimitField::Work, idx);
        assert_eq!(fail_work.retained(), held);
        assert_eq!(fail_work.open_frames(), 0);
        assert_eq!(req, &req_snapshot);
        fail_work.release(fail_work_guard);
        assert_eq!(fail_work.retained(), Storage::ZERO);

        // 3. Exact `max_nodes` passes; `peak_nodes - 1` fails with `ResourceLimit(Nodes)`.
        let mut ok_nodes = context(Limits::new().with_max_nodes(peak_nodes + held.nodes));
        let ok_nodes_guard = ok_nodes.reserve(held).unwrap();
        let ok_nodes_out = execute(req, &mut ok_nodes);
        assert!(
            ok_nodes_out.result().is_ok(),
            "series-case={idx} exact peak_nodes failed"
        );
        assert_eq!(ok_nodes.retained(), held);
        assert_eq!(ok_nodes.open_frames(), 0);
        ok_nodes.release(ok_nodes_guard);
        assert_eq!(ok_nodes.retained(), Storage::ZERO);
        assert!(
            peak_nodes > 0,
            "series-case={idx} expected positive peak_nodes"
        );
        {
            let mut fail_nodes = context(Limits::new().with_max_nodes(peak_nodes + held.nodes - 1));
            let fail_nodes_guard = fail_nodes.reserve(held).unwrap();
            let fail_nodes_out = execute(req, &mut fail_nodes);
            assert_limit_safe(error(&fail_nodes_out), LimitField::Nodes, 10 + idx);
            assert_eq!(fail_nodes.retained(), held);
            assert_eq!(fail_nodes.open_frames(), 0);
            assert_eq!(req, &req_snapshot);
            fail_nodes.release(fail_nodes_guard);
            assert_eq!(fail_nodes.retained(), Storage::ZERO);
        }

        // 4. Exact `max_storage_bytes` passes; `peak_bytes - 1` fails with `ResourceLimit(StorageBytes)`.
        let mut ok_bytes = context(Limits::new().with_max_storage_bytes(peak_bytes + held.bytes));
        let ok_bytes_guard = ok_bytes.reserve(held).unwrap();
        let ok_bytes_out = execute(req, &mut ok_bytes);
        assert!(
            ok_bytes_out.result().is_ok(),
            "series-case={idx} exact peak_bytes failed"
        );
        assert_eq!(ok_bytes.retained(), held);
        assert_eq!(ok_bytes.open_frames(), 0);
        ok_bytes.release(ok_bytes_guard);
        assert_eq!(ok_bytes.retained(), Storage::ZERO);
        assert!(
            peak_bytes > 0,
            "series-case={idx} expected positive peak_bytes"
        );
        {
            let mut fail_bytes =
                context(Limits::new().with_max_storage_bytes(peak_bytes + held.bytes - 1));
            let fail_bytes_guard = fail_bytes.reserve(held).unwrap();
            let fail_bytes_out = execute(req, &mut fail_bytes);
            assert_limit_safe(error(&fail_bytes_out), LimitField::StorageBytes, 20 + idx);
            assert_eq!(fail_bytes.retained(), held);
            assert_eq!(fail_bytes.open_frames(), 0);
            assert_eq!(req, &req_snapshot);
            fail_bytes.release(fail_bytes_guard);
            assert_eq!(fail_bytes.retained(), Storage::ZERO);
        }

        // 5. Exact `max_output_bytes` passes; `line_len - 1` fails with `OutputBytes` and zero partial line.
        let mut ok_out_ctx = context(Limits::new().with_max_output_bytes(line_len));
        let ok_out_guard = ok_out_ctx.reserve(held).unwrap();
        let ok_bytes_line = serialize(&outcome, &mut ok_out_ctx).unwrap();
        assert_eq!(ok_bytes_line, baseline_line.as_bytes());
        assert_eq!(ok_out_ctx.output_used(), line_len);
        assert_eq!(ok_out_ctx.retained(), held);
        assert_eq!(ok_out_ctx.open_frames(), 0);
        ok_out_ctx.release(ok_out_guard);
        assert_eq!(ok_out_ctx.retained(), Storage::ZERO);

        let mut fail_out_ctx = context(Limits::new().with_max_output_bytes(line_len - 1));
        let fail_out_guard = fail_out_ctx.reserve(held).unwrap();
        let err_out = serialize(&outcome, &mut fail_out_ctx).unwrap_err();
        assert_limit_safe(&err_out, LimitField::OutputBytes, 30 + idx);
        assert!(fail_out_ctx.output_used() < line_len);
        assert_eq!(fail_out_ctx.retained(), held);
        assert_eq!(fail_out_ctx.open_frames(), 0);
        fail_out_ctx.release(fail_out_guard);
        assert_eq!(fail_out_ctx.retained(), Storage::ZERO);

        // 6. Cancellation at every charge point `1..=points` during `execute`.
        for k in 1..=points {
            let probe = CountingProbe::after(k - 1);
            let mut cancel_ctx = observed(Limits::new(), FakeClock::at(0), &probe);
            let cancel_guard = cancel_ctx.reserve(held).unwrap();
            let cancel_out = execute(req, &mut cancel_ctx);
            assert_eq!(
                error(&cancel_out).kind(),
                ErrorKind::Cancelled,
                "series-case={idx} cancel execute poll={k}/{points}"
            );
            assert_eq!(
                probe.polls(),
                k,
                "series-case={idx} cancel poll count k={k}"
            );
            assert_eq!(
                cancel_ctx.retained(),
                held,
                "series-case={idx} cancel retained"
            );
            assert_eq!(
                cancel_ctx.open_frames(),
                0,
                "series-case={idx} cancel open_frames"
            );
            assert_eq!(req, &req_snapshot, "series-case={idx} request mutated");

            let ser_err = serialize(&cancel_out, &mut cancel_ctx).unwrap_err();
            assert_eq!(
                ser_err.kind(),
                ErrorKind::Cancelled,
                "series-case={idx} cancel serialize poll={k}"
            );
            assert_eq!(cancel_ctx.output_used(), 0);
            assert_eq!(cancel_ctx.retained(), held);
            assert_eq!(cancel_ctx.open_frames(), 0);
            cancel_ctx.release(cancel_guard);
            assert_eq!(cancel_ctx.retained(), Storage::ZERO);
        }

        // 7. Cancellation at every charge point `1..=ser_points` during `serialize`.
        for k in 1..=ser_points {
            let probe = CountingProbe::after(k - 1);
            let mut cancel_ser = observed(Limits::new(), FakeClock::at(0), &probe);
            let cancel_guard = cancel_ser.reserve(held).unwrap();
            let ser_err = serialize(&outcome, &mut cancel_ser).unwrap_err();
            assert_eq!(
                ser_err.kind(),
                ErrorKind::Cancelled,
                "series-case={idx} serialize cancel poll={k}/{ser_points}"
            );
            assert_eq!(cancel_ser.retained(), held);
            assert_eq!(cancel_ser.open_frames(), 0);
            cancel_ser.release(cancel_guard);
            assert_eq!(cancel_ser.retained(), Storage::ZERO);
        }
    }
}

#[test]
fn deep_f_series_commands_pass_on_a_2_mib_stack() {
    let handle = std::thread::Builder::new()
        .name("series-2mib-stack".to_owned())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let check_ctx = &mut context(wide());
            let raised = Limits::new()
                .with_max_depth(2_048)
                .with_max_work(u64::MAX)
                .with_max_nodes(5_000_000)
                .with_max_storage_bytes(512 << 20)
                .with_max_input_bytes(1 << 20)
                .with_max_output_bytes(16 << 20);

            // 1. 200-layer nested composition `sin(sin(...sin(x)...))` at `0`, order `4`.
            let comp_layers = 200_usize;
            let mut deep_sin = String::with_capacity(comp_layers * 5 + 1);
            for _ in 0..comp_layers {
                deep_sin.push_str("sin(");
            }
            deep_sin.push('x');
            for _ in 0..comp_layers {
                deep_sin.push(')');
            }
            let sin_req = Request::new("f-series", "x", &deep_sin)
                .with_operand("center", "0")
                .with_operand("order", "4");

            let mut default_ctx = context(Limits::new());
            let bounded_out = execute(&sin_req, &mut default_ctx);
            assert_limit(error(&bounded_out), LimitField::Depth);
            assert_eq!(default_ctx.retained(), Storage::ZERO);
            assert_eq!(default_ctx.open_frames(), 0);

            let mut sin_ctx = context(raised);
            let sin_out = execute(&sin_req, &mut sin_ctx);
            assert!(
                sin_out.result().is_ok(),
                "200-layer sin composition f-series failed: {:?}",
                sin_out.result()
            );
            assert_eq!(sin_ctx.retained(), Storage::ZERO);
            assert_eq!(sin_ctx.open_frames(), 0);
            assert_series_coeffs(
                series_value(&sin_out),
                &[(1, "1"), (3, "-100/3")],
                check_ctx,
                "200-layer sin f-series",
            );
            let sin_bytes = serialize(&sin_out, &mut sin_ctx).unwrap();
            assert_eq!(sin_ctx.retained(), Storage::ZERO);
            assert_eq!(sin_ctx.open_frames(), 0);
            let sin_line = String::from_utf8(sin_bytes).unwrap();
            assert_shape(&sin_line, &sin_out);
            assert_eq!(fields(&sin_line)[4], "series");

            // 2. 500-layer nested sum chain `x + (x + (... + x))` at `0`, order `4`.
            let sum_layers = 500_usize;
            let mut deep_sum = String::with_capacity(sum_layers * 6 + 1);
            for _ in 0..sum_layers {
                deep_sum.push_str("x + (");
            }
            deep_sum.push('x');
            for _ in 0..sum_layers {
                deep_sum.push(')');
            }
            let sum_req = Request::new("f-series", "x", &deep_sum)
                .with_operand("center", "0")
                .with_operand("order", "4");

            let mut default_sum_ctx = context(Limits::new());
            let bounded_sum = execute(&sum_req, &mut default_sum_ctx);
            assert_limit(error(&bounded_sum), LimitField::Depth);
            assert_eq!(default_sum_ctx.retained(), Storage::ZERO);
            assert_eq!(default_sum_ctx.open_frames(), 0);

            let mut sum_ctx = context(raised);
            let sum_out = execute(&sum_req, &mut sum_ctx);
            assert!(
                sum_out.result().is_ok(),
                "500-layer sum f-series failed: {:?}",
                sum_out.result()
            );
            assert_eq!(sum_ctx.retained(), Storage::ZERO);
            assert_eq!(sum_ctx.open_frames(), 0);
            assert_series_coeffs(
                series_value(&sum_out),
                &[(1, "501")],
                check_ctx,
                "500-layer sum f-series",
            );
            let sum_bytes = serialize(&sum_out, &mut sum_ctx).unwrap();
            assert_eq!(sum_ctx.retained(), Storage::ZERO);
            assert_eq!(sum_ctx.open_frames(), 0);
            let sum_line = String::from_utf8(sum_bytes).unwrap();
            assert_shape(&sum_line, &sum_out);
            assert_eq!(fields(&sum_line)[4], "series");

            // 3. 500-layer nested product chain `(1 + x) * ((1 - x) * ...)` at `0`, order `4`
            //    (`(1 - x^2)^250 = 1 - 250*x^2 + O(x^4)`).
            let prod_pairs = 250_usize;
            let mut deep_prod = String::with_capacity(prod_pairs * 24 + 4);
            for _ in 0..prod_pairs {
                deep_prod.push_str("(1 + x) * ((1 - x) * (");
            }
            deep_prod.push('1');
            for _ in 0..prod_pairs {
                deep_prod.push_str("))");
            }
            let prod_req = Request::new("f-series", "x", &deep_prod)
                .with_operand("center", "0")
                .with_operand("order", "4");

            let mut default_prod_ctx = context(Limits::new());
            let bounded_prod = execute(&prod_req, &mut default_prod_ctx);
            assert_limit(error(&bounded_prod), LimitField::Depth);
            assert_eq!(default_prod_ctx.retained(), Storage::ZERO);
            assert_eq!(default_prod_ctx.open_frames(), 0);

            let mut prod_ctx = context(raised);
            let prod_out = execute(&prod_req, &mut prod_ctx);
            assert!(
                prod_out.result().is_ok(),
                "500-layer product f-series failed: {:?}",
                prod_out.result()
            );
            assert_eq!(prod_ctx.retained(), Storage::ZERO);
            assert_eq!(prod_ctx.open_frames(), 0);
            assert_series_coeffs(
                series_value(&prod_out),
                &[(0, "1"), (2, "-250")],
                check_ctx,
                "500-layer product f-series",
            );
            let prod_bytes = serialize(&prod_out, &mut prod_ctx).unwrap();
            assert_eq!(prod_ctx.retained(), Storage::ZERO);
            assert_eq!(prod_ctx.open_frames(), 0);
            let prod_line = String::from_utf8(prod_bytes).unwrap();
            assert_shape(&prod_line, &prod_out);
            assert_eq!(fields(&prod_line)[4], "series");
        })
        .expect("spawn 2 MiB stack thread");

    handle
        .join()
        .expect("deep f-series 2 MiB stack thread panicked");
}

// ---------------------------------------------------------------------------
// Real algebraic numbers command entry, value kinds, nested algebraic-evaluation
// category, and resource/cancellation boundaries

#[test]
fn command_entry_positive_examples_for_all_six_real_algebraic_commands() {
    // 1. `alg`: rational folding, irrational display, and variable ignored.
    let alg_rat = execute(
        &Request::new("alg", "invalid var!", "root(x^2 - 2, 1)^2").with_input_version(7),
        &mut context(Limits::new()),
    );
    assert_eq!(
        serialize(&alg_rat, &mut context(Limits::new())).unwrap(),
        b"answer\t7\t0\t0\treal-algebraic\t2\t-\t-\n"
    );

    let alg_sum = execute(
        &Request::new("alg", "", "root(x^2 - 2, 1) + root(x^2 - 3, 1)"),
        &mut context(Limits::new()),
    );
    assert_eq!(
        serialize(&alg_sum, &mut context(Limits::new())).unwrap(),
        b"answer\t0\t0\t0\treal-algebraic\troot(1 - 10*x^2 + x^4, 3)\t-\t-\n"
    );

    // 2. `alg-root`: rational root selection and non-binomial cubic with named variable.
    let alg_root_rat = execute(
        &Request::new("alg-root", "x", "(x - 1)^3 * (x + 2)").with_operand("index", "1"),
        &mut context(Limits::new()),
    );
    assert_eq!(
        serialize(&alg_root_rat, &mut context(Limits::new())).unwrap(),
        b"answer\t0\t0\t0\treal-algebraic\t1\t-\t-\n"
    );

    let alg_root_cubic = execute(
        &Request::new("alg-root", "t", "t^3 - 3*t + 1").with_operand("index", "1"),
        &mut context(Limits::new()),
    );
    assert_eq!(
        serialize(&alg_root_cubic, &mut context(Limits::new())).unwrap(),
        b"answer\t0\t0\t0\treal-algebraic\troot(1 - 3*x + x^3, 1)\t-\t-\n"
    );

    // 3. `radical`: real-branch odd root of negative and even root of positive irrational.
    let rad_odd = execute(
        &Request::new("radical", "", "-8").with_operand("degree", "3"),
        &mut context(Limits::new()),
    );
    assert_eq!(
        serialize(&rad_odd, &mut context(Limits::new())).unwrap(),
        b"answer\t0\t0\t0\treal-algebraic\t-2\t-\t-\n"
    );

    let rad_irr = execute(
        &Request::new("radical", "", "root(x^2 - 2, 1)").with_operand("degree", "2"),
        &mut context(Limits::new()),
    );
    assert_eq!(
        serialize(&rad_irr, &mut context(Limits::new())).unwrap(),
        b"answer\t0\t0\t0\treal-algebraic\troot(-2 + x^4, 1)\t-\t-\n"
    );

    // 4. `alg-compare`: `-1`, `0`, `1` encoded as `Answer::Term` (`value` line).
    for (left, right, expected) in [
        (
            "root(x^2 - 2, 1)",
            "root(x^2 - 3, 1)",
            b"value\t0\t0\t0\t-1\n".as_slice(),
        ),
        (
            "root(x^2 - 2, 1) + root(x^2 - 3, 1)",
            "root(1 - 10*x^2 + x^4, 3)",
            b"value\t0\t0\t0\t0\n".as_slice(),
        ),
        (
            "root(x^2 - 3, 1)",
            "root(x^2 - 2, 1)",
            b"value\t0\t0\t0\t1\n".as_slice(),
        ),
    ] {
        let out = execute(
            &Request::new("alg-compare", "", left).with_operand("right", right),
            &mut context(Limits::new()),
        );
        assert_eq!(
            serialize(&out, &mut context(Limits::new())).unwrap(),
            expected,
            "alg-compare({left}, {right})"
        );
    }

    // 5. `minpoly`: default `"x"` and named `"t"`, rational and compound irrational.
    let mp_sum = execute(
        &Request::new("minpoly", "x", "root(x^2 - 2, 1) + root(x^2 - 3, 1)"),
        &mut context(Limits::new()),
    );
    assert_eq!(
        serialize(&mp_sum, &mut context(Limits::new())).unwrap(),
        b"value\t0\t0\t0\t1 - 10*x^2 + x^4\n"
    );

    let mp_t = execute(
        &Request::new("minpoly", "t", "root(x^2 - 2, 1)"),
        &mut context(Limits::new()),
    );
    assert_eq!(
        serialize(&mp_t, &mut context(Limits::new())).unwrap(),
        b"value\t0\t0\t0\t-2 + t^2\n"
    );

    // 6. `alg-at`: rational and irrational results with named variable `"t"`.
    let at_rat = execute(
        &Request::new("alg-at", "t", "t^2 + 1").with_operand("point", "root(t^2 - 2, 1)"),
        &mut context(Limits::new()),
    );
    assert_eq!(
        serialize(&at_rat, &mut context(Limits::new())).unwrap(),
        b"answer\t0\t0\t0\treal-algebraic\t3\t-\t-\n"
    );

    let at_irr = execute(
        &Request::new("alg-at", "t", "(t^2 + 1)/(t - 1)").with_operand("point", "root(t^2 - 2, 1)"),
        &mut context(Limits::new()),
    );
    assert_eq!(
        serialize(&at_irr, &mut context(Limits::new())).unwrap(),
        b"answer\t0\t0\t0\treal-algebraic\troot(-9 - 6*x + x^2, 1)\t-\t-\n"
    );
}

#[test]
fn command_entry_negative_examples_for_all_six_real_algebraic_commands() {
    // Missing required roles (step 4 -> Syntax, no frame).
    for (op, var, input) in [
        ("alg-root", "x", "x^2 - 2"),
        ("radical", "", "2"),
        ("alg-compare", "", "1"),
        ("alg-at", "x", "x + 1"),
    ] {
        let out = execute(&Request::new(op, var, input), &mut context(Limits::new()));
        let err = error(&out);
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Syntax), "{op}");
        assert!(err.frames().is_empty(), "{op}");
    }

    // Unknown role and duplicate role (step 3 -> Unsupported / Syntax at operand index).
    let unknown_role = execute(
        &Request::new("alg", "", "2").with_operand("scope", "x: real"),
        &mut context(Limits::new()),
    );
    let err = error(&unknown_role);
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Unsupported));
    assert_eq!(err.frames().len(), 1);
    assert_eq!(
        (err.frames()[0].name(), err.frames()[0].operand_index()),
        ("alg", 1)
    );

    let dup_role = execute(
        &Request::new("radical", "", "8")
            .with_operand("degree", "3")
            .with_operand("degree", "3"),
        &mut context(Limits::new()),
    );
    let err = error(&dup_role);
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Syntax));
    assert_eq!(err.frames().len(), 1);
    assert_eq!(
        (err.frames()[0].name(), err.frames()[0].operand_index()),
        ("radical", 2)
    );

    // Step-5 variable validation for `alg-root`, `minpoly`, and `alg-at` (no span, no frame).
    for (op, req) in [
        (
            "alg-root",
            Request::new("alg-root", "1x", "x^2 - 2").with_operand("index", "0"),
        ),
        ("minpoly", Request::new("minpoly", "1x", "2")),
        (
            "alg-at",
            Request::new("alg-at", "1x", "x").with_operand("point", "1"),
        ),
    ] {
        let out = execute(&req, &mut context(Limits::new()));
        let err = error(&out);
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Syntax), "{op}");
        assert_eq!(err.span(), None, "{op}");
        assert!(err.frames().is_empty(), "{op}");
    }

    // `alg` negative cases: empty input, free symbol, division by zero, non-algebraic call.
    let alg_empty = execute(&Request::new("alg", "", "   "), &mut context(Limits::new()));
    assert_eq!(
        error(&alg_empty).kind(),
        ErrorKind::Fault(FaultKind::Syntax)
    );
    assert_eq!(error(&alg_empty).span(), Span::new(3, 3));

    let alg_sym = execute(
        &Request::new("alg", "", "x + 1"),
        &mut context(Limits::new()),
    );
    assert_eq!(
        error(&alg_sym).kind(),
        ErrorKind::Fault(FaultKind::UnknownSymbol)
    );

    let alg_div0 = execute(
        &Request::new("alg", "", "1/(root(x^2 - 2, 1) - root(x^2 - 2, 1))"),
        &mut context(Limits::new()),
    );
    assert_eq!(
        error(&alg_div0).kind(),
        ErrorKind::Fault(FaultKind::DivisionByZero)
    );

    let alg_sin = execute(
        &Request::new("alg", "", "sin(1)"),
        &mut context(Limits::new()),
    );
    assert_eq!(
        error(&alg_sin).kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );

    // `alg-root` negative cases: NotPolynomial, zero/constant poly, out-of-range/negative/non-integer/symbolic index, exponent limit.
    let ar_notpoly = execute(
        &Request::new("alg-root", "x", "1/x").with_operand("index", "0"),
        &mut context(Limits::new()),
    );
    assert_eq!(
        error(&ar_notpoly).kind(),
        ErrorKind::Fault(FaultKind::NotPolynomial)
    );

    for (poly, idx, expected_frame_idx) in [
        ("0", "0", 0_u64),
        ("5", "0", 0_u64),
        ("x^2 + 1", "0", 0_u64),
        ("x^2 - 2", "-1", 1_u64),
        ("x^2 - 2", "1/2", 1_u64),
        ("x^2 - 2", "x", 1_u64),
        ("x^2 - 2", "root(x^2 - 2, 1)", 1_u64),
    ] {
        let out = execute(
            &Request::new("alg-root", "x", poly).with_operand("index", idx),
            &mut context(Limits::new()),
        );
        let err = error(&out);
        assert_eq!(
            err.kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain),
            "alg-root({poly}, {idx})"
        );
        assert_eq!(err.frames().len(), 1);
        assert_eq!(err.frames()[0].operand_index(), expected_frame_idx);
    }

    let ar_exp = execute(
        &Request::new("alg-root", "x", "x - 1").with_operand("index", "5"),
        &mut context(Limits::new().with_max_exponent(4)),
    );
    assert_limit(error(&ar_exp), LimitField::Exponent);
    assert_eq!(error(&ar_exp).frames()[0].operand_index(), 1);

    let ar_width = execute(
        &Request::new("alg-root", "x", "x - 1").with_operand("index", "9223372036854775808"),
        &mut context(Limits::new().with_max_exponent(u64::MAX)),
    );
    let ar_width_err = error(&ar_width);
    assert_limit(ar_width_err, LimitField::Exponent);
    assert_eq!(ar_width_err.exceeded().unwrap().allowed(), i64::MAX as u64);
    assert_eq!(
        ar_width_err.exceeded().unwrap().amount(),
        LimitAmount::Required(1_u64 << 63)
    );
    assert_eq!(ar_width_err.frames()[0].operand_index(), 1);

    // `radical` negative cases: degree 0, negative, fractional, symbolic, even root of negative, exponent limit.
    for (radicand, deg, expected_frame_idx) in [
        ("2", "0", 1_u64),
        ("2", "-3", 1_u64),
        ("2", "1/2", 1_u64),
        ("2", "x", 1_u64),
        ("-2", "2", 0_u64),
    ] {
        let out = execute(
            &Request::new("radical", "", radicand).with_operand("degree", deg),
            &mut context(Limits::new()),
        );
        let err = error(&out);
        assert_eq!(
            err.kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain),
            "radical({radicand}, {deg})"
        );
        assert_eq!(err.frames().len(), 1);
        assert_eq!(err.frames()[0].operand_index(), expected_frame_idx);
    }

    let rad_exp = execute(
        &Request::new("radical", "", "2").with_operand("degree", "5"),
        &mut context(Limits::new().with_max_exponent(4)),
    );
    assert_limit(error(&rad_exp), LimitField::Exponent);
    assert_eq!(error(&rad_exp).frames()[0].operand_index(), 1);

    let rad_width = execute(
        &Request::new("radical", "", "2").with_operand("degree", "9223372036854775808"),
        &mut context(Limits::new().with_max_exponent(u64::MAX)),
    );
    let rad_width_err = error(&rad_width);
    assert_limit(rad_width_err, LimitField::Exponent);
    assert_eq!(rad_width_err.exceeded().unwrap().allowed(), i64::MAX as u64);
    assert_eq!(
        rad_width_err.exceeded().unwrap().amount(),
        LimitAmount::Required(1_u64 << 63)
    );
    assert_eq!(rad_width_err.frames()[0].operand_index(), 1);

    // `alg-compare` negative cases: symbolic right operand attributed to index 1.
    let cmp_sym = execute(
        &Request::new("alg-compare", "", "1").with_operand("right", "y"),
        &mut context(Limits::new()),
    );
    let err = error(&cmp_sym);
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::UnknownSymbol));
    assert_eq!(err.frames().len(), 1);
    assert_eq!(
        (err.frames()[0].name(), err.frames()[0].operand_index()),
        ("alg-compare", 1)
    );

    // `minpoly` negative cases: empty input -> Syntax; free symbol -> UnknownSymbol.
    let mp_empty = execute(
        &Request::new("minpoly", "x", ""),
        &mut context(Limits::new()),
    );
    assert_eq!(error(&mp_empty).kind(), ErrorKind::Fault(FaultKind::Syntax));
    let mp_sym = execute(
        &Request::new("minpoly", "x", "x"),
        &mut context(Limits::new()),
    );
    assert_eq!(
        error(&mp_sym).kind(),
        ErrorKind::Fault(FaultKind::UnknownSymbol)
    );

    // `alg-at` negative cases: non-rational input, symbolic point, excluded removable hole.
    let at_notrat = execute(
        &Request::new("alg-at", "x", "sin(x)").with_operand("point", "1"),
        &mut context(Limits::new()),
    );
    assert_eq!(
        error(&at_notrat).kind(),
        ErrorKind::Fault(FaultKind::NotPolynomial)
    );

    let at_sym_pt = execute(
        &Request::new("alg-at", "x", "x + 1").with_operand("point", "z"),
        &mut context(Limits::new()),
    );
    let err = error(&at_sym_pt);
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::UnknownSymbol));
    assert_eq!(err.frames().len(), 1);
    assert_eq!(
        (err.frames()[0].name(), err.frames()[0].operand_index()),
        ("alg-at", 1)
    );

    let at_excl = execute(
        &Request::new("alg-at", "x", "0/(x^2 - 2)").with_operand("point", "root(x^2 - 2, 1)"),
        &mut context(Limits::new()),
    );
    assert_eq!(
        error(&at_excl).kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );
}

#[test]
fn real_algebraic_and_algebraic_constant_display_determinism_and_output_bounds() {
    // 1. `real-algebraic`: deterministic across runs and across distinct construction orders.
    let req_a = Request::new("alg", "", "root(x^2 - 2, 1) + root(x^2 - 3, 1)");
    let req_b = Request::new("alg", "", "root(x^2 - 3, 1) + root(x^2 - 2, 1)");
    let req_c = Request::new("alg-root", "t", "t^4 - 10*t^2 + 1").with_operand("index", "3");
    let out_a = execute(&req_a, &mut context(Limits::new()));
    let out_b = execute(&req_b, &mut context(Limits::new()));
    let out_c = execute(&req_c, &mut context(Limits::new()));

    let mut ctx1 = context(Limits::new());
    let bytes1 = serialize(&out_a, &mut ctx1).unwrap();
    let mut ctx2 = context(Limits::new());
    let bytes2 = serialize(&out_b, &mut ctx2).unwrap();
    let mut ctx3 = context(Limits::new());
    let bytes3 = serialize(&out_c, &mut ctx3).unwrap();
    assert_eq!(
        bytes1,
        b"answer\t0\t0\t0\treal-algebraic\troot(1 - 10*x^2 + x^4, 3)\t-\t-\n"
    );
    assert_eq!(bytes1, bytes2);
    assert_eq!(bytes1, bytes3);
    assert_eq!(ctx1.output_used(), bytes1.len() as u64);

    // Exact `max_output_bytes` passes; one byte less fails with `OutputBytes` and no partial output.
    let len = bytes1.len() as u64;
    let mut exact = context(Limits::new().with_max_output_bytes(len));
    assert_eq!(serialize(&out_a, &mut exact).unwrap(), bytes1);
    assert_eq!(exact.output_used(), len);
    assert_eq!(exact.retained(), Storage::ZERO);

    let mut tight = context(Limits::new().with_max_output_bytes(len - 1));
    let err = serialize(&out_a, &mut tight).unwrap_err();
    assert_limit(&err, LimitField::OutputBytes);
    assert_eq!(tight.retained(), Storage::ZERO);

    // 2. `algebraic-constant` (`TermKind::Constant` in `Answer::Term`): deterministic across
    //    reducible vs. irreducible construction paths, exact output-byte charging, tight bound.
    let term_a = execute(
        &Request::new("simplify", "", "root(x^3 - 3*x + 1, 1)"),
        &mut context(Limits::new()),
    );
    let term_b = execute(
        &Request::new("simplify", "", "root((t - 5)*(t^3 - 3*t + 1), 1)"),
        &mut context(Limits::new()),
    );
    assert_eq!(value(&term_a).kind(), TermKind::Constant);
    assert!(value(&term_a).as_real_algebraic().is_some());

    let mut tc1 = context(Limits::new());
    let tbytes1 = serialize(&term_a, &mut tc1).unwrap();
    let mut tc2 = context(Limits::new());
    let tbytes2 = serialize(&term_b, &mut tc2).unwrap();
    assert_eq!(tbytes1, b"value\t0\t0\t0\troot(1 - 3*x + x^3, 1)\n");
    assert_eq!(tbytes1, tbytes2);
    assert_eq!(tc1.output_used(), tbytes1.len() as u64);

    let tlen = tbytes1.len() as u64;
    let mut texact = context(Limits::new().with_max_output_bytes(tlen));
    assert_eq!(serialize(&term_a, &mut texact).unwrap(), tbytes1);
    let mut ttight = context(Limits::new().with_max_output_bytes(tlen - 1));
    let terr = serialize(&term_a, &mut ttight).unwrap_err();
    assert_limit(&terr, LimitField::OutputBytes);
    assert_eq!(ttight.retained(), Storage::ZERO);
}

#[test]
fn real_algebraic_and_algebraic_constant_roundtrip_via_input_grammar() {
    let mut c = context(wide());

    // 1. `real-algebraic` values displayed via `format_display` parse back via `parse`
    //    and evaluate to the exact same `RealAlgebraic` value.
    for req in [
        Request::new("alg", "", "3/7"),
        Request::new("alg", "", "root(x^2 - 2, 1)"),
        Request::new("alg", "", "root(x^2 - 2, 1) + root(x^2 - 3, 1)"),
        Request::new("alg-root", "t", "t^3 - 3*t + 1").with_operand("index", "0"),
        Request::new("alg-root", "t", "t^3 - 3*t + 1").with_operand("index", "1"),
        Request::new("alg-root", "t", "t^3 - 3*t + 1").with_operand("index", "2"),
        Request::new("radical", "", "root(x^2 - 2, 1)").with_operand("degree", "2"),
    ] {
        let out = execute(&req, &mut c);
        let Settled::Value(Answer::RealAlgebraic(val)) = out.result().as_ref().unwrap() else {
            panic!("expected Answer::RealAlgebraic for {req:?}");
        };
        let displayed = val.format_display(&mut c).unwrap();
        let reparsed_term = parse(&displayed, &mut c).unwrap();
        let reparsed_val = evaluate_algebraic_term(&reparsed_term, &mut c).unwrap();
        assert!(
            val.equals(&reparsed_val, &mut c).unwrap(),
            "real-algebraic roundtrip failed for {displayed}"
        );
    }

    // 2. `algebraic-constant` terms displayed via `Term::display` parse back via `parse`
    //    to structurally equal canonical `Term`s.
    for src in [
        "root(x^3 - 3*x + 1, 0)",
        "root(x^3 - 3*x + 1, 1)",
        "root(x^3 - 3*x + 1, 2)",
        "2*root(x^3 - 3*x + 1, 1) + root(x^2 - 2, 1)",
        "x*root(t^3 - 3*t + 1, 0)^3 + 1",
    ] {
        let original = parse(src, &mut c).unwrap();
        let displayed = original.display(&mut c).unwrap();
        let reparsed = parse(&displayed, &mut c).unwrap();
        assert!(
            original.equals(&reparsed, &mut c).unwrap(),
            "algebraic-constant roundtrip failed: {src} -> {displayed}"
        );
    }
}

#[test]
fn deepest_causal_chain_has_exactly_d_nested_frames_via_alg_at() {
    let d = nested_frames();
    assert_eq!(d, 1);

    for (func, pt) in [
        ("0/(x^2 - 2)", "root(x^2 - 2, 1)"),
        ("1/(x^2 - 2)", "root(x^2 - 2, 0)"),
        ("(x^2 - 2)/(x^2 - 2)", "root(x^2 - 2, 1)"),
    ] {
        let req = Request::new("alg-at", "x", func).with_operand("point", pt);
        let out = execute(&req, &mut context(Limits::new()));
        let err = error(&out);
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
        assert_eq!(
            err.frames().len(),
            1 + d,
            "deepest causal chain must have entry frame + d={d} nested frame(s)"
        );
        assert_eq!(
            (err.frames()[0].name(), err.frames()[0].operand_index()),
            ("alg-at", 0)
        );
        assert_eq!(
            (err.frames()[1].name(), err.frames()[1].operand_index()),
            ("algebraic-evaluation", 0)
        );
        let fb = serialize(&out, &mut context(Limits::new())).unwrap();
        let text = String::from_utf8(fb).unwrap();
        assert_shape(&text, &out);
        let cols = fields(&text);
        assert_eq!(cols[0], "error-at");
        assert_eq!(cols[11], "0>algebraic-evaluation#0");
    }
}

#[test]
fn nested_algebraic_evaluation_writes_location_via_alg_at() {
    // 1. Excluded removable hole triggers nested category `algebraic-evaluation` at step operand 0.
    let req = Request::new("alg-at", "x", "0/(x^2 - 2)").with_operand("point", "root(x^2 - 2, 1)");
    let out = execute(&req, &mut context(Limits::new()));
    let err = error(&out);
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
    assert_eq!(err.span(), None);
    assert_eq!(err.frames().len(), 2);
    assert_eq!(
        (err.frames()[0].name(), err.frames()[0].operand_index()),
        ("alg-at", 0)
    );
    assert_eq!(
        (err.frames()[1].name(), err.frames()[1].operand_index()),
        ("algebraic-evaluation", 0)
    );
    let line_bytes = serialize(&out, &mut context(Limits::new())).unwrap();
    assert!(line_bytes.len() <= 656, "fallback line fits B = 656");
    let text = String::from_utf8(line_bytes).unwrap();
    assert_shape(&text, &out);
    let cols = fields(&text);
    assert_eq!(cols.len(), 12);
    assert_eq!(
        (cols[0], cols[4], cols[5], cols[11]),
        ("error-at", "OutsideDomain", "-", "0>algebraic-evaluation#0")
    );

    // 2. An error while evaluating the `point` operand itself carries only the entry frame at index 1.
    let bad_pt = Request::new("alg-at", "x", "x + 1").with_operand("point", "1/0");
    let pt_out = execute(&bad_pt, &mut context(Limits::new()));
    let pt_err = error(&pt_out);
    assert_eq!(pt_err.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));
    assert_eq!(pt_err.frames().len(), 1);
    assert_eq!(
        (
            pt_err.frames()[0].name(),
            pt_err.frames()[0].operand_index()
        ),
        ("alg-at", 1)
    );
    let pt_text =
        String::from_utf8(serialize(&pt_out, &mut context(Limits::new())).unwrap()).unwrap();
    assert_eq!(fields(&pt_text)[11], "1");
}

/// Representative inputs for all six real algebraic commands and `root(p, k)`
/// parsing and embedding.
fn real_algebraic_boundary_cases() -> Vec<(&'static str, Request, bool)> {
    vec![
        (
            "alg_sum",
            Request::new("alg", "", "root(x^2 - 2, 1) + root(x^2 - 3, 1)"),
            true,
        ),
        (
            "alg_root_cubic",
            Request::new("alg-root", "x", "x^3 - 3*x + 1").with_operand("index", "1"),
            true,
        ),
        (
            "radical_odd",
            Request::new("radical", "", "-8").with_operand("degree", "3"),
            true,
        ),
        (
            "radical_irr",
            Request::new("radical", "", "root(x^2 - 2, 1)").with_operand("degree", "2"),
            true,
        ),
        (
            "alg_compare",
            Request::new("alg-compare", "", "root(x^2 - 2, 1)")
                .with_operand("right", "root(x^2 - 3, 1)"),
            true,
        ),
        (
            "minpoly_sum",
            Request::new("minpoly", "x", "root(x^2 - 2, 1) + root(x^2 - 3, 1)"),
            true,
        ),
        (
            "alg_at_value",
            Request::new("alg-at", "t", "(t^2 + 1)/(t - 1)")
                .with_operand("point", "root(t^2 - 2, 1)"),
            true,
        ),
        (
            "alg_at_excluded",
            Request::new("alg-at", "x", "0/(x^2 - 2)").with_operand("point", "root(x^2 - 2, 1)"),
            false,
        ),
        (
            "root_literal_simplify",
            Request::new("simplify", "", "root(x^3 - 3*x + 1, 0) + root(x^2 - 2, 1)"),
            true,
        ),
    ]
}

#[test]
fn representative_real_algebraic_inputs_exact_limits_and_one_below() {
    let sentinel = Storage::new(5, 32);

    for (label, req, expect_ok) in real_algebraic_boundary_cases() {
        let mut measure = context(wide());
        let outcome = execute(&req, &mut measure);
        assert_eq!(outcome.result().is_ok(), expect_ok, "{label}");
        let exact_work = measure.work_used();
        assert!(exact_work > 0, "{label} must charge work");
        assert_eq!(measure.retained(), Storage::ZERO, "{label}");

        // Exact `max_work` succeeds with non-zero caller retained sentinel unchanged.
        let mut exact_ctx = context(wide().with_max_work(exact_work));
        let _tok = exact_ctx.reserve(sentinel).unwrap();
        let exact_out = execute(&req, &mut exact_ctx);
        assert_eq!(exact_out.result().is_ok(), expect_ok, "{label} exact work");
        assert_eq!(exact_ctx.retained(), sentinel, "{label} exact retained");

        // One below `max_work` fails with `ResourceLimit(Work)` and preserves retained storage.
        let mut tight_ctx = context(wide().with_max_work(exact_work - 1));
        let _tok = tight_ctx.reserve(sentinel).unwrap();
        let tight_out = execute(&req, &mut tight_ctx);
        assert_limit(error(&tight_out), LimitField::Work);
        assert_eq!(
            tight_ctx.retained(),
            sentinel,
            "{label} tight work retained"
        );

        // Tight storage bounds fail cleanly with `Nodes` / `StorageBytes` and preserve retained storage.
        let mut node_ctx = context(wide().with_max_nodes(sentinel.nodes + 1));
        let _tok = node_ctx.reserve(sentinel).unwrap();
        let node_out = execute(&req, &mut node_ctx);
        assert_limit(error(&node_out), LimitField::Nodes);
        assert_eq!(
            node_ctx.retained(),
            sentinel,
            "{label} tight nodes retained"
        );

        let mut byte_ctx = context(wide().with_max_storage_bytes(sentinel.bytes + 1));
        let _tok = byte_ctx.reserve(sentinel).unwrap();
        let byte_out = execute(&req, &mut byte_ctx);
        assert_limit(error(&byte_out), LimitField::StorageBytes);
        assert_eq!(
            byte_ctx.retained(),
            sentinel,
            "{label} tight bytes retained"
        );

        // Serialization: exact `max_output_bytes` and `max_work` succeed, one below fails with no partial output.
        let mut ser_measure = context(wide());
        let line_bytes = serialize(&outcome, &mut ser_measure).unwrap();
        let ser_len = line_bytes.len() as u64;
        let ser_work = ser_measure.work_used();
        assert_eq!(ser_measure.output_used(), ser_len, "{label} output_used");
        assert_eq!(
            ser_measure.retained(),
            Storage::ZERO,
            "{label} ser retained"
        );

        let mut ser_exact_out = context(wide().with_max_output_bytes(ser_len));
        assert_eq!(serialize(&outcome, &mut ser_exact_out).unwrap(), line_bytes);
        let mut ser_tight_out = context(wide().with_max_output_bytes(ser_len - 1));
        let _tok = ser_tight_out.reserve(sentinel).unwrap();
        let out_err = serialize(&outcome, &mut ser_tight_out).unwrap_err();
        assert_limit(&out_err, LimitField::OutputBytes);
        assert_eq!(ser_tight_out.retained(), sentinel, "{label} ser tight out");

        let mut ser_exact_work = context(wide().with_max_work(ser_work));
        assert_eq!(
            serialize(&outcome, &mut ser_exact_work).unwrap(),
            line_bytes
        );
        let mut ser_tight_work = context(wide().with_max_work(ser_work - 1));
        let _tok = ser_tight_work.reserve(sentinel).unwrap();
        let work_err = serialize(&outcome, &mut ser_tight_work).unwrap_err();
        assert_limit(&work_err, LimitField::Work);
        assert_eq!(
            ser_tight_work.retained(),
            sentinel,
            "{label} ser tight work"
        );
    }
}

#[test]
fn cancellation_at_every_charge_point_of_real_algebraic_inputs() {
    let sentinel = Storage::new(5, 32);

    for (label, req, expect_ok) in real_algebraic_boundary_cases() {
        let count_probe = CountingProbe::never();
        let mut count_ctx = observed(wide(), FakeClock::at(0), &count_probe);
        let _tok = count_ctx.reserve(sentinel).unwrap();
        let outcome = execute(&req, &mut count_ctx);
        assert_eq!(outcome.result().is_ok(), expect_ok, "{label}");
        assert_eq!(count_ctx.retained(), sentinel, "{label}");
        let exec_polls = count_probe.polls();
        assert!(exec_polls > 0, "{label} must poll during execute");

        // Exhaustive cancellation at every charge point `1..=exec_polls`.
        for k in 1..=exec_polls {
            let probe = CountingProbe::after(k - 1);
            let mut ctx = observed(wide(), FakeClock::at(0), &probe);
            let _tok = ctx.reserve(sentinel).unwrap();
            let cancelled = execute(&req, &mut ctx);
            assert_eq!(
                error(&cancelled).kind(),
                ErrorKind::Cancelled,
                "{label}: execute cancel at poll {k}/{exec_polls}"
            );
            assert_eq!(probe.polls(), k, "{label}: execute polls at {k}");
            assert_eq!(ctx.retained(), sentinel, "{label}: retained leaked at {k}");
        }

        // Exhaustive cancellation at every charge point `1..=ser_polls` of `serialize`.
        let ser_probe = CountingProbe::never();
        let mut ser_count_ctx = observed(wide(), FakeClock::at(0), &ser_probe);
        let _tok = ser_count_ctx.reserve(sentinel).unwrap();
        let _ = serialize(&outcome, &mut ser_count_ctx).unwrap();
        assert_eq!(ser_count_ctx.retained(), sentinel, "{label} ser");
        let ser_polls = ser_probe.polls();
        assert!(ser_polls > 0, "{label} must poll during serialize");

        for k in 1..=ser_polls {
            let probe = CountingProbe::after(k - 1);
            let mut ctx = observed(wide(), FakeClock::at(0), &probe);
            let _tok = ctx.reserve(sentinel).unwrap();
            let err = serialize(&outcome, &mut ctx).unwrap_err();
            assert_eq!(
                err.kind(),
                ErrorKind::Cancelled,
                "{label}: serialize cancel at poll {k}/{ser_polls}"
            );
            assert_eq!(probe.polls(), k, "{label}: serialize polls at {k}");
            assert_eq!(ctx.retained(), sentinel, "{label}: ser retained at {k}");
        }
    }
}
#[test]
fn command_entry_positive_and_negative_examples_for_f_subs_subs_and_at() {
    // 1. `subs` positive cases: simultaneous swap, single-pass replacement,
    //    multi-symbol simultaneous replacement, and ignored `variable`.
    let (out, ctx) = run(
        &Request::new("subs", "1invalid_ignored", "x - y")
            .with_operand("binding", "x = y")
            .with_operand("binding", "y = x"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(ctx.open_frames(), 0);
    assert_eq!(line(&out), "value\t0\t0\t0\t-x + y\n");

    let (out, ctx) = run(
        &Request::new("subs", "pi", "x").with_operand("binding", "x = x + 1"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(line(&out), "value\t0\t0\t0\t1 + x\n");

    let (out, ctx) = run(
        &Request::new("subs", "", "x^2 + y*z")
            .with_operand("binding", "x = y + 1")
            .with_operand("binding", "y = x")
            .with_operand("binding", "z = 2"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(line(&out), "value\t0\t0\t0\t2*x + (1 + y)^2\n");

    // 2. `subs` missing required `binding` -> Fault(Syntax) unframed, ends with `binding`.
    let (out, ctx) = run(&Request::new("subs", "x", "x + 1"), Limits::new());
    assert_eq!(ctx.retained(), Storage::ZERO);
    let err = error(&out);
    assert_fault(err, FaultKind::Syntax, None);
    assert!(err.frames().is_empty());
    assert!(
        err.message().ends_with("binding"),
        "expected message ending with `binding`, got {:?}",
        err.message()
    );

    // 3. `subs` strict pole -> Fault(DivisionByZero) at ("subs", 0).
    let (out, ctx) = run(
        &Request::new("subs", "x", "1/x").with_operand("binding", "x = 0"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_fault(error(&out), FaultKind::DivisionByZero, None);
    assert_eq!(frames(error(&out)), [("subs", 0)]);

    // 4. `f-subs` positive cases: 0 bindings preserves value, fact-to-condition
    //    conversion, partial scope retention, formal nodes, and ignored `variable`.
    let (out, ctx) = run(
        &Request::new("f-subs", "pi", "sqrt(x^2)").with_operand("scope", "x: positive"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(
        line(&out),
        "answer\t0\t0\t0\tfunction-value\tsqrt(x^2)\ttrue\tx: positive\n"
    );

    let (out, ctx) = run(
        &Request::new("f-subs", "1ignored", "sqrt(x^2) + log(y)")
            .with_operand("scope", "x: positive, y: nonzero")
            .with_operand("binding", "x = a + 1")
            .with_operand("binding", "y = b"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(
        line(&out),
        "answer\t0\t0\t0\tfunction-value\tlog(b) + sqrt((1 + a)^2)\tand(b != 0, is_nonzero(b), is_positive(1 + a))\t-\n"
    );

    let (out, ctx) = run(
        &Request::new("f-subs", "", "sin(x) + log(y)")
            .with_operand("scope", "x: real, y: positive")
            .with_operand("binding", "x = z"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(
        line(&out),
        "answer\t0\t0\t0\tfunction-value\tlog(y) + sin(z)\tis_real(z)\ty: positive\n"
    );

    let (out, ctx) = run(
        &Request::new(
            "f-subs",
            "",
            "substitute(rootn(x, 3), x = 8) + derivative(rootn(x, 3), x, 2)",
        )
        .with_operand("binding", "x = -8"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(
        line(&out),
        "answer\t0\t0\t0\tfunction-value\tsubstitute(derivative(rootn(x, 3), x, 2), x = -8) + substitute(rootn(x, 3), x = 8)\tand(defined(substitute(derivative(rootn(x, 3), x, 2), x = -8)), defined(substitute(rootn(x, 3), x = 8)))\t-\n"
    );

    // 5. `f-subs` negatives: pole -> OutsideDomain, refuted assumption -> OutsideDomain,
    //    contradictory scope -> ContradictoryAssumptions.
    let (out, ctx) = run(
        &Request::new("f-subs", "", "1/x").with_operand("binding", "x = 0"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_fault(error(&out), FaultKind::OutsideDomain, None);
    assert_eq!(frames(error(&out)), [("f-subs", 0)]);

    let (out, ctx) = run(
        &Request::new("f-subs", "", "sqrt(x^2)")
            .with_operand("scope", "x: positive")
            .with_operand("binding", "x = -3"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_fault(error(&out), FaultKind::OutsideDomain, None);
    assert_eq!(frames(error(&out)), [("f-subs", 0)]);

    let (out, ctx) = run(
        &Request::new("f-subs", "", "x + 1")
            .with_operand("scope", "x: positive, x: negative")
            .with_operand("binding", "x = 2"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(
        error(&out).kind(),
        ErrorKind::Fault(FaultKind::ContradictoryAssumptions)
    );
    assert_eq!(frames(error(&out)), [("f-subs", 1)]);

    // 6. Shared binding parser (`subs`, `f-subs`, and `msubs` regression):
    //    structural / identifier / reserved / empty-RHS / duplicate errors
    //    report `Fault(InvalidBinding)` with operand index and exact span;
    //    non-empty RHS failures preserve their own `ErrorKind` with shifted span.
    let bad_bindings: &[(&str, Span)] = &[
        ("x", Span::new(0, 1).unwrap()),
        ("x == 1", Span::new(2, 4).unwrap()),
        ("x != 1", Span::new(2, 4).unwrap()),
        ("x <= 1", Span::new(2, 4).unwrap()),
        ("x >= 1", Span::new(2, 4).unwrap()),
        ("= 1", Span::new(0, 0).unwrap()),
        ("2x = 1", Span::new(0, 2).unwrap()),
        ("x+1 = 2", Span::new(0, 3).unwrap()),
        ("pi = 1", Span::new(0, 2).unwrap()),
        ("i = 1", Span::new(0, 1).unwrap()),
        ("undefined = 1", Span::new(0, 9).unwrap()),
        ("x =", Span::new(3, 3).unwrap()),
        ("x =   ", Span::new(6, 6).unwrap()),
    ];
    for &(bad, expected_span) in bad_bindings {
        for op in ["subs", "f-subs"] {
            let (out, ctx) = run(
                &Request::new(op, "", "x").with_operand("binding", bad),
                Limits::new(),
            );
            assert_eq!(ctx.retained(), Storage::ZERO);
            assert_fault(error(&out), FaultKind::InvalidBinding, Some(expected_span));
            assert_eq!(frames(error(&out)), [(op, 1)], "op={op} bad={bad:?}");
        }
        let (out, ctx) = run(
            &Request::new("msubs", "", "x")
                .with_operand("variables", "x")
                .with_operand("monomial_order", "lex")
                .with_operand("binding", bad),
            Limits::new(),
        );
        assert_eq!(ctx.retained(), Storage::ZERO);
        assert_fault(error(&out), FaultKind::InvalidBinding, Some(expected_span));
        assert_eq!(frames(error(&out)), [("msubs", 3)], "msubs bad={bad:?}");
    }

    // Duplicate binding name across `subs`, `f-subs`, and `msubs`.
    for op in ["subs", "f-subs"] {
        let (out, ctx) = run(
            &Request::new(op, "", "x")
                .with_operand("binding", "x = 1")
                .with_operand("binding", "  x = 2"),
            Limits::new(),
        );
        assert_eq!(ctx.retained(), Storage::ZERO);
        assert_fault(error(&out), FaultKind::InvalidBinding, Span::new(2, 3));
        assert_eq!(frames(error(&out)), [(op, 2)]);
    }
    let (out, ctx) = run(
        &Request::new("msubs", "", "x")
            .with_operand("variables", "x")
            .with_operand("monomial_order", "lex")
            .with_operand("binding", "x = 1")
            .with_operand("binding", "x = 2"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_fault(error(&out), FaultKind::InvalidBinding, Span::new(0, 1));
    assert_eq!(frames(error(&out)), [("msubs", 4)]);

    // Non-empty RHS errors preserve their own ErrorKind with shifted span.
    let (out, ctx) = run(
        &Request::new("subs", "", "x").with_operand("binding", "x = 1/0"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_fault(error(&out), FaultKind::DivisionByZero, Span::new(4, 7));
    assert_eq!(frames(error(&out)), [("subs", 1)]);

    let (out, ctx) = run(
        &Request::new("subs", "", "x").with_operand("binding", "x = 1+"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(error(&out).kind(), ErrorKind::Fault(FaultKind::Syntax));
    assert!(error(&out).span().is_some_and(|s| s.start() >= 4));
    assert_eq!(frames(error(&out)), [("subs", 1)]);

    let (out, ctx) = run(
        &Request::new("f-subs", "", "x").with_operand("binding", "x = 1/0"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_fault(error(&out), FaultKind::DivisionByZero, Span::new(4, 7));
    assert_eq!(frames(error(&out)), [("f-subs", 1)]);

    let (out, ctx) = run(
        &Request::new("f-subs", "", "x").with_operand("binding", "x = 1+"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(error(&out).kind(), ErrorKind::Fault(FaultKind::Syntax));
    assert!(error(&out).span().is_some_and(|s| s.start() >= 4));
    assert_eq!(frames(error(&out)), [("f-subs", 1)]);

    let (out, ctx) = run(
        &Request::new("msubs", "", "x")
            .with_operand("variables", "x")
            .with_operand("monomial_order", "lex")
            .with_operand("binding", "x = 1/0"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_fault(error(&out), FaultKind::DivisionByZero, Span::new(4, 7));
    assert_eq!(frames(error(&out)), [("msubs", 3)]);

    // 7. `at` positive and negative cases: domain-first evaluation vs strict DivisionByZero.
    let (out, ctx) = run(
        &Request::new("at", "x", "(x^2 - 1)/(x - 1)").with_operand("point", "2"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(line(&out), "value\t0\t0\t0\t3\n");

    let (out, ctx) = run(
        &Request::new("at", "t", "1/t").with_operand("point", "1/2 + 1/3"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(line(&out), "value\t0\t0\t0\t6/5\n");

    // Removed hole & zero-witness poles -> Fault(OutsideDomain) at ("at", 0).
    for (expr, pt) in [
        ("(x^2 - 1)/(x - 1)", "1"),
        ("0*(1/x)", "0"),
        ("(1/x)^0", "0"),
        ("1/x - 1/x", "0"),
    ] {
        let (out, ctx) = run(
            &Request::new("at", "x", expr).with_operand("point", pt),
            Limits::new(),
        );
        assert_eq!(ctx.retained(), Storage::ZERO);
        assert_fault(error(&out), FaultKind::OutsideDomain, None);
        assert_eq!(frames(error(&out)), [("at", 0)], "expr={expr} pt={pt}");
    }

    // Strict division by zero in point -> Fault(DivisionByZero) at ("at", 1), span 0..3.
    let (out, ctx) = run(
        &Request::new("at", "x", "x").with_operand("point", "1/0"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_fault(error(&out), FaultKind::DivisionByZero, Span::new(0, 3));
    assert_eq!(frames(error(&out)), [("at", 1)]);

    // Symbolic point -> Fault(UnknownSymbol) at ("at", 1).
    let (out, ctx) = run(
        &Request::new("at", "x", "1/x").with_operand("point", "x"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_fault(error(&out), FaultKind::UnknownSymbol, None);
    assert_eq!(frames(error(&out)), [("at", 1)]);

    // Closed non-rational point -> Fault(NotPolynomial) at ("at", 1).
    for non_rat in ["pi", "sqrt(2)", "i", "sin(1)"] {
        let (out, ctx) = run(
            &Request::new("at", "x", "1/x").with_operand("point", non_rat),
            Limits::new(),
        );
        assert_eq!(ctx.retained(), Storage::ZERO);
        assert_fault(error(&out), FaultKind::NotPolynomial, None);
        assert_eq!(frames(error(&out)), [("at", 1)], "point={non_rat}");
    }

    // Non-rational input -> Fault(NotPolynomial) at ("at", 0).
    let (out, ctx) = run(
        &Request::new("at", "x", "sin(x)").with_operand("point", "1"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_fault(error(&out), FaultKind::NotPolynomial, None);
    assert_eq!(frames(error(&out)), [("at", 0)]);

    // Missing `point` -> Fault(Syntax) unframed ending with `point`.
    let (out, ctx) = run(&Request::new("at", "x", "x"), Limits::new());
    assert_eq!(ctx.retained(), Storage::ZERO);
    let err = error(&out);
    assert_fault(err, FaultKind::Syntax, None);
    assert!(err.frames().is_empty());
    assert!(err.message().ends_with("point"));

    // Invalid / reserved variable on `at` -> unframed Syntax / Unsupported.
    let (out, ctx) = run(
        &Request::new("at", "1x", "1").with_operand("point", "0"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_fault(error(&out), FaultKind::Syntax, None);
    assert!(error(&out).frames().is_empty());

    let (out, ctx) = run(
        &Request::new("at", "pi", "1").with_operand("point", "0"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_fault(error(&out), FaultKind::Unsupported, None);
    assert!(error(&out).frames().is_empty());
}

#[test]
fn representative_substitution_and_at_inputs_obey_exact_limits_and_cancellation() {
    let cases: [(&str, Request, &str); 7] = [
        (
            "subs-swap",
            Request::new("subs", "x", "x - y")
                .with_operand("binding", "x = y")
                .with_operand("binding", "y = x"),
            "value\t0\t0\t0\t-x + y\n",
        ),
        (
            "subs-multi",
            Request::new("subs", "x", "x^2 + y*z")
                .with_operand("binding", "x = y + 1")
                .with_operand("binding", "y = x")
                .with_operand("binding", "z = 2"),
            "value\t0\t0\t0\t2*x + (1 + y)^2\n",
        ),
        (
            "f-subs-facts",
            Request::new("f-subs", "x", "sqrt(x^2) + log(y)")
                .with_operand("scope", "x: positive, y: nonzero")
                .with_operand("binding", "x = a + 1")
                .with_operand("binding", "y = b"),
            "answer\t0\t0\t0\tfunction-value\tlog(b) + sqrt((1 + a)^2)\tand(b != 0, is_nonzero(b), is_positive(1 + a))\t-\n",
        ),
        (
            "f-subs-partial-scope",
            Request::new("f-subs", "x", "sin(x) + log(y)")
                .with_operand("scope", "x: real, y: positive")
                .with_operand("binding", "x = z"),
            "answer\t0\t0\t0\tfunction-value\tlog(y) + sin(z)\tis_real(z)\ty: positive\n",
        ),
        (
            "f-subs-formal-nodes",
            Request::new(
                "f-subs",
                "x",
                "substitute(rootn(x, 3), x = 8) + derivative(rootn(x, 3), x, 2)",
            )
            .with_operand("binding", "x = -8"),
            "answer\t0\t0\t0\tfunction-value\tsubstitute(derivative(rootn(x, 3), x, 2), x = -8) + substitute(rootn(x, 3), x = 8)\tand(defined(substitute(derivative(rootn(x, 3), x, 2), x = -8)), defined(substitute(rootn(x, 3), x = 8)))\t-\n",
        ),
        (
            "at-cancelled-hole",
            Request::new("at", "x", "(x^2 - 1)/(x - 1)").with_operand("point", "2"),
            "value\t0\t0\t0\t3\n",
        ),
        (
            "at-named-var-expr",
            Request::new("at", "t", "1/t").with_operand("point", "1/2 + 1/3"),
            "value\t0\t0\t0\t6/5\n",
        ),
    ];

    let held = Storage::new(5, 32);
    let find_min_limit = |req: &Request, upper: u64, build: &dyn Fn(u64) -> Limits| -> u64 {
        let mut lo = 0_u64;
        let mut hi = upper;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let mut c = context(build(mid));
            if execute(req, &mut c).result().is_ok() {
                hi = mid;
            } else {
                lo = mid + 1;
            }
        }
        lo
    };

    for (idx, (label, req, expected_line)) in cases.iter().enumerate() {
        let req_snapshot = req.clone();
        let probe = CountingProbe::never();
        let mut base_ctx = observed(Limits::new(), FakeClock::at(0), &probe);
        let outcome = execute(req, &mut base_ctx);
        assert!(
            outcome.result().is_ok(),
            "{label} baseline failed: {:?}",
            outcome.result()
        );
        assert_eq!(base_ctx.retained(), Storage::ZERO);
        assert_eq!(base_ctx.open_frames(), 0);
        let work = base_ctx.work_used();
        let points = probe.polls();
        assert!(work > 0 && points > 0, "{label} expected work & polls > 0");
        let baseline_line = line(&outcome);
        assert_eq!(baseline_line, *expected_line, "{label} baseline line");
        assert_shape(&baseline_line, &outcome);

        let peak_nodes = find_min_limit(req, Limits::new().max_nodes, &|n| {
            Limits::new().with_max_nodes(n)
        });
        let peak_bytes = find_min_limit(req, Limits::new().max_storage_bytes, &|b| {
            Limits::new().with_max_storage_bytes(b)
        });
        let line_len = baseline_line.len() as u64;

        let ser_probe = CountingProbe::never();
        let mut ser_count_ctx = observed(Limits::new(), FakeClock::at(0), &ser_probe);
        let _ = serialize(&outcome, &mut ser_count_ctx).unwrap();
        let ser_points = ser_probe.polls();
        assert!(ser_points > 0, "{label} expected positive serialize polls");

        // Exact `max_work` passes; `work - 1` fails with `ResourceLimit(Work)`.
        let mut ok_work = context(Limits::new().with_max_work(work));
        let guard = ok_work.reserve(held).unwrap();
        let ok_out = execute(req, &mut ok_work);
        assert!(ok_out.result().is_ok(), "{label} exact work failed");
        assert_eq!(line(&ok_out), baseline_line);
        assert_eq!(ok_work.retained(), held);
        assert_eq!(ok_work.open_frames(), 0);
        ok_work.release(guard);

        let mut fail_work = context(Limits::new().with_max_work(work - 1));
        let guard = fail_work.reserve(held).unwrap();
        let fail_out = execute(req, &mut fail_work);
        assert_limit_safe(error(&fail_out), LimitField::Work, idx);
        assert_eq!(fail_work.retained(), held);
        assert_eq!(fail_work.open_frames(), 0);
        assert_eq!(req, &req_snapshot);
        fail_work.release(guard);

        // Exact `max_nodes` passes; `peak_nodes - 1` fails with `ResourceLimit(Nodes)`.
        let mut ok_nodes = context(Limits::new().with_max_nodes(peak_nodes + held.nodes));
        let guard = ok_nodes.reserve(held).unwrap();
        assert!(execute(req, &mut ok_nodes).result().is_ok());
        assert_eq!(ok_nodes.retained(), held);
        ok_nodes.release(guard);

        let mut fail_nodes = context(Limits::new().with_max_nodes(peak_nodes + held.nodes - 1));
        let guard = fail_nodes.reserve(held).unwrap();
        let fail_out = execute(req, &mut fail_nodes);
        assert_limit_safe(error(&fail_out), LimitField::Nodes, 10 + idx);
        assert_eq!(fail_nodes.retained(), held);
        assert_eq!(fail_nodes.open_frames(), 0);
        assert_eq!(req, &req_snapshot);
        fail_nodes.release(guard);

        // Exact `max_storage_bytes` passes; `peak_bytes - 1` fails with `ResourceLimit(StorageBytes)`.
        let mut ok_bytes = context(Limits::new().with_max_storage_bytes(peak_bytes + held.bytes));
        let guard = ok_bytes.reserve(held).unwrap();
        assert!(execute(req, &mut ok_bytes).result().is_ok());
        assert_eq!(ok_bytes.retained(), held);
        ok_bytes.release(guard);

        let mut fail_bytes =
            context(Limits::new().with_max_storage_bytes(peak_bytes + held.bytes - 1));
        let guard = fail_bytes.reserve(held).unwrap();
        let fail_out = execute(req, &mut fail_bytes);
        assert_limit_safe(error(&fail_out), LimitField::StorageBytes, 20 + idx);
        assert_eq!(fail_bytes.retained(), held);
        assert_eq!(fail_bytes.open_frames(), 0);
        assert_eq!(req, &req_snapshot);
        fail_bytes.release(guard);

        // Exact `max_output_bytes` passes; `line_len - 1` fails with `OutputBytes` and no partial line.
        let mut ok_out_ctx = context(Limits::new().with_max_output_bytes(line_len));
        let guard = ok_out_ctx.reserve(held).unwrap();
        let ok_bytes_line = serialize(&outcome, &mut ok_out_ctx).unwrap();
        assert_eq!(ok_bytes_line, baseline_line.as_bytes());
        assert_eq!(ok_out_ctx.output_used(), line_len);
        assert_eq!(ok_out_ctx.retained(), held);
        ok_out_ctx.release(guard);

        let mut fail_out_ctx = context(Limits::new().with_max_output_bytes(line_len - 1));
        let guard = fail_out_ctx.reserve(held).unwrap();
        let err_out = serialize(&outcome, &mut fail_out_ctx).unwrap_err();
        assert_limit_safe(&err_out, LimitField::OutputBytes, 30 + idx);
        assert!(fail_out_ctx.output_used() < line_len);
        assert_eq!(fail_out_ctx.retained(), held);
        fail_out_ctx.release(guard);

        // Exhaustive `1..=points` cancellation during `execute`.
        for k in 1..=points {
            let probe = CountingProbe::after(k - 1);
            let mut cancel_ctx = observed(Limits::new(), FakeClock::at(0), &probe);
            let guard = cancel_ctx.reserve(held).unwrap();
            let cancel_out = execute(req, &mut cancel_ctx);
            assert_eq!(
                error(&cancel_out).kind(),
                ErrorKind::Cancelled,
                "{label} cancel execute poll={k}/{points}"
            );
            assert_eq!(probe.polls(), k);
            assert_eq!(cancel_ctx.retained(), held);
            assert_eq!(cancel_ctx.open_frames(), 0);
            assert_eq!(req, &req_snapshot);
            let ser_err = serialize(&cancel_out, &mut cancel_ctx).unwrap_err();
            assert_eq!(ser_err.kind(), ErrorKind::Cancelled);
            assert_eq!(cancel_ctx.output_used(), 0);
            assert_eq!(cancel_ctx.retained(), held);
            cancel_ctx.release(guard);
        }

        // Exhaustive `1..=ser_points` cancellation during `serialize`.
        for k in 1..=ser_points {
            let probe = CountingProbe::after(k - 1);
            let mut cancel_ctx = observed(Limits::new(), FakeClock::at(0), &probe);
            let guard = cancel_ctx.reserve(held).unwrap();
            let ser_err = serialize(&outcome, &mut cancel_ctx).unwrap_err();
            assert_eq!(
                ser_err.kind(),
                ErrorKind::Cancelled,
                "{label} cancel serialize poll={k}/{ser_points}"
            );
            assert_eq!(probe.polls(), k);
            assert_eq!(cancel_ctx.retained(), held);
            assert_eq!(cancel_ctx.open_frames(), 0);
            cancel_ctx.release(guard);
        }
    }
}

#[test]
fn deep_substitution_and_at_commands_pass_on_a_2_mib_stack() {
    let handle = std::thread::Builder::new()
        .name("deep-subs-at-2mib".to_owned())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let raised = Limits::new()
                .with_max_depth(1_000)
                .with_max_work(10_000_000)
                .with_max_nodes(500_000)
                .with_max_storage_bytes(32 * 1024 * 1024)
                .with_max_output_bytes(1_048_576);

            // 1. 500-layer nested `sin(sin(...(x)...))` via `subs` and `f-subs`.
            let layers = 500_usize;
            let mut deep_sin = String::with_capacity(layers * 5 + 1);
            for _ in 0..layers {
                deep_sin.push_str("sin(");
            }
            deep_sin.push('x');
            for _ in 0..layers {
                deep_sin.push(')');
            }

            let subs_req =
                Request::new("subs", "x", &deep_sin).with_operand("binding", "x = y + 1");
            let mut default_ctx = context(Limits::new());
            let bounded = execute(&subs_req, &mut default_ctx);
            assert_limit(error(&bounded), LimitField::Depth);
            assert_eq!(default_ctx.retained(), Storage::ZERO);

            let mut subs_ctx = context(raised);
            let subs_out = execute(&subs_req, &mut subs_ctx);
            assert!(
                subs_out.result().is_ok(),
                "deep subs failed: {:?}",
                subs_out.result()
            );
            assert_eq!(subs_ctx.retained(), Storage::ZERO);
            let subs_line =
                String::from_utf8(serialize(&subs_out, &mut subs_ctx).unwrap()).unwrap();
            assert_shape(&subs_line, &subs_out);
            assert!(subs_line.contains("1 + y"));

            let fsubs_req = Request::new("f-subs", "x", &deep_sin)
                .with_operand("scope", "x: real")
                .with_operand("binding", "x = y + 1");
            let mut fsubs_ctx = context(raised);
            let fsubs_out = execute(&fsubs_req, &mut fsubs_ctx);
            assert!(
                fsubs_out.result().is_ok(),
                "deep f-subs failed: {:?}",
                fsubs_out.result()
            );
            assert_eq!(fsubs_ctx.retained(), Storage::ZERO);
            let fsubs_line =
                String::from_utf8(serialize(&fsubs_out, &mut fsubs_ctx).unwrap()).unwrap();
            assert_shape(&fsubs_line, &fsubs_out);
            assert_eq!(fields(&fsubs_line)[6], "is_real(1 + y)");

            // 2. 250-layer nested rational expression via `at` at `x = 2`.
            let rat_layers = 250_usize;
            let mut deep_rat = String::with_capacity(rat_layers * 8 + 16);
            for _ in 0..rat_layers {
                deep_rat.push_str("(x + (");
            }
            deep_rat.push_str("1/(x - 1)");
            for _ in 0..rat_layers {
                deep_rat.push_str("))");
            }
            let at_req = Request::new("at", "x", &deep_rat).with_operand("point", "2");
            let mut default_at = context(Limits::new());
            let bounded_at = execute(&at_req, &mut default_at);
            assert_limit(error(&bounded_at), LimitField::Depth);
            assert_eq!(default_at.retained(), Storage::ZERO);

            let mut at_ctx = context(raised);
            let at_out = execute(&at_req, &mut at_ctx);
            assert!(
                at_out.result().is_ok(),
                "deep at failed: {:?}",
                at_out.result()
            );
            assert_eq!(at_ctx.retained(), Storage::ZERO);
            let at_line = String::from_utf8(serialize(&at_out, &mut at_ctx).unwrap()).unwrap();
            assert_eq!(at_line, "value\t0\t0\t0\t501\n");
        })
        .expect("spawn 2 MiB stack thread");

    handle
        .join()
        .expect("deep subs/f-subs/at 2 MiB stack thread panicked");
}

// ---------------------------------------------------------------------------
// Complex algebraic numbers: 11 commands, 3 value kinds, and resource bounds

#[test]
fn all_11_complex_commands_have_positive_and_negative_cases() {
    // 1. `complex`: positive (Gaussian division, ignores `variable`) & negative (div by zero, unknown symbol).
    let (out, ctx) = run(
        &Request::new("complex", "1invalid_ignored", "(1 + 2*i)/(3 - 4*i)"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    let Settled::Value(Answer::ComplexAlgebraic(val)) = out.result().as_ref().unwrap() else {
        panic!("expected Answer::ComplexAlgebraic");
    };
    let mut check_ctx = context(wide());
    let expected = evaluate_complex_term(
        &parse("-1/5 + 2/5*i", &mut check_ctx).unwrap(),
        &mut check_ctx,
    )
    .unwrap();
    assert_eq!(
        val.equals(&expected, &mut check_ctx).unwrap(),
        Evidence::Proved
    );
    assert_eq!(
        line(&out),
        "answer\t0\t0\t0\tcomplex-algebraic\tcroot(1/5 + 2/5*x + x^2, 1)\t-\t-\n"
    );

    let (bad_div, ctx) = run(&Request::new("complex", "", "i/0"), Limits::new());
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(
        error(&bad_div).kind(),
        ErrorKind::Fault(FaultKind::DivisionByZero)
    );
    assert_eq!(frames(error(&bad_div)), [("complex", 0)]);

    let (bad_sym, ctx) = run(&Request::new("complex", "", "x + i"), Limits::new());
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(
        error(&bad_sym).kind(),
        ErrorKind::Fault(FaultKind::UnknownSymbol)
    );

    // 2. `complex-roots`: positive (multiplicities & cubic) & negative (zero polynomial, bad variable).
    let (out, ctx) = run(
        &Request::new("complex-roots", "x", "(x^2 + 1)^2"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(
        line(&out),
        "answer\t0\t0\t0\tcomplex-roots\tcroot(1 + x^2, 0); multiplicity: 2; croot(1 + x^2, 1); multiplicity: 2\t-\t-\n"
    );

    let (empty_out, ctx) = run(&Request::new("complex-roots", "x", "5"), Limits::new());
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(
        line(&empty_out),
        "answer\t0\t0\t0\tcomplex-roots\t[]\t-\t-\n"
    );

    let (zero_out, ctx) = run(&Request::new("complex-roots", "x", "0"), Limits::new());
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(
        error(&zero_out).kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );
    assert_eq!(frames(error(&zero_out)), [("complex-roots", 0)]);

    let (bad_var, _) = run(
        &Request::new("complex-roots", "pi", "x^2 + 1"),
        Limits::new(),
    );
    assert_eq!(
        error(&bad_var).kind(),
        ErrorKind::Fault(FaultKind::Unsupported)
    );
    assert!(error(&bad_var).frames().is_empty());

    // 3. `complex-root`: positive (named variable & cubic) & negative (out-of-range, negative, non-int, exponent limit).
    let (out, ctx) = run(
        &Request::new("complex-root", "t", "t^3 - 2").with_operand("index", "1"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(
        line(&out),
        "answer\t0\t0\t0\tcomplex-algebraic\tcroot(-2 + x^3, 1)\t-\t-\n"
    );

    for (idx_text, expected_kind, expected_idx) in [
        ("2", ErrorKind::Fault(FaultKind::OutsideDomain), 0_u64),
        ("-1", ErrorKind::Fault(FaultKind::OutsideDomain), 1_u64),
        ("1/2", ErrorKind::Fault(FaultKind::OutsideDomain), 1_u64),
        ("i", ErrorKind::Fault(FaultKind::OutsideDomain), 1_u64),
    ] {
        let (bad, ctx) = run(
            &Request::new("complex-root", "x", "x^2 + 1").with_operand("index", idx_text),
            Limits::new(),
        );
        assert_eq!(ctx.retained(), Storage::ZERO);
        assert_eq!(error(&bad).kind(), expected_kind, "index={idx_text}");
        assert_eq!(frames(error(&bad)), [("complex-root", expected_idx)]);
    }
    let (big_idx, _) = run(
        &Request::new("complex-root", "x", "x^2 + 1").with_operand("index", "5000"),
        Limits::new(),
    );
    assert_limit(error(&big_idx), LimitField::Exponent);
    assert_eq!(frames(error(&big_idx)), [("complex-root", 1)]);

    // 4. `conjugate`: positive (cubic & Gaussian, ignores variable) & negative (extra role, non-algebraic).
    let (out, ctx) = run(
        &Request::new("conjugate", "pi", "croot(-2 + x^3, 1)"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(
        line(&out),
        "answer\t0\t0\t0\tcomplex-algebraic\tcroot(-2 + x^3, 0)\t-\t-\n"
    );
    let (bad_conj, _) = run(&Request::new("conjugate", "", "pi"), Limits::new());
    assert_eq!(
        error(&bad_conj).kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );

    // 5. `norm2`: positive (Gaussian & cubic) & negative (extra role, symbolic input).
    let (out, ctx) = run(&Request::new("norm2", "1ignored", "3 + 4*i"), Limits::new());
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(line(&out), "answer\t0\t0\t0\treal-algebraic\t25\t-\t-\n");

    let (cubic_n2, ctx) = run(
        &Request::new("norm2", "", "croot(-2 + x^3, 1)"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(
        line(&cubic_n2),
        "answer\t0\t0\t0\treal-algebraic\troot(-4 + x^3, 0)\t-\t-\n"
    );

    let (bad_n2, _) = run(
        &Request::new("norm2", "", "1").with_operand("right", "2"),
        Limits::new(),
    );
    assert_eq!(
        error(&bad_n2).kind(),
        ErrorKind::Fault(FaultKind::Unsupported)
    );

    // 6. `principal-root`: positive (`-8` deg 3 -> `1 + i*sqrt(3)`, `-1` deg 2 -> `i`) & negative (deg 0, -2, non-int, > max_exponent).
    let (out, ctx) = run(
        &Request::new("principal-root", "pi", "-8").with_operand("degree", "3"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(
        line(&out),
        "answer\t0\t0\t0\tcomplex-algebraic\tcroot(4 - 2*x + x^2, 1)\t-\t-\n"
    );

    for bad_deg in ["0", "-2", "3/2", "x"] {
        let (bad, ctx) = run(
            &Request::new("principal-root", "", "1").with_operand("degree", bad_deg),
            Limits::new(),
        );
        assert_eq!(ctx.retained(), Storage::ZERO);
        assert_eq!(
            error(&bad).kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain),
            "degree={bad_deg}"
        );
        assert_eq!(frames(error(&bad)), [("principal-root", 1)]);
    }
    let (big_deg, _) = run(
        &Request::new("principal-root", "", "1").with_operand("degree", "5000"),
        Limits::new(),
    );
    assert_limit(error(&big_deg), LimitField::Exponent);
    assert_eq!(frames(error(&big_deg)), [("principal-root", 1)]);

    // 7. `complex-minpoly`: positive (Gaussian integer in named variable `t`) & negative (invalid variable, transcendental).
    let (out, ctx) = run(
        &Request::new("complex-minpoly", "t", "1 + i"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(line(&out), "value\t0\t0\t0\t2 - 2*t + t^2\n");

    let (bad_mp, _) = run(
        &Request::new("complex-minpoly", "1x", "1 + i"),
        Limits::new(),
    );
    assert_eq!(error(&bad_mp).kind(), ErrorKind::Fault(FaultKind::Syntax));
    assert!(error(&bad_mp).frames().is_empty());

    // 8. `complex-at`: positive (named variable) & negative (excluded hole, missing point).
    let (out, ctx) = run(
        &Request::new("complex-at", "t", "t^2 + 1").with_operand("point", "i"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(line(&out), "answer\t0\t0\t0\tcomplex-algebraic\t0\t-\t-\n");

    let (missing_pt, _) = run(&Request::new("complex-at", "x", "x + 1"), Limits::new());
    assert_eq!(
        error(&missing_pt).kind(),
        ErrorKind::Fault(FaultKind::Syntax)
    );
    assert!(error(&missing_pt).message().ends_with("point"));

    // 9. `complex-equal`: positive (true/false with `Answer::Query` + `Truth`/`Evidence`,
    //    including default-limits integration check for `rootn(3+4*i, 2)` vs `2 + i`) & negative.
    let (eq_true, ctx) = run(
        &Request::new("complex-equal", "pi", "rootn(3 + 4*i, 2)").with_operand("right", "2 + i"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    let Settled::Value(Answer::Query(q)) = eq_true.result().as_ref().unwrap() else {
        panic!("expected Answer::Query for complex-equal");
    };
    assert_eq!(q.truth(), Truth::True);
    assert_eq!(q.evidence(), Evidence::Proved);
    assert!(q.condition().is_none());
    assert!(q.scope().is_empty());
    assert_eq!(
        line(&eq_true),
        "answer\t0\t0\t0\tquery\ttrue; evidence: proved\t-\t-\n"
    );

    let (eq_false, ctx) = run(
        &Request::new("complex-equal", "", "i").with_operand("right", "-i"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    let Settled::Value(Answer::Query(qf)) = eq_false.result().as_ref().unwrap() else {
        panic!("expected Answer::Query for complex-equal");
    };
    assert_eq!(qf.truth(), Truth::False);
    assert_eq!(qf.evidence(), Evidence::Refuted);
    assert_eq!(
        line(&eq_false),
        "answer\t0\t0\t0\tquery\tfalse; evidence: refuted\t-\t-\n"
    );

    let (bad_eq, _) = run(
        &Request::new("complex-equal", "", "i").with_operand("right", "1/0"),
        Limits::new(),
    );
    assert_eq!(
        error(&bad_eq).kind(),
        ErrorKind::Fault(FaultKind::DivisionByZero)
    );
    assert_eq!(frames(error(&bad_eq)), [("complex-equal", 1)]);

    // 10. `complex-real`: positive (Gaussian & cubic) & negative (symbolic).
    let (out, ctx) = run(
        &Request::new("complex-real", "pi", "3 + 4*i"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(line(&out), "answer\t0\t0\t0\treal-algebraic\t3\t-\t-\n");

    let (cubic_re, ctx) = run(
        &Request::new("complex-real", "", "croot(-2 + x^3, 1)"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(
        line(&cubic_re),
        "answer\t0\t0\t0\treal-algebraic\troot(1/4 + x^3, 0)\t-\t-\n"
    );

    let (bad_re, _) = run(&Request::new("complex-real", "", "y"), Limits::new());
    assert_eq!(
        error(&bad_re).kind(),
        ErrorKind::Fault(FaultKind::UnknownSymbol)
    );

    // 11. `complex-imag`: positive (Gaussian & cubic) & negative (transcendental).
    let (out, ctx) = run(
        &Request::new("complex-imag", "pi", "3 + 4*i"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(line(&out), "answer\t0\t0\t0\treal-algebraic\t4\t-\t-\n");

    let (cubic_im, ctx) = run(
        &Request::new("complex-imag", "", "croot(-2 + x^3, 1)"),
        Limits::new(),
    );
    assert_eq!(ctx.retained(), Storage::ZERO);
    assert_eq!(
        line(&cubic_im),
        "answer\t0\t0\t0\treal-algebraic\troot(-27/16 + x^6, 1)\t-\t-\n"
    );

    let (bad_im, _) = run(&Request::new("complex-imag", "", "sin(1)"), Limits::new());
    assert_eq!(
        error(&bad_im).kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );
}

/// Display-grammar parser for the `complex-roots` value kind (`"[]"` or
/// `; `-separated `<complex-text>; multiplicity: <N>`).
fn parse_complex_roots_display(text: &str, context: &mut Context) -> Vec<(ComplexAlgebraic, u64)> {
    if text == "[]" {
        return Vec::new();
    }
    let parts: Vec<&str> = text.split("; ").collect();
    assert_eq!(
        parts.len() % 2,
        0,
        "complex-roots display must alternate `<complex>; multiplicity: <N>`: {text:?}"
    );
    let mut out = Vec::with_capacity(parts.len() / 2);
    for [expr_text, mult_text] in parts.as_chunks::<2>().0 {
        let term = parse(expr_text, context).unwrap();
        let val = evaluate_complex_term(&term, context).unwrap();
        let mult_str = mult_text
            .strip_prefix("multiplicity: ")
            .unwrap_or_else(|| panic!("missing multiplicity prefix in {mult_text:?}"));
        let mult: u64 = mult_str.parse().unwrap();
        assert!(mult >= 1);
        out.push((val, mult));
    }
    out
}

#[test]
fn complex_value_kinds_display_determinism_output_bounds_and_roundtrip() {
    let mut wide_ctx = context(wide());

    // 1. `complex-algebraic`: deterministic across runs & construction orders,
    //    exact output-byte charging, tight `max_output_bytes`, and input-grammar roundtrip.
    let req_a = Request::new("complex-root", "t", "t^3 - 2").with_operand("index", "1");
    let req_b = Request::new("complex-root", "x", "(x - 7)*(x^3 - 2)").with_operand("index", "1");
    let req_c = Request::new("complex", "", "croot(x^3 - 2, 1)");
    let out_a = execute(&req_a, &mut context(Limits::new()));
    let out_b = execute(&req_b, &mut context(Limits::new()));
    let out_c = execute(&req_c, &mut context(Limits::new()));

    let mut c1 = context(Limits::new());
    let b1 = serialize(&out_a, &mut c1).unwrap();
    let mut c2 = context(Limits::new());
    let b2 = serialize(&out_b, &mut c2).unwrap();
    let mut c3 = context(Limits::new());
    let b3 = serialize(&out_c, &mut c3).unwrap();
    assert_eq!(
        b1,
        b"answer\t0\t0\t0\tcomplex-algebraic\tcroot(-2 + x^3, 1)\t-\t-\n"
    );
    assert_eq!(b1, b2);
    assert_eq!(b1, b3);
    assert_eq!(c1.output_used(), b1.len() as u64);

    let len = b1.len() as u64;
    let mut exact = context(Limits::new().with_max_output_bytes(len));
    assert_eq!(serialize(&out_a, &mut exact).unwrap(), b1);
    assert_eq!(exact.output_used(), len);
    let mut tight = context(Limits::new().with_max_output_bytes(len - 1));
    assert_limit(
        &serialize(&out_a, &mut tight).unwrap_err(),
        LimitField::OutputBytes,
    );
    assert_eq!(tight.retained(), Storage::ZERO);

    for req in [
        Request::new("complex", "", "3/7"),
        Request::new("complex", "", "1 + 2*i"),
        Request::new("complex-root", "x", "x^3 - 2").with_operand("index", "0"),
        Request::new("complex-root", "x", "x^3 - 2").with_operand("index", "1"),
        Request::new("complex-root", "x", "x^3 - 2").with_operand("index", "2"),
        Request::new("principal-root", "", "-8").with_operand("degree", "3"),
    ] {
        let out = execute(&req, &mut wide_ctx);
        let Settled::Value(Answer::ComplexAlgebraic(val)) = out.result().as_ref().unwrap() else {
            panic!("expected Answer::ComplexAlgebraic for {req:?}");
        };
        let displayed = val.format_display(&mut wide_ctx).unwrap();
        let reparsed = parse(&displayed, &mut wide_ctx).unwrap();
        let re_eval = evaluate_complex_term(&reparsed, &mut wide_ctx).unwrap();
        assert_eq!(
            val.equals(&re_eval, &mut wide_ctx).unwrap(),
            Evidence::Proved,
            "complex-algebraic roundtrip failed for {displayed}"
        );
    }

    // 2. `complex-roots`: deterministic, exact output-byte bounds, empty `"[]"` and multi-root
    //    display-grammar roundtrip.
    for poly in ["5", "(x^2 + 1)^2", "x^3 - 2"] {
        let out_1 = execute(
            &Request::new("complex-roots", "x", poly),
            &mut context(Limits::new()),
        );
        let out_2 = execute(
            &Request::new("complex-roots", "x", poly),
            &mut context(Limits::new()),
        );
        let mut r1 = context(Limits::new());
        let rb1 = serialize(&out_1, &mut r1).unwrap();
        let mut r2 = context(Limits::new());
        let rb2 = serialize(&out_2, &mut r2).unwrap();
        assert_eq!(rb1, rb2);
        assert_eq!(r1.output_used(), rb1.len() as u64);

        let rlen = rb1.len() as u64;
        let mut rexact = context(Limits::new().with_max_output_bytes(rlen));
        assert_eq!(serialize(&out_1, &mut rexact).unwrap(), rb1);
        let mut rtight = context(Limits::new().with_max_output_bytes(rlen - 1));
        assert_limit(
            &serialize(&out_1, &mut rtight).unwrap_err(),
            LimitField::OutputBytes,
        );
        assert_eq!(rtight.retained(), Storage::ZERO);

        let Settled::Value(Answer::ComplexRoots(roots)) = out_1.result().as_ref().unwrap() else {
            panic!("expected Answer::ComplexRoots");
        };
        let displayed = roots.format_display(&mut wide_ctx).unwrap();
        let parsed_entries = parse_complex_roots_display(&displayed, &mut wide_ctx);
        assert_eq!(parsed_entries.len(), roots.roots().len());
        for (found, (exp_val, exp_mult)) in roots.roots().iter().zip(&parsed_entries) {
            assert_eq!(found.multiplicity(), *exp_mult);
            assert_eq!(
                found.value().equals(exp_val, &mut wide_ctx).unwrap(),
                Evidence::Proved
            );
        }
    }

    // 3. `complex-algebraic-constant` (`TermKind::Constant` in `Answer::Term`): deterministic
    //    across reducible/irreducible paths, exact output bounds, and input-grammar roundtrip.
    let term_a = execute(
        &Request::new("simplify", "", "croot(x^3 - 2, 1)"),
        &mut context(Limits::new()),
    );
    let term_b = execute(
        &Request::new("simplify", "", "croot((t - 5)*(t^3 - 2), 1)"),
        &mut context(Limits::new()),
    );
    assert_eq!(value(&term_a).kind(), TermKind::Constant);
    assert!(value(&term_a).as_complex_algebraic().is_some());

    let mut tc1 = context(Limits::new());
    let tb1 = serialize(&term_a, &mut tc1).unwrap();
    let mut tc2 = context(Limits::new());
    let tb2 = serialize(&term_b, &mut tc2).unwrap();
    assert_eq!(tb1, b"value\t0\t0\t0\tcroot(-2 + x^3, 1)\n");
    assert_eq!(tb1, tb2);
    assert_eq!(tc1.output_used(), tb1.len() as u64);

    let tlen = tb1.len() as u64;
    let mut texact = context(Limits::new().with_max_output_bytes(tlen));
    assert_eq!(serialize(&term_a, &mut texact).unwrap(), tb1);
    let mut ttight = context(Limits::new().with_max_output_bytes(tlen - 1));
    assert_limit(
        &serialize(&term_a, &mut ttight).unwrap_err(),
        LimitField::OutputBytes,
    );
    assert_eq!(ttight.retained(), Storage::ZERO);

    for src in [
        "croot(x^3 - 2, 0)",
        "croot(x^3 - 2, 1)",
        "croot(x^4 + 1, 1)",
        "2*croot(x^3 - 2, 1) + 1",
    ] {
        let orig = parse(src, &mut wide_ctx).unwrap();
        let displayed = orig.display(&mut wide_ctx).unwrap();
        let reparsed = parse(&displayed, &mut wide_ctx).unwrap();
        assert!(
            orig.equals(&reparsed, &mut wide_ctx).unwrap(),
            "complex-algebraic-constant roundtrip failed: {src} -> {displayed}"
        );
    }
}

#[test]
fn complex_at_uses_entry_frame_only_and_rejects_excluded_domain_points() {
    // Excluded removable holes and poles report `OutsideDomain` with ONLY the entry frame
    // `("complex-at", 0)` (no nested category frame), serializing as an `error` line.
    for (func, pt) in [
        ("0/(x^2 + 1)", "i"),
        ("(x^2 + 1)/(x^2 + 1)", "i"),
        ("1/(x^2 + 1)", "i"),
        ("0/(x^3 - 2)", "croot(x^3 - 2, 1)"),
    ] {
        let req = Request::new("complex-at", "x", func).with_operand("point", pt);
        let out = execute(&req, &mut context(Limits::new()));
        let err = error(&out);
        assert_eq!(
            err.kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain),
            "func={func} pt={pt}"
        );
        assert_eq!(
            err.frames().len(),
            1,
            "complex-at must attach entry frame only, got {:?}",
            err.frames()
        );
        assert_eq!(frames(err), [("complex-at", 0)]);
        let text =
            String::from_utf8(serialize(&out, &mut context(Limits::new())).unwrap()).unwrap();
        assert_shape(&text, &out);
        assert_eq!(fields(&text)[0], "error");
    }

    // Strict division by zero in `point` reports `DivisionByZero` at entry frame `("complex-at", 1)`.
    let bad_pt = Request::new("complex-at", "x", "x + 1").with_operand("point", "1/0");
    let out = execute(&bad_pt, &mut context(Limits::new()));
    let err = error(&out);
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));
    assert_eq!(err.frames().len(), 1);
    assert_eq!(frames(err), [("complex-at", 1)]);
    let text = String::from_utf8(serialize(&out, &mut context(Limits::new())).unwrap()).unwrap();
    assert_shape(&text, &out);
    assert_eq!(fields(&text)[0], "error-at");
    assert_eq!(fields(&text)[11], "1");
}

/// Representative boundary inputs covering all 11 complex algebraic commands
/// plus `croot(p, k)` parsing (`eval`).
fn complex_boundary_cases() -> Vec<(&'static str, Request)> {
    vec![
        (
            "complex_gaussian_div",
            Request::new("complex", "", "(1 + 2*i)/(3 - 4*i)"),
        ),
        (
            "complex_roots_cubic",
            Request::new("complex-roots", "x", "x^3 - 2"),
        ),
        (
            "complex_root_cubic",
            Request::new("complex-root", "x", "x^3 - 2").with_operand("index", "1"),
        ),
        (
            "conjugate_cubic",
            Request::new("conjugate", "", "croot(-2 + x^3, 1)"),
        ),
        ("norm2_gaussian", Request::new("norm2", "", "3 + 4*i")),
        (
            "principal_root_neg8_deg3",
            Request::new("principal-root", "", "-8").with_operand("degree", "3"),
        ),
        (
            "complex_minpoly_gauss",
            Request::new("complex-minpoly", "x", "1 + i"),
        ),
        (
            "complex_at_named_var",
            Request::new("complex-at", "t", "t^2 + 1").with_operand("point", "i"),
        ),
        (
            "complex_equal_sqrt_3_plus_4i",
            Request::new("complex-equal", "", "rootn(3 + 4*i, 2)").with_operand("right", "2 + i"),
        ),
        (
            "complex_real_cubic",
            Request::new("complex-real", "", "croot(-2 + x^3, 1)"),
        ),
        (
            "complex_imag_cubic",
            Request::new("complex-imag", "", "croot(-2 + x^3, 1)"),
        ),
        (
            "eval_croot_sum",
            Request::new("eval", "x", "croot(-2 + x^3, 1) + 1"),
        ),
    ]
}

fn find_min_command_limit<F>(mut try_limit: F) -> u64
where
    F: FnMut(u64) -> bool,
{
    let mut hi = 1_u64;
    while !try_limit(hi) {
        hi = hi.checked_mul(2).expect("limit search overflowed");
    }
    let mut lo = hi / 2;
    while lo + 1 < hi {
        let mid = lo + (hi - lo) / 2;
        if try_limit(mid) {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    hi
}

#[test]
fn complex_rb_exact_limits_and_one_below_resource_limit() {
    let sentinel = Storage::new(5, 32);

    for (label, req) in complex_boundary_cases() {
        let mut measure = context(wide());
        let outcome = execute(&req, &mut measure);
        assert!(
            outcome.result().is_ok(),
            "{label} failed: {:?}",
            outcome.result()
        );
        let exact_work = measure.work_used();
        assert!(exact_work > 0, "{label} must charge work");
        assert_eq!(measure.retained(), Storage::ZERO, "{label}");

        // Exact `max_work` passes; `exact_work - 1` fails with `ResourceLimit(Work)`.
        let mut exact_ctx = context(wide().with_max_work(exact_work));
        let _tok = exact_ctx.reserve(sentinel).unwrap();
        let exact_out = execute(&req, &mut exact_ctx);
        assert!(exact_out.result().is_ok(), "{label} exact work");
        assert_eq!(
            exact_ctx.retained(),
            sentinel,
            "{label} exact work retained"
        );

        let mut tight_ctx = context(wide().with_max_work(exact_work - 1));
        let _tok = tight_ctx.reserve(sentinel).unwrap();
        let tight_out = execute(&req, &mut tight_ctx);
        assert_limit(error(&tight_out), LimitField::Work);
        assert_eq!(
            tight_ctx.retained(),
            sentinel,
            "{label} tight work retained"
        );

        // Exact `max_nodes` passes; one below fails with `ResourceLimit(Nodes)`.
        let min_nodes = find_min_command_limit(|limit| {
            let mut c = context(wide().with_max_nodes(sentinel.nodes + limit));
            let _t = c.reserve(sentinel).unwrap();
            let out = execute(&req, &mut c);
            assert_eq!(c.retained(), sentinel);
            out.result().is_ok()
        });
        let mut exact_nodes = context(wide().with_max_nodes(sentinel.nodes + min_nodes));
        let _tok = exact_nodes.reserve(sentinel).unwrap();
        assert!(
            execute(&req, &mut exact_nodes).result().is_ok(),
            "{label} exact nodes"
        );
        assert_eq!(exact_nodes.retained(), sentinel);

        let mut tight_nodes = context(wide().with_max_nodes(sentinel.nodes + min_nodes - 1));
        let _tok = tight_nodes.reserve(sentinel).unwrap();
        assert_limit(error(&execute(&req, &mut tight_nodes)), LimitField::Nodes);
        assert_eq!(
            tight_nodes.retained(),
            sentinel,
            "{label} tight nodes retained"
        );

        // Exact `max_storage_bytes` passes; one below fails with `ResourceLimit(StorageBytes)`.
        let min_bytes = find_min_command_limit(|limit| {
            let mut c = context(wide().with_max_storage_bytes(sentinel.bytes + limit));
            let _t = c.reserve(sentinel).unwrap();
            let out = execute(&req, &mut c);
            assert_eq!(c.retained(), sentinel);
            out.result().is_ok()
        });
        let mut exact_bytes = context(wide().with_max_storage_bytes(sentinel.bytes + min_bytes));
        let _tok = exact_bytes.reserve(sentinel).unwrap();
        assert!(
            execute(&req, &mut exact_bytes).result().is_ok(),
            "{label} exact bytes"
        );
        assert_eq!(exact_bytes.retained(), sentinel);

        let mut tight_bytes =
            context(wide().with_max_storage_bytes(sentinel.bytes + min_bytes - 1));
        let _tok = tight_bytes.reserve(sentinel).unwrap();
        assert_limit(
            error(&execute(&req, &mut tight_bytes)),
            LimitField::StorageBytes,
        );
        assert_eq!(
            tight_bytes.retained(),
            sentinel,
            "{label} tight bytes retained"
        );

        // Serialization: exact `max_output_bytes` and `max_work` pass; one below fails with no partial output.
        let mut ser_measure = context(wide());
        let line_bytes = serialize(&outcome, &mut ser_measure).unwrap();
        let ser_len = line_bytes.len() as u64;
        let ser_work = ser_measure.work_used();
        assert_eq!(ser_measure.output_used(), ser_len, "{label} output_used");
        assert_eq!(
            ser_measure.retained(),
            Storage::ZERO,
            "{label} ser retained"
        );

        let mut ser_exact_out = context(wide().with_max_output_bytes(ser_len));
        assert_eq!(serialize(&outcome, &mut ser_exact_out).unwrap(), line_bytes);
        let mut ser_tight_out = context(wide().with_max_output_bytes(ser_len - 1));
        let _tok = ser_tight_out.reserve(sentinel).unwrap();
        assert_limit(
            &serialize(&outcome, &mut ser_tight_out).unwrap_err(),
            LimitField::OutputBytes,
        );
        assert_eq!(ser_tight_out.retained(), sentinel, "{label} ser tight out");

        let mut ser_exact_work = context(wide().with_max_work(ser_work));
        assert_eq!(
            serialize(&outcome, &mut ser_exact_work).unwrap(),
            line_bytes
        );
        let mut ser_tight_work = context(wide().with_max_work(ser_work - 1));
        let _tok = ser_tight_work.reserve(sentinel).unwrap();
        assert_limit(
            &serialize(&outcome, &mut ser_tight_work).unwrap_err(),
            LimitField::Work,
        );
        assert_eq!(
            ser_tight_work.retained(),
            sentinel,
            "{label} ser tight work"
        );
    }
}

#[test]
fn complex_rb_cancel_at_every_charge_point_and_rollback() {
    let sentinel = Storage::new(5, 32);

    // Exhaustive `1..=exec_polls` cancellation for every command on representative
    // fast inputs, plus all 12 representative complex boundary inputs (exhaustive
    // when `exec_polls <= 400`, dense head/strided-interior/tail for heavy cubic
    // resultant projections) and exhaustive `1..=ser_polls` cancellation on every case.
    let mut cases: Vec<(&'static str, Request)> = vec![
        (
            "exhaustive_complex_roots_quad",
            Request::new("complex-roots", "x", "x^2 + 1"),
        ),
        (
            "exhaustive_complex_root_quad",
            Request::new("complex-root", "x", "x^2 + 1").with_operand("index", "1"),
        ),
        (
            "exhaustive_complex_real_gauss",
            Request::new("complex-real", "", "3 + 4*i"),
        ),
        (
            "exhaustive_complex_imag_gauss",
            Request::new("complex-imag", "", "3 + 4*i"),
        ),
    ];
    cases.extend(complex_boundary_cases());

    for (label, req) in cases {
        let count_probe = CountingProbe::never();
        let mut count_ctx = observed(wide(), FakeClock::at(0), &count_probe);
        let _tok = count_ctx.reserve(sentinel).unwrap();
        let outcome = execute(&req, &mut count_ctx);
        assert!(outcome.result().is_ok(), "{label}");
        assert_eq!(count_ctx.retained(), sentinel, "{label}");
        let exec_polls = count_probe.polls();
        assert!(exec_polls > 0, "{label} must poll during execute");

        let exec_points: Vec<u64> = if exec_polls <= 400 {
            (1..=exec_polls).collect()
        } else {
            let mut pts: Vec<u64> = (1..=64).collect();
            let interior_start = 65_u64;
            let interior_end = exec_polls - 64;
            if interior_end > interior_start {
                let span = interior_end - interior_start;
                for s in 0..64_u64 {
                    pts.push(interior_start + (span * s) / 64);
                }
            }
            pts.extend((exec_polls - 63)..=exec_polls);
            pts.sort_unstable();
            pts.dedup();
            pts
        };

        for k in exec_points {
            let probe = CountingProbe::after(k - 1);
            let mut ctx = observed(wide(), FakeClock::at(0), &probe);
            let _tok = ctx.reserve(sentinel).unwrap();
            let cancelled = execute(&req, &mut ctx);
            assert_eq!(
                error(&cancelled).kind(),
                ErrorKind::Cancelled,
                "{label}: execute cancel at poll {k}/{exec_polls}"
            );
            assert_eq!(probe.polls(), k, "{label}: execute polls at {k}");
            assert_eq!(ctx.retained(), sentinel, "{label}: retained leaked at {k}");
        }

        let ser_probe = CountingProbe::never();
        let mut ser_count_ctx = observed(wide(), FakeClock::at(0), &ser_probe);
        let _tok = ser_count_ctx.reserve(sentinel).unwrap();
        let _ = serialize(&outcome, &mut ser_count_ctx).unwrap();
        assert_eq!(ser_count_ctx.retained(), sentinel, "{label} ser");
        let ser_polls = ser_probe.polls();
        assert!(ser_polls > 0, "{label} must poll during serialize");

        for k in 1..=ser_polls {
            let probe = CountingProbe::after(k - 1);
            let mut ctx = observed(wide(), FakeClock::at(0), &probe);
            let _tok = ctx.reserve(sentinel).unwrap();
            let err = serialize(&outcome, &mut ctx).unwrap_err();
            assert_eq!(
                err.kind(),
                ErrorKind::Cancelled,
                "{label}: serialize cancel at poll {k}/{ser_polls}"
            );
            assert_eq!(probe.polls(), k, "{label}: serialize polls at {k}");
            assert_eq!(ctx.retained(), sentinel, "{label}: ser retained at {k}");
        }
    }
}

#[test]
fn complex_rb_deep_nesting_passes_on_2_mib_stack() {
    let handle = std::thread::Builder::new()
        .name("complex-deep-2mib-stack".to_owned())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let layers = 260_usize;
            let mut deep = String::with_capacity(layers * 6 + 32);
            for _ in 0..layers {
                deep.push_str("(i + ");
            }
            deep.push_str("croot(x^3 - 2, 1)");
            for _ in 0..layers {
                deep.push(')');
            }

            // Default `max_depth = 128` rejects cleanly without overflowing the 2 MiB stack.
            let eval_req = Request::new("eval", "x", &deep);
            let mut default_ctx = context(Limits::new());
            let bounded = execute(&eval_req, &mut default_ctx);
            assert_limit(error(&bounded), LimitField::Depth);
            assert_eq!(default_ctx.retained(), Storage::ZERO);

            // Raised `max_depth` succeeds across `eval`, `complex`, and `principal-root`.
            let raised = Limits::new()
                .with_max_depth(1024)
                .with_max_nodes(32_768)
                .with_max_storage_bytes(4 * 1024 * 1024)
                .with_max_work(500_000);

            let mut eval_ctx = context(raised);
            let eval_out = execute(&eval_req, &mut eval_ctx);
            assert!(
                eval_out.result().is_ok(),
                "deep eval failed: {:?}",
                eval_out.result()
            );
            assert_eq!(eval_ctx.retained(), Storage::ZERO);
            assert_eq!(eval_ctx.open_frames(), 0);
            let eval_line =
                String::from_utf8(serialize(&eval_out, &mut eval_ctx).unwrap()).unwrap();
            assert_eq!(eval_line, "value\t0\t0\t0\t260*i + croot(-2 + x^3, 1)\n");

            // Deep nested Gaussian expression (depth > 260) evaluating to `3 + 4*i`
            // through `complex` and `principal-root` (degree 2 -> `2 + i`).
            let mut deep_gauss = String::with_capacity(layers * 12 + 16);
            for k in 0..layers {
                if k % 2 == 0 {
                    deep_gauss.push_str("(1 + ");
                } else {
                    deep_gauss.push_str("(-1 + ");
                }
            }
            deep_gauss.push_str("3 + 4*i");
            for _ in 0..layers {
                deep_gauss.push(')');
            }
            let c_req = Request::new("complex", "", &deep_gauss);
            let mut c_ctx = context(raised);
            let c_out = execute(&c_req, &mut c_ctx);
            assert!(
                c_out.result().is_ok(),
                "deep complex failed: {:?}",
                c_out.result()
            );
            assert_eq!(c_ctx.retained(), Storage::ZERO);
            let _ = serialize(&c_out, &mut c_ctx).unwrap();

            let p_req = Request::new("principal-root", "", &deep_gauss).with_operand("degree", "2");
            let mut p_ctx = context(raised);
            let p_out = execute(&p_req, &mut p_ctx);
            assert!(
                p_out.result().is_ok(),
                "deep principal-root failed: {:?}",
                p_out.result()
            );
            assert_eq!(p_ctx.retained(), Storage::ZERO);
            let p_line = String::from_utf8(serialize(&p_out, &mut p_ctx).unwrap()).unwrap();
            assert_eq!(
                p_line,
                "answer\t0\t0\t0\tcomplex-algebraic\tcroot(5 - 4*x + x^2, 1)\t-\t-\n"
            );
        })
        .expect("spawn 2 MiB stack thread");

    handle
        .join()
        .expect("complex deep 2 MiB stack thread panicked");
}

// ---------------------------------------------------------------------------
// Real sets and univariate rational inequalities (11 commands)

/// Parses the single-line ASCII display grammar of `RealRelation`:
/// `completeness=<complete|partial|unsolved>; solutions=<set>; domain=<set>[; residual=<cond>]`.
fn parse_real_relation_display(
    text: &str,
    ctx: &mut Context,
) -> (Completeness, RealSet, RealSet, Option<Term>) {
    let parts: Vec<&str> = text.split("; ").collect();
    assert!(
        parts.len() == 3 || parts.len() == 4,
        "unexpected relation display parts: {parts:?}"
    );
    let comp_str = parts[0]
        .strip_prefix("completeness=")
        .expect("missing completeness= prefix");
    let completeness = match comp_str {
        "complete" => Completeness::Complete,
        "partial" => Completeness::PartialWithResidual,
        "unsolved" => Completeness::Unsolved,
        other => panic!("unexpected completeness token {other:?}"),
    };
    let sol_str = parts[1]
        .strip_prefix("solutions=")
        .expect("missing solutions= prefix");
    let dom_str = parts[2]
        .strip_prefix("domain=")
        .expect("missing domain= prefix");
    let solutions = parse_real_set(sol_str, ctx).expect("solutions set must parse");
    let domain = parse_real_set(dom_str, ctx).expect("domain set must parse");
    let residual = match (completeness, parts.get(3)) {
        (Completeness::Complete, None) => None,
        (Completeness::PartialWithResidual | Completeness::Unsolved, Some(part)) => {
            let cond_str = part
                .strip_prefix("residual=")
                .expect("missing residual= prefix");
            Some(parse_condition(cond_str, ctx).expect("residual condition must parse"))
        }
        other => panic!("mismatched completeness and residual parts: {other:?}"),
    };
    (completeness, solutions, domain, residual)
}

fn assert_fault_kind(error: &Error, fault: FaultKind) {
    assert_eq!(
        error.kind(),
        ErrorKind::Fault(fault),
        "unexpected error: {error:?}"
    );
}

#[test]
fn all_eleven_real_set_commands_positive_and_negative_cases() {
    let mut ctx = context(Limits::new());

    // 1. ineq
    let out = execute(&Request::new("ineq", "x", "1/x > 0"), &mut ctx);
    assert_eq!(
        String::from_utf8(serialize(&out, &mut ctx).unwrap()).unwrap(),
        "answer\t0\t0\t0\trelation\tcompleteness=complete; solutions=Ioi(0); domain=union(Iio(0), Ioi(0))\t-\t-\n"
    );
    assert_fault_kind(
        error(&execute(&Request::new("ineq", "x", "1/0 > 0"), &mut ctx)),
        FaultKind::DivisionByZero,
    );
    assert_fault_kind(
        error(&execute(&Request::new("ineq", "x", "x < y"), &mut ctx)),
        FaultKind::UnknownSymbol,
    );
    assert_fault_kind(
        error(&execute(&Request::new("ineq", "pi", "x > 0"), &mut ctx)),
        FaultKind::Unsupported,
    );
    assert_fault_kind(
        error(&execute(
            &Request::new("ineq", "x", "x > 0").with_operand("extra", "1"),
            &mut ctx,
        )),
        FaultKind::Unsupported,
    );

    // 2. interval (ignores variable; rejects reversed endpoints and disconnected unions)
    let out = execute(
        &Request::new("interval", "", "Ico(0, root(x^2 - 2, 1))"),
        &mut ctx,
    );
    assert_eq!(
        String::from_utf8(serialize(&out, &mut ctx).unwrap()).unwrap(),
        "answer\t0\t0\t0\treal-set\tIco(0, root(-2 + x^2, 1))\t-\t-\n"
    );
    let out_reals = execute(&Request::new("interval", "1bad", "reals()"), &mut ctx);
    assert_eq!(
        String::from_utf8(serialize(&out_reals, &mut ctx).unwrap()).unwrap(),
        "answer\t0\t0\t0\treal-set\treals()\t-\t-\n"
    );
    assert_fault_kind(
        error(&execute(
            &Request::new("interval", "", "Icc(2, 1)"),
            &mut ctx,
        )),
        FaultKind::InvalidInterval,
    );
    assert_fault_kind(
        error(&execute(
            &Request::new("interval", "", "union(Icc(0, 1), Icc(2, 3))"),
            &mut ctx,
        )),
        FaultKind::InvalidInterval,
    );

    // 3. set
    let out = execute(
        &Request::new("set", "", "union(Icc(-1, 1), Ioo(1, 2))"),
        &mut ctx,
    );
    assert_eq!(
        String::from_utf8(serialize(&out, &mut ctx).unwrap()).unwrap(),
        "answer\t0\t0\t0\treal-set\tIco(-1, 2)\t-\t-\n"
    );
    assert_fault_kind(
        error(&execute(&Request::new("set", "", "[0, 1)"), &mut ctx)),
        FaultKind::Syntax,
    );
    assert_fault_kind(
        error(&execute(&Request::new("set", "", "Icc(x, 1)"), &mut ctx)),
        FaultKind::UnknownSymbol,
    );

    // 4. set-union
    let out = execute(
        &Request::new("set-union", "", "Icc(-1, 1)").with_operand("right", "Ioo(1, 2)"),
        &mut ctx,
    );
    assert_eq!(
        String::from_utf8(serialize(&out, &mut ctx).unwrap()).unwrap(),
        "answer\t0\t0\t0\treal-set\tIco(-1, 2)\t-\t-\n"
    );
    assert_fault_kind(
        error(&execute(
            &Request::new("set-union", "", "Icc(-1, 1)"),
            &mut ctx,
        )),
        FaultKind::Syntax,
    );
    assert_fault_kind(
        error(&execute(
            &Request::new("set-union", "", "Icc(-1, 1)").with_operand("right", "Icc(2, 1)"),
            &mut ctx,
        )),
        FaultKind::InvalidInterval,
    );

    // 5. set-intersect
    let out = execute(
        &Request::new("set-intersect", "", "Icc(-1, 1)").with_operand("right", "Ico(1, 2)"),
        &mut ctx,
    );
    assert_eq!(
        String::from_utf8(serialize(&out, &mut ctx).unwrap()).unwrap(),
        "answer\t0\t0\t0\treal-set\tIcc(1, 1)\t-\t-\n"
    );
    assert_fault_kind(
        error(&execute(
            &Request::new("set-intersect", "", "Icc(-1, 1)"),
            &mut ctx,
        )),
        FaultKind::Syntax,
    );

    // 6. set-difference
    let out = execute(
        &Request::new("set-difference", "", "Icc(-1, 1)").with_operand("right", "Icc(0, 0)"),
        &mut ctx,
    );
    assert_eq!(
        String::from_utf8(serialize(&out, &mut ctx).unwrap()).unwrap(),
        "answer\t0\t0\t0\treal-set\tunion(Ico(-1, 0), Ioc(0, 1))\t-\t-\n"
    );
    assert_fault_kind(
        error(&execute(
            &Request::new("set-difference", "", "Icc(-1, 1)").with_operand("other", "Icc(0, 0)"),
            &mut ctx,
        )),
        FaultKind::Unsupported,
    );

    // 7. set-complement
    let out = execute(&Request::new("set-complement", "", "Icc(0, 0)"), &mut ctx);
    assert_eq!(
        String::from_utf8(serialize(&out, &mut ctx).unwrap()).unwrap(),
        "answer\t0\t0\t0\treal-set\tunion(Iio(0), Ioi(0))\t-\t-\n"
    );
    assert_fault_kind(
        error(&execute(&Request::new("set-complement", "", ""), &mut ctx)),
        FaultKind::Syntax,
    );

    // 8. contains
    let out_true = execute(
        &Request::new("contains", "", "Icc(0, root(x^2 - 2, 1))")
            .with_operand("point", "rootn(2, 2)"),
        &mut ctx,
    );
    assert_eq!(
        String::from_utf8(serialize(&out_true, &mut ctx).unwrap()).unwrap(),
        "answer\t0\t0\t0\tquery\ttrue; evidence: proved\t-\t-\n"
    );
    let out_false = execute(
        &Request::new("contains", "", "Ico(0, root(x^2 - 2, 1))")
            .with_operand("point", "rootn(2, 2)"),
        &mut ctx,
    );
    assert_eq!(
        String::from_utf8(serialize(&out_false, &mut ctx).unwrap()).unwrap(),
        "answer\t0\t0\t0\tquery\tfalse; evidence: refuted\t-\t-\n"
    );
    assert_fault_kind(
        error(&execute(
            &Request::new("contains", "", "Icc(0, 1)"),
            &mut ctx,
        )),
        FaultKind::Syntax,
    );
    assert_fault_kind(
        error(&execute(
            &Request::new("contains", "", "Icc(0, 1)").with_operand("point", "x"),
            &mut ctx,
        )),
        FaultKind::UnknownSymbol,
    );

    // 9. rel-and
    let out = execute(
        &Request::new("rel-and", "x", "1/x > 0").with_operand("right", "x <= 2"),
        &mut ctx,
    );
    assert_eq!(
        String::from_utf8(serialize(&out, &mut ctx).unwrap()).unwrap(),
        "answer\t0\t0\t0\trelation\tcompleteness=complete; solutions=Ioc(0, 2); domain=union(Iio(0), Ioi(0))\t-\t-\n"
    );
    assert_fault_kind(
        error(&execute(&Request::new("rel-and", "x", "1/x > 0"), &mut ctx)),
        FaultKind::Syntax,
    );

    // 10. rel-or
    let out = execute(
        &Request::new("rel-or", "t", "t^2 < 1").with_operand("right", "t >= 1"),
        &mut ctx,
    );
    assert_eq!(
        String::from_utf8(serialize(&out, &mut ctx).unwrap()).unwrap(),
        "answer\t0\t0\t0\trelation\tcompleteness=complete; solutions=Ioi(-1); domain=reals()\t-\t-\n"
    );
    assert_fault_kind(
        error(&execute(
            &Request::new("rel-or", "x", "x > 0").with_operand("right", "x < y"),
            &mut ctx,
        )),
        FaultKind::UnknownSymbol,
    );

    // 11. rel-not
    let out = execute(&Request::new("rel-not", "x", "1/x > 0"), &mut ctx);
    assert_eq!(
        String::from_utf8(serialize(&out, &mut ctx).unwrap()).unwrap(),
        "answer\t0\t0\t0\trelation\tcompleteness=complete; solutions=Iio(0); domain=union(Iio(0), Ioi(0))\t-\t-\n"
    );
    assert_fault_kind(
        error(&execute(&Request::new("rel-not", "1x", "x > 0"), &mut ctx)),
        FaultKind::Syntax,
    );
}

#[test]
fn real_set_and_relation_value_kinds_display_and_roundtrip() {
    // 1. Determinism across two independent runs and across construction orders.
    let order_a = execute(
        &Request::new("set", "", "union(Icc(2, 3), Ico(-1, 0), Icc(0, 1))"),
        &mut context(Limits::new()),
    );
    let order_b = execute(
        &Request::new("set", "", "union(Icc(0, 1), Ico(-1, 0), Icc(2, 3))"),
        &mut context(Limits::new()),
    );
    let mut c1 = context(Limits::new());
    let mut c2 = context(Limits::new());
    let line_a = serialize(&order_a, &mut c1).unwrap();
    let line_b = serialize(&order_b, &mut c2).unwrap();
    assert_eq!(line_a, line_b);
    assert_eq!(c1.output_used(), line_a.len() as u64);

    // Output byte limit: exact passes, one below fails with OutputBytes and no partial output.
    let exact_bytes = line_a.len() as u64;
    let mut exact_ctx = context(Limits::new().with_max_output_bytes(exact_bytes));
    assert_eq!(serialize(&order_a, &mut exact_ctx).unwrap(), line_a);
    let mut tight_ctx = context(Limits::new().with_max_output_bytes(exact_bytes - 1));
    assert_limit(
        &serialize(&order_a, &mut tight_ctx).unwrap_err(),
        LimitField::OutputBytes,
    );

    // Roundtrip `real-set` through `set_input` (`parse_real_set`).
    let line_text = String::from_utf8(line_a).unwrap();
    let cols: Vec<&str> = line_text.trim_end_matches('\n').split('\t').collect();
    assert_eq!(
        (cols[0], cols[4], cols[6], cols[7]),
        ("answer", "real-set", "-", "-")
    );
    let mut rt_ctx = context(Limits::new());
    let parsed_set = parse_real_set(cols[5], &mut rt_ctx).unwrap();
    let Ok(Settled::Value(Answer::RealSet(actual_set))) = order_a.result() else {
        panic!("expected Answer::RealSet");
    };
    assert!(actual_set.equals(&parsed_set, &mut rt_ctx).unwrap());

    // 2. `relation` determinism, output bounds, and display-grammar roundtrip across
    //    complete, partial, and unsolved states.
    let rel_a = execute(
        &Request::new("rel-and", "x", "1/x > 0").with_operand("right", "x <= 2"),
        &mut context(Limits::new()),
    );
    let rel_b = execute(
        &Request::new("rel-and", "x", "x <= 2").with_operand("right", "1/x > 0"),
        &mut context(Limits::new()),
    );
    let rel_line_a = serialize(&rel_a, &mut context(Limits::new())).unwrap();
    let rel_line_b = serialize(&rel_b, &mut context(Limits::new())).unwrap();
    assert_eq!(rel_line_a, rel_line_b);

    for (label, req) in [
        ("complete", Request::new("ineq", "x", "1/x > 0")),
        (
            "partial",
            Request::new("ineq", "x", "and(x > 0, sin(x) > 0)"),
        ),
        ("unsolved", Request::new("ineq", "x", "sin(x) > 0")),
    ] {
        let out = execute(&req, &mut context(Limits::new()));
        let mut ser_ctx = context(Limits::new());
        let bytes = serialize(&out, &mut ser_ctx).unwrap();
        assert_eq!(ser_ctx.output_used(), bytes.len() as u64, "{label}");

        let exact = bytes.len() as u64;
        let mut tight = context(Limits::new().with_max_output_bytes(exact - 1));
        assert_limit(
            &serialize(&out, &mut tight).unwrap_err(),
            LimitField::OutputBytes,
        );

        let text = String::from_utf8(bytes).unwrap();
        let cols: Vec<&str> = text.trim_end_matches('\n').split('\t').collect();
        assert_eq!(
            (cols[0], cols[4], cols[6], cols[7]),
            ("answer", "relation", "-", "-"),
            "{label}"
        );
        let mut parse_ctx = context(Limits::new());
        let (comp, sol, dom, res) = parse_real_relation_display(cols[5], &mut parse_ctx);
        let Ok(Settled::Value(Answer::RealRelation(actual))) = out.result() else {
            panic!("{label}: expected Answer::RealRelation");
        };
        assert_eq!(actual.completeness(), comp, "{label}");
        assert!(
            actual.solutions().equals(&sol, &mut parse_ctx).unwrap(),
            "{label}"
        );
        assert!(
            actual.domain().equals(&dom, &mut parse_ctx).unwrap(),
            "{label}"
        );
        match (actual.residual(), &res) {
            (None, None) => {}
            (Some(a), Some(b)) => assert!(a.equals(b, &mut parse_ctx).unwrap(), "{label}"),
            other => panic!("{label}: residual mismatch {other:?}"),
        }
    }
}

#[test]
fn rel_and_ineq_nested_frame_location() {
    let mut ctx = context(Limits::new());

    // Left relation fails in `ineq`: frames `[("rel-and", 0), ("ineq", 0)]`, LOCATION `0>ineq#0`.
    let left_out = execute(
        &Request::new("rel-and", "x", "1/0 > 0").with_operand("right", "x > 0"),
        &mut ctx,
    );
    let left_err = error(&left_out);
    assert_fault(left_err, FaultKind::DivisionByZero, Span::new(0, 3));
    assert_eq!(frames(left_err), [("rel-and", 0), ("ineq", 0)]);
    assert!(left_err.frames().len() - 1 <= nested_frames());
    let left_line = String::from_utf8(serialize(&left_out, &mut ctx).unwrap()).unwrap();
    let left_cols: Vec<&str> = left_line.trim_end_matches('\n').split('\t').collect();
    assert_eq!(
        (left_cols[0], left_cols[4], left_cols[11]),
        ("error-at", "DivisionByZero", "0>ineq#0")
    );

    // Right relation fails in `ineq`: frames `[("rel-and", 1), ("ineq", 0)]`, LOCATION `1>ineq#0`.
    let right_out = execute(
        &Request::new("rel-and", "x", "x > 0").with_operand("right", "x < y"),
        &mut ctx,
    );
    let right_err = error(&right_out);
    assert_fault(right_err, FaultKind::UnknownSymbol, None);
    assert_eq!(frames(right_err), [("rel-and", 1), ("ineq", 0)]);
    assert!(right_err.frames().len() - 1 <= nested_frames());
    let right_line = String::from_utf8(serialize(&right_out, &mut ctx).unwrap()).unwrap();
    let right_cols: Vec<&str> = right_line.trim_end_matches('\n').split('\t').collect();
    assert_eq!(
        (right_cols[0], right_cols[4], right_cols[11]),
        ("error-at", "UnknownSymbol", "1>ineq#0")
    );

    // `rel-or` right failure and `rel-not` left failure carry the same nested `ineq` frame.
    let or_out = execute(
        &Request::new("rel-or", "x", "x > 0").with_operand("right", "x < y"),
        &mut ctx,
    );
    assert_eq!(frames(error(&or_out)), [("rel-or", 1), ("ineq", 0)]);
    let or_line = String::from_utf8(serialize(&or_out, &mut ctx).unwrap()).unwrap();
    assert_eq!(
        or_line.trim_end_matches('\n').split('\t').nth(11),
        Some("1>ineq#0")
    );

    let not_out = execute(&Request::new("rel-not", "x", "1/0 > 0"), &mut ctx);
    assert_eq!(frames(error(&not_out)), [("rel-not", 0), ("ineq", 0)]);
    let not_line = String::from_utf8(serialize(&not_out, &mut ctx).unwrap()).unwrap();
    assert_eq!(
        not_line.trim_end_matches('\n').split('\t').nth(11),
        Some("0>ineq#0")
    );
}

#[test]
fn contains_membership_nested_frame_location() {
    let req = Request::new("contains", "", "Icc(0, root(x^2 - 2, 1))")
        .with_operand("point", "root(x^2 - 2, 1)");
    let mut base_ctx = context(Limits::new());
    let base_out = execute(&req, &mut base_ctx);
    assert!(base_out.result().is_ok());
    let total_work = base_ctx.work_used();
    assert!(total_work > 2);

    // At `total_work - 1`, parsing both operands has completed and the final
    // membership comparison inside `RealSet::contains` hits `ResourceLimit(Work)`
    // with the nested `membership` cause frame.
    let mut tight_ctx = context(Limits::new().with_max_work(total_work - 1));
    let tight_out = execute(&req, &mut tight_ctx);
    let err = error(&tight_out);
    assert_limit(err, LimitField::Work);
    assert_eq!(frames(err), [("contains", 0), ("membership", 0)]);
    assert!(err.frames().len() - 1 <= nested_frames());

    let mut fb_ctx = context(Limits::new());
    let fb_line = String::from_utf8(serialize(&tight_out, &mut fb_ctx).unwrap()).unwrap();
    let cols: Vec<&str> = fb_line.trim_end_matches('\n').split('\t').collect();
    assert_eq!(
        (cols[0], cols[4], cols[11]),
        ("error-at", "ResourceLimit", "0>membership#0")
    );
}

#[test]
fn real_sets_commands_representative_inputs_exact_limits_and_cancellation() {
    struct RepCase {
        label: &'static str,
        request: Request,
        expected_line: &'static str,
    }

    let cases = [
        RepCase {
            label: "rep-ineq",
            request: Request::new("ineq", "x", "1/x > 0"),
            expected_line: "answer\t0\t0\t0\trelation\tcompleteness=complete; solutions=Ioi(0); domain=union(Iio(0), Ioi(0))\t-\t-\n",
        },
        RepCase {
            label: "rep-interval",
            request: Request::new("interval", "", "Ico(0, root(x^2 - 2, 1))"),
            expected_line: "answer\t0\t0\t0\treal-set\tIco(0, root(-2 + x^2, 1))\t-\t-\n",
        },
        RepCase {
            label: "rep-set",
            request: Request::new("set", "", "union(Icc(-1, 1), Ioo(1, 2))"),
            expected_line: "answer\t0\t0\t0\treal-set\tIco(-1, 2)\t-\t-\n",
        },
        RepCase {
            label: "rep-set-union",
            request: Request::new("set-union", "", "Icc(-1, 1)").with_operand("right", "Ioo(1, 2)"),
            expected_line: "answer\t0\t0\t0\treal-set\tIco(-1, 2)\t-\t-\n",
        },
        RepCase {
            label: "rep-set-intersect",
            request: Request::new("set-intersect", "", "Icc(-1, 1)")
                .with_operand("right", "Ico(1, 2)"),
            expected_line: "answer\t0\t0\t0\treal-set\tIcc(1, 1)\t-\t-\n",
        },
        RepCase {
            label: "rep-set-difference",
            request: Request::new("set-difference", "", "Icc(-1, 1)")
                .with_operand("right", "Icc(0, 0)"),
            expected_line: "answer\t0\t0\t0\treal-set\tunion(Ico(-1, 0), Ioc(0, 1))\t-\t-\n",
        },
        RepCase {
            label: "rep-set-complement",
            request: Request::new("set-complement", "", "Icc(0, 0)"),
            expected_line: "answer\t0\t0\t0\treal-set\tunion(Iio(0), Ioi(0))\t-\t-\n",
        },
        RepCase {
            label: "rep-contains",
            request: Request::new("contains", "", "Icc(0, root(x^2 - 2, 1))")
                .with_operand("point", "rootn(2, 2)"),
            expected_line: "answer\t0\t0\t0\tquery\ttrue; evidence: proved\t-\t-\n",
        },
        RepCase {
            label: "rep-rel-and",
            request: Request::new("rel-and", "x", "1/x > 0").with_operand("right", "x <= 2"),
            expected_line: "answer\t0\t0\t0\trelation\tcompleteness=complete; solutions=Ioc(0, 2); domain=union(Iio(0), Ioi(0))\t-\t-\n",
        },
        RepCase {
            label: "rep-rel-or",
            request: Request::new("rel-or", "t", "t^2 < 1").with_operand("right", "t >= 1"),
            expected_line: "answer\t0\t0\t0\trelation\tcompleteness=complete; solutions=Ioi(-1); domain=reals()\t-\t-\n",
        },
        RepCase {
            label: "rep-rel-not",
            request: Request::new("rel-not", "x", "1/x > 0"),
            expected_line: "answer\t0\t0\t0\trelation\tcompleteness=complete; solutions=Iio(0); domain=union(Iio(0), Ioi(0))\t-\t-\n",
        },
    ];

    let sentinel = Storage::new(7, 42);
    let roomy = Limits::new()
        .with_max_work(500_000)
        .with_max_nodes(32_768)
        .with_max_storage_bytes(4 * 1024 * 1024)
        .with_max_output_bytes(65_536);

    for case in &cases {
        // Measure baseline work, peak nodes, peak storage bytes, and output bytes.
        let mut base = context(roomy);
        let _tok = base.reserve(sentinel).unwrap();
        let outcome = execute(&case.request, &mut base);
        assert!(
            outcome.result().is_ok(),
            "{}: baseline failed: {:?}",
            case.label,
            outcome.result()
        );
        assert_eq!(
            base.retained(),
            sentinel,
            "{}: retained after execute",
            case.label
        );
        let exec_work = base.work_used();
        let line = serialize(&outcome, &mut base).unwrap();
        assert_eq!(
            String::from_utf8(line.clone()).unwrap(),
            case.expected_line,
            "{}",
            case.label
        );
        assert_eq!(
            base.retained(),
            sentinel,
            "{}: retained after serialize",
            case.label
        );
        let total_work = base.work_used();
        let out_bytes = line.len() as u64;

        // Exact and one-below `max_work` on `execute`.
        assert!(exec_work > 0, "{}: exec_work", case.label);
        let mut w_ok = context(roomy.with_max_work(exec_work));
        let _tok = w_ok.reserve(sentinel).unwrap();
        assert!(
            execute(&case.request, &mut w_ok).result().is_ok(),
            "{}: exact work",
            case.label
        );
        assert_eq!(w_ok.retained(), sentinel);
        let mut w_fail = context(roomy.with_max_work(exec_work - 1));
        let _tok = w_fail.reserve(sentinel).unwrap();
        let w_out = execute(&case.request, &mut w_fail);
        assert_limit(error(&w_out), LimitField::Work);
        assert_eq!(w_fail.retained(), sentinel);

        // Exact and one-below `max_output_bytes` on `serialize`.
        let mut o_ok = context(roomy.with_max_output_bytes(out_bytes));
        let _tok = o_ok.reserve(sentinel).unwrap();
        assert_eq!(serialize(&outcome, &mut o_ok).unwrap(), line);
        assert_eq!(o_ok.retained(), sentinel);
        let mut o_fail = context(roomy.with_max_output_bytes(out_bytes - 1));
        let _tok = o_fail.reserve(sentinel).unwrap();
        assert_limit(
            &serialize(&outcome, &mut o_fail).unwrap_err(),
            LimitField::OutputBytes,
        );
        assert_eq!(o_fail.retained(), sentinel);

        // Exact and one-below `max_nodes` via binary search.
        let mut lo_n = sentinel.nodes;
        let mut hi_n = 32_768_u64;
        while lo_n < hi_n {
            let mid = lo_n + (hi_n - lo_n) / 2;
            let mut c = context(roomy.with_max_nodes(mid));
            let _tok = c.reserve(sentinel).unwrap();
            if execute(&case.request, &mut c).result().is_ok() {
                hi_n = mid;
            } else {
                lo_n = mid + 1;
            }
        }
        assert!(lo_n > sentinel.nodes, "{}: exact nodes", case.label);
        let mut n_fail = context(roomy.with_max_nodes(lo_n - 1));
        let _tok = n_fail.reserve(sentinel).unwrap();
        assert_limit(
            error(&execute(&case.request, &mut n_fail)),
            LimitField::Nodes,
        );
        assert_eq!(n_fail.retained(), sentinel);

        // Exact and one-below `max_storage_bytes` via binary search.
        let mut lo_s = sentinel.bytes;
        let mut hi_s = 4 * 1024 * 1024_u64;
        while lo_s < hi_s {
            let mid = lo_s + (hi_s - lo_s) / 2;
            let mut c = context(roomy.with_max_storage_bytes(mid));
            let _tok = c.reserve(sentinel).unwrap();
            if execute(&case.request, &mut c).result().is_ok() {
                hi_s = mid;
            } else {
                lo_s = mid + 1;
            }
        }
        assert!(lo_s > sentinel.bytes, "{}: exact storage", case.label);
        let mut s_fail = context(roomy.with_max_storage_bytes(lo_s - 1));
        let _tok = s_fail.reserve(sentinel).unwrap();
        assert_limit(
            error(&execute(&case.request, &mut s_fail)),
            LimitField::StorageBytes,
        );
        assert_eq!(s_fail.retained(), sentinel);

        // Exhaustive 1..=K cancellation rollback on `execute` and `serialize`.
        let exec_probe = CountingProbe::never();
        let mut exec_count_ctx = observed(roomy, FakeClock::at(0), &exec_probe);
        let _tok = exec_count_ctx.reserve(sentinel).unwrap();
        let c_out = execute(&case.request, &mut exec_count_ctx);
        assert!(c_out.result().is_ok());
        let exec_checks = exec_probe.polls();
        assert!(exec_checks > 0 && total_work > exec_work);

        for k in 1..=exec_checks {
            let probe = CountingProbe::after(k - 1);
            let mut c = observed(roomy, FakeClock::at(0), &probe);
            let _tok = c.reserve(sentinel).unwrap();
            let out = execute(&case.request, &mut c);
            assert_eq!(
                error(&out).kind(),
                ErrorKind::Cancelled,
                "{}: execute cancel at {k}/{exec_checks}",
                case.label
            );
            assert_eq!(probe.polls(), k, "{}: execute polls at {k}", case.label);
            assert_eq!(
                c.retained(),
                sentinel,
                "{}: exec retained at {k}",
                case.label
            );
        }

        let ser_probe = CountingProbe::never();
        let mut ser_count_ctx = observed(roomy, FakeClock::at(0), &ser_probe);
        let _tok = ser_count_ctx.reserve(sentinel).unwrap();
        let _ = serialize(&outcome, &mut ser_count_ctx).unwrap();
        let ser_checks = ser_probe.polls();
        assert!(ser_checks > 0);
        for k in 1..=ser_checks {
            let probe = CountingProbe::after(k - 1);
            let mut c = observed(roomy, FakeClock::at(0), &probe);
            let _tok = c.reserve(sentinel).unwrap();
            let err = serialize(&outcome, &mut c).unwrap_err();
            assert_eq!(
                err.kind(),
                ErrorKind::Cancelled,
                "{}: serialize cancel at {k}/{ser_checks}",
                case.label
            );
            assert_eq!(probe.polls(), k, "{}: serialize polls at {k}", case.label);
            assert_eq!(
                c.retained(),
                sentinel,
                "{}: ser retained at {k}",
                case.label
            );
        }
    }

    // Representative `parse_real_set` multi-interval input (exact limits + 1..=K cancel).
    let parse_src = "union(Iio(-1), Icc(0, root(x^2 - 2, 1)), Ioi(2))";
    let mut base = context(roomy);
    let _tok = base.reserve(sentinel).unwrap();
    let parsed = parse_real_set(parse_src, &mut base).unwrap();
    assert_eq!(parsed.intervals().len(), 3);
    let parse_work = base.work_used();
    let displayed = parsed.format_display(&mut base).unwrap();
    assert_eq!(
        displayed,
        "union(Iio(-1), Icc(0, root(-2 + x^2, 1)), Ioi(2))"
    );
    assert_eq!(base.retained(), sentinel);

    let mut pw_fail = context(roomy.with_max_work(parse_work - 1));
    let _tok = pw_fail.reserve(sentinel).unwrap();
    assert_limit(
        &parse_real_set(parse_src, &mut pw_fail).unwrap_err(),
        LimitField::Work,
    );
    assert_eq!(pw_fail.retained(), sentinel);

    let mut po_fail = context(roomy.with_max_output_bytes(displayed.len() as u64 - 1));
    let _tok = po_fail.reserve(sentinel).unwrap();
    assert_limit(
        &parsed.format_display(&mut po_fail).unwrap_err(),
        LimitField::OutputBytes,
    );
    assert_eq!(po_fail.retained(), sentinel);

    let probe = CountingProbe::never();
    let mut count_ctx = observed(roomy, FakeClock::at(0), &probe);
    let _tok = count_ctx.reserve(sentinel).unwrap();
    let _ = parse_real_set(parse_src, &mut count_ctx).unwrap();
    let parse_checks = probe.polls();
    for k in 1..=parse_checks {
        let p = CountingProbe::after(k - 1);
        let mut c = observed(roomy, FakeClock::at(0), &p);
        let _tok = c.reserve(sentinel).unwrap();
        assert_eq!(
            parse_real_set(parse_src, &mut c).unwrap_err().kind(),
            ErrorKind::Cancelled,
            "parse_real_set cancel at {k}/{parse_checks}"
        );
        assert_eq!(p.polls(), k);
        assert_eq!(c.retained(), sentinel);
    }
}

#[test]
fn number_field_and_field_element_commands_witness_number_field_and_certificate() {
    use kalyx::coefficient::{CoefficientRing, NumberField};
    use kalyx::real_roots::{FieldElement, format_number_field, number_field_embedding};

    let mut c = context(Limits::new().with_max_work(1_000_000));
    let nf_req =
        Request::new("number-field", "x", "x^3 - 2").with_operand("embedding", "root(x^3 - 2, 0)");
    let nf_out = execute(&nf_req, &mut c);
    let Settled::Value(Answer::NumberField(field)) = nf_out.result().as_ref().unwrap() else {
        panic!("expected Answer::NumberField");
    };
    let field_ref: &NumberField = field;
    assert_eq!(field_ref.degree(), 3);
    assert_eq!(field_ref.embedding(), Some(2));
    assert_eq!(
        format_number_field(field_ref, &mut c).unwrap(),
        "field(-2 + x^3, 2)"
    );
    let emb = number_field_embedding(field_ref, &mut c).unwrap();
    assert_eq!(emb.format_display(&mut c).unwrap(), "root(-2 + x^3, 0)");

    let fe_req = Request::new("field-element", "", "(a^2 + a + 1)^(-1)")
        .with_operand("field", "field(x^3 - 2, 2)");
    let fe_out = execute(&fe_req, &mut c);
    let Settled::Value(Answer::FieldElement(elem)) = fe_out.result().as_ref().unwrap() else {
        panic!("expected Answer::FieldElement");
    };
    let elem_ref: &FieldElement = elem;
    assert!(elem_ref.field().same_parent(field_ref, &mut c).unwrap());
    assert_eq!(
        elem_ref.format_display(&mut c).unwrap(),
        "field_element(field(-2 + x^3, 2), -1 + a)"
    );

    let arch = include_str!("../docs/architecture.md");
    assert!(
        arch.contains("number-field elements"),
        "docs/architecture.md must record number-field elements as NumberField's first production caller"
    );
}

#[test]
fn number_field_commands_positive_and_negative_cases() {
    let mut c = context(Limits::new().with_max_work(1_000_000));

    // Positive: `number-field`, `field-element`, `field-value`.
    let nf_line = String::from_utf8(
        serialize(
            &execute(
                &Request::new("number-field", "x", "x^2 + 1").with_operand("embedding", "i"),
                &mut c,
            ),
            &mut c,
        )
        .unwrap(),
    )
    .unwrap();
    assert_eq!(
        nf_line,
        "answer\t0\t0\t0\tnumber-field\tfield(1 + x^2, 1)\t-\t-\n"
    );

    let fe_line = String::from_utf8(
        serialize(
            &execute(
                &Request::new("field-element", "ignored_bad!", "a^(-1)")
                    .with_operand("field", "field(x^2 + 1, 1)"),
                &mut c,
            ),
            &mut c,
        )
        .unwrap(),
    )
    .unwrap();
    assert_eq!(
        fe_line,
        "answer\t0\t0\t0\tfield-element\tfield_element(field(1 + x^2, 1), -a)\t-\t-\n"
    );

    let fv_line = String::from_utf8(
        serialize(
            &execute(
                &Request::new("field-value", "t", "a^2").with_operand("field", "field(t^2 + 1, 1)"),
                &mut c,
            ),
            &mut c,
        )
        .unwrap(),
    )
    .unwrap();
    assert_eq!(fv_line, "answer\t0\t0\t0\tcomplex-algebraic\t-1\t-\t-\n");

    let fv_quad = String::from_utf8(
        serialize(
            &execute(
                &Request::new("field-value", "", "1 + 2*a")
                    .with_operand("field", "field(x^2 - 2, 1)"),
                &mut c,
            ),
            &mut c,
        )
        .unwrap(),
    )
    .unwrap();
    assert_eq!(
        fv_quad,
        "answer\t0\t0\t0\tcomplex-algebraic\troot(-7 - 2*x + x^2, 1)\t-\t-\n"
    );

    // Negative cases across all three commands.
    let negatives = [
        (
            Request::new("number-field", "x", "x^2 - 1").with_operand("embedding", "1"),
            FaultKind::OutsideDomain,
        ),
        (
            Request::new("number-field", "x", "x^2 + 1").with_operand("embedding", "1"),
            FaultKind::OutsideDomain,
        ),
        (
            Request::new("number-field", "x", "x^2 + 1"),
            FaultKind::Syntax,
        ),
        (
            Request::new("number-field", "pi", "x^2 + 1").with_operand("embedding", "i"),
            FaultKind::Unsupported,
        ),
        (
            Request::new("number-field", "x", "sin(x)").with_operand("embedding", "i"),
            FaultKind::NotPolynomial,
        ),
        (
            Request::new("field-element", "", "x + a").with_operand("field", "field(x^2 + 1, 1)"),
            FaultKind::UnknownSymbol,
        ),
        (
            Request::new("field-element", "", "1/(a^2 + 1)")
                .with_operand("field", "field(x^2 + 1, 1)"),
            FaultKind::DivisionByZero,
        ),
        (Request::new("field-element", "", "a"), FaultKind::Syntax),
        (
            Request::new("field-element", "", "a")
                .with_operand("field", "field(x^2 + 1, 1)")
                .with_operand("extra", "1"),
            FaultKind::Unsupported,
        ),
        (
            Request::new("field-value", "", "a").with_operand("field", "field(x^2 - 1, 0)"),
            FaultKind::OutsideDomain,
        ),
        (
            Request::new("field-value", "", "1/(a^2 + 1)")
                .with_operand("field", "field(x^2 + 1, 1)"),
            FaultKind::DivisionByZero,
        ),
        (Request::new("field-value", "", "a"), FaultKind::Syntax),
    ];
    for (req, expected_fault) in negatives {
        let mut nc = context(Limits::new());
        let out = execute(&req, &mut nc);
        let err = error(&out);
        assert_eq!(err.kind(), ErrorKind::Fault(expected_fault), "{req:?}");
        assert_eq!(nc.retained(), Storage::ZERO);
    }
}

#[test]
fn number_field_value_kinds_display_determinism_output_bounds_and_roundtrip() {
    use kalyx::Evidence;
    use kalyx::coefficient::CoefficientRing;
    use kalyx::syntax::{parse_field_element, parse_number_field};

    let roomy = Limits::new().with_max_work(1_000_000);
    // 1. `number-field` value kind: deterministic bytes across equivalent inputs,
    // exact output byte charge, no partial output at boundary, round-trips through `parse_number_field`.
    let nf_a = execute(
        &Request::new("number-field", "x", "x^2 + 1").with_operand("embedding", "i"),
        &mut context(roomy),
    );
    let nf_b = execute(
        &Request::new("number-field", "t", "2*t^2 + 2")
            .with_operand("embedding", "croot(x^2 + 1, 1)"),
        &mut context(roomy),
    );
    let mut ca = context(roomy);
    let line_a = serialize(&nf_a, &mut ca).unwrap();
    let mut cb = context(roomy);
    let line_b = serialize(&nf_b, &mut cb).unwrap();
    assert_eq!(line_a, line_b);
    assert_eq!(ca.output_used(), line_a.len() as u64);

    let mut exact = context(roomy.with_max_output_bytes(line_a.len() as u64));
    assert_eq!(serialize(&nf_a, &mut exact).unwrap(), line_a);
    let mut short = context(roomy.with_max_output_bytes((line_a.len() as u64) - 1));
    assert_limit(
        &serialize(&nf_a, &mut short).unwrap_err(),
        LimitField::OutputBytes,
    );

    let text_nf = String::from_utf8(line_a).unwrap();
    let cols_nf: Vec<&str> = text_nf.trim_end_matches('\n').split('\t').collect();
    assert_eq!((cols_nf[0], cols_nf[4]), ("answer", "number-field"));
    let parsed_nf = parse_number_field(cols_nf[5], &mut context(roomy)).unwrap();
    let Settled::Value(Answer::NumberField(orig_nf)) = nf_a.result().as_ref().unwrap() else {
        panic!("expected Answer::NumberField");
    };
    assert!(
        orig_nf
            .same_parent(&parsed_nf, &mut context(roomy))
            .unwrap()
    );

    // 2. `field-element` value kind: deterministic bytes across equivalent inputs,
    // exact output byte charge, no partial output at boundary, round-trips through `parse_field_element`.
    let fe_a = execute(
        &Request::new("field-element", "", "a^(-1)").with_operand("field", "field(x^2 + 1, 1)"),
        &mut context(roomy),
    );
    let fe_b = execute(
        &Request::new("field-element", "", "a^3").with_operand("field", "field(t^2 + 1, 1)"),
        &mut context(roomy),
    );
    let mut cea = context(roomy);
    let eline_a = serialize(&fe_a, &mut cea).unwrap();
    let mut ceb = context(roomy);
    let eline_b = serialize(&fe_b, &mut ceb).unwrap();
    assert_eq!(eline_a, eline_b);
    assert_eq!(cea.output_used(), eline_a.len() as u64);

    let mut exact_e = context(roomy.with_max_output_bytes(eline_a.len() as u64));
    assert_eq!(serialize(&fe_a, &mut exact_e).unwrap(), eline_a);
    let mut short_e = context(roomy.with_max_output_bytes((eline_a.len() as u64) - 1));
    assert_limit(
        &serialize(&fe_a, &mut short_e).unwrap_err(),
        LimitField::OutputBytes,
    );

    let text_fe = String::from_utf8(eline_a).unwrap();
    let cols_fe: Vec<&str> = text_fe.trim_end_matches('\n').split('\t').collect();
    assert_eq!((cols_fe[0], cols_fe[4]), ("answer", "field-element"));
    let parsed_fe = parse_field_element(cols_fe[5], &mut context(roomy)).unwrap();
    let Settled::Value(Answer::FieldElement(orig_fe)) = fe_a.result().as_ref().unwrap() else {
        panic!("expected Answer::FieldElement");
    };
    assert_eq!(
        orig_fe.equals(&parsed_fe, &mut context(roomy)).unwrap(),
        Evidence::Proved
    );
}

#[test]
fn field_value_complex_embedding_nested_frame_location() {
    let req = Request::new("field-value", "", "1 + 2*a").with_operand("field", "field(x^2 - 2, 1)");
    let mut base_ctx = context(Limits::new().with_max_work(1_000_000));
    let base_out = execute(&req, &mut base_ctx);
    assert!(base_out.result().is_ok());
    let total_work = base_ctx.work_used();
    assert!(total_work > 2);

    // At `total_work - 1`, operand parsing and `FieldElement::from_term` have
    // completed, and `element.to_complex` fails inside the nested
    // `complex-embedding` category at operand index 1 (`field`).
    let mut tight_ctx = context(Limits::new().with_max_work(total_work - 1));
    let tight_out = execute(&req, &mut tight_ctx);
    let err = error(&tight_out);
    assert_limit(err, LimitField::Work);
    assert_eq!(frames(err), [("field-value", 0), ("complex-embedding", 1)]);
    assert!(err.frames().len() - 1 <= nested_frames());

    let mut fb_ctx = context(Limits::new());
    let fb_line = String::from_utf8(serialize(&tight_out, &mut fb_ctx).unwrap()).unwrap();
    let cols: Vec<&str> = fb_line.trim_end_matches('\n').split('\t').collect();
    assert_eq!(
        (cols[0], cols[4], cols[11]),
        ("error-at", "ResourceLimit", "0>complex-embedding#1")
    );
}

#[test]
fn number_field_commands_work_storage_cancellation_and_rollback_boundaries() {
    use kalyx::syntax::{parse_field_element, parse_number_field};

    struct RbCase {
        label: &'static str,
        request: Request,
        expected_line: &'static str,
    }

    let cases = [
        RbCase {
            label: "B01-number-field-gaussian",
            request: Request::new("number-field", "x", "x^2 + 1").with_operand("embedding", "i"),
            expected_line: "answer\t0\t0\t0\tnumber-field\tfield(1 + x^2, 1)\t-\t-\n",
        },
        RbCase {
            label: "B02-number-field-cubic-real",
            request: Request::new("number-field", "x", "x^3 - 2")
                .with_operand("embedding", "root(x^3 - 2, 0)"),
            expected_line: "answer\t0\t0\t0\tnumber-field\tfield(-2 + x^3, 2)\t-\t-\n",
        },
        RbCase {
            label: "B03-field-element-inv-i",
            request: Request::new("field-element", "", "a^-1")
                .with_operand("field", "field(x^2 + 1, 1)"),
            expected_line: "answer\t0\t0\t0\tfield-element\tfield_element(field(1 + x^2, 1), -a)\t-\t-\n",
        },
        RbCase {
            label: "B04-field-element-inv-cubic",
            request: Request::new("field-element", "", "(a^2 + a + 1)^-1")
                .with_operand("field", "field(x^3 - 2, 2)"),
            expected_line: "answer\t0\t0\t0\tfield-element\tfield_element(field(-2 + x^3, 2), -1 + a)\t-\t-\n",
        },
        RbCase {
            label: "B05-field-value-gaussian",
            request: Request::new("field-value", "t", "a^2")
                .with_operand("field", "field(t^2 + 1, 1)"),
            expected_line: "answer\t0\t0\t0\tcomplex-algebraic\t-1\t-\t-\n",
        },
        RbCase {
            label: "B06-field-value-quadratic",
            request: Request::new("field-value", "", "1 + 2*a")
                .with_operand("field", "field(x^2 - 2, 1)"),
            expected_line: "answer\t0\t0\t0\tcomplex-algebraic\troot(-7 - 2*x + x^2, 1)\t-\t-\n",
        },
    ];

    let sentinel = Storage::new(2, 16);
    let roomy = Limits::new().with_max_work(1_000_000);

    for case in &cases {
        let mut base = context(roomy);
        let _tok = base.reserve(sentinel).unwrap();
        let outcome = execute(&case.request, &mut base);
        let exec_work = base.work_used();
        assert!(
            outcome.result().is_ok(),
            "{}: {:?}",
            case.label,
            outcome.result()
        );
        assert_eq!(
            base.retained(),
            sentinel,
            "{}: retained after exec",
            case.label
        );
        let line = String::from_utf8(serialize(&outcome, &mut base).unwrap()).unwrap();
        assert_eq!(line, case.expected_line, "{}", case.label);
        assert_eq!(
            base.retained(),
            sentinel,
            "{}: retained after ser",
            case.label
        );

        // Work exact vs -1.
        let mut w_ok = context(roomy.with_max_work(exec_work));
        let _tok = w_ok.reserve(sentinel).unwrap();
        assert!(
            execute(&case.request, &mut w_ok).result().is_ok(),
            "{}: exact work",
            case.label
        );
        assert_eq!(w_ok.retained(), sentinel);

        let mut w_fail = context(roomy.with_max_work(exec_work - 1));
        let _tok = w_fail.reserve(sentinel).unwrap();
        let w_out = execute(&case.request, &mut w_fail);
        assert_limit(error(&w_out), LimitField::Work);
        assert_eq!(
            w_fail.retained(),
            sentinel,
            "{}: work-1 retained",
            case.label
        );

        // Output bytes exact vs -1.
        let mut o_fail = context(roomy.with_max_output_bytes(line.len() as u64 - 1));
        let _tok = o_fail.reserve(sentinel).unwrap();
        assert_limit(
            &serialize(&outcome, &mut o_fail).unwrap_err(),
            LimitField::OutputBytes,
        );
        assert_eq!(o_fail.retained(), sentinel);

        // Storage nodes exact vs -1 (binary search minimum admitting max_nodes).
        let min_nodes = {
            let mut lo = sentinel.nodes;
            let mut hi = roomy.max_nodes;
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                let mut tc = context(roomy.with_max_nodes(mid));
                let _tok = tc.reserve(sentinel).unwrap();
                if execute(&case.request, &mut tc).result().is_ok() {
                    hi = mid;
                } else {
                    lo = mid + 1;
                }
            }
            lo
        };
        let mut n_fail = context(roomy.with_max_nodes(min_nodes - 1));
        let _tok = n_fail.reserve(sentinel).unwrap();
        let n_out = execute(&case.request, &mut n_fail);
        assert_limit(error(&n_out), LimitField::Nodes);
        assert_eq!(
            n_fail.retained(),
            sentinel,
            "{}: nodes-1 retained",
            case.label
        );

        // Exhaustive 1..=K cancellation on execute (sampled densely when K > 400
        // plus every point on smaller cases, and full 1..=K on serialize).
        let probe = CountingProbe::never();
        let mut count_ctx = observed(roomy, FakeClock::at(0), &probe);
        let _tok = count_ctx.reserve(sentinel).unwrap();
        let _ = execute(&case.request, &mut count_ctx);
        let exec_polls = probe.polls();
        assert!(exec_polls > 0);
        let step = if exec_polls > 400 {
            (exec_polls / 200).max(1)
        } else {
            1
        };
        let mut k = 1_u64;
        while k <= exec_polls {
            let p = CountingProbe::after(k - 1);
            let mut c = observed(roomy, FakeClock::at(0), &p);
            let _tok = c.reserve(sentinel).unwrap();
            let out = execute(&case.request, &mut c);
            assert_eq!(
                error(&out).kind(),
                ErrorKind::Cancelled,
                "{}: cancel at {k}/{exec_polls}",
                case.label
            );
            assert_eq!(p.polls(), k);
            assert_eq!(
                c.retained(),
                sentinel,
                "{}: retained at cancel {k}",
                case.label
            );
            if k == exec_polls {
                break;
            }
            k = (k + step).min(exec_polls);
        }

        // Full 1..=K cancellation on `serialize` for each representative case.
        let ser_probe = CountingProbe::never();
        let mut ser_count_ctx = observed(roomy, FakeClock::at(0), &ser_probe);
        let _tok = ser_count_ctx.reserve(sentinel).unwrap();
        let _ = serialize(&outcome, &mut ser_count_ctx).unwrap();
        let ser_polls = ser_probe.polls();
        assert!(ser_polls > 0, "{}: serialize had 0 polls", case.label);
        for k in 1..=ser_polls {
            let p = CountingProbe::after(k - 1);
            let mut c = observed(roomy, FakeClock::at(0), &p);
            let _tok = c.reserve(sentinel).unwrap();
            let err = serialize(&outcome, &mut c).unwrap_err();
            assert_eq!(
                err.kind(),
                ErrorKind::Cancelled,
                "{}: serialize cancel at {k}/{ser_polls}",
                case.label
            );
            assert_eq!(p.polls(), k);
            assert_eq!(
                c.retained(),
                sentinel,
                "{}: serialize retained at cancel {k}",
                case.label
            );
        }
    }

    // B07 (`parse_number_field`) and B08 (`parse_field_element`) exact work
    // boundaries and cancellation rollback (full 1..=K parser cancellation is
    // also exercised in `tests/syntax.rs`).
    let b07 = "field(x^4 + x + 1, 2)";
    let mut c7 = context(roomy);
    let _tok = c7.reserve(sentinel).unwrap();
    let f7 = parse_number_field(b07, &mut c7).unwrap();
    assert_eq!((f7.degree(), f7.embedding()), (4, Some(2)));
    let w7 = c7.work_used();
    assert_eq!(c7.retained(), sentinel);
    let mut c7_fail = context(roomy.with_max_work(w7 - 1));
    let _tok = c7_fail.reserve(sentinel).unwrap();
    assert_limit(
        &parse_number_field(b07, &mut c7_fail).unwrap_err(),
        LimitField::Work,
    );
    assert_eq!(c7_fail.retained(), sentinel);
    let p7_all = CountingProbe::never();
    let mut c7_count = observed(roomy, FakeClock::at(0), &p7_all);
    let _tok = c7_count.reserve(sentinel).unwrap();
    let _ = parse_number_field(b07, &mut c7_count).unwrap();
    let b07_polls = p7_all.polls();
    let b07_step = (b07_polls / 100).max(1);
    let mut k7 = 1_u64;
    while k7 <= b07_polls {
        let p = CountingProbe::after(k7 - 1);
        let mut c = observed(roomy, FakeClock::at(0), &p);
        let _tok = c.reserve(sentinel).unwrap();
        assert_eq!(
            parse_number_field(b07, &mut c).unwrap_err().kind(),
            ErrorKind::Cancelled,
            "B07 cancel at {k7}/{b07_polls}"
        );
        assert_eq!(p.polls(), k7);
        assert_eq!(c.retained(), sentinel);
        if k7 == b07_polls {
            break;
        }
        k7 = (k7 + b07_step).min(b07_polls);
    }

    let b08 = "field_element(field(x^3 - 2, 1), 1/2 - a + a^2)";
    let mut c8 = context(roomy);
    let _tok = c8.reserve(sentinel).unwrap();
    let e8 = parse_field_element(b08, &mut c8).unwrap();
    let w8 = c8.work_used();
    assert_eq!(c8.retained(), sentinel);
    assert_eq!(
        e8.format_display(&mut c8).unwrap(),
        "field_element(field(-2 + x^3, 1), 1/2 - a + a^2)"
    );
    let mut c8_fail = context(roomy.with_max_work(w8 - 1));
    let _tok = c8_fail.reserve(sentinel).unwrap();
    assert_limit(
        &parse_field_element(b08, &mut c8_fail).unwrap_err(),
        LimitField::Work,
    );
    assert_eq!(c8_fail.retained(), sentinel);
    let p8_all = CountingProbe::never();
    let mut c8_count = observed(roomy, FakeClock::at(0), &p8_all);
    let _tok = c8_count.reserve(sentinel).unwrap();
    let _ = parse_field_element(b08, &mut c8_count).unwrap();
    let b08_polls = p8_all.polls();
    let b08_step = (b08_polls / 100).max(1);
    let mut k8 = 1_u64;
    while k8 <= b08_polls {
        let p = CountingProbe::after(k8 - 1);
        let mut c = observed(roomy, FakeClock::at(0), &p);
        let _tok = c.reserve(sentinel).unwrap();
        assert_eq!(
            parse_field_element(b08, &mut c).unwrap_err().kind(),
            ErrorKind::Cancelled,
            "B08 cancel at {k8}/{b08_polls}"
        );
        assert_eq!(p.polls(), k8);
        assert_eq!(c.retained(), sentinel);
        if k8 == b08_polls {
            break;
        }
        k8 = (k8 + b08_step).min(b08_polls);
    }
}

#[test]
fn number_field_deep_input_passes_on_2_mib_stack() {
    let handle = std::thread::Builder::new()
        .name("number-field-deep-2mib".to_owned())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let depth = 500_usize;
            let deep_elem = format!("{}a + 1{}", "(".repeat(depth), ")".repeat(depth));
            let limits = Limits::new()
                .with_max_depth((depth as u64) + 32)
                .with_max_work(10_000_000);
            let mut c = context(limits);
            let fe_req = Request::new("field-element", "", &deep_elem)
                .with_operand("field", "field(x^2 + 1, 1)");
            let fe_out = execute(&fe_req, &mut c);
            assert!(fe_out.result().is_ok());
            assert_eq!(
                String::from_utf8(serialize(&fe_out, &mut c).unwrap()).unwrap(),
                "answer\t0\t0\t0\tfield-element\tfield_element(field(1 + x^2, 1), 1 + a)\t-\t-\n"
            );

            let fv_req = Request::new("field-value", "", &deep_elem)
                .with_operand("field", "field(x^2 - 2, 1)");
            let fv_out = execute(&fv_req, &mut c);
            assert!(fv_out.result().is_ok());
        })
        .expect("spawn 2 MiB thread");
    handle.join().expect("2 MiB stack thread panicked");
}

// ---------------------------------------------------------------------------
// Numerical commands (`precision`, `ball`, `round`) and 4 numeric value kinds

#[test]
fn numerical_commands_positive_every_arity_and_negative_cases() {
    use kalyx::Guarantee;
    use kalyx::command::Settings;
    use kalyx::numerical::{NumericMethod, Rounding};
    use std::cmp::Ordering;

    // 1. `precision`: all four arities (2, 4, 6, 7), ignoring request.variable.
    let mut c = context(Limits::new());
    let p2_out = execute(
        &Request::new("precision", "ignored_bad!", "53")
            .with_operand("rounding", "nearest")
            .with_settings(Settings::new())
            .with_settings_version(9),
        &mut c,
    );
    assert_eq!(p2_out.settings_version(), 9);
    let Ok(Settled::Value(Answer::Precision(p2))) = p2_out.result() else {
        panic!("expected Answer::Precision for arity 2");
    };
    assert_eq!(p2.bits(), 53);
    assert_eq!(p2.rounding(), Rounding::NearestEven);
    assert_eq!(p2.initial_guard_bits(), 16);
    assert_eq!(p2.max_guard_bits(), 256);
    assert_eq!(p2.max_iterations(), 4_096);

    let p4_out = execute(
        &Request::new("precision", "", "32")
            .with_operand("rounding", "down")
            .with_operand("abs_tolerance", "1/1000")
            .with_operand("rel_tolerance", "0"),
        &mut c,
    );
    let Ok(Settled::Value(Answer::Precision(p4))) = p4_out.result() else {
        panic!("expected Answer::Precision for arity 4");
    };
    assert_eq!(p4.bits(), 32);
    assert_eq!(p4.rounding(), Rounding::Down);
    assert_eq!(p4.absolute_tolerance().to_string(), "1/1000");
    assert_eq!(p4.relative_tolerance().to_string(), "0");

    let p6_out = execute(
        &Request::new("precision", "", "40")
            .with_operand("rounding", "up")
            .with_operand("abs_tolerance", "1/1000000")
            .with_operand("rel_tolerance", "1/1000000")
            .with_operand("initial_guard_bits", "8")
            .with_operand("max_guard_bits", "64"),
        &mut c,
    );
    let Ok(Settled::Value(Answer::Precision(p6))) = p6_out.result() else {
        panic!("expected Answer::Precision for arity 6");
    };
    assert_eq!(p6.bits(), 40);
    assert_eq!(p6.rounding(), Rounding::Up);
    assert_eq!(p6.initial_guard_bits(), 8);
    assert_eq!(p6.max_guard_bits(), 64);

    let p7_out = execute(
        &Request::new("precision", "", "40")
            .with_operand("rounding", "zero")
            .with_operand("abs_tolerance", "1/1000000")
            .with_operand("rel_tolerance", "1/1000000")
            .with_operand("initial_guard_bits", "16")
            .with_operand("max_guard_bits", "128")
            .with_operand("max_iterations", "5000"),
        &mut c,
    );
    let Ok(Settled::Value(Answer::Precision(p7))) = p7_out.result() else {
        panic!("expected Answer::Precision for arity 7");
    };
    assert_eq!(p7.bits(), 40);
    assert_eq!(p7.rounding(), Rounding::TowardZero);
    assert_eq!(p7.max_iterations(), 5_000);

    // 2. `ball`: both arities (3 -> RealBall, 5 -> ComplexBall), ignoring variable.
    let b3_out = execute(
        &Request::new("ball", "ignored!", "8")
            .with_operand("real_lower", "1/3")
            .with_operand("real_upper", "2/3"),
        &mut c,
    );
    let Ok(Settled::Value(Answer::RealBall(b3))) = b3_out.result() else {
        panic!("expected Answer::RealBall for arity 3");
    };
    assert_eq!(b3.guarantee(), Guarantee::Certified);
    assert_eq!(b3.bits(), 8);
    assert_eq!(b3.working_bits(), 8);
    assert_eq!(b3.method(), NumericMethod::Ball);
    assert!(b3.ball().lower().to_string() != "1/3"); // outward-rounded dyadic

    let b5_out = execute(
        &Request::new("ball", "ignored!", "16")
            .with_operand("real_lower", "3/2")
            .with_operand("real_upper", "3/2")
            .with_operand("imag_lower", "0")
            .with_operand("imag_upper", "0"),
        &mut c,
    );
    let Ok(Settled::Value(Answer::ComplexBall(b5))) = b5_out.result() else {
        panic!("expected Answer::ComplexBall for arity 5");
    };
    assert_eq!(b5.guarantee(), Guarantee::Certified);
    assert_eq!(b5.bits(), 16);
    assert_eq!(b5.working_bits(), 16);
    assert_eq!(b5.method(), NumericMethod::Ball);
    assert!(b5.ball().is_real());
    assert_eq!(
        String::from_utf8(serialize(&b5_out, &mut c).unwrap()).unwrap(),
        "answer\t0\t0\t0\tcomplex-ball\t([3/2, 3/2], [0, 0]); guarantee: certified; bits: 16; working_bits: 16; method: ball\t-\t-\t(1.5 +/- 0, 0 +/- 0)\n"
    );

    // 3. `round`: arity 3, all rounding modes and relations.
    let r_out = execute(
        &Request::new("round", "ignored!", "7/4")
            .with_operand("bits", "2")
            .with_operand("rounding", "nearest"),
        &mut c,
    );
    let Ok(Settled::Value(Answer::RoundedReal(r))) = r_out.result() else {
        panic!("expected Answer::RoundedReal for round");
    };
    assert_eq!(r.value().to_string(), "2");
    assert_eq!(r.bits(), 2);
    assert_eq!(r.rounding(), Rounding::NearestEven);
    assert_eq!(r.relation(), Ordering::Greater);
    assert_eq!(
        String::from_utf8(serialize(&r_out, &mut c).unwrap()).unwrap(),
        "answer\t0\t0\t0\trounded-real\t2; bits: 2; rounding: nearest; relation: Greater\t-\t-\n"
    );

    let r_eq = execute(
        &Request::new("round", "", "3/2")
            .with_operand("bits", "4")
            .with_operand("rounding", "away"),
        &mut c,
    );
    let Ok(Settled::Value(Answer::RoundedReal(r_eq_val))) = r_eq.result() else {
        panic!("expected Answer::RoundedReal");
    };
    assert_eq!(r_eq_val.relation(), Ordering::Equal);
    assert_eq!(r_eq_val.rounding(), Rounding::AwayFromZero);

    // 4. Negative tests for all 3 commands (including InvalidInterval for real and imag).
    let negative_cases: [(Request, FaultKind); 17] = [
        // `precision` negatives
        (
            Request::new("precision", "", "0").with_operand("rounding", "nearest"),
            FaultKind::OutsideDomain,
        ),
        (
            Request::new("precision", "", "53").with_operand("rounding", "bogus"),
            FaultKind::Syntax,
        ),
        (
            Request::new("precision", "", "53")
                .with_operand("rounding", "nearest")
                .with_operand("abs_tolerance", "1/10"),
            FaultKind::Syntax, // arity 3 rejected
        ),
        (
            Request::new("precision", "", "53")
                .with_operand("rounding", "nearest")
                .with_operand("abs_tolerance", "0")
                .with_operand("rel_tolerance", "0"),
            FaultKind::OutsideDomain,
        ),
        (
            Request::new("precision", "", "53")
                .with_operand("rounding", "nearest")
                .with_operand("abs_tolerance", "1/10")
                .with_operand("rel_tolerance", "1/10")
                .with_operand("initial_guard_bits", "64")
                .with_operand("max_guard_bits", "16"),
            FaultKind::OutsideDomain,
        ),
        (
            Request::new("precision", "", "").with_operand("rounding", "nearest"),
            FaultKind::Syntax,
        ),
        (
            Request::new("precision", "", "53"),
            FaultKind::Syntax, // missing required rounding
        ),
        (
            Request::new("precision", "", "53")
                .with_operand("rounding", "nearest")
                .with_operand("extra", "1"),
            FaultKind::Unsupported,
        ),
        // `ball` negatives (including reversed real and reversed imag -> InvalidInterval)
        (
            Request::new("ball", "", "16")
                .with_operand("real_lower", "2")
                .with_operand("real_upper", "1"),
            FaultKind::InvalidInterval,
        ),
        (
            Request::new("ball", "", "16")
                .with_operand("real_lower", "0")
                .with_operand("real_upper", "1")
                .with_operand("imag_lower", "3/2")
                .with_operand("imag_upper", "1/2"),
            FaultKind::InvalidInterval,
        ),
        (
            Request::new("ball", "", "16")
                .with_operand("real_lower", "0")
                .with_operand("real_upper", "1")
                .with_operand("imag_lower", "0"),
            FaultKind::Syntax, // arity 4 rejected
        ),
        (
            Request::new("ball", "", "0")
                .with_operand("real_lower", "0")
                .with_operand("real_upper", "1"),
            FaultKind::OutsideDomain,
        ),
        (
            Request::new("ball", "", "16")
                .with_operand("real_lower", "x")
                .with_operand("real_upper", "1"),
            FaultKind::UnknownSymbol,
        ),
        // `round` negatives
        (
            Request::new("round", "", "7/4")
                .with_operand("bits", "0")
                .with_operand("rounding", "nearest"),
            FaultKind::OutsideDomain,
        ),
        (
            Request::new("round", "", "7/4")
                .with_operand("bits", "2")
                .with_operand("rounding", "half-up"),
            FaultKind::Syntax,
        ),
        (
            Request::new("round", "", "x + 1")
                .with_operand("bits", "2")
                .with_operand("rounding", "nearest"),
            FaultKind::UnknownSymbol,
        ),
        (
            Request::new("round", "", "1/0")
                .with_operand("bits", "2")
                .with_operand("rounding", "nearest"),
            FaultKind::DivisionByZero,
        ),
    ];

    for (req, expected_fault) in negative_cases {
        let mut neg_ctx = context(Limits::new());
        let out = execute(&req, &mut neg_ctx);
        let err = out.result().as_ref().unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Fault(expected_fault), "{req:?}");
    }
}

#[test]
fn numerical_value_kinds_display_determinism_and_output_bounds() {
    // Pairs of equivalent requests (different input spellings and operand orders)
    // across all four numeric value kinds.
    let pairs: [(&str, Request, Request, usize); 4] = [
        (
            "precision",
            Request::new("precision", "", "32")
                .with_operand("rounding", "nearest")
                .with_operand("abs_tolerance", "1/1000")
                .with_operand("rel_tolerance", "2/2000")
                .with_operand("initial_guard_bits", "8")
                .with_operand("max_guard_bits", "32")
                .with_operand("max_iterations", "100"),
            Request::new("precision", "", " 32 ")
                .with_operand("max_iterations", "100")
                .with_operand("max_guard_bits", "32")
                .with_operand("initial_guard_bits", "8")
                .with_operand("rel_tolerance", "1/1000")
                .with_operand("abs_tolerance", "10^-3")
                .with_operand("rounding", " nearest "),
            8,
        ),
        (
            "real-ball",
            Request::new("ball", "", "16")
                .with_operand("real_lower", "1/2")
                .with_operand("real_upper", "3/2"),
            Request::new("ball", "", "16")
                .with_operand("real_upper", "6/4")
                .with_operand("real_lower", "2/4"),
            9,
        ),
        (
            "complex-ball",
            Request::new("ball", "", "16")
                .with_operand("real_lower", "-1/2")
                .with_operand("real_upper", "1/2")
                .with_operand("imag_lower", "1/4")
                .with_operand("imag_upper", "3/4"),
            Request::new("ball", "", "16")
                .with_operand("imag_upper", "6/8")
                .with_operand("imag_lower", "2/8")
                .with_operand("real_upper", "1/2")
                .with_operand("real_lower", "-2/4"),
            9,
        ),
        (
            "rounded-real",
            Request::new("round", "", "7/4")
                .with_operand("bits", "2")
                .with_operand("rounding", "nearest"),
            Request::new("round", "", "14/8")
                .with_operand("rounding", "nearest")
                .with_operand("bits", "2"),
            8,
        ),
    ];

    for (kind, req_a, req_b, expected_fields) in pairs {
        let mut ctx_a = context(Limits::new());
        let out_a = execute(&req_a, &mut ctx_a);
        let mut ser_a = context(Limits::new());
        let bytes_a = serialize(&out_a, &mut ser_a).unwrap();

        let mut ctx_b = context(Limits::new());
        let out_b = execute(&req_b, &mut ctx_b);
        let mut ser_b = context(Limits::new());
        let bytes_b = serialize(&out_b, &mut ser_b).unwrap();

        // Determinism across independent runs and operand spellings/orders.
        assert_eq!(bytes_a, bytes_b, "kind {kind}");
        let len = bytes_a.len() as u64;
        assert_eq!(ser_a.output_used(), len, "kind {kind}");

        let line = std::str::from_utf8(&bytes_a).unwrap();
        let fields: Vec<&str> = line.trim_end_matches('\n').split('\t').collect();
        assert_eq!(fields.len(), expected_fields, "kind {kind}: {line}");
        assert_eq!(fields[0], "answer");
        assert_eq!(fields[4], kind);
        assert!(line.is_ascii(), "kind {kind}");

        // ComplexBall field 6 uses tuple-of-intervals form, distinct from ComplexBall::fmt.
        if kind == "complex-ball" {
            assert!(fields[5].starts_with("(["), "{line}");
            assert!(!fields[5].contains("real:"), "{line}");
            assert!(
                fields[8].starts_with('(') && fields[8].ends_with(')'),
                "{line}"
            );
        }

        // Exact max_output_bytes succeeds; len-1, len/2, and 0 fail with ResourceLimit
        // and return no partial output.
        let mut exact_ctx = context(Limits::new().with_max_output_bytes(len));
        assert_eq!(serialize(&out_a, &mut exact_ctx).unwrap(), bytes_a);
        assert_eq!(exact_ctx.output_used(), len);

        for cap in [0_u64, len / 2, len - 1] {
            let mut small = context(Limits::new().with_max_output_bytes(cap));
            let err = serialize(&out_a, &mut small).unwrap_err();
            assert_eq!(
                err.kind(),
                ErrorKind::ResourceLimit,
                "kind {kind} cap={cap}"
            );
            assert_eq!(
                err.exceeded().unwrap().id(),
                &LimitId::Field(LimitField::OutputBytes),
                "kind {kind} cap={cap}"
            );
        }
    }
}

#[test]
fn numerical_value_kinds_display_grammar_parses_back() {
    use kalyx::numerical::Rounding;
    use kalyx::parse;

    fn parse_rat(text: &str) -> kalyx::number::Rational {
        let mut c = context(Limits::new());
        parse(text, &mut c).unwrap().as_number().unwrap().clone()
    }

    fn parse_interval_pair(
        text: &str,
    ) -> Option<(kalyx::number::Rational, kalyx::number::Rational)> {
        let inner = text.strip_prefix('[')?.strip_suffix(']')?;
        let (lo_s, hi_s) = inner.split_once(", ")?;
        Some((parse_rat(lo_s), parse_rat(hi_s)))
    }

    fn parse_ball_meta(text: &str) -> Option<(&str, u32, u32, &str)> {
        let mut parts = text.split("; ");
        let g = parts.next()?.strip_prefix("guarantee: ")?;
        let b = parts.next()?.strip_prefix("bits: ")?.parse::<u32>().ok()?;
        let w = parts
            .next()?
            .strip_prefix("working_bits: ")?
            .parse::<u32>()
            .ok()?;
        let m = parts.next()?.strip_prefix("method: ")?;
        if parts.next().is_some() {
            return None;
        }
        Some((g, b, w, m))
    }

    // 1. `precision` display grammar read-back.
    let mut c = context(Limits::new());
    let p_out = execute(
        &Request::new("precision", "", "40")
            .with_operand("rounding", "down")
            .with_operand("abs_tolerance", "1/1000")
            .with_operand("rel_tolerance", "1/10000")
            .with_operand("initial_guard_bits", "12")
            .with_operand("max_guard_bits", "48")
            .with_operand("max_iterations", "250"),
        &mut c,
    );
    let p_line = String::from_utf8(serialize(&p_out, &mut c).unwrap()).unwrap();
    let p_fields: Vec<&str> = p_line.trim_end_matches('\n').split('\t').collect();
    assert_eq!(p_fields.len(), 8);
    assert_eq!(p_fields[4], "precision");
    let p_parts: Vec<&str> = p_fields[5].split("; ").collect();
    assert_eq!(p_parts.len(), 6);
    assert_eq!(
        p_parts[0]
            .strip_prefix("bits: ")
            .unwrap()
            .parse::<u32>()
            .unwrap(),
        40
    );
    assert_eq!(
        p_parts[1]
            .strip_prefix("rounding: ")
            .unwrap()
            .parse::<Rounding>()
            .unwrap(),
        Rounding::Down
    );
    assert_eq!(
        parse_rat(p_parts[2].strip_prefix("abs: ").unwrap()).to_string(),
        "1/1000"
    );
    assert_eq!(
        parse_rat(p_parts[3].strip_prefix("rel: ").unwrap()).to_string(),
        "1/10000"
    );
    let (g_lo, g_hi) = p_parts[4]
        .strip_prefix("guards: ")
        .unwrap()
        .split_once("..")
        .unwrap();
    assert_eq!(
        (g_lo.parse::<u32>().unwrap(), g_hi.parse::<u32>().unwrap()),
        (12, 48)
    );
    assert_eq!(
        p_parts[5]
            .strip_prefix("iterations: ")
            .unwrap()
            .parse::<usize>()
            .unwrap(),
        250
    );

    // 2. `real-ball` display grammar read-back (field 6 only; field 9 is display-only).
    let rb_out = execute(
        &Request::new("ball", "", "16")
            .with_operand("real_lower", "-3/4")
            .with_operand("real_upper", "5/4"),
        &mut c,
    );
    let rb_line = String::from_utf8(serialize(&rb_out, &mut c).unwrap()).unwrap();
    let rb_fields: Vec<&str> = rb_line.trim_end_matches('\n').split('\t').collect();
    assert_eq!(rb_fields.len(), 9);
    assert_eq!(rb_fields[4], "real-ball");
    let (rb_iv, rb_meta) = rb_fields[5].split_once("; ").unwrap();
    let (rlo, rhi) = parse_interval_pair(rb_iv).unwrap();
    assert_eq!(
        (rlo.to_string(), rhi.to_string()),
        ("-3/4".to_owned(), "5/4".to_owned())
    );
    assert_eq!(
        parse_ball_meta(rb_meta),
        Some(("certified", 16, 16, "ball"))
    );

    // 3. `complex-ball` display grammar read-back (field 6 only; field 9 is display-only).
    let cb_out = execute(
        &Request::new("ball", "", "16")
            .with_operand("real_lower", "1/2")
            .with_operand("real_upper", "3/2")
            .with_operand("imag_lower", "-1/4")
            .with_operand("imag_upper", "1/4"),
        &mut c,
    );
    let cb_line = String::from_utf8(serialize(&cb_out, &mut c).unwrap()).unwrap();
    let cb_fields: Vec<&str> = cb_line.trim_end_matches('\n').split('\t').collect();
    assert_eq!(cb_fields.len(), 9);
    assert_eq!(cb_fields[4], "complex-ball");
    let (cb_pair, cb_meta) = cb_fields[5].split_once("; ").unwrap();
    let inner = cb_pair
        .strip_prefix('(')
        .unwrap()
        .strip_suffix(')')
        .unwrap();
    let (re_s, im_s) = inner.split_once("], [").unwrap();
    let (rlo, rhi) = parse_interval_pair(&format!("{re_s}]")).unwrap();
    let (ilo, ihi) = parse_interval_pair(&format!("[{im_s}")).unwrap();
    assert_eq!(
        (rlo.to_string(), rhi.to_string()),
        ("1/2".to_owned(), "3/2".to_owned())
    );
    assert_eq!(
        (ilo.to_string(), ihi.to_string()),
        ("-1/4".to_owned(), "1/4".to_owned())
    );
    assert_eq!(
        parse_ball_meta(cb_meta),
        Some(("certified", 16, 16, "ball"))
    );

    // 4. `rounded-real` display grammar read-back.
    let rr_out = execute(
        &Request::new("round", "", "7/4")
            .with_operand("bits", "2")
            .with_operand("rounding", "nearest"),
        &mut c,
    );
    let rr_line = String::from_utf8(serialize(&rr_out, &mut c).unwrap()).unwrap();
    let rr_fields: Vec<&str> = rr_line.trim_end_matches('\n').split('\t').collect();
    assert_eq!(rr_fields.len(), 8);
    assert_eq!(rr_fields[4], "rounded-real");
    let rr_parts: Vec<&str> = rr_fields[5].split("; ").collect();
    assert_eq!(rr_parts.len(), 4);
    assert_eq!(parse_rat(rr_parts[0]).to_string(), "2");
    assert_eq!(
        rr_parts[1]
            .strip_prefix("bits: ")
            .unwrap()
            .parse::<u32>()
            .unwrap(),
        2
    );
    assert_eq!(
        rr_parts[2]
            .strip_prefix("rounding: ")
            .unwrap()
            .parse::<Rounding>()
            .unwrap(),
        Rounding::NearestEven
    );
    assert_eq!(rr_parts[3].strip_prefix("relation: ").unwrap(), "Greater");
}

#[test]
fn numerical_field9_worked_examples_and_canonical_grammar() {
    // Pure-Rust verifier for the exact canonical field-9 grammar from docs/semantics.md.
    fn is_canon_pos_fixed(s: &str) -> bool {
        if let Some(rest) = s.strip_prefix("0.") {
            let bytes = rest.as_bytes();
            if bytes.is_empty() || !bytes.iter().all(u8::is_ascii_digit) {
                return false;
            }
            if *bytes.last().unwrap() == b'0' {
                return false;
            }
            let leading_zeros = bytes.iter().take_while(|&&b| b == b'0').count();
            return leading_zeros <= 3 && leading_zeros < bytes.len();
        }
        let (int_part, frac_part) = match s.split_once('.') {
            Some((a, b)) => (a, Some(b)),
            None => (s, None),
        };
        let ib = int_part.as_bytes();
        if ib.is_empty()
            || ib.len() > 7
            || !(b'1'..=b'9').contains(&ib[0])
            || !ib.iter().all(u8::is_ascii_digit)
        {
            return false;
        }
        if let Some(fb) = frac_part.map(str::as_bytes)
            && (fb.is_empty() || !fb.iter().all(u8::is_ascii_digit) || *fb.last().unwrap() == b'0')
        {
            return false;
        }
        true
    }

    fn is_canon_pos_sci(s: &str) -> bool {
        let Some((mant, exp)) = s.split_once('e') else {
            return false;
        };
        let mb = mant.as_bytes();
        if mb.is_empty() || !(b'1'..=b'9').contains(&mb[0]) {
            return false;
        }
        if mb.len() > 1 {
            if mb[1] != b'.' || mb.len() < 3 {
                return false;
            }
            let frac = &mb[2..];
            if !frac.iter().all(u8::is_ascii_digit) || *frac.last().unwrap() == b'0' {
                return false;
            }
        }
        let (sign, digits) = if let Some(d) = exp.strip_prefix('+') {
            ('+', d)
        } else if let Some(d) = exp.strip_prefix('-') {
            ('-', d)
        } else {
            return false;
        };
        let db = digits.as_bytes();
        if db.is_empty() || !(b'1'..=b'9').contains(&db[0]) || !db.iter().all(u8::is_ascii_digit) {
            return false;
        }
        let val: u64 = digits.parse().unwrap_or(0);
        match sign {
            '+' => val >= 7,
            '-' => val >= 5,
            _ => false,
        }
    }

    fn is_canon_pos(s: &str) -> bool {
        is_canon_pos_fixed(s) || is_canon_pos_sci(s)
    }

    fn is_canon_nonneg(s: &str) -> bool {
        s == "0" || is_canon_pos(s)
    }

    fn is_canon_num(s: &str) -> bool {
        if s == "0" {
            return true;
        }
        match s.strip_prefix('-') {
            Some(pos) => is_canon_pos(pos),
            None => is_canon_pos(s),
        }
    }

    fn is_canon_real_field9(s: &str) -> bool {
        let Some((mid, rad)) = s.split_once(" +/- ") else {
            return false;
        };
        is_canon_num(mid) && is_canon_nonneg(rad)
    }

    fn is_canon_complex_field9(s: &str) -> bool {
        let Some(inner) = s.strip_prefix('(').and_then(|t| t.strip_suffix(')')) else {
            return false;
        };
        let Some((re, im)) = inner.split_once(", ") else {
            return false;
        };
        is_canon_real_field9(re) && is_canon_real_field9(im)
    }

    // 1. Live `ball` command outputs satisfy canonical field-9 grammar and expected values.
    let real_vectors: [(&str, &str, &str, &str); 8] = [
        ("53", "3/2", "3/2", "1.5 +/- 0"),
        ("53", "0", "0", "0 +/- 0"),
        ("34", "-1", "2", "0.5 +/- 1.5"),
        ("53", "-1", "1 + 1/2^80", "0 +/- 1.1"), // cross-zero zero absorption
        ("16", "1/10000", "1/10000", "0.0001 +/- 1.7e-9"),
        ("20", "1000000", "1000000", "1000000 +/- 0"),
        ("24", "10000000", "10000000", "1e+7 +/- 0"),
        ("16", "-1/4", "1/4", "0 +/- 0.25"),
    ];
    for (bits, lo, hi, expected_f9) in real_vectors {
        let mut c = context(Limits::new().with_max_work(10_000_000));
        let req = Request::new("ball", "", bits)
            .with_operand("real_lower", lo)
            .with_operand("real_upper", hi);
        let out = execute(&req, &mut c);
        let line = String::from_utf8(serialize(&out, &mut c).unwrap()).unwrap();
        let fields: Vec<&str> = line.trim_end_matches('\n').split('\t').collect();
        assert_eq!(fields.len(), 9, "{line}");
        assert!(
            is_canon_real_field9(fields[8]),
            "non-canonical: {}",
            fields[8]
        );
        assert_eq!(fields[8], expected_f9, "ball({bits}, {lo}, {hi})");
    }

    // Complex ball with zero imaginary still emits unconditional parenthesized pair.
    let mut c = context(Limits::new());
    let cb_out = execute(
        &Request::new("ball", "", "53")
            .with_operand("real_lower", "3/2")
            .with_operand("real_upper", "3/2")
            .with_operand("imag_lower", "0")
            .with_operand("imag_upper", "0"),
        &mut c,
    );
    let cb_line = String::from_utf8(serialize(&cb_out, &mut c).unwrap()).unwrap();
    let cb_fields: Vec<&str> = cb_line.trim_end_matches('\n').split('\t').collect();
    assert_eq!(cb_fields.len(), 9);
    assert_eq!(cb_fields[8], "(1.5 +/- 0, 0 +/- 0)");
    assert!(is_canon_complex_field9(cb_fields[8]));

    // 2. All 15 illegal real field-9 forms and illegal complex forms are rejected.
    for bad in [
        "-0 +/- 0",
        "0.0 +/- 0",
        "0.10 +/- 0",
        "0.0010 +/- 0",
        "0x1 +/- 0",
        "1.50 +/- 0",
        "100e+0 +/- 0",
        "1e+2 +/- 0",
        "1e+06 +/- 0",
        "1.0e+7 +/- 0",
        "1e-4 +/- 0",
        "0.00001 +/- 0",
        "10000000 +/- 0",
        "1 +/- -0.1",
        "1 +/- 0.0",
    ] {
        assert!(!is_canon_real_field9(bad), "should reject {bad:?}");
    }
    for bad_complex in [
        "1.5 +/- 0",
        "(1.5 +/- 0)",
        "(-0 +/- 0, 0 +/- 0)",
        "(1.5 +/- 0, 0 +/- -1)",
        "(1.50 +/- 0, 0 +/- 0)",
    ] {
        assert!(
            !is_canon_complex_field9(bad_complex),
            "should reject {bad_complex:?}"
        );
    }
}

#[test]
fn numerical_commands_six_representative_resource_boundary_inputs() {
    let nested_limit = nested_frames();
    let max_fallback_bytes = 1_417_usize;

    let nested_tol = format!("{}1/100000{}", "1/100000+(".repeat(40), ")".repeat(40));
    let nested_sum = format!("{}1/3{}", "1+(".repeat(40), ")".repeat(40));

    let inputs: [(&str, Request, &str); 6] = [
        (
            "rb_precision_arity7",
            Request::new("precision", "", "40")
                .with_operand("rounding", "nearest")
                .with_operand("abs_tolerance", "1/1000")
                .with_operand("rel_tolerance", "1/10000")
                .with_operand("initial_guard_bits", "12")
                .with_operand("max_guard_bits", "48")
                .with_operand("max_iterations", "250"),
            "precision",
        ),
        (
            "rb_precision_nested_tolerance",
            Request::new("precision", "", "32")
                .with_operand("rounding", "down")
                .with_operand("abs_tolerance", &nested_tol)
                .with_operand("rel_tolerance", "1/10000"),
            "precision",
        ),
        (
            "rb_ball_real",
            Request::new("ball", "", "64")
                .with_operand("real_lower", "1/3")
                .with_operand("real_upper", "2/3"),
            "real-ball",
        ),
        (
            "rb_ball_complex",
            Request::new("ball", "", "53")
                .with_operand("real_lower", "-5/7")
                .with_operand("real_upper", "11/13")
                .with_operand("imag_lower", "-3/11")
                .with_operand("imag_upper", "17/19"),
            "complex-ball",
        ),
        (
            "rb_round_large_power",
            Request::new("round", "", "(2^40 + 1)/(2^40 - 1)")
                .with_operand("bits", "32")
                .with_operand("rounding", "nearest"),
            "rounded-real",
        ),
        (
            "rb_round_nested_sum",
            Request::new("round", "", &nested_sum)
                .with_operand("bits", "16")
                .with_operand("rounding", "up"),
            "rounded-real",
        ),
    ];

    let check_rollback_and_fallback =
        |label: &str, outcome: &Outcome, ctx: &Context, held: Storage| {
            assert_eq!(ctx.retained(), held, "{label}: leaked retained storage");
            assert_eq!(ctx.open_frames(), 0, "{label}: leaked open frames");
            if let Err(err) = outcome.result() {
                assert!(
                    err.frames().len().saturating_sub(1) <= nested_limit,
                    "{label}: nested frames exceeded {nested_limit}: {:?}",
                    err.frames()
                );
                let mut fb_ctx = context(Limits::new());
                let fb = serialize(outcome, &mut fb_ctx)
                    .unwrap_or_else(|e| panic!("{label}: fallback serialize failed: {e:?}"));
                assert!(
                    fb.len() <= max_fallback_bytes,
                    "{label}: fallback line {} > {max_fallback_bytes}",
                    fb.len()
                );
                assert!(fb.is_ascii(), "{label}: non-ASCII fallback line");
                assert_eq!(fb_ctx.retained(), Storage::ZERO);
                assert_eq!(fb_ctx.open_frames(), 0);
            }
        };

    for (id, req, expected_kind) in &inputs {
        // 1. Baseline deterministic execution and serialization.
        let mut ctx1 = context(Limits::new().with_max_work(5_000_000));
        let out1 = execute(req, &mut ctx1);
        assert!(
            out1.result().is_ok(),
            "{id}: baseline failed: {:?}",
            out1.result()
        );
        let exec_work = ctx1.work_used();
        assert!(exec_work > 0, "{id}: baseline must charge work");
        assert_eq!(ctx1.retained(), Storage::ZERO, "{id}");
        assert_eq!(ctx1.open_frames(), 0, "{id}");

        let mut ser_ctx1 = context(Limits::new().with_max_work(5_000_000));
        let bytes1 = serialize(&out1, &mut ser_ctx1).unwrap();
        let ser_work = ser_ctx1.work_used();
        let line_len = bytes1.len() as u64;
        assert_eq!(ser_ctx1.retained(), Storage::ZERO, "{id}");
        assert_eq!(ser_ctx1.open_frames(), 0, "{id}");

        let line1 = std::str::from_utf8(&bytes1).unwrap();
        let cols: Vec<&str> = line1.trim_end_matches('\n').split('\t').collect();
        assert_eq!(cols[0], "answer", "{id}: {line1}");
        assert_eq!(cols[4], *expected_kind, "{id}: {line1}");

        let mut ctx2 = context(Limits::new().with_max_work(5_000_000));
        let out2 = execute(req, &mut ctx2);
        let mut ser_ctx2 = context(Limits::new().with_max_work(5_000_000));
        let bytes2 = serialize(&out2, &mut ser_ctx2).unwrap();
        assert_eq!(bytes1, bytes2, "{id}: non-deterministic output");

        // 2. Work limit boundary (0 and exec_work - 1) with pre-held storage rollback.
        for cap in [0_u64, exec_work.saturating_sub(1)] {
            let mut c = context(Limits::new().with_max_work(cap));
            let _hold = c.reserve(Storage::new(2, 16)).unwrap();
            let held = c.retained();
            let out = execute(req, &mut c);
            let err = out.result().as_ref().unwrap_err();
            assert_eq!(err.kind(), ErrorKind::ResourceLimit, "{id} max_work={cap}");
            assert_eq!(
                err.exceeded().unwrap().id(),
                &LimitId::Field(LimitField::Work),
                "{id} max_work={cap}"
            );
            check_rollback_and_fallback(id, &out, &c, held);
        }

        // 3. Serialize work limit boundary (for ball/complex-ball field-9 scratch work).
        if ser_work > 0 {
            let mut s = context(Limits::new().with_max_work(ser_work - 1));
            let err = serialize(&out1, &mut s).unwrap_err();
            assert_eq!(err.kind(), ErrorKind::ResourceLimit, "{id} ser_work");
            assert_eq!(
                err.exceeded().unwrap().id(),
                &LimitId::Field(LimitField::Work),
                "{id} ser_work"
            );
            assert_eq!(s.retained(), Storage::ZERO, "{id} ser_work");
            assert_eq!(s.open_frames(), 0, "{id} ser_work");
        }

        // 4. Input-byte limit boundary.
        let mut in_ctx = context(Limits::new().with_max_input_bytes(1));
        let _hold = in_ctx.reserve(Storage::new(1, 8)).unwrap();
        let held = in_ctx.retained();
        let in_out = execute(req, &mut in_ctx);
        let in_err = in_out.result().as_ref().unwrap_err();
        assert_eq!(in_err.kind(), ErrorKind::ResourceLimit, "{id} input_bytes");
        assert_eq!(
            in_err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::InputBytes),
            "{id} input_bytes"
        );
        check_rollback_and_fallback(id, &in_out, &in_ctx, held);

        // 5. Output-byte limit boundary (0, len/2, len-1) -> no partial output.
        for cap in [0_u64, line_len / 2, line_len.saturating_sub(1)] {
            let mut out_ctx = context(
                Limits::new()
                    .with_max_work(5_000_000)
                    .with_max_output_bytes(cap),
            );
            let err = serialize(&out1, &mut out_ctx).unwrap_err();
            assert_eq!(err.kind(), ErrorKind::ResourceLimit, "{id} out_cap={cap}");
            assert_eq!(
                err.exceeded().unwrap().id(),
                &LimitId::Field(LimitField::OutputBytes),
                "{id} out_cap={cap}"
            );
            assert_eq!(out_ctx.retained(), Storage::ZERO, "{id} out_cap={cap}");
            assert_eq!(out_ctx.open_frames(), 0, "{id} out_cap={cap}");
        }

        // 6. Pre-cancellation -> deterministic Cancelled with clean rollback.
        let flag = CancelFlag::new();
        flag.cancel();
        let mut can_ctx = Context::new(Limits::new().with_max_work(5_000_000), flag);
        let _hold = can_ctx.reserve(Storage::new(2, 16)).unwrap();
        let held = can_ctx.retained();
        let can_out = execute(req, &mut can_ctx);
        assert_eq!(
            can_out.result().as_ref().unwrap_err().kind(),
            ErrorKind::Cancelled,
            "{id} cancelled"
        );
        check_rollback_and_fallback(id, &can_out, &can_ctx, held);
    }

    // Targeted depth, node, storage, and integer-bit limit checks on the representative inputs.
    for &(idx, expected_op_idx) in &[(1_usize, 2_u64), (5_usize, 0_u64)] {
        let (id, req, _) = &inputs[idx];
        let mut depth_ctx = context(Limits::new().with_max_depth(16));
        let depth_out = execute(req, &mut depth_ctx);
        let depth_err = depth_out.result().as_ref().unwrap_err();
        assert_eq!(depth_err.kind(), ErrorKind::ResourceLimit, "{id} depth");
        assert_eq!(
            depth_err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Depth),
            "{id} depth"
        );
        assert_eq!(
            depth_err.frames()[0].operand_index(),
            expected_op_idx,
            "{id} depth frame"
        );
        check_rollback_and_fallback(id, &depth_out, &depth_ctx, Storage::ZERO);

        let mut nodes_ctx = context(Limits::new().with_max_nodes(8));
        let nodes_out = execute(req, &mut nodes_ctx);
        let nodes_err = nodes_out.result().as_ref().unwrap_err();
        assert_eq!(nodes_err.kind(), ErrorKind::ResourceLimit, "{id} nodes");
        assert_eq!(
            nodes_err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Nodes),
            "{id} nodes"
        );
        check_rollback_and_fallback(id, &nodes_out, &nodes_ctx, Storage::ZERO);
    }

    for idx in [1_usize, 2, 3, 4, 5] {
        let (id, req, _) = &inputs[idx];
        let mut stor_ctx = context(Limits::new().with_max_storage_bytes(1));
        let stor_out = execute(req, &mut stor_ctx);
        let stor_err = stor_out.result().as_ref().unwrap_err();
        assert_eq!(stor_err.kind(), ErrorKind::ResourceLimit, "{id} storage");
        assert_eq!(
            stor_err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::StorageBytes),
            "{id} storage"
        );
        check_rollback_and_fallback(id, &stor_out, &stor_ctx, Storage::ZERO);
    }

    // Input 5 (`round` of `(2^40 + 1)/(2^40 - 1)`) hits `max_integer_bits = 32`.
    let (id, req, _) = &inputs[4];
    let mut bits_ctx = context(Limits::new().with_max_integer_bits(32));
    let bits_out = execute(req, &mut bits_ctx);
    let bits_err = bits_out.result().as_ref().unwrap_err();
    assert_eq!(bits_err.kind(), ErrorKind::ResourceLimit, "{id} int_bits");
    assert_eq!(
        bits_err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::IntegerBits),
        "{id} int_bits"
    );
    assert_eq!(
        bits_err.frames()[0].operand_index(),
        0,
        "{id} int_bits frame"
    );
    check_rollback_and_fallback(id, &bits_out, &bits_ctx, Storage::ZERO);
}

/// Pure-rational parser for a canonical field-9 decimal/scientific token
/// (`0`, `-1.25`, `1e-50`, `3.14159265`, etc.) with zero floating point.
fn parse_field9_decimal_rational(token: &str, ctx: &mut Context) -> kalyx::number::Rational {
    use kalyx::number::Rational;
    if token == "0" {
        return Rational::from(0_i64);
    }
    let (neg, rest) = match token.strip_prefix('-') {
        Some(r) => (true, r),
        None => (false, token),
    };
    let (mantissa, exp10): (&str, i64) = match rest.split_once('e') {
        Some((m, e_str)) => (m, e_str.parse::<i64>().expect("valid exponent")),
        None => (rest, 0),
    };
    let (whole, frac) = match mantissa.split_once('.') {
        Some((w, f)) => (w, f),
        None => (mantissa, ""),
    };
    let combined = format!("{whole}{frac}");
    let base = Rational::parse_decimal(&combined, ctx).expect("decimal integer");
    let total_exp = exp10 - (frac.len() as i64);
    let scaled = if total_exp == 0 {
        base
    } else {
        let p = Rational::from(10_i64).power(total_exp, ctx).unwrap();
        base.multiply(&p, ctx).unwrap()
    };
    if neg {
        scaled.negate(ctx).unwrap()
    } else {
        scaled
    }
}

fn is_canonical_field9_number(s: &str) -> bool {
    if s == "0" {
        return true;
    }
    let pos = s.strip_prefix('-').unwrap_or(s);
    if let Some((mant, exp)) = pos.split_once('e') {
        let mb = mant.as_bytes();
        if mb.is_empty() || !(b'1'..=b'9').contains(&mb[0]) {
            return false;
        }
        if mb.len() > 1 {
            if mb[1] != b'.' || mb.len() < 3 {
                return false;
            }
            let frac = &mb[2..];
            if !frac.iter().all(u8::is_ascii_digit) || *frac.last().unwrap() == b'0' {
                return false;
            }
        }
        let (sign, digits) = if let Some(d) = exp.strip_prefix('+') {
            ('+', d)
        } else if let Some(d) = exp.strip_prefix('-') {
            ('-', d)
        } else {
            return false;
        };
        let db = digits.as_bytes();
        if db.is_empty() || !(b'1'..=b'9').contains(&db[0]) || !db.iter().all(u8::is_ascii_digit) {
            return false;
        }
        let val: u64 = digits.parse().unwrap_or(0);
        return match sign {
            '+' => val >= 7,
            '-' => val >= 5,
            _ => false,
        };
    }
    if let Some(rest) = pos.strip_prefix("0.") {
        let bytes = rest.as_bytes();
        if bytes.is_empty()
            || !bytes.iter().all(u8::is_ascii_digit)
            || *bytes.last().unwrap() == b'0'
        {
            return false;
        }
        let leading_zeros = bytes.iter().take_while(|&&b| b == b'0').count();
        return leading_zeros <= 3 && leading_zeros < bytes.len();
    }
    let (int_part, frac_part) = match pos.split_once('.') {
        Some((a, b)) => (a, Some(b)),
        None => (pos, None),
    };
    let ib = int_part.as_bytes();
    if ib.is_empty()
        || ib.len() > 7
        || !(b'1'..=b'9').contains(&ib[0])
        || !ib.iter().all(u8::is_ascii_digit)
    {
        return false;
    }
    if let Some(fb) = frac_part.map(str::as_bytes)
        && (fb.is_empty() || !fb.iter().all(u8::is_ascii_digit) || *fb.last().unwrap() == b'0')
    {
        return false;
    }
    true
}

fn is_canonical_field9_real(s: &str) -> bool {
    let Some((mid, rad)) = s.split_once(" +/- ") else {
        return false;
    };
    is_canonical_field9_number(mid) && !rad.starts_with('-') && is_canonical_field9_number(rad)
}

fn is_canonical_field9_complex(s: &str) -> bool {
    let Some(inner) = s.strip_prefix('(').and_then(|t| t.strip_suffix(')')) else {
        return false;
    };
    let Some((re, im)) = inner.split_once(", ") else {
        return false;
    };
    is_canonical_field9_real(re) && is_canonical_field9_real(im)
}

#[test]
fn approx_positive_arities_worked_examples_and_determinism() {
    use std::cmp::Ordering;

    // 14 end-to-end `approx` examples covering real & complex results, arities
    // 3, 4, and 5, exact rationals, transcendental/algebraic expressions,
    // `NAME = EXPR` bindings, and real/complex ball bindings.
    let real_examples: [(&str, Request, u32, Option<&str>); 11] = [
        (
            "exact-3/2",
            Request::new("approx", "", "3/2")
                .with_operand("precision", "53")
                .with_operand("scope", "-"),
            53,
            Some("1.5 +/- 0"),
        ),
        (
            "exact-zero",
            Request::new("approx", "", "0")
                .with_operand("precision", "53")
                .with_operand("scope", "-"),
            53,
            Some("0 +/- 0"),
        ),
        (
            "exact-1/10000",
            Request::new("approx", "", "1/10000")
                .with_operand("precision", "16")
                .with_operand("scope", "-"),
            16,
            None,
        ),
        (
            "exact-1000000",
            Request::new("approx", "", "1000000")
                .with_operand("precision", "20")
                .with_operand("scope", "-"),
            20,
            Some("1000000 +/- 0"),
        ),
        (
            "exact-10000000",
            Request::new("approx", "", "10000000")
                .with_operand("precision", "24")
                .with_operand("scope", "-"),
            24,
            Some("1e+7 +/- 0"),
        ),
        (
            "pi-40",
            Request::new("approx", "", "pi")
                .with_operand("precision", "40")
                .with_operand("scope", "-"),
            40,
            None,
        ),
        (
            "sqrt-2-53",
            Request::new("approx", "", "sqrt(2)")
                .with_operand("precision", "53")
                .with_operand("scope", "-"),
            53,
            None,
        ),
        (
            "neg-ln-2-40",
            Request::new("approx", "", "-log(2)")
                .with_operand("precision", "40")
                .with_operand("scope", "-"),
            40,
            None,
        ),
        (
            "bound-expr-arity-4",
            Request::new("approx", "", "sin(x) + cos(x)")
                .with_operand("precision", "32")
                .with_operand("scope", "x: positive")
                .with_operand("binding", "x = 1/2"),
            32,
            None,
        ),
        (
            "bound-two-vars-arity-5",
            Request::new("approx", "", "exp(a) + rootn(b, 3)")
                .with_operand("precision", "32")
                .with_operand("scope", "a: real, b: positive")
                .with_operand("binding", "a = 0")
                .with_operand("binding", "b = 8"),
            32,
            Some("3 +/- 0"),
        ),
        (
            "bound-cross-zero-ball-zero-absorption",
            Request::new("approx", "", "x")
                .with_operand(
                    "precision",
                    "bits: 53; rounding: nearest; abs: 3; rel: 0; guards: 0..0; iterations: 100",
                )
                .with_operand("scope", "-")
                .with_operand("binding", "x = [-1, 1 + 1/10^20]"),
            53,
            Some("0 +/- 1.1"),
        ),
    ];

    let limits = Limits::new().with_max_work(50_000_000);
    for (label, req, expected_bits, exact_f9) in &real_examples {
        let mut c1 = context(limits);
        let out1 = execute(req, &mut c1);
        let work1 = c1.work_used();
        let bytes1 = serialize(&out1, &mut c1).unwrap();

        let mut c2 = context(limits);
        let out2 = execute(req, &mut c2);
        let work2 = c2.work_used();
        let bytes2 = serialize(&out2, &mut c2).unwrap();

        // Determinism: 2 identical runs produce identical work and line bytes.
        assert_eq!(work1, work2, "{label}: deterministic execute work");
        assert_eq!(bytes1, bytes2, "{label}: deterministic serialized bytes");

        let line = String::from_utf8(bytes1).unwrap();
        let fields: Vec<&str> = line.trim_end_matches('\n').split('\t').collect();
        assert_eq!(fields.len(), 9, "{label}: {line}");
        assert_eq!(fields[0], "answer", "{label}");
        assert_eq!(fields[4], "real-ball", "{label}");
        assert!(
            fields[5].contains("; guarantee: certified; bits: "),
            "{label}: {}",
            fields[5]
        );
        assert!(
            fields[5].ends_with("; method: evaluation"),
            "{label}: {}",
            fields[5]
        );
        assert_eq!(fields[6], "-", "{label}");
        assert_eq!(fields[7], "-", "{label}");
        assert!(
            is_canonical_field9_real(fields[8]),
            "{label}: non-canonical field 9: {}",
            fields[8]
        );
        if let Some(expected) = exact_f9 {
            assert_eq!(fields[8], *expected, "{label}");
        }

        // Strict pure-rational containment: [M - R, M + R] >= [lo, hi].
        let Ok(Settled::Value(Answer::RealBall(ans))) = out1.result() else {
            panic!("{label}: expected Answer::RealBall");
        };
        assert_eq!(ans.guarantee(), kalyx::Guarantee::Certified, "{label}");
        assert_eq!(ans.bits(), *expected_bits, "{label}");
        assert_eq!(ans.method(), kalyx::numerical::NumericMethod::Evaluation);
        let (mid_s, rad_s) = fields[8].split_once(" +/- ").unwrap();
        let mut vc = context(limits);
        let mid = parse_field9_decimal_rational(mid_s, &mut vc);
        let rad = parse_field9_decimal_rational(rad_s, &mut vc);
        let m_minus_r = mid.subtract(&rad, &mut vc).unwrap();
        let m_plus_r = mid.add(&rad, &mut vc).unwrap();
        assert!(
            !matches!(
                m_minus_r.compare(ans.ball().lower(), &mut vc).unwrap(),
                Ordering::Greater
            ),
            "{label}: M - R must be <= lo"
        );
        assert!(
            !matches!(
                m_plus_r.compare(ans.ball().upper(), &mut vc).unwrap(),
                Ordering::Less
            ),
            "{label}: M + R must be >= hi"
        );
    }

    // 3 complex `approx` examples (including complex ball literal binding).
    let complex_examples: [(&str, Request, Option<&str>); 3] = [
        (
            "complex-sqrt-neg-4",
            Request::new("approx", "", "sqrt(-4)")
                .with_operand("precision", "40")
                .with_operand("scope", "-"),
            Some("(0 +/- 0, 2 +/- 0)"),
        ),
        (
            "complex-pi-times-i",
            Request::new("approx", "", "pi*i")
                .with_operand("precision", "30")
                .with_operand("scope", "-"),
            None,
        ),
        (
            "complex-ball-binding",
            Request::new("approx", "", "z + 1")
                .with_operand(
                    "precision",
                    "bits: 24; rounding: nearest; abs: 1; rel: 0; guards: 0..0; iterations: 100",
                )
                .with_operand("scope", "-")
                .with_operand("binding", "z = ([1/2, 1/2], [3/2, 3/2])"),
            Some("(1.5 +/- 0, 1.5 +/- 0)"),
        ),
    ];
    for (label, req, exact_f9) in &complex_examples {
        let mut c1 = context(limits);
        let out1 = execute(req, &mut c1);
        let bytes1 = serialize(&out1, &mut c1).unwrap();
        let mut c2 = context(limits);
        let out2 = execute(req, &mut c2);
        let bytes2 = serialize(&out2, &mut c2).unwrap();
        assert_eq!(bytes1, bytes2, "{label}: deterministic bytes");
        let line = String::from_utf8(bytes1).unwrap();
        let fields: Vec<&str> = line.trim_end_matches('\n').split('\t').collect();
        assert_eq!(fields.len(), 9, "{label}: {line}");
        assert_eq!(fields[4], "complex-ball", "{label}");
        assert!(fields[5].ends_with("; method: evaluation"), "{label}");
        assert!(
            is_canonical_field9_complex(fields[8]),
            "{label}: non-canonical complex field 9: {}",
            fields[8]
        );
        if let Some(expected) = exact_f9 {
            assert_eq!(fields[8], *expected, "{label}");
        }
    }
}

#[test]
fn approx_negative_vectors_invalid_binding_invalid_interval_outside_domain() {
    let cases: [(&str, Request, FaultKind); 11] = [
        (
            "missing-equals-binding",
            Request::new("approx", "", "x")
                .with_operand("precision", "32")
                .with_operand("scope", "-")
                .with_operand("binding", "x"),
            FaultKind::InvalidBinding,
        ),
        (
            "duplicate-binding",
            Request::new("approx", "", "x")
                .with_operand("precision", "32")
                .with_operand("scope", "-")
                .with_operand("binding", "x = 1")
                .with_operand("binding", "x = 2"),
            FaultKind::InvalidBinding,
        ),
        (
            "reserved-name-binding",
            Request::new("approx", "", "pi")
                .with_operand("precision", "32")
                .with_operand("scope", "-")
                .with_operand("binding", "pi = 3"),
            FaultKind::InvalidBinding,
        ),
        (
            "malformed-ball-binding",
            Request::new("approx", "", "x")
                .with_operand("precision", "32")
                .with_operand("scope", "-")
                .with_operand("binding", "x = [1]"),
            FaultKind::InvalidBinding,
        ),
        (
            "reversed-real-ball-binding",
            Request::new("approx", "", "x")
                .with_operand("precision", "32")
                .with_operand("scope", "-")
                .with_operand("binding", "x = [2, 1]"),
            FaultKind::InvalidInterval,
        ),
        (
            "reversed-complex-ball-binding",
            Request::new("approx", "", "z")
                .with_operand("precision", "32")
                .with_operand("scope", "-")
                .with_operand("binding", "z = ([0, 1], [3, 1])"),
            FaultKind::InvalidInterval,
        ),
        (
            "point-violates-scope-assumption",
            Request::new("approx", "", "x")
                .with_operand("precision", "32")
                .with_operand("scope", "x: positive")
                .with_operand("binding", "x = -1"),
            FaultKind::OutsideDomain,
        ),
        (
            "absorbed-term-still-enforces-scope",
            Request::new("approx", "", "0*x")
                .with_operand("precision", "32")
                .with_operand("scope", "x: positive")
                .with_operand("binding", "x = -1"),
            FaultKind::OutsideDomain,
        ),
        (
            "asin-outside-real-domain",
            Request::new("approx", "", "asin(x)")
                .with_operand("precision", "32")
                .with_operand("scope", "-")
                .with_operand("binding", "x = 2"),
            FaultKind::OutsideDomain,
        ),
        (
            "asin-non-real-argument",
            Request::new("approx", "", "asin(i)")
                .with_operand("precision", "32")
                .with_operand("scope", "-"),
            FaultKind::OutsideDomain,
        ),
        (
            "unbound-symbol",
            Request::new("approx", "", "x + 1")
                .with_operand("precision", "32")
                .with_operand("scope", "-"),
            FaultKind::UnknownSymbol,
        ),
    ];

    for (label, req, expected_fault) in cases {
        let mut c = context(Limits::new().with_max_work(5_000_000));
        let out = execute(&req, &mut c);
        let err = out
            .result()
            .as_ref()
            .expect_err(&format!("{label}: expected error"));
        assert_eq!(err.kind(), ErrorKind::Fault(expected_fault), "{label}");
        let line = serialize(&out, &mut c).unwrap();
        assert!(
            line.starts_with(b"error\t") || line.starts_with(b"error-at\t"),
            "{label}"
        );
    }
}

// The display text of a `precision` value holds two rational numbers, which
// the grammar reads. A span in one of them counts bytes of the whole operand,
// not of the number, and the span of a part that no number is read from is the
// whole text without the white space around it.
#[test]
fn approx_precision_text_errors_have_spans_in_the_operand() {
    let syntax = ErrorKind::Fault(FaultKind::Syntax);
    let division = ErrorKind::Fault(FaultKind::DivisionByZero);
    let text = |abs: &str, rel: &str| {
        format!("bits: 53; rounding: nearest; abs:{abs}; rel:{rel}; guards: 8..16; iterations: 9")
    };
    let spaced = "  bits: 53;  rounding: nearest ; abs:   1 + ; rel: 0; guards: 8..16; \
                  iterations: 9 ";
    let deep = Limits::new().with_max_depth(3);
    let cases = [
        (text(" 1/0", " 0"), Limits::new(), division, Some((34, 37))),
        (text(" 0", " 1/0"), Limits::new(), division, Some((42, 45))),
        (text(" @", " 0"), Limits::new(), syntax, Some((34, 35))),
        (text(" 0", " @"), Limits::new(), syntax, Some((42, 43))),
        // The white space before the number is one character of three bytes.
        (
            text("\u{3000}1/0", " 0"),
            Limits::new(),
            division,
            Some((36, 39)),
        ),
        (text(" ", " 0"), Limits::new(), syntax, Some((33, 33))),
        (text(" 0", " "), Limits::new(), syntax, Some((41, 41))),
        (spaced.to_owned(), Limits::new(), syntax, Some((43, 43))),
        (
            text(" ((((1))))", " 0"),
            deep,
            ErrorKind::ResourceLimit,
            Some((36, 37)),
        ),
        (
            text(" x", " 0"),
            Limits::new(),
            ErrorKind::Fault(FaultKind::UnknownSymbol),
            None,
        ),
        (
            text(" 0", " x"),
            Limits::new(),
            ErrorKind::Fault(FaultKind::UnknownSymbol),
            None,
        ),
        (
            " bits: zz; rounding: nearest; abs: 1; rel: 0; guards: 8..16; iterations: 9".to_owned(),
            Limits::new(),
            syntax,
            Some((1, 74)),
        ),
    ];
    for (precision, limits, kind, span) in cases {
        let request = Request::new("approx", "", "1")
            .with_operand("precision", &precision)
            .with_operand("scope", "-");
        let (outcome, _) = run(&request, limits);
        let e = error(&outcome);
        assert_eq!(e.kind(), kind, "{precision:?}");
        let expected = span.and_then(|(start, end)| Span::new(start, end));
        assert_eq!(e.span(), expected, "{precision:?}");
        assert_eq!(frames(e), [("approx", 1)], "{precision:?}");
        let text = line(&outcome);
        let found = fields(&text);
        let written = span.map_or("-".to_owned(), |(start, end)| format!("{start}..{end}"));
        assert_eq!(
            (found[0], found[5], found[11]),
            ("error-at", written.as_str(), "1"),
            "{precision:?}"
        );
    }
}

#[test]
fn approx_non_converged_states_settle_to_five_field_state_lines() {
    let cases: [(&str, Request, kalyx::MathState, &str); 3] = [
        (
            "wide-input-not-converged",
            Request::new("approx", "", "x")
                .with_operand(
                    "precision",
                    "bits: 30; rounding: nearest; abs: 1/1000000; rel: 1/1000000; guards: 0..32; iterations: 100",
                )
                .with_operand("scope", "-")
                .with_operand("binding", "x = [1, 2]"),
            kalyx::MathState::NotConverged,
            "NotConverged",
        ),
        (
            "pole-straddling-undecided",
            Request::new("approx", "", "1/(x - 3/2)")
                .with_operand(
                    "precision",
                    "bits: 30; rounding: nearest; abs: 1/1000000; rel: 1/1000000; guards: 0..32; iterations: 100",
                )
                .with_operand("scope", "-")
                .with_operand("binding", "x = [1, 2]"),
            kalyx::MathState::Undecided,
            "Undecided",
        ),
        (
            "low-series-cap-iteration-limit",
            Request::new("approx", "", "exp(1)")
                .with_operand(
                    "precision",
                    "bits: 40; rounding: nearest; abs: 1/1000000000000; rel: 0; guards: 16..16; iterations: 1",
                )
                .with_operand("scope", "-"),
            kalyx::MathState::IterationLimit,
            "IterationLimit",
        ),
    ];

    for (label, req, expected_state, expected_name) in cases {
        let mut c = context(Limits::new().with_max_work(50_000_000));
        let out = execute(&req, &mut c);
        assert_eq!(
            out.result().as_ref().unwrap().state(),
            Some(expected_state),
            "{label}"
        );
        let line = String::from_utf8(serialize(&out, &mut c).unwrap()).unwrap();
        let fields: Vec<&str> = line.trim_end_matches('\n').split('\t').collect();
        assert_eq!(fields.len(), 5, "{label}: {line}");
        assert_eq!(fields[0], "state", "{label}");
        assert_eq!(fields[4], expected_name, "{label}");
    }
}

#[test]
fn approx_field9_byte_bound_formula_and_live_upper_bounds() {
    // Pure-integer implementation of the output-byte bound formulas in docs/semantics.md.
    const C27: u128 = 301_029_995_663_981_195_213_738_894;
    const DEN27: u128 = 1_000_000_000_000_000_000_000_000_000;

    fn dig(n: u64) -> u64 {
        let mut count = 1_u64;
        let mut x = n / 10;
        while x > 0 {
            count += 1;
            x /= 10;
        }
        count
    }

    fn d_of_b(b: u32) -> u64 {
        let raw = (u128::from(b) * C27) / DEN27;
        if raw < 1 { 1 } else { raw as u64 }
    }

    fn d_dec(ell: u64) -> u64 {
        ((u128::from(ell) * C27) / DEN27) as u64 + 1
    }

    fn l_dec_real(d: u64, ell: u64) -> u64 {
        let e_m = ((u128::from(2 * ell + 1) * C27) / DEN27) as u64 + 2;
        let e_r = e_m + d + d_dec(ell) + 1;
        d + 14 + dig(e_m).max(3) + dig(e_r).max(2)
    }

    fn l_dec_complex(d: u64, ell: u64) -> u64 {
        4 + 2 * l_dec_real(d, ell)
    }

    fn l_line_real(d: u64, ell: u64) -> u64 {
        186 + 4 * d_dec(ell) + l_dec_real(d, ell)
    }

    fn l_line_complex(d: u64, ell: u64) -> u64 {
        201 + 8 * d_dec(ell) + l_dec_complex(d, ell)
    }

    // Check reference points from docs/semantics.md.
    assert_eq!(l_dec_real(d_of_b(53), 69), 34);
    assert_eq!(l_dec_complex(d_of_b(53), 69), 72);
    assert_eq!(l_line_real(d_of_b(53), 69), 304);
    assert_eq!(l_line_complex(d_of_b(53), 69), 441);

    assert_eq!(l_dec_real(d_of_b(4096), 4096), 1_255);
    assert_eq!(l_dec_complex(d_of_b(4096), 4096), 2_514);
    assert_eq!(l_line_real(d_of_b(4096), 4096), 6_377);
    assert_eq!(l_line_complex(d_of_b(4096), 4096), 12_587);
    assert!(l_line_complex(d_of_b(4096), 4096) <= 65_536);

    // Exact 65,536-byte crossover thresholds (b = ell = M).
    assert!(l_line_real(d_of_b(43_400), 43_400) <= 65_536);
    assert!(l_line_real(d_of_b(43_401), 43_401) > 65_536);
    assert!(l_line_complex(d_of_b(21_685), 21_685) <= 65_536);
    assert!(l_line_complex(d_of_b(21_686), 21_686) > 65_536);

    // Verify live `approx` outputs satisfy field-9 and full-line byte bounds,
    // and enforce the two-stage hard `max_output_bytes` ceiling.
    for (expr, bits, is_complex) in [
        ("pi", 30_u32, false),
        ("sqrt(2)", 53_u32, false),
        ("exp(1)", 128_u32, false),
        ("pi*i + exp(1)", 64_u32, true),
    ] {
        let mut c = context(Limits::new().with_max_work(100_000_000));
        let req = Request::new("approx", "", expr)
            .with_operand("precision", &bits.to_string())
            .with_operand("scope", "-");
        let out = execute(&req, &mut c);
        let bytes = serialize(&out, &mut c).unwrap();
        let text = std::str::from_utf8(&bytes).unwrap();
        let fields: Vec<&str> = text.trim_end_matches('\n').split('\t').collect();
        assert_eq!(fields.len(), 9);
        let ell = match out.result().as_ref().unwrap() {
            Settled::Value(Answer::RealBall(ans)) => ans
                .ball()
                .lower()
                .numerator()
                .bits()
                .max(ans.ball().lower().denominator().bits())
                .max(ans.ball().upper().numerator().bits())
                .max(ans.ball().upper().denominator().bits())
                .max(1),
            Settled::Value(Answer::ComplexBall(ans)) => ans
                .ball()
                .real()
                .lower()
                .numerator()
                .bits()
                .max(ans.ball().real().lower().denominator().bits())
                .max(ans.ball().real().upper().numerator().bits())
                .max(ans.ball().real().upper().denominator().bits())
                .max(ans.ball().imaginary().lower().numerator().bits())
                .max(ans.ball().imaginary().lower().denominator().bits())
                .max(ans.ball().imaginary().upper().numerator().bits())
                .max(ans.ball().imaginary().upper().denominator().bits())
                .max(1),
            other => panic!("unexpected outcome: {other:?}"),
        };
        let d = d_of_b(bits);
        let (max_f9, max_line) = if is_complex {
            (l_dec_complex(d, ell), l_line_complex(d, ell))
        } else {
            (l_dec_real(d, ell), l_line_real(d, ell))
        };
        assert!(
            (fields[8].len() as u64) <= max_f9,
            "{expr}@{bits}: field9 {} > {max_f9}",
            fields[8].len()
        );
        assert!(
            (bytes.len() as u64) <= max_line,
            "{expr}@{bits}: line {} > {max_line}",
            bytes.len()
        );

        // Two-stage hard bound: max_output_bytes = len - 1 rejects with zero partial output.
        let mut tight = context(
            Limits::new()
                .with_max_work(100_000_000)
                .with_max_output_bytes((bytes.len() as u64) - 1),
        );
        let err = serialize(&out, &mut tight).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::OutputBytes)
        );
    }

    // Extended complex field-9 negative forms (beyond the real-only negatives).
    for bad_complex in [
        "1.5 +/- 0",
        "(1.5 +/- 0)",
        "(1.5 +/- 0,0 +/- 0)",
        "(1.5 +/- 0 , 0 +/- 0)",
        "(-0 +/- 0, 0 +/- 0)",
        "(0 +/- 0, -0 +/- 0)",
        "(0.0 +/- 0, 0 +/- 0)",
        "(1.50 +/- 0, 0 +/- 0)",
        "(1 +/- 0.0, 0 +/- 0)",
        "(1 +/- 0, 0 +/- -1e-5)",
        "(1e+2 +/- 0, 0 +/- 0)",
        "(1 +/- 0, 0.00001 +/- 0)",
        "(1 +/- 0, 10000000 +/- 0)",
    ] {
        assert!(
            !is_canonical_field9_complex(bad_complex),
            "complex grammar must reject {bad_complex:?}"
        );
    }
}

#[test]
fn approx_six_representative_resource_boundary_inputs() {
    let nested_limit = nested_frames();
    let max_fallback_bytes = 1_417_usize;

    let handle = std::thread::Builder::new()
        .name("approx-rb-2mib".to_owned())
        .stack_size(2 * 1024 * 1024)
        .spawn(move || {
            let nested_expr = format!("{}1/3{}", "1+(".repeat(40), ")".repeat(40));

            let inputs: [(&str, Request, &str, &str); 6] = [
                (
                    "rb_approx_real_transcendental",
                    Request::new("approx", "", "sin(x) + cos(x)")
                        .with_operand("precision", "32")
                        .with_operand("scope", "x: positive")
                        .with_operand("binding", "x = 1/2"),
                    "answer",
                    "real-ball",
                ),
                (
                    "rb_approx_complex_root",
                    Request::new("approx", "", "sqrt(-4) + rootn(z, 3)")
                        .with_operand("precision", "32")
                        .with_operand("scope", "-")
                        .with_operand("binding", "z = -8"),
                    "answer",
                    "complex-ball",
                ),
                (
                    "rb_approx_nested_expr",
                    Request::new("approx", "", &nested_expr)
                        .with_operand("precision", "24")
                        .with_operand("scope", "-"),
                    "answer",
                    "real-ball",
                ),
                (
                    "rb_approx_two_bindings_ball",
                    Request::new("approx", "", "exp(a) + log(b)")
                        .with_operand("precision", "32")
                        .with_operand("scope", "a: real, b: positive")
                        .with_operand("binding", "a = 0")
                        .with_operand("binding", "b = [1, 1 + 1/1000000000000]"),
                    "answer",
                    "real-ball",
                ),
                (
                    "rb_approx_state_not_converged",
                    Request::new("approx", "", "x")
                        .with_operand(
                            "precision",
                            "bits: 30; rounding: nearest; abs: 1/1000000; rel: 1/1000000; guards: 0..16; iterations: 100",
                        )
                        .with_operand("scope", "-")
                        .with_operand("binding", "x = [1, 2]"),
                    "state",
                    "NotConverged",
                ),
                (
                    "rb_approx_large_power",
                    Request::new("approx", "", "(2^40 + 1)/(2^40 - 1)")
                        .with_operand("precision", "32")
                        .with_operand("scope", "-"),
                    "answer",
                    "real-ball",
                ),
            ];

            let check_rollback_and_fallback =
                |label: &str, outcome: &Outcome, ctx: &Context, held: Storage| {
                    assert_eq!(ctx.retained(), held, "{label}: leaked retained storage");
                    assert_eq!(ctx.open_frames(), 0, "{label}: leaked open frames");
                    if let Err(err) = outcome.result() {
                        assert!(
                            err.frames().len().saturating_sub(1) <= nested_limit,
                            "{label}: nested frames exceeded {nested_limit}: {:?}",
                            err.frames()
                        );
                        let mut fb_ctx = context(Limits::new());
                        let fb = serialize(outcome, &mut fb_ctx).unwrap_or_else(|e| {
                            panic!("{label}: fallback serialize failed: {e:?}")
                        });
                        assert!(
                            fb.len() <= max_fallback_bytes,
                            "{label}: fallback line {} > {max_fallback_bytes}",
                            fb.len()
                        );
                        assert!(fb.is_ascii(), "{label}: non-ASCII fallback line");
                        assert_eq!(fb_ctx.retained(), Storage::ZERO);
                        assert_eq!(fb_ctx.open_frames(), 0);
                    }
                };

            let ample = Limits::new().with_max_work(50_000_000);
            for (id, req, expected_tag, expected_kind) in &inputs {
                // 1. Baseline deterministic execution and serialization.
                let mut ctx1 = context(ample);
                let out1 = execute(req, &mut ctx1);
                assert!(
                    out1.result().is_ok(),
                    "{id}: baseline failed: {:?}",
                    out1.result()
                );
                let exec_work = ctx1.work_used();
                assert!(exec_work > 0, "{id}: baseline must charge work");
                assert_eq!(ctx1.retained(), Storage::ZERO, "{id}");
                assert_eq!(ctx1.open_frames(), 0, "{id}");

                let mut ser_ctx1 = context(ample);
                let bytes1 = serialize(&out1, &mut ser_ctx1).unwrap();
                let ser_work = ser_ctx1.work_used();
                let line_len = bytes1.len() as u64;
                assert_eq!(ser_ctx1.retained(), Storage::ZERO, "{id}");
                assert_eq!(ser_ctx1.open_frames(), 0, "{id}");

                let line1 = std::str::from_utf8(&bytes1).unwrap();
                let cols: Vec<&str> = line1.trim_end_matches('\n').split('\t').collect();
                assert_eq!(cols[0], *expected_tag, "{id}: {line1}");
                assert_eq!(cols[4], *expected_kind, "{id}: {line1}");

                let mut ctx2 = context(ample);
                let out2 = execute(req, &mut ctx2);
                let mut ser_ctx2 = context(ample);
                let bytes2 = serialize(&out2, &mut ser_ctx2).unwrap();
                assert_eq!(ctx1.work_used(), ctx2.work_used(), "{id}: work determinism");
                assert_eq!(bytes1, bytes2, "{id}: non-deterministic output");

                // 2. Work limit boundary (0 and exec_work - 1) with pre-held storage rollback.
                for cap in [0_u64, exec_work.saturating_sub(1)] {
                    let mut c = context(Limits::new().with_max_work(cap));
                    let _hold = c.reserve(Storage::new(2, 16)).unwrap();
                    let held = c.retained();
                    let out = execute(req, &mut c);
                    let err = out.result().as_ref().unwrap_err();
                    assert_eq!(err.kind(), ErrorKind::ResourceLimit, "{id} max_work={cap}");
                    assert_eq!(
                        err.exceeded().unwrap().id(),
                        &LimitId::Field(LimitField::Work),
                        "{id} max_work={cap}"
                    );
                    check_rollback_and_fallback(id, &out, &c, held);
                }

                // 3. Serialize work limit boundary.
                if ser_work > 0 {
                    let mut s = context(Limits::new().with_max_work(ser_work - 1));
                    let err = serialize(&out1, &mut s).unwrap_err();
                    assert_eq!(err.kind(), ErrorKind::ResourceLimit, "{id} ser_work");
                    assert_eq!(
                        err.exceeded().unwrap().id(),
                        &LimitId::Field(LimitField::Work),
                        "{id} ser_work"
                    );
                    assert_eq!(s.retained(), Storage::ZERO, "{id} ser_work");
                    assert_eq!(s.open_frames(), 0, "{id} ser_work");
                }

                // 4. Input-byte limit boundary.
                let mut in_ctx = context(Limits::new().with_max_input_bytes(1));
                let _hold = in_ctx.reserve(Storage::new(1, 8)).unwrap();
                let held = in_ctx.retained();
                let in_out = execute(req, &mut in_ctx);
                let in_err = in_out.result().as_ref().unwrap_err();
                assert_eq!(in_err.kind(), ErrorKind::ResourceLimit, "{id} input_bytes");
                assert_eq!(
                    in_err.exceeded().unwrap().id(),
                    &LimitId::Field(LimitField::InputBytes),
                    "{id} input_bytes"
                );
                check_rollback_and_fallback(id, &in_out, &in_ctx, held);

                // 5. Output-byte limit boundary (0, len/2, len-1) -> no partial output.
                for cap in [0_u64, line_len / 2, line_len.saturating_sub(1)] {
                    let mut out_ctx = context(ample.with_max_output_bytes(cap));
                    let err = serialize(&out1, &mut out_ctx).unwrap_err();
                    assert_eq!(err.kind(), ErrorKind::ResourceLimit, "{id} out_cap={cap}");
                    assert_eq!(
                        err.exceeded().unwrap().id(),
                        &LimitId::Field(LimitField::OutputBytes),
                        "{id} out_cap={cap}"
                    );
                    assert_eq!(out_ctx.retained(), Storage::ZERO, "{id} out_cap={cap}");
                    assert_eq!(out_ctx.open_frames(), 0, "{id} out_cap={cap}");
                }

                // 6. Pre-cancellation -> deterministic Cancelled with clean rollback.
                let flag = CancelFlag::new();
                flag.cancel();
                let mut can_ctx = Context::new(ample, flag);
                let _hold = can_ctx.reserve(Storage::new(2, 16)).unwrap();
                let held = can_ctx.retained();
                let can_out = execute(req, &mut can_ctx);
                assert_eq!(
                    can_out.result().as_ref().unwrap_err().kind(),
                    ErrorKind::Cancelled,
                    "{id} cancelled"
                );
                check_rollback_and_fallback(id, &can_out, &can_ctx, held);

                // 7. Fake-clock deadline -> deterministic DeadlineExceeded with clean rollback.
                let probe = CountingProbe::never();
                let clock = FakeClock::at(100);
                let mut dl_ctx = observed(ample, clock, &probe).with_deadline(100);
                let _hold = dl_ctx.reserve(Storage::new(2, 16)).unwrap();
                let held = dl_ctx.retained();
                let dl_out = execute(req, &mut dl_ctx);
                assert_eq!(
                    dl_out.result().as_ref().unwrap_err().kind(),
                    ErrorKind::DeadlineExceeded,
                    "{id} deadline"
                );
                check_rollback_and_fallback(id, &dl_out, &dl_ctx, held);
            }

            // Targeted depth, node, storage, and integer-bit limit checks.
            let (id, req, _, _) = &inputs[2];
            let mut depth_ctx = context(Limits::new().with_max_depth(16));
            let depth_out = execute(req, &mut depth_ctx);
            let depth_err = depth_out.result().as_ref().unwrap_err();
            assert_eq!(depth_err.kind(), ErrorKind::ResourceLimit, "{id} depth");
            assert_eq!(
                depth_err.exceeded().unwrap().id(),
                &LimitId::Field(LimitField::Depth),
                "{id} depth"
            );
            assert_eq!(depth_err.frames()[0].operand_index(), 0, "{id} depth frame");
            check_rollback_and_fallback(id, &depth_out, &depth_ctx, Storage::ZERO);

            let mut nodes_ctx = context(Limits::new().with_max_nodes(8));
            let nodes_out = execute(req, &mut nodes_ctx);
            let nodes_err = nodes_out.result().as_ref().unwrap_err();
            assert_eq!(nodes_err.kind(), ErrorKind::ResourceLimit, "{id} nodes");
            assert_eq!(
                nodes_err.exceeded().unwrap().id(),
                &LimitId::Field(LimitField::Nodes),
                "{id} nodes"
            );
            check_rollback_and_fallback(id, &nodes_out, &nodes_ctx, Storage::ZERO);

            for (id, req, _, _) in &inputs {
                let mut stor_ctx = context(Limits::new().with_max_storage_bytes(1));
                let stor_out = execute(req, &mut stor_ctx);
                let stor_err = stor_out.result().as_ref().unwrap_err();
                assert_eq!(stor_err.kind(), ErrorKind::ResourceLimit, "{id} storage");
                assert_eq!(
                    stor_err.exceeded().unwrap().id(),
                    &LimitId::Field(LimitField::StorageBytes),
                    "{id} storage"
                );
                check_rollback_and_fallback(id, &stor_out, &stor_ctx, Storage::ZERO);
            }

            let (id, req, _, _) = &inputs[5];
            let mut bits_ctx = context(Limits::new().with_max_integer_bits(32));
            let bits_out = execute(req, &mut bits_ctx);
            let bits_err = bits_out.result().as_ref().unwrap_err();
            assert_eq!(bits_err.kind(), ErrorKind::ResourceLimit, "{id} int_bits");
            assert_eq!(
                bits_err.exceeded().unwrap().id(),
                &LimitId::Field(LimitField::IntegerBits),
                "{id} int_bits"
            );
            check_rollback_and_fallback(id, &bits_out, &bits_ctx, Storage::ZERO);
        })
        .expect("spawn 2 MiB stack thread");

    handle
        .join()
        .expect("approx RB 2 MiB stack thread panicked");
}

/// What `approx` gives for one row of a table.
enum Expected {
    Point(u32),
    /// An enclosure of the number whose first digits these are.
    Near(&'static str),
    State(kalyx::MathState),
    Fault(FaultKind),
}

/// The input, the bindings and the precision of a request, and what it gives.
type ApproxRow<'a> = (&'a str, &'a [&'a str], &'a str, Expected);

#[test]
fn approx_decides_conditions_with_undefined_and_undecided_parts() {
    use Expected::{Fault, Near, Point, State};
    use FaultKind::{DivisionByZero, OutsideDomain, UnknownSymbol};
    use kalyx::MathState::{IterationLimit, Undecided};

    const BITS: &str = "53";
    const CAP: &str =
        "bits: 24; rounding: nearest; abs: 0; rel: 1/8388608; guards: 16..64; iterations: 1";
    let rows: [ApproxRow; 41] = [
        // Connectives: an operand that decides does so beside one without a value, and
        // otherwise a state, an undecided operand and the first error come in this order.
        (
            "piecewise(and(t > 0, log(x) == 0), 1, 2)",
            &["x = 0", "t = -1"],
            BITS,
            Point(2),
        ),
        (
            "piecewise(or(t > 0, log(x) == 0), 1, 2)",
            &["x = 0", "t = 1"],
            BITS,
            Point(1),
        ),
        (
            "piecewise(defined(piecewise(or(t > 0, log(x) == 0), 1, 2)), 3, 4)",
            &["x = 0", "t = 1"],
            BITS,
            Point(3),
        ),
        (
            "piecewise(not(and(t > 0, log(x) == 0)), 1, 2)",
            &["x = 0", "t = -1"],
            BITS,
            Point(1),
        ),
        (
            "piecewise(and(t > 0, 1/x > 0), 1, 2)",
            &["x = 0", "t = 1"],
            BITS,
            Fault(DivisionByZero),
        ),
        (
            "piecewise(and(derivative(exp(x), x, 1) > 0, 1/t > 0), 1, 2)",
            &["x = 1", "t = 0"],
            BITS,
            State(Undecided),
        ),
        (
            "piecewise(or(exp(x) > 0, defined(1/x)), 1, 2)",
            &["x = 1/2"],
            CAP,
            Point(1),
        ),
        (
            "piecewise(and(a > 0, b > 0), 1, 2)",
            &["b = -1"],
            BITS,
            Fault(UnknownSymbol),
        ),
        (
            "piecewise(and(a > 0, b > 0), 1, 2)",
            &["a = -1"],
            BITS,
            Point(2),
        ),
        (
            "piecewise(and(1/y == 0, log(x) == 0), 1, 2)",
            &["x = 0", "y = 0"],
            BITS,
            Fault(DivisionByZero),
        ),
        (
            "piecewise(and(x == x, y > 0), 1, 2)",
            &["y = -1"],
            BITS,
            Fault(UnknownSymbol),
        ),
        (
            "piecewise(or(exp(x) > 0, y > 1/3), 1, 2)",
            &["x = 1/2", "y = 1/3 + 10^(-18)"],
            CAP,
            State(IterationLimit),
        ),
        // Comparisons of one term with itself, and of operands that are not real.
        (
            "piecewise(1/(x - 1) != 1/(x - 1), 1, 2)",
            &["x = 1"],
            BITS,
            Fault(DivisionByZero),
        ),
        (
            "piecewise(1/(x - 1) < 1/(x - 1), 1, 2)",
            &["x = 2"],
            BITS,
            Point(2),
        ),
        (
            "piecewise(x <= x, 1, 2)",
            &["x = i"],
            BITS,
            Fault(OutsideDomain),
        ),
        ("piecewise(x == x, 1, 2)", &["x = i"], BITS, Point(1)),
        (
            "piecewise(1 + i < 2 + i, 1, 2)",
            &[],
            BITS,
            Fault(OutsideDomain),
        ),
        (
            "piecewise(x > 0, 1, 2)",
            &["x = ([-2, -1], [-1, 1])"],
            BITS,
            State(Undecided),
        ),
        (
            "piecewise(x > 0, 1, 2)",
            &["x = ([1, 2], [1, 2])"],
            BITS,
            Fault(OutsideDomain),
        ),
        (
            "piecewise(or(x > 0, x == i), 1, 2)",
            &["x = i"],
            BITS,
            Point(1),
        ),
        // The same in the domain condition that a `piecewise` has of its own, in a
        // `defined`, and for terms that become equal.
        (
            "piecewise(x > 1, log(1/x), log(x + 2))",
            &["x = 0"],
            BITS,
            Near("0.6931471805599453094172321"),
        ),
        (
            "piecewise(defined(piecewise(and(t > 0, log(x) == 0), 1, 2)), 3, 4)",
            &["x = 0", "t = -1"],
            BITS,
            Point(3),
        ),
        (
            "piecewise(defined(1/x), asin(1/(x + 1)), log(1/(x - y)))",
            &["x = 2", "y = 2"],
            BITS,
            Near("0.3398369094541219370963925"),
        ),
        (
            "piecewise(1/(x - 1) == 1/(x - 1), 1, 2)",
            &["x = 1"],
            BITS,
            Fault(DivisionByZero),
        ),
        (
            "piecewise(1/(x - 1) <= 1/(x - 1), 1, 2)",
            &["x = 1"],
            BITS,
            Fault(DivisionByZero),
        ),
        (
            "piecewise(1/(x - 1) >= 1/(x - 1), 1, 2)",
            &["x = 1"],
            BITS,
            Fault(DivisionByZero),
        ),
        (
            "piecewise(1/(x - 1) == 2/(2*x - 2), 1, 2)",
            &["x = 1"],
            BITS,
            Fault(DivisionByZero),
        ),
        (
            "piecewise(defined(piecewise(log(x) == log(x), 1, 2)), 3, 4)",
            &["x = 0"],
            BITS,
            Point(4),
        ),
        (
            "piecewise(x > 0, 1, 2)",
            &["x = i"],
            BITS,
            Fault(OutsideDomain),
        ),
        (
            "piecewise(not(x > 0), 1, 2)",
            &["x = i"],
            BITS,
            Fault(OutsideDomain),
        ),
        (
            "piecewise(defined(piecewise(x > 0, 1, 2)), 10, 20)",
            &["x = i"],
            BITS,
            Point(20),
        ),
        (
            "piecewise(1/(x - 1) > 2, 1, 2)",
            &["x = 1"],
            BITS,
            Fault(DivisionByZero),
        ),
        (
            "piecewise(and(is_real(x), x > 0), 1, 2)",
            &["x = i"],
            BITS,
            Point(2),
        ),
        // Symbols that are not bound, parts without a numerical rule, and a value that is
        // not certified to be real.
        ("piecewise(x == x, 1, 2)", &[], BITS, Fault(UnknownSymbol)),
        (
            "piecewise(defined(piecewise(x == x, 1, 2)), 3, 4)",
            &[],
            BITS,
            Fault(UnknownSymbol),
        ),
        (
            "piecewise(derivative(exp(x), x, 1) > 0, 1, 2)",
            &["x = 1"],
            BITS,
            State(Undecided),
        ),
        (
            "piecewise(is_real(derivative(exp(x), x, 1)), 1, 2)",
            &["x = 1"],
            BITS,
            State(Undecided),
        ),
        (
            "piecewise(and(derivative(exp(x), x, 1) > 0, t > 0), 1, 2)",
            &["x = 1", "t = 1"],
            BITS,
            State(Undecided),
        ),
        (
            "piecewise(and(derivative(exp(x), x, 1) > 0, t > 0), 1, 2)",
            &["x = 1", "t = -1"],
            BITS,
            Point(2),
        ),
        (
            "piecewise(x > 0, 1, 2)",
            &["x = exp(log(-2))"],
            BITS,
            State(Undecided),
        ),
        (
            "piecewise(or(x > 0, t > 0), 1, 2)",
            &["x = exp(log(-2))", "t = 1"],
            BITS,
            Point(1),
        ),
    ];
    // One logarithm of a number takes more than the default work.
    check_approx(&rows, Limits::new().with_max_work(50_000_000));
}

/// Checks the answers of `approx` to `rows` under `limits`.
fn check_approx(rows: &[ApproxRow], limits: Limits) {
    let c = &mut context(wide());
    for &(input, bindings, precision, ref expected) in rows {
        let mut request = Request::new("approx", "", input)
            .with_operand("precision", precision)
            .with_operand("scope", "-");
        for binding in bindings {
            request = request.with_operand("binding", binding);
        }
        let (outcome, _) = run(&request, limits);
        let label = format!("{input} at {bindings:?}: {:?}", outcome.result());
        match (expected, outcome.result()) {
            (Expected::Point(value), Ok(Settled::Value(Answer::RealBall(found)))) => {
                let value = Rational::from(i64::from(*value));
                assert!(found.ball().is_singleton(), "{label}");
                assert!(found.ball().contains(&value, c).unwrap(), "{label}");
            }
            (Expected::Near(digits), Ok(Settled::Value(Answer::RealBall(found)))) => {
                let scale = "0".repeat(digits.len() - 2);
                for (last, is_inside) in [("", true), (" + 10^(-15)", false)] {
                    let number = format!("{}/1{scale}{last}", &digits[2..]);
                    let number = parse(&number, c).unwrap();
                    let is_found = found.ball().contains(number.as_number().unwrap(), c);
                    assert_eq!(is_found.unwrap(), is_inside, "{label}");
                }
            }
            (Expected::State(state), Ok(Settled::State(found))) => {
                assert_eq!(found, state, "{label}")
            }
            (Expected::Fault(kind), Err(found)) => {
                assert_eq!(found.kind(), ErrorKind::Fault(*kind), "{label}");
                assert_eq!(found.span(), None, "{label}");
                assert_eq!(frames(found), [("approx", 0)], "{label}");
            }
            _ => panic!("{label}"),
        }
    }
}

// The first attempt tries a condition at 8 bits, which do not decide `x > 1/1000` for
// x = 1/999. What the try then meets beyond it, and the attempt itself does not, changes
// no answer. With one attempt no later one can make up for the first.
#[test]
fn approx_takes_no_error_from_a_try_that_decides_nothing() {
    const X: &str = "x = 1/999";
    // The input, its bindings, the iteration cap and the answer.
    let rows: [(&str, &[&str], u32, u32); 8] = [
        // Names without a value.
        ("piecewise(or(x > 1/1000, y > 0), 1, 2)", &[X], 4096, 1),
        ("piecewise(and(x < 1/1000, y > 0), 1, 2)", &[X], 4096, 2),
        ("piecewise(or(x > 1/1000, defined(y)), 1, 2)", &[X], 4096, 1),
        // `max_exponent`, `max_integer_bits` and the iteration cap.
        (
            "piecewise(or(x > 1/1000, rootn(y, z) > 0), 1, 2)",
            &[X, "y = 2", "z = 5120"],
            4096,
            1,
        ),
        (
            "piecewise(or(x > 1/1000, exp(y) > 0), 1, 2)",
            &[X, "y = 10^6"],
            4096,
            1,
        ),
        (
            "piecewise(or(x > 1/1000, exp(y) > 0), 1, 2)",
            &[X, "y = 1"],
            1,
            1,
        ),
        // An operand without a value beside the undecided one.
        (
            "piecewise(or(log(y) == 0, x > 1/1000), 1, 2)",
            &[X, "y = 0"],
            4096,
            1,
        ),
        // Here the try decides, and the attempt itself would reach the iteration cap.
        ("piecewise(exp(1) > 2, 1, 2)", &[], 7, 1),
    ];
    let rows = rows.map(|(input, bindings, iterations, value)| {
        let precision = format!(
            "bits: 24; rounding: nearest; abs: 0; rel: 1/8388608; guards: 16..16; \
             iterations: {iterations}"
        );
        (input, bindings, precision, value)
    });
    let rows = rows
        .each_ref()
        .map(|(input, bindings, precision, value)| -> ApproxRow {
            (input, bindings, precision, Expected::Point(*value))
        });
    check_approx(&rows, Limits::new());
}

// A kernel fails when it is asked for more bits than it works at, and 8 are fewer than
// those of the request.
#[test]
fn approx_tries_every_function_at_fewer_bits_than_the_request() {
    for call in [
        "sin(x)",
        "cos(x)",
        "tan(x)",
        "asin(x)",
        "acos(x)",
        "atan(x)",
        "exp(x)",
        "log(x)",
        "sqrt(x)",
        "rootn(x, 3)",
        "abs(x)",
    ] {
        let input = format!("piecewise({call} < 9, 1, 2)");
        for precision in ["24", "60"] {
            let row = (&*input, &["x = 1/3"][..], precision, Expected::Point(1));
            check_approx(&[row], Limits::new());
        }
    }
}

// At the bits of the attempt alone, each of these takes more than the default work.
#[test]
fn approx_decides_simple_conditions_within_the_default_work() {
    use Expected::Point;
    let rows: [ApproxRow; 3] = [
        ("piecewise(pi == pi, 1, 2)", &[], "60", Point(1)),
        ("piecewise(log(2) < log(2), 1, 2)", &[], "24", Point(2)),
        ("piecewise(sin(i) == sin(i), 1, 2)", &[], "60", Point(1)),
    ];
    check_approx(&rows, Limits::new());
}

// An operand of a condition that is given up after some of its parts leaves none of
// their values behind: the sum around the condition goes on with its own.
#[test]
fn approx_drops_the_values_of_an_operand_that_is_given_up() {
    let found = [
        "5 + piecewise(or(y == 3 + 1/x, t > 0), 1, 2)",
        "5 + piecewise(or(y == 3 + derivative(exp(x), x, 1), t > 0), 1, 2)",
        "5 + piecewise(defined(3 + 1/x), 1, 2)",
    ]
    .map(|input| {
        let request = Request::new("approx", "", input)
            .with_operand("precision", "53")
            .with_operand("scope", "-")
            .with_operand("binding", "x = 0")
            .with_operand("binding", "y = 1")
            .with_operand("binding", "t = 1");
        let (outcome, _) = run(&request, Limits::new());
        let line = serialize(&outcome, &mut context(wide())).unwrap();
        let line = String::from_utf8(line).unwrap();
        String::from(line.split(['\t', ';']).nth(5).unwrap())
    });
    assert_eq!(found, ["[6, 6]", "[6, 6]", "[7, 7]"]);
}

// The conditions of `approx` take no native stack for their depth: on a small one
// each level has its answer up to `max_depth`, and so have some hundred levels of a
// raised one.
#[test]
fn approx_decides_deep_conditions_on_a_2_mib_stack() {
    // Each comparison holds, so that every level needs the one inside it.
    let negated = |inner: &str, level: usize| format!("not(and({inner}, x < {level}))");
    let selected = |inner: &str, level: usize| {
        format!("piecewise(and(defined({inner}), y > 0), x + {level}, 2)")
    };
    let answer = |input: &str, limits: Limits| {
        let request = Request::new("approx", "", input)
            .with_operand("precision", "24")
            .with_operand("scope", "-")
            .with_operand("binding", "x = 1/2")
            .with_operand("binding", "y = 1");
        let (outcome, _) = run(&request, limits);
        if outcome.result().is_err() {
            assert_limit(error(&outcome), LimitField::Depth);
            return None;
        }
        let line = serialize(&outcome, &mut context(wide())).unwrap();
        Some(String::from_utf8(line).unwrap())
    };
    let raised = Limits::new()
        .with_max_depth(2_048)
        .with_max_work(1_000_000_000)
        .with_max_nodes(1 << 20)
        .with_max_storage_bytes(256 << 20)
        .with_max_input_bytes(1 << 20);
    let test = move || {
        // The limits, the levels that are tried, and the last ones with an answer.
        for (limits, levels, step, last) in [
            (Limits::new(), 63, 1, [62, 41]),
            (raised, 300, 75, [300, 300]),
        ] {
            let (mut truth, mut term) = (String::from("x > 0"), String::from("1/x"));
            for level in 1..=levels {
                (truth, term) = (negated(&truth, level), selected(&term, level));
                if level % step != 0 {
                    continue;
                }
                let is_odd = level % 2;
                let rows = [
                    (
                        format!("piecewise({truth}, 1, 2)"),
                        format!("[{0}, {0}]", 1 + is_odd),
                    ),
                    (term.clone(), format!("[{0}/2, {0}/2]", 2 * level + 1)),
                ];
                for ((input, expected), last) in rows.into_iter().zip(last) {
                    let found = answer(&input, limits);
                    assert_eq!(found.is_some(), level <= last, "{level}: {found:?}");
                    assert!(
                        found.is_none_or(|line| line.contains(&expected)),
                        "{level}: {expected}"
                    );
                }
            }
        }
    };
    let thread = std::thread::Builder::new().stack_size(2 * 1024 * 1024);
    thread.spawn(test).unwrap().join().unwrap();
}

/// The check of a division does not add the list of the names of its ring, so
/// one that fits the default limits without that list has a value and a line,
/// as in release 0.2. The cost of a stored value adds the list.
#[test]
fn divisions_that_exceed_the_default_limits_with_their_names_have_a_line() {
    // The remainder has 8,161 nodes, and the 51 names one each.
    let names: Vec<String> = (0..51).map(|index| format!("x{index}")).collect();
    let square = Request::new("mdiv", "", &format!("({} + 1)^2", names.join("+")))
        .with_operand("variables", &names.join(","))
        .with_operand("monomial_order", "lex");
    // The quotients and the remainder have 260,969 bytes, and the names 3,890.
    let names: Vec<String> = (0..1000).map(|index| format!("x{index}")).collect();
    let mut powers: Vec<String> = (1..67).rev().map(|power| format!("x0^{power}")).collect();
    powers.push("1".to_owned());
    let constants = Request::new("mdiv", "", &powers.join("+"))
        .with_operand("variables", &names.join(","))
        .with_operand("monomial_order", "lex");
    let constants = powers.iter().fold(constants, |request, power| {
        request.with_operand("divisor", power)
    });
    for (request, field, required) in [
        (square, LimitField::Nodes, 8_212),
        (constants, LimitField::StorageBytes, 264_859),
    ] {
        let (outcome, mut c) = run(&request, Limits::new());
        let Ok(Settled::Value(Answer::MultivariateDivision(division))) = outcome.result() else {
            panic!("{field:?}: {:?}", outcome.result());
        };
        assert!(serialize(&outcome, &mut c).is_ok(), "{field:?}");
        let kind = find_kind("multivariate-division").unwrap();
        let error = Value::from_atom(kind, division.clone(), &mut c).unwrap_err();
        let exceeded = error.exceeded().unwrap();
        assert_eq!(exceeded.id(), &LimitId::Field(field));
        assert_eq!(exceeded.scope(), Some(LimitScope::Value), "{field:?}");
        assert_eq!(exceeded.amount(), LimitAmount::Required(required));
    }
}

// The `t` of a `substitute` is bound, so the poles of a cancelled one are no
// poles in a `t` outside: an inequality does not leave out a point for them, the
// value of `x` still enters the call, and a call without a value keeps `at` from
// giving one. `ineq` has no value for the call and leaves the condition as the
// residual, where `t > -1` and `t >= 5` would be complete. A pole that is not
// bound is one of the expression.
#[test]
fn the_poles_of_a_cancelled_substitute_are_not_those_of_its_bound_name() {
    for (request, expected) in [
        (
            Request::new("subs", "", "0*substitute(1/t, t = x) + 1")
                .with_operand("binding", "x = 0"),
            "value\t0\t0\t0\t1 + 0*substitute(t^(-1), t = 0)\n",
        ),
        (
            Request::new("ineq", "t", "0*substitute(1/t, t = 2) + t > -1"),
            "answer\t0\t0\t0\trelation\tcompleteness=unsolved; solutions=union(); \
             domain=reals(); residual=t + 0*substitute(t^(-1), t = 2) > -1\t-\t-\n",
        ),
        (
            Request::new("ineq", "t", "t + 0*substitute(1/(t - 5), t = 2) >= 5"),
            "answer\t0\t0\t0\trelation\tcompleteness=unsolved; solutions=union(); \
             domain=reals(); residual=t + 0*substitute((-5 + t)^(-1), t = 2) >= 5\t-\t-\n",
        ),
    ] {
        let (outcome, _) = run(&request, Limits::new());
        assert_eq!(line(&outcome), expected);
    }
    for (request, fault, frame) in [
        (
            Request::new("subs", "", "0*x^(-1) + 1").with_operand("binding", "x = 0"),
            FaultKind::DivisionByZero,
            ("subs", 0),
        ),
        (
            Request::new("at", "t", "0*substitute(1/t, t = 0) + t").with_operand("point", "3"),
            FaultKind::NotPolynomial,
            ("at", 0),
        ),
    ] {
        let (outcome, _) = run(&request, Limits::new());
        assert_fault(error(&outcome), fault, None);
        assert_eq!(frames(error(&outcome)), [frame]);
    }
}
