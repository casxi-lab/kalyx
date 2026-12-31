//! The session environment, as code outside the library sees it: the rows of
//! `tests/fixtures/environment.tsv` in one session, and the 20 session tests
//! of the earlier implementation that kalyx has a counterpart of, written
//! anew for its public interface. After them come the requests of
//! `tests/fixtures/stored_names_regression.tsv`, and random sessions against a
//! model of their assumptions and one of their stored names.
//!
//! A test that kalyx answers in another way than the earlier implementation
//! says so where it does: a session checks no binding that a request does not
//! read, a removal or a clearing of nothing commits, and the limits are
//! `max_nodes` and `max_storage_bytes`, which count the old and the new value
//! of a replaced binding while the request runs.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    reason = "integration tests unwrap setup values and panic with context on failed assertions"
)]

#[path = "support/session_replay.rs"]
mod session_replay;
#[allow(
    dead_code,
    reason = "the test support module also serves other integration test files"
)]
mod support;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use kalyx::algebra::RationalFunction;
use kalyx::command::{Answer, Operand, serialize};
use kalyx::context::{CancelFlag, CancelProbe, Clock, Storage, StorageCost};
use kalyx::session::Session;
use kalyx::syntax::{parse_condition, parse_number_field, parse_real_set, parse_scope};
use kalyx::{
    Context, Error, ErrorKind, FaultKind, LimitField, LimitId, Limits, Outcome, Request, Settled,
};

use session_replay::{Row, Step, replay, text};
use support::Sequence;

fn context(limits: Limits) -> Context {
    Context::new(limits, CancelFlag::new())
}

/// A context under the default limits.
fn fresh() -> Context {
    context(Limits::new())
}

/// The request `operation` on `input` in the variable `x`, for the present
/// version of `session`.
fn at(session: &Session, operation: &str, input: &str) -> Request {
    Request::new(operation, "x", input).with_context_version(session.version())
}

/// Binds `name` to the value of `simplify` on `input` and returns its text.
fn define(session: &mut Session, name: &str, input: &str) -> String {
    let request = at(session, "simplify", input);
    commit(session, name, &request)
}

/// Binds `name` to the value of `request` and returns its text.
fn commit(session: &mut Session, name: &str, request: &Request) -> String {
    let outcome = session.define(name, request, &mut fresh());
    assert_eq!(
        outcome.committed_context_version(),
        Some(session.version()),
        "{outcome:?}"
    );
    text(&outcome)
}

/// The text of the value of `operation` on `input` in `session` under the
/// default limits.
fn value(session: &mut Session, operation: &str, input: &str) -> String {
    let request = at(session, operation, input);
    let outcome = session.execute(&request, &mut fresh());
    assert!(outcome.result().is_ok(), "{input}: {outcome:?}");
    assert_eq!(outcome.committed_context_version(), None);
    text(&outcome)
}

/// The text of the value that `session` binds to `name`.
fn stored(session: &Session, name: &str) -> Option<String> {
    let c = &mut fresh();
    let value = session.get(name, session.version(), c).unwrap()?;
    Some(value.display(c).unwrap())
}

/// The error of `outcome`, which commits nothing.
fn error(outcome: Outcome) -> Error {
    assert_eq!(outcome.committed_context_version(), None);
    outcome.into_result().unwrap_err()
}

/// Asserts that `error` is a `ResourceLimit` that names `field`.
fn assert_limit(error: &Error, field: LimitField) {
    let exceeded = error
        .exceeded()
        .unwrap_or_else(|| panic!("no limit: {error:?}"));
    assert_eq!(exceeded.id(), &LimitId::Field(field), "{error:?}");
}

/// The storage of the value that `session` binds to `name`.
fn storage(session: &Session, name: &str) -> Storage {
    let value = session.get(name, session.version(), &mut fresh()).unwrap();
    value.unwrap().storage()
}

/// The default limits but `value` for `field`, one of the two storage limits.
fn storage_limit(field: LimitField, value: u64) -> Limits {
    match field {
        LimitField::Nodes => Limits::new().with_max_nodes(value),
        LimitField::StorageBytes => Limits::new().with_max_storage_bytes(value),
        other => panic!("no storage limit: {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// The replay of the fixture

/// The rows of `tests/fixtures/environment.tsv`.
///
/// Its versions are those of the earlier implementation, in which a removal or
/// a clearing of nothing did not count; kalyx commits it, so a row has the
/// version of the file and one more for each such row up to it.
fn environment_rows() -> Vec<Row> {
    let mut rows = Vec::new();
    let mut commits_of_nothing = 0;
    for line in include_str!("fixtures/environment.tsv")
        .lines()
        .filter(|line| !line.starts_with('#'))
    {
        let fields: Vec<&str> = line.split('\t').collect();
        let [action, name, source, expected, version] = fields[..] else {
            panic!("a row of five fields: {line:?}");
        };
        let request = Request::new("eval", "", source);
        let step = match action {
            "define" | "define_error" => Step::Define(String::from(name), request),
            "eval" => Step::Execute(request),
            "query" => Step::Get(String::from(name)),
            "remove" => Step::Remove(String::from(name)),
            "clear" => Step::Clear,
            other => panic!("unknown action {other}"),
        };
        if (action, expected) == ("remove", "false") || (action, expected) == ("clear", "0") {
            commits_of_nothing += 1;
        }
        rows.push(Row {
            label: format!("row {}: {line}", rows.len() + 1),
            step,
            expected: String::from(expected),
            version: version.parse::<u64>().unwrap() + commits_of_nothing,
        });
    }
    assert_eq!(commits_of_nothing, 6);
    rows
}

#[test]
fn sequential_operations_match_an_independent_fraction_state_model() {
    let rows = environment_rows();
    let mut session = Session::new();
    assert_eq!(replay(&rows, &mut session, Limits::new()), Ok(320));
    assert_eq!(session.version(), 211);
}

// The replay reads the rows in their order and finds a wrong text, a wrong
// version and two rows that change places.
#[test]
fn a_wrong_row_fails_the_replay() {
    let rows = environment_rows();
    let failure = |rows: &[Row]| replay(rows, &mut Session::new(), Limits::new()).unwrap_err();
    for index in [0, 5, 6, 9, 319] {
        let mut wrong = rows.clone();
        wrong[index].expected.push('0');
        let report = failure(&wrong);
        assert!(report.starts_with(&rows[index].label), "{report}");
        let mut wrong = rows.clone();
        wrong[index].version += 1;
        let report = failure(&wrong);
        assert!(report.starts_with(&rows[index].label), "{report}");
        assert!(report.contains(": version "), "{report}");
    }
    // The third row reads the name that the second one binds.
    let mut swapped = rows.clone();
    swapped.swap(1, 2);
    let report = failure(&swapped);
    assert!(report.starts_with(&rows[2].label), "{report}");
    assert!(report.contains("UnknownSymbol"), "{report}");
}

// ---------------------------------------------------------------------------
// Examples

#[test]
fn ex1_bindings_capture_values_not_names() {
    let mut session = Session::new();
    define(&mut session, "a", "x + 1");
    define(&mut session, "x", "2");
    assert_eq!(value(&mut session, "simplify", "a + x"), "3 + x");
    let request = at(&session, "subs", "a").with_operand("binding", "x = 2");
    let outcome = session.execute(&request, &mut fresh());
    assert_eq!(text(&outcome), "3");
    define(&mut session, "n", "1");
    assert_eq!(define(&mut session, "n", "n + 1"), "2");
}

#[test]
fn ex2_versions_identify_snapshots() {
    let mut session = Session::new();
    assert_eq!(session.version(), 0);
    let versions = |outcome: &Outcome| {
        (
            outcome.input_version(),
            outcome.context_version(),
            outcome.committed_context_version(),
        )
    };
    let request = Request::new("simplify", "x", "1/3").with_input_version(7);
    let defined = session.define("a", &request, &mut fresh());
    assert_eq!(versions(&defined), (7, 0, Some(1)));
    assert_eq!(session.version(), 1);
    let request = Request::new("simplify", "x", "a + 1/6")
        .with_input_version(8)
        .with_context_version(1);
    let read = session.execute(&request, &mut fresh());
    assert_eq!(text(&read), "1/2");
    assert_eq!(versions(&read), (8, 1, None));
    let request = request.with_input_version(9).with_context_version(0);
    let stale = error(session.execute(&request, &mut fresh()));
    assert_eq!(stale.kind(), ErrorKind::Fault(FaultKind::StaleEnvironment));
}

#[test]
fn ex3_failed_definition_changes_nothing() {
    let mut session = Session::new();
    define(&mut session, "a", "7");
    let request = at(&session, "simplify", "0*(1/0)");
    let found = error(session.define("a", &request, &mut fresh()));
    assert_eq!(found.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));
    assert_eq!(session.version(), 1);
    assert_eq!(stored(&session, "a").as_deref(), Some("7"));
    // A removal of nothing commits, where the version of the earlier
    // implementation stayed.
    assert!(!session.remove("missing", 1, &mut fresh()).unwrap());
    assert_eq!(session.version(), 2);
}

/// The outcome of `at` of `input` in `x` at `point` in `session`.
fn at_point(session: &mut Session, input: &str, point: &str) -> Outcome {
    let request = at(session, "at", input).with_operand("point", point);
    session.execute(&request, &mut fresh())
}

/// Asserts that `outcome` is a fault of `kind` at the input of `operation`,
/// without a span: the text itself is right.
fn assert_stored_fault(outcome: Outcome, operation: &str, kind: FaultKind) {
    let error = error(outcome);
    assert_eq!(error.kind(), ErrorKind::Fault(kind), "{error:?}");
    assert_eq!(error.span(), None, "{error:?}");
    assert_eq!(frames(&error), [(operation, 0)], "{error:?}");
}

/// Binds `f` to `x + 1` with the condition that `x` is not 1, which the
/// derivative of half the square of `(x^2 - 1)/(x - 1)` is.
fn define_with_an_excluded_point(session: &mut Session) {
    let request = at(session, "rat-diff", "((x^2 - 1)/(x - 1))^2/2");
    let outcome = session.define("f", &request, &mut fresh());
    let committed = line(&outcome);
    let fields: Vec<&str> = committed.split('\t').collect();
    assert_eq!(
        fields[5..],
        ["rational-function", "1 + x", "-1 + x != 0", "-"]
    );
}

/// The line of `session-get` of `f`.
fn stored_f(session: &mut Session) -> String {
    let request = at(session, "session-get", "").with_operand("name", "f");
    line(&session.execute(&request, &mut fresh()))
}

// The earlier implementation made `f` with `cancel`, an operation of a later
// release. It also refused `simplify f`, which is a term here that holds the
// condition in a term of its own.
#[test]
fn ex4_rational_function_bindings_keep_their_excluded_points() {
    let mut session = Session::new();
    define_with_an_excluded_point(&mut session);
    let before = stored_f(&mut session);
    assert_eq!(text(&at_point(&mut session, "f", "2")), "3");
    let excluded = at_point(&mut session, "f", "1");
    assert_stored_fault(excluded, "at", FaultKind::OutsideDomain);
    let simplified = value(&mut session, "simplify", "f");
    assert_eq!(simplified, "1 + x + 0*(-1 + x)^(-1)");
    assert_eq!(stored_f(&mut session), before);
    assert_eq!(session.version(), 1);
}

#[test]
fn ex5_typed_objects_are_copied_whole_and_never_become_scalars() {
    let mut session = Session::new();
    let request = at(&session, "roots", "x^2 - 2");
    let roots = commit(&mut session, "r", &request);
    assert_eq!(roots.matches("multiplicity: 1").count(), 2, "{roots}");
    let request = at(&session, "simplify", "r");
    let outcome = session.execute(&request, &mut fresh());
    let copy = line(&outcome);
    let fields: Vec<&str> = copy.split('\t').collect();
    assert_eq!(fields[..1], ["answer"]);
    assert_eq!(fields[4..], ["roots", roots.as_str(), "-", "-"]);
    for operation in ["simplify", "eval"] {
        let request = at(&session, operation, "r + 1");
        let outcome = session.execute(&request, &mut fresh());
        assert_stored_fault(outcome, operation, FaultKind::Unsupported);
    }
    assert_eq!(stored(&session, "r"), Some(roots));
}

#[test]
fn ex6_limits_cover_every_binding_under_the_receiving_context() {
    let mut session = Session::new();
    define(&mut session, "a", "1");
    let request = at(&session, "expand", "x^8");
    commit(&mut session, "p", &request);
    assert_eq!(session.version(), 2);
    // There is no limit of the number of bindings. A third one does not fit
    // the nodes of the two, and neither does a replacement, whose old and new
    // values both count while the request runs.
    let nodes = storage(&session, "a").nodes + storage(&session, "p").nodes;
    let request = at(&session, "simplify", "5");
    for name in ["b", "a"] {
        let limits = Limits::new().with_max_nodes(nodes);
        let found = error(session.define(name, &request, &mut context(limits)));
        assert_limit(&found, LimitField::Nodes);
        assert_eq!(session.version(), 2);
    }
    let limits = Limits::new().with_max_nodes(nodes + 1);
    let outcome = session.define("a", &request, &mut context(limits));
    assert_eq!(outcome.committed_context_version(), Some(3));
    // A request does not check a binding that it does not read, so a limit
    // below the exponent of `p` leaves it alone.
    let below = Limits::new().with_max_exponent(7);
    let request = at(&session, "eval", "1");
    let outcome = session.execute(&request, &mut context(below));
    assert_eq!(text(&outcome), "1");
    assert_eq!(session.clear(3, &mut context(below)).unwrap(), 2);
    assert_eq!(session.version(), 4);
    assert!(session.is_empty());
}

// ---------------------------------------------------------------------------
// Properties

#[test]
fn immediate_assignment_versions_and_environment_isolation() {
    let mut first = Session::new();
    let mut second = Session::new();
    assert!(first.is_empty());
    let request = Request::new("simplify", "x", "x + 1").with_input_version(7);
    let before = first.define("a", &request, &mut fresh());
    assert_eq!(
        (
            before.input_version(),
            before.context_version(),
            before.committed_context_version()
        ),
        (7, 0, Some(1))
    );
    define(&mut first, "x", "2");
    assert_eq!(value(&mut first, "simplify", "a + x"), "3 + x");
    assert_eq!(stored(&first, "a").as_deref(), Some("1 + x"));
    assert_eq!(value(&mut second, "simplify", "a + x"), "a + x");
    define(&mut second, "a", "9");
    assert_eq!((first.version(), second.version()), (2, 1));
    assert_eq!(text(&before), "1 + x");
    assert_eq!(before.context_version(), 0);
    assert_eq!(first.list_names(2, &mut fresh()).unwrap(), ["a", "x"]);
    assert_eq!(stored(&first, "missing"), None);
    // The removal and the clearing of nothing commit, where the version of the
    // earlier implementation stayed.
    assert!(!first.remove("missing", 2, &mut fresh()).unwrap());
    assert_eq!(first.version(), 3);
    assert!(first.remove("x", 3, &mut fresh()).unwrap());
    assert_eq!(first.version(), 4);
    assert_eq!(first.clear(4, &mut fresh()).unwrap(), 1);
    assert_eq!(first.clear(5, &mut fresh()).unwrap(), 0);
    assert_eq!(first.version(), 6);
    assert_eq!(text(&before), "1 + x");
    assert_eq!(stored(&second, "a").as_deref(), Some("9"));
}

#[test]
fn self_updates_and_captured_symbols_are_finite() {
    let mut session = Session::new();
    define(&mut session, "n", "0");
    for step in 1..=100 {
        assert_eq!(define(&mut session, "n", "n + 1"), step.to_string());
    }
    define(&mut session, "x", "x + 1");
    assert_eq!(value(&mut session, "simplify", "x"), "1 + x");
    define(&mut session, "x", "x + 1");
    assert_eq!(value(&mut session, "simplify", "x"), "2 + x");
    define(&mut session, "y", "x");
    define(&mut session, "x", "y");
    assert_eq!(value(&mut session, "simplify", "x - y"), "0");
    let request = at(&session, "subs", "y").with_operand("binding", "x = 3");
    let outcome = session.execute(&request, &mut fresh());
    assert_eq!(text(&outcome), "5");
}

#[test]
fn computed_values_not_input_sources_are_stored() {
    let mut session = Session::new();
    let request = at(&session, "diff", "(x + 1)^3");
    assert_eq!(commit(&mut session, "d", &request), "3 + 6*x + 3*x^2");
    let request = at(&session, "at", "d").with_operand("point", "2");
    let outcome = session.execute(&request, &mut fresh());
    assert_eq!(text(&outcome), "27");
    assert_eq!(outcome.committed_context_version(), None);
    commit(&mut session, "v", &request);
    let v = session.get("v", 2, &mut fresh()).unwrap().unwrap();
    assert!(v.as_term().unwrap().as_number().is_some());
    assert_eq!(value(&mut session, "simplify", "v + 1"), "28");
}

// A session stays on its thread, so each thread builds its own instead of
// reading one that they share.
#[test]
fn independent_threads_can_read_owned_environments_without_shared_budgets() {
    std::thread::scope(|scope| {
        let handles: Vec<_> = (0..4)
            .map(|_| {
                scope.spawn(|| {
                    let mut session = Session::new();
                    define(&mut session, "a", "1/3");
                    for _ in 0..20 {
                        assert_eq!(value(&mut session, "simplify", "a + 1/6"), "1/2");
                    }
                    assert_eq!(session.version(), 1);
                })
            })
            .collect();
        for handle in handles {
            handle.join().unwrap();
        }
    });
}

// ---------------------------------------------------------------------------
// Boundaries

#[test]
fn stale_requests_and_invalid_mutations_leave_the_environment_unchanged() {
    let mut session = Session::new();
    define(&mut session, "a", "5");
    let stale = ErrorKind::Fault(FaultKind::StaleEnvironment);
    let request = Request::new("simplify", "x", "2");
    for outcome in [
        session.execute(&request, &mut fresh()),
        session.define("a", &request, &mut fresh()),
    ] {
        assert_eq!(error(outcome).kind(), stale);
    }
    let c = &mut fresh();
    assert_eq!(session.get("a", 0, c).unwrap_err().kind(), stale);
    assert_eq!(session.list_names(0, c).unwrap_err().kind(), stale);
    assert_eq!(session.remove("a", 0, c).unwrap_err().kind(), stale);
    assert_eq!(session.clear(0, c).unwrap_err().kind(), stale);
    let request = at(&session, "simplify", "2");
    for name in ["", "2a", "a b", "\u{4e2d}\u{6587}"] {
        let found = error(session.define(name, &request, &mut fresh()));
        assert_eq!(found.kind(), ErrorKind::Fault(FaultKind::InvalidBinding));
    }
    let request = at(&session, "simplify", "0*(1/0)");
    let found = error(session.define("a", &request, &mut fresh()));
    assert_eq!(found.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));
    let request = at(&session, "divrem", "x + 1").with_operand("divisor", "x + 1");
    let outcome = session.execute(&request, &mut fresh());
    assert!(outcome.result().is_ok(), "{outcome:?}");
    assert_eq!(session.version(), 1);
    let pair = session.define("pair", &request, &mut fresh());
    assert!(matches!(
        pair.result(),
        Ok(Settled::Value(Answer::Divrem(_)))
    ));
    assert_eq!(session.version(), 2);
    assert_eq!(
        stored(&session, "pair").as_deref(),
        Some("quotient: 1; remainder: 0")
    );
    assert_eq!(stored(&session, "a").as_deref(), Some("5"));
}

// The earlier implementation made `f` again with `cancel`, and refused
// `simplify f`, as `ex4_rational_function_bindings_keep_their_excluded_points`
// states.
#[test]
fn rational_function_bindings_keep_source_holes_through_reuse() {
    let mut session = Session::new();
    define_with_an_excluded_point(&mut session);
    let first = stored_f(&mut session);
    for input in ["f", "0*f", "f^0", "1/f", "f - f"] {
        let excluded = at_point(&mut session, input, "1");
        assert_stored_fault(excluded, "at", FaultKind::OutsideDomain);
    }
    let answer = at_point(&mut session, "f", "2");
    assert_eq!(text(&answer), "3");
    let simplified = at(&session, "simplify", "f");
    let simplified = session.execute(&simplified, &mut fresh());
    let term = "value\t0\t1\t0\t1 + x + 0*(-1 + x)^(-1)";
    assert_eq!(line(&simplified), term);
    // The derivative of half the square of `f` is `f` again.
    for version in 2..=11 {
        let request = at(&session, "rat-diff", "f^2/2");
        commit(&mut session, "f", &request);
        assert_eq!(session.version(), version);
        let again = stored_f(&mut session);
        let versions = |version| format!("answer\t0\t{version}\t0\t");
        assert_eq!(
            again.strip_prefix(&versions(version)),
            first.strip_prefix(&versions(1))
        );
        let excluded = at_point(&mut session, "f", "1");
        assert_stored_fault(excluded, "at", FaultKind::OutsideDomain);
    }
    let request = at(&session, "session-clear", "");
    assert_eq!(text(&session.execute(&request, &mut fresh())), "1");
    assert_eq!(session.version(), 12);
    // An answer that a session gave does not change with it.
    assert_eq!(text(&answer), "3");
    assert_eq!(line(&simplified), term);
}

// ---------------------------------------------------------------------------
// Resources

#[test]
fn all_insufficient_assignment_budgets_roll_back_and_exact_budget_commits() {
    let bound = || {
        let mut session = Session::new();
        define(&mut session, "a", "2");
        session
    };
    let mut measured = bound();
    let request = at(&measured, "simplify", "(a + 1)^3");
    let c = &mut fresh();
    assert_eq!(text(&measured.define("a", &request, c)), "27");
    let needed = c.work_used();
    let mut session = bound();
    for budget in 0..needed {
        let c = &mut context(Limits::new().with_max_work(budget));
        let found = error(session.define("a", &request, c));
        assert!(c.work_used() <= budget);
        assert_limit(&found, LimitField::Work);
        assert_eq!(session.version(), 1);
        assert_eq!(stored(&session, "a").as_deref(), Some("2"));
    }
    let c = &mut context(Limits::new().with_max_work(needed));
    assert_eq!(text(&session.define("a", &request, c)), "27");
    assert_eq!((c.work_used(), session.version()), (needed, 2));
}

#[test]
fn storage_limits_apply_to_replacement_and_can_be_recovered_by_clearing() {
    let mut session = Session::new();
    define(&mut session, "a", "1");
    let request = at(&session, "simplify", "2");
    // One binding of one node fills the limit, for another binding and for a
    // replacement; one node more is room for the replacement.
    let limits = Limits::new().with_max_nodes(1);
    for name in ["b", "a"] {
        let found = error(session.define(name, &request, &mut context(limits)));
        assert_limit(&found, LimitField::Nodes);
        assert_eq!(session.version(), 1);
    }
    let limits = Limits::new().with_max_nodes(2);
    let outcome = session.define("a", &request, &mut context(limits));
    assert_eq!(outcome.committed_context_version(), Some(2));
    assert_eq!(session.len(), 1);
    for (limits, field) in [
        (Limits::new().with_max_nodes(0), LimitField::Nodes),
        (
            Limits::new().with_max_storage_bytes(0),
            LimitField::StorageBytes,
        ),
        (
            Limits::new().with_max_input_bytes(0),
            LimitField::InputBytes,
        ),
    ] {
        let found = session.get("a", 2, &mut context(limits)).unwrap_err();
        assert_limit(&found, field);
    }
    // A read does not check the number again, so a limit of its bits, which
    // failed the read of the earlier implementation, leaves it alone.
    let limits = Limits::new().with_max_integer_bits(0);
    assert!(session.get("a", 2, &mut context(limits)).unwrap().is_some());
    let limits = limits.with_max_nodes(0).with_max_storage_bytes(0);
    assert_eq!(session.clear(2, &mut context(limits)).unwrap(), 1);
    assert_eq!(session.version(), 3);
    assert!(session.is_empty());
}

#[test]
fn reused_values_and_resolution_growth_are_checked_before_simplification() {
    let mut session = Session::new();
    define(&mut session, "big", "(x + 1)^20");
    // The binding that the request does not read is not checked under its
    // limits, where the earlier implementation failed.
    let limits = Limits::new().with_max_exponent(10);
    let request = at(&session, "simplify", "1");
    let outcome = session.execute(&request, &mut context(limits));
    assert_eq!(text(&outcome), "1");
    // The least `max_nodes` under which `input` is simplified; one node less
    // is an error of that limit.
    let mut least = |input: &str| {
        let request = at(&session, "simplify", input);
        let mut run = |nodes| {
            let limits = Limits::new().with_max_nodes(nodes);
            session.execute(&request, &mut context(limits))
        };
        let nodes = (1..100).find(|nodes| run(*nodes).result().is_ok()).unwrap();
        assert_limit(&error(run(nodes - 1)), LimitField::Nodes);
        nodes
    };
    // The nodes of the text count next to those of the binding, although the
    // value is the one node of 0; and a sum in the bound name needs more nodes
    // than the same sum in a name without a binding.
    let vanishing = least("0*(big + big + big)");
    let replaced = least("big*y + big*z + big*t");
    let unbound = least("bag*y + bag*z + bag*t");
    let big = storage(&session, "big").nodes;
    assert!(vanishing > big + 1, "{vanishing}");
    assert!(replaced > unbound && unbound > big, "{replaced} {unbound}");
    assert_eq!(value(&mut session, "simplify", "0*(big + big + big)"), "0");
    assert_eq!(session.version(), 1);
}

/// A clock that stands at a time after the deadline of the test.
#[derive(Clone, Copy)]
struct LateClock;

impl Clock for LateClock {
    fn now(&mut self) -> u64 {
        10
    }

    fn fork(&self) -> Box<dyn Clock> {
        Box::new(*self)
    }
}

#[test]
fn cancellation_and_deadlines_do_not_commit_any_mutation() {
    type Entry = fn(&mut Session, &mut Context) -> kalyx::Result<()>;
    let entries: [Entry; 4] = [
        |session, c| {
            let request = at(session, "simplify", "a + 1");
            session.define("a", &request, c).into_result().map(|_| ())
        },
        |session, c| session.remove("a", 1, c).map(|_| ()),
        |session, c| session.clear(1, c).map(|_| ()),
        |session, c| session.get("a", 1, c).map(|_| ()),
    ];
    let mut session = Session::new();
    define(&mut session, "a", "2");
    for entry in entries {
        let cancelled = CancelFlag::new();
        cancelled.cancel();
        let probe: Box<dyn CancelProbe> = Box::new(CancelFlag::new());
        for (mut c, kind) in [
            (Context::new(Limits::new(), cancelled), ErrorKind::Cancelled),
            (
                Context::with_observers(Limits::new(), Box::new(LateClock), probe).with_deadline(5),
                ErrorKind::DeadlineExceeded,
            ),
        ] {
            assert_eq!(entry(&mut session, &mut c).unwrap_err().kind(), kind);
            assert_eq!(session.version(), 1);
            assert_eq!(stored(&session, "a").as_deref(), Some("2"));
        }
    }
}

#[test]
fn aggregate_quota_boundaries_include_all_bindings_and_replacement_credit() {
    let one = {
        let mut session = Session::new();
        define(&mut session, "a", "1");
        storage(&session, "a")
    };
    // Two bindings of the value 1, with their names of one byte.
    let bytes = 2 * (one.bytes + 1);
    let limits = Limits::new()
        .with_max_nodes(2)
        .with_max_storage_bytes(bytes);
    let mut session = Session::new();
    for name in ["a", "b"] {
        let request = at(&session, "simplify", "1");
        let outcome = session.define(name, &request, &mut context(limits));
        assert_eq!(outcome.committed_context_version(), Some(session.version()));
    }
    let request = at(&session, "simplify", "1");
    // Neither a third binding nor a replacement fits: the old and the new value
    // both count until the commit.
    for name in ["c", "a"] {
        let found = error(session.define(name, &request, &mut context(limits)));
        assert_limit(&found, LimitField::Nodes);
        assert_eq!(session.version(), 2);
    }
    // The room of one value more is enough for the replacement, whose old value
    // is given back at the commit, and not for a third name.
    let limits = Limits::new()
        .with_max_nodes(3)
        .with_max_storage_bytes(bytes + one.bytes);
    let found = error(session.define("c", &request, &mut context(limits)));
    assert_limit(&found, LimitField::StorageBytes);
    let outcome = session.define("a", &request, &mut context(limits));
    assert_eq!(outcome.committed_context_version(), Some(3));
    let request = at(&session, "simplify", &format!("1{}", "0".repeat(30)));
    let found = error(session.define("a", &request, &mut context(limits)));
    assert_limit(&found, LimitField::StorageBytes);
    assert_eq!(stored(&session, "a").as_deref(), Some("1"));
    assert_eq!(session.version(), 3);
}

#[test]
fn unused_polynomial_and_domain_conditions_are_revalidated() {
    // The earlier implementation checked every binding again at every read.
    // kalyx does not, so a read of `1` succeeds under limits that the binding
    // that it does not name exceeds: a term with the exponent 8, and the
    // rational function 0 whose one condition has the degree 8.
    for (operation, input) in [("expand", "x^8"), ("rat-diff", "(x^8 - 1)/(x^8 - 1)")] {
        let mut session = Session::new();
        let request = at(&session, operation, input);
        let committed = commit(&mut session, "a", &request);
        let value = session.get("a", 1, &mut fresh()).unwrap().unwrap();
        if let Some(function) = value.downcast_atom::<RationalFunction>() {
            assert!(function.numerator().is_zero());
            let degrees: Vec<_> = function.conditions().iter().map(|c| c.degree()).collect();
            assert_eq!(degrees, [Some(8)]);
        } else {
            assert_eq!((operation, committed.as_str()), ("expand", "x^8"));
        }
        let limits = Limits::new().with_max_exponent(7);
        let refused = Session::new().define("a", &request, &mut context(limits));
        assert_limit(&error(refused), LimitField::Exponent);
        let request = at(&session, "eval", "1");
        let outcome = session.execute(&request, &mut context(limits));
        assert_eq!(text(&outcome), "1", "{operation}");
        assert_eq!(session.version(), 1);
    }
}

#[test]
fn values_that_write_no_variable_count_its_name_once() {
    // The storage of each value by the formulas of kalyx, in nodes and bytes.
    // A term that does not hold the variable does not count its name: the
    // number 3 costs 1 node and the bits of 3 and of 1 and 3 bytes more. A
    // constant polynomial counts it once, so the leading coefficient 6 costs
    // 7 bytes and the name 3, and the zero polynomial counts none.
    let cases = [
        ("expand", "3", "", 1, 6),
        ("expand", "0", "", 1, 4),
        ("expand", "abc + 3", "", 2, 13),
        ("divrem", "6", "3", 2, 10),
        ("divrem", "abc^2", "abc", 2, 7),
        ("rat-diff", "3", "", 2, 12),
        ("rat-diff", "abc/abc", "", 5, 24),
        ("factor", "6", "", 1, 10),
        ("squarefree", "6", "", 1, 10),
        ("factor", "2*abc", "", 5, 23),
    ];
    let mut measured = Vec::new();
    let mut expected = Vec::new();
    for (operation, input, divisor, nodes, bytes) in cases {
        let mut request = Request::new(operation, "abc", input);
        if !divisor.is_empty() {
            request = request.with_operand("divisor", divisor);
        }
        let mut session = Session::new();
        let committed = commit(&mut session, "p", &request);
        let cost = storage(&session, "p");
        measured.push((operation, input, cost));
        expected.push((operation, input, Storage::new(nodes, bytes)));

        // The binding costs its value and the byte of the name `p`, and a
        // commit under one byte less fails.
        let limits = Limits::new().with_max_storage_bytes(cost.bytes);
        let refused = Session::new().define("p", &request, &mut context(limits));
        assert_limit(&error(refused), LimitField::StorageBytes);
        // `Session::get` counts the value, and `session-get` the binding and
        // the copy.
        let read = at(&session, "session-get", "").with_operand("name", "p");
        for (field, by_method, by_request) in [
            (LimitField::Nodes, cost.nodes, 2 * cost.nodes),
            (LimitField::StorageBytes, cost.bytes, 2 * cost.bytes + 1),
        ] {
            let c = &mut context(storage_limit(field, by_method));
            assert!(session.get("p", 1, c).unwrap().is_some());
            let c = &mut context(storage_limit(field, by_method - 1));
            assert_limit(&session.get("p", 1, c).unwrap_err(), field);
            let c = &mut context(storage_limit(field, by_request));
            assert_eq!(text(&session.execute(&read, c)), committed);
            let c = &mut context(storage_limit(field, by_request - 1));
            assert_limit(&error(session.execute(&read, c)), field);
        }
    }
    assert_eq!(measured, expected);
}

// ---------------------------------------------------------------------------
// The requests of the forms without stored names

/// A place in a request where an operand is written as a whole: the
/// operation, the variable, the input and the operand table of a request that
/// succeeds; the operand of the place, `input` or a role; and a text that the
/// place does not read and that is no name either. The table is written as in
/// line mode, and no text of it holds a `;`.
type Place = [&'static str; 6];

const BROKEN_TERM: &str = "1 + )";
const BROKEN_SET: &str = "Icc(0, )";
const BROKEN_CONDITION: &str = "x > )";
const BROKEN_SCOPE: &str = "x:";
const BROKEN_FIELD: &str = "field(t^2 + 1, )";
const BROKEN_PRECISION: &str = "53 bits";

/// The places whose requests the fixture records, one in a line.
#[rustfmt::skip]
const PLACES: [Place; 75] = [
    ["refine", "x", "x^2 - 2", "width=1/100", "input", BROKEN_TERM],
    ["alg-root", "x", "(x - 1)^3 * (x + 2)", "index=1", "input", BROKEN_TERM],
    ["complex-roots", "x", "x^2 + 1", "", "input", BROKEN_TERM],
    ["complex-root", "x", "x^2 + 1", "index=1", "input", BROKEN_TERM],
    ["set", "", "union(Icc(-1, 1), Ioo(1, 2))", "", "input", BROKEN_SET],
    ["interval", "", "Icc(0, 1)", "", "input", BROKEN_SET],
    ["set-union", "", "Icc(0, 1)", "right=Icc(2, 3)", "input", BROKEN_SET],
    ["set-union", "", "Icc(-1, 1)", "right=Ioo(1, 2)", "right", BROKEN_SET],
    ["set-intersect", "", "Icc(0, 1)", "right=Ioi(0)", "input", BROKEN_SET],
    ["set-intersect", "", "Icc(-1, 1)", "right=Ico(1, 2)", "right", BROKEN_SET],
    ["set-difference", "", "Icc(0, 1)", "right=Ioi(0)", "input", BROKEN_SET],
    ["set-difference", "", "Icc(-1, 1)", "right=Icc(0, 0)", "right", BROKEN_SET],
    ["set-complement", "", "Icc(0, 0)", "", "input", BROKEN_SET],
    ["contains", "", "Icc(0, 1)", "point=1/2", "input", BROKEN_SET],
    ["rel-not", "x", "1/x > 0", "", "input", BROKEN_CONDITION],
    ["rel-and", "x", "x > 0", "right=x < 1", "input", BROKEN_CONDITION],
    ["rel-and", "x", "1/x > 0", "right=x <= 2", "right", BROKEN_CONDITION],
    ["rel-or", "x", "x > 0", "right=x < -1", "input", BROKEN_CONDITION],
    ["rel-or", "t", "t^2 < 1", "right=t >= 1", "right", BROKEN_CONDITION],
    ["fexpr", "", "sqrt(x^2)", "scope=x: real", "scope", BROKEN_SCOPE],
    ["f-refine", "", "sqrt(x^2)", "scope=x: positive", "scope", BROKEN_SCOPE],
    ["ask", "", "x", "property=real;scope=x: real", "scope", BROKEN_SCOPE],
    ["f-ask", "", "x", "property=positive;scope=x: negative", "scope", BROKEN_SCOPE],
    ["f-diff", "x", "sin(x)", "scope=x: real", "scope", BROKEN_SCOPE],
    ["f-series", "x", "exp(x)", "center=0;order=3;scope=x: real", "scope", BROKEN_SCOPE],
    ["f-subs", "", "x", "scope=x: real;binding=x = y", "scope", BROKEN_SCOPE],
    ["approx", "", "x", "precision=53;scope=x: real;binding=x = 2", "scope", BROKEN_SCOPE],
    ["at", "x", "(x^2 - 1)/(x - 1)", "point=2", "input", BROKEN_TERM],
    ["rat-diff", "x", "(x^2 - 1)/(x - 1)", "", "input", BROKEN_TERM],
    ["apart", "x", "1/(x^2 - 1)", "", "input", BROKEN_TERM],
    ["alg-at", "t", "t^2 + 1", "point=root(t^2 - 2, 1)", "input", BROKEN_TERM],
    ["complex-at", "t", "t^2 + 1", "point=i", "input", BROKEN_TERM],
    ["alg", "", "root(x^2 - 2, 1)", "", "input", BROKEN_TERM],
    ["radical", "", "-8", "degree=3", "input", BROKEN_TERM],
    ["minpoly", "t", "root(x^2 - 2, 1)", "", "input", BROKEN_TERM],
    ["alg-compare", "", "root(x^2 - 2, 1)", "right=1", "input", BROKEN_TERM],
    ["alg-compare", "", "1", "right=root(x^2 - 2, 1)", "right", BROKEN_TERM],
    ["alg-at", "x", "x^2", "point=root(t^2 - 2, 1)", "point", BROKEN_TERM],
    ["contains", "", "Icc(0, 2)", "point=root(x^2 - 2, 1)", "point", BROKEN_TERM],
    ["complex", "", "1 + 2*i", "", "input", BROKEN_TERM],
    ["conjugate", "", "1 + i", "", "input", BROKEN_TERM],
    ["norm2", "", "3 + 4*i", "", "input", BROKEN_TERM],
    ["principal-root", "", "-8", "degree=3", "input", BROKEN_TERM],
    ["complex-minpoly", "t", "1 + i", "", "input", BROKEN_TERM],
    ["complex-real", "", "3 + 4*i", "", "input", BROKEN_TERM],
    ["complex-imag", "", "3 + 4*i", "", "input", BROKEN_TERM],
    ["complex-equal", "", "i", "right=-i", "input", BROKEN_TERM],
    ["complex-equal", "", "1 + i", "right=1 + i", "right", BROKEN_TERM],
    ["complex-at", "x", "x^2", "point=1 + i", "point", BROKEN_TERM],
    ["number-field", "x", "x^2 + 1", "embedding=i", "embedding", BROKEN_TERM],
    ["fexpr", "", "sqrt(x^2)", "", "input", BROKEN_TERM],
    ["f-refine", "", "sqrt(x^2)", "scope=x: real", "input", BROKEN_TERM],
    ["f-ask", "", "sqrt(x^2)", "property=real;scope=x: real", "input", BROKEN_TERM],
    ["f-diff", "x", "sin(x)", "", "input", BROKEN_TERM],
    ["f-series", "x", "log(x)", "center=1;order=3", "input", BROKEN_TERM],
    ["f-subs", "", "sin(x)", "binding=x = y", "input", BROKEN_TERM],
    ["f-subs", "", "sqrt(y)", "binding=y = sin(x)", "binding", BROKEN_TERM],
    ["approx", "", "sin(x)", "precision=32;scope=-;binding=x = 1/2", "input", BROKEN_TERM],
    ["approx", "", "x", "precision=53;scope=-;binding=x = 1/3", "binding", BROKEN_TERM],
    ["mpoly", "", "x + y", "variables=x, y;monomial_order=lex", "input", BROKEN_TERM],
    ["mdiv", "", "x + y", "variables=x, y;monomial_order=lex;divisor=x", "input", BROKEN_TERM],
    ["mdiv", "", "x^2 - y^2", "variables=x, y;monomial_order=lex;divisor=x + y", "divisor", BROKEN_TERM],
    ["mgcd", "", "x + y", "variables=x, y;monomial_order=lex;right=x^2 - y^2", "input", BROKEN_TERM],
    ["mgcd", "", "x^2 - y^2", "variables=x, y;monomial_order=lex;right=x + y", "right", BROKEN_TERM],
    ["mfactor", "", "x^2 - y^2", "variables=x, y;monomial_order=lex", "input", BROKEN_TERM],
    ["mp-at", "", "x + y", "variables=x, y;monomial_order=lex;value=1;value=2", "input", BROKEN_TERM],
    ["msubs", "", "x + y", "variables=x, y;monomial_order=lex;binding=x = y", "input", BROKEN_TERM],
    ["msubs", "", "x", "variables=x, y;monomial_order=lex;binding=x = x + y", "binding", BROKEN_TERM],
    ["mdiff", "x", "x^2*y + 3*y^3", "variables=x, y;monomial_order=lex", "input", BROKEN_TERM],
    ["field-element", "", "a^(-1)", "field=field(t^2 + 1, 1)", "field", BROKEN_FIELD],
    ["field-value", "", "a^2", "field=field(t^2 + 1, 1)", "field", BROKEN_FIELD],
    ["field-element", "", "a^3", "field=field(t^2 + 1, 1)", "input", BROKEN_TERM],
    ["field-value", "", "-a", "field=field(t^2 + 1, 1)", "input", BROKEN_TERM],
    ["approx", "", "sqrt(2)", "precision=30;scope=-", "precision", BROKEN_PRECISION],
    ["simplify", "", "x + x", "", "input", BROKEN_TERM],
];

/// The name that stands for a whole operand: no reserved name, no word of the
/// input syntax, no variable of a request and never bound here.
const UNBOUND: &str = "stored";

/// The places, by operation and operand, where a session looks a name up
/// before it reads a text, so that a name without a binding is an
/// `UnknownSymbol` there and no `Syntax` error: every operand that holds a real
/// set, a condition, a scope, a number field or a precision. All other places
/// hold an expression, in which such a name is a symbol.
const LOOKED_UP: [(&str, &str); 26] = [
    ("set", "input"),
    ("interval", "input"),
    ("set-union", "input"),
    ("set-union", "right"),
    ("set-intersect", "input"),
    ("set-intersect", "right"),
    ("set-difference", "input"),
    ("set-difference", "right"),
    ("set-complement", "input"),
    ("contains", "input"),
    ("rel-not", "input"),
    ("rel-and", "input"),
    ("rel-and", "right"),
    ("rel-or", "input"),
    ("rel-or", "right"),
    ("fexpr", "scope"),
    ("f-refine", "scope"),
    ("ask", "scope"),
    ("f-ask", "scope"),
    ("f-diff", "scope"),
    ("f-series", "scope"),
    ("f-subs", "scope"),
    ("approx", "scope"),
    ("field-element", "field"),
    ("field-value", "field"),
    ("approx", "precision"),
];

/// The work that reading `UNBOUND` as the operand of a place of `LOOKED_UP`
/// takes before it fails, which the lookup of the name replaces. A precision is
/// charged as a whole before it is looked at, so the lookup adds to that.
fn work_of_reading(operation: &str, operand: &str) -> u64 {
    let c = &mut fresh();
    let read = match operand {
        "precision" => return 0,
        "scope" => parse_scope(UNBOUND, c).is_ok(),
        "field" => parse_number_field(UNBOUND, c).is_ok(),
        _ if operation.starts_with("rel-") => parse_condition(UNBOUND, c).is_ok(),
        _ => parse_real_set(UNBOUND, c).is_ok(),
    };
    assert!(!read, "{operation} {operand}");
    c.work_used()
}

/// The header of `tests/fixtures/stored_names_regression.tsv`.
const REGRESSION_HEADER: &str =
    "row\tplace\toperand\tcase\toperation\tvariable\tinput\toperands\twork\tline";

/// The request of one row of the fixture.
struct Earlier {
    /// The number of the place, counted from 1.
    place: usize,
    operand: &'static str,
    case: &'static str,
    operation: &'static str,
    variable: &'static str,
    input: String,
    operands: String,
}

impl Earlier {
    /// The request of the place `place`, with `text` for its operand when there
    /// is one. In a binding, the operand is what follows the `=`.
    fn new(place: usize, case: &'static str, text: Option<&str>) -> Self {
        let [operation, variable, input, operands, operand, _] = PLACES[place - 1];
        let (mut input, mut operands) = (String::from(input), String::from(operands));
        match text {
            None => {}
            Some(text) if operand == "input" => input = String::from(text),
            Some(text) => {
                let entries = operands.split(';').map(|entry| {
                    let (role, old) = entry.split_once('=').unwrap();
                    if role != operand {
                        return String::from(entry);
                    }
                    match old.split_once(" = ") {
                        Some((name, _)) => format!("{role}={name} = {text}"),
                        None => format!("{role}={text}"),
                    }
                });
                operands = entries.collect::<Vec<_>>().join(";");
            }
        }
        Self {
            place,
            operand,
            case,
            operation,
            variable,
            input,
            operands,
        }
    }

    fn request(&self) -> Request {
        let request = Request::new(self.operation, self.variable, &self.input);
        self.operands
            .split_terminator(';')
            .fold(request, |request, entry| {
                let (role, text) = entry.split_once('=').unwrap();
                request.with_operand(role, text)
            })
    }

    /// The columns of the row `row` before its results.
    fn columns(&self, row: usize) -> String {
        let Self {
            place,
            operand,
            case,
            operation,
            variable,
            input,
            operands,
        } = self;
        format!("{row}\t{place}\t{operand}\t{case}\t{operation}\t{variable}\t{input}\t{operands}")
    }
}

/// The requests of the fixture: at each place a text that it reads, a name and
/// a text that it does not read; `true` and `false` where a condition stands,
/// which are truth values there and no names; and `a` for an element of a
/// number field, where it is the generator of the field.
fn earlier_requests() -> Vec<Earlier> {
    let mut rows = Vec::new();
    for (index, [operation, _, _, _, operand, broken]) in PLACES.into_iter().enumerate() {
        let mut push = |case, text| rows.push(Earlier::new(index + 1, case, text));
        push("valid", None);
        push("name", Some(UNBOUND));
        push("broken", Some(broken));
        if operation.starts_with("rel-") {
            push("true", Some("true"));
            push("false", Some("false"));
        }
        if operation.starts_with("field-") && operand == "input" {
            push("generator", Some("a"));
        }
    }
    rows
}

/// The output line of `outcome` under the default limits, without its line
/// feed.
fn line(outcome: &Outcome) -> String {
    let mut line = String::from_utf8(serialize(outcome, &mut fresh()).unwrap()).unwrap();
    assert_eq!(line.pop(), Some('\n'), "{line:?}");
    line
}

/// The fields of `line`, which `tab` separates, but for the message of an
/// error: it is text for people, and another wording changes no answer.
fn fields_but_message<'a>(line: &'a str, tab: &str) -> Vec<&'a str> {
    let mut fields: Vec<&str> = line.split(tab).collect();
    if fields[0].starts_with("error") {
        fields.remove(10);
    }
    fields
}

#[test]
fn requests_of_earlier_forms_are_unchanged() {
    let rows = earlier_requests();
    assert_eq!(rows.len(), 237);
    let mut recorded = include_str!("fixtures/stored_names_regression.tsv").lines();
    assert_eq!(recorded.next(), Some(REGRESSION_HEADER));
    let recorded: Vec<&str> = recorded.collect();
    assert_eq!(recorded.len(), rows.len());
    for (index, (row, recorded)) in rows.iter().zip(recorded).enumerate() {
        let columns = row.columns(index + 1);
        let results = recorded
            .strip_prefix(&columns)
            .and_then(|rest| rest.strip_prefix('\t'))
            .unwrap_or_else(|| panic!("the fixture has another request: {recorded}"));
        let (work, answer) = results.split_once('\t').unwrap();
        let work: u64 = work.parse().unwrap();
        let answer = fields_but_message(answer, "\\t");

        let request = row.request();
        let c = &mut fresh();
        let stateless = line(&kalyx::execute(&request, c));
        assert_eq!(fields_but_message(&stateless, "\t"), answer, "{columns}");
        assert_eq!(c.work_used(), work, "{columns}");

        // A session without bindings and assumptions gives the same line and
        // charges one unit more, for its version.
        let mut session = Session::new();
        let c = &mut fresh();
        let stateful = line(&session.execute(&request, c));
        let stateful = fields_but_message(&stateful, "\t");
        if row.case == "name" && LOOKED_UP.contains(&(row.operation, row.operand)) {
            // Here it does not read the name as a text but looks it up, which
            // charges its bytes and one unit, and finds no binding.
            let index = match row.operand {
                "input" => 0,
                role => operands(&request, role).next().unwrap().0,
            };
            // A condition is read inside `ineq`. An error at the input without
            // such a frame has a line without a location.
            let (head, location) = match (index, row.operation.starts_with("rel-")) {
                (index, true) => ("error-at", format!("\t{index}>ineq#0")),
                (0, false) => ("error", String::new()),
                (index, false) => ("error-at", format!("\t{index}")),
            };
            let expected = format!("{head}\t0\t0\t0\tUnknownSymbol\t-\t-\t-\t-\t-{location}");
            assert_eq!(stateful.join("\t"), expected, "{columns}");
            let read = work_of_reading(row.operation, row.operand);
            let lookup = UNBOUND.len() as u64 + 1;
            assert_eq!(c.work_used(), work + 1 - read + lookup, "{columns}");
        } else {
            assert_eq!(stateful, answer, "{columns}");
            assert_eq!(c.work_used(), work + 1, "{columns}");
        }
        assert_eq!(session.version(), 0, "{columns}");
    }
}

// The results of the fixture are those of the library itself, so its rows show
// a change and not an error. `tests/fixtures/README.md` names the commit that
// wrote it and the command that writes it again, to a file of its own.
#[test]
#[ignore = "writes a file, which is compared with the fixture by hand"]
fn write_the_regression_fixture() {
    let mut fixture = format!("{REGRESSION_HEADER}\n");
    for (index, row) in earlier_requests().iter().enumerate() {
        let columns = row.columns(index + 1);
        let c = &mut fresh();
        let outcome = kalyx::execute(&row.request(), c);
        match row.case {
            "valid" => assert!(outcome.result().is_ok(), "{columns}: {outcome:?}"),
            "broken" => assert!(outcome.result().is_err(), "{columns}: {outcome:?}"),
            _ => {}
        }
        // A `\t` stands for a tab in the last column, so no line may hold a
        // backslash of its own.
        let line = line(&outcome);
        assert!(!line.contains(['\\', '\n', '\r']), "{columns}: {line:?}");
        let line = line.replace('\t', "\\t");
        writeln!(fixture, "{columns}\t{}\t{line}", c.work_used()).unwrap();
    }
    let path = std::env::var_os("REGRESSION_FIXTURE").map_or_else(
        || Path::new(env!("CARGO_TARGET_TMPDIR")).join("stored_names_regression.tsv"),
        PathBuf::from,
    );
    std::fs::write(path, fixture).unwrap();
}

// The published requests of `simplify` are the 669 rows of this operation in
// `vectors/library.tsv`, each under its own limit and cancellation. A session
// without bindings must read them as the stateless entry does; what the answers
// are, `tests/slices.rs` compares.
#[test]
fn published_simplify_requests_read_the_same_in_a_session() {
    let mut rows = 0;
    for row in include_str!("../vectors/library.tsv").lines().skip(1) {
        let fields: Vec<&str> = row.split('\t').collect();
        let [_, _, "simplify", input, limits, cancelled, ..] = fields[..] else {
            continue;
        };
        rows += 1;
        let work: u64 = limits.strip_prefix("max_work=").unwrap().parse().unwrap();
        let context = |work| {
            let flag = CancelFlag::new();
            if cancelled == "yes" {
                flag.cancel();
            }
            Context::new(Limits::new().with_max_work(work), flag)
        };
        let request = Request::new("simplify", "x", input);
        let c = &mut context(work);
        let stateless = line(&kalyx::execute(&request, c));
        assert!(!stateless.starts_with("answer"), "{row}: {stateless}");
        // The session charges one unit for its version, before all others.
        let s = &mut context(work + 1);
        let stateful = line(&Session::new().execute(&request, s));
        let mut expected: Vec<String> = stateless.split('\t').map(String::from).collect();
        match expected[4].as_str() {
            // That charge sees the cancellation, before any text is read.
            "Cancelled" => expected[5] = String::from("-"),
            // The limit and the work at the failure both hold the unit.
            "ResourceLimit" => {
                assert_eq!(expected[6], "Field(max_work)", "{row}");
                for field in &mut expected[8..10] {
                    let digits: String = field.chars().filter(char::is_ascii_digit).collect();
                    let more = digits.parse::<u64>().unwrap() + 1;
                    *field = field.replace(&digits, &more.to_string());
                }
            }
            _ => {}
        }
        assert_eq!(stateful, expected.join("\t"), "{row}");
        if cancelled == "no" {
            assert_eq!(s.work_used(), c.work_used() + 1, "{row}");
        }
    }
    assert_eq!(rows, 669);
}

// ---------------------------------------------------------------------------
// The assumptions of a session against a model of them

/// The six classes of the complex numbers that the properties are made of, a
/// bit for each: 0, the positive and the negative integers, the other positive
/// and the other negative real numbers, and the numbers that are not real.
const ZERO: u8 = 1;
const POSITIVE_INTEGER: u8 = 2;
const NEGATIVE_INTEGER: u8 = 4;
const OTHER_POSITIVE: u8 = 8;
const OTHER_NEGATIVE: u8 = 16;
const NOT_REAL: u8 = 32;
const EVERY_CLASS: u8 = 63;

/// The nine properties with the classes that have each.
const PROPERTIES: [(&str, u8); 9] = [
    ("complex", EVERY_CLASS),
    (
        "real",
        ZERO | POSITIVE_INTEGER | NEGATIVE_INTEGER | OTHER_POSITIVE | OTHER_NEGATIVE,
    ),
    ("integer", ZERO | POSITIVE_INTEGER | NEGATIVE_INTEGER),
    ("positive", POSITIVE_INTEGER | OTHER_POSITIVE),
    ("negative", NEGATIVE_INTEGER | OTHER_NEGATIVE),
    ("nonnegative", ZERO | POSITIVE_INTEGER | OTHER_POSITIVE),
    ("nonpositive", ZERO | NEGATIVE_INTEGER | OTHER_NEGATIVE),
    ("zero", ZERO),
    (
        "nonzero",
        POSITIVE_INTEGER | NEGATIVE_INTEGER | OTHER_POSITIVE | OTHER_NEGATIVE | NOT_REAL,
    ),
];

/// What a scope says: for each symbol the classes that are left for it. A
/// symbol for which all six are left is not there.
type Facts = BTreeMap<String, u8>;

/// The classes of a property, or those of its complement after a `!`.
fn classes(literal: &str) -> u8 {
    let name = literal.strip_prefix('!').unwrap_or(literal);
    let property = PROPERTIES.iter().find(|(known, _)| *known == name);
    let (_, classes) = property.unwrap_or_else(|| panic!("no property: {literal:?}"));
    if name == literal {
        *classes
    } else {
        EVERY_CLASS & !classes
    }
}

/// Leaves for `symbol` only those of `classes`, or gives `None` when that
/// leaves nothing.
fn narrow(facts: &mut Facts, symbol: &str, classes: u8) -> Option<()> {
    let left = facts.get(symbol).unwrap_or(&EVERY_CLASS) & classes;
    if left == 0 {
        return None;
    }
    if left != EVERY_CLASS {
        facts.insert(String::from(symbol), left);
    }
    Some(())
}

/// The facts of a well-formed scope, `-` for none, or `None` when they
/// contradict each other. This reads the texts that the tests write and those
/// that the library shows, without its parser.
fn facts(text: &str) -> Option<Facts> {
    let mut facts = Facts::new();
    if text == "-" {
        return Some(facts);
    }
    for fact in text.split(',') {
        let (symbol, literals) = fact
            .split_once(':')
            .unwrap_or_else(|| panic!("no scope: {text:?}"));
        for literal in literals.split('&') {
            narrow(&mut facts, symbol.trim(), classes(literal.trim()))?;
        }
    }
    Some(facts)
}

/// The facts of `left` and `right` together, or `None` when they contradict
/// each other.
fn both(left: &Facts, right: &Facts) -> Option<Facts> {
    let mut facts = left.clone();
    for (symbol, classes) in right {
        narrow(&mut facts, symbol, *classes)?;
    }
    Some(facts)
}

/// A value of the model: a term by its text, or a scope by its facts.
#[derive(Clone, Debug, PartialEq)]
enum Held {
    Term(String),
    Scope(Facts),
}

impl Held {
    /// Whether `text` shows this value.
    fn is_shown_by(&self, text: &str) -> bool {
        match self {
            Self::Term(term) => term == text,
            Self::Scope(scope) => facts(text).as_ref() == Some(scope),
        }
    }
}

/// What the model expects of a request.
#[derive(Clone, Debug, PartialEq)]
enum Expected {
    /// A fault with or without a span, at the operand of this index.
    Fault(FaultKind, bool, u64),
    /// A value that the request commits or returns.
    Value(Held),
    /// A value under the scope of these facts and, for a query, its text.
    Under(Facts, Option<&'static str>),
    /// The enclosure, the state or the error at the input that `approx` ends in,
    /// which the model does not compute.
    Numerical,
}

/// An input that is read without an error and has no value.
const POLE: &str = "0^(-1)";

/// The texts that `session-set` evaluates, with those of their values.
const NUMBERS: [(&str, &str); 3] = [("1 + 2", "3"), ("7/2", "7/2"), ("2^5", "32")];

/// The right sides of the bindings with the classes that each may be in; `w`
/// is a symbol without assumptions.
const VALUES: [(&str, u8); 5] = [
    ("w", EVERY_CLASS),
    ("0", ZERO),
    ("2", POSITIVE_INTEGER),
    ("-1", NEGATIVE_INTEGER),
    ("1/2", OTHER_POSITIVE),
];

/// The operands of `role` in `request`, with their operand indices.
fn operands<'a>(request: &'a Request, role: &'a str) -> impl Iterator<Item = (u64, &'a str)> {
    (1..)
        .zip(&request.operands)
        .filter(move |(_, operand)| operand.role == role)
        .map(|(index, operand)| (index, operand.text.as_str()))
}

/// The one operand of `role` in `request`.
fn operand<'a>(request: &'a Request, role: &'a str) -> &'a str {
    operands(request, role).next().unwrap().1
}

/// The state of a session, as its contract describes it.
#[derive(Clone, Default)]
struct Model {
    version: u64,
    assumptions: Facts,
    bindings: BTreeMap<String, Held>,
}

impl Model {
    /// Runs `request` and gives what it must end in. Only a request that
    /// commits changes the model.
    fn run(&mut self, request: &Request) -> Expected {
        match self.step(request) {
            Ok(expected) | Err(expected) => expected,
        }
    }

    fn step(&mut self, request: &Request) -> std::result::Result<Expected, Expected> {
        let value = match request.operation.as_str() {
            "assume" => {
                self.assumptions = self.assumed(request)?;
                Held::Scope(self.assumptions.clone())
            }
            "session-set" => {
                let value = if operand(request, "operation") == "eval" {
                    let (_, shown) = NUMBERS
                        .iter()
                        .find(|(text, _)| *text == request.input)
                        .unwrap();
                    Held::Term(String::from(*shown))
                } else {
                    Held::Scope(self.stated(request)?)
                };
                let name = String::from(operand(request, "name"));
                self.bindings.insert(name, value.clone());
                value
            }
            "session-clear" => {
                let before = self.bindings.len();
                match operands(request, "name").next() {
                    Some((_, name)) => drop(self.bindings.remove(name)),
                    None => self.bindings.clear(),
                }
                Held::Term((before - self.bindings.len()).to_string())
            }
            "assumptions" => return Ok(Expected::Value(Held::Scope(self.stated(request)?))),
            _ => return self.computed(request),
        };
        self.version += 1;
        Ok(Expected::Value(value))
    }

    /// The facts of the operand `text` at `index`, where a name stands for the
    /// scope that it binds. `dash` says whether `-` is no facts there.
    fn scope(&self, text: &str, index: u64, dash: bool) -> std::result::Result<Facts, Expected> {
        let fault = |kind, span| Err(Expected::Fault(kind, span, index));
        if text.bytes().all(|byte| byte.is_ascii_alphanumeric()) {
            return match self.bindings.get(text) {
                Some(Held::Scope(facts)) => Ok(facts.clone()),
                Some(Held::Term(_)) => fault(FaultKind::Unsupported, false),
                None => fault(FaultKind::UnknownSymbol, false),
            };
        }
        if text == BROKEN_SCOPE || (text == "-" && !dash) {
            return fault(FaultKind::Syntax, true);
        }
        match facts(text) {
            Some(facts) => Ok(facts),
            None => fault(FaultKind::ContradictoryAssumptions, true),
        }
    }

    /// The assumptions after `assume`. Both operands are read before the facts
    /// meet those of the session.
    fn assumed(&self, request: &Request) -> std::result::Result<Facts, Expected> {
        let written = self.scope(&request.input, 0, true)?;
        match operands(request, "mode").next() {
            Some((_, "replace")) => Ok(written),
            None | Some((_, "merge")) => {
                let conflict = Expected::Fault(FaultKind::ContradictoryAssumptions, false, 0);
                both(&self.assumptions, &written).ok_or(conflict)
            }
            Some((index, _)) => Err(Expected::Fault(FaultKind::Syntax, true, index)),
        }
    }

    /// The scope that `assumptions` gives: that of the session, or the scopes
    /// of the request together and without it. All of them are read before the
    /// first two are merged.
    fn stated(&self, request: &Request) -> std::result::Result<Facts, Expected> {
        let mut scopes = Vec::new();
        for (index, text) in operands(request, "scope") {
            scopes.push((index, self.scope(text, index, true)?));
        }
        let mut scopes = scopes.into_iter();
        let Some((_, mut stated)) = scopes.next() else {
            return Ok(self.assumptions.clone());
        };
        for (index, scope) in scopes {
            let conflict = Expected::Fault(FaultKind::ContradictoryAssumptions, false, index);
            stated = both(&stated, &scope).ok_or(conflict)?;
        }
        Ok(stated)
    }

    /// The outcome of an operation with a `scope`. Every operand is read before
    /// the scope meets the assumptions of the session, and the input gets its
    /// value after that, except for `ask`, which reads a term.
    fn computed(&self, request: &Request) -> std::result::Result<Expected, Expected> {
        let operation = request.operation.as_str();
        let pole = Expected::Fault(FaultKind::DivisionByZero, true, 0);
        if request.input == BROKEN_TERM {
            return Err(Expected::Fault(FaultKind::Syntax, true, 0));
        }
        if request.input == POLE && operation == "ask" {
            return Err(pole);
        }
        let mut written = (0, Facts::new());
        if let Some((index, text)) = operands(request, "scope").next() {
            written = (index, self.scope(text, index, operation == "approx")?);
        }
        for role in ["center", "order", "binding"] {
            for (index, text) in operands(request, role) {
                if text.ends_with(BROKEN_TERM) {
                    return Err(Expected::Fault(FaultKind::Syntax, true, index));
                }
            }
        }
        let (index, written) = written;
        let conflict = Expected::Fault(FaultKind::ContradictoryAssumptions, false, index);
        let mut scope = both(&self.assumptions, &written).ok_or(conflict)?;
        if request.input == POLE {
            return Err(pole);
        }
        let mut answer = None;
        match operation {
            "approx" => return Ok(Expected::Numerical),
            "ask" | "f-ask" => {
                let left = scope.get(&request.input).unwrap_or(&EVERY_CLASS);
                let asked = classes(operand(request, "property"));
                answer = Some(match (left & asked, left & !asked) {
                    (0, _) => "false; evidence: refuted",
                    (_, 0) => "true; evidence: proved",
                    _ => "unknown; evidence: unknown",
                });
            }
            "f-subs" => {
                // What the scope says of a replaced symbol must be true of its
                // value, and then leaves the scope.
                for (_, binding) in operands(request, "binding") {
                    let (symbol, text) = binding.split_once(" = ").unwrap();
                    let (_, value) = VALUES.iter().find(|(value, _)| *value == text).unwrap();
                    if scope.remove(symbol).unwrap_or(EVERY_CLASS) & value == 0 {
                        return Err(Expected::Fault(FaultKind::OutsideDomain, false, 0));
                    }
                }
            }
            _ => {}
        }
        Ok(Expected::Under(scope, answer))
    }

    /// Checks that `session` has the version, the assumptions and the bindings
    /// of the model, and that reading the assumptions commits nothing.
    fn check(&self, session: &mut Session) {
        assert_eq!(session.version(), self.version);
        let request = at(session, "assumptions", "");
        let outcome = session.execute(&request, &mut fresh());
        let assumptions = Expected::Value(Held::Scope(self.assumptions.clone()));
        check_outcome(&outcome, &request, &assumptions, None);
        let names = session.list_names(self.version, &mut fresh()).unwrap();
        assert!(names.iter().eq(self.bindings.keys()), "{names:?}");
        for (name, value) in &self.bindings {
            let shown = stored(session, name).unwrap();
            assert!(value.is_shown_by(&shown), "{name}: {shown} for {value:?}");
        }
    }
}

/// Checks `outcome` of `request` against `expected` and the version `committed`
/// that it must have committed, if any.
fn check_outcome(
    outcome: &Outcome,
    request: &Request,
    expected: &Expected,
    committed: Option<u64>,
) {
    assert_eq!(outcome.committed_context_version(), committed);
    match (expected, outcome.result()) {
        (Expected::Fault(kind, span, index), Err(error)) => {
            assert_eq!(error.kind(), ErrorKind::Fault(*kind), "{error:?}");
            assert_eq!(error.span().is_some(), *span, "{error:?}");
            let frames = error.frames().iter();
            let frames: Vec<_> = frames.map(|f| (f.name(), f.operand_index())).collect();
            assert_eq!(frames, [(request.operation.as_str(), *index)], "{error:?}");
        }
        (Expected::Numerical, Err(error)) => {
            let refused = [FaultKind::Internal, FaultKind::ContradictoryAssumptions];
            let refused = refused.map(ErrorKind::Fault);
            assert!(!refused.contains(&error.kind()), "{error:?}");
            assert_eq!(error.frames()[0].operand_index(), 0, "{error:?}");
        }
        (Expected::Numerical, Ok(_)) => {}
        (Expected::Value(_) | Expected::Under(..), Ok(_)) => {
            let line = line(outcome);
            let fields: Vec<&str> = line.split('\t').collect();
            let value = match committed {
                Some(_) => fields.strip_prefix(&["committed"]).map(|rest| &rest[4..]),
                None => fields.strip_prefix(&["answer"]).map(|rest| &rest[3..]),
            };
            let Some([kind, text, condition, assumptions]) = value else {
                panic!("another line: {line}");
            };
            match expected {
                Expected::Value(held) => {
                    let named = match held {
                        Held::Term(_) => "term",
                        Held::Scope(_) => "assumption-scope",
                    };
                    assert_eq!(
                        [*kind, *condition, *assumptions],
                        [named, "-", "-"],
                        "{line}"
                    );
                    assert!(held.is_shown_by(text), "{line} for {held:?}");
                }
                Expected::Under(scope, answer) => {
                    assert_eq!(facts(assumptions).as_ref(), Some(scope), "{line}");
                    assert!(answer.is_none_or(|answer| answer == *text), "{line}");
                }
                _ => {}
            }
        }
        _ => panic!("{outcome:?} instead of {expected:?}"),
    }
}

/// A scope for a random request: mostly facts about one or two of three
/// symbols, or a name that may bind one.
fn draw_scope(random: &mut Sequence) -> String {
    match random.index(32) {
        0 => String::from(BROKEN_SCOPE),
        1 | 2 => String::from("-"),
        3..12 => String::from(*random.pick(&["p", "p", "p", "q", "q", "q", "n", "u"])),
        _ => {
            let facts = (0..=random.index(2)).map(|_| {
                let symbol = random.pick(&["x", "y", "z"]);
                let literals = (0..=random.index(4) / 3).map(|_| {
                    let sign = random.pick(&["", "", "", "!"]);
                    let (property, _) = random.pick(&PROPERTIES);
                    format!("{sign}{property}")
                });
                format!("{symbol}: {}", literals.collect::<Vec<_>>().join("&"))
            });
            facts.collect::<Vec<_>>().join(", ")
        }
    }
}

/// A random request of an operation with a `scope`. One in 16 has an input
/// without a value, one in 16 an input that is not read, and one in five of
/// those with an operand after the scope a last one that is not read.
fn draw_computation(random: &mut Sequence) -> Request {
    let (operation, input) = *random.pick(&[
        ("fexpr", "x*y + sin(z)"),
        ("f-refine", "sqrt(x^2) + z"),
        ("ask", "x"),
        ("f-ask", "y"),
        ("f-diff", "x^2*y + sin(x)"),
        ("f-series", "exp(x) + y"),
        ("f-subs", "x + 2*y"),
        ("approx", "x + y/3"),
    ]);
    let input = match random.index(16) {
        0 => POLE,
        1 => BROKEN_TERM,
        _ => input,
    };
    let mut table: Vec<(&str, String)> = Vec::new();
    match operation {
        "ask" | "f-ask" => table.push(("property", String::from(random.pick(&PROPERTIES).0))),
        "f-diff" if random.index(2) == 0 => table.push(("order", String::from("2"))),
        "f-series" => {
            table.push(("order", String::from("3")));
            table.push(("center", String::from("0")));
        }
        "approx" => table.push(("precision", String::from("16"))),
        _ => {}
    }
    if operation == "f-subs" || operation == "approx" {
        let count = if operation == "approx" {
            2
        } else {
            random.index(3)
        };
        for symbol in &["x", "y"][..count] {
            let (value, _) = random.pick(&VALUES);
            table.push(("binding", format!("{symbol} = {value}")));
        }
    }
    if let Some((role, text)) = table.last_mut()
        && ["order", "center", "binding"].contains(role)
        && random.index(5) == 0
    {
        *text = match text.split_once(" = ") {
            Some((symbol, _)) => format!("{symbol} = {BROKEN_TERM}"),
            None => String::from(BROKEN_TERM),
        };
    }
    if operation == "approx" || random.index(4) > 0 {
        let place = random.index(table.len() + 1);
        table.insert(place, ("scope", draw_scope(random)));
    }
    with_table(Request::new(operation, "x", input), &table)
}

/// `request` with the entries of `table`.
fn with_table(request: Request, table: &[(&str, String)]) -> Request {
    table.iter().fold(request, |request, (role, text)| {
        request.with_operand(role, text)
    })
}

/// A request of a random session. The names `p` and `q` mostly bind scopes, `n`
/// mostly a number, and `u` nothing.
fn draw(random: &mut Sequence) -> Request {
    let scopes = |random: &mut Sequence, most: usize| -> Vec<(&str, String)> {
        (0..random.index(most + 1))
            .map(|_| ("scope", draw_scope(random)))
            .collect()
    };
    let set = |name: &str, operation: &str, input: &str| {
        Request::new("session-set", "", input)
            .with_operand("name", name)
            .with_operand("operation", operation)
    };
    match random.index(16) {
        0..4 => {
            let request = Request::new("assume", "", &draw_scope(random));
            match random.index(16) {
                0..6 => request.with_operand("mode", "replace"),
                6..9 => request.with_operand("mode", "merge"),
                9 => request.with_operand("mode", "drop"),
                _ => request,
            }
        }
        4 | 5 => with_table(Request::new("assumptions", "", ""), &scopes(random, 3)),
        6 | 7 => {
            let name = random.pick(&["p", "p", "q", "q", "n"]);
            with_table(set(name, "assumptions", ""), &scopes(random, 2))
        }
        8 => {
            let name = random.pick(&["n", "n", "q"]);
            set(name, "eval", random.pick(&NUMBERS).0)
        }
        9 => {
            let request = Request::new("session-clear", "", "");
            match random.pick(&["p", "q", "n", "n", "u", ""]) {
                &"" => request,
                name => request.with_operand("name", name),
            }
        }
        _ => draw_computation(random),
    }
}

/// What the test counts of `request`, which finds the state `model` and ends in
/// `expected`: its operation, what a success computes under, and the kind of a
/// fault with the error that it comes before.
fn labels(model: &Model, request: &Request, expected: &Expected) -> Vec<String> {
    let operation = request.operation.as_str();
    let detail = match operation {
        "assume" => operands(request, "mode").next(),
        "session-set" => operands(request, "operation").next(),
        "session-clear" => operands(request, "name").next().map(|_| (0, "of a name")),
        _ => None,
    };
    let mut labels = vec![match detail {
        Some((_, detail)) => format!("{operation} {detail}"),
        None => String::from(operation),
    }];
    let Expected::Fault(kind, span, index) = expected else {
        if !matches!(expected, Expected::Value(_)) && !model.assumptions.is_empty() {
            labels.push(String::from(match operands(request, "scope").next() {
                Some(_) => "a scope beside assumptions",
                None => "assumptions without a scope",
            }));
        }
        return labels;
    };
    let within = if *span { " with a span" } else { "" };
    labels.push(format!("{kind:?}{within}"));
    if *kind == FaultKind::ContradictoryAssumptions {
        if !span && request.input == POLE {
            labels.push(String::from("a contradiction before the pole of the input"));
        }
    } else if let Some(entry) = index.checked_sub(1) {
        // Without the operand of the error, the scopes contradict each other.
        let mut shorter = request.clone();
        shorter.operands.remove(usize::try_from(entry).unwrap());
        let conflict = FaultKind::ContradictoryAssumptions;
        if let Expected::Fault(kind, false, _) = model.clone().run(&shorter)
            && kind == conflict
        {
            labels.push(format!("{operation}: an error before a contradiction"));
        }
    }
    labels
}

/// The seed of the first random session; each has the next one.
const SEED: u64 = 0x5EED_0000_0000_0C00;
const SESSIONS: u64 = 256;
const REQUESTS: u64 = 40;

/// The least number of requests of each label, about two thirds of what the
/// seed gives, so that a change of the generator does not leave one out.
const LEAST: [(&str, u64); 33] = [
    ("fexpr", 310),
    ("f-refine", 310),
    ("ask", 300),
    ("f-ask", 310),
    ("f-diff", 300),
    ("f-series", 300),
    ("f-subs", 310),
    ("approx", 320),
    ("assume", 640),
    ("assume merge", 340),
    ("assume replace", 650),
    ("assume drop", 100),
    ("assumptions", 850),
    ("session-set assumptions", 860),
    ("session-set eval", 440),
    ("session-clear", 80),
    ("session-clear of a name", 330),
    ("a scope beside assumptions", 570),
    ("assumptions without a scope", 330),
    ("ContradictoryAssumptions", 300),
    ("ContradictoryAssumptions with a span", 490),
    ("UnknownSymbol", 950),
    ("Unsupported", 170),
    ("Syntax with a span", 600),
    ("DivisionByZero with a span", 100),
    ("OutsideDomain", 30),
    ("a contradiction before the pole of the input", 11),
    ("assume: an error before a contradiction", 13),
    ("assumptions: an error before a contradiction", 8),
    ("f-diff: an error before a contradiction", 2),
    ("f-series: an error before a contradiction", 4),
    ("f-subs: an error before a contradiction", 1),
    ("approx: an error before a contradiction", 6),
];

// The model reads the texts by itself and computes with sets of classes, so it
// shares nothing with the parser, the merge and the display of the library.
#[test]
fn seeded_10240_requests_follow_a_model_of_the_assumptions() {
    let mut counts: BTreeMap<String, u64> = BTreeMap::new();
    for index in 0..SESSIONS {
        let random = &mut Sequence::new(SEED + index);
        let mut session = Session::new();
        let mut model = Model::default();
        for step in 0..REQUESTS {
            let request = draw(random).with_context_version(session.version());
            let before = model.clone();
            let expected = model.run(&request);
            let committed = (model.version > before.version).then_some(model.version);
            let check = || {
                let outcome = session.execute(&request, &mut fresh());
                check_outcome(&outcome, &request, &expected, committed);
                model.check(&mut session);
            };
            support::case(
                format_args!("request {step} of session {index}: {request:?}"),
                check,
            );
            for label in labels(&before, &request, &expected) {
                *counts.entry(label).or_default() += 1;
            }
        }
    }
    for (label, least) in LEAST {
        let found = counts.get(label).copied().unwrap_or(0);
        assert!(found >= least, "{label}: {found} requests");
    }
}

/// The scopes to read back, as texts with their facts: for each set of classes
/// that one or two literals leave, one name and every pair of names; no facts
/// at all; and 200 random scopes of three to six names.
fn scopes_of_names() -> Vec<(String, Facts)> {
    let mut literals = Vec::new();
    for (property, _) in PROPERTIES {
        literals.push(String::from(property));
        literals.push(format!("!{property}"));
    }
    let mut masks: BTreeMap<u8, String> = BTreeMap::new();
    for one in &literals {
        for other in &literals {
            let left = classes(one) & classes(other);
            if left != 0 && left != EVERY_CLASS {
                masks
                    .entry(left)
                    .or_insert_with(|| format!("{one}&{other}"));
            }
        }
    }
    assert_eq!(masks.len(), 26);
    let masks: Vec<(u8, String)> = masks.into_iter().collect();

    let scope = |named: &[(&str, &(u8, String))]| {
        let texts: Vec<String> = named
            .iter()
            .map(|(name, (_, literals))| format!("{name}: {literals}"))
            .collect();
        let facts = named
            .iter()
            .map(|(name, (left, _))| (String::from(*name), *left));
        (texts.join(", "), facts.collect())
    };
    let mut scopes = vec![(String::from("-"), Facts::new())];
    for one in &masks {
        scopes.push(scope(&[("x", one)]));
        scopes.extend(masks.iter().map(|other| scope(&[("x", one), ("y", other)])));
    }
    let random = &mut Sequence::new(0x5EED_0000_0000_0D00);
    for _ in 0..200 {
        let mut names = vec!["x", "y", "X", "x1", "x_1", "xy", "_x", "alpha"];
        let named: Vec<_> = (0..3 + random.index(4))
            .map(|_| {
                let name = names.swap_remove(random.index(names.len()));
                (name, random.pick(&masks))
            })
            .collect();
        scopes.push(scope(&named));
    }
    scopes
}

// Reading a text back gives the same text, and the test reads it once more by
// itself: a display that left a fact out would also be stable.
#[test]
fn every_scope_of_two_names_reads_back() {
    let scopes = scopes_of_names();
    assert_eq!(scopes.len(), 1 + 26 + 676 + 200);
    let run = |session: &mut Session, operation, input: &str, operand: (&str, &str)| {
        let request = at(session, operation, input).with_operand(operand.0, operand.1);
        text(&session.execute(&request, &mut fresh()))
    };
    let (mut first, mut second) = (Session::new(), Session::new());
    let replace = ("mode", "replace");
    for (written, expected) in scopes {
        let committed = run(&mut first, "assume", &written, replace);
        let shown = value(&mut first, "assumptions", "");
        assert_eq!(committed, shown, "{written}");
        assert_eq!(
            facts(&shown).as_ref(),
            Some(&expected),
            "{written}: {shown}"
        );
        assert_eq!(shown == "-", expected.is_empty(), "{written}: {shown}");
        // The second session still holds the scope before this one, which
        // neither answer may take over.
        let read = run(&mut second, "assumptions", "", ("scope", &shown));
        assert_eq!(read, shown, "{written}");
        let assumed = run(&mut second, "assume", &shown, replace);
        assert_eq!(assumed, shown, "{written}");
    }
}

// ---------------------------------------------------------------------------
// Stored names against the same requests with the values written out

/// A value that the random sessions bind to their names.
struct Sample {
    kind: &'static str,
    /// The request that makes it: the operation, the variable, the input and
    /// the operand table, whose entries a `|` separates.
    made_by: [&'static str; 4],
    /// The text that stands for the value inside an expression. For a relation
    /// it is the set of the solutions, and empty when that is not known; for a
    /// ball it is the right side of a binding of `approx`.
    inside: &'static str,
    /// The text that stands for the value as a whole operand. For a series it is
    /// the coefficient of the third power, and empty when that is not known; for
    /// a ball it is the ball of the value plus one.
    whole: &'static str,
}

const fn sample(
    kind: &'static str,
    made_by: [&'static str; 4],
    inside: &'static str,
    whole: &'static str,
) -> Sample {
    Sample {
        kind,
        made_by,
        inside,
        whole,
    }
}

const LEX: &str = "variables=x, y|monomial_order=lex";
const GRLEX: &str = "variables=x, y|monomial_order=grlex";

/// A rational function is written as its reduced quotient and one term
/// `0/(...)` for each of its conditions, which keeps the excluded points. The
/// first two values are those that the variable `x` of the requests may get.
#[rustfmt::skip]
static SAMPLES: [Sample; 53] = [
    sample("term", ["eval", "", "7/2", ""], "(7/2)", ""),
    sample("term", ["simplify", "", "x + 1", ""], "(x + 1)", ""),
    sample("term", ["simplify", "", "1/(x - 1)", ""], "(1/(x - 1))", ""),
    sample("roots", ["roots", "x", "x^2 - 2", ""], "", "x^2 - 2"),
    sample("roots", ["roots", "t", "(t - 1)^2*(t + 2)", ""], "", "(x - 1)^2*(x + 2)"),
    sample("complex-roots", ["complex-roots", "x", "x^2 + 1", ""], "", "x^2 + 1"),
    sample("complex-roots", ["complex-roots", "t", "t^2 - 2*t + 2", ""], "", "x^2 - 2*x + 2"),
    sample("real-set", ["set", "", "Icc(0, 1)", ""], "", "Icc(0, 1)"),
    sample("real-set", ["set", "", "union(Iio(0), Ioi(1))", ""], "", "union(Iio(0), Ioi(1))"),
    sample("relation", ["ineq", "x", "x > 0", ""], "Ioi(0)", "x > 0"),
    sample("relation", ["ineq", "x", "1/x <= 1", ""], "union(Iio(0), Ici(1))", "1/x <= 1"),
    sample("relation", ["ineq", "t", "t^2 < 4", ""], "Ioo(-2, 2)", "t^2 < 4"),
    sample("relation", ["ineq", "x", "sin(x) > 0", ""], "", "sin(x) > 0"),
    sample("assumption-scope", ["assumptions", "", "", "scope=x: real"], "", "x: real"),
    sample("assumption-scope", ["assumptions", "", "", "scope=x: positive"], "", "x: positive"),
    sample("assumption-scope", ["assumptions", "", "", "scope=-"], "", "-"),
    sample("rational-function", ["rat-diff", "x", "((x^2 - 1)/(x - 1))^2/2", ""],
        "(x + 1 + 0/(x - 1))", ""),
    sample("rational-function", ["rat-diff", "x", "(x^2 - 1)/(x^2 - x)", ""],
        "(-1/x^2 + 0/(x^2 - x))", ""),
    sample("partial-fractions", ["apart", "x", "1/(x^2 - 1)", ""], "(1/(x^2 - 1))", ""),
    sample("partial-fractions", ["apart", "x", "(x^2 - 1)/(x^2 - x)", ""],
        "((x + 1)/x + 0/(x^2 - x))", ""),
    sample("real-algebraic", ["alg", "", "root(x^2 - 2, 1)", ""], "root(x^2 - 2, 1)", ""),
    sample("real-algebraic", ["alg", "", "1/2", ""], "(1/2)", ""),
    sample("complex-algebraic", ["complex", "", "1 + i", ""], "(1 + i)", ""),
    sample("complex-algebraic", ["complex", "", "i", ""], "i", ""),
    sample("complex-algebraic", ["complex", "", "croot(x^2 + x + 1, 1)", ""],
        "croot(x^2 + x + 1, 1)", ""),
    sample("function-value", ["fexpr", "", "sqrt(x^2)", ""], "sqrt(x^2)", ""),
    sample("function-value", ["fexpr", "", "sin(x)", ""], "sin(x)", ""),
    sample("function-value", ["fexpr", "", "log(x)", ""], "log(x)", ""),
    sample("function-value", ["fexpr", "", "cos(1)", ""], "cos(1)", ""),
    sample("function-value", ["fexpr", "", "sqrt(x^2)", "scope=x: real"], "sqrt(x^2)", ""),
    sample("factorization", ["factor", "x", "x^2 - 1", ""], "((x - 1)*(x + 1))", ""),
    sample("factorization", ["factor", "x", "2*x^3 - 2*x^2", ""], "(2*(x - 1)*x^2)", ""),
    sample("squarefree", ["squarefree", "x", "x^3 - x^2", ""], "((x - 1)*x^2)", ""),
    sample("squarefree", ["squarefree", "x", "x^2 - 1", ""], "(x^2 - 1)", ""),
    sample("multivariate-polynomial", ["mpoly", "", "x + y", LEX], "(x + y)", ""),
    sample("multivariate-polynomial", ["mpoly", "", "x - y", GRLEX], "(x - y)", ""),
    sample("multivariate-factorization", ["mfactor", "", "x^2 - y^2", LEX],
        "((x + y)*(x - y))", ""),
    sample("multivariate-factorization", ["mfactor", "", "2*x*y", GRLEX], "(2*x*y)", ""),
    sample("number-field", ["number-field", "x", "x^2 + 1", "embedding=i"],
        "", "field(x^2 + 1, 1)"),
    sample("number-field", ["number-field", "x", "x^2 - 2", "embedding=root(x^2 - 2, 1)"],
        "", "field(x^2 - 2, 1)"),
    sample("field-element", ["field-element", "", "a^(-1)", "field=field(x^2 + 1, 1)"],
        "(-i)", "a^(-1)"),
    sample("field-element", ["field-element", "", "1 + 2*a", "field=field(x^2 + 1, 1)"],
        "(1 + 2*i)", "1 + 2*a"),
    sample("field-element", ["field-element", "", "a", "field=field(x^2 - 2, 1)"],
        "root(x^2 - 2, 1)", "a"),
    sample("precision", ["precision", "", "53", "rounding=nearest"], "", "53"),
    sample("precision", ["precision", "", "24", "rounding=down|abs_tolerance=4|rel_tolerance=1"], "",
        "bits: 24; rounding: down; abs: 4; rel: 1; guards: 16..256; iterations: 4096"),
    sample("real-ball", ["ball", "", "16", "real_lower=1|real_upper=2"], "[1, 2]", "[2, 3]"),
    sample("real-ball", ["ball", "", "16", "real_lower=3/2|real_upper=3/2"],
        "[3/2, 3/2]", "[5/2, 5/2]"),
    sample("complex-ball", ["ball", "", "16", "real_lower=1|real_upper=2|imag_lower=0|imag_upper=1"],
        "([1, 2], [0, 1])", "([2, 3], [0, 1])"),
    sample("rounded-real", ["round", "", "1/3", "bits=8|rounding=nearest"], "(171/512)", ""),
    sample("series", ["f-series", "x", "sin(x)", "center=0|order=5"], "", "-1/6"),
    sample("series", ["f-series", "x", "exp(x)", "center=0|order=4"], "", "1/6"),
    sample("series", ["f-series", "x", "sin(x)", "center=0|order=2"], "", ""),
    sample("divrem", ["divrem", "x", "x^2", "divisor=x"], "", ""),
];

/// How an operand reads a text that is, or holds, a name.
#[derive(Clone, Copy)]
enum Reads {
    /// Only as the name of a binding: every other text of the operand is in a
    /// grammar in which no name stands.
    Name,
    /// As the name of a binding, but for the generator `a`, and any other text
    /// as an element in which no name is looked up.
    Element,
    /// As an expression, which takes the kinds of `WRITTEN` and these.
    Text(&'static [&'static str]),
}

/// The kinds that stand in every expression, by the text of their terms.
const WRITTEN: [&str; 7] = [
    "term",
    "real-algebraic",
    "complex-algebraic",
    "rational-function",
    "partial-fractions",
    "factorization",
    "squarefree",
];

/// The kinds that `simplify` takes as an expression also when the name is its
/// whole input. It returns every other kind as it is.
const SIMPLIFIED: [&str; 4] = ["term", "rational-function", "factorization", "squarefree"];

const FUNCTION: &[&str] = &["function-value", "multivariate-polynomial", "field-element"];
const NUMERICAL: &[&str] = &[
    "function-value",
    "multivariate-polynomial",
    "field-element",
    "real-ball",
    "complex-ball",
    "rounded-real",
];
const MULTIVARIATE: &[&str] = &["multivariate-polynomial", "multivariate-factorization"];

/// Requests that take a name at the same sort of operand: how it reads the
/// name, the kinds that it is for, and the requests, written as those of
/// `Sample`, with a `?` for the text with the name.
type Group = (Reads, &'static [&'static str], &'static [[&'static str; 4]]);

/// The operands whose whole text may be a name, each in one request, but for
/// those that are read with `literal_input`: `tests/collection_commands.rs`
/// and `tests/iterator_commands.rs` have those.
#[rustfmt::skip]
static GROUPS: [Group; 16] = [
    (Reads::Name, &["real-set", "relation"], &[
        ["set", "", "?", ""],
        ["interval", "", "?", ""],
        ["set-union", "", "?", "right=Icc(2, 3)"],
        ["set-union", "", "Icc(2, 3)", "right=?"],
        ["set-intersect", "", "?", "right=Ioi(0)"],
        ["set-intersect", "", "Icc(-1, 1)", "right=?"],
        ["set-difference", "", "?", "right=Ioi(0)"],
        ["set-difference", "", "Icc(0, 2)", "right=?"],
        ["set-complement", "", "?", ""],
        ["contains", "", "?", "point=1/2"],
    ]),
    (Reads::Name, &["relation"], &[
        ["rel-not", "x", "?", ""],
        ["rel-and", "x", "?", "right=x < 1"],
        ["rel-and", "x", "x < 1", "right=?"],
        ["rel-or", "x", "?", "right=x < -1"],
        ["rel-or", "x", "x < -1", "right=?"],
    ]),
    (Reads::Name, &["assumption-scope"], &[
        ["fexpr", "", "sqrt(x^2)", "scope=?"],
        ["f-refine", "", "sqrt(x^2)", "scope=?"],
        ["ask", "", "x", "property=real|scope=?"],
        ["f-ask", "", "x", "property=positive|scope=?"],
        ["f-diff", "x", "sin(x)", "scope=?"],
        ["f-series", "x", "exp(x)", "center=0|order=3|scope=?"],
        ["f-subs", "", "x", "binding=x = y|scope=?"],
        ["approx", "", "x", "precision=24|scope=?|binding=x = 2"],
        ["assume", "", "?", ""],
        ["assumptions", "", "", "scope=?"],
    ]),
    (Reads::Name, &["number-field"], &[
        ["field-element", "", "a^(-1)", "field=?"],
        ["field-value", "", "1 + a", "field=?"],
    ]),
    (Reads::Name, &["precision"], &[
        ["approx", "", "sqrt(2)", "precision=?|scope=-|binding=x = 2"],
    ]),
    (Reads::Name, &["series"], &[
        ["series-coeff", "", "?", "power=3"],
    ]),
    (Reads::Element, &["field-element"], &[
        ["field-element", "", "?", "field=field(x^2 + 1, 1)"],
        ["field-value", "", "?", "field=field(x^2 + 1, 1)"],
    ]),
    (Reads::Text(&[]), &["roots"], &[
        ["refine", "x", "?", "width=1/100"],
        ["alg-root", "x", "?", "index=1"],
    ]),
    (Reads::Text(&[]), &["complex-roots"], &[
        ["complex-roots", "x", "?", ""],
        ["complex-root", "x", "?", "index=0"],
    ]),
    (Reads::Text(&[]), &["rational-function", "partial-fractions"], &[
        ["at", "x", "?", "point=-1"],
        ["rat-diff", "x", "?", ""],
        ["apart", "x", "?", ""],
        ["alg-at", "x", "?", "point=root(x^2 - 2, 1)"],
        ["complex-at", "x", "?", "point=1 + i"],
    ]),
    (Reads::Text(&[]), &["real-algebraic"], &[
        ["alg", "", "?", ""],
        ["radical", "", "?", "degree=2"],
        ["minpoly", "x", "?", ""],
        ["alg-compare", "", "?", "right=1"],
        ["alg-compare", "", "1", "right=?"],
        ["alg-at", "x", "x^2", "point=?"],
        ["contains", "", "Icc(0, 2)", "point=?"],
    ]),
    (Reads::Text(&[]), &["complex-algebraic", "real-algebraic"], &[
        ["complex", "", "?", ""],
        ["conjugate", "", "?", ""],
        ["norm2", "", "?", ""],
        ["principal-root", "", "?", "degree=2"],
        ["complex-minpoly", "x", "?", ""],
        ["complex-real", "", "?", ""],
        ["complex-imag", "", "?", ""],
        ["complex-equal", "", "?", "right=1 + i"],
        ["complex-equal", "", "1 + i", "right=?"],
        ["complex-at", "x", "x^2", "point=?"],
        ["number-field", "t", "t^2 + 1", "embedding=?"],
    ]),
    (Reads::Text(FUNCTION), FUNCTION, &[
        ["fexpr", "", "?", ""],
        ["f-refine", "", "?", "scope=x: positive"],
        ["f-ask", "", "?", "property=real|scope=x: real"],
        ["f-diff", "x", "?", ""],
        ["f-series", "x", "?", "center=0|order=3"],
        ["f-subs", "", "?", "binding=x = y"],
        ["f-subs", "", "sqrt(y)", "binding=y = ?"],
    ]),
    (Reads::Text(NUMERICAL), NUMERICAL, &[
        ["approx", "", "?", "precision=bits: 24; rounding: nearest; abs: 4; rel: 1; guards: 8..64; iterations: 99|\
            scope=-|binding=x = 3/2|binding=y = 2"],
        ["approx", "", "x", "precision=bits: 24; rounding: nearest; abs: 4; rel: 1; guards: 8..64; iterations: 99|\
            scope=-|binding=x = ?"],
    ]),
    (Reads::Text(MULTIVARIATE), MULTIVARIATE, &[
        ["mpoly", "", "?", LEX],
        ["mdiv", "", "?", "variables=x, y|monomial_order=lex|divisor=x"],
        ["mdiv", "", "x^2 - y^2", "variables=x, y|monomial_order=lex|divisor=?"],
        ["mgcd", "", "?", "variables=x, y|monomial_order=lex|right=x^2 - y^2"],
        ["mgcd", "", "x^2 - y^2", "variables=x, y|monomial_order=lex|right=?"],
        ["mfactor", "", "?", LEX],
        ["mp-at", "", "?", "variables=x, y|monomial_order=lex|value=1|value=2"],
        ["msubs", "", "?", "variables=x, y|monomial_order=lex|binding=x = y"],
        ["msubs", "", "x", "variables=x, y|monomial_order=lex|binding=x = ?"],
        ["mdiff", "x", "?", LEX],
    ]),
    (Reads::Text(&[]), &[
        "term", "roots", "complex-roots", "real-set", "relation", "assumption-scope",
        "rational-function", "partial-fractions", "real-algebraic", "complex-algebraic",
        "function-value", "factorization", "squarefree", "multivariate-polynomial",
        "multivariate-factorization", "number-field", "field-element", "precision",
        "real-ball", "complex-ball", "rounded-real", "series", "divrem",
    ], &[
        ["simplify", "", "?", ""],
    ]),
];

/// The names that the random sessions bind beside `x`. No request holds one but
/// `a`, the generator of a number field. A name without a binding is one of
/// those that the session at hand does not bind.
#[rustfmt::skip]
const NAMES: [&str; 22] = [
    "r", "cr", "s", "q", "S", "f", "pf", "a", "z", "w", "g", "h", "u", "p", "F", "K", "e", "P",
    "B", "T", "d", "n",
];

/// The operations that compute under a scope.
#[rustfmt::skip]
const SCOPED: [&str; 8] = [
    "fexpr", "f-refine", "ask", "f-ask", "f-diff", "f-series", "f-subs", "approx",
];

/// The request that `template` writes, with `text` for its `?`.
fn request_of(template: &[&str; 4], text: &str) -> Request {
    let [operation, variable, input, table] = template;
    let request = Request::new(operation, variable, &input.replace('?', text));
    table.split_terminator('|').fold(request, |request, entry| {
        let (role, old) = entry.split_once('=').unwrap();
        request.with_operand(role, &old.replace('?', text))
    })
}

/// The index of the operand of `template` that holds its `?`.
fn index_of(template: &[&str; 4]) -> u64 {
    if template[2] == "?" {
        return 0;
    }
    let mut entries = template[3].split('|');
    1 + entries.position(|entry| entry.contains('?')).unwrap() as u64
}

/// The text of the operand of `request` at `index`.
fn text_at(request: &Request, index: u64) -> &str {
    match index.checked_sub(1) {
        None => &request.input,
        Some(entry) => &request.operands[usize::try_from(entry).unwrap()].text,
    }
}

/// A scope that states `facts`: every property and every complement that holds
/// for the classes that are left for a symbol.
fn scope_of(facts: &Facts) -> String {
    if facts.is_empty() {
        return String::from("-");
    }
    let fact = |(symbol, left): (&String, &u8)| {
        let literals = PROPERTIES
            .iter()
            .flat_map(|(name, _)| [String::from(*name), format!("!{name}")])
            .filter(|literal| left & classes(literal) == *left);
        format!("{symbol}: {}", literals.collect::<Vec<_>>().join("&"))
    };
    facts.iter().map(fact).collect::<Vec<_>>().join(", ")
}

/// `request`, computed under `scope` and no other facts when its operation
/// takes a scope.
fn under(mut request: Request, scope: &Facts) -> Request {
    if !SCOPED.contains(&request.operation.as_str()) {
        return request;
    }
    let text = scope_of(scope);
    if request.operation == "approx" {
        for entry in request.operands.iter_mut().filter(|e| e.role == "scope") {
            entry.text.clone_from(&text);
        }
        return request;
    }
    request.operands.retain(|entry| entry.role != "scope");
    if !scope.is_empty() {
        request.operands.push(Operand::new("scope", &text));
    }
    request
}

/// What a name of a random session binds.
struct Stored {
    sample: &'static Sample,
    /// The facts of a scope, or those that the value was computed under.
    facts: Facts,
    /// The text that the session showed as it bound the value.
    shown: String,
}

/// One step of a random session.
enum Act {
    Set(&'static str, &'static Sample),
    Clear(Option<&'static str>),
    /// `assume` of no facts in place of those that the session holds.
    Forget,
    /// The request of a spot on this text, which is or holds this name.
    Use(Spot, &'static str, String),
}

/// One of the operands of `GROUPS`.
#[derive(Clone, Copy)]
struct Spot {
    index: usize,
    reads: Reads,
    kinds: &'static [&'static str],
    template: &'static [&'static str; 4],
}

/// What a request on stored names must end in.
enum Ending {
    /// A fault without a span at the operand of this index.
    Fault(FaultKind, u64),
    /// What this request, with the values written out, ends in.
    Written(Request),
    /// A scope of these facts.
    Scope(Facts),
    /// The number of the bindings that are gone.
    Removed(usize),
}

/// The text that stands for one with a name, with what the value of the name
/// brings: its facts, and a binding of `approx` that gives a symbol its value.
struct StandIn {
    text: String,
    facts: Facts,
    ball: Option<String>,
}

/// The state of a session that binds samples.
#[derive(Default)]
struct Names {
    version: u64,
    assumptions: Facts,
    bindings: BTreeMap<&'static str, Stored>,
}

impl Names {
    /// The next step. A spot whose kinds no name binds waits in `pending` until
    /// one does.
    fn draw(&self, random: &mut Sequence, spots: &[Spot], pending: &mut Option<Spot>) -> Act {
        // The values of the samples hold for a free `x`, so `x` gets its value
        // back before another name is bound.
        let set = |name, sample| {
            if self.bindings.contains_key("x") {
                Act::Clear(Some("x"))
            } else {
                Act::Set(name, sample)
            }
        };
        if pending.is_none() {
            match random.index(64) {
                0 | 1 => return Act::Clear(Some(*random.pick(&NAMES))),
                2 => return Act::Clear(Some("x")),
                3 => return set("x", &SAMPLES[random.index(2)]),
                4 | 5 => return set(*random.pick(&NAMES), random.pick(&SAMPLES)),
                6 if random.index(4) == 0 => return Act::Clear(None),
                7 => return Act::Forget,
                _ => {}
            }
        }
        let wanted = pending.is_some() || random.index(3) < 2;
        let spot = pending.take().unwrap_or_else(|| *random.pick(spots));
        let mut names: Vec<&'static str> = self
            .bindings
            .iter()
            .filter(|(name, _)| **name != "x")
            .filter(|(_, stored)| spot.kinds.contains(&stored.sample.kind) == wanted)
            .map(|(name, _)| *name)
            .collect();
        if wanted && names.is_empty() {
            *pending = Some(spot);
            let samples: Vec<&Sample> = SAMPLES
                .iter()
                .filter(|sample| spot.kinds.contains(&sample.kind))
                .collect();
            return set(*random.pick(&NAMES), *random.pick(&samples));
        }
        if !wanted && (names.is_empty() || random.index(4) == 0) {
            let unbound = NAMES.iter().filter(|n| !self.bindings.contains_key(*n));
            names = unbound.copied().collect();
        }
        let name = *random.pick(&names);
        let forms = match spot.reads {
            Reads::Name => 2,
            Reads::Element | Reads::Text(_) => 5,
        };
        let text = match random.index(forms) {
            0 => String::from(name),
            1 => format!(" {name}\t"),
            2 => format!("({name})"),
            3 => format!("{name} + 1"),
            _ => format!("0*{name}"),
        };
        Act::Use(spot, name, text)
    }

    /// The request of `act`.
    fn request(&self, act: &Act) -> Request {
        let request = match act {
            Act::Set(name, sample) => {
                let made_by = request_of(&sample.made_by, "");
                let request = Request::new("session-set", &made_by.variable, &made_by.input)
                    .with_operand("name", name)
                    .with_operand("operation", &made_by.operation);
                made_by.operands.iter().fold(request, |request, entry| {
                    request.with_operand(&entry.role, &entry.text)
                })
            }
            Act::Clear(name) => {
                let request = Request::new("session-clear", "", "");
                name.iter()
                    .fold(request, |request, name| request.with_operand("name", name))
            }
            Act::Forget => Request::new("assume", "", "-").with_operand("mode", "replace"),
            Act::Use(spot, _, text) => request_of(spot.template, text),
        };
        request.with_context_version(self.version)
    }

    /// The facts that `request` is computed under, with those that its stored
    /// values bring.
    fn effective(&self, request: &Request, brought: &Facts) -> Facts {
        let written = operands(request, "scope").map(|(_, text)| facts(text).unwrap());
        let all = both(&self.assumptions, brought).unwrap();
        written.fold(all, |all, one| both(&all, &one).unwrap())
    }

    /// What `act` must end in.
    fn ending(&self, act: &Act) -> Ending {
        match act {
            Act::Set(_, sample) if sample.kind == "assumption-scope" => {
                Ending::Scope(facts(sample.whole).unwrap())
            }
            Act::Set(_, sample) => {
                let request = request_of(&sample.made_by, "");
                let scope = self.effective(&request, &Facts::new());
                Ending::Written(under(request, &scope))
            }
            Act::Clear(None) => Ending::Removed(self.bindings.len()),
            Act::Clear(Some(name)) => {
                Ending::Removed(usize::from(self.bindings.contains_key(name)))
            }
            Act::Forget => Ending::Scope(Facts::new()),
            Act::Use(spot, name, text) => self.used(spot, name, text),
        }
    }

    /// What the request of `spot` on `text`, which is or holds `name`, ends in.
    fn used(&self, spot: &Spot, name: &str, text: &str) -> Ending {
        let StandIn { text, facts, ball } = match self.stand_in(spot, name, text) {
            Ok(stand_in) => stand_in,
            Err(ending) => return ending,
        };
        // The other operands hold no stored name but `x`.
        let [operation, _, input, table] = *spot.template;
        let input = self.write_out(operation, "input", input);
        let entries = table.split_terminator('|').map(|entry| {
            let (role, text) = entry.split_once('=').unwrap();
            format!("{role}={}", self.write_out(operation, role, text))
        });
        let table = entries.collect::<Vec<_>>().join("|");
        let template = [operation, spot.template[1], &input, &table];
        let mut request = request_of(&template, &text);
        if let Some(ball) = ball {
            request = request.with_operand("binding", &ball);
        }
        let scope = self.effective(&request, &facts);
        Ending::Written(under(request, &scope))
    }

    /// What stands for `text`, which is or holds `name`, in a request without a
    /// session, or the ending of a request that has no such text.
    fn stand_in(
        &self,
        spot: &Spot,
        name: &str,
        text: &str,
    ) -> std::result::Result<StandIn, Ending> {
        let [operation, variable, _, table] = *spot.template;
        let index = index_of(spot.template);
        let fault = |kind| Err(Ending::Fault(kind, index));
        let plain = |text: &str| {
            Ok(StandIn {
                text: String::from(text),
                facts: Facts::new(),
                ball: None,
            })
        };
        let is_name = text.trim() == name;
        let Some(Stored { sample, facts, .. }) = self.bindings.get(name) else {
            return match spot.reads {
                Reads::Name => fault(FaultKind::UnknownSymbol),
                Reads::Element | Reads::Text(_) => plain(text),
            };
        };
        let Sample {
            kind,
            made_by,
            inside,
            whole,
        } = **sample;
        match spot.reads {
            Reads::Name if !spot.kinds.contains(&kind) => fault(FaultKind::Unsupported),
            Reads::Name if spot.kinds.contains(&"real-set") => match (kind, inside) {
                ("relation", "") => fault(FaultKind::Unsupported),
                ("relation", solutions) => plain(solutions),
                _ => plain(whole),
            },
            Reads::Name => match kind {
                "relation" if made_by[1] != variable => fault(FaultKind::VariableMismatch),
                "series" if whole.is_empty() => fault(FaultKind::Unsupported),
                "series" => {
                    let coefficient = Request::new("fexpr", "", whole);
                    Err(Ending::Written(under(coefficient, facts)))
                }
                _ if operation == "assume" => {
                    Err(Ending::Scope(both(&self.assumptions, facts).unwrap()))
                }
                _ if operation == "assumptions" => Err(Ending::Scope(facts.clone())),
                _ => plain(whole),
            },
            Reads::Element if !is_name || name == "a" => plain(text),
            Reads::Element if kind != "field-element" => fault(FaultKind::Unsupported),
            Reads::Element if made_by[3] != table => fault(FaultKind::VariableMismatch),
            Reads::Element => plain(whole),
            Reads::Text(_) if is_name && operation == "simplify" && !SIMPLIFIED.contains(&kind) => {
                Err(match kind {
                    "assumption-scope" => Ending::Scope(facts.clone()),
                    _ => Ending::Written(under(request_of(&made_by, ""), facts)),
                })
            }
            Reads::Text(_) if is_name && kind.ends_with("roots") && kind == spot.kinds[0] => {
                plain(whole)
            }
            Reads::Text(more) if !WRITTEN.contains(&kind) && !more.contains(&kind) => {
                fault(FaultKind::Unsupported)
            }
            Reads::Text(MULTIVARIATE)
                if is_name && MULTIVARIATE.contains(&kind) && !table.starts_with(made_by[3]) =>
            {
                fault(FaultKind::VariableMismatch)
            }
            // A ball has no text inside an expression. In the input, a symbol
            // with the ball for its value stands for it; in a binding, the ball
            // that the whole right side is.
            Reads::Text(_) if kind.ends_with("-ball") && index == 0 => Ok(StandIn {
                text: text.replace(name, "stored"),
                facts: Facts::new(),
                ball: Some(format!("stored = {inside}")),
            }),
            Reads::Text(_) if kind.ends_with("-ball") => plain(if text.starts_with("0*") {
                "0"
            } else if text.ends_with("+ 1") {
                whole
            } else {
                inside
            }),
            Reads::Text(_) => Ok(StandIn {
                text: text.replace(name, inside),
                facts: facts.clone(),
                ball: None,
            }),
        }
    }

    /// The operand `text` of `role` with the values of its names written out.
    /// The polynomial of `root` has a variable of its own, the left side of a
    /// binding is no name of the session, and neither is a name in an operand
    /// that holds no expression.
    fn write_out(&self, operation: &str, role: &str, text: &str) -> String {
        const OTHERS: [&str; 6] = [
            "scope",
            "field",
            "precision",
            "variables",
            "monomial_order",
            "property",
        ];
        if OTHERS.contains(&role) || operation.starts_with("field-") {
            return String::from(text);
        }
        let (mut written, mut rest) = match text.split_once(" = ") {
            Some((left, right)) => (format!("{left} = "), right),
            None => (String::new(), text),
        };
        while let Some(start) = rest.find(|c: char| c.is_ascii_alphabetic()) {
            let (before, word) = rest.split_at(start);
            let end = word.find(|c: char| !c.is_ascii_alphanumeric());
            let mut end = end.unwrap_or(word.len());
            if &word[..end] == "root" {
                end = word.find(',').unwrap();
            }
            written.push_str(before);
            written.push_str(match self.bindings.get(&word[..end]) {
                Some(stored) => stored.sample.inside,
                None => &word[..end],
            });
            rest = &word[end..];
        }
        written + rest
    }

    /// Takes over what `act` committed, whose line shows `shown`.
    fn commit(&mut self, act: &Act, ending: Ending, shown: String) {
        self.version += 1;
        match (act, ending) {
            (Act::Set(name, sample), ending) => {
                let facts = match ending {
                    Ending::Scope(facts) => facts,
                    Ending::Written(request) => operands(&request, "scope")
                        .map(|(_, text)| facts(text).unwrap())
                        .next()
                        .unwrap_or_default(),
                    _ => panic!("a value is made without an error"),
                };
                let stored = Stored {
                    sample,
                    facts,
                    shown,
                };
                self.bindings.insert(*name, stored);
            }
            (Act::Clear(None), _) => self.bindings.clear(),
            (Act::Clear(Some(name)), _) => drop(self.bindings.remove(name)),
            (Act::Forget | Act::Use(..), Ending::Scope(facts)) => self.assumptions = facts,
            _ => panic!("only `assume` commits without a binding"),
        }
    }

    /// Checks that `session` has the version, the assumptions and the bindings
    /// of the model.
    fn check(&self, session: &mut Session) {
        assert_eq!(session.version(), self.version);
        let assumptions = value(session, "assumptions", "");
        assert_eq!(facts(&assumptions).as_ref(), Some(&self.assumptions));
        let names = session.list_names(self.version, &mut fresh()).unwrap();
        assert!(names.iter().eq(self.bindings.keys()), "{names:?}");
        for (name, binding) in &self.bindings {
            assert_eq!(
                stored(session, name).as_ref(),
                Some(&binding.shown),
                "{name}"
            );
        }
    }
}

/// The limits of a comparison. The two sides charge different work, so neither
/// may come near that limit. The algebraic numbers of four conjugates need
/// longer integers than the default limit allows.
fn wide() -> Limits {
    Limits::new()
        .with_max_work(10_000_000)
        .with_max_integer_bits(1 << 16)
}

/// The kind, the text, the condition, the assumptions and what follows them in
/// the line of `outcome`, which is a value or a state.
fn columns(outcome: &Outcome) -> Vec<String> {
    let line = line(outcome);
    let fields: Vec<&str> = line.split('\t').collect();
    let columns = match fields[0] {
        "value" => vec!["term", fields[4], "-", "-"],
        "committed" => fields[5..].to_vec(),
        _ => fields[4..].to_vec(),
    };
    columns.into_iter().map(String::from).collect()
}

/// The names and the operand indices of the frames of `error`.
fn frames(error: &Error) -> Vec<(&str, u64)> {
    let frames = error.frames().iter();
    frames.map(|f| (f.name(), f.operand_index())).collect()
}

/// Checks that `outcome` and `expected`, which is that of the same request with
/// the values written out, are the same value, or errors of the same kind in the
/// same place, and gives the two errors.
fn check_same<'a>(outcome: &'a Outcome, expected: &'a Outcome) -> Option<(&'a Error, &'a Error)> {
    match (outcome.result(), expected.result()) {
        (Ok(_), Ok(_)) => {
            assert_eq!(columns(outcome), columns(expected));
            None
        }
        (Err(found), Err(expected)) => {
            assert!(
                matches!(expected.kind(), ErrorKind::Fault(_)),
                "{expected:?}"
            );
            assert_eq!(found.kind(), expected.kind(), "{found:?} for {expected:?}");
            assert_eq!(frames(found), frames(expected), "{found:?}");
            Some((found, expected))
        }
        _ => panic!("{outcome:?} instead of {expected:?}"),
    }
}

/// Checks `outcome` of `request` against `ending`. `known` keeps the outcomes of
/// the written requests, many of which come again.
fn check_ending(
    outcome: &Outcome,
    request: &Request,
    ending: &Ending,
    known: &mut BTreeMap<String, Outcome>,
) {
    match ending {
        Ending::Fault(kind, index) => {
            let error = outcome.result().as_ref().unwrap_err();
            assert_eq!(error.kind(), ErrorKind::Fault(*kind), "{error:?}");
            assert_eq!(error.span(), None, "{error:?}");
            let operation = request.operation.as_str();
            let mut expected = vec![(operation, *index)];
            if operation.starts_with("rel-") {
                expected.push(("ineq", 0));
            }
            assert_eq!(frames(error), expected, "{error:?}");
        }
        Ending::Written(written) => {
            let expected = known
                .entry(format!("{written:?}"))
                .or_insert_with(|| kalyx::execute(written, &mut context(wide())));
            if let Some((found, expected)) = check_same(outcome, expected) {
                // An operand with a value written out holds nothing else that
                // can fail, so its error is at a place with the name.
                let index = found.frames()[0].operand_index();
                let same = text_at(request, index) == text_at(written, index);
                let span = expected.span().filter(|_| same);
                assert_eq!(found.span(), span, "{found:?}");
            }
        }
        Ending::Scope(scope) => {
            let columns = columns(outcome);
            assert_eq!(columns[0], "assumption-scope");
            assert_eq!(facts(&columns[1]).as_ref(), Some(scope), "{columns:?}");
            assert_eq!(columns[2..], ["-", "-"]);
        }
        Ending::Removed(count) => {
            let count = count.to_string();
            assert_eq!(columns(outcome), ["term", &count, "-", "-"]);
        }
    }
}

/// The seed of the first random session with names; each has the next one.
const NAMES_SEED: u64 = 0x5EED_0000_0000_0E00;

// The model knows which kinds an operand takes and which text stands for a
// value, and no mathematics: what a request on names ends in, the same request
// with the texts written out says, without a session.
#[test]
fn seeded_10240_requests_follow_a_model_of_the_stored_names() {
    let requests = GROUPS.iter().flat_map(|(reads, kinds, templates)| {
        templates
            .iter()
            .map(move |template| (*reads, *kinds, template))
    });
    let spots: Vec<Spot> = requests
        .enumerate()
        .map(|(index, (reads, kinds, template))| Spot {
            index,
            reads,
            kinds,
            template,
        })
        .collect();
    assert_eq!(spots.len(), 78);
    let mut known = BTreeMap::new();
    // The uses of each spot, and those with a name that it is not for.
    let mut uses = vec![(0, 0); spots.len()];
    let mut mismatches = 0;
    let mut variables = 0;
    for index in 0..SESSIONS {
        let random = &mut Sequence::new(NAMES_SEED + index);
        let mut session = Session::new();
        let mut model = Names::default();
        let mut pending = None;
        for step in 0..REQUESTS {
            let act = model.draw(random, &spots, &mut pending);
            let request = model.request(&act);
            let ending = model.ending(&act);
            let failed = matches!(ending, Ending::Fault(..));
            let commits = match &act {
                Act::Use(spot, ..) => spot.template[0] == "assume" && !failed,
                _ => true,
            };
            if let Act::Use(spot, name, _) = &act {
                let stored = model.bindings.get(name);
                let taken = stored.is_some_and(|s| spot.kinds.contains(&s.sample.kind));
                uses[spot.index].0 += 1;
                uses[spot.index].1 += usize::from(!taken);
                variables += usize::from(model.bindings.contains_key("x"));
            }
            let mismatch = matches!(ending, Ending::Fault(FaultKind::VariableMismatch, _));
            mismatches += usize::from(mismatch);
            let run = || {
                let outcome = session.execute(&request, &mut context(wide()));
                let committed = commits.then(|| model.version + 1);
                assert_eq!(outcome.committed_context_version(), committed);
                check_ending(&outcome, &request, &ending, &mut known);
                if commits {
                    let shown = columns(&outcome).swap_remove(1);
                    model.commit(&act, ending, shown);
                }
                if outcome.result().is_err() || step + 1 == REQUESTS {
                    model.check(&mut session);
                }
            };
            support::case(
                format_args!("request {step} of session {index}: {request:?}"),
                run,
            );
        }
    }
    for (spot, (all, others)) in spots.iter().zip(uses) {
        let template = spot.template;
        assert!(all >= 40, "{template:?}: {all} requests");
        assert!(others >= 10, "{template:?}: {others} other names");
    }
    assert!(mismatches >= 40, "{mismatches} of another variable or ring");
    assert!(variables >= 100, "{variables} beside a value of `x`");
}

/// An expression written twice: with names, and with their values in place of
/// them, each in parentheses.
struct Twice {
    named: String,
    written: String,
    /// Whether a name stands in a part that cancels.
    cancels: bool,
}

impl Twice {
    fn new(named: &str, written: &str) -> Self {
        Self {
            named: String::from(named),
            written: String::from(written),
            cancels: false,
        }
    }

    /// Both texts of `write` on those of `self` and `other`.
    fn join(&self, other: &Self, write: impl Fn(&str, &str) -> String) -> Self {
        Self {
            named: write(&self.named, &other.named),
            written: write(&self.written, &other.written),
            cancels: self.cancels || other.cancels,
        }
    }
}

/// The names of the random expressions, the requests that bind them and the
/// texts of their values: two function values, three terms in `x`, and two closed.
const VALUES_OF_NAMES: [(&str, [&str; 2], &str); 7] = [
    ("k", ["fexpr", "x + 0/(x + 1)"], "(x + 0/(x + 1))"),
    ("q", ["fexpr", "log(x + 1)"], "log(x + 1)"),
    ("l", ["simplify", "log(x)"], "log(x)"),
    (
        "f",
        ["rat-diff", "((x^2 - 1)/(x - 1))^2/2"],
        "(x + 1 + 0/(x - 1))",
    ),
    ("y", ["simplify", "1/(x - 1)"], "(1/(x - 1))"),
    ("a", ["alg", "root(x^2 - 2, 1)"], "(root(x^2 - 2, 1))"),
    ("w", ["complex", "i"], "(i)"),
];

/// A random expression of at most `depth` levels in the names `names` of
/// `VALUES_OF_NAMES`, with small integers, with `x` when `open` holds, and with
/// a `piecewise` that `x` decides when `branches` holds. About one level in five
/// cancels what is below it.
fn draw_twice(
    random: &mut Sequence,
    depth: u32,
    names: std::ops::Range<usize>,
    (open, branches): (bool, bool),
) -> Twice {
    if depth == 0 || random.index(8) == 0 {
        return match random.index(8) {
            0..5 => {
                let (name, _, text) = *random.pick(&VALUES_OF_NAMES[names]);
                Twice::new(name, text)
            }
            5 | 6 if open => Twice::new("x", "x"),
            _ => {
                let number = format!("({})", random.next_in(-2, 3));
                Twice::new(&number, &number)
            }
        };
    }
    let form = random.index(if branches { 17 } else { 14 });
    let power = *random.pick(&["2", "3", "(-1)", "(-2)"]);
    let bound = random.next_in(-1, 2);
    let mut draw = || draw_twice(random, depth - 1, names.clone(), (open, branches));
    let left = draw();
    let one = |write: &dyn Fn(&str) -> String| left.join(&left, |a, _| write(a));
    let cancelled = |write: &dyn Fn(&str) -> String| Twice {
        cancels: left.cancels || left.named != left.written,
        ..one(write)
    };
    match form {
        0 => cancelled(&|a| format!("(0*{a})")),
        1 => cancelled(&|a| format!("({a})^0")),
        2 => cancelled(&|a| format!("({a} - {a})")),
        3 | 4 => one(&|a| format!("({a})^{power}")),
        5..8 => left.join(&draw(), |a, b| format!("({a} + {b})")),
        8..11 => left.join(&draw(), |a, b| format!("({a} - {b})")),
        11..14 => left.join(&draw(), |a, b| format!("({a}*{b})")),
        _ => left.join(&draw(), |a, b| format!("piecewise(x > {bound}, {a}, {b})")),
    }
}

/// A random condition on random expressions in `x`.
fn draw_condition(random: &mut Sequence, depth: u32) -> Twice {
    if depth == 0 || random.index(2) == 0 {
        let relation = *random.pick(&["<", "<=", ">", ">=", "==", "!="]);
        let mut draw = || draw_twice(random, 2, 3..5, (true, false));
        return draw().join(&draw(), |a, b| format!("{a} {relation} {b}"));
    }
    let left = draw_condition(random, depth - 1);
    let right = draw_condition(random, depth - 1);
    match random.index(3) {
        0 => left.join(&right, |a, _| format!("not({a})")),
        1 => left.join(&right, |a, b| format!("and({a}, {b})")),
        _ => left.join(&right, |a, b| format!("or({a}, {b})")),
    }
}

/// The part of `text` at the span of `error`, if it has one.
fn part<'a>(text: &'a str, error: &Error) -> Option<&'a str> {
    error.span().map(|span| &text[span.start()..span.end()])
}

// One random tree gives both texts, so they differ in nothing but the names.
#[test]
fn names_in_random_expressions_are_their_written_values() {
    const POINTS: [&str; 8] = ["-2", "-1", "0", "1/2", "1", "3/2", "2", "3"];
    let session = &mut with_names();
    let version = session.version();
    let mut compared = 0;
    let parts = [
        ("at", 512, "point", ""),
        ("ineq", 256, "", ""),
        ("f-subs", 512, "binding", "x = "),
        ("alg", 128, "", ""),
        ("complex", 128, "", ""),
    ];
    for (seed, (operation, count, role, left)) in (0x5EED_0000_0000_0F00..).zip(parts) {
        let random = &mut Sequence::new(seed);
        let (mut values, mut errors, mut cancelled) = (0, 0, 0);
        for index in 0..count {
            let twice = match operation {
                "ineq" => draw_condition(random, 2),
                "alg" | "complex" => draw_twice(random, 3, 5..7, (false, false)),
                _ => draw_twice(random, 3, 3..5, (true, operation == "f-subs")),
            };
            cancelled += usize::from(twice.cancels);
            let points = if role.is_empty() { &[""] } else { &POINTS[..] };
            for point in points {
                let request = |input: &str| {
                    let request = Request::new(operation, "x", input);
                    match role {
                        "" => request,
                        _ => request.with_operand(role, &format!("{left}{point}")),
                    }
                };
                let check = || {
                    let named = request(&twice.named).with_context_version(version);
                    let outcome = session.execute(&named, &mut context(wide()));
                    let written = request(&twice.written);
                    let expected = kalyx::execute(&written, &mut context(wide()));
                    let Some((found, expected)) = check_same(&outcome, &expected) else {
                        values += 1;
                        return;
                    };
                    errors += 1;
                    // The part with the error is the same in both texts when it
                    // holds no name, and the session gives no span when it does.
                    let part_of = part(&twice.written, expected).filter(|part| {
                        let mut texts = VALUES_OF_NAMES.iter().map(|(_, _, text)| text);
                        !texts.any(|text| part.contains(text))
                    });
                    assert_eq!(part(&twice.named, found), part_of, "{found:?}");
                };
                support::case(
                    format_args!("{operation} {index} at {point:?}: {}", twice.named),
                    check,
                );
            }
        }
        compared += values + errors;
        assert!(values > 0 && errors > 0, "{operation}: {values}, {errors}");
        assert!(cancelled * 10 >= count, "{operation}: {cancelled}");
    }
    assert_eq!(compared, 8_704);
    assert_eq!(session.version(), version);
}

/// A session with the names of `VALUES_OF_NAMES`.
fn with_names() -> Session {
    let mut session = Session::new();
    for (name, [operation, input], _) in VALUES_OF_NAMES {
        let request = at(&session, operation, input);
        commit(&mut session, name, &request);
    }
    session
}

// A `defined` around names is the one of the written text, or false where the
// condition of a stored function value does not hold and the text with the branch
// taken has no value.
#[test]
fn a_defined_around_random_names_loses_no_condition() {
    let mut session = with_names();
    // Its condition has no value at 1, where the function has none.
    let stored = at(&session, "fexpr", "log(1/(x - 1))");
    commit(&mut session, "r", &stored);
    let version = session.version();
    let random = &mut Sequence::new(0x5EED_0000_0000_1000);
    let (mut same, mut refused) = (0, 0);
    for index in 0..400 {
        // A function that is written out stands in for one of the numbers, and the
        // name `r` for another one.
        let twice = draw_twice(random, 3, 0..5, (true, true));
        let named = twice.named.replace("(3)", "log(x)").replace("(2)", "r");
        let written = twice.written.replace("(3)", "log(x)");
        let written = written.replace("(2)", "log(1/(x - 1))");
        for point in [-2, -1, 0, 1, 3] {
            let mut run = |is_named: bool, text: &str| {
                let request = Request::new("approx", "x", text)
                    .with_operand("precision", "24")
                    .with_operand("scope", "-")
                    .with_operand("binding", &format!("x = {point}"));
                let context = &mut context(wide());
                let outcome = if is_named {
                    session.execute(&request.with_context_version(version), context)
                } else {
                    kalyx::execute(&request, context)
                };
                match outcome.result() {
                    Ok(_) => Some(columns(&outcome)),
                    Err(error) => {
                        assert!(matches!(error.kind(), ErrorKind::Fault(_)), "{error:?}");
                        None
                    }
                }
            };
            let taken = |text: &str| {
                let mut text = String::from(text);
                for bound in -1..=2 {
                    let holds = if point > bound { "true" } else { "false" };
                    text = text.replace(&format!("x > {bound}"), holds);
                }
                text
            };
            let is = |operand: &str| format!("piecewise(defined({operand}), 1, 2)");
            let check = || {
                let found = run(true, &is(&named));
                let expected = run(false, &is(&written));
                if found == expected {
                    same += 1;
                    return;
                }
                let is_false = |it: &Vec<String>| it[1].starts_with("[2, 2]");
                assert!(
                    found.as_ref().is_some_and(is_false),
                    "{found:?} instead of {expected:?}"
                );
                // The branch that is taken has no value there either.
                assert_eq!(run(true, &taken(&named)), None, "{named}");
                refused += 1;
            };
            support::case(format_args!("{index} at {point}: {named}"), check);
        }
    }
    assert_eq!(same + refused, 2_000);
    assert!(same > 1_900 && refused > 10, "{same}, {refused}");
}

/// Every word of `text` with what `meaning` puts in its place.
fn replace_words(text: &str, meaning: impl Fn(&str) -> Option<String>) -> String {
    let is_word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let mut words = String::new();
    let mut rest = text;
    while let Some(start) = rest.find(is_word) {
        let (between, word) = rest.split_at(start);
        let end = word.find(|c| !is_word(c)).unwrap_or(word.len());
        words += between;
        words += &meaning(&word[..end]).unwrap_or_else(|| String::from(&word[..end]));
        rest = &word[end..];
    }
    words + rest
}

/// The text of the value of the name `word` of `VALUES_OF_NAMES`.
fn value_text(word: &str) -> Option<String> {
    let mut names = VALUES_OF_NAMES.iter();
    let (_, _, text) = names.find(|(name, ..)| *name == word)?;
    Some(String::from(*text))
}

/// `call` around `operand`, which stands at each `_`, with the values of the names
/// written out. The calls that bind `x` are `derivative(_, x, 1)` and
/// `substitute(_, x = x + 1)`. Most values have the symbol `x`, which these calls
/// must not bind: with such a value they bind `x_` instead, and a `derivative` that
/// has an `x` of its own in the operand is taken at `x_ = x`.
fn write_call(call: &str, operand: &str) -> String {
    let has = |is: &dyn Fn(&str) -> bool| {
        let mut words = operand.split(|c: char| !c.is_ascii_alphanumeric());
        words.any(is)
    };
    let in_x = |word: &str| value_text(word).is_some_and(|text| text.contains('x'));
    let mut written = String::from(call);
    if has(&in_x) {
        let operand = replace_words(operand, |word| match word {
            "x" => Some(String::from("x_")),
            _ => value_text(word),
        });
        let mut derivative = format!("derivative({operand}, x_, 1)");
        if has(&|word| word == "x") {
            derivative = format!("substitute({derivative}, x_ = x)");
        }
        let substitute = format!("substitute({operand}, x_ = x + 1)");
        written = written
            .replace("derivative(_, x, 1)", &derivative)
            .replace("substitute(_, x = x + 1)", &substitute);
    }
    replace_words(&written, |word| match word {
        "_" => Some(replace_words(operand, value_text)),
        _ => value_text(word),
    })
}

/// The columns of a value, or the kind of a fault.
fn found(outcome: &Outcome) -> Result<Vec<String>, ErrorKind> {
    match outcome.result() {
        Ok(_) => Ok(columns(outcome)),
        Err(error) => {
            assert!(matches!(error.kind(), ErrorKind::Fault(_)), "{error:?}");
            Err(error.kind())
        }
    }
}

// A name in the first operand of a `derivative` or a `substitute` is read as the
// text with its value written there, and the condition of a stored function value has
// the same effect there as that of the written text.
#[test]
fn random_forms_lose_no_condition_of_a_name() {
    let mut session = with_names();
    let version = session.version();
    let parts = [
        (0x5EED_0000_0000_1000, "f-subs", "derivative(_, v, 0)"),
        (0x5EED_0000_0000_1001, "f-subs", "substitute(_, v = v)"),
        // The condition of the inner `piecewise` has no value at 1.
        (
            0x5EED_0000_0000_1003,
            "approx",
            "derivative(piecewise(defined(piecewise(1/(x - 1) != 0, 3, _)), 1, 2), v, 0)",
        ),
    ];
    for (seed, operation, form) in parts {
        let random = &mut Sequence::new(seed);
        let (mut values, mut errors) = (0, 0);
        for index in 0..100 {
            // A function that is written out stands in for one of the numbers.
            let twice = draw_twice(random, 3, 0..5, (true, true));
            let [named, written] =
                [twice.named, twice.written].map(|text| text.replace("(3)", "log(x)"));
            for point in [-2, -1, 0, 1, 3] {
                let request = |text: &str| {
                    let binding = format!("x = {point}");
                    let request = Request::new(operation, "x", &form.replace('_', text))
                        .with_operand("binding", &binding);
                    match operation {
                        "approx" => request
                            .with_operand("precision", "24")
                            .with_operand("scope", "-"),
                        _ => request,
                    }
                };
                let check = || {
                    let named = request(&named).with_context_version(version);
                    let outcome = found(&session.execute(&named, &mut context(wide())));
                    let expected = kalyx::execute(&request(&written), &mut context(wide()));
                    assert_eq!(outcome, found(&expected), "{written}");
                    values += usize::from(outcome.is_ok());
                    errors += usize::from(outcome.is_err());
                };
                support::case(format_args!("{form} {index} at {point}: {named}"), check);
            }
        }
        assert_eq!(values + errors, 500);
        assert!(values > 100 && errors > 0, "{form}: {values}, {errors}");
    }
}

// The poles of a value stay where its name is written, as in the written text, also
// where the name cancels at one place and stays in a branch at another. The last four
// calls bind the symbol of the values.
#[test]
fn random_forms_keep_the_poles_of_a_name_at_its_places() {
    let mut session = with_names();
    let version = session.version();
    let forms = [
        "derivative(_, v, 0)",
        "derivative(_, v, 1)",
        "substitute(_, v = 2)",
        "derivative(substitute(_, v = 2), t, 0)",
        "piecewise(x > 0, derivative(_, v, 0), 1)",
        "0*derivative(_, x, 1) + x",
        "derivative(_, x, 1)^0",
        "derivative(_, x, 1) - derivative(_, x, 1)",
        "x*(0*substitute(derivative(_, x, 1), v = 2))",
    ];
    for (seed, form) in (0x5EED_0000_0000_1100..).zip(forms) {
        let random = &mut Sequence::new(seed);
        let (mut same, mut errors) = (0, 0);
        for _ in 0..300 {
            let named = draw_twice(random, 3, 2..5, (true, true)).named;
            let request = at(&session, "simplify", &form.replace('_', &named));
            let request = request.with_context_version(version);
            let outcome = found(&session.execute(&request, &mut context(wide())));
            let request = Request::new("simplify", "", &write_call(form, &named));
            let expected = found(&kalyx::execute(&request, &mut context(wide())));
            errors += usize::from(outcome.is_err());
            // Only a power of a power of a pole can be written in two ways, such as
            // `(y^2)^(-1)` as `((-1 + x)^(-1))^(-2)` or as `((-1 + x)^(-2))^(-1)`.
            if outcome == expected {
                same += 1;
            } else {
                let is_nested = |text: &String| text.contains(")^(-1))^") || text.contains("))^(-");
                let nested = |columns: &Vec<String>| is_nested(&columns[1]);
                assert!(outcome.as_ref().is_ok_and(nested), "{named}: {outcome:?}");
                assert!(expected.as_ref().is_ok_and(nested), "{named}: {expected:?}");
            }
        }
        assert!(same > 295 && errors > 0, "{form}: {same}, {errors}");
    }
}

// Every operand has the name `y`, whose value has the symbol `x`, and names of terms,
// of a rational function, of an algebraic and of a complex number.
#[test]
fn names_in_the_first_operand_of_a_call_are_their_written_values() {
    let mut session = with_names();
    let version = session.version();
    let calls = [
        "derivative(_, v, 0)",
        "derivative(_, x, 1)",
        "substitute(_, x = x + 1)",
        "derivative(substitute(_, v = 2), t, 0)",
        "y + derivative(_, x, 1)^2",
        "0*substitute(_, v = 2) + 0*y",
        "piecewise(x > 0, derivative(_, v, 0), l)",
        "piecewise(defined(derivative(_, v, 0)), y, l)",
    ];
    let mut errors = 0;
    for (seed, call) in (0x5EED_0000_0000_1100..).zip(calls) {
        let random = &mut Sequence::new(seed);
        let mut values = 0;
        for index in 0..200 {
            let named = draw_twice(random, 2, 2..7, (true, true)).named;
            let named = format!("{}*(y*v)", named.replace("(3)", "y"));
            let written = write_call(call, &named);
            for operation in ["simplify", "fexpr"] {
                let request = at(&session, operation, &call.replace('_', &named));
                let request = request.with_context_version(version);
                let outcome = found(&session.execute(&request, &mut context(wide())));
                let request = Request::new(operation, "x", &written);
                let expected = found(&kalyx::execute(&request, &mut context(wide())));
                assert_eq!(outcome, expected, "{operation} {index}: {call}, {named}");
                values += usize::from(outcome.is_ok());
                errors += usize::from(outcome.is_err());
            }
        }
        assert!(values > 100, "{call}: {values}");
    }
    assert!(errors > 10, "{errors}");
}

/// Whether `outcome` is the point `number`, or `None` for a fault.
fn is_number(outcome: &Outcome, number: &str) -> Option<bool> {
    match outcome.result() {
        Ok(_) => Some(columns(outcome)[1].starts_with(&format!("[{number}, {number}]"))),
        Err(error) => {
            assert!(matches!(error.kind(), ErrorKind::Fault(_)), "{error:?}");
            None
        }
    }
}

// The parts are those that a number for `N` can leave without a value, and `defined`
// can hide that. A call around such a part then has the value that the text has with
// the branches taken, where a part has a value or none for itself, or it fails as the
// text does.
#[test]
fn a_form_with_a_number_for_a_name_has_its_value_or_fails() {
    let mut session = Session::new();
    let numbers = [("n", "0"), ("o", "1")];
    for (name, number) in numbers {
        let request = at(&session, "simplify", number);
        commit(&mut session, name, &request);
    }
    let version = session.version();
    let parts = [
        "1/N",
        "log(N)",
        "1/log(N)",
        "1/(N - 1)",
        "t/N",
        "0*N + t",
        "N^0 + t",
        "piecewise(t != 2, 1/N, 5)",
        "piecewise(t > 2, N, 1/(N - 1))",
    ];
    type Holds = fn(bool, i64) -> bool;
    let conditions: [(&str, Holds); 7] = [
        ("defined(_)", |part, _| part),
        ("not(defined(_))", |part, _| !part),
        ("or(defined(_), t > 2)", |part, t| part || t > 2),
        ("and(defined(_), t > 2)", |part, t| part && t > 2),
        ("defined(piecewise(t != 2, _, 5))", |part, t| part || t == 2),
        // The condition of this one has no value itself at 2.
        ("defined(piecewise(1/(t - 2) != 0, 3, _))", |_, t| t != 2),
        ("not(defined(piecewise(t > 2, 5, _)))", |part, t| {
            !part && t <= 2
        }),
    ];
    let forms = [
        "derivative(_, v, 0)",
        "derivative(derivative(_, v, 0), u, 0)",
        "piecewise(t > 0, derivative(_, v, 0), 9)",
    ];
    let request = |input: &str, t: i64| {
        Request::new("approx", "", input)
            .with_operand("precision", "24")
            .with_operand("scope", "-")
            .with_operand("binding", &format!("t = {t}"))
    };
    let (mut values, mut errors) = (0, 0);
    for ((name, number), part) in numbers
        .iter()
        .flat_map(|name| parts.map(|part| (*name, part)))
    {
        for t in 1..=3 {
            let taken = part
                .replace('N', number)
                .replace("t != 2", &(t != 2).to_string());
            let taken = request(&taken.replace("t > 2", &(t > 2).to_string()), t);
            let taken = kalyx::execute(&taken, &mut context(wide()));
            for ((condition, holds), form) in conditions.iter().flat_map(|c| forms.map(|f| (c, f)))
            {
                let input = form.replace('_', &format!("piecewise({condition}, 3, 4)"));
                let input = input.replace('_', part);
                let named = request(&input.replace('N', name), t).with_context_version(version);
                let outcome = session.execute(&named, &mut context(wide()));
                let number_of = if holds(is_number(&taken, "0").is_some(), t) {
                    "3"
                } else {
                    "4"
                };
                if let Some(is_right) = is_number(&outcome, number_of) {
                    assert!(is_right, "{input} with {name} at {t}: {outcome:?}");
                    values += 1;
                } else {
                    let written = request(&input.replace('N', &format!("({number})")), t);
                    let written = kalyx::execute(&written, &mut context(wide()));
                    assert!(written.result().is_err(), "{input} with {name} at {t}");
                    errors += 1;
                }
            }
        }
    }
    assert_eq!(values + errors, 1_134);
    assert!(values > 300 && errors > 300, "{values}, {errors}");
}

// The name that a `substitute` binds stays inside the call when it is cancelled,
// and so does the one that a `derivative` binds in a stored value. So `eval` needs no
// value for `t`, and the condition of the function value has only the free symbol
// `x`: the call in it divides by `1 + x`, which is 0 at `x = -1` and 3 at `x = 2`.
// The `a` that the last call binds to 3 is not the stored `a`, which is 0 at `x = 5`.
// The last value would be 10, and `approx` has no rule for a `substitute`.
#[test]
fn a_cancelled_call_does_not_show_the_names_that_it_binds() {
    let session = &mut Session::new();
    define(session, "x", "3");
    let found = value(session, "eval", "0*substitute(1/t, t = x) + 1");
    assert_eq!(found, "1 + 0*substitute(t^(-1), t = 3)");

    let session = &mut Session::new();
    define(session, "u", "1 + x");
    define(session, "d", "derivative(x/u, x, 1)");
    let request = at(session, "fexpr", "derivative(d, q, 0)");
    let c = &mut fresh();
    let outcome = session.execute(&request, c);
    let shown = &columns(&outcome)[2];
    assert_eq!(
        shown,
        "defined(substitute(derivative(x_*(1 + x)^(-1), x_, 1), x_ = x))"
    );
    let condition = parse_condition(shown, c).unwrap();
    assert_eq!(condition.free_symbols(c).unwrap(), ["x"]);
    let at_two = "piecewise(defined(substitute(derivative(1/3*x_, x_, 1), x_ = 2)), 3, 4)";
    for (x, expected) in [("-1", "4"), ("2", at_two)] {
        let request = Request::new("subs", "", &format!("piecewise({shown}, 3, 4)"))
            .with_operand("binding", &format!("x = {x}"));
        let outcome = kalyx::execute(&request, &mut fresh());
        assert_eq!(columns(&outcome)[1], expected);
    }

    let session = &mut Session::new();
    define(session, "a", "x - 5");
    let input = "piecewise(defined(0*substitute(1/a, a = 3)), 10, 20) + derivative(a, v, 0)";
    let request = at(session, "approx", input)
        .with_operand("precision", "24")
        .with_operand("scope", "-")
        .with_operand("binding", "x = 5");
    let outcome = session.execute(&request, &mut fresh());
    assert_eq!(line(&outcome), "state\t0\t1\t0\tUndecided");
}

// ---------------------------------------------------------------------------
// The inventory of the earlier session tests

/// The rows of the inventory that are not run again.
const LATER: [&str; 1] = [
    // It uses a command of a later release.
    "environment::sessions::boundaries::capped_evaluations_are_values_and_states_of_their_records",
];

// The inventory of the earlier integration tests has 21 rows about sessions.
// Each but the one of `LATER` has a test of its own name in this file.
#[test]
fn every_inventory_row_of_the_sessions_has_its_test() {
    let source = include_str!("session.rs");
    let rows: Vec<&str> = include_str!("../vectors/integration_tests.tsv")
        .lines()
        .map(|line| line.split('\t').next().unwrap())
        .filter(|id| id.starts_with("environment::sessions::"))
        .collect();
    let known: BTreeSet<&str> = rows.iter().copied().collect();
    assert_eq!((rows.len(), known.len()), (21, 21));
    assert!(LATER.iter().all(|id| known.contains(id)));
    let mut tested = 0;
    for id in rows {
        let name = id.rsplit("::").next().unwrap();
        let exists = source.contains(&format!("#[test]\nfn {name}() {{"));
        assert_eq!(exists, !LATER.contains(&id), "{id}");
        tested += usize::from(exists);
    }
    assert_eq!(tested, 20);
}
