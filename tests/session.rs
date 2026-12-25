//! The session environment, as code outside the library sees it: the rows of
//! `tests/fixtures/environment.tsv` in one session, and the 17 session tests
//! of the earlier implementation that kalyx has a counterpart of, written
//! anew for its public interface.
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

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use kalyx::algebra::RationalFunction;
use kalyx::command::{Answer, serialize};
use kalyx::context::{CancelFlag, CancelProbe, Clock, Storage, StorageCost};
use kalyx::session::Session;
use kalyx::syntax::parse_scope;
use kalyx::{
    Context, Error, ErrorKind, FaultKind, LimitField, LimitId, Limits, Outcome, Request, Settled,
};

use session_replay::{Row, Step, replay, text};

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
/// before it reads a text. None does: every operand is read as a text first.
const LOOKED_UP: &[(&str, &str)] = &[];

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
            let roles: Vec<&str> = request.operands.iter().map(|o| o.role.as_str()).collect();
            let index = roles.iter().position(|role| *role == row.operand).unwrap() + 1;
            let expected = format!("error-at\t0\t0\t0\tUnknownSymbol\t-\t-\t-\t-\t-\t{index}");
            assert_eq!(stateful.join("\t"), expected, "{columns}");
            let read = &mut fresh();
            assert!(parse_scope(UNBOUND, read).is_err());
            let lookup = UNBOUND.len() as u64 + 1;
            let expected = work + 1 - read.work_used() + lookup;
            assert_eq!(c.work_used(), expected, "{columns}");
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

// ---------------------------------------------------------------------------
// The inventory of the earlier session tests

/// The rows of the inventory that need operands or operations that a later
/// change brings.
const LATER: [&str; 4] = [
    "environment::sessions::boundaries::capped_evaluations_are_values_and_states_of_their_records",
    "environment::sessions::boundaries::rational_function_bindings_keep_source_holes_through_reuse",
    "environment::sessions::examples::ex4_rational_function_bindings_keep_their_excluded_points",
    "environment::sessions::examples::ex5_typed_objects_are_copied_whole_and_never_become_scalars",
];

// The inventory of the earlier integration tests has 21 rows about sessions.
// Each but the four of `LATER` has a test of its own name in this file.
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
    assert_eq!(tested, 17);
}
