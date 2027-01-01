//! Unit tests of the session environment: its entries, the check of the
//! version, the order and the storage of a commit, the rules of the names,
//! the values that bound names stand for in operands, the assumptions of a
//! session and the operands that are one name, the values of every kind, what a
//! read costs, and the failure of representative and random requests at every
//! charge.
//!
//! They stand beside the module because they set the version of a session,
//! count the bindings that a read looks at and read the storage pool.

use std::collections::{BTreeMap, BTreeSet};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::assumptions::Assumptions;
use crate::command::{Answer, serialize};
use crate::context::{CancelFlag, CancelProbe, Clock, Storage, StorageCost};
use crate::functions::{FunctionValue, substitute_term};
use crate::numerical::{Precision, Rounding};
use crate::term::Term;
use crate::value::{List, Text, Value, find_kind};
use crate::{
    Context, Error, ErrorKind, FaultKind, LimitAmount, LimitField, LimitId, LimitScope, Limits,
    MathState, Outcome, Request, Result, Settled, Span, execute, parse,
};

use super::Session;
use super::bindings::visits;

/// The operations that need a session.
const SESSION_ONLY: [&str; 9] = [
    "session-set",
    "session-clear",
    "session-get",
    "session-vars",
    "assume",
    "assumptions",
    "series-coeff",
    "fn",
    "call",
];

/// A name of 64 bytes, longer than the storage of a small value.
const LONG_NAME: &str = "n123456789012345678901234567890123456789012345678901234567890123";

pub(crate) fn context(limits: Limits) -> Context {
    Context::new(limits, CancelFlag::new())
}

/// A context under the default limits.
pub(crate) fn fresh() -> Context {
    context(Limits::new())
}

/// The request `operation` on `input` in the variable `x`, for the present
/// version of `session`.
pub(crate) fn at(session: &Session, operation: &str, input: &str) -> Request {
    Request::new(operation, "x", input).with_context_version(session.version())
}

/// The operation, the input and the operands by role of a request.
pub(crate) type RequestTexts<'a> = (&'a str, &'a str, &'a [(&'a str, &'a str)]);

/// The request of `texts` in the variable `x`, for the present version of
/// `session`.
pub(crate) fn request(session: &Session, texts: RequestTexts) -> Request {
    let (operation, input, operands) = texts;
    let mut request = at(session, operation, input);
    for (role, text) in operands {
        request = request.with_operand(role, text);
    }
    request
}

/// Binds `name` to the value of `operation` on `input`, which succeeds.
pub(crate) fn bind(session: &mut Session, name: &str, operation: &str, input: &str) {
    let request = at(session, operation, input);
    let outcome = session.define(name, &request, &mut fresh());
    assert!(outcome.result().is_ok(), "{name}: {outcome:?}");
    assert_eq!(outcome.committed_context_version(), Some(session.version()));
}

/// The line of `outcome` under the default limits, without its line feed.
pub(crate) fn line(outcome: &Outcome) -> String {
    let bytes = serialize(outcome, &mut fresh()).unwrap();
    let text = String::from_utf8(bytes).unwrap();
    text.strip_suffix('\n').unwrap().to_owned()
}

/// The line of `request` in `session` under the default limits.
pub(crate) fn run(session: &mut Session, request: &Request) -> String {
    line(&session.execute(request, &mut fresh()))
}

/// The text of the value of `operation` on `input` in `session`, which
/// commits nothing.
pub(crate) fn value(session: &mut Session, operation: &str, input: &str) -> String {
    let request = at(session, operation, input);
    let text = run(session, &request);
    let expected = format!("value\t0\t{}\t0\t", session.version());
    text.strip_prefix(&expected)
        .unwrap_or_else(|| panic!("{input}: {text}"))
        .to_owned()
}

/// The error of `outcome`, which commits nothing.
pub(crate) fn error(outcome: Outcome) -> Error {
    assert_eq!(outcome.committed_context_version(), None);
    outcome.into_result().unwrap_err()
}

/// Asserts that `error` is the fault `kind`, without a span, whose cause
/// frames are `frames`.
pub(crate) fn assert_fault(error: &Error, kind: FaultKind, frames: &[(&str, u64)]) {
    assert_eq!(error.kind(), ErrorKind::Fault(kind), "{error:?}");
    assert_eq!(error.span(), None, "{error:?}");
    let found: Vec<(&str, u64)> = error
        .frames()
        .iter()
        .map(|frame| (frame.name(), frame.operand_index()))
        .collect();
    assert_eq!(found, frames, "{error:?}");
}

/// The exceeded limit of `error`: its field, scope and amount.
pub(crate) fn exceeded(error: &Error) -> (LimitField, Option<LimitScope>, LimitAmount) {
    let exceeded = error
        .exceeded()
        .unwrap_or_else(|| panic!("no limit: {error:?}"));
    let LimitId::Field(field) = exceeded.id() else {
        panic!("a parameter: {error:?}");
    };
    (*field, exceeded.scope(), exceeded.amount())
}

/// The version of a session, its storage, the text and the storage of the
/// value of each name, and its assumptions.
type State = (u64, Storage, Vec<(String, String, Storage)>, Assumptions);

/// What a session holds.
fn state(session: &Session) -> State {
    let c = &mut fresh();
    let mut bindings = Vec::new();
    for name in session.list_names(session.version(), c).unwrap() {
        let value = session.get(&name, session.version(), c).unwrap().unwrap();
        let text = value.display(c).unwrap();
        bindings.push((name, text, value.storage()));
    }
    let assumptions = session.bindings.assumptions().clone();
    (
        session.version(),
        session.bindings.total(),
        bindings,
        assumptions,
    )
}

/// The storage of the value that `name` has in `session`.
pub(crate) fn storage_of(session: &Session, name: &str) -> Storage {
    session.bindings.get(name).unwrap().storage()
}

/// Asserts that `session` binds `names` and no other, and that it counts the
/// storage of their values, the bytes of the names and the storage of its
/// assumptions if it has any, and nothing else.
fn assert_total(session: &Session, names: &[&str]) {
    assert_eq!(session.len(), names.len());
    let mut total = Storage::ZERO;
    for name in names {
        total = total
            .saturating_add(storage_of(session, name))
            .saturating_add(Storage::new(0, name.len() as u64));
    }
    let assumptions = session.bindings.assumptions();
    if !assumptions.is_empty() {
        total = total.saturating_add(assumptions.storage());
    }
    assert_eq!(session.bindings.total(), total);
}

/// The four typed methods as runs that give only their error.
type Typed = fn(&mut Session, u64, &mut Context) -> Result<()>;
const TYPED: [Typed; 4] = [
    |session, version, c| session.get("a", version, c).map(|_| ()),
    |session, version, c| session.list_names(version, c).map(|_| ()),
    |session, version, c| session.remove("a", version, c).map(|_| ()),
    |session, version, c| session.clear(version, c).map(|_| ()),
];

/// A context without work, one that is cancelled and one whose deadline has
/// passed, each with the kind of the error of its first charge.
fn failing_contexts() -> [(Context, ErrorKind); 3] {
    let cancelled = CancelFlag::new();
    cancelled.cancel();
    [
        (
            context(Limits::new().with_max_work(0)),
            ErrorKind::ResourceLimit,
        ),
        (Context::new(Limits::new(), cancelled), ErrorKind::Cancelled),
        (fresh().with_deadline(0), ErrorKind::DeadlineExceeded),
    ]
}

// ---------------------------------------------------------------------------
// The entries

#[test]
fn a_new_session_is_empty_at_version_zero() {
    let session = Session::new();
    assert_eq!((session.version(), session.len()), (0, 0));
    assert!(session.is_empty());
    assert_eq!(session.bindings.total(), Storage::ZERO);
}

#[test]
fn define_gives_the_outcome_of_session_set() {
    let request = Request::new("eval", "x", "1/3")
        .with_input_version(7)
        .with_settings_version(5);
    let mut defined = Session::new();
    let by_define = defined.define("a", &request, &mut fresh());
    let mut set = Session::new();
    let request = Request::new("session-set", "x", "1/3")
        .with_operand("name", "a")
        .with_operand("operation", "eval")
        .with_input_version(7)
        .with_settings_version(5);
    let by_set = set.execute(&request, &mut fresh());
    assert_eq!(line(&by_define), "committed\t7\t0\t5\t1\tterm\t1/3\t-\t-");
    assert_eq!(line(&by_define), line(&by_set));
    assert_eq!(state(&defined), state(&set));

    // The operands of the request follow the two entries that `define` adds.
    let mut session = Session::new();
    let request = Request::new("divrem", "x", "x^2").with_operand("divisor", "1/0");
    let found = error(session.define("q", &request, &mut fresh()));
    assert_eq!(found.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));
    assert_eq!(found.frames()[0].operand_index(), 3);
}

#[test]
fn session_get_reads_one_binding() {
    let mut session = Session::new();
    bind(&mut session, "a", "eval", "1/3");
    bind(&mut session, "b", "eval", "2");
    let before = state(&session);
    let request = Request::new("session-get", "", "")
        .with_operand("name", "a")
        .with_context_version(2);
    let outcome = session.execute(&request, &mut fresh());
    assert_eq!(outcome.committed_context_version(), None);
    assert_eq!(line(&outcome), "value\t0\t2\t0\t1/3");
    assert_eq!(state(&session), before);
}

#[test]
fn session_get_refuses_an_unbound_name() {
    let mut session = Session::new();
    let request = Request::new("session-get", "", "").with_operand("name", "a");
    let found = error(session.execute(&request, &mut fresh()));
    assert_fault(&found, FaultKind::UnknownSymbol, &[("session-get", 1)]);
    // The rule of the names comes before the lookup.
    let request = Request::new("session-get", "", "").with_operand("name", "pi");
    let found = error(session.execute(&request, &mut fresh()));
    assert_fault(&found, FaultKind::Unsupported, &[("session-get", 1)]);
}

#[test]
fn session_clear_removes_one_binding() {
    let mut session = Session::new();
    bind(&mut session, "a", "eval", "1");
    bind(&mut session, "b", "eval", "2");
    let request = at(&session, "session-clear", "").with_operand("name", "a");
    assert_eq!(
        run(&mut session, &request),
        "committed\t0\t2\t0\t3\tterm\t1\t-\t-"
    );
    assert_eq!(session.version(), 3);
    assert_total(&session, &["b"]);
    assert_eq!(value(&mut session, "eval", "b"), "2");
    // A name without a binding removes nothing, and commits as `remove` does.
    let request = at(&session, "session-clear", "").with_operand("name", "a");
    assert_eq!(
        run(&mut session, &request),
        "committed\t0\t3\t0\t4\tterm\t0\t-\t-"
    );
    assert_eq!(session.version(), 4);
    assert_total(&session, &["b"]);
}

#[test]
fn session_clear_removes_every_binding() {
    let mut session = Session::new();
    bind(&mut session, "a", "eval", "1");
    bind(&mut session, "b", "eval", "2");
    let request = at(&session, "session-clear", "");
    assert_eq!(
        run(&mut session, &request),
        "committed\t0\t2\t0\t3\tterm\t2\t-\t-"
    );
    assert!(session.is_empty());
    assert_eq!(session.version(), 3);
    assert_eq!(session.bindings.total(), Storage::ZERO);
    // A session without bindings has nothing to remove, and commits all the same.
    let named = |request: Request| request.with_operand("name", "a");
    let request = at(&session, "session-clear", "");
    let lines = [
        "committed\t0\t3\t0\t4\tterm\t0\t-\t-",
        "committed\t0\t4\t0\t5\tterm\t0\t-\t-",
    ];
    assert_eq!(run(&mut session, &request), lines[0]);
    let request = named(at(&session, "session-clear", ""));
    assert_eq!(run(&mut session, &request), lines[1]);
    assert_eq!(session.version(), 5);
}

#[test]
fn session_clear_refuses_an_invalid_name() {
    let mut session = Session::new();
    bind(&mut session, "a", "eval", "1");
    let before = state(&session);
    for (name, kind) in [
        ("2a", FaultKind::InvalidBinding),
        ("", FaultKind::InvalidBinding),
        ("i", FaultKind::Unsupported),
    ] {
        // A session without bindings refuses it too.
        for session in [&mut session, &mut Session::new()] {
            let request = at(session, "session-clear", "").with_operand("name", name);
            let found = error(session.execute(&request, &mut fresh()));
            assert_fault(&found, kind, &[("session-clear", 1)]);
        }
    }
    assert_eq!(state(&session), before);
}

#[test]
fn session_vars_lists_names_in_byte_order() {
    let mut session = Session::new();
    // The operation reads neither the input nor the variable.
    let request = Request::new("session-vars", "2 +", "(");
    let empty = session.execute(&request, &mut fresh());
    assert_eq!(empty.committed_context_version(), None);
    assert_eq!(line(&empty), "answer\t0\t0\t0\tlist\tlist()\t-\t-");
    for name in ["b", "B", "_", "a1", "a"] {
        bind(&mut session, name, "eval", "1");
    }
    let before = state(&session);
    let outcome = session.execute(&request.with_context_version(5), &mut fresh());
    assert_eq!(outcome.committed_context_version(), None);
    assert_eq!(
        line(&outcome),
        "answer\t0\t5\t0\tlist\tlist(\"B\", \"_\", \"a\", \"a1\", \"b\")\t-\t-"
    );
    assert_eq!(state(&session), before);
}

#[test]
fn session_vars_reads_no_role() {
    let mut session = Session::new();
    for role in ["name", "operation", "other"] {
        let request = Request::new("session-vars", "", "").with_operand(role, "a");
        let found = error(session.execute(&request, &mut fresh()));
        assert_fault(&found, FaultKind::Unsupported, &[("session-vars", 1)]);
    }
    assert_eq!(session.version(), 0);
}

// The storage of the whole list is checked after the one charge of the names
// and before the first of them is copied: under the storage of the bindings
// alone the amount is that of all the names.
#[test]
fn session_vars_checks_storage_before_it_builds_the_list() {
    let mut session = Session::new();
    for name in ["ab", "c", "def"] {
        bind(&mut session, name, "eval", "1");
    }
    let held = session.bindings.total();
    let before = state(&session);
    let request = at(&session, "session-vars", "");
    // The list costs one node and 8 bytes, and so does each text, with its
    // bytes.
    for (limits, field, required) in [
        (
            Limits::new().with_max_nodes(held.nodes),
            LimitField::Nodes,
            held.nodes + 1 + 3,
        ),
        (
            Limits::new().with_max_storage_bytes(held.bytes),
            LimitField::StorageBytes,
            held.bytes + 8 + 3 * 8 + 6,
        ),
    ] {
        let c = &mut context(limits);
        let found = error(session.execute(&request, c));
        assert_eq!(
            exceeded(&found),
            (
                field,
                Some(LimitScope::Value),
                LimitAmount::Required(required)
            )
        );
        assert_eq!(frames(&found), [("session-vars", 0)]);
        assert_eq!(c.work_used(), 1 + 3, "the version and the three names");
        assert_eq!(c.retained(), Storage::ZERO);
    }
    assert_eq!(state(&session), before);
}

#[test]
fn get_returns_a_copy_of_the_value() {
    let mut session = Session::new();
    bind(&mut session, "a", "simplify", "x + 1");
    let c = &mut fresh();
    let copy = session.get("a", 1, c).unwrap().unwrap();
    assert!(
        copy.stored_eq(session.bindings.get("a").unwrap(), c)
            .unwrap()
    );
    assert_eq!(copy.as_term().unwrap().display(c).unwrap(), "1 + x");
    // The copy outlives the binding.
    session.clear(1, c).unwrap();
    assert_eq!(copy.as_term().unwrap().display(c).unwrap(), "1 + x");
}

#[test]
fn get_tells_an_unbound_name_from_an_invalid_one() {
    let mut session = Session::new();
    bind(&mut session, "a", "eval", "1");
    assert!(session.get("b", 1, &mut fresh()).unwrap().is_none());
    let found = session.get("2a", 1, &mut fresh()).unwrap_err();
    assert_fault(&found, FaultKind::InvalidBinding, &[]);
    let found = session.get("undefined", 1, &mut fresh()).unwrap_err();
    assert_fault(&found, FaultKind::Unsupported, &[]);
}

#[test]
fn list_names_is_in_byte_order() {
    let mut session = Session::new();
    for name in ["b", "B", "_", "a1", "a"] {
        bind(&mut session, name, "eval", "1");
    }
    let names = session.list_names(5, &mut fresh()).unwrap();
    assert_eq!(names, ["B", "_", "a", "a1", "b"]);
    assert!(names.windows(2).all(|pair| pair[0] < pair[1]));
}

#[test]
fn list_names_checks_storage_before_it_allocates() {
    let mut session = Session::new();
    for name in ["ab", "c", "def"] {
        bind(&mut session, name, "eval", "1");
    }
    let exact = Limits::new().with_max_nodes(3).with_max_storage_bytes(6);
    assert_eq!(
        session.list_names(3, &mut context(exact)).unwrap(),
        ["ab", "c", "def"]
    );
    for (limits, field, required) in [
        (exact.with_max_nodes(2), LimitField::Nodes, 3),
        (exact.with_max_storage_bytes(5), LimitField::StorageBytes, 6),
    ] {
        let found = session.list_names(3, &mut context(limits)).unwrap_err();
        assert_eq!(
            exceeded(&found),
            (
                field,
                Some(LimitScope::Value),
                LimitAmount::Required(required)
            )
        );
    }
}

#[test]
fn remove_commits_one_removal() {
    let mut session = Session::new();
    bind(&mut session, "a", "eval", "1");
    bind(&mut session, "b", "eval", "2");
    assert!(session.remove("a", 2, &mut fresh()).unwrap());
    assert_eq!(session.version(), 3);
    assert_total(&session, &["b"]);
    assert!(session.get("a", 3, &mut fresh()).unwrap().is_none());
    assert_eq!(value(&mut session, "eval", "b"), "2");
}

#[test]
fn remove_of_an_unbound_name_still_commits() {
    let mut session = Session::new();
    bind(&mut session, "a", "eval", "1");
    assert!(!session.remove("b", 1, &mut fresh()).unwrap());
    assert_eq!((session.version(), session.len()), (2, 1));
    let before = state(&session);
    let found = session.remove("2a", 2, &mut fresh()).unwrap_err();
    assert_fault(&found, FaultKind::InvalidBinding, &[]);
    assert_eq!(state(&session), before);
}

#[test]
fn clear_commits_every_removal() {
    let mut session = Session::new();
    for name in ["a", "b", "c"] {
        bind(&mut session, name, "eval", "1");
    }
    assert_eq!(session.clear(3, &mut fresh()).unwrap(), 3);
    assert_eq!(session.version(), 4);
    assert!(session.is_empty());
}

#[test]
fn clear_of_an_empty_session_still_commits() {
    let mut session = Session::new();
    assert_eq!(session.clear(0, &mut fresh()).unwrap(), 0);
    assert_eq!(session.version(), 1);
}

// ---------------------------------------------------------------------------
// The version

#[test]
fn an_old_context_version_is_stale() {
    let mut session = Session::new();
    bind(&mut session, "a", "eval", "1");
    let before = state(&session);
    let found = error(session.execute(&Request::new("eval", "x", "a"), &mut fresh()));
    assert_fault(&found, FaultKind::StaleEnvironment, &[]);
    assert!(!found.message().contains(|c: char| c.is_ascii_digit()));
    // The version comes before the entries of the table and after the
    // operation.
    let request = Request::new("eval", "x", "a").with_operand("other", "1");
    let found = error(session.execute(&request, &mut fresh()));
    assert_fault(&found, FaultKind::StaleEnvironment, &[]);
    let found = error(session.execute(&Request::new("solve", "x", "a"), &mut fresh()));
    assert_fault(&found, FaultKind::Unsupported, &[]);
    assert_eq!(state(&session), before);
}

#[test]
fn typed_methods_refuse_an_old_version() {
    let mut session = Session::new();
    bind(&mut session, "a", "eval", "1");
    let before = state(&session);
    for method in TYPED {
        let c = &mut fresh();
        let found = method(&mut session, 0, c).unwrap_err();
        assert_fault(&found, FaultKind::StaleEnvironment, &[]);
        assert_eq!(c.work_used(), 1);
        assert_eq!(state(&session), before);
    }
}

#[test]
fn a_future_context_version_is_stale() {
    let mut session = Session::new();
    bind(&mut session, "a", "eval", "1");
    let request = Request::new("eval", "x", "a").with_context_version(2);
    let found = error(session.execute(&request, &mut fresh()));
    assert_fault(&found, FaultKind::StaleEnvironment, &[]);
}

#[test]
fn typed_methods_refuse_a_future_version() {
    let mut session = Session::new();
    bind(&mut session, "a", "eval", "1");
    let before = state(&session);
    for method in TYPED {
        let found = method(&mut session, 2, &mut fresh()).unwrap_err();
        assert_fault(&found, FaultKind::StaleEnvironment, &[]);
    }
    assert_eq!(state(&session), before);
}

#[test]
fn the_charge_of_the_version_check_fails_first() {
    let mut session = Session::new();
    bind(&mut session, "a", "eval", "1");
    let before = state(&session);
    for (mut c, kind) in failing_contexts() {
        let found = error(session.execute(&Request::new("eval", "x", "a"), &mut c));
        assert_eq!(found.kind(), kind);
        assert_eq!((found.span(), found.frames().len()), (None, 0));
        assert_eq!(c.work_used(), 0);
    }
    assert_eq!(state(&session), before);
}

#[test]
fn the_charge_of_a_typed_method_fails_first() {
    let mut session = Session::new();
    bind(&mut session, "a", "eval", "1");
    let before = state(&session);
    for method in TYPED {
        for (mut c, kind) in failing_contexts() {
            let found = method(&mut session, 0, &mut c).unwrap_err();
            assert_eq!(found.kind(), kind);
            assert_eq!((found.span(), found.frames().len()), (None, 0));
            assert_eq!(c.work_used(), 0);
        }
    }
    assert_eq!(state(&session), before);
}

#[test]
fn every_commit_advances_the_version_by_one() {
    let mut session = Session::new();
    for (step, request) in [
        Request::new("session-set", "x", "1")
            .with_operand("name", "a")
            .with_operand("operation", "eval"),
        Request::new("session-set", "x", "a + 1")
            .with_operand("name", "a")
            .with_operand("operation", "eval"),
        Request::new("session-clear", "", "").with_operand("name", "a"),
        Request::new("session-clear", "", ""),
    ]
    .into_iter()
    .enumerate()
    {
        let version = step as u64;
        let request = request.with_context_version(version);
        let outcome = session.execute(&request, &mut fresh());
        assert_eq!(outcome.context_version(), version);
        assert_eq!(outcome.committed_context_version(), Some(version + 1));
        assert_eq!(session.version(), version + 1);
    }
}

#[test]
fn a_result_state_commits_nothing() {
    let mut session = Session::new();
    bind(&mut session, "a", "eval", "1");
    let before = state(&session);
    let request = at(&session, "session-set", "y")
        .with_operand("name", "a")
        .with_operand("operation", "approx")
        .with_operand(
            "precision",
            "bits: 30; rounding: nearest; abs: 1/1000000; rel: 1/1000000; guards: 0..16; iterations: 100",
        )
        .with_operand("scope", "-")
        .with_operand("binding", "y = [1, 2]");
    let outcome = session.execute(&request, &mut fresh());
    assert!(matches!(
        outcome.result(),
        Ok(Settled::State(MathState::NotConverged))
    ));
    assert_eq!(outcome.committed_context_version(), None);
    assert_eq!(line(&outcome), "state\t0\t1\t0\tNotConverged");
    assert_eq!(state(&session), before);
}

#[test]
fn a_committed_term_has_nine_fields() {
    let mut session = Session::new();
    for _ in 0..3 {
        session.clear(session.version(), &mut fresh()).unwrap();
    }
    let request = Request::new("session-set", "", "1/3")
        .with_operand("name", "a")
        .with_operand("operation", "eval")
        .with_input_version(9)
        .with_context_version(3)
        .with_settings_version(4);
    let outcome = session.execute(&request, &mut fresh());
    let text = line(&outcome);
    let fields: Vec<&str> = text.split('\t').collect();
    assert_eq!(
        fields,
        ["committed", "9", "3", "4", "4", "term", "1/3", "-", "-"]
    );
    assert_eq!(
        (
            outcome.input_version(),
            outcome.context_version(),
            outcome.settings_version(),
            outcome.committed_context_version()
        ),
        (9, 3, 4, Some(4))
    );
}

#[test]
fn a_committed_ball_has_ten_fields() {
    let real = [("real_lower", "1"), ("real_upper", "2")];
    let complex = [
        ("real_lower", "1"),
        ("real_upper", "2"),
        ("imag_lower", "0"),
        ("imag_upper", "0"),
    ];
    for (kind, operands) in [("real-ball", &real[..]), ("complex-ball", &complex)] {
        let mut session = Session::new();
        let request = request(&session, ("ball", "16", operands));
        let plain = run(&mut session, &request);
        let committed = line(&session.define("a", &request, &mut fresh()));
        let fields: Vec<&str> = committed.split('\t').collect();
        assert_eq!(fields.len(), 10, "{committed}");
        assert_eq!(fields[..6], ["committed", "0", "0", "0", "1", kind]);
        // The fields after the versions are those of the line without a commit.
        let plain: Vec<&str> = plain.split('\t').collect();
        assert_eq!(plain[0], "answer");
        assert_eq!(fields[5..], plain[4..]);
    }
}

#[test]
fn a_line_that_does_not_fit_leaves_the_commit() {
    let mut session = Session::new();
    let whole = "committed\t0\t0\t0\t1\tterm\t1/3\t-\t-\n";
    let output = whole.len() as u64;
    let request = Request::new("eval", "x", "1/3");
    let c = &mut context(Limits::new().with_max_output_bytes(output - 1));
    let outcome = session.define("a", &request, c);
    assert_eq!(outcome.committed_context_version(), Some(1));
    let found = serialize(&outcome, c).unwrap_err();
    assert_eq!(exceeded(&found).0, LimitField::OutputBytes);
    assert_eq!((session.version(), session.len()), (1, 1));
    let c = &mut context(Limits::new().with_max_output_bytes(output));
    assert_eq!(serialize(&outcome, c).unwrap(), whole.as_bytes());
    assert_eq!(c.output_used(), output);
}

#[test]
fn stateless_execute_refuses_session_operations() {
    let mut messages = BTreeSet::new();
    for name in SESSION_ONLY {
        let request = Request::new(name, "x", "1")
            .with_operand("name", "a")
            .with_operand("operation", "eval");
        let c = &mut fresh();
        let outcome = execute(&request, c);
        assert_eq!(c.work_used(), 0, "{name}");
        let found = error(outcome);
        assert_fault(&found, FaultKind::Unsupported, &[]);
        assert!(!found.message().contains(name), "{}", found.message());
        messages.insert(String::from(found.message()));
    }
    assert_eq!(messages.len(), 1, "one message for every operation");
}

#[test]
fn a_repeated_commit_is_stale() {
    let mut session = Session::new();
    let request = Request::new("session-set", "x", "a + 1")
        .with_operand("name", "a")
        .with_operand("operation", "simplify");
    let outcome = session.execute(&request, &mut fresh());
    assert_eq!(outcome.committed_context_version(), Some(1));
    let before = state(&session);
    let found = error(session.execute(&request, &mut fresh()));
    assert_fault(&found, FaultKind::StaleEnvironment, &[]);
    assert_eq!(state(&session), before);
}

#[test]
fn a_version_at_the_maximum_fails_as_internal_before_storage() {
    let mut session = Session::new();
    bind(&mut session, "b", "simplify", "x + 1");
    bind(&mut session, LONG_NAME, "eval", "1");
    let kept = storage_of(&session, "b");
    // `session-set` computes its value within these limits, and the bindings
    // after it do not fit; what `session-clear` keeps does not fit either.
    let total = session.bindings.total();
    let other_name = "m".repeat(64);
    let set = |session: &Session| {
        at(session, "session-set", "1")
            .with_operand("name", &other_name)
            .with_operand("operation", "eval")
    };
    let clear =
        |session: &Session| at(session, "session-clear", "").with_operand("name", LONG_NAME);
    let runs = [
        (set(&session), total.bytes + 64),
        (clear(&session), kept.bytes),
    ];
    for (request, bytes) in runs {
        let limits = Limits::new().with_max_storage_bytes(bytes);
        let version = session.version();
        let before = state(&session);
        let found = error(session.execute(&request, &mut context(limits)));
        assert_eq!(exceeded(&found).0, LimitField::StorageBytes, "{request:?}");
        assert!(found.frames().is_empty(), "at step 9: {found:?}");
        assert_eq!(state(&session), before);

        session.version = u64::MAX;
        let before = state(&session);
        let request = request.with_context_version(u64::MAX);
        let found = error(session.execute(&request, &mut context(limits)));
        assert_fault(&found, FaultKind::Internal, &[]);
        assert_eq!(state(&session), before);
        session.version = version;
    }
}

#[test]
fn typed_removals_fail_as_internal_at_the_maximum() {
    let mut session = Session::new();
    bind(&mut session, "a", "eval", "1");
    session.version = u64::MAX;
    let before = state(&session);
    let found = session.remove("a", u64::MAX, &mut fresh()).unwrap_err();
    assert_fault(&found, FaultKind::Internal, &[]);
    // The name comes before the version of the commit.
    let found = session.remove("2a", u64::MAX, &mut fresh()).unwrap_err();
    assert_fault(&found, FaultKind::InvalidBinding, &[]);
    let found = session.clear(u64::MAX, &mut fresh()).unwrap_err();
    assert_fault(&found, FaultKind::Internal, &[]);
    assert_eq!(state(&session), before);
    // Reading still works there.
    assert_eq!(value(&mut session, "eval", "a + 1"), "2");
}

// ---------------------------------------------------------------------------
// The names and the roles of `session-set`

#[test]
fn reserved_names_are_not_bound() {
    let mut session = Session::new();
    for name in ["pi", "i", "undefined"] {
        // The name is checked before the wrapped operation computes.
        let found = error(session.define(name, &Request::new("eval", "x", "1/0"), &mut fresh()));
        assert_fault(&found, FaultKind::Unsupported, &[("session-set", 1)]);
    }
    assert_eq!((session.version(), session.len()), (0, 0));
}

#[test]
fn names_that_are_no_identifiers_are_not_bound() {
    let mut session = Session::new();
    // `set` reads no term and has no role, and checks the name all the same.
    for (operation, input) in [("eval", "1/0"), ("set", "Icc(2, 1)"), ("ineq", "x >")] {
        for name in ["", "2a", "a b", "\u{4e2d}\u{6587}", "a-b"] {
            let request = Request::new(operation, "x", input);
            let found = error(session.define(name, &request, &mut fresh()));
            assert_fault(&found, FaultKind::InvalidBinding, &[("session-set", 1)]);
        }
    }
    assert_eq!((session.version(), session.len()), (0, 0));
}

#[test]
fn session_set_needs_a_name_and_an_operation() {
    let mut session = Session::new();
    for (given, missing) in [
        (Some(("operation", "eval")), "name"),
        (Some(("name", "a")), "operation"),
        (None, "name"),
    ] {
        let mut request = Request::new("session-set", "x", "1");
        if let Some((role, text)) = given {
            request = request.with_operand(role, text);
        }
        let found = error(session.execute(&request, &mut fresh()));
        assert_fault(&found, FaultKind::Syntax, &[]);
        assert!(found.message().ends_with(missing), "{}", found.message());
    }
    for (role, text) in [("name", "b"), ("operation", "eval")] {
        let request = Request::new("session-set", "x", "1")
            .with_operand("name", "a")
            .with_operand("operation", "eval")
            .with_operand(role, text);
        let found = error(session.execute(&request, &mut fresh()));
        assert_fault(&found, FaultKind::Syntax, &[("session-set", 3)]);
    }
    assert_eq!(session.version(), 0);
}

#[test]
fn session_set_wraps_no_operation_that_commits_or_shares_its_roles() {
    let mut session = Session::new();
    for name in [
        "session-set",
        "session-clear",
        "session-get",
        "assume",
        "solve",
    ] {
        let request = Request::new("session-set", "x", "1")
            .with_operand("name", "a")
            .with_operand("operation", name);
        let found = error(session.execute(&request, &mut fresh()));
        assert_fault(&found, FaultKind::Unsupported, &[("session-set", 2)]);
    }
    assert_eq!((session.version(), session.len()), (0, 0));
}

#[test]
fn session_set_does_not_depend_on_the_order_of_the_table() {
    let entries = [("name", "a"), ("operation", "at"), ("point", "3")];
    let mut lines = Vec::new();
    for order in [[0, 1, 2], [2, 0, 1], [1, 2, 0], [2, 1, 0]] {
        let mut session = Session::new();
        let mut request = Request::new("session-set", "x", "x^2");
        for index in order {
            let (role, text) = entries[index];
            request = request.with_operand(role, text);
        }
        let c = &mut fresh();
        let outcome = session.execute(&request, c);
        lines.push((line(&outcome), c.work_used(), state(&session)));
    }
    assert_eq!(lines[0].0, "committed\t0\t0\t0\t1\tterm\t9\t-\t-");
    assert!(lines.iter().all(|other| *other == lines[0]), "{lines:?}");

    let mut session = Session::new();
    let request = Request::new("session-set", "x", "x^2")
        .with_operand("name", "a")
        .with_operand("divisor", "3")
        .with_operand("operation", "at")
        .with_operand("point", "3");
    let c = &mut fresh();
    let found = error(session.execute(&request, c));
    assert_fault(&found, FaultKind::Unsupported, &[("session-set", 2)]);
    // The order does decide what a request pays before an entry fails: the
    // version and the entries up to `operation` here, and up to the wrong
    // entry when `operation` comes first.
    assert_eq!(c.work_used(), 1 + 3);
    let request = Request::new("session-set", "x", "x^2")
        .with_operand("operation", "at")
        .with_operand("divisor", "3")
        .with_operand("name", "a")
        .with_operand("point", "3");
    let c = &mut fresh();
    let found = error(session.execute(&request, c));
    assert_fault(&found, FaultKind::Unsupported, &[("session-set", 2)]);
    assert_eq!(c.work_used(), 1 + 2);
    // A role of the operation that cannot repeat is reported at its second
    // entry, also when both come before the operation.
    let request = Request::new("session-set", "x", "x^2")
        .with_operand("point", "3")
        .with_operand("point", "4")
        .with_operand("operation", "at")
        .with_operand("name", "a");
    let found = error(session.execute(&request, &mut fresh()));
    assert_fault(&found, FaultKind::Syntax, &[("session-set", 2)]);
}

#[test]
fn a_missing_operation_is_reported_before_the_roles_it_would_read() {
    let mut session = Session::new();
    let request = Request::new("session-set", "x", "x^2")
        .with_operand("name", "a")
        .with_operand("point", "3");
    let found = error(session.execute(&request, &mut fresh()));
    assert_fault(&found, FaultKind::Syntax, &[]);
    assert!(found.message().ends_with("operation"));
    // The roles that the operation requires come after both.
    let request = request.with_operand("operation", "divrem");
    let found = error(session.execute(&request, &mut fresh()));
    assert_fault(&found, FaultKind::Unsupported, &[("session-set", 2)]);
    let request = Request::new("session-set", "x", "x^2")
        .with_operand("name", "a")
        .with_operand("operation", "at");
    let found = error(session.execute(&request, &mut fresh()));
    assert_fault(&found, FaultKind::Syntax, &[]);
    assert!(found.message().ends_with("point"));
}

#[test]
fn session_set_reads_its_input_as_the_wrapped_operation_does() {
    let mut session = Session::new();
    // Only the start symbol of `set` reads an interval.
    let request = at(&session, "set", "Ioo(0, 1)");
    let outcome = session.define("s", &request, &mut fresh());
    assert_eq!(
        line(&outcome),
        "committed\t0\t0\t0\t1\treal-set\tIoo(0, 1)\t-\t-"
    );
    assert_eq!(session.bindings.get("s").unwrap().kind_name(), "real-set");
    let before = state(&session);
    let request = at(&session, "eval", "Ioo(0, 1)");
    let found = error(session.define("t", &request, &mut fresh()));
    assert_eq!(found.frames()[0].operand_index(), 0);
    let request = at(&session, "set", "(0, 1)");
    let found = error(session.define("t", &request, &mut fresh()));
    assert_eq!(found.kind(), ErrorKind::Fault(FaultKind::Syntax));
    assert_eq!(state(&session), before);
}

#[test]
fn a_session_runs_every_other_operation_as_the_stateless_entry() {
    // Without a binding the result and the line are those of `execute`, at
    // the cost of the unit of the version check.
    let requests = [
        Request::new("expand", "x", "(x + 1)^2"),
        Request::new("divrem", "x", "x^3 - 1").with_operand("divisor", "x - 1"),
        Request::new("fexpr", "x", "x/x").with_operand("scope", "x: real"),
        Request::new("ineq", "x", "x^2 < 2"),
        Request::new("set-union", "", "Ioo(0, 1)").with_operand("right", "Icc(1, 2)"),
        Request::new("approx", "", "sqrt(2)")
            .with_operand("precision", "30")
            .with_operand("scope", "-"),
        Request::new("eval", "x", "x"),
        Request::new("eval", "x", "1").with_operand("other", "1"),
    ];
    for request in requests {
        let mut session = Session::new();
        let (stateless, stateful) = (&mut fresh(), &mut fresh());
        let expected = line(&execute(&request, stateless));
        assert_eq!(line(&session.execute(&request, stateful)), expected);
        assert_eq!(stateful.work_used(), stateless.work_used() + 1);
        assert_eq!(stateful.retained(), Storage::ZERO);
    }
}

// ---------------------------------------------------------------------------
// Bound names in the operands

#[test]
fn a_binding_named_a_does_not_enter_an_element() {
    let element = |session: &Session| {
        at(session, "field-element", "a + 1").with_operand("field", "field(x^2 - 2, 1)")
    };
    let mut empty = Session::new();
    let request = element(&empty);
    let expected = run(&mut empty, &request);
    let mut session = Session::new();
    bind(&mut session, "a", "eval", "5");
    bind(&mut session, "x", "eval", "5");
    session.version = 0;
    let request = element(&session);
    assert_eq!(run(&mut session, &request), expected);
    assert!(
        expected.contains("a + 1") || expected.contains("1 + a"),
        "{expected}"
    );
}

#[test]
fn bindings_do_not_reach_the_symbol_of_root_and_croot() {
    for input in ["root(z^2 - 2, 1)", "croot(z^2 + 1, 0)"] {
        let expected = value(&mut Session::new(), "eval", input);
        let mut session = Session::new();
        bind(&mut session, "z", "eval", "7");
        assert_eq!(value(&mut session, "eval", input), expected);
    }
}

#[test]
fn stored_names_are_replaced_once() {
    let mut session = Session::new();
    bind(&mut session, "a", "simplify", "x + 1");
    bind(&mut session, "x", "eval", "2");
    assert_eq!(value(&mut session, "simplify", "a + x"), "3 + x");
    // A value may hold its own name, and is not replaced in itself.
    bind(&mut session, "y", "simplify", "y + 1");
    assert_eq!(value(&mut session, "simplify", "y"), "1 + y");
    bind(&mut session, "y", "simplify", "y + 1");
    assert_eq!(value(&mut session, "simplify", "y"), "2 + y");
}

#[test]
fn a_bound_variable_is_replaced_in_the_input() {
    let mut session = Session::new();
    bind(&mut session, "x", "eval", "2");
    assert_eq!(value(&mut session, "diff", "x^2"), "0");
}

#[test]
fn list_and_tuple_are_names_of_bindings() {
    let mut session = Session::new();
    bind(&mut session, "list", "eval", "3");
    bind(&mut session, "tuple", "eval", "5");
    assert_eq!(value(&mut session, "eval", "list + 1"), "4");
    assert_eq!(value(&mut session, "eval", "tuple*list"), "15");
}

#[test]
fn every_operand_that_reads_an_expression_reads_the_bindings() {
    let mut session = Session::new();
    bind(&mut session, "two", "eval", "2");
    bind(&mut session, "y", "simplify", "x + 1");
    // Each request with the operand texts that hold bound names, and the same
    // request with these names written out.
    let precision = "bits: 30; rounding: nearest; abs: E; rel: E; guards: 0..16; iterations: 100";
    let cases: [RequestTexts; 26] = [
        ("expand", "y^2", &[]),
        ("divrem", "x^2", &[("divisor", "y")]),
        (
            "count-roots",
            "x^2 - two",
            &[("lower", "0"), ("upper", "two")],
        ),
        ("refine", "x^2 - two", &[("width", "1/1024")]),
        ("fexpr", "log(y) + (x + two)/(x + two)", &[]),
        ("f-refine", "sqrt(y^2)", &[("scope", "x: positive")]),
        (
            "ask",
            "two*x",
            &[("property", "positive"), ("scope", "x: positive")],
        ),
        (
            "f-ask",
            "two*x",
            &[("property", "positive"), ("scope", "x: positive")],
        ),
        ("f-diff", "sin(y)", &[("order", "two")]),
        (
            "f-series",
            "exp(two*x)",
            &[("center", "two - 2"), ("order", "two")],
        ),
        ("f-subs", "log(z) + two", &[("binding", "z = y^2")]),
        ("subs", "z + two", &[("binding", "z = y")]),
        ("contains", "Ioo(0, 3)", &[("point", "two")]),
        ("ineq", "x^2 < two", &[]),
        ("rel-and", "x < two", &[("right", "y > 0")]),
        ("rel-not", "x < two", &[]),
        ("alg-root", "x^2 - two", &[("index", "two - 1")]),
        ("number-field", "x^2 - two", &[("embedding", "sqrt(two)")]),
        (
            "mdiv",
            "z^2*x",
            &[
                ("variables", "x, z"),
                ("monomial_order", "lex"),
                ("divisor", "z*y"),
            ],
        ),
        (
            "mgcd",
            "z*y",
            &[
                ("variables", "x, z"),
                ("monomial_order", "lex"),
                ("right", "y^2"),
            ],
        ),
        (
            "mp-at",
            "x*z",
            &[
                ("variables", "x, z"),
                ("monomial_order", "lex"),
                ("value", "two"),
                ("value", "3"),
            ],
        ),
        (
            "msubs",
            "x*z",
            &[
                ("variables", "x, z"),
                ("monomial_order", "lex"),
                ("binding", "z = y"),
            ],
        ),
        (
            "ball",
            "30",
            &[("real_lower", "1/two"), ("real_upper", "two")],
        ),
        (
            "round",
            "1/(two + 1)",
            &[("bits", "30"), ("rounding", "nearest")],
        ),
        (
            "approx",
            "sqrt(two) + z",
            &[
                ("precision", precision),
                ("scope", "-"),
                ("binding", "z = two/3"),
            ],
        ),
        (
            "approx",
            "z",
            &[
                ("precision", "30"),
                ("scope", "-"),
                ("binding", "z = [1/two, 1/two]"),
            ],
        ),
    ];
    let written = |text: &str| {
        text.replace("two", "2")
            .replace('E', "1/1000000")
            .replace('y', "(x + 1)")
    };
    for (operation, input, operands) in cases {
        let mut named = at(&session, operation, input);
        let mut plain = Request::new(operation, "x", &written(input));
        for (role, text) in operands {
            // `property` and `scope` hold no bound name but have its letters.
            let text = text.replace('E', "1/(1000*two)^2");
            named = named.with_operand(role, &text);
            plain = plain.with_operand(
                role,
                &match *role {
                    "property" | "scope" | "variables" | "monomial_order" | "rounding" => text,
                    "precision" => text.replace("two", "2"),
                    _ => written(&text),
                },
            );
        }
        let found = run(&mut session, &named);
        let expected = line(&execute(&plain, &mut fresh()));
        let tail = |text: &str| text.splitn(5, '\t').skip(3).collect::<Vec<_>>().join("\t");
        assert!(!expected.starts_with("error"), "{operation}: {expected}");
        assert_eq!(tail(&found), tail(&expected), "{operation}");
        assert_eq!(found.split('\t').next(), expected.split('\t').next());
    }
}

#[test]
fn a_binding_that_is_no_term_is_not_an_operand() {
    let mut session = Session::new();
    let request = at(&session, "divrem", "x^2").with_operand("divisor", "x - 1");
    let outcome = session.define("p", &request, &mut fresh());
    assert_eq!(outcome.committed_context_version(), Some(1));
    let before = state(&session);
    let request = at(&session, "eval", "p + 1");
    let found = error(session.execute(&request, &mut fresh()));
    assert_fault(&found, FaultKind::Unsupported, &[("eval", 0)]);
    let request = at(&session, "gcd", "x").with_operand("right", "p");
    let found = error(session.define("q", &request, &mut fresh()));
    assert_fault(&found, FaultKind::Unsupported, &[("session-set", 3)]);
    assert_eq!(state(&session), before);
    // An operand that does not name it reads as in any session.
    assert_eq!(value(&mut session, "eval", "1 + 1"), "2");
}

#[test]
fn names_that_an_operation_binds_or_declares_are_not_replaced() {
    let mut session = Session::new();
    bind(&mut session, "z", "eval", "2");
    // The left side of a binding, the variables of a ring and the variable of
    // the request keep their names.
    let request = at(&session, "subs", "t + 1").with_operand("binding", "t = z");
    assert_eq!(run(&mut session, &request), "value\t0\t1\t0\t3");
    let request = at(&session, "subs", "z + t").with_operand("binding", "z = 5");
    assert_eq!(run(&mut session, &request), "value\t0\t1\t0\t2 + t");
    let request = at(&session, "poly-ring", "")
        .with_operand("variables", "z, t")
        .with_operand("monomial_order", "lex");
    let plain = Request::new("poly-ring", "", "")
        .with_operand("variables", "z, t")
        .with_operand("monomial_order", "lex")
        .with_context_version(1);
    assert_eq!(
        run(&mut session, &request),
        line(&execute(&plain, &mut fresh()))
    );
}

#[test]
fn a_function_value_keeps_the_conditions_of_its_text() {
    let mut session = Session::new();
    bind(&mut session, "b", "simplify", "x - 1");
    // `b/b` cancels and leaves its condition, that of the value of `b`.
    let request = at(&session, "fexpr", "b/b").with_operand("scope", "x: real");
    let found = run(&mut session, &request);
    let written = Request::new("fexpr", "x", "(x - 1)/(x - 1)")
        .with_operand("scope", "x: real")
        .with_context_version(1);
    assert_eq!(found, line(&execute(&written, &mut fresh())));
    assert!(found.contains("!= 0"), "{found}");
    // With 0 in its place it is `0/0`.
    bind(&mut session, "b", "eval", "0");
    let request = at(&session, "fexpr", "b/b");
    let found = error(session.execute(&request, &mut fresh()));
    assert_fault(&found, FaultKind::DivisionByZero, &[("fexpr", 0)]);
}

#[test]
fn the_errors_of_a_replacement_have_a_frame_and_no_span() {
    let mut session = Session::new();
    bind(&mut session, "z", "eval", "0");
    for (request, index) in [
        (at(&session, "eval", "1/z"), 0),
        (at(&session, "gcd", "x").with_operand("right", "x/z"), 1),
        (at(&session, "ineq", "1/z < x"), 0),
    ] {
        let found = error(session.execute(&request, &mut fresh()));
        let name = request.operation.as_str();
        assert_fault(&found, FaultKind::DivisionByZero, &[(name, index)]);
    }
}

/// The operands of a ring in `x` and `y`, before those of the operation.
const VARIABLES: (&str, &str) = ("variables", "x, y");
const LEX: (&str, &str) = ("monomial_order", "lex");

/// The names of [`with_values`] and the requests of their values.
const VALUES: [(&str, RequestTexts); 21] = [
    ("r", ("roots", "x^2 - 2", &[])),
    ("f", ("rat-diff", "((x^2 - 1)/(x - 1))^2/2", &[])),
    ("pf", ("apart", "1/(x^2 - 1)", &[])),
    ("a", ("alg", "root(x^2 - 2, 1)", &[])),
    ("z", ("complex", "1 + i", &[])),
    ("w", ("complex", "i", &[])),
    ("g", ("fexpr", "sqrt(x^2)", &[])),
    ("h", ("fexpr", "sin(x)", &[])),
    ("u", ("factor", "x^2 - 1", &[])),
    ("v", ("squarefree", "2*(x - 1)*(x + 3)^2", &[])),
    ("p", ("mpoly", "x + y", &[VARIABLES, LEX])),
    ("F", ("mfactor", "x^2 - y^2", &[VARIABLES, LEX])),
    (
        "e",
        ("field-element", "a^(-1)", &[("field", "field(x^2 + 1, 1)")]),
    ),
    (
        "B",
        ("ball", "16", &[("real_lower", "1"), ("real_upper", "2")]),
    ),
    ("T", SINE),
    ("d", ("divrem", "x^2", &[("divisor", "x")])),
    // The terms `1/(x - 1)`, 2, 0, and one with the symbols of other names.
    ("pole", ("simplify", "1/(x - 1)", &[])),
    ("two", ("eval", "2", &[])),
    ("zero", ("eval", "0", &[])),
    ("b", ("simplify", "x + 1", &[])),
    ("m", ("simplify", "x", &[])),
];

/// A session that binds a name to a value of every kind that an expression has,
/// and some to other values. It binds neither `x` and `y` nor `n`.
pub(crate) fn with_values() -> Session {
    let mut session = Session::new();
    for (name, texts) in VALUES {
        store(&mut session, name, texts);
    }
    session
}

/// The message of the error of a name in an expression whose value has no place
/// there.
fn no_expression(session: &mut Session) -> String {
    let found = refused(session, ("eval", "d + 1", &[]));
    assert_fault(&found, FaultKind::Unsupported, &[("eval", 0)]);
    String::from(found.message())
}

/// The operands that are read as an expression or a condition: a request, the
/// index of the operand in which [`NAME`] stands, the name of a value for it, the
/// text of that value and a part of the line.
type Form<'a> = (RequestTexts<'a>, u64, &'a str, &'a str, &'a str);

/// The text of `f`, which has a hole at 1, and that of `pf`.
const HOLE: &str = "((x^2 - 1)/(x - 1))";
const FRACTIONS: &str = "(1/(x^2 - 1))";
const ROOT: &str = "root(x^2 - 2, 1)";

const TERM_FORMS: [Form; 49] = [
    (("at", NAME, &[("point", "3")]), 0, "f", HOLE, "\t4\t"),
    (
        ("at", NAME, &[("point", "3")]),
        0,
        "pf",
        FRACTIONS,
        "\t1/8\t",
    ),
    (("rat-diff", NAME, &[]), 0, "f", HOLE, "-1 + x != 0"),
    (("rat-diff", NAME, &[]), 0, "pf", FRACTIONS, "-1 + x^2 != 0"),
    (("apart", NAME, &[]), 0, "f", HOLE, "-1 + x != 0"),
    (("apart", NAME, &[]), 0, "pf", FRACTIONS, "-1 + x^2 != 0"),
    (
        ("alg-at", NAME, &[("point", "a")]),
        0,
        "f",
        HOLE,
        "root(-1 - 2*x + x^2, 1)",
    ),
    (
        ("complex-at", NAME, &[("point", "w")]),
        0,
        "f",
        HOLE,
        "croot(2 - 2*x + x^2, 1)",
    ),
    (("alg", NAME, &[]), 0, "a", ROOT, "root(-2 + x^2, 1)"),
    (
        ("radical", NAME, &[("degree", "2")]),
        0,
        "a",
        ROOT,
        "root(-2 + x^4, 1)",
    ),
    (("minpoly", NAME, &[]), 0, "a", ROOT, "\t-2 + x^2\t"),
    (
        ("alg-compare", NAME, &[("right", "1")]),
        0,
        "a",
        ROOT,
        "\t1\t",
    ),
    (
        ("alg-compare", "1", &[("right", NAME)]),
        1,
        "a",
        ROOT,
        "\t-1\t",
    ),
    (("alg-at", "x^2", &[("point", NAME)]), 1, "a", ROOT, "\t2\t"),
    (
        ("contains", "Icc(0, 2)", &[("point", NAME)]),
        1,
        "a",
        ROOT,
        "true",
    ),
    (
        ("complex", NAME, &[]),
        0,
        "z",
        "(1 + i)",
        "croot(2 - 2*x + x^2, 1)",
    ),
    (("complex", NAME, &[]), 0, "a", ROOT, "-2 + x^2"),
    (
        ("conjugate", NAME, &[]),
        0,
        "z",
        "(1 + i)",
        "croot(2 - 2*x + x^2, 0)",
    ),
    (("norm2", NAME, &[]), 0, "z", "(1 + i)", "\t2\t"),
    (
        ("principal-root", NAME, &[("degree", "2")]),
        0,
        "z",
        "(1 + i)",
        "croot(2 - 2*x^2 + x^4, 3)",
    ),
    (
        ("complex-minpoly", NAME, &[]),
        0,
        "z",
        "(1 + i)",
        "\t2 - 2*x + x^2\t",
    ),
    (("complex-real", NAME, &[]), 0, "z", "(1 + i)", "\t1\t"),
    (("complex-imag", NAME, &[]), 0, "z", "(1 + i)", "\t1\t"),
    (
        ("complex-equal", NAME, &[("right", "1 + i")]),
        0,
        "z",
        "(1 + i)",
        "true",
    ),
    (
        ("complex-equal", "1 + i", &[("right", NAME)]),
        1,
        "z",
        "(1 + i)",
        "true",
    ),
    (
        ("complex-at", "x^2", &[("point", NAME)]),
        1,
        "z",
        "(1 + i)",
        "croot(4 + x^2, 1)",
    ),
    (
        ("number-field", "x^2 + 1", &[("embedding", NAME)]),
        1,
        "w",
        "i",
        "field(1 + x^2, 1)",
    ),
    (
        ("mpoly", NAME, &[VARIABLES, LEX]),
        0,
        "p",
        "(x + y)",
        "\tx + y\t",
    ),
    (
        ("mpoly", NAME, &[VARIABLES, LEX]),
        0,
        "F",
        "((x + y)*(x - y))",
        "\tx^2 - y^2\t",
    ),
    (
        ("mdiv", NAME, &[VARIABLES, LEX, ("divisor", "x")]),
        0,
        "p",
        "(x + y)",
        "y",
    ),
    (
        ("mdiv", "x^2 - y^2", &[VARIABLES, LEX, ("divisor", NAME)]),
        3,
        "p",
        "(x + y)",
        "x - y",
    ),
    (
        ("mgcd", NAME, &[VARIABLES, LEX, ("right", "x^2 - y^2")]),
        0,
        "p",
        "(x + y)",
        "\tx + y\t",
    ),
    (
        ("mgcd", "x^2 - y^2", &[VARIABLES, LEX, ("right", NAME)]),
        3,
        "p",
        "(x + y)",
        "\tx + y\t",
    ),
    (
        ("mfactor", NAME, &[VARIABLES, LEX]),
        0,
        "p",
        "(x + y)",
        "(x + y)",
    ),
    (
        (
            "mp-at",
            NAME,
            &[VARIABLES, LEX, ("value", "1"), ("value", "2")],
        ),
        0,
        "p",
        "(x + y)",
        "\t3\t",
    ),
    (
        ("msubs", NAME, &[VARIABLES, LEX, ("binding", "x = y")]),
        0,
        "p",
        "(x + y)",
        "\t2*y\t",
    ),
    (
        ("msubs", "x", &[VARIABLES, LEX, ("binding", "x = NAME")]),
        3,
        "p",
        "(x + y)",
        "\tx + y\t",
    ),
    (
        ("mdiff", NAME, &[VARIABLES, LEX]),
        0,
        "p",
        "(x + y)",
        "\t1\t",
    ),
    // Inside an expression and in a condition.
    (("eval", "NAME^2", &[]), 0, "a", ROOT, "\t2\t"),
    (("eval", "w*NAME", &[]), 0, "w", "i", "\t-1\t"),
    (("eval", "a + NAME", &[]), 0, "two", "2", "\t2 + sqrt(2)\t"),
    (
        ("expand", "NAME + 1", &[]),
        0,
        "u",
        "((x - 1)*(x + 1))",
        "\tx^2\t",
    ),
    (("at", "NAME + 1", &[("point", "3")]), 0, "f", HOLE, "\t5\t"),
    (
        ("mgcd", "NAME*x", &[VARIABLES, LEX, ("right", "p")]),
        0,
        "p",
        "(x + y)",
        "\tx + y\t",
    ),
    (("expand", NAME, &[]), 0, "u", "(x^2 - 1)", "\t-1 + x^2\t"),
    (
        ("expand", NAME, &[]),
        0,
        "v",
        "(2*(x - 1)*(x + 3)^2)",
        "-18 + 6*x + 10*x^2 + 2*x^3",
    ),
    (("roots", NAME, &[]), 0, "u", "(x^2 - 1)", "-1"),
    (
        ("divrem", NAME, &[("divisor", "x - 1")]),
        0,
        "u",
        "(x^2 - 1)",
        "1 + x",
    ),
    (("ineq", "NAME < 4", &[]), 0, "f", HOLE, "Iio(1)"),
];

/// The operands of `approx` before the bindings.
const BITS: (&str, &str) = ("precision", "16");
const NO_FACTS: (&str, &str) = ("scope", "-");
const REAL: (&str, &str) = ("scope", "x: real");

/// The operands that are read as a function expression, as [`TERM_FORMS`].
const FUNCTION_FORMS: [Form; 18] = [
    (("fexpr", NAME, &[]), 0, "g", "sqrt(x^2)", "\tsqrt(x^2)\t"),
    (("fexpr", NAME, &[]), 0, "p", "(x + y)", "\tx + y\t"),
    (("fexpr", NAME, &[]), 0, "e", "(-i)", "\t-i\t"),
    (
        ("fexpr", "NAME + 1", &[]),
        0,
        "g",
        "sqrt(x^2)",
        "\t1 + sqrt(x^2)\t",
    ),
    (
        ("fexpr", NAME, &[]),
        0,
        "f",
        "((x + 1) + 0/(x - 1))",
        "-1 + x != 0",
    ),
    (
        ("f-refine", NAME, &[REAL]),
        0,
        "g",
        "sqrt(x^2)",
        "\tabs(x)\t",
    ),
    (
        ("f-ask", NAME, &[("property", "real"), REAL]),
        0,
        "g",
        "sqrt(x^2)",
        "\ttrue; ",
    ),
    (("f-diff", NAME, &[]), 0, "h", "sin(x)", "\tcos(x)\t"),
    (
        ("f-series", NAME, &[("center", "0"), ("order", "4")]),
        0,
        "h",
        "sin(x)",
        "[1: 1, 3: -1/6]",
    ),
    (
        ("f-subs", NAME, &[("binding", "x = y")]),
        0,
        "h",
        "sin(x)",
        "\tsin(y)\t",
    ),
    (
        ("f-subs", "sqrt(y)", &[("binding", "y = NAME")]),
        1,
        "h",
        "sin(x)",
        "\tsqrt(sin(x))\t",
    ),
    (
        ("approx", NAME, &[BITS, NO_FACTS, ("binding", "x = 1")]),
        0,
        "h",
        "sin(x)",
        "real-ball",
    ),
    (
        (
            "approx",
            "NAME + 1",
            &[BITS, NO_FACTS, ("binding", "x = 3")],
        ),
        0,
        "f",
        HOLE,
        "[5, 5]",
    ),
    (
        ("approx", NAME, &[BITS, NO_FACTS]),
        0,
        "a",
        ROOT,
        "real-ball",
    ),
    (
        ("approx", NAME, &[BITS, NO_FACTS]),
        0,
        "z",
        "(1 + i)",
        "complex-ball",
    ),
    (
        ("approx", NAME, &[BITS, NO_FACTS]),
        0,
        "e",
        "(-i)",
        "complex-ball",
    ),
    (
        ("approx", "x^2", &[BITS, NO_FACTS, ("binding", "x = NAME")]),
        3,
        "a",
        ROOT,
        "real-ball",
    ),
    (
        (
            "approx",
            "x + 1",
            &[BITS, NO_FACTS, ("binding", "x = NAME")],
        ),
        3,
        "z",
        "(1 + i)",
        "complex-ball",
    ),
];

#[test]
fn a_stored_name_gives_what_the_written_value_gives() {
    let mut session = with_values();
    for (texts, _, name, written, part) in TERM_FORMS.into_iter().chain(FUNCTION_FORMS) {
        let line = |text: &str| {
            let request = named(&session, texts, text);
            let line = after_versions(&run(&mut copy_of(&session), &request));
            format!("\t{line}\t")
        };
        let expected = line(written);
        assert!(expected.contains(part), "{texts:?}: {expected}");
        assert_eq!(line(name), expected, "{texts:?}");
        // The space around it and the parentheses do not count.
        assert_eq!(line(&format!(" ({name})\n")), expected, "{texts:?}");
    }
    // An unbound name is that of a variable where it has one.
    let line = fields_in(&mut session, ("at", "x", &[("point", "3")]));
    assert_eq!(line, "3");
}

#[test]
fn a_stored_name_of_another_kind_is_refused() {
    let mut session = with_values();
    let message = no_expression(&mut session);
    for (texts, index, ..) in TERM_FORMS {
        let mut refuse = |name: &str| {
            let request = named(&session, texts, name);
            error(session.execute(&request, &mut fresh()))
        };
        let frame = (texts.0, index);
        for name in ["d", "r", "T", "B"] {
            let found = refuse(name);
            assert_fault(&found, FaultKind::Unsupported, &[frame]);
            assert_eq!(found.message(), message, "{texts:?}");
        }
        let found = refuse("n");
        assert_eq!(found.kind(), ErrorKind::Fault(FaultKind::UnknownSymbol));
        assert_eq!(frames(&found), [frame], "{texts:?}");
        assert_ne!(found.message(), message);
    }
    for (texts, index, ..) in FUNCTION_FORMS {
        // `approx` takes a ball, too. An unbound name is a symbol, which has no
        // value there.
        let others = &["d", "r", "T", "F", "B"][..4 + usize::from(texts.0 != "approx")];
        for name in others {
            let found = error(session.execute(&named(&session, texts, name), &mut fresh()));
            assert_fault(&found, FaultKind::Unsupported, &[(texts.0, index)]);
            assert_eq!(found.message(), message, "{texts:?}");
        }
        let outcome = session.execute(&named(&session, texts, "n"), &mut fresh());
        if texts.0 == "approx" {
            let found = error(outcome);
            assert_eq!(found.kind(), ErrorKind::Fault(FaultKind::UnknownSymbol));
        } else {
            assert!(outcome.result().is_ok(), "{texts:?}: {outcome:?}");
        }
    }
    for input in ["g", "B", "e"] {
        let found = refused(&mut session, ("expand", input, &[]));
        assert_fault(&found, FaultKind::Unsupported, &[("expand", 0)]);
        assert_eq!(found.message(), message, "{input}");
    }
}

// The ring of a value is that of the request where the name is a whole operand;
// in a larger text the value stands for its terms.
#[test]
fn a_stored_polynomial_is_of_the_ring_of_the_request() {
    const GRLEX: (&str, &str) = ("monomial_order", "grlex");
    const REVERSED: (&str, &str) = ("variables", "y, x");
    let mut session = with_values();
    for name in ["p", "F"] {
        let requests: [(RequestTexts, u64); 7] = [
            (("mpoly", name, &[VARIABLES, GRLEX]), 0),
            (("mpoly", name, &[REVERSED, LEX]), 0),
            (("mfactor", " NAME\n", &[VARIABLES, GRLEX]), 0),
            (("mdiv", "x", &[VARIABLES, GRLEX, ("divisor", "NAME ")]), 3),
            (("mgcd", "x", &[VARIABLES, GRLEX, ("right", NAME)]), 3),
            (
                ("msubs", "x", &[VARIABLES, GRLEX, ("binding", "x = NAME")]),
                3,
            ),
            (("mdiff", name, &[REVERSED, GRLEX]), 0),
        ];
        for (texts, index) in requests {
            let request = named(&session, texts, name);
            let found = error(session.execute(&request, &mut fresh()));
            assert_fault(&found, FaultKind::VariableMismatch, &[(texts.0, index)]);
        }
    }
    let ring = [VARIABLES, GRLEX];
    for (input, expected) in [
        ("(p)", "\tx + y\t"),
        ("p*x", "\tx^2 + x*y\t"),
        ("F + y^2", "\tx^2\t"),
        ("u", "\tx^2 - 1\t"),
    ] {
        let line = fields_in(&mut session, ("mpoly", input, &ring));
        assert!(format!("\t{line}\t").contains(expected), "{input}: {line}");
    }
}

/// A request with names in its input: the operation, the input, the input with the
/// values written out if there is such a text, the operands, and a part of the
/// line or the kind of the error.
type Written<'a> = (
    &'a str,
    &'a str,
    &'a str,
    &'a [(&'a str, &'a str)],
    std::result::Result<&'a str, FaultKind>,
);

/// Asserts that each request gives in `session` what it gives with the values
/// written out: the same fields with the part, or an error of the same kind, which
/// in the session is at the input and has no span.
fn assert_written(session: &mut Session, cases: &[Written]) {
    for &(operation, input, written, operands, expected) in cases {
        let texts = (operation, input, operands);
        match expected {
            Ok(part) => {
                let line = fields_in(session, texts);
                assert!(format!("\t{line}\t").contains(part), "{texts:?}: {line}");
                if !written.is_empty() {
                    let written = fields_outside((operation, written, operands));
                    assert_eq!(line, written, "{texts:?}");
                }
            }
            Err(kind) => {
                let found = refused(session, texts);
                assert_fault(&found, kind, &[(operation, 0)]);
                if !written.is_empty() {
                    let request = request(&Session::new(), (operation, written, operands));
                    let written = error(execute(&request, &mut fresh()));
                    assert_eq!(written.kind(), found.kind(), "{texts:?}");
                }
            }
        }
    }
}

// The condition of a stored value is one of the place where its name is written,
// also where the name cancels.
#[test]
fn a_cancelled_name_still_counts() {
    const ONE: &[(&str, &str)] = &[("point", "1")];
    const THREE: &[(&str, &str)] = &[("point", "3")];
    let outside = Err(FaultKind::OutsideDomain);
    let not_one = Ok("union(Iio(1), Ioi(1))");
    let mut session = with_values();
    assert_written(
        &mut session,
        &[
            ("at", "0*f", "0*((x^2 - 1)/(x - 1))", ONE, outside),
            ("at", "f^0", "((x^2 - 1)/(x - 1))^0", ONE, outside),
            (
                "at",
                "f - f",
                "(x^2 - 1)/(x - 1) - (x^2 - 1)/(x - 1)",
                ONE,
                outside,
            ),
            ("at", "0*pole", "0*(1/(x - 1))", ONE, outside),
            ("at", "0*pole", "0*(1/(x - 1))", THREE, Ok("\t0\t")),
            ("eval", "0*a", "0*root(x^2 - 2, 1)", &[], Ok("\t0\t")),
            ("eval", "0*b", "0*(x + 1)", &[], Ok("\t0\t")),
            ("ineq", "0*f < 1", "0*((x^2 - 1)/(x - 1)) < 1", &[], not_one),
            (
                "ineq",
                "or(x > 0, 0*f < 1)",
                "or(x > 0, 0*((x^2 - 1)/(x - 1)) < 1)",
                &[],
                not_one,
            ),
            (
                "rel-not",
                "0*f < 1",
                "0*((x^2 - 1)/(x - 1)) < 1",
                &[],
                Ok("union()"),
            ),
            (
                "eval",
                "0*pole",
                "0*(1/(x - 1))",
                &[],
                Err(FaultKind::UnknownSymbol),
            ),
            (
                "eval",
                "piecewise(true, 1, pole)",
                "piecewise(true, 1, 1/(x - 1))",
                &[],
                Ok("\t1\t"),
            ),
            (
                "expand",
                "(x + 1)^two",
                "(x + 1)^2",
                &[],
                Ok("\t1 + 2*x + x^2\t"),
            ),
            (
                "at",
                "x^(0*pole + 2)",
                "x^(0*(1/(x - 1)) + 2)",
                THREE,
                Err(FaultKind::NonIntegerExponent),
            ),
            (
                "ineq",
                "or(true, 0*f < 1)",
                "or(true, 0*((x^2 - 1)/(x - 1)) < 1)",
                &[],
                Ok("domain=reals()"),
            ),
            (
                "ineq",
                "and(false, 0*f < 1)",
                "and(false, 0*((x^2 - 1)/(x - 1)) < 1)",
                &[],
                Ok("solutions=union(); domain=reals()"),
            ),
            // A value that no expression has is an error where the building comes
            // to it, in every operand of a connective as well, but not in a
            // branch that is not selected.
            ("eval", "0*r", "", &[], Err(FaultKind::Unsupported)),
            (
                "ineq",
                "or(true, 0*r < 1)",
                "",
                &[],
                Err(FaultKind::Unsupported),
            ),
            ("eval", "piecewise(true, 1, r)", "", &[], Ok("\t1\t")),
        ],
    );
    // In a function expression the pole of `1/x` is in the term of the stored
    // value and that of `log(x)` in its condition.
    store(&mut session, "inverse", ("fexpr", "1/x", &[]));
    store(&mut session, "ln", ("fexpr", "log(x)", &[]));
    store(&mut session, "shifted", ("fexpr", "1/(x + 1)", &[]));
    const LESS: &[(&str, &str)] = &[BITS, NO_FACTS, ("binding", "x = -1")];
    const AT_ONE: &[(&str, &str)] = &[BITS, NO_FACTS, ("binding", "x = 1")];
    let nonzero = Ok("\t0\tx != 0\t");
    assert_written(
        &mut session,
        &[
            ("fexpr", "0*inverse", "0*(1/x)", &[], nonzero),
            ("fexpr", "0*ln", "0*log(x)", &[], nonzero),
            // What `or(true, ...)` or `and(false, ...)` absorbs leaves no condition,
            // but is built.
            (
                "fexpr",
                "piecewise(or(true, 0*ln < 1), 1, 2)",
                "piecewise(or(true, 0*log(x) < 1), 1, 2)",
                &[],
                Ok("\t1\ttrue\t"),
            ),
            (
                "fexpr",
                "piecewise(and(false, 0*ln < 1), 1, 2)",
                "piecewise(and(false, 0*log(x) < 1), 1, 2)",
                &[],
                Ok("\t2\ttrue\t"),
            ),
            (
                "fexpr",
                "piecewise(or(true, 0*r < 1), 1, 2)",
                "",
                &[],
                Err(FaultKind::Unsupported),
            ),
            (
                "fexpr",
                "zero/zero",
                "0/0",
                &[],
                Err(FaultKind::DivisionByZero),
            ),
            // The condition is one of the branch in which the name is written.
            // It comes from the pole that stays in the term of the branch.
            (
                "approx",
                "piecewise(x > 0, 0*shifted, 1)",
                "piecewise(x > 0, 0*(1/(x + 1)), 1)",
                LESS,
                Ok("[1, 1]"),
            ),
            (
                "approx",
                "piecewise(x < 0, 0*shifted, 1)",
                "piecewise(x < 0, 0*(1/(x + 1)), 1)",
                LESS,
                outside,
            ),
            (
                "approx",
                "piecewise(x > 2, f, 5)",
                "piecewise(x > 2, (x^2 - 1)/(x - 1), 5)",
                AT_ONE,
                Ok("[5, 5]"),
            ),
        ],
    );
    // The hole of `f` stays in a connective with a stored relation.
    store(&mut session, "above", ("ineq", "x > 0", &[]));
    for (operation, solutions) in [
        ("rel-and", "union(Ioo(0, 1), Ioi(1))"),
        ("rel-or", "union(Iio(1), Ioi(1))"),
    ] {
        let line = fields_in(&mut session, (operation, "above", &[("right", "0*f < 1")]));
        let written = "0*((x^2 - 1)/(x - 1)) < 1";
        let expected = fields_outside((operation, "x > 0", &[("right", written)]));
        assert!(line.contains(&format!("solutions={solutions}")), "{line}");
        assert_eq!(line, expected);
    }
    // The variable of a `root` is no name of the session.
    store(&mut session, "x", ("simplify", "1/(t - 1)", &[]));
    let line = fields_in(&mut session, ("alg", ROOT, &[]));
    assert!(line.contains("root(-2 + x^2, 1)"), "{line}");
}

// A span says what the text gets wrong, so an error at a part of the text in
// which a name stands for a value has none.
#[test]
fn an_error_has_a_span_unless_a_stored_name_is_written_there() {
    let mut session = with_values();
    bind(&mut session, "nine", "simplify", "x^9");
    let message = no_expression(&mut session);
    let zero = FaultKind::DivisionByZero;
    let exponent = FaultKind::NonIntegerExponent;
    for operation in NAMES_ARE_READ_BY {
        for (input, kind, span) in [
            ("d + 1/0", FaultKind::Unsupported, None),
            ("1/0 + d", zero, Some((0, 3))),
            ("x^two + 1/0", zero, Some((8, 11))),
            ("1/zero + x^two", zero, None),
            ("(a - a)^(-1)", zero, None),
            // The first error in the order of the building is reported.
            ("derivative(x/zero, x, 1) + d", zero, None),
            ("x + 1/(1 - 1) + b", zero, Some((4, 13))),
            ("x^y + two", exponent, Some((2, 3))),
            ("x^(b)", exponent, None),
            (
                "root(b^2 - 2, 5) + b",
                FaultKind::OutsideDomain,
                Some((0, 16)),
            ),
            (
                "b + croot(two^2 + y, 0)",
                FaultKind::UnknownSymbol,
                Some((4, 23)),
            ),
            ("two + ", FaultKind::Syntax, Some((6, 6))),
            // An error of reading the text has its span also at such a name.
            ("two two", FaultKind::Syntax, Some((4, 7))),
        ] {
            let found = refused(&mut session, (operation, input, &[]));
            assert_eq!(found.kind(), ErrorKind::Fault(kind), "{input}: {found:?}");
            let span = span.and_then(|(start, end)| Span::new(start, end));
            assert_eq!(found.span(), span, "{operation} {input}");
            assert_eq!(frames(&found), [(operation, 0)]);
            assert_eq!(found.message() == message, input == "d + 1/0");
        }
        // A limit follows the same rule.
        let limits = Limits::new().with_max_exponent(10);
        for (input, span) in [("y^20 + b", Span::new(2, 4)), ("y + nine^2", None)] {
            let request = at(&session, operation, input);
            let found = error(session.execute(&request, &mut context(limits)));
            assert_eq!(exceeded(&found).0, LimitField::Exponent, "{input}");
            assert_eq!(found.span(), span, "{operation} {input}");
            assert_eq!(frames(&found), [(operation, 0)]);
        }
    }
    // An exponent is the number that a name stands for, also in a `derivative`, which
    // `eval` does not take.
    let input = "derivative(x^two, x, 1)";
    let found = refused(&mut session, ("eval", input, &[]));
    assert_fault(&found, FaultKind::UnknownSymbol, &[("eval", 0)]);
    let written = fields_outside(("fexpr", "derivative(x^2, x, 1)", &[]));
    assert_eq!(fields_in(&mut session, ("fexpr", input, &[])), written);
}

/// An operation that reads a term and those that read a function expression.
const NAMES_ARE_READ_BY: [&str; 2] = ["eval", "fexpr"];

// The values are written as expressions before the building, so a limit that this
// exceeds is an error even where the name is in a branch that is not selected.
#[test]
fn a_value_that_does_not_fit_is_an_error_in_every_branch() {
    let mut session = with_values();
    store(&mut session, "large", ("factor", "x^20 - 2", &[]));
    let limits = Limits::new().with_max_exponent(10);
    for operation in NAMES_ARE_READ_BY {
        let request = at(&session, operation, "piecewise(true, 1, large)");
        let found = error(session.execute(&request, &mut context(limits)));
        assert_eq!(exceeded(&found).0, LimitField::Exponent);
        assert_eq!((found.span(), frames(&found)), (None, vec![(operation, 0)]));
        let request = at(&session, operation, "piecewise(true, 1, d)");
        let outcome = session.execute(&request, &mut context(limits));
        assert!(line(&outcome).contains("\t1"), "{outcome:?}");
        // A `derivative` there is not built, with a value that has its variable or not.
        for name in ["b", "y"] {
            let input = format!("piecewise(true, 1, derivative({name}*x^20, x, 1))");
            let request = at(&session, operation, &input);
            let outcome = session.execute(&request, &mut context(limits));
            assert!(line(&outcome).contains("\t1"), "{outcome:?}");
        }
    }
}

// A name in the first operand of a `derivative` or a `substitute` is its value there: the
// variable of the call gets another name when the value has its symbol, a name that
// cancels leaves the pole of its value, and an exponent or an order is a number.
#[test]
fn a_name_in_a_call_stands_for_its_value_at_its_place() {
    let mut session = Session::new();
    for (name, input) in [
        ("y", "1/(x - 1)"),
        ("m", "x"),
        ("k", "2"),
        ("z", "0"),
        ("l", "log(x)"),
        ("b", "x + 1"),
    ] {
        bind(&mut session, name, "simplify", input);
    }
    for (operation, input, expected) in [
        (
            "simplify",
            "derivative(m*x, x, 1)",
            "substitute(derivative(x*x_, x_, 1), x_ = x)",
        ),
        (
            "simplify",
            "substitute(b*x, x = 3)",
            "substitute(x_*(1 + x), x_ = 3)",
        ),
        (
            "simplify",
            "derivative(y*t, t, 1)",
            "derivative(t*(-1 + x)^(-1), t, 1)",
        ),
        (
            "simplify",
            "derivative(derivative(k*t, t, 1), t, 0)",
            "derivative(2*t, t, 1)",
        ),
        (
            "simplify",
            "derivative(0*y, t, 1)",
            "derivative(0*(-1 + x)^(-1), t, 1)",
        ),
        (
            "simplify",
            "0*y + derivative(b, t, 0)",
            "1 + x + 0*(-1 + x)^(-1)",
        ),
        (
            "simplify",
            "y^0*derivative(b, t, 0)",
            "((-1 + x)^(-1))^0*(1 + x)",
        ),
        (
            "fexpr",
            "derivative(0*y, t, 0)",
            "function-value\t0\t-1 + x != 0\t-",
        ),
        // A function of the text keeps its condition with the value.
        (
            "fexpr",
            "derivative(0*log(b), t, 0)",
            "function-value\t0\t1 + x != 0\t-",
        ),
        (
            "fexpr",
            "derivative(l, t, 0) + l",
            "function-value\t2*log(x)\tx != 0\t-",
        ),
        // What a `substitute` replaces is no name, and one on its right side or in an
        // order is outside the first operand.
        (
            "simplify",
            "0*y + substitute(k*t, k = 5)",
            "substitute(k*t, k = 5) + 0*(-1 + x)^(-1)",
        ),
        (
            "simplify",
            "0*y + substitute(t^2, t = b)",
            "substitute(t^2, t = 1 + x) + 0*(-1 + x)^(-1)",
        ),
        (
            "simplify",
            "0*y + derivative(t^2, t, k)",
            "derivative(t^2, t, 2) + 0*(-1 + x)^(-1)",
        ),
        ("simplify", "derivative(x^k, x, 1)", "derivative(x^2, x, 1)"),
        (
            "fexpr",
            "derivative(x^k, x, 1)",
            "function-value\tderivative(x^2, x, 1)\tdefined(derivative(x^2, x, 1))\t-",
        ),
        ("simplify", "derivative(m, t, 0) + x^k", "x + x^2"),
        ("simplify", "derivative(m, t, k)", "derivative(x, t, 2)"),
        (
            "fexpr",
            "derivative(m, t, k)",
            "function-value\tderivative(x, t, 2)\tdefined(derivative(x, t, 2))\t-",
        ),
    ] {
        let line = fields_in(&mut session, (operation, input, &[]));
        assert_eq!(line, expected, "{operation} {input}");
    }
    // An error at a part of the text without a name has its span there, and another one
    // has none.
    let zero = FaultKind::DivisionByZero;
    let outside = FaultKind::OutsideDomain;
    for (operation, input, kind, span) in [
        (
            "simplify",
            "derivative(k + 1/0, t, 0)",
            zero,
            Some((15, 18)),
        ),
        ("simplify", "derivative(k, t, 0) + 1/z", zero, None),
        ("ineq", "derivative(k, t, 0) + 1/z > 0", zero, None),
        ("fexpr", "derivative(k, t, 0) + 1/z", zero, None),
        ("fexpr", "derivative(k, t, 0) + 0*log(z)", outside, None),
        (
            "simplify",
            "derivative(root(t^2 - 2, k), t, 0)",
            outside,
            None,
        ),
    ] {
        let found = refused(&mut session, (operation, input, &[]));
        assert_eq!(found.kind(), ErrorKind::Fault(kind), "{input}: {found:?}");
        let span = span.and_then(|(start, end)| Span::new(start, end));
        assert_eq!(found.span(), span, "{operation} {input}");
        assert_eq!(frames(&found), [(operation, 0)]);
    }
    // The variable of the `derivative` is a name inside it, whose value it is taken at.
    bind(&mut session, "x", "simplify", "5");
    let line = fields_in(&mut session, ("simplify", "derivative(x^2, x, 1)", &[]));
    assert_eq!(line, "substitute(derivative(x^2, x, 1), x = 5)");
}

/// The fields of the line of a request without the versions, or the kind of its
/// error.
fn outcome_of(
    session: &mut Session,
    texts: RequestTexts,
) -> std::result::Result<String, ErrorKind> {
    let request = request(session, texts);
    let outcome = session.execute(&request, &mut fresh());
    let kind = outcome.result().as_ref().map_err(|error| error.kind());
    kind.map(|_| String::from(line(&outcome).splitn(5, '\t').last().unwrap()))
}

/// The error of a value that is outside the domain of a part.
const OUTSIDE: std::result::Result<String, ErrorKind> =
    Err(ErrorKind::Fault(FaultKind::OutsideDomain));

/// What `term` means where it is a formal `derivative` or `substitute`, with these
/// two computed.
fn computed(term: &Term, c: &mut Context) -> Term {
    if let Some((expr, variable, order)) = term.as_derivative() {
        let expr = computed(expr, c);
        let value = FunctionValue::from_term(&expr, Assumptions::new(), c).unwrap();
        let order = order.display(c).unwrap().parse().unwrap();
        value
            .differentiate(variable, order, c)
            .unwrap()
            .term()
            .clone()
    } else if let Some(target) = term.as_substitute_target() {
        let target = computed(target, c);
        let count = term.substitute_binding_count().unwrap();
        let bindings = (0..count).map(|index| {
            let (name, value) = term.substitute_binding(index).unwrap();
            (String::from(name), computed(value, c))
        });
        let bindings: Vec<_> = bindings.collect();
        substitute_term(&target, &bindings, c).unwrap()
    } else {
        term.clone()
    }
}

// The values stand in the first operand of a `derivative` or a `substitute` where their
// names are written, and neither binds or replaces a symbol of a value: it binds
// another symbol instead.
#[test]
fn a_call_binds_no_symbol_of_its_values() {
    let c = &mut fresh();
    let numbers = [("x", "2"), ("y", "3"), ("t", "5")];
    let numbers = numbers.map(|(name, text)| (String::from(name), parse(text, c).unwrap()));
    for (bindings, input, expected) in [
        (
            &[("z", "y"), ("y", "x + t")][..],
            "substitute(x*y, x = z)",
            "21",
        ),
        (&[("y", "x + 3")], "substitute(x*y, x = x + 1)", "15"),
        (&[("y", "t")], "substitute(x*y, x = x + 1)", "15"),
        // The variable of a `substitute` is no name of the session inside it.
        (
            &[("x", "1/(t - 5)")],
            "derivative(substitute(x*y, x = 2), y, 1)",
            "2",
        ),
        (
            &[("x", "1/(t - 5)"), ("k", "7")],
            "derivative(substitute(x*y, x = k), y, 1)",
            "7",
        ),
        // Names in an order and in a right side, with a `derivative` in it.
        (&[("k", "2")], "derivative(x^3, x, k)", "12"),
        (
            &[("k", "x*y")],
            "substitute(z^2, z = derivative(k*x, x, 1))",
            "36",
        ),
        (&[("k", "x")], "derivative(k*x, x, 1)", "2"),
    ] {
        let mut session = Session::new();
        for (name, text) in bindings {
            bind(&mut session, name, "simplify", text);
        }
        for operation in ["simplify", "fexpr"] {
            let request = at(&session, operation, input);
            let term = match session.execute(&request, &mut fresh()).into_result() {
                Ok(Settled::Value(Answer::Term(term))) => term,
                Ok(Settled::Value(Answer::FunctionValue(value))) => value.term().clone(),
                other => panic!("{operation} {input}: {other:?}"),
            };
            let value = substitute_term(&computed(&term, c), &numbers, c).unwrap();
            assert_eq!(value.display(c).unwrap(), expected, "{operation} {input}");
        }
    }
    // The pole of a value that cancels there stays where the name is written. The
    // variable gets another name when the value has its symbol.
    let mut session = with_values();
    let line = fields_in(&mut session, ("simplify", "derivative(0*pole, t, 1)", &[]));
    assert_eq!(line, "derivative(0*(-1 + x)^(-1), t, 1)");
    let line = fields_in(&mut session, ("simplify", "derivative(0*pole, x, 1)", &[]));
    let of_x = "derivative(0*(-1 + x)^(-1), x_, 1)";
    assert_eq!(line, of_x);
    // A second call has the same symbol, so the two are equal.
    let twice = "derivative(0*pole, x, 1) + derivative(0*pole, x, 1)";
    let line = fields_in(&mut session, ("simplify", twice, &[]));
    assert_eq!(line, format!("2*{of_x}"));
    let line = fields_in(&mut session, ("simplify", "derivative(y*pole, y, 1)", &[]));
    assert!(!line.contains("0*"), "{line}");
    // In a function expression the condition of such a call is that it has a value.
    for input in ["derivative(0*f, x, 1)", "derivative(0*pole, x, 1)"] {
        let line = fields_in(&mut session, ("fexpr", input, &[]));
        assert_eq!(line, format!("function-value\t{of_x}\tdefined({of_x})\t-"));
    }
    // An `x` that the text writes beside the name is the variable of the call, and the
    // call is taken at the `x` outside it.
    let taken = "substitute(derivative(x*x_, x_, 1), x_ = x)";
    let request = ("simplify", "derivative(m*x, x, 1)", &[][..]);
    assert_eq!(fields_in(&mut session, request), taken);
    let request = ("fexpr", "derivative(m*x, x, 1)", &[][..]);
    let line = fields_in(&mut session, request);
    assert_eq!(
        line,
        format!("function-value\t{taken}\tdefined({taken})\t-")
    );
}

// The pole of a name that cancels in a call is not lost with it: the answer is stored,
// and it has no value where the value of the name has none, in a `defined` as well.
#[test]
fn a_stored_call_keeps_the_poles_of_its_names() {
    let mut session = with_values();
    store(&mut session, "s", ("fexpr", "derivative(0*f, x, 1)", &[]));
    let is_defined = "piecewise(defined(s), 1, 2)";
    let [one, three] = ["x = 1", "x = 3"].map(|point| [("binding", point)]);
    assert_eq!(outcome_of(&mut session, ("f-subs", "s", &one)), OUTSIDE);
    let found = fields_in(&mut session, ("f-subs", "s", &three));
    assert!(found.starts_with("function-value\t"), "{found}");
    let found = fields_in(&mut session, ("f-subs", is_defined, &one));
    assert_eq!(found, "function-value\t2\ttrue\t-");
    let found = fields_in(&mut session, ("f-subs", is_defined, &three));
    assert!(!found.starts_with("function-value\t2\t"), "{found}");
}

// A name in the first operand of a call can cancel at one place and stay in a branch at
// another. Its pole at the first place is not lost with it.
#[test]
fn a_pole_stays_where_a_name_cancels_and_stays_elsewhere() {
    let mut session = Session::new();
    let (pole, hole) = ("(1/(x - 1))", "(x + 1 + 0/(x - 1))");
    bind(&mut session, "y", "simplify", pole);
    store(&mut session, "e", ("fexpr", pole, &[]));
    let whole = ("rat-diff", "((x^2 - 1)/(x - 1))^2/2", &[][..]);
    store(&mut session, "f", whole);
    let calls = [
        "derivative(_, v, 0)",
        "substitute(_, v = 2)",
        "derivative(derivative(_, v, 0), t, 0)",
        "derivative(substitute(_, v = 2), t, 0)",
        "substitute(v*derivative(_, t, 0), v = 2)",
        "1 + derivative(_, v, 0)^2",
    ];
    let answer = |session: &mut Session, input: &str, point: &str| {
        outcome_of(session, ("f-subs", input, &[("binding", point)]))
    };
    for operand in [
        "(0*U + 1)*piecewise(x > 2, U, 1)",
        "(U - U + 1)*piecewise(x > 2, U, 1)",
        "cos(0*U)*piecewise(x > 2, U, 1)",
        "piecewise(x > 2, U, 0*U + 1)",
        "piecewise(x > 2, U, piecewise(x > 1, U, U^0))",
        "v*(0*U + 1)*piecewise(x > 2, U, 1)",
        "U^0*piecewise(x > 2, U, 1)",
        "(U - U)^0*piecewise(x > 2, U, 1)",
        "0*U + piecewise(x > 2, U, 1)",
        "U - U + piecewise(x > 2, U, 1)",
    ] {
        for call in calls {
            let input = call.replace('_', operand);
            for (name, text) in [("y", pole), ("e", pole), ("f", hole)] {
                let [named, written] = [name, text].map(|text| input.replace('U', text));
                let empty = &mut Session::new();
                // The point that the pole excludes, and one on each side.
                assert_eq!(answer(&mut session, &named, "x = 1"), OUTSIDE, "{named}");
                assert_eq!(answer(empty, &written, "x = 1"), OUTSIDE, "{written}");
                for point in ["x = 0", "x = 3"] {
                    let expected = answer(empty, &written, point);
                    assert!(expected.is_ok(), "{written} at {point}");
                    assert_eq!(answer(&mut session, &named, point), expected, "{named}");
                }
                if name != "e" {
                    let found = fields_in(&mut session, ("simplify", &named, &[]));
                    let expected = fields_outside(("simplify", &written, &[]));
                    assert_eq!(found, expected, "{named}");
                }
            }
        }
    }
}

// A product with 0, a power of 0 and a difference drop a call and keep its poles. The
// symbol that the call binds in the place of its variable is not left without it.
#[test]
fn a_form_that_cancels_leaves_no_symbol_of_its_own() {
    let mut session = Session::new();
    let empty = &mut Session::new();
    let values = [("y", "(1/(x - 1))"), ("u", "(x + 1)"), ("z", "(u + y_)")];
    bind(&mut session, "z", "simplify", values[2].1);
    bind(&mut session, "y", "simplify", values[0].1);
    bind(&mut session, "u", "simplify", values[1].1);
    for operand in ["U", "U*x", "0*U", "x/U", "1/x + U", "Z/U", "x*Z + 1/U"] {
        for call in ["_", "substitute(_, t = 2)"] {
            for around in ["0*_ + x", "_^0", "_ - _ + 1/x", "1/(_ - _)", "x*(0*_)"] {
                let input = around.replace('_', call);
                for (name, text) in &values[..2] {
                    let named = operand.replace('U', name).replace('Z', "z");
                    let named = input.replace('_', &format!("derivative({named}, x, 1)"));
                    // Every operand has a value with the symbol `x`, so the variable is
                    // `x_` in the written text, and its own value is `x`.
                    let written = operand.replace('x', "x_").replace('U', text);
                    let written = written.replace('Z', values[2].1);
                    let written = match operand.contains('x') {
                        true => format!("substitute(derivative({written}, x_, 1), x_ = x)"),
                        false => format!("derivative({written}, x_, 1)"),
                    };
                    let written = input.replace('_', &written);
                    let texts = [&named, &written];
                    let [found, expected] = texts.map(|text| ("simplify", text.as_str(), &[][..]));
                    let expected = outcome_of(empty, expected);
                    assert_eq!(outcome_of(&mut session, found), expected, "{named}");
                    for point in ["-1", "0", "1", "3"] {
                        let point = &[("point", point)];
                        let [found, expected] = texts.map(|text| ("at", text.as_str(), &point[..]));
                        let expected = outcome_of(empty, expected);
                        assert_eq!(outcome_of(&mut session, found), expected, "{named}");
                    }
                }
            }
        }
    }
    let input = "derivative(0*y, x, 1) - derivative(0*y, x, 1)";
    let zero = &[("property", "zero")];
    let found = fields_in(&mut session, ("ask", input, zero));
    assert_eq!(found, "query\ttrue; evidence: proved\t-\t-");
    for (input, point, has_value) in [
        ("0*derivative(x/u, x, 1)", "x = -1", false),
        ("0*derivative(x/u, x, 1)", "x = 3", true),
        (
            "piecewise(0*derivative(x/u, x, 1) > 0, 1, 2)",
            "x = -1",
            false,
        ),
        ("derivative(y*x, x, 1)^0", "x = 1", false),
        ("derivative(y*x, x, 1)^0", "x = 3", true),
    ] {
        let found = outcome_of(&mut session, ("f-subs", input, &[("binding", point)]));
        assert_eq!(found != OUTSIDE, has_value, "{input} at {point}: {found:?}");
        assert!(
            !format!("{found:?}").contains("u != 0"),
            "{input}: {found:?}"
        );
    }
    // The variable is itself a name, and its value has the symbol of that name.
    bind(&mut session, "x", "simplify", "x + 1");
    for (input, expected) in [
        (
            "0*derivative(1/x, x, 1) + x",
            "1 + x + 0*substitute(derivative(x^(-1), x, 1), x = 1 + x)",
        ),
        ("0*derivative(x*z, x, 1) + u", "1 + x"),
        (
            "derivative(x^2, x, 1)",
            "substitute(derivative(x^2, x, 1), x = 1 + x)",
        ),
    ] {
        assert_eq!(value(&mut session, "simplify", input), expected, "{input}");
    }
    // The first of these keeps its `substitute` for the pole, and `at` takes none.
    let found = refused(
        &mut session,
        ("at", "0*derivative(1/x, x, 1) + 5", &[("point", "-1")]),
    );
    assert_fault(&found, FaultKind::NotPolynomial, &[("at", 0)]);
    // A symbol of a value with the name of another name and `_` stays as it is.
    for (input, expected) in [
        ("derivative(0*y + y_, q, 0)", "y_ + 0*(-1 + x)^(-1)"),
        (
            "derivative(0*y + z, x, 1)",
            "derivative(u + y_ + 0*(-1 + x)^(-1), x_, 1)",
        ),
    ] {
        assert_eq!(value(&mut with_y(), "simplify", input), expected, "{input}");
    }
}

/// A session with a pole `y` in `x` and a value `z` with symbols like its name.
fn with_y() -> Session {
    let mut session = Session::new();
    bind(&mut session, "z", "simplify", "u + y_");
    bind(&mut session, "y", "simplify", "1/(x - 1)");
    session
}

// A part of a call that has no value once the value of a name stands in it is an error
// of the whole request, as in the text with the value written out: also in a `defined`,
// where the part cancels, and in a branch that the values do not select.
#[test]
fn a_form_fails_where_a_value_leaves_a_part_without_one() {
    let mut session = Session::new();
    let piece = "piecewise(x != 1, 1/(x - 1), 0)";
    for (name, texts) in [
        ("z", ("simplify", "0", &[][..])),
        ("j", ("simplify", "-1", &[])),
        ("n", ("simplify", "1", &[])),
        ("k", ("fexpr", "x + 0/(x + 1)", &[])),
        ("g", ("fexpr", piece, &[])),
    ] {
        store(&mut session, name, texts);
    }
    let at_1 = &[WIDE, NO_FACTS, ("binding", "t = 1")];
    let part = "defined(piecewise(t != 2, 1/z, 5))";
    for condition in ["_", "not(_)", "or(_, t > 2)", "and(_, t > 0)"] {
        let input = format!("piecewise({}, 3, 4)", condition.replace('_', part));
        for call in ["derivative(_, v, 0)", "substitute(_, v = 2)"] {
            let input = call.replace('_', &input);
            for (operation, operands) in [("approx", &at_1[..]), ("simplify", &[])] {
                let found = refused(&mut session, (operation, &input, operands));
                assert_fault(&found, FaultKind::DivisionByZero, &[(operation, 0)]);
            }
        }
        // It is the same outside a call.
        let found = refused(&mut session, ("approx", &input, at_1));
        assert_fault(&found, FaultKind::DivisionByZero, &[("approx", 0)]);
        // A value that leaves the part defined changes nothing.
        let input = format!("derivative({}, v, 0)", input.replace('z', "n"));
        let written = input.replace("1/n", "1/1");
        let expected = fields_outside(("approx", &written, at_1));
        assert_eq!(fields_in(&mut session, ("approx", &input, at_1)), expected);
    }
    for operation in ["simplify", "fexpr"] {
        let input = "derivative(piecewise(defined(log(z)), 3, 4), v, 0)";
        let found = refused(&mut session, (operation, input, &[]));
        assert_fault(&found, FaultKind::OutsideDomain, &[(operation, 0)]);
    }
    let zero = FaultKind::DivisionByZero;
    let outside = FaultKind::OutsideDomain;
    for (operation, input, kind) in [
        ("eval", "derivative(0*log(z), q, 0)", outside),
        ("eval", "derivative(log(z)^0, q, 0)", outside),
        ("fexpr", "derivative(piecewise(j > 0, 1/z, 1), v, 0)", zero),
        ("fexpr", "derivative(piecewise(j > 0, 1/z, v), v, 1)", zero),
    ] {
        let found = refused(&mut session, (operation, input, &[]));
        assert_fault(&found, kind, &[(operation, 0)]);
        let written = input.replace('z', "0").replace("j ", "-1 ");
        let written = outcome_of(&mut Session::new(), (operation, &written, &[]));
        assert_eq!(written, Err(ErrorKind::Fault(kind)), "{input}");
    }
    // A value that is not selected and has its poles leaves nothing.
    let input = "derivative(piecewise(false, k, 1), v, 0)";
    let found = fields_in(&mut session, ("fexpr", input, &[]));
    assert_eq!(found, "function-value\t1\ttrue\t-");
    // A value that `f-subs` gives a symbol leaves a `defined` false.
    for input in [
        "piecewise(defined(1/q), 1, 2)",
        "piecewise(defined(log(q)), 1, 2)",
    ] {
        let found = fields_in(&mut session, ("f-subs", input, &[("binding", "q = 0")]));
        assert_eq!(found, "function-value\t2\ttrue\t-", "{input}");
    }
    // The poles of a value count only in the branch of the value that has them.
    for input in ["g", "derivative(g, v, 0)"] {
        let found = fields_in(&mut session, ("f-subs", input, &[("binding", "x = 1")]));
        assert_eq!(found, "function-value\t0\ttrue\t-", "{input}");
    }
}

// Beside a call with a name, and inside it, the rest of the text means what it does in
// the written text: a value that is a `derivative` in the symbol of that name keeps its
// pole where it cancels, and a condition that has no value at a point selects no branch
// there.
#[test]
fn a_form_leaves_what_is_beside_its_names_as_written() {
    let empty = &mut Session::new();
    let session = &mut Session::new();
    let slope = "derivative(1/x, x, 1)";
    bind(session, "d", "simplify", slope);
    bind(session, "x", "simplify", "5");
    for input in [
        "0*D + derivative(X, v, 0)",
        "D^0 + derivative(X, v, 0)",
        "D - D + derivative(X, v, 0)",
        "derivative(0*D + X, v, 0)",
    ] {
        let named = input.replace('D', "d").replace('X', "x");
        let written = input.replace('D', slope).replace('X', "5");
        let above = [&named, &written].map(|text| format!("{text} > 0"));
        for (operation, [named, written], operands) in [
            ("simplify", [&named, &written], &[][..]),
            ("at", [&named, &written], &[("point", "0")]),
            ("at", [&named, &written], &[("point", "2")]),
            ("ineq", above.each_ref(), &[]),
        ] {
            let found = outcome_of(session, (operation, named, operands));
            let expected = outcome_of(empty, (operation, written, operands));
            assert_eq!(found, expected, "{operation} {named}");
            let is_hole = operands == [("point", "0")];
            assert_eq!(found == OUTSIDE, is_hole, "{operation} {named}");
        }
    }
    let session = &mut Session::new();
    bind(session, "u", "simplify", "x + y");
    bind(session, "y", "simplify", "2");
    bind(session, "k", "simplify", "2");
    let part = "piecewise(defined(piecewise(1/(x - 1) != 0, 3, t)), 5, 6)";
    let at_1 = &[
        WIDE,
        NO_FACTS,
        ("binding", "x = 1"),
        ("binding", "t = 5"),
        ("binding", "y = 0"),
    ];
    for (named, written, expected) in [
        (
            "_ + derivative(u*y, v, 0)",
            "_ + derivative((x + y)*2, v, 0)",
            "[8, 8]",
        ),
        ("derivative(_*k, v, 0)", "derivative(_*2, v, 0)", "[12, 12]"),
    ] {
        let [named, written] = [named, written].map(|text| text.replace('_', part));
        let found = outcome_of(session, ("approx", &named, at_1));
        assert_eq!(
            found,
            outcome_of(empty, ("approx", &written, at_1)),
            "{named}"
        );
        assert!(found.is_ok_and(|line| line.contains(expected)), "{named}");
    }
    let input = "derivative(piecewise(1/(x - 1) != 0, 3, t)*k, w, 1)";
    for point in ["x = 1", "x = 3"] {
        let operands = &[("binding", point)];
        let found = outcome_of(session, ("f-subs", input, operands));
        let written = input.replace('k', "2");
        assert_eq!(
            found,
            outcome_of(empty, ("f-subs", &written, operands)),
            "{point}"
        );
        assert_eq!(found == OUTSIDE, point == "x = 1", "{point}");
    }
    // A condition without a symbol can lack a value too.
    for lost in [
        "abs(substitute(1/v, v = k - 2)) < 0",
        "1/(log(4) - k*log(2)) == 0",
    ] {
        let named = format!("derivative(piecewise({lost}, 3, t)*t, t, 1)");
        let found = outcome_of(session, ("fexpr", &named, &[]));
        let written = named.replace('k', "2");
        assert_eq!(
            found,
            outcome_of(empty, ("fexpr", &written, &[])),
            "{named}"
        );
    }
}

// A call adds no pole to what is beside it: neither the pole of a branch that the
// point does not select, nor one that a cancelled `derivative` has in its variable
// where a name has the same text.
#[test]
fn a_form_adds_no_pole_beside_its_names() {
    let branch = "piecewise(x > 2, derivative(1/(x - 1), x, 1), 7)";
    let slope = "derivative(1/(x - 1), x, 1)";
    let empty = &mut Session::new();
    for (value, x, input, point, expected) in [
        (branch, "5", "E + derivative(X, v, 0)", "1", "[12, 12]"),
        (
            branch,
            "5",
            "piecewise(E > 6, 1, 2) + derivative(X, v, 0)",
            "1",
            "[6, 6]",
        ),
        (branch, "5", "piecewise(defined(G), 1, 2)", "1", "[1, 1]"),
        (
            slope,
            "x - 1",
            "piecewise(defined(0*E), 1, 2) + derivative(X, v, 0)",
            "2",
            "[2, 2]",
        ),
        (
            "derivative(1/(x - y), x, 1)",
            "5",
            "piecewise(defined(0*E), 1, 2) + derivative(X, v, 0)",
            "2",
            "[6, 6]",
        ),
        (
            "derivative(1/x, x, 1)",
            "0",
            "piecewise(defined(0*E), 1, 2) + derivative(X, v, 0)",
            "2",
            "[1, 1]",
        ),
    ] {
        let session = &mut Session::new();
        bind(session, "e", "simplify", value);
        bind(session, "x", "simplify", x);
        bind(session, "g", "fexpr", "e + derivative(x, v, 0)");
        let x_is = format!("x = {point}");
        let operands = &[
            WIDE,
            NO_FACTS,
            ("binding", x_is.as_str()),
            ("binding", "y = 5"),
        ];
        let named = input.replace('E', "e").replace('X', "x").replace('G', "g");
        let found = fields_in(session, ("approx", &named, operands));
        assert!(found.contains(expected), "{named}: {found}");
        let whole = format!("({value} + derivative({x}, v, 0))");
        let written = input
            .replace('G', &whole)
            .replace('E', &format!("({value})"));
        let written = written.replace('X', &format!("({x})"));
        assert_eq!(
            found,
            fields_in(empty, ("approx", &written, operands)),
            "{named}"
        );
    }
    // The same for a `substitute` that stays in a value.
    let session = &mut Session::new();
    bind(session, "e", "simplify", "substitute(1/x, x = x + 1)");
    bind(session, "x", "simplify", "5");
    let input = "e + derivative(x, v, 0)";
    let found = fields_in(session, ("f-subs", input, &[("binding", "x = 0")]));
    assert!(
        found.starts_with("function-value\t5 + substitute("),
        "{found}"
    );
    let session = &mut Session::new();
    bind(session, "e", "simplify", slope);
    bind(session, "x", "simplify", "x - 1");
    for (operation, above, operands) in [
        ("simplify", "", &[][..]),
        ("ineq", " >= 0", &[]),
        ("at", "", &[("point", "2")]),
    ] {
        let named = format!("0*e + derivative(x, v, 0){above}");
        let written = format!("0*{slope} + derivative(x - 1, v, 0){above}");
        let found = fields_in(session, (operation, &named, operands));
        let expected = fields_in(empty, (operation, &written, operands));
        assert_eq!(found, expected, "{operation}");
    }
}

// A call that a value keeps binds its own symbols, also beside a name with the same text
// and where the call is dropped: its poles stay in it. `approx` and `at` take no
// `substitute` and no `derivative` of order 1, which they find then. Where nothing is
// dropped, the condition of a function value stays within the limits.
#[test]
fn a_call_that_a_value_keeps_binds_its_symbols() {
    let at_zero: &[(&str, &str)] = &[("x", "0"), ("d", "derivative(1/(x - y), x, 1)"), ("x", "5")];
    let stored: &[(&str, &str)] = &[
        ("y", "1/(x - 1)"),
        ("d", "derivative(x*y, x, 1)"),
        ("y", "1/(x - 2)"),
    ];
    let moved: &[(&str, &str)] = &[("d", "piecewise(x > 2, substitute(1/x, x = x + 1), 7)")];
    let under: &[(&str, &str)] = &[("d", "derivative(1/(x - 1), x_, 1)"), ("x", "x - 1")];
    let kept = "substitute(derivative((x - y)^(-1), x, 1), x = 0)";
    let long: &[(&str, &str)] = &[
        ("d", kept),
        ("c", "1 + x*derivative(x/(x - 1), x, 1)"),
        ("k", "3"),
    ];
    let later = "piecewise(t > 5, derivative(y, v, 0), 7)";
    let written = "substitute(derivative(x_*(-1 + x)^(-1), x_, 1), x_ = x)";
    let x_and_t = &[("binding", "x = 2"), ("binding", "t = 0")];
    for (names, operation, input, operands, expected) in [
        (
            at_zero,
            "approx",
            "piecewise(defined(0*d), 10, 20) + derivative(x, v, 0)",
            &[("binding", "y = 5")][..],
            "Undecided",
        ),
        (
            at_zero,
            "approx",
            "piecewise(defined(derivative(d*x - 5*d, v, 0)), 10, 20)",
            &[("binding", "y = 0")],
            "Undecided",
        ),
        (
            at_zero,
            "simplify",
            "0*derivative(d, v, 0) + derivative(x, v, 0)",
            &[],
            &format!("5 + 0*{kept}"),
        ),
        (stored, "simplify", "d", &[], written),
        (
            stored,
            "approx",
            &format!("piecewise(defined(0*d), 10, 20) + {later}"),
            x_and_t,
            "Undecided",
        ),
        (
            stored,
            "simplify",
            &format!("0*d + {later}"),
            &[],
            &format!("piecewise(t > 5, (-2 + x)^(-1), 7) + 0*{written}"),
        ),
        (stored, "at", "0*d + 1", &[("point", "3")], "NotPolynomial"),
        (stored, "at", "0*d + 1", &[("point", "1")], "NotPolynomial"),
        (
            moved,
            "approx",
            "piecewise(defined(derivative(d*t, v, 0)), 1, 2)",
            &[("binding", "x = 0"), ("binding", "t = 1")],
            "[1, 1]",
        ),
        (
            under,
            "approx",
            "piecewise(defined(0*d), 10, 20) + derivative(x, v, 0)",
            &[("binding", "x = 1")],
            "[20, 20]",
        ),
        (
            long,
            "fexpr",
            "piecewise(d > c, d, d) + derivative(k, v, 0)",
            &[],
            &format!("3 + {kept}"),
        ),
    ] {
        let session = &mut Session::new();
        for (name, value) in names {
            bind(session, name, "simplify", value);
        }
        let mut operands = operands.to_vec();
        if operation == "approx" {
            operands.extend([WIDE, NO_FACTS]);
        }
        let request = request(session, (operation, input, &operands));
        let found = run(session, &request);
        assert!(found.contains(&format!("\t{expected}")), "{input}: {found}");
    }
}

// A `substitute` or a `derivative` that a value has keeps its poles where it is, beside a
// call and without one. `ineq` leaves a relation with it unsolved.
#[test]
fn a_form_takes_the_poles_of_a_value_with_its_substitute() {
    let stored: &[(&str, &str)] = &[("y", "1/(x - 1)"), ("g", "derivative(x*y, x, 1)")];
    let moved: &[(&str, &str)] = &[("d", "substitute(1/x, x = x + 1)"), ("k", "3")];
    let other: &[(&str, &str)] = &[("s", "substitute(1/(t - 1), t = u + 3)")];
    let fixed: &[(&str, &str)] = &[("d", "substitute(derivative(1/(x - 1), x, 1), x = 3)")];
    let at_zero: &[(&str, &str)] = &[("p", "0"), ("d", "derivative(1/(p - x), p, 1)"), ("p", "5")];
    let unselected: &[(&str, &str)] = &[
        ("x", "5"),
        ("d", "derivative(1/x, x, 1)"),
        ("w", "piecewise(t > 0, 7, d)"),
    ];
    let t_is_1 = ("binding", "t = 1");
    let s_kept = "substitute((-1 + t)^(-1), t = 3 + u)";
    let d_kept = "substitute(derivative((-1 + x)^(-1), x, 1), x = 3)";
    let p_kept = "substitute(derivative((p - x)^(-1), p, 1), p = 0)";
    let g_kept = "substitute(derivative(x_*(-1 + x)^(-1), x_, 1), x_ = x)";
    let relation = "relation\tcompleteness=unsolved; solutions=union(); domain=reals()";
    for (names, texts, expected) in [
        (
            stored,
            ("ineq", "0*g + x > 0", &[][..]),
            format!("{relation}; residual=x + 0*{g_kept} > 0"),
        ),
        (
            moved,
            ("simplify", "0*d", &[]),
            "0*substitute(x^(-1), x = 1 + x)".to_owned(),
        ),
        (
            moved,
            ("simplify", "0*d + derivative(2*k, v, 0)", &[]),
            "6 + 0*substitute(x^(-1), x = 1 + x)".to_owned(),
        ),
        (
            other,
            ("f-subs", "derivative(s, v, 0)", &[t_is_1]),
            format!("function-value\t{s_kept}\tdefined({s_kept})\t-"),
        ),
        (
            fixed,
            ("fexpr", "derivative(d*x, v, 0)", &[]),
            format!("function-value\tx*{d_kept}\tdefined({d_kept})"),
        ),
        (
            at_zero,
            ("ineq", "0*d + derivative(p*x, v, 0) > 0", &[]),
            format!("{relation}; residual=5*x + 0*{p_kept} > 0"),
        ),
        (
            unselected,
            ("approx", "derivative(w*t, v, 0)", &[WIDE, NO_FACTS, t_is_1]),
            "real-ball\t[7, 7]".to_owned(),
        ),
    ] {
        let session = &mut Session::new();
        for (name, value) in names {
            bind(session, name, "simplify", value);
        }
        let found = fields_in(session, texts);
        assert!(found.starts_with(&expected), "{texts:?}: {found}");
    }
    let session = &mut Session::new();
    bind(session, "s", "simplify", s_kept);
    let input = "piecewise(defined(derivative(s, v, 0)), 10, 20)";
    let operands = &[WIDE, NO_FACTS, t_is_1, ("binding", "u = 0")];
    let request = request(session, ("approx", input, operands));
    let found = run(session, &request);
    assert!(found.contains("Undecided"), "{found}");
}

// The same where the call itself cancels, or the pole is a number: no symbol that a
// `substitute` in a value binds is left without it, and no pole gets lost. A symbol of
// the text with the name and more `_` stays apart.
#[test]
fn a_call_that_cancels_leaves_no_symbol_that_a_value_binds() {
    let session = &mut Session::new();
    let kept = "substitute((-1 + t)^(-1), t = 3)";
    let other = "substitute((-1 + x)^(-1), x = 2)";
    let ratio = "substitute(0*(-1 + y)^(-1), y = -1/2)";
    for (name, value) in [
        ("a", kept),
        ("c", "substitute(1/(x - y), x = 2)"),
        ("k", "3"),
        ("l", "substitute(1/log(x), x = 0)"),
        ("n", "substitute(substitute(1/(x*y), x = y + 1), y = x - 2)"),
        ("p", "1/(x - 1)"),
        ("q", "x"),
        ("r", "substitute(x/(y - 1), y = 1/(x - 2))"),
        ("z", "substitute(1/x, x = 0)"),
    ] {
        bind(session, name, "simplify", value);
    }
    let t_is_1 = ("binding", "t = 1");
    let point = &[("binding", "x = 0"), ("binding", "y = 1")];
    for (texts, expected) in [
        (
            ("fexpr", "0*a + derivative(k, v, 0)", &[][..]),
            format!("function-value\t3\tdefined({kept})\t-"),
        ),
        (
            ("fexpr", "0*derivative(a, v, 0)", &[]),
            format!("function-value\t0\tdefined({kept})\t-"),
        ),
        (
            ("f-subs", "0*derivative(a, v, 0)", &[t_is_1]),
            format!("function-value\t0\tdefined({kept})\t-"),
        ),
        (
            ("f-subs", "0*derivative(r, x, 0) + 0*c", point),
            format!("function-value\t0\tand(defined({other}), defined({ratio}))\t-"),
        ),
        (
            ("simplify", "0*n + derivative(k, v, 0)", &[]),
            "3 + 0*substitute(substitute(x^(-1)*y^(-1), x = 1 + y), y = -2 + x)".to_owned(),
        ),
        (
            ("simplify", "substitute(p*p__, p__ = 2)", &[]),
            "substitute(p__*(-1 + x)^(-1), p__ = 2)".to_owned(),
        ),
        (
            ("simplify", "derivative(k*q, q, 1)", &[]),
            "substitute(derivative(3*q, q, 1), q = x)".to_owned(),
        ),
    ] {
        assert_eq!(fields_in(session, texts), expected, "{texts:?}");
    }
    // The bound value is 0, so these have no value anywhere, which the answer says.
    for (name, kept) in [
        ("l", "substitute(log(x)^(-1), x = 0)"),
        ("z", "substitute(x^(-1), x = 0)"),
    ] {
        let input = format!("0*{name} + derivative(k, v, 0)");
        let found = fields_in(session, ("simplify", &input, &[]));
        assert_eq!(found, format!("3 + 0*{kept}"));
        let found = fields_in(session, ("fexpr", &input, &[]));
        assert_eq!(found, format!("function-value\t3\tdefined({kept})\t-"));
    }
    let input = "piecewise(defined(0*derivative(a, v, 0)), 10, 20)";
    let request = request(session, ("approx", input, &[WIDE, NO_FACTS, t_is_1]));
    let found = run(session, &request);
    assert!(found.contains("Undecided"), "{found}");
}

// A `defined` around a call says whether the text with the values written out has a value
// at the point: a pole of a name counts where the name stands, in the branch that the
// point selects and in no other. So a condition that is false makes the `defined` false
// where the text has no value, and nothing fails for it.
#[test]
fn a_defined_around_a_call_is_false_where_a_condition_is() {
    let session = &mut Session::new();
    store(session, "g", ("fexpr", "x + 0/x", &[]));
    bind(session, "k", "simplify", "3");
    bind(session, "p", "simplify", "1/(x - 1)");
    bind(session, "w", "simplify", "piecewise(x > 2, 1/(x - 1), 7)");
    bind(
        session,
        "u",
        "simplify",
        "piecewise(defined(1/(x - 1)), 1/(x - 1), 1)",
    );
    store(session, "s", ("fexpr", "x + 0/(x - 1)", &[]));
    let three = "piecewise(defined(piecewise(defined(derivative(p - p, v, 0)), p, 1)), p, 1)";
    let whole = "piecewise(defined(derivative(w, v, 0)), 1, 2)";
    store(session, "q", ("fexpr", whole, &[]));
    for (operand, point, expected) in [
        ("derivative(w, v, 0)", "x = 1", "[1, 1]"),
        ("derivative(w, v, 0)", "x = 0", "[1, 1]"),
        ("derivative(p, v, 0)", "x = 1", "[2, 2]"),
        ("p*derivative(k, v, 0)", "x = 1", "[2, 2]"),
        ("derivative(p - p, v, 0)", "x = 1", "[2, 2]"),
        ("derivative(p, v, 0)", "x = 3", "[1, 1]"),
        (
            "piecewise(x > 1, derivative(w, v, 0), 3)",
            "x = 1",
            "[1, 1]",
        ),
        (whole, "x = 1", "[1, 1]"),
        (whole, "x = 3", "[1, 1]"),
        ("q", "x = 1", "[1, 1]"),
        ("q", "x = 3", "[1, 1]"),
        // A `defined` in the text is false at 1, or that of `u`.
        ("derivative(u, v, 0)", "x = 1", "[1, 1]"),
        (
            "derivative(piecewise(defined(s), p, 1), v, 0)",
            "x = 1",
            "[1, 1]",
        ),
        (
            "derivative(piecewise(defined(0*p), p, 1), v, 0)",
            "x = 1",
            "[1, 1]",
        ),
        (
            "piecewise(defined(derivative(p - p, v, 0)), p, 1)",
            "x = 1",
            "[1, 1]",
        ),
        (
            "piecewise(defined(derivative(s, v, 0)), p, 1)",
            "x = 1",
            "[1, 1]",
        ),
        // `approx` has no rule for a `substitute`.
        (
            "substitute(v, v = piecewise(defined(derivative(p - p, v, 0)), p, 1))",
            "x = 1",
            "Undecided",
        ),
        (
            "piecewise(x > 1, 1, piecewise(defined(derivative(p - p, v, 0)), p, 1))",
            "x = 1",
            "[1, 1]",
        ),
        // An order has to be a number, so a `defined` in it is an error at any point.
        (
            "derivative(k, v, piecewise(defined(derivative(p - p, v, 0)), 0, 1))",
            "x = 3",
            "OutsideDomain",
        ),
        // The inner `piecewise` is 1 at 1, so the next one selects `p` there.
        (three, "x = 1", "[2, 2]"),
        (three, "x = 3", "[1, 1]"),
        (
            "piecewise(defined(derivative(p - p, v, 0)), p, 1)",
            "x = 3",
            "[1, 1]",
        ),
        // It is the same without a call.
        ("piecewise(defined(s), p, 1)", "x = 1", "[1, 1]"),
        ("g", "x = 0", "[2, 2]"),
        ("g*derivative(k, v, 0)", "x = 0", "[2, 2]"),
        ("g/x*derivative(k, v, 0)", "x = 0", "[2, 2]"),
    ] {
        let input = format!("piecewise(defined({operand}), 1, 2)");
        let operands = &[WIDE, NO_FACTS, ("binding", point)];
        let request = request(session, ("approx", &input, operands));
        let found = run(session, &request);
        assert!(found.contains(expected), "{operand} at {point}: {found}");
    }
    let input = format!("piecewise(x > 1, {whole}, 3)");
    let found = approximation(session, &input, &[("binding", "x = 1")]);
    assert!(found.contains("[3, 3]"), "{found}");
}

// A pole of a value in a branch that the point does not select is no error, but a divisor
// that is 0 at the point is one when `f-subs` puts the point in, as in a written text.
#[test]
fn a_pole_of_a_call_can_fail_in_a_branch_that_is_not_selected() {
    let session = &mut Session::new();
    for (name, value) in [
        ("b", "piecewise(x > 2, substitute(1/x, x = 0), 7)"),
        ("c", "derivative(1/(x - 1/(x - 1)), t, 1)"),
        ("k", "3"),
    ] {
        bind(session, name, "simplify", value);
    }
    let one = &[("binding", "x = 1")];
    let written = "0*piecewise(x > 2, substitute(1/x, x = 0), 7) + derivative(3, v, 0)";
    let found = approximation(session, written, one);
    assert!(found.contains("[3, 3]"), "{found}");
    let found = approximation(session, "0*b + derivative(k, v, 0)", one);
    assert!(found.contains("[3, 3]"), "{found}");
    let point = &[("binding", "t = 1"), one[0]];
    for input in [
        "piecewise(t > 1, 0*derivative(c, v, 0), 3)",
        "piecewise(t > 1, 0/(x - 1/(x - 1)), 3)",
    ] {
        let found = refused(session, ("f-subs", input, point));
        assert_fault(&found, FaultKind::OutsideDomain, &[("f-subs", 0)]);
    }
}

// In a function expression the condition of a stored function value is a part of its term
// in the first operand of a call. So it counts as a whole at each place of the name, in
// the branch where the name is written and in no other, as in the written text.
#[test]
fn a_form_has_the_conditions_of_its_names_as_a_whole() {
    let mut session = Session::new();
    let hole = "(x + 0/(x + 1))";
    store(&mut session, "k", ("fexpr", hole, &[]));
    store(
        &mut session,
        "h",
        ("rat-diff", "((x^2 - 1)/(x + 1))^2/2", &[]),
    );
    bind(&mut session, "p", "simplify", hole);
    bind(&mut session, "l", "simplify", "log(x)");
    bind(&mut session, "j", "simplify", "-1");
    for (operand, name, text, point, value) in [
        ("piecewise(x > 0, U, 1)", "k", hole, "x = -1", "[1, 1]"),
        ("piecewise(defined(U), 1, 2)", "k", hole, "x = -1", "[2, 2]"),
        ("piecewise(x > 0, U, 1)", "h", hole, "x = -1", "[1, 1]"),
        ("piecewise(x > 0, U, 1)", "l", "log(x)", "x = 0", "[1, 1]"),
    ] {
        let point = &[("binding", point)];
        let call = |text: &str| format!("derivative({}, y, 0)", operand.replace('U', text));
        for input in [operand.replace('U', name), call(text), call(name)] {
            let found = approximation(&mut session, &input, point);
            assert!(found.contains(value), "{input}: {found}");
        }
    }
    let term = "derivative(piecewise(x > 0, y*(x + 0*(1 + x)^(-1)), y), y, 1)";
    for (operation, input, scope, line) in [
        (
            "fexpr",
            "derivative(piecewise(x > 0, k*y, y), y, 1)",
            &[][..],
            [term, &format!("defined({term})"), "-"],
        ),
        // With the order 0 the operand stands for itself, and the condition beside it.
        (
            "fexpr",
            "derivative(piecewise(j > 0, k, 1), y, 0)",
            &[],
            [
                "piecewise(-1 > 0, x, 1)",
                "or(not(-1 > 0), and(1 + x != 0, -1 > 0))",
                "-",
            ],
        ),
        (
            "f-refine",
            "derivative(piecewise(x > 0, h, 1), y, 0)",
            &[("scope", "x: negative")],
            ["1", "true", "x: negative"],
        ),
    ] {
        let found = fields_in(&mut session, (operation, input, scope));
        assert_eq!(found, format!("function-value\t{}", line.join("\t")));
    }

    for operand in [
        "piecewise(x > 0, U, 1)",
        "piecewise(defined(U), 1, 2)",
        "piecewise(x > 0, U*y, y)",
        "piecewise(j > 0, U, 1)",
    ] {
        for order in ["0", "1", "2"] {
            let input = format!("derivative({operand}, y, {order})");
            for (name, text) in [("p", hole), ("l", "log(x)")] {
                let named = fields_in(&mut session, ("simplify", &input.replace('U', name), &[]));
                let written = input.replace('U', text).replace("j >", "-1 >");
                assert_eq!(
                    named,
                    fields_outside(("simplify", &written, &[])),
                    "{input}"
                );
            }
        }
    }
}

// In a `derivative` and a `substitute`, and beside them, an operand takes the values that
// it takes in every other expression, and an error only comes to a value that is built.
#[test]
fn a_call_takes_the_values_that_its_operand_takes() {
    let mut session = with_values();
    store_ball(&mut session, "ball", &["1", "2"]);
    store(&mut session, "g", ("fexpr", "x + 0/(x - 1)", &[]));
    let message = no_expression(&mut session);
    let at_2 = [WIDE, NO_FACTS, ("binding", "x = 2")];
    let operands_of = |operation: &str| match operation {
        "approx" => &at_2[..],
        _ => &[],
    };
    let every = &["simplify", "fexpr", "approx", "ineq"][..];
    for (name, value, taken) in [
        ("f", "(x + 1 + 0/(x - 1))", every),
        // The condition of a function value stands beside its term here.
        ("g", "x", &["fexpr", "approx"]),
        ("a", ROOT, every),
        ("r", "", &[]),
        ("ball", "ball_n", &["approx"]),
    ] {
        for (input, operations) in [
            ("derivative(N, t, 0)", &every[..3]),
            ("derivative(two*t, t, 1)*N", &every[..3]),
            ("derivative(two, t, 0) + 0*N", &every[..3]),
            ("substitute(two*t, t = N)", &every[..3]),
            // The same holds in a condition.
            ("derivative(two, t, 0) + N > 0", &every[3..]),
        ] {
            let named = input.replace('N', name);
            for operation in operations {
                let operands = operands_of(operation);
                let texts = (*operation, named.as_str(), operands);
                if taken.contains(operation) {
                    let mut written = input.replace('N', value).replace("two", "2");
                    if name == "g" {
                        written += " + 0/(x - 1)";
                    }
                    let ball = &[operands, &[("binding", "ball_n = [1, 2]")]].concat();
                    let operands = if name == "ball" { ball } else { operands };
                    let expected = (*operation, written.as_str(), operands);
                    let expected = outcome_of(&mut Session::new(), expected);
                    assert!(expected.is_ok(), "{operation} {written}: {expected:?}");
                    assert_eq!(outcome_of(&mut session, texts), expected, "{texts:?}");
                } else {
                    let found = refused(&mut session, texts);
                    assert_fault(&found, FaultKind::Unsupported, &[(operation, 0)]);
                    assert_eq!(found.message(), message);
                }
            }
        }
        // In a branch that is not selected no value is built.
        let input = format!("derivative(two, t, 0) + piecewise(true, 1, {name})");
        for (operation, expected) in [
            ("simplify", "3"),
            ("fexpr", "function-value\t3\ttrue\t-"),
            ("approx", "real-ball\t[3, 3]"),
        ] {
            let found = fields_in(&mut session, (operation, &input, operands_of(operation)));
            assert!(found.starts_with(expected), "{operation} {input}: {found}");
        }
        // It is no name where a `substitute` replaces it.
        let input = format!("substitute({name}*t, {name} = 3) + two");
        let line = fields_in(&mut session, ("simplify", &input, &[]));
        assert_eq!(line, format!("2 + substitute({name}*t, {name} = 3)"));
    }
}

// A pole of a stored value counts where the name stands, as in the text written
// out: in a branch only where it is selected, and beside a `piecewise` also where
// a branch or the condition holds it too.
#[test]
fn a_pole_of_a_name_counts_where_the_name_stands() {
    let session = &mut Session::new();
    let branch = "piecewise(x > 2, 1/(x - 1), 7)";
    bind(session, "w", "simplify", branch);
    for operand in ["w", branch] {
        let input = format!("piecewise(defined(0*{operand}), 10, 20)");
        let found = approximation(session, &input, &[("binding", "x = 1")]);
        assert!(found.contains("[10, 10]"), "{input}: {found}");
    }
    let at_2 = &[("binding", "x = 2")][..];
    let at_3 = &[("binding", "x = 3"), ("binding", "y = 1")][..];
    for (operation, value, input, point) in [
        (
            "simplify",
            "(x + 0/(x - 2))",
            "piecewise(defined(0*U), 10, 20) + U",
            at_2,
        ),
        (
            "fexpr",
            "(x + 0/(x - 1))",
            "0/(x - 3) + piecewise(y > 1, 0/(U - 3), 7)",
            at_3,
        ),
    ] {
        let session = &mut Session::new();
        bind(session, "w", operation, value);
        for operand in ["w", value] {
            let input = input.replace('U', operand);
            let operands = [&[WIDE, NO_FACTS], point].concat();
            let found = refused(session, ("approx", &input, &operands));
            assert_fault(&found, FaultKind::OutsideDomain, &[("approx", 0)]);
        }
    }
    // The symbol that a `substitute` replaces is not the one outside: 10 is the
    // value, but `approx` leaves a `substitute` undecided.
    let session = &mut Session::new();
    let kept = "substitute(1/(x - 1), x = 3)";
    bind(session, "g", "fexpr", kept);
    bind(session, "h", "simplify", kept);
    for operand in ["g", kept, "derivative(h, v, 0)"] {
        let input = format!("piecewise(defined(0*piecewise(defined({operand}), 1, 2)), 10, 20)");
        let operands = [WIDE, NO_FACTS, ("binding", "x = 1")];
        let request = request(session, ("approx", &input, &operands));
        let found = run(session, &request);
        assert!(found.ends_with("\tUndecided"), "{input}: {found}");
    }
}

// A name of a function value can fail where the text written out has a value: a
// function or a quotient around the name takes the term, a number here.
#[test]
fn a_name_can_fail_where_the_written_text_has_a_value() {
    let session = &mut Session::new();
    bind(session, "n", "fexpr", "5 + 0/(x - 1)");
    bind(
        session,
        "o",
        "fexpr",
        "piecewise(x > 0, 0*log(y - 1), 0*asin(y))",
    );
    let point = [("binding", "x = 3"), ("binding", "y = 0")];
    for (name, value, input, kind, expected) in [
        (
            "n",
            "(5 + 0/(x - 1))",
            "piecewise(defined(asin(U)), 10, 20)",
            FaultKind::OutsideDomain,
            "[20, 20]",
        ),
        (
            "o",
            "piecewise(x > 0, 0*log(y - 1), 0*asin(y))",
            "piecewise(defined(1/U), 10, 20)",
            FaultKind::DivisionByZero,
            "[20, 20]",
        ),
    ] {
        let named = input.replace('U', name);
        let operands = [&[WIDE, NO_FACTS], &point[..]].concat();
        let found = refused(session, ("approx", &named, &operands));
        assert_fault(&found, kind, &[("approx", 0)]);
        let written = input.replace('U', value);
        let found = approximation(session, &written, &point);
        assert!(found.contains(expected), "{written}: {found}");
    }
}

// The condition of a stored value that is an operand of a call is not looked up
// again: its symbols stay, also where the session binds their names.
#[test]
fn a_call_leaves_the_conditions_of_its_operands() {
    let mut session = Session::new();
    // 2, where `k` is not 0.
    store(&mut session, "order", ("fexpr", "2 + 0*log(k)", &[]));
    bind(&mut session, "k", "simplify", "x - 7");
    for input in ["derivative(t*x^2, x, order)", "substitute(t*y, y = order)"] {
        let line = fields_in(&mut session, ("fexpr", input, &[]));
        let condition = line.split('\t').nth(2).unwrap();
        assert!(condition.contains("k != 0"), "{input}: {line}");
        assert!(!condition.contains("-7 + x != 0"), "{input}: {line}");
    }
}

// It is the same beside a value in the first operand. The order stands with its condition
// in the `substitute` that gives `x_` its value.
#[test]
fn a_form_leaves_the_conditions_of_its_other_operands() {
    let mut session = Session::new();
    // 2, where `k` is not 0.
    store(&mut session, "order", ("fexpr", "2 + 0*log(k)", &[]));
    bind(&mut session, "k", "simplify", "x - 7");
    let taken = "substitute(derivative(x_^2*(-7 + x), x_, 2) + 0*k^(-1), x_ = x)";
    let bound = "substitute(y*(-7 + x), y = 2)";
    for (input, term, condition) in [
        (
            "derivative(k*x^2, x, order)",
            taken,
            format!("defined({taken})"),
        ),
        (
            "substitute(k*y, y = order)",
            bound,
            format!("and(k != 0, defined({bound}))"),
        ),
    ] {
        let line = fields_in(&mut session, ("fexpr", input, &[]));
        assert_eq!(line, format!("function-value\t{term}\t{condition}\t-"));
    }
}

// `defined(k)` is false where the condition stored with `k` does not hold, and it
// is no error where that condition itself has no value. A name outside the
// `defined` and one in a branch that is not selected change nothing.
#[test]
fn defined_looks_at_the_condition_of_a_stored_value() {
    let mut session = with_values();
    let hole = "x + 1 + 0/(x - 1)";
    store(&mut session, "k", ("fexpr", hole, &[]));
    store(&mut session, "q", ("fexpr", "log(1/x)", &[]));
    let mut at_point = |input: &str, point: &str| {
        let point = format!("x = {point}");
        let texts: RequestTexts = ("approx", input, &[BITS, NO_FACTS, ("binding", &point)]);
        fields_in(&mut session, texts)
    };
    let is = |condition: &str| format!("piecewise({condition}, 1, 2)");
    for (name, written, point, holds) in [
        ("k", hole, "1", false),
        ("k", hole, "2", true),
        ("q", "log(1/x)", "0", false),
        ("q", "log(1/x)", "1", true),
        ("0*f", "0*((x^2 - 1)/(x - 1))", "1", false),
        ("0*f", "0*((x^2 - 1)/(x - 1))", "2", true),
        (
            "piecewise(x > 0, k, 1)",
            "piecewise(x > 0, x + 1 + 0/(x - 1), 1)",
            "1",
            false,
        ),
        (
            "piecewise(x > 0, k, 1)",
            "piecewise(x > 0, x + 1 + 0/(x - 1), 1)",
            "2",
            true,
        ),
        (
            "piecewise(x > 0, k, 1)",
            "piecewise(x > 0, x + 1 + 0/(x - 1), 1)",
            "-1",
            true,
        ),
    ] {
        for (condition, holds) in [("defined(U)", holds), ("not(defined(U))", !holds)] {
            let found = at_point(&is(&condition.replace('U', name)), point);
            let value = if holds { "[1, 1]" } else { "[2, 2]" };
            assert!(
                found.contains(value),
                "{condition} of {name} at {point}: {found}"
            );
            let expected = at_point(&is(&condition.replace('U', written)), point);
            assert_eq!(found, expected, "{condition} of {name} at {point}");
        }
    }
    let mut term = |input: &str| {
        let line = fields_in(&mut session, ("fexpr", input, &[]));
        line.split('\t').nth(1).unwrap().to_owned()
    };
    let alone = term(&is("defined(log(y))"));
    assert!(alone.contains("defined("), "{alone}");
    assert_eq!(term(&is("defined(piecewise(true, log(y), k))")), alone);
    let after = term(&format!("k*y*0 + {}", is("defined(log(y))")));
    assert_eq!(after, alone);
    // A call with a name in its first operand has the condition of the name in its term,
    // which the `defined` around it looks at.
    let call = is("defined(derivative(0*f, x, 1))");
    let found = fields_in(&mut session, ("fexpr", &call, &[]));
    let kept = "derivative(0*(-1 + x)^(-1), x_, 1)";
    let term = is(&format!("defined({kept})"));
    let condition = format!("or(defined({kept}), not(defined({kept})))");
    assert_eq!(found, format!("function-value\t{term}\t{condition}\t-"));

    // A stored function value is the only operand whose condition counts beside its
    // term: a function that is written there or in the term of a name, and a call of
    // `derivative` or `substitute`, have theirs in the term that `defined` looks at.
    let cancels = "piecewise(x > 2, 0, 0)*piecewise(x > 2, 1, log(x))";
    for (name, texts) in [
        ("one", ("fexpr", "1", &[][..])),
        ("o", ("fexpr", "0*log(y)", &[])),
        ("n", ("fexpr", "0*log(t)", &[])),
        ("l", ("simplify", "log(x)", &[])),
        ("whole", ("simplify", cancels, &[])),
        ("c", ("fexpr", "x + 0/(x + 1)", &[])),
        ("s", ("fexpr", "log(x + 1)", &[])),
    ] {
        store(&mut session, name, texts);
    }
    let result = |session: &mut Session, input: &str, points: &[&str]| {
        let mut operands = vec![BITS, NO_FACTS];
        operands.extend(points.iter().map(|point| ("binding", *point)));
        let request = request(session, ("approx", input, &operands));
        let outcome = session.execute(&request, &mut fresh());
        match outcome.result() {
            // Without the versions, also for `Undecided`, which is no answer.
            Ok(_) => String::from(line(&outcome).splitn(5, '\t').last().unwrap()),
            Err(error) => format!("{:?}", error.kind()),
        }
    };
    let empty = &mut Session::new();
    // The answer is that of the written text, or not for the condition alone.
    for (named, written, points, is_same) in [
        ("0*log(x) + one", "0*log(x) + 1", &["x = 0"][..], true),
        (
            "0*log(x) + o",
            "0*log(x) + 0*log(y)",
            &["x = 0", "y = 1"],
            true,
        ),
        (
            "0*log(x) + o",
            "0*log(x) + 0*log(y)",
            &["x = 1", "y = 0"],
            false,
        ),
        (
            "0*log(x) + two*derivative(t, t, 0)",
            "0*log(x) + 2*derivative(t, t, 0)",
            &["x = 0", "t = 1"],
            true,
        ),
        (
            "0*log(x) + derivative(two, t, 0)",
            "0*log(x) + derivative(2, t, 0)",
            &["x = 0"],
            true,
        ),
        (
            "0*log(x) + derivative(o*t, t, 0)",
            "0*log(x) + derivative(0*log(y)*t, t, 0)",
            &["x = 0", "y = 1", "t = 1"],
            true,
        ),
        (
            "0*log(x) + derivative(o*t, t, 0)",
            "0*log(x) + derivative(0*log(y)*t, t, 0)",
            &["x = 0", "y = 0", "t = 1"],
            false,
        ),
        (
            "0*log(x) + substitute(t, t = o)",
            "0*log(x) + substitute(t, t = 0*log(y))",
            &["x = 0", "y = 0"],
            false,
        ),
        (
            "piecewise(defined(o), 1, 2) + 0*log(x)",
            "piecewise(defined(0*log(y)), 1, 2) + 0*log(x)",
            &["x = 0", "y = 1"],
            true,
        ),
        // The inner `defined` is false there, and its `piecewise` has a value.
        (
            "piecewise(defined(o), log(x), 2)",
            "piecewise(false, log(x), 2)",
            &["x = 0", "y = 0"],
            true,
        ),
        (
            "piecewise(or(true, o > 0), 0*log(x), 1)",
            "piecewise(or(true, 0*log(y) > 0), 0*log(x), 1)",
            &["x = 0", "y = 0"],
            true,
        ),
        (
            "piecewise(or(x > 0, o > -1), 0*log(x), 1)",
            "piecewise(or(x > 0, 0*log(y) > -1), 0*log(x), 1)",
            &["x = 0", "y = 0"],
            false,
        ),
        (
            "piecewise(x > 0, n, 0*log(y))",
            "piecewise(x > 0, 0*log(t), 0*log(y))",
            &["x = -1", "y = 0", "t = 0"],
            true,
        ),
        (
            "piecewise(x > 0, n, 0*log(y))",
            "piecewise(x > 0, 0*log(t), 0*log(y))",
            &["x = 1", "y = 1", "t = 0"],
            false,
        ),
        // A `piecewise` that is written there and cancels needs no value for its
        // condition, but the one of a stored value in a branch needs it.
        (
            "0*piecewise(log(x) > 0, 1, 2) + one",
            "0*piecewise(log(x) > 0, 1, 2) + 1",
            &["x = 0"],
            true,
        ),
        (
            "0*piecewise(log(x) > 0, 1, 2) + o",
            "0*piecewise(log(x) > 0, 1, 2) + 0*log(y)",
            &["x = 0", "y = 1"],
            true,
        ),
        (
            "0*piecewise(log(x) > 0, 1, 2) + o",
            "0*piecewise(log(x) > 0, 1, 2) + 0*log(y)",
            &["x = 0", "y = 0"],
            false,
        ),
        (
            "piecewise(defined(o), 1, 2) + 0*piecewise(log(x) > 0, 1, 2)",
            "1 + 0*piecewise(log(x) > 0, 1, 2)",
            &["x = 0", "y = 1"],
            true,
        ),
        (
            "0*piecewise(log(x) > 0, 1, 2) + two*derivative(t, t, 0)",
            "0*piecewise(log(x) > 0, 1, 2) + 2*t",
            &["x = 0", "t = 1"],
            true,
        ),
        (
            "0*piecewise(log(x) > 0, 1, 2) + derivative(two, t, 0)",
            "0*piecewise(log(x) > 0, 1, 2) + 2",
            &["x = 0"],
            true,
        ),
        (
            "derivative(0*piecewise(log(x) > 0, 1, 2) + one, t, 0)",
            "derivative(0*piecewise(log(x) > 0, 1, 2) + 1, t, 0)",
            &["x = 0"],
            true,
        ),
        (
            "0*piecewise(log(x) > 0, o, 2)",
            "0*piecewise(log(x) > 0, 0*log(y), 2)",
            &["x = 0", "y = 1"],
            false,
        ),
        // The value of a name may cancel a function that is written there, and a function
        // in a value cancels in the call as one that is written there.
        (
            "derivative(zero*log(x), t, 0)",
            "derivative(0*log(x), t, 0)",
            &["x = 0"],
            true,
        ),
        (
            "derivative(0*l, t, 0)",
            "derivative(0*log(x), t, 0)",
            &["x = 0"],
            true,
        ),
        (
            &format!("derivative({}, t, 0)", cancels.replace("(x)", "(m)")),
            &format!("derivative({cancels}, t, 0)"),
            &["x = 0"],
            true,
        ),
        (
            "derivative(whole, t, 0)",
            &format!("derivative({cancels}, t, 0)"),
            &["x = 0"],
            true,
        ),
    ] {
        let found = result(&mut session, &is(&format!("defined({named})")), points);
        let expected = result(empty, &is(&format!("defined({written})")), points);
        if is_same {
            assert_eq!(found, expected, "{named} at {points:?}");
        } else {
            assert!(found.contains("[2, 2]"), "{named} at {points:?}: {found}");
            assert_ne!(found, expected, "{named} at {points:?}");
        }
    }
    // `approx` has no rule for a `substitute`, with the condition of its operand or not.
    for operand in ["o", "0/y"] {
        let input = is(&format!(
            "defined(0*log(x) + substitute({operand}, t = 0*log(x)))"
        ));
        let found = result(&mut session, &input, &["x = 0", "y = 0"]);
        assert_eq!(found, "Undecided", "{input}");
    }
    for (named, written) in [
        ("0*log(x) + derivative(two, t, 1)", "derivative(2, t, 1)"),
        (
            "0*log(x) + two*derivative(t, t, 1)",
            "2*derivative(t, t, 1)",
        ),
        (
            "one + derivative(log(x)*t, t, 1)",
            "1 + derivative(log(x)*t, t, 1)",
        ),
        (
            "one + substitute(log(x)*t, t = 2)",
            "1 + substitute(log(x)*t, t = 2)",
        ),
        (
            "m + piecewise(log(y) > 0, 1, 2)",
            "x + piecewise(log(y) > 0, 1, 2)",
        ),
        ("one + piecewise(x > 0, 1, 2)", "1 + piecewise(x > 0, 1, 2)"),
    ] {
        let texts = [named, written].map(|text| is(&format!("defined({text})")));
        let found = fields_in(&mut session, ("fexpr", &texts[0], &[]));
        assert_eq!(found, fields_outside(("fexpr", &texts[1], &[])), "{named}");
    }
    // What makes a `defined` false brings no condition where that cancels.
    for (input, expected) in [
        ("0*piecewise(defined(o), 1, 2) + 5", "[5, 5]"),
        ("piecewise(defined(o), 1, 2)^0", "[1, 1]"),
        (
            "piecewise(defined(0*piecewise(defined(o), 1, 2)), 3, 4)",
            "[3, 3]",
        ),
    ] {
        let found = result(&mut session, input, &["y = 0"]);
        assert!(found.contains(expected), "{input}: {found}");
    }
    // The polynomial of a root needs its whole condition also there.
    let root = is("defined(one + root(t^2 - 2 + 0*log(x), 1))");
    let found = refused(&mut session, ("fexpr", &root, &[]));
    assert_eq!(found.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
    // A condition is not lost where the name is written a second time, in a branch.
    for name in ["c", "s"] {
        for (input, expected) in [
            (
                "derivative(U + piecewise(x > 0, U, 1), y, 0)",
                "Fault(OutsideDomain)",
            ),
            (
                "derivative(0*U + piecewise(x > 0, U, 1), y, 0)",
                "Fault(OutsideDomain)",
            ),
            (
                "piecewise(defined(U + piecewise(x > 0, U, 1)), 1, 2)",
                "[2, 2]",
            ),
        ] {
            let found = result(&mut session, &input.replace('U', name), &["x = -1"]);
            assert!(found.contains(expected), "{input} of {name}: {found}");
        }
    }
}

// The condition of a branch that the point does not select says nothing about a
// `defined` around the `piecewise`, also where it has no value itself: neither that of
// a name in the branch, nor that of a value that was stored with both branches.
#[test]
fn a_defined_asks_only_the_condition_of_the_branch_that_is_taken() {
    let mut session = Session::new();
    for (name, texts) in [
        ("q", ("fexpr", "log(1/(x - 1))", &[][..])),
        ("r", ("fexpr", "log(x - 5)", &[])),
        ("s", ("fexpr", "piecewise(x > 3, q, r)", &[])),
        (
            "u",
            ("fexpr", "piecewise(x > 3, q, piecewise(x < 0, q, r))", &[]),
        ),
        ("g", ("fexpr", "x + 0/(x - 1)", &[])),
        ("w", ("fexpr", "substitute(1/(v - 1), v = 1)", &[])),
        ("p", ("simplify", "1/(1 - y)", &[])),
    ] {
        store(&mut session, name, texts);
    }
    for (operand, point, expected) in [
        ("piecewise(x > 3, q, r)", "1", "[1, 1]"),
        ("piecewise(not(x > 3), r, q)", "1", "[1, 1]"),
        ("piecewise(x > 3, r, q)", "1", "[2, 2]"),
        ("piecewise(x > 3, r, q)", "5", "[2, 2]"),
        ("piecewise(x > 3, r, q)", "2", "[1, 1]"),
        ("piecewise(x > 3, q, piecewise(x < 0, q, r))", "1", "[1, 1]"),
        ("piecewise(x > 3, q, piecewise(x > 0, q, r))", "1", "[2, 2]"),
        ("piecewise(or(x > 3, x < 0), q, r) + r", "1", "[1, 1]"),
        ("piecewise(and(x > 0, x < 3), q, r)", "1", "[2, 2]"),
        ("piecewise(and(x > 3, x < 5), q, r)", "1", "[1, 1]"),
        ("s", "1", "[1, 1]"),
        ("s", "3", "[1, 1]"),
        ("s", "5", "[1, 1]"),
        ("s + s^2", "1", "[1, 1]"),
        ("s + g", "1", "[2, 2]"),
        ("u", "1", "[1, 1]"),
        ("piecewise(defined(s), r, q)", "1", "[1, 1]"),
        ("piecewise(defined(s), q, r)", "1", "[2, 2]"),
        // So does a `piecewise` that a product with 0 cancels.
        ("0*piecewise(x > 3, q, r) + r", "1", "[1, 1]"),
        // The condition of the `piecewise` still needs a value.
        ("piecewise(1/(x - 1) > 0, q, r)", "1", "[2, 2]"),
        ("piecewise(q > 0, g, r)", "1", "[2, 2]"),
    ] {
        let input = format!("piecewise(defined({operand}), 1, 2)");
        let point = format!("x = {point}");
        let found = approximation(&mut session, &input, &[("binding", &point)]);
        assert!(found.contains(expected), "{operand} at {point}: {found}");
    }
    // `approx` leaves a `substitute` undecided, as in the text written out.
    let input = "piecewise(defined(piecewise(defined(w), piecewise(p > 1, y, w), x)), 1, 2)";
    let at_1 = [("binding", "x = 1"), ("binding", "y = 1")];
    let operands = [&[WIDE, NO_FACTS], &at_1[..]].concat();
    let request = request(&session, ("approx", input, &operands));
    let found = run(&mut session, &request);
    assert!(found.ends_with("\tUndecided"), "{found}");
    // `f-subs` agrees with `approx`.
    for operand in ["s", "piecewise(x > 3, q, r)"] {
        let input = format!("piecewise(defined({operand}), 1, 2)");
        let line = fields_in(&mut session, ("f-subs", &input, &at_1[..1]));
        let expected = "function-value\tpiecewise(and(defined(0), defined(log(-4))), 1, 2)\t";
        assert!(line.starts_with(expected), "{operand}: {line}");
    }
}

// `defined` around a name in an `or` or an `and` gives what it gives around the text,
// also beside a part without a value.
#[test]
fn an_or_comes_to_a_defined_around_a_name_as_around_the_text() {
    let mut session = Session::new();
    let values = [
        ('G', "g", "x + 0/(x - 1)"),
        ('N', "n", "5 + 0/(x - 1)"),
        ('S', "s", "piecewise(x > 2, 1/(x - 1), 7)"),
    ];
    for (_, name, text) in values {
        store(&mut session, name, ("fexpr", text, &[]));
    }
    let named = |input: &str| {
        let replace = |input: String, (place, name, _)| input.replace(place, name);
        values.into_iter().fold(String::from(input), replace)
    };
    let written = |input: &str| {
        let replace = |input: String, (place, _, text)| input.replace(place, &format!("({text})"));
        values.into_iter().fold(String::from(input), replace)
    };
    for (condition, point, expected) in [
        ("or(defined(G), not(1/(x - 3) > 1))", "3", "[1, 1]"),
        ("or(defined(G + S), not(1/(x - 3) > 1))", "3", "[1, 1]"),
        ("or(defined(S), not(1/(x - 1) > 1))", "1", "[1, 1]"),
        ("and(defined(G), not(1/(x - 1) > 1))", "1", "[2, 2]"),
        ("or(not(defined(G)), not(1/(x - 1) < 0))", "1", "[1, 1]"),
    ] {
        let point = format!("x = {point}");
        for (input, expected) in [
            (format!("piecewise({condition}, 1, 2)"), expected),
            (
                format!("piecewise(defined(piecewise({condition}, x, 2)), 1, 2)"),
                "[1, 1]",
            ),
        ] {
            for input in [named(&input), written(&input)] {
                let found = approximation(&mut session, &input, &[("binding", &point)]);
                assert!(found.contains(expected), "{input} at {point}: {found}");
            }
        }
    }
    // A pole in the branch that is not taken changes nothing.
    let input = "piecewise(defined(N), 10, log(1/y))";
    let point = [("binding", "x = 3"), ("binding", "y = 0")];
    for input in [named(input), written(input)] {
        let found = approximation(&mut session, &input, &point);
        assert!(found.contains("[10, 10]"), "{input}: {found}");
    }
    // The stored condition is asked as one, and joins what is written around it.
    for (condition, expected) in [
        (
            "defined(s)",
            "and(defined(log(piecewise(or(x > 2, not(x > 2)), 1, 0))), \
             defined(piecewise(x > 2, (-1 + x)^(-1), 7)))",
        ),
        (
            "or(defined(g), not(1/(x - 3) > 1))",
            "or(not((-3 + x)^(-1) > 1), \
             and(defined(x), defined(log(piecewise(-1 + x != 0, 1, 0)))))",
        ),
    ] {
        let input = format!("piecewise({condition}, 1, 2)");
        let line = fields_in(&mut session, ("fexpr", &input, &[]));
        let expected = format!("function-value\tpiecewise({expected}, 1, 2)\t");
        assert!(line.starts_with(&expected), "{condition}: {line}");
    }
}

/// Binds `name` to the ball or the complex ball with the bounds `bounds`.
fn store_ball(session: &mut Session, name: &str, bounds: &[&str]) {
    let roles = ["real_lower", "real_upper", "imag_lower", "imag_upper"];
    let operands: Vec<_> = roles.into_iter().zip(bounds.iter().copied()).collect();
    store(session, name, ("ball", "53", &operands));
}

/// A precision of 53 bits under which an answer as wide as a stored ball counts.
const WIDE: (&str, &str) = (
    "precision",
    "bits: 53; rounding: nearest; abs: 1000; rel: 1000; guards: 0..16; iterations: 100",
);

/// The fields of `approx` of `input` with `operands` after the precision [`WIDE`]
/// and without facts.
fn approximation(session: &mut Session, input: &str, operands: &[(&str, &str)]) -> String {
    let operands = [&[WIDE, NO_FACTS], operands].concat();
    let request = request(session, ("approx", input, &operands));
    // One logarithm of a number takes nearly all the work of the default.
    let c = &mut context(Limits::new().with_max_work(100_000_000));
    after_versions(&line(&session.execute(&request, c)))
}

// The precision of `approx` can be the name of a stored one, which is the whole
// operand and no part of an expression.
#[test]
fn a_stored_precision_is_the_whole_operand() {
    let mut session = with_values();
    let operands = &[("rounding", "nearest")];
    store(&mut session, "P", ("precision", "30", operands));
    let approx = |session: &mut Session, precision: &str| {
        let operands = [("precision", precision), NO_FACTS];
        let request = request(session, ("approx", "sqrt(2)", &operands));
        let c = &mut fresh();
        (session.execute(&request, c), c.work_used())
    };
    let (expected, written) = approx(&mut session, "30");
    let (found, named) = approx(&mut session, "P");
    assert_eq!(line(&found), line(&expected));
    let (found, spaced) = approx(&mut session, " P\n");
    assert_eq!(line(&found), line(&expected));
    // The bytes of the text with one unit, those of the name with one unit, and the
    // copy of the value.
    let stored = storage_of(&session, "P");
    let copy = stored.nodes + stored.bytes;
    assert_eq!(named - 2 - 2 - copy, written - 3 - precision_work("30"));
    assert_eq!(spaced, named + 2);

    let unbound = refused(&mut session, ("session-get", "", &[("name", "n")]));
    let scope = refused(&mut session, ("fexpr", "x", &[("scope", "two")]));
    for (name, kind, message) in [
        ("n", FaultKind::UnknownSymbol, unbound.message()),
        ("d", FaultKind::Unsupported, scope.message()),
        ("two", FaultKind::Unsupported, scope.message()),
    ] {
        let found = error(approx(&mut session, name).0);
        assert_fault(&found, kind, &[("approx", 1)]);
        assert_eq!(found.message(), message);
    }
    // The value was made under a larger limit, and the text fails at the same operand.
    let guards = &[
        ("rounding", "nearest"),
        ("abs_tolerance", "1/1024"),
        ("rel_tolerance", "1/1024"),
        ("initial_guard_bits", "0"),
        ("max_guard_bits", "40"),
    ];
    store(&mut session, "Q", ("precision", "30", guards));
    let display =
        "bits: 30; rounding: nearest; abs: 1/1024; rel: 1/1024; guards: 0..40; iterations: 4096";
    for (bits, is_enough) in [(69, false), (70, true)] {
        let limits = Limits::new().with_max_integer_bits(bits);
        let [named, written] = ["Q", display].map(|precision| {
            let operands = [("precision", precision), NO_FACTS];
            let request = request(&session, ("approx", "1", &operands));
            session.execute(&request, &mut context(limits))
        });
        if is_enough {
            assert_eq!(line(&named), line(&written));
        } else {
            let [named, written] = [named, written].map(error);
            assert_eq!(exceeded(&named), exceeded(&written));
            assert_eq!((named.span(), frames(&named)), (None, vec![("approx", 1)]));
            assert_eq!(frames(&written), frames(&named));
        }
    }
    for text in ["(P)", "P + 1", "pi"] {
        let found = error(approx(&mut session, text).0);
        assert_eq!(found.kind(), ErrorKind::Fault(FaultKind::Syntax), "{text}");
        assert!(found.span().is_some(), "{text}");
    }
}

/// The work of making the precision of `bits` bits to the nearest.
fn precision_work(bits: &str) -> u64 {
    let c = &mut fresh();
    Precision::new(bits.parse().unwrap(), Rounding::NearestEven, c).unwrap();
    c.work_used()
}

// A stored ball in `approx` is what a symbol bound to the written ball is.
#[test]
fn a_stored_ball_is_a_number_of_approx() {
    const REAL_BALL: (&str, &str) = ("binding", "y = [1, 2]");
    const COMPLEX_BALL: (&str, &str) = ("binding", "y = ([1, 2], [3, 4])");
    let mut session = with_values();
    store_ball(&mut session, "C", &["1", "2", "3", "4"]);
    let third = (
        "round",
        "1/3",
        &[("bits", "30"), ("rounding", "nearest")][..],
    );
    store(&mut session, "third", third);
    for (input, written, ball, part) in [
        ("B", "y", REAL_BALL, "[1, 2]"),
        ("B + 1", "y + 1", REAL_BALL, "[2, 3]"),
        ("0*B", "0*y", REAL_BALL, "[0, 0]"),
        ("B - B", "y - y", REAL_BALL, "[0, 0]"),
        ("two*B^2", "2*y^2", REAL_BALL, "[2, 8]"),
        ("C + 1", "y + 1", COMPLEX_BALL, "([2, 3], [3, 4])"),
        ("C*C", "y*y", COMPLEX_BALL, "complex-ball"),
        ("piecewise(true, B, r)", "y", REAL_BALL, "[1, 2]"),
    ] {
        let expected = approximation(&mut session, written, &[ball]);
        assert!(expected.contains(part), "{written}: {expected}");
        assert_eq!(approximation(&mut session, input, &[]), expected, "{input}");
        // The same on the right side of a binding.
        let right = format!("x = {input}");
        let found = approximation(&mut session, "x", &[("binding", &right)]);
        assert_eq!(found, expected, "{right}");
    }
    // The ball in the input and that of a binding are two numbers of it.
    let bindings = [REAL_BALL, ("binding", "x = [1, 2]")];
    let expected = approximation(&mut session, "y - x", &bindings);
    assert!(expected.contains("[-1, 1]"), "{expected}");
    let found = approximation(&mut session, "B - x", &[("binding", "x = B")]);
    assert_eq!(found, expected);
    // A rounded number is its exact rational value.
    let value = fields_in(&mut session, ("session-get", "", &[("name", "third")]));
    let value = value.split('\t').nth(1).unwrap().to_owned();
    let exact = value.split(';').next().unwrap();
    let expected = approximation(&mut session, &format!("({exact}) + 1"), &[]);
    assert_eq!(approximation(&mut session, "third + 1", &[]), expected);
    // An end point of a ball takes only what every expression does.
    let message = no_expression(&mut session);
    for name in ["B", "C", "third", "g", "p", "e"] {
        let right = format!("x = [{name}, 2]");
        let operands = [WIDE, NO_FACTS, ("binding", &*right)];
        let found = refused(&mut session, ("approx", "x", &operands));
        assert_fault(&found, FaultKind::Unsupported, &[("approx", 3)]);
        assert_eq!(found.message(), message, "{name}");
    }
    // Only `approx` takes these.
    for name in ["B", "C", "third"] {
        let found = refused(&mut session, ("fexpr", name, &[]));
        assert_fault(&found, FaultKind::Unsupported, &[("fexpr", 0)]);
        assert_eq!(found.message(), message);
    }
}

// The symbol that stands for a ball while `approx` runs is none that the request
// has: not in its texts, its bindings, its facts and those of the session, nor in
// a value. It is in no answer and in no error.
#[test]
fn a_stored_ball_meets_no_other_symbol() {
    let mut session = Session::new();
    store_ball(&mut session, "B", &["1", "2"]);
    store(&mut session, "k", ("fexpr", "B_ + 1", &[]));
    store(&mut session, "logarithm", ("fexpr", "0*log(B_)", &[]));
    let negative = ("fexpr", "3", &[("scope", "B_: negative")][..]);
    store(&mut session, "less", negative);
    let ten = ("binding", "B_ = 10");
    let less = ("binding", "B_ = -1");
    for (input, scope, bindings, value) in [
        ("B + B_", "-", &[ten][..], "[11, 12]"),
        (
            "B + B_*B__",
            "-",
            &[ten, ("binding", "B__ = 2")],
            "[21, 22]",
        ),
        ("B + k", "-", &[ten], "[12, 13]"),
        ("B + logarithm", "-", &[ten], "[1, 2]"),
        ("B + less", "-", &[less], "[4, 5]"),
        ("B", "B_: negative", &[less], "[1, 2]"),
        ("B", "-", &[less], "[1, 2]"),
        // The left side of a binding names no value, and that of its text is the
        // stored one.
        ("B", "-", &[("binding", "B = 7")], "[1, 2]"),
        ("B", "B: negative", &[("binding", "B = -7")], "[1, 2]"),
        ("x + B", "-", &[ten, ("binding", "x = B + 5")], "[7, 9]"),
    ] {
        let operands = [&[WIDE, ("scope", scope)], bindings].concat();
        let line = fields_in(&mut session, ("approx", input, &operands));
        assert!(line.contains(value), "{input}: {line}");
        assert!(!line.contains("B_"), "{input}: {line}");
    }
    // One long word of the text is one name, whatever it starts with.
    let long = format!("B{}", "_".repeat(30_000));
    let (input, binding) = (format!("B + {long}"), format!("{long} = 10"));
    let texts = (
        "approx",
        &*input,
        &[WIDE, NO_FACTS, ("binding", &*binding)][..],
    );
    let request = request(&session, texts);
    let c = &mut context(Limits::new().with_max_work(1_000_000));
    let line = line(&session.execute(&request, c));
    assert!(line.contains("[11, 12]"), "{line}");
    // Without a number for it, the fact of a value is not about the ball.
    let found = refused(&mut session, ("approx", "B + less", &[WIDE, NO_FACTS]));
    assert_fault(&found, FaultKind::UnknownSymbol, &[("approx", 0)]);
    // The facts of the session about it are about no name of the request.
    assume(&mut session, "B_: negative");
    let answer = approximation(&mut session, "B", &[]);
    assert!(answer.contains("[1, 2]"), "{answer}");
    for (input, kind) in [
        ("B + n", FaultKind::UnknownSymbol),
        // `B_` has no number, in the text, a term, a condition and a fact.
        ("B + B_", FaultKind::UnknownSymbol),
        ("B + k", FaultKind::UnknownSymbol),
        ("B + logarithm", FaultKind::UnknownSymbol),
        ("B + less", FaultKind::UnknownSymbol),
        ("1/(B - B)", FaultKind::DivisionByZero),
        ("log(0*B)", FaultKind::OutsideDomain),
    ] {
        let found = refused(&mut session, ("approx", input, &[WIDE, NO_FACTS]));
        assert_eq!(found.kind(), ErrorKind::Fault(kind), "{input}: {found:?}");
        assert_eq!((found.span(), frames(&found)), (None, vec![("approx", 0)]));
        assert!(!format!("{found:?}").contains("B_"), "{found:?}");
        let right = format!("x = {input}");
        let operands = [WIDE, NO_FACTS, ("binding", &*right)];
        let found = refused(&mut session, ("approx", "x", &operands));
        assert_eq!(found.kind(), ErrorKind::Fault(kind), "{right}: {found:?}");
    }
}

// A stored function value brings the assumptions that it was computed under. They
// join the scope of the request and the assumptions of the session after these
// two have met, and a contradiction is at the operand that names the value.
#[test]
fn a_stored_function_brings_its_assumptions() {
    const CONTRADICTION: FaultKind = FaultKind::ContradictoryAssumptions;
    const POSITIVE: (&str, &str) = ("scope", "x: positive");
    const Y_IS_K: (&str, &str) = ("binding", "y = k");
    let mut session = Session::new();
    store(&mut session, "k", ("fexpr", "sqrt(x^2)", &[REAL]));
    store(
        &mut session,
        "less",
        ("fexpr", "3", &[("scope", "x: negative")]),
    );
    store(&mut session, "more", ("fexpr", "x", &[POSITIVE]));
    bind(&mut session, "zero", "eval", "0");
    let line = fields_in(&mut session, ("f-refine", "k", &[POSITIVE]));
    assert_eq!(line, "function-value\tx\ttrue\tx: positive");
    let line = fields_in(&mut session, ("fexpr", "k + more", &[]));
    assert!(line.ends_with("\tx: positive"), "{line}");
    // Those of a value in a branch that is not selected do not.
    let line = fields_in(&mut session, ("fexpr", "piecewise(true, x, less)", &[]));
    assert_eq!(line, "function-value\tx\ttrue\t-");

    // A fact of a stored value is checked against the number of its symbol, also
    // where the value cancels or is a number itself.
    let less = ("binding", "x = -1");
    let nested = ("binding", "x = less");
    for (input, operands) in [
        ("more", &[less][..]),
        ("0*more", &[less]),
        ("x", &[nested]),
        ("x + 1", &[nested]),
    ] {
        let operands = [&[BITS, NO_FACTS], operands].concat();
        let found = refused(&mut session, ("approx", input, &operands));
        assert_fault(&found, FaultKind::OutsideDomain, &[("approx", 0)]);
    }
    let line = approximation(&mut session, "x + y", &[less, ("binding", "y = less")]);
    assert!(line.contains("[2, 2]"), "{line}");

    // A fact of a stored value is needed whatever the session assumes, although
    // `approx` leaves out what only the session assumes.
    let cancelled = ("approx", "0*more", &[BITS, NO_FACTS][..]);
    let mut assuming = copy_of(&session);
    assume(&mut assuming, "x: positive, t: real");
    for session in [&mut session, &mut assuming] {
        let found = refused(session, cancelled);
        assert_fault(&found, FaultKind::UnknownSymbol, &[("approx", 0)]);
    }
    let line = approximation(&mut assuming, "0*more", &[("binding", "x = 1")]);
    assert!(line.contains("[0, 0]"), "{line}");

    // The scope and the session come first. In `approx` the bindings are next and
    // the input is the last, and in `f-subs` it is the other way round.
    for (texts, index) in [
        (("fexpr", "less", &[POSITIVE][..]), 0),
        (("fexpr", "less + more", &[]), 0),
        (("f-subs", "less + y", &[POSITIVE, ("binding", "y = 1")]), 0),
        (("f-subs", "y", &[POSITIVE, ("binding", "y = less")]), 2),
        (
            ("f-subs", "less + y", &[POSITIVE, ("binding", "y = less")]),
            0,
        ),
        (
            (
                "f-subs",
                "y + t",
                &[("binding", "y = less"), ("binding", "t = more")],
            ),
            2,
        ),
        (
            (
                "approx",
                "y",
                &[
                    BITS,
                    POSITIVE,
                    ("binding", "x = 1"),
                    ("binding", "y = less"),
                ],
            ),
            4,
        ),
        (
            (
                "approx",
                "less",
                &[
                    BITS,
                    POSITIVE,
                    ("binding", "x = 1"),
                    ("binding", "y = less"),
                ],
            ),
            4,
        ),
        (
            ("approx", "less", &[BITS, POSITIVE, ("binding", "x = 1")]),
            0,
        ),
    ] {
        let found = refused(&mut session, texts);
        assert_fault(&found, CONTRADICTION, &[(texts.0, index)]);
    }
    // `f-subs` drops the facts about the symbol that it replaces, and its answer is
    // that of the value written out with its scope.
    let line = fields_in(&mut session, ("f-subs", "x + 1", &[POSITIVE, nested]));
    assert_eq!(line, "function-value\t4\ttrue\tx: negative");
    let written = [REAL, ("binding", "y = sqrt(x^2)")];
    let written = fields_outside(("f-subs", "y^2 + x", &written));
    assert!(written.ends_with("\tx: real"), "{written}");
    let line = fields_in(&mut session, ("f-subs", "y^2 + x", &[Y_IS_K]));
    assert_eq!(line, written);
    // The fact of `k` costs a unit in each of three merges, into the scope of the
    // right side, into the one that finds the operand of a contradiction and into
    // that of the answer. The second is made for a right side with facts alone, by
    // a copy and a merge of a unit each.
    store(&mut session, "j", ("fexpr", "sqrt(x^2)", &[]));
    let work = |binding: &str| {
        let texts: RequestTexts = ("f-subs", "y^2 + x", &[("binding", binding)]);
        let (request, c) = (request(&session, texts), &mut fresh());
        let outcome = copy_of(&session).execute(&request, c);
        assert!(outcome.result().is_ok());
        c.work_used()
    };
    assert_eq!(work("y = k"), work("y = j") + 5);

    // A right side that is defined nowhere fails where it is built, at its index,
    // and one whose condition only the evaluation refutes at the input.
    for (right, index) in [("log(zero)", 3), ("piecewise(1 > 2, 1, undefined)", 0)] {
        let right = format!("y = less + {right}");
        let operands = [BITS, NO_FACTS, ("binding", &*right), less];
        let found = refused(&mut session, ("approx", "y", &operands));
        assert_fault(&found, FaultKind::OutsideDomain, &[("approx", index)]);
    }

    assume(&mut session, "x: complex&!real");
    let found = refused(&mut session, ("f-refine", "k", &[]));
    assert_fault(&found, CONTRADICTION, &[("f-refine", 0)]);
    let found = refused(&mut session, ("f-refine", "k", &[POSITIVE]));
    assert_fault(&found, CONTRADICTION, &[("f-refine", 1)]);
    // Two values in one `binding` do where it is read, before the scope is merged.
    for (right, index) in [("y = less", 2), ("y = less + more", 3)] {
        let operands = [BITS, POSITIVE, ("binding", right)];
        let found = refused(&mut session, ("approx", "y", &operands));
        assert_fault(&found, CONTRADICTION, &[("approx", index)]);
    }
    let found = refused(&mut session, ("approx", "x", &[BITS, NO_FACTS, nested]));
    assert_fault(&found, CONTRADICTION, &[("approx", 3)]);
}

// ---------------------------------------------------------------------------
// What a read costs

#[test]
fn a_read_does_not_grow_with_the_bindings() {
    let mut looked_at = Vec::new();
    let mut work = Vec::new();
    for count in [1_024, 2_048] {
        let mut session = Session::new();
        // The first and the last of the names in their byte order, so that a
        // search from either end looks at all of them once.
        bind(&mut session, "a", "eval", "1/3");
        bind(&mut session, "z", "eval", "1/3");
        let shared = session.bindings.get("a").unwrap().clone();
        for index in 2..count {
            let name = format!("b{index}");
            session
                .bindings
                .apply(super::Change::Bind(name, shared.clone()));
        }
        assert_eq!(session.len(), count);
        let c = &mut fresh();
        let mut visited = Vec::new();
        for name in ["a", "z"] {
            visits::take();
            session.get(name, 2, c).unwrap().unwrap();
            visited.push(visits::take());
            let request = at(&session, "eval", &format!("1 + {name}"));
            let outcome = session.execute(&request, c);
            assert_eq!(line(&outcome), "value\t0\t2\t0\t4/3");
            visited.push(visits::take());
        }
        assert!(visited.iter().all(|count| *count > 0), "{visited:?}");
        looked_at.push(visited);
        work.push(c.work_used());
    }
    for (small, large) in looked_at[0].iter().zip(&looked_at[1]) {
        assert!(large * 5 <= small * 6, "{looked_at:?}");
    }
    assert_eq!(work[0], work[1]);
}

// A program reads the bindings where every request does.
#[test]
fn a_program_reads_names_where_every_request_does() {
    let run = |operation, input| {
        let mut session = with_functions(&[]);
        visits::take();
        call(&mut session, (operation, input, &[]), &mut fresh()).unwrap();
        (visits::take(), session)
    };
    // A name that is a whole value is looked up and read as no text.
    let (once, _) = run("program", "{ a }");
    let (three_times, _) = run("program", "{ a; a; a }");
    assert_eq!(three_times, once + 2);
    let (without, _) = run("fn", "fn affine(x) = x + 1");
    let (captured, session) = run("fn", AFFINE);
    assert_eq!(captured, without + 1);
    let function = session.bindings.get("affine").unwrap().as_user_function();
    let captures = function.unwrap().captures().map(|(name, _)| name);
    assert_eq!(captures.collect::<Vec<_>>(), ["a"]);
}

// One unit for each binding and the bytes of the names of the functions, whatever
// the input is.
#[test]
fn reading_a_program_charges_the_names_of_the_session() {
    let work = |session: &mut Session, operation, input| {
        let c = &mut fresh();
        call(session, (operation, input, &[]), c).unwrap();
        c.work_used()
    };
    let same = "fn same(x) = x";
    for (operation, input) in [("program", "{ 1 }"), ("call", "call same(1)"), ("fn", same)] {
        let mut session = with_functions(&[same]);
        let before = work(&mut session, operation, input);
        bind(&mut session, "longname", "eval", "1");
        let with_a_number = work(&mut session, operation, input);
        assert_eq!(with_a_number, before + 1, "{operation}");
        call(&mut session, ("fn", "fn other(x) = x", &[]), &mut fresh()).unwrap();
        let with_a_function = work(&mut session, operation, input);
        assert_eq!(with_a_function, before + 2 + 5, "{operation}");
    }
}

#[test]
fn a_name_is_charged_by_its_bytes() {
    let mut session = Session::new();
    bind(&mut session, "ab", "eval", "1/3");
    bind(&mut session, "cde", "eval", "2");

    // `get`: the version, the bytes of the name and one unit, and the copy
    // of the value that it finds.
    for (name, work) in [("ab", 1 + 3 + 1), ("cde", 1 + 4 + 1), ("fghij", 1 + 6)] {
        let c = &mut fresh();
        let found = session.get(name, 2, c).unwrap();
        assert_eq!(found.is_some(), name != "fghij");
        assert_eq!(c.work_used(), work, "{name}");
    }
    // `list_names`: the version, one unit for each name, and their bytes.
    let c = &mut fresh();
    assert_eq!(session.list_names(2, c).unwrap(), ["ab", "cde"]);
    assert_eq!(c.work_used(), 1 + 2 + 5);

    // An operand: what the stateless entry charges for the text with the value
    // written out, but for the reading of that text; the version; the bytes of
    // each name and one unit, bound or not; and the building of the text in which
    // the value stands in the place of the name.
    let third = session.bindings.get("ab").unwrap().as_term().unwrap();
    let third = third.clone();
    for (input, names, written) in [
        ("fghij + uv", 6 + 3, "fghij + uv"),
        ("ab + fghij", 3 + 6, "1/3 + fghij"),
    ] {
        let c = &mut fresh();
        let outcome = execute(&Request::new("simplify", "x", written), c);
        assert!(outcome.result().is_ok());
        let stateless = c.work_used();
        let c = &mut fresh();
        crate::syntax::parse(written, c).unwrap();
        let parsing = c.work_used();
        let c = &mut fresh();
        let tree = crate::syntax::read_tree(input, c).unwrap();
        let root = tree.nodes.len() - 1;
        let mut terms = crate::syntax::SyntaxTerms::new(tree);
        if input != written {
            terms.place(0, Ok(third.clone())).unwrap();
        }
        terms.term(input, root, c).unwrap();
        let reading = c.work_used();
        let c = &mut fresh();
        let outcome = session.execute(&at(&session, "simplify", input), c);
        assert_eq!(line(&outcome), format!("value\t0\t2\t0\t{written}"));
        let expected = stateless - parsing + 1 + reading + names;
        assert_eq!(c.work_used(), expected, "{input}");
    }
}

// A name is looked up once in a text, and only where the session binds anything or
// the text is no expression.
#[test]
fn a_name_is_looked_up_once_in_each_operand() {
    const NAMED: &[(&str, &str)] = &[("scope", "abc")];
    let mut others = Session::new();
    bind(&mut others, "other", "eval", "2");
    let work = |session: Option<&Session>, texts: RequestTexts| {
        let c = &mut fresh();
        let Some(session) = session else {
            let _ = execute(&request(&Session::new(), texts), c);
            return c.work_used();
        };
        let _ = copy_of(session).execute(&request(session, texts), c);
        // Without the unit of the check of the version.
        c.work_used() - 1
    };
    let alone = work(None, ("fexpr", "abc", &[]));
    assert_eq!(work(Some(&Session::new()), ("fexpr", "abc", &[])), alone);
    assert_eq!(work(Some(&others), ("fexpr", "abc", &[])), alone + 4);
    // The grammar of a scope reads the name outside a session, and nothing else
    // reads it inside.
    let c = &mut fresh();
    crate::syntax::parse_scope("abc", c).unwrap_err();
    let alone = work(None, ("fexpr", "x", NAMED)) - c.work_used();
    for session in [&Session::new(), &others] {
        assert_eq!(work(Some(session), ("fexpr", "x", NAMED)), alone + 4);
    }
    // A name of a term is an expression, and costs its lookup once.
    let mut session = Session::new();
    bind(&mut session, "abc", "eval", "2");
    bind(&mut session, "abcdef", "eval", "2");
    for input in ["NAME", "NAME*NAME"] {
        let [short, long] = ["abc", "abcdef"].map(|name| {
            let input = input.replace(NAME, name);
            let c = &mut fresh();
            crate::syntax::read_tree(&input, c).unwrap();
            work(Some(&session), ("simplify", &input, &[])) - c.work_used()
        });
        assert_eq!(long, short + 3, "{input}");
    }
}

/// `count` times `part`, joined to a sum.
fn sum_of(part: &str, count: usize) -> String {
    vec![part; count].join(" + ")
}

/// The work of `simplify` of `input` in a copy of `session`, which succeeds.
fn work_of(session: &Session, input: &str) -> u64 {
    let c = &mut fresh();
    let outcome = copy_of(session).execute(&at(session, "simplify", input), c);
    assert!(outcome.result().is_ok(), "{input}: {outcome:?}");
    c.work_used()
}

/// What reading the text of an expression charges.
fn reading_of(input: &str) -> u64 {
    let c = &mut fresh();
    crate::syntax::read_tree(input, c).unwrap();
    c.work_used()
}

// However often a name is written, it is looked up once, its value is written as a term
// once, and the value is walked once for its symbols where a call binds a symbol around
// it, and once more when the call binds another symbol. The names stand in a branch that
// is not built, so that nothing else depends on the size of their values.
#[test]
fn a_value_is_read_once_for_all_the_places_of_its_name() {
    let poles: Vec<String> = (2..=7).map(|i| format!("(x - {i})")).collect();
    let [small, large] = [2, 6].map(|count| {
        let mut session = Session::new();
        let input = format!("1/({})", poles[..count].join("*"));
        bind(&mut session, "u", "apart", &input);
        session
    });
    let calls = [
        "piecewise(true, 1, _)",
        "derivative(piecewise(true, t, _), t, 1)",
        "derivative(piecewise(true, x, _), x, 1)",
    ];
    let [once, twice, often] = [1, 2, 40].map(|places| {
        calls.map(|call| {
            let input = call.replace('_', &sum_of("u*t", places));
            work_of(&large, &input) - work_of(&small, &input)
        })
    });
    assert_eq!(twice, once);
    assert_eq!(often, once);
    assert!(
        0 < once[0] && once[0] < once[1] && once[1] < once[2],
        "{once:?}"
    );

    let mut session = Session::new();
    bind(&mut session, "abc", "simplify", "x + 1");
    bind(&mut session, "abcdef", "simplify", "x + 1");
    for places in [1, 40] {
        // The text with `x_` is read as well, and has the names as they are.
        for (variable, other) in [("t", None), ("x", Some("x_"))] {
            let [short, long] = ["abc", "abcdef"].map(|name| {
                let sum = sum_of(name, places);
                let input =
                    |variable| format!("piecewise(true, 1, derivative({sum}, {variable}, 1))");
                let again = other.map_or(0, |other| reading_of(&input(other)));
                work_of(&session, &input(variable)) - reading_of(&input(variable)) - again
            });
            assert_eq!(long, short + 3, "{variable}, {places}");
        }
    }
}

/// Two sessions that bind `y` to a value of the same size, which has the symbol `x` in the
/// first one and not in the second one.
fn captured_and_not() -> [Session; 2] {
    ["1/(x - 1)", "1/(t - 1)"].map(|value| {
        let mut session = Session::new();
        bind(&mut session, "y", "simplify", value);
        session
    })
}

// The second reading costs a walk of the values, one unit for each byte that is new, and
// what the reading of the new text does.
#[test]
fn an_operand_that_is_read_again_costs_its_new_bytes_and_the_reading() {
    let [captured, other] = captured_and_not();
    let input = "piecewise(true, 1, derivative(y*x, x, 1))";
    let again = "piecewise(true, 1, substitute(derivative(y*x_, x_, 1), x_ = x))";
    let walk = storage_of(&captured, "y").nodes;
    let new = "x_".len() * 2 + "substitute(".len() + ", x_ = x)".len();
    let expected = work_of(&other, input) + walk + new as u64 + reading_of(again);
    assert_eq!(work_of(&captured, input), expected);
}

// An order that is neither a numeral nor a single symbol is read and built once more, to
// see whether it is 0, when the first operand of some call has a name with a value and that
// of its own `derivative` has a symbol.
#[test]
fn an_order_is_built_once_more_where_a_call_has_a_name() {
    let mut session = Session::new();
    bind(&mut session, "y", "simplify", "t");
    bind(&mut session, "z", "simplify", "1");
    // What the order `1 + 1` costs more than `2`.
    let more = |input: &str| {
        let [sum, numeral] = ["1 + 1", "2"].map(|order| input.replace("ORDER", order));
        work_of(&session, &sum) - work_of(&session, &numeral)
    };
    let once = more("y + derivative(p^2, p, ORDER)");
    let c = &mut fresh();
    crate::syntax::parse("1 + 1", c).unwrap();
    let again = once + c.work_used();
    for (input, expected) in [
        ("substitute(3*q, q = 2) + derivative(p^2, p, ORDER)", once),
        ("derivative(y*p, p, 1) + derivative(4, p, ORDER)", once),
        ("derivative(y*p, p, 1) + derivative(q, p, ORDER)", again),
        ("derivative(y*p, p, 1) + derivative(z, p, ORDER)", again),
        ("substitute(y*q, q = 2) + derivative(p^2, p, ORDER)", again),
    ] {
        assert_eq!(more(input), expected, "{input}");
    }
}

// The conditions of a stored function value are compared with those that its term has once
// each, so that a value with many of them can stand in a call.
#[test]
fn a_value_with_many_conditions_can_stand_in_a_call() {
    let [half, all] = [130, 260].map(|count| {
        let logarithms: Vec<String> = (0..count).map(|i| format!("log(s{i})")).collect();
        let mut session = Session::new();
        bind(&mut session, "f", "fexpr", &logarithms.join(" + "));
        let c = &mut fresh();
        let outcome = session.execute(&at(&session, "fexpr", "derivative(f*t, t, 1)"), c);
        assert!(outcome.result().is_ok(), "{count}: {outcome:?}");
        c.work_used()
    });
    assert!(all < 3 * half, "{half}, {all}");
}

// The new text has to fit in the limits by itself: a request fails at the bounds of the
// text that is read again, as when it sends this text.
#[test]
fn the_text_that_is_read_again_has_to_fit_in_the_limits() {
    let [captured, other] = captured_and_not();
    let input = "derivative(x*y, x, 1)";
    let again = "substitute(derivative(x_*y, x_, 1), x_ = x)";
    // A limit, the least one under which the new text is read, and the limits with it.
    type Bound = (LimitField, u64, fn(u64) -> Limits);
    let bounds: [Bound; 3] = [
        (LimitField::InputBytes, 43, |limit| {
            Limits::new().with_max_input_bytes(limit)
        }),
        (LimitField::Depth, 6, |limit| {
            Limits::new().with_max_depth(limit)
        }),
        (LimitField::Nodes, 14, |limit| {
            Limits::new().with_max_nodes(limit)
        }),
    ];
    for (field, bound, limits) in bounds {
        let run = |session: &Session, input: &str, limit: u64| {
            let request = at(session, "simplify", input);
            copy_of(session).execute(&request, &mut context(limits(limit)))
        };
        let least = |session: &Session, input: &str| {
            let fits = |limit: &u64| run(session, input, *limit).result().is_ok();
            (1..=100).find(fits).unwrap()
        };
        assert_eq!(least(&captured, input), bound, "{field:?}");
        assert_eq!(least(&other, again), bound, "{field:?}");
        assert!(bound > least(&other, input), "{field:?}");
        let found = error(run(&captured, input, bound - 1));
        assert_eq!(exceeded(&found).0, field, "{found:?}");
        assert_eq!(
            exceeded(&found).2,
            LimitAmount::Required(bound),
            "{found:?}"
        );
        assert_eq!(
            (found.span(), frames(&found)),
            (None, vec![("simplify", 0)])
        );
    }
    // Without another symbol the text of the request is the only one.
    let limits = Limits::new().with_max_input_bytes(input.len() as u64);
    let request = at(&other, "simplify", input);
    let outcome = copy_of(&other).execute(&request, &mut context(limits));
    assert!(outcome.result().is_ok(), "{outcome:?}");
}

// No error of the text that is read again has a span, since the request did not send that
// text. Without another symbol the part with the error has its span, as long as no name
// with a value is written there.
#[test]
fn an_operand_that_is_read_again_has_no_error_with_a_span() {
    let [mut captured, mut other] = captured_and_not();
    let low = Limits::new().with_max_exponent(10);
    for (part, limits) in [
        ("1/0", Limits::new()),
        ("log(0)", Limits::new()),
        ("t^t", Limits::new()),
        ("root(t^2 - 2, 5)", Limits::new()),
        ("t^20", low),
    ] {
        for input in ["derivative(PART + y, x, 1)", "PART + derivative(x*y, x, 1)"] {
            let input = input.replace("PART", part);
            for operation in ["simplify", "fexpr"] {
                let request = at(&captured, operation, &input);
                let [found, expected] = [&mut captured, &mut other]
                    .map(|session| error(session.execute(&request, &mut context(limits))));
                assert_eq!(found.kind(), expected.kind(), "{input}");
                assert_eq!(found.span(), None, "{input}");
                assert_eq!(frames(&found), [(operation, 0)]);
                let span = expected
                    .span()
                    .unwrap_or_else(|| panic!("{input}: {expected:?}"));
                assert!(part.contains(&input[span.start()..span.end()]), "{input}");
            }
        }
    }
}

// `approx` has the answers, the errors and the work of its requests from before a
// name could stand for a value: outside a session, and in one without bindings for
// the unit of the version. Other bindings add the lookups of the names.
#[test]
fn approx_without_stored_names_costs_what_it_did() {
    const FULL: (&str, &str) = (
        "precision",
        "bits: 30; rounding: nearest; abs: 1/1000; rel: 1/1000; guards: 0..16; iterations: 100",
    );
    const BAD_BITS: (&str, &str) = ("precision", "-bit");
    const BAD_SCOPE: (&str, &str) = ("scope", "x: what");
    const TWO: (&str, &str) = ("binding", "x = 2");
    const POLE: (&str, &str) = ("binding", "x = 1/0");
    let mut others = with_values();
    store_ball(&mut others, "C", &["1", "2", "3", "4"]);
    // The work of each request, and what the lookups of its names cost.
    type Case<'a> = (&'a str, &'a [(&'a str, &'a str)], u64, u64);
    let cases: [Case; 12] = [
        ("sqrt(2)", &[("precision", "30"), NO_FACTS], 1875, 0),
        ("x + 1/3", &[BITS, ("scope", "x: positive"), TWO], 731, 2),
        (
            "x + y",
            &[
                BITS,
                ("scope", "x: positive, y: real"),
                ("binding", "x = sqrt(2)"),
                ("binding", "y = [1/2, 3/4]"),
            ],
            32151,
            4,
        ),
        (
            "0/x + y",
            &[FULL, NO_FACTS, TWO, ("binding", "y = 1/3")],
            735,
            4,
        ),
        ("x", &[BITS, ("scope", "x: negative"), TWO], 209, 2),
        ("x + y", &[BITS, NO_FACTS, TWO], 402, 4),
        ("x", &[BAD_BITS, BAD_SCOPE, POLE], 13, 0),
        ("x + 1/0", &[BITS, BAD_SCOPE, POLE], 58, 0),
        ("x + 1/0", &[BITS, REAL, POLE], 88, 0),
        ("x + 1/0", &[BITS, REAL, ("binding", "x = 1")], 95, 2),
        ("x + 1/0", &[BITS, REAL, ("binding", "x = 1"), TWO], 90, 0),
        (
            "x +",
            &[BAD_BITS, ("scope", "?"), ("binding", "= 1")],
            10,
            0,
        ),
    ];
    for (input, operands, work, lookups) in cases {
        let texts = ("approx", input, operands);
        let c = &mut fresh();
        let expected = line(&execute(&request(&Session::new(), texts), c));
        assert_eq!(c.work_used(), work, "{input}: {expected}");
        for (session, more) in [(&Session::new(), 1), (&others, 1 + lookups)] {
            let c = &mut fresh();
            let mut session = copy_of(session);
            let request = request(&session, texts);
            let found = line(&session.execute(&request, c));
            let version = format!("\t{}\t", session.version());
            assert_eq!(found.replacen(&version, "\t0\t", 1), expected, "{input}");
            assert_eq!(c.work_used(), work + more, "{input}");
        }
    }
}

#[test]
fn a_read_checks_no_binding_it_does_not_name() {
    let mut session = Session::new();
    bind(&mut session, "a", "eval", "1/3");
    bind(&mut session, "p", "simplify", "x^200");
    let limits = Limits::new().with_max_exponent(10);
    let request = at(&session, "eval", "1 + a");
    let outcome = session.execute(&request, &mut context(limits));
    assert_eq!(line(&outcome), "value\t0\t2\t0\t4/3");
    assert!(session.get("a", 2, &mut context(limits)).unwrap().is_some());
    // The limit does reject the exponent in a request that computes with it.
    let request = at(&session, "simplify", "p*x");
    let found = error(session.execute(&request, &mut context(limits)));
    assert_eq!(exceeded(&found).0, LimitField::Exponent);
}

// ---------------------------------------------------------------------------
// The storage pool

#[test]
fn assignment_storage_is_exact_at_max_nodes() {
    let request = Request::new("eval", "x", "1");
    let mut session = Session::new();
    let limits = Limits::new().with_max_nodes(1);
    let outcome = session.define("a", &request, &mut context(limits));
    assert_eq!(outcome.committed_context_version(), Some(1));
    assert_eq!(session.bindings.total().nodes, 1);

    let mut session = Session::new();
    let limits = Limits::new().with_max_nodes(0);
    let found = error(session.define("a", &request, &mut context(limits)));
    assert_eq!(
        exceeded(&found),
        (
            LimitField::Nodes,
            Some(LimitScope::Value),
            LimitAmount::Required(1)
        )
    );
    assert_eq!((session.version(), session.len()), (0, 0));
}

#[test]
fn assignment_storage_is_exact_at_max_storage_bytes() {
    let request = Request::new("eval", "x", "1/3");
    let mut session = Session::new();
    bind(&mut session, LONG_NAME, "eval", "1/3");
    let total = session.bindings.total();
    assert_eq!(total.bytes, storage_of(&session, LONG_NAME).bytes + 64);

    let mut session = Session::new();
    let limits = Limits::new().with_max_storage_bytes(total.bytes);
    let outcome = session.define(LONG_NAME, &request, &mut context(limits));
    assert_eq!(outcome.committed_context_version(), Some(1));

    let mut session = Session::new();
    let limits = Limits::new().with_max_storage_bytes(total.bytes - 1);
    let c = &mut context(limits);
    let found = error(session.define(LONG_NAME, &request, c));
    assert_eq!(
        exceeded(&found),
        (
            LimitField::StorageBytes,
            Some(LimitScope::Value),
            LimitAmount::Required(total.bytes)
        )
    );
    assert_eq!((found.span(), found.frames().len()), (None, 0));
    assert_eq!((session.version(), session.len()), (0, 0));
    assert_eq!(c.retained(), Storage::ZERO);
}

#[test]
fn a_session_over_the_limits_refuses_a_read() {
    let mut session = Session::new();
    bind(&mut session, "a", "simplify", "x^2 + 3*x + 1");
    let total = session.bindings.total();
    let before = state(&session);
    let limits = Limits::new().with_max_nodes(total.nodes - 2);
    let request = at(&session, "eval", "1");
    let c = &mut context(limits);
    let outcome = session.execute(&request, c);
    assert_eq!(c.retained(), Storage::ZERO);
    let text = line(&outcome);
    let found = error(outcome);
    let needed = total.nodes + 1;
    assert_eq!(
        exceeded(&found),
        (
            LimitField::Nodes,
            Some(LimitScope::Value),
            LimitAmount::Required(needed)
        )
    );
    assert_eq!(found.frames().len(), 1, "read at the input");
    assert!(found.span().is_some());
    let fields: Vec<&str> = text.split('\t').collect();
    assert_eq!(fields[9], format!("Required({needed})"), "{text}");
    assert_eq!(state(&session), before);

    // The same for the bytes.
    let limits = Limits::new().with_max_storage_bytes(total.bytes - 2);
    let found = error(session.execute(&request, &mut context(limits)));
    let one = {
        let mut other = Session::new();
        bind(&mut other, "b", "eval", "1");
        storage_of(&other, "b").bytes
    };
    let (field, _, amount) = exceeded(&found);
    assert_eq!(field, LimitField::StorageBytes);
    assert!(amount.value() > total.bytes && amount.value() <= total.bytes + one);
}

#[test]
fn an_amount_that_does_not_fit_is_a_bound() {
    let limits = Limits::new().with_max_nodes(3);
    let mut c = context(limits);
    let total = Storage::new(u64::MAX, 0);
    let unheld = super::hold(total, &mut c);
    assert_eq!(unheld, Storage::new(u64::MAX - 3, 0));
    let error = c
        .check_storage(Storage::new(1, 0), LimitScope::Value)
        .unwrap_err();
    let error = super::with_unheld(error, unheld);
    assert_eq!(exceeded(&error).2, LimitAmount::Bound(u64::MAX));
    // An error of another limit keeps its amount.
    let other = c.check(LimitField::Depth, u64::MAX).unwrap_err();
    let expected = exceeded(&other);
    assert_eq!(exceeded(&super::with_unheld(other, unheld)), expected);
}

#[test]
fn a_session_over_the_limits_can_be_cleared() {
    let build = || {
        let mut session = Session::new();
        bind(&mut session, "a", "simplify", "x^2 + 3*x + 1");
        bind(&mut session, "b", "simplify", "x^3 + 5*x + 1");
        session
    };
    let session = build();
    let limits = Limits::new().with_max_nodes(storage_of(&session, "b").nodes - 1);

    let mut session = build();
    let request = at(&session, "session-clear", "");
    let outcome = session.execute(&request, &mut context(limits));
    assert_eq!(line(&outcome), "committed\t0\t2\t0\t3\tterm\t2\t-\t-");
    assert!(session.is_empty());

    let mut session = build();
    assert_eq!(session.clear(2, &mut context(limits)).unwrap(), 2);

    let mut session = build();
    assert!(session.remove("a", 2, &mut context(limits)).unwrap());
    assert_total(&session, &["b"]);

    // What is left still exceeds the limit, which step 9 reports.
    let mut session = build();
    let before = state(&session);
    let request = at(&session, "session-clear", "").with_operand("name", "a");
    let kept = storage_of(&session, "b").nodes;
    let found = error(session.execute(&request, &mut context(limits)));
    assert_eq!(
        exceeded(&found),
        (
            LimitField::Nodes,
            Some(LimitScope::Value),
            LimitAmount::Required(kept)
        )
    );
    assert_eq!((found.span(), found.frames().len()), (None, 0));
    assert_eq!(state(&session), before);

    // So it does when the name has no binding, while `remove` checks no storage.
    let held = session.bindings.total().nodes;
    let request = at(&session, "session-clear", "").with_operand("name", "c");
    let found = error(session.execute(&request, &mut context(limits)));
    assert_eq!(exceeded(&found).2, LimitAmount::Required(held));
    assert_eq!((found.span(), found.frames().len()), (None, 0));
    assert_eq!(state(&session), before);
    assert!(!session.remove("c", 2, &mut context(limits)).unwrap());
    assert_eq!(session.version(), 3);
}

// A session over the limits of a request fails it at the first check that would add
// storage, and the amount counts all that the session holds. The typed methods
// check what they return alone.
#[test]
fn a_session_over_the_limits_fails_at_the_first_check_of_storage() {
    let mut session = Session::new();
    bind(&mut session, "a", "simplify", "x^2 + 3*x + 1");
    bind(&mut session, "b", "eval", "1");
    call(&mut session, ("fn", "fn inc(x) = x + 1", &[]), &mut fresh()).unwrap();
    let held = session.bindings.total().nodes;
    let before = state(&session);
    let limits = Limits::new().with_max_nodes(held - 1);
    let cases: [(RequestTexts, u64, u64, bool); 14] = [
        (("eval", "1", &[]), 1, 0, true),
        (("eval", "b", &[]), 1, 0, true),
        (("simplify", "x + 1", &[]), 1, 0, true),
        (("session-get", "", &[("name", "b")]), 1, 1, false),
        (("session-vars", "", &[]), 4, 0, false),
        (("assumptions", "", &[]), 1, 0, false),
        (
            ("session-set", "1", &[("name", "c"), ("operation", "eval")]),
            1,
            0,
            true,
        ),
        (
            ("session-set", "1", &[("name", "a"), ("operation", "eval")]),
            1,
            0,
            true,
        ),
        (("assume", "x: positive", &[]), 1, 0, true),
        (("assume", "-", &[]), 1, 0, false),
        (("program", "{ 1 }", &[]), 1, 0, true),
        (("fn", "fn g(x) = x", &[]), 1, 0, true),
        (("call", "call inc(1)", &[]), 1, 0, true),
        (("eval", "inc(1)", &[]), 1, 0, true),
    ];
    for (texts, added, index, has_span) in cases {
        let request = request(&session, texts);
        let outcome = session.execute(&request, &mut context(limits));
        let found = outcome.into_result().unwrap_err();
        let (field, _, amount) = exceeded(&found);
        assert_eq!(field, LimitField::Nodes, "{texts:?}");
        assert_eq!(amount.value(), held + added, "{texts:?}");
        let frames: Vec<_> = found
            .frames()
            .iter()
            .map(|frame| (frame.name(), frame.operand_index()))
            .collect();
        assert_eq!(frames, [(texts.0, index)], "{texts:?}");
        assert_eq!(found.span().is_some(), has_span, "{texts:?}");
        assert_eq!(state(&session), before, "{texts:?}");
    }
    // The bytes alike: a check that adds none passes, and the next one fails.
    let held = session.bindings.total().bytes;
    let few = Limits::new().with_max_storage_bytes(held - 1);
    for (texts, _, index, _) in cases {
        let request = request(&session, texts);
        let found = error(session.execute(&request, &mut context(few)));
        let (field, _, amount) = exceeded(&found);
        assert_eq!(field, LimitField::StorageBytes, "{texts:?}");
        assert!(
            matches!(amount, LimitAmount::Required(sum) if sum > held),
            "{texts:?}"
        );
        let frames: Vec<_> = found
            .frames()
            .iter()
            .map(|frame| (frame.name(), frame.operand_index()))
            .collect();
        assert_eq!(frames, [(texts.0, index)], "{texts:?}");
        assert_eq!(state(&session), before, "{texts:?}");
    }
    for limits in [limits, few] {
        let version = session.version();
        let c = &mut context(limits);
        assert!(session.get("a", version, c).is_ok());
        assert!(session.list_names(version, c).is_ok());
    }
    let few = Limits::new().with_max_storage_bytes(1).with_max_nodes(1);
    let version = session.version();
    assert!(session.remove("b", version, &mut context(few)).unwrap());
    assert!(!session.remove("b", version + 1, &mut context(few)).unwrap());
    assert_eq!(session.clear(version + 2, &mut context(few)).unwrap(), 2);
    assert_eq!(session.clear(version + 3, &mut context(few)).unwrap(), 0);
    assert_eq!(session.version(), version + 4);
}

#[test]
fn session_clear_counts_what_it_keeps_with_its_answer() {
    let mut session = Session::new();
    bind(&mut session, "a", "eval", "1");
    bind(&mut session, "b", "simplify", "x^3 + 5*x + 1");
    let kept = storage_of(&session, "b").nodes;
    let before = state(&session);
    let request = at(&session, "session-clear", "").with_operand("name", "a");
    // The binding that stays fits exactly, but not together with the count.
    // Where the binding does not fit, the amount is that of the count alone.
    for (nodes, required) in [(kept, kept + 1), (0, 1)] {
        let limits = Limits::new().with_max_nodes(nodes);
        let found = error(session.execute(&request, &mut context(limits)));
        assert_eq!(
            exceeded(&found),
            (
                LimitField::Nodes,
                Some(LimitScope::Value),
                LimitAmount::Required(required)
            )
        );
        assert_eq!(found.span(), None);
        let frames = found.frames();
        assert_eq!(frames.len(), 1, "{found:?}");
        assert_eq!(
            (frames[0].name(), frames[0].operand_index()),
            ("session-clear", 0)
        );
        assert_eq!(state(&session), before);
    }
    let limits = Limits::new().with_max_nodes(kept + 1);
    let outcome = session.execute(&request, &mut context(limits));
    assert_eq!(line(&outcome), "committed\t0\t2\t0\t3\tterm\t1\t-\t-");
    assert_total(&session, &["b"]);
}

#[test]
fn stored_bindings_count_in_every_request() {
    let mut session = Session::new();
    bind(&mut session, "a", "simplify", "x^2 + 3*x + 1");
    let total = session.bindings.total();
    let before = state(&session);
    let limits = Limits::new().with_max_nodes(total.nodes);
    let read = at(&session, "eval", "1");
    let replace = at(&session, "session-set", "1")
        .with_operand("name", "a")
        .with_operand("operation", "eval");
    for request in [read, replace] {
        let found = error(session.execute(&request, &mut context(limits)));
        assert_eq!(
            exceeded(&found),
            (
                LimitField::Nodes,
                Some(LimitScope::Value),
                LimitAmount::Required(total.nodes + 1)
            )
        );
        assert_eq!(state(&session), before);
    }
}

#[test]
fn a_replaced_binding_is_credited() {
    let mut session = Session::new();
    bind(&mut session, LONG_NAME, "eval", "1/3");
    let old = session.bindings.total();
    let value = storage_of(&session, LONG_NAME);
    // Room for both values and one name, not for a second name.
    let bytes = old.bytes + value.bytes + 40;
    assert!(bytes < 2 * old.bytes);
    let limits = Limits::new().with_max_storage_bytes(bytes);
    let request = at(&session, "eval", "2/3");
    let outcome = session.define(LONG_NAME, &request, &mut context(limits));
    assert_eq!(outcome.committed_context_version(), Some(2));
    assert_eq!(session.len(), 1);
    assert_eq!(
        session.bindings.total().bytes,
        storage_of(&session, LONG_NAME).bytes + 64
    );
}

#[test]
fn the_number_of_bindings_is_bounded_by_max_nodes() {
    let mut session = Session::new();
    let limits = Limits::new().with_max_nodes(2);
    for name in ["a", "b"] {
        let request = at(&session, "eval", "1");
        let outcome = session.define(name, &request, &mut context(limits));
        assert!(outcome.committed_context_version().is_some(), "{outcome:?}");
    }
    let request = at(&session, "eval", "1");
    let found = error(session.define("c", &request, &mut context(limits)));
    assert_eq!(
        exceeded(&found),
        (
            LimitField::Nodes,
            Some(LimitScope::Value),
            LimitAmount::Required(3)
        )
    );
    assert_eq!((session.version(), session.len()), (2, 2));
    // With the default limits, the same session takes the third.
    bind(&mut session, "c", "eval", "1");
    assert_eq!(session.len(), 3);
}

#[test]
fn a_name_longer_than_max_input_bytes_is_refused() {
    let limits = Limits::new().with_max_input_bytes(63);
    let mut session = Session::new();
    let request = Request::new("eval", "x", "1");
    let found = error(session.define(LONG_NAME, &request, &mut context(limits)));
    // The request reads the name, the operation and the input: 64 + 4 + 1.
    assert_eq!(
        exceeded(&found),
        (LimitField::InputBytes, None, LimitAmount::Required(69))
    );
    assert_eq!((session.version(), session.len()), (0, 0));
    for result in [
        session.get(LONG_NAME, 0, &mut context(limits)).map(|_| ()),
        session
            .remove(LONG_NAME, 0, &mut context(limits))
            .map(|_| ()),
    ] {
        assert_eq!(
            exceeded(&result.unwrap_err()),
            (LimitField::InputBytes, None, LimitAmount::Required(64))
        );
    }
    assert_eq!(session.version(), 0);
}

#[test]
fn resolution_growth_is_bounded_by_the_term_checks() {
    let mut session = Session::new();
    bind(&mut session, "big", "simplify", "(x + 1)^20");
    assert_eq!(value(&mut session, "simplify", "0*(big + big + big)"), "0");
    let total = session.bindings.total();
    let before = state(&session);

    // The least `max_nodes` under which `input` is simplified.
    let nodes = |session: &mut Session, input: &str| {
        (1..200)
            .find(|nodes| {
                let limits = Limits::new().with_max_nodes(*nodes);
                let request = at(session, "simplify", input);
                session
                    .execute(&request, &mut context(limits))
                    .result()
                    .is_ok()
            })
            .unwrap()
    };
    // The same text with an unbound name fits where the one with `big` in it
    // does not, and one node less than each needs is an error of `max_nodes`.
    let unbound = nodes(&mut session, "bag*y + bag*z + bag*t");
    let replaced = nodes(&mut session, "big*y + big*z + big*t");
    assert!(replaced > unbound && unbound > total.nodes);
    let vanishing = nodes(&mut session, "0*(big + big + big)");
    for (input, needed) in [
        ("big*y + big*z + big*t", replaced),
        ("0*(big + big + big)", vanishing),
    ] {
        let request = at(&session, "simplify", input);
        let limits = Limits::new().with_max_nodes(needed - 1);
        let found = error(session.execute(&request, &mut context(limits)));
        assert_eq!(exceeded(&found).0, LimitField::Nodes, "{input}");
    }
    assert_eq!(state(&session), before);
}

#[test]
fn session_get_counts_the_binding_and_the_copy() {
    let mut session = Session::new();
    bind(&mut session, "a", "simplify", "x^2 + 3*x + 1");
    let before = state(&session);
    let nodes = session.bindings.total().nodes;
    let limits = Limits::new().with_max_nodes(2 * nodes - 1);
    let request = at(&session, "session-get", "").with_operand("name", "a");
    let found = error(session.execute(&request, &mut context(limits)));
    assert_eq!(
        exceeded(&found),
        (
            LimitField::Nodes,
            Some(LimitScope::Value),
            LimitAmount::Required(2 * nodes)
        )
    );
    assert_eq!(state(&session), before);
    assert!(session.get("a", 1, &mut context(limits)).unwrap().is_some());
}

#[test]
fn nested_assignments_stop_at_max_depth() {
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let limits = || Limits::new().with_max_work(100_000_000);
            let mut session = Session::new();
            bind(&mut session, "a", "simplify", "x");
            let mut commits = 0;
            let found = loop {
                let before = state(&session);
                let request = at(&session, "simplify", "sqrt(a + 1)");
                let outcome = session.define("a", &request, &mut context(limits()));
                if outcome.committed_context_version().is_some() {
                    commits += 1;
                    let depth = session
                        .bindings
                        .get("a")
                        .unwrap()
                        .as_term()
                        .unwrap()
                        .depth();
                    assert!(depth <= 128, "{commits}: {depth}");
                    continue;
                }
                assert_eq!(state(&session), before);
                break error(outcome);
            };
            // No assignment fails before the one whose value is too deep: each
            // nests two levels more, a power and a sum.
            let (field, scope, amount) = exceeded(&found);
            assert_eq!((field, scope), (LimitField::Depth, None), "{found:?}");
            let LimitAmount::Required(depth) = amount else {
                panic!("an exact depth: {found:?}");
            };
            assert!(depth > 128, "{depth}");
            assert_eq!(commits, 63);
            // The deepest value is read, written and dropped.
            let request = at(&session, "session-get", "").with_operand("name", "a");
            let c = &mut context(limits());
            let outcome = session.execute(&request, c);
            let text = String::from_utf8(serialize(&outcome, c).unwrap()).unwrap();
            assert_eq!(text.matches("sqrt(").count(), commits);
            let Ok(Settled::Value(Answer::Term(term))) = outcome.into_result() else {
                panic!("a term");
            };
            session.clear(session.version(), c).unwrap();
            drop(term);
        })
        .unwrap()
        .join()
        .unwrap();
}

/// Runs `test` on a thread with a stack of 2 MiB.
fn on_a_small_stack(test: fn()) {
    let thread = std::thread::Builder::new().stack_size(2 * 1024 * 1024);
    thread.spawn(test).unwrap().join().unwrap();
}

#[test]
fn stored_functions_stop_at_max_depth() {
    on_a_small_stack(|| {
        let limits = || Limits::new().with_max_work(100_000_000);
        let mut session = Session::new();
        bind(&mut session, "g", "fexpr", "x");
        let mut commits = 0;
        let found = loop {
            let before = state(&session);
            let request = at(&session, "fexpr", "sqrt(g + 1)");
            let outcome = session.define("g", &request, &mut context(limits()));
            if outcome.committed_context_version().is_some() {
                commits += 1;
                continue;
            }
            assert_eq!(state(&session), before);
            break error(outcome);
        };
        assert_eq!(exceeded(&found).0, LimitField::Depth, "{found:?}");
        assert_eq!((commits, found.span()), (63, None));
        assert_eq!(frames(&found), [("session-set", 0)]);

        // A name is no deeper than any other text in its parentheses.
        bind(&mut session, "one", "eval", "1");
        let nested = |open: &str, name: &str, close: &str, count: usize| {
            format!("{}{name}{}", open.repeat(count), close.repeat(count))
        };
        for operation in ["eval", "fexpr", "ineq"] {
            let relation = if operation == "ineq" { " < x" } else { "" };
            let mut run = |name: &str, count: usize| {
                let input = nested("(", name, ")", count) + relation;
                let request = at(&session, operation, &input);
                session.execute(&request, &mut context(limits()))
            };
            for count in [100, 127] {
                assert!(run("one", count).result().is_ok(), "{operation} {count}");
            }
            let found = error(run("one", 128));
            assert_eq!(exceeded(&found).0, LimitField::Depth, "{operation}");
            let written = error(run("1", 128));
            assert_eq!(format!("{found:?}"), format!("{written:?}"), "{operation}");
        }

        // The depth of a value adds to that of the calls around its name, each of
        // which fits with another in its place.
        let calls = |name: &str, count: usize| nested("sqrt(", name, " + 1)", count);
        bind(&mut session, "h", "fexpr", &calls("x", 30));
        for (name, count, fits) in [
            ("x", 60, true),
            ("h", 30, true),
            ("h", 60, false),
            ("g", 0, true),
            ("g", 1, false),
        ] {
            let request = at(&session, "fexpr", &calls(name, count));
            let outcome = session.execute(&request, &mut context(limits()));
            assert_eq!(outcome.result().is_ok(), fits, "{name} {count}");
            if !fits {
                let found = error(outcome);
                assert_eq!(exceeded(&found).0, LimitField::Depth, "{name} {count}");
            }
        }
    });
}

// ---------------------------------------------------------------------------
// The assumptions

/// The request whose value is the scope `x: real`.
const REAL_X: RequestTexts = ("assumptions", "", &[("scope", "x: real")]);

/// The request whose value is the series of the sine at 0, up to the order 5.
const SINE: RequestTexts = ("f-series", "sin(x)", &[("center", "0"), ("order", "5")]);

/// Adds the facts of `text` to the assumptions of `session`.
pub(crate) fn assume(session: &mut Session, text: &str) {
    let request = at(session, "assume", text);
    let outcome = session.execute(&request, &mut fresh());
    assert!(outcome.result().is_ok(), "{text}: {outcome:?}");
    assert_eq!(outcome.committed_context_version(), Some(session.version()));
}

/// The assumptions of `session` as a scope is displayed.
pub(crate) fn assumed(session: &Session) -> String {
    let scope = session.bindings.assumptions();
    scope.format_display(&mut fresh()).unwrap()
}

/// Binds `name` to the value of the request of `texts`, which succeeds.
pub(crate) fn store(session: &mut Session, name: &str, texts: RequestTexts) {
    let request = request(session, texts);
    let outcome = session.define(name, &request, &mut fresh());
    assert!(outcome.result().is_ok(), "{name}: {outcome:?}");
}

/// A session that binds `S` to the scope `x: real`, `T` to a series, `d` to a
/// division and `t` to a term.
pub(crate) fn with_stored_kinds() -> Session {
    let mut session = Session::new();
    store(&mut session, "S", REAL_X);
    store(&mut session, "T", SINE);
    store(&mut session, "d", ("divrem", "x^2", &[("divisor", "x")]));
    store(&mut session, "t", ("simplify", "x + 1", &[]));
    session
}

/// The line of the request of `texts` in `session`, without its kind and the
/// versions.
pub(crate) fn fields_in(session: &mut Session, texts: RequestTexts) -> String {
    let request = request(session, texts);
    after_versions(&run(session, &request))
}

/// The line of the request of `texts` outside a session, as [`fields_in`].
pub(crate) fn fields_outside(texts: RequestTexts) -> String {
    let request = request(&Session::new(), texts);
    after_versions(&line(&execute(&request, &mut fresh())))
}

/// `line` of a value without its kind and the three versions.
pub(crate) fn after_versions(line: &str) -> String {
    let fields: Vec<&str> = line.split('\t').collect();
    assert!(matches!(fields[0], "value" | "answer"), "{line}");
    fields[4..].join("\t")
}

/// The error of the request of `texts` in `session`, which it leaves as it was.
pub(crate) fn refused(session: &mut Session, texts: RequestTexts) -> Error {
    let before = state(session);
    let request = request(session, texts);
    let c = &mut fresh();
    let found = error(session.execute(&request, c));
    assert_eq!(state(session), before, "{texts:?}");
    assert_eq!(c.retained(), Storage::ZERO, "{texts:?}");
    found
}

/// Asserts that `error` is the fault `kind` with a span in the text of the
/// operand that its one frame names.
pub(crate) fn assert_in_text(error: &Error, kind: FaultKind, frame: (&str, u64)) {
    assert_eq!(error.kind(), ErrorKind::Fault(kind), "{error:?}");
    assert!(error.span().is_some(), "{error:?}");
    assert_eq!(frames(error), [frame], "{error:?}");
}

#[test]
fn assume_merges_replaces_and_clears() {
    const REPLACE: &[(&str, &str)] = &[("mode", "replace")];
    for (held, input, operands, expected) in [
        ("", "x: positive", &[][..], "x: positive"),
        ("x: real", "y: integer", &[], "x: real, y: integer"),
        ("x: real", "-", &[], "x: real"),
        ("x: real", "x: real", &[], "x: real"),
        ("x: real", "x: complex&!real", REPLACE, "x: !real"),
        ("x: real", "-", REPLACE, "-"),
        ("", "x: complex&!real", &[], "x: !real"),
        ("", "-", &[], "-"),
        // White space around the hyphen and the mode is skipped.
        ("x: real", " -\t", &[("mode", " replace\n")], "-"),
        (
            "x: real",
            "x: !zero",
            &[("mode", "merge")],
            "x: real, x: nonzero",
        ),
    ] {
        let mut session = Session::new();
        if !held.is_empty() {
            assume(&mut session, held);
        }
        let version = session.version();
        let request = request(&session, ("assume", input, operands));
        let next = version + 1;
        assert_eq!(
            run(&mut session, &request),
            format!("committed\t0\t{version}\t0\t{next}\tassumption-scope\t{expected}\t-\t-"),
            "{input}"
        );
        assert_eq!(session.version(), next);
        assert_eq!(assumed(&session), expected);
        assert_total(&session, &[]);
    }
}

#[test]
fn assume_reads_a_stored_scope() {
    let mut session = with_stored_kinds();
    assume(&mut session, "y: integer");
    assume(&mut session, "S");
    assert_eq!(assumed(&session), "x: real, y: integer");
    let replace = ("assume", " S ", &[("mode", "replace")][..]);
    let request = request(&session, replace);
    assert!(session.execute(&request, &mut fresh()).result().is_ok());
    assert_eq!(assumed(&session), "x: real");
    // The scope is copied, and its binding stays.
    assert_total(&session, &["S", "T", "d", "t"]);

    let found = refused(&mut session, ("assume", "n", &[]));
    assert_fault(&found, FaultKind::UnknownSymbol, &[("assume", 0)]);
    let found = refused(&mut session, ("assume", "d", &[]));
    assert_fault(&found, FaultKind::Unsupported, &[("assume", 0)]);
}

#[test]
fn a_binding_and_an_assumption_of_one_name_are_apart() {
    let mut session = Session::new();
    bind(&mut session, "x", "eval", "2");
    // The name in a fact is a symbol, also when a value is bound to it.
    assume(&mut session, "x: negative");
    assert_eq!(assumed(&session), "x: negative");
    assert_eq!(value(&mut session, "eval", "x"), "2");
    bind(&mut session, "x", "eval", "3");
    assert_eq!(assumed(&session), "x: negative");
    assert_total(&session, &["x"]);
}

#[test]
fn the_errors_of_assume_have_their_frames_and_spans() {
    let mut session = Session::new();
    assume(&mut session, "x: positive");
    // The text contradicts itself, or is no scope.
    let found = refused(&mut session, ("assume", "y: real&!real", &[]));
    assert_in_text(&found, FaultKind::ContradictoryAssumptions, ("assume", 0));
    let found = refused(&mut session, ("assume", "x: prime", &[]));
    assert_in_text(&found, FaultKind::Syntax, ("assume", 0));
    // The text contradicts the session, which has no place in it.
    let found = refused(&mut session, ("assume", "x: negative", &[]));
    assert_fault(
        &found,
        FaultKind::ContradictoryAssumptions,
        &[("assume", 0)],
    );
    // The mode comes after the input and before the merge.
    for (input, mode, span) in [
        ("x: real", "drop", (0, 4)),
        ("x: negative", " drop ", (1, 5)),
        ("-", "", (0, 0)),
        ("-", "Replace", (0, 7)),
    ] {
        let found = refused(&mut session, ("assume", input, &[("mode", mode)]));
        assert_in_text(&found, FaultKind::Syntax, ("assume", 1));
        assert_eq!(found.span(), Span::new(span.0, span.1), "{mode:?}");
    }
    let found = refused(&mut session, ("assume", "x: prime", &[("mode", "drop")]));
    assert_in_text(&found, FaultKind::Syntax, ("assume", 0));
}

// The parser checks the length of an input without an operand table. The two
// inputs of `assume` that it does not read fail as those that it does.
#[test]
fn every_input_of_assume_is_checked_against_its_limit() {
    let mut session = with_stored_kinds();
    let before = state(&session);
    for input in ["-", "S", " S ", "x: real", "n"] {
        let bytes = input.len() as u64;
        let limits = Limits::new().with_max_input_bytes(bytes - 1);
        let request = at(&session, "assume", input);
        let found = error(session.execute(&request, &mut context(limits)));
        let amount = LimitAmount::Required(bytes);
        assert_eq!(exceeded(&found), (LimitField::InputBytes, None, amount));
        assert_eq!(found.span(), Span::new(0, input.len()));
        assert_eq!(frames(&found), [("assume", 0)]);
        // With a table the sum of the texts is checked before any is read.
        let request = request.with_operand("mode", "");
        let found = error(session.execute(&request, &mut context(limits)));
        assert_eq!(exceeded(&found), (LimitField::InputBytes, None, amount));
        assert_eq!((found.span(), frames(&found).len()), (None, 0));
    }
    assert_eq!(state(&session), before);
}

#[test]
fn assume_of_another_version_is_stale() {
    let mut session = Session::new();
    assume(&mut session, "x: real");
    let before = state(&session);
    for version in [0, 2] {
        let request = at(&session, "assume", "y: real").with_context_version(version);
        let found = error(session.execute(&request, &mut fresh()));
        assert_fault(&found, FaultKind::StaleEnvironment, &[]);
        assert_eq!(state(&session), before);
    }
}

// Step 8 holds the assumptions that the session gives up beside the new ones,
// so no request reaches a storage failure at step 9; the commit is called here
// by itself.
#[test]
fn assume_at_the_last_version_is_internal_before_storage() {
    let mut session = Session::new();
    assume(&mut session, "x: real");
    let scope = crate::syntax::parse_scope("x: real, y: real", &mut fresh()).unwrap();
    assert_eq!(scope.storage(), Storage::new(3, 12));
    let commit = |session: &mut Session, limits: Limits| {
        session.commit(super::Change::Assume(scope.clone()), &context(limits))
    };
    let tight = Limits::new().with_max_storage_bytes(11);
    session.version = u64::MAX - 1;
    let before = state(&session);
    let found = commit(&mut session, tight).unwrap_err();
    assert_eq!(
        exceeded(&found),
        (
            LimitField::StorageBytes,
            Some(LimitScope::Value),
            LimitAmount::Required(12)
        )
    );
    assert!(found.frames().is_empty());
    assert_eq!(state(&session), before);

    session.version = u64::MAX;
    let before = state(&session);
    let found = commit(&mut session, tight).unwrap_err();
    assert_fault(&found, FaultKind::Internal, &[]);
    let found = refused(&mut session, ("assume", "y: real", &[]));
    assert_fault(&found, FaultKind::Internal, &[]);
    assert_eq!(state(&session), before);

    session.version = u64::MAX - 1;
    assert_eq!(commit(&mut session, Limits::new()).unwrap(), u64::MAX);
    assert_eq!(assumed(&session), "x: real, y: real");
}

#[test]
fn assumptions_gives_the_session_or_the_written_scopes() {
    for (held, scopes, expected) in [
        ("-", &[][..], "-"),
        ("x: real, y: integer", &[], "x: real, y: integer"),
        // The scopes of the request stand alone.
        ("y: real", &["x: positive"], "x: positive"),
        ("y: real", &["S", "x: positive"], "x: positive"),
        ("y: real", &["x: complex&!real"], "x: !real"),
        ("y: real", &["-"], "-"),
        (
            "x: negative",
            &["x: positive", " - ", "z: zero"],
            "x: positive, z: zero",
        ),
    ] {
        let mut session = with_stored_kinds();
        assume(&mut session, held);
        let before = state(&session);
        // The input and the variable are not read.
        let mut request = Request::new("assumptions", "2 +", "(").with_context_version(before.0);
        for scope in scopes {
            request = request.with_operand("scope", scope);
        }
        for _ in 0..2 {
            let c = &mut fresh();
            let outcome = session.execute(&request, c);
            assert_eq!(outcome.committed_context_version(), None);
            assert_eq!(c.retained(), Storage::ZERO);
            assert_eq!(
                line(&outcome),
                format!(
                    "answer\t0\t{}\t0\tassumption-scope\t{expected}\t-\t-",
                    before.0
                )
            );
            assert_eq!(state(&session), before);
        }
    }
}

#[test]
fn the_errors_of_assumptions_name_their_entry() {
    let mut session = with_stored_kinds();
    let mut refused = |scopes: &[&str]| {
        let operands: Vec<(&str, &str)> = scopes.iter().map(|text| ("scope", *text)).collect();
        refused(&mut session, ("assumptions", "", &operands))
    };
    let found = refused(&["x: weird"]);
    assert_in_text(&found, FaultKind::Syntax, ("assumptions", 1));
    let contradictory = FaultKind::ContradictoryAssumptions;
    let found = refused(&["x: real", "x: !real"]);
    assert_fault(&found, contradictory, &[("assumptions", 2)]);
    let found = refused(&["y: real", "S", "x: !real", "-"]);
    assert_fault(&found, contradictory, &[("assumptions", 3)]);
    let found = refused(&["n"]);
    assert_fault(&found, FaultKind::UnknownSymbol, &[("assumptions", 1)]);
    let found = refused(&["S", "d"]);
    assert_fault(&found, FaultKind::Unsupported, &[("assumptions", 2)]);
    // Every scope is read before the first two are merged.
    let found = refused(&["x: real", "x: !real", "n"]);
    assert_fault(&found, FaultKind::UnknownSymbol, &[("assumptions", 3)]);
}

#[test]
fn session_set_stores_the_value_of_a_read_only_session_operation() {
    let mut session = Session::new();
    assume(&mut session, "y: real");
    let request = Request::new("assumptions", "", "")
        .with_operand("scope", "x: real")
        .with_context_version(1);
    let set = Request::new("session-set", "", "")
        .with_operand("name", "S")
        .with_operand("operation", "assumptions")
        .with_operand("scope", "x: real")
        .with_context_version(1);
    let mut defined = copy_of(&session);
    let expected = "committed\t0\t1\t0\t2\tassumption-scope\tx: real\t-\t-";
    assert_eq!(run(&mut session, &set), expected);
    assert_eq!(line(&defined.define("S", &request, &mut fresh())), expected);
    assert_eq!(state(&defined), state(&session));
    assert_eq!(
        fields_in(&mut session, ("session-get", "", &[("name", "S")])),
        "assumption-scope\tx: real\t-\t-"
    );
    // The errors have the frame of `session-set` at the entry of its table.
    let found = error(
        session.define(
            "S",
            &request
                .clone()
                .with_operand("scope", "n")
                .with_context_version(2),
            &mut fresh(),
        ),
    );
    assert_fault(&found, FaultKind::UnknownSymbol, &[("session-set", 4)]);

    // The names are those before the commit.
    let mut session = Session::new();
    bind(&mut session, "a", "eval", "1");
    store(&mut session, "v", ("session-vars", "", &[]));
    assert_eq!(
        fields_in(&mut session, ("session-get", "", &[("name", "v")])),
        "list\tlist(\"a\")\t-\t-"
    );
    assert_total(&session, &["a", "v"]);
    let operands = &[("name", "v"), ("operation", "session-get")];
    let found = refused(&mut session, ("session-set", "", operands));
    assert_fault(&found, FaultKind::Unsupported, &[("session-set", 2)]);
}

#[test]
fn a_request_uses_the_assumptions_of_its_session() {
    let mut session = Session::new();
    assume(&mut session, "x: positive");
    let found = fields_in(&mut session, ("f-refine", "sqrt(x^2)", &[]));
    let positive = &[("scope", "x: positive")];
    assert_eq!(found, fields_outside(("f-refine", "sqrt(x^2)", positive)));
    let fields: Vec<&str> = found.split('\t').collect();
    assert_eq!((fields[1], fields[3]), ("x", "x: positive"));
    // A scope that the request writes is merged with them.
    let mut session = Session::new();
    assume(&mut session, "x: real");
    assert_eq!(
        fields_in(&mut session, ("f-refine", "sqrt(x^2)", positive)),
        found
    );
    // The value of `y` must be real, which becomes a condition on `x`.
    let mut session = Session::new();
    assume(&mut session, "y: real");
    let found = fields_in(&mut session, ("f-subs", "y", &[("binding", "y = x")]));
    let written = &[("scope", "y: real"), ("binding", "y = x")];
    assert_eq!(found, fields_outside(("f-subs", "y", written)));
    let fields: Vec<&str> = found.split('\t').collect();
    assert_eq!(fields[1], "x");
    assert!(fields[2].contains('x'), "{found}");

    let mut session = Session::new();
    assume(&mut session, "x: positive");
    let found = refused(&mut session, ("f-refine", "x", &[("scope", "x: negative")]));
    assert_fault(
        &found,
        FaultKind::ContradictoryAssumptions,
        &[("f-refine", 1)],
    );
}

/// A request of each operation with an optional `scope`, without it.
const WITHOUT_SCOPE: [RequestTexts; 7] = [
    ("fexpr", "sqrt(x^2)", &[]),
    ("f-refine", "sqrt(x^2)", &[]),
    ("ask", "x^2", &[("property", "nonnegative")]),
    ("f-ask", "x^2", &[("property", "nonnegative")]),
    ("f-diff", "sin(x)", &[]),
    ("f-series", "exp(x)", &[("center", "0"), ("order", "3")]),
    ("f-subs", "x + y", &[("binding", "x = 2")]),
];

#[test]
fn an_omitted_scope_is_that_of_the_session() {
    for (operation, input, operands) in WITHOUT_SCOPE {
        let mut session = Session::new();
        let without = fields_in(&mut session, (operation, input, operands));
        assume(&mut session, "x: real");
        let omitted = fields_in(&mut session, (operation, input, operands));
        let mut written = operands.to_vec();
        written.push(("scope", "x: real"));
        let texts = (operation, input, &written[..]);
        assert_eq!(omitted, fields_in(&mut session, texts), "{operation}");
        assert_eq!(omitted, fields_outside(texts), "{operation}");
        // The replaced symbol leaves the scope of `f-subs` with its fact.
        assert_eq!(omitted != without, operation != "f-subs", "{operation}");
    }
}

#[test]
fn approx_checks_the_assumptions_that_it_needs() {
    let none: &[(&str, &str)] = &[("precision", "53"), ("scope", "-")];
    let at_two: &[(&str, &str)] = &[("precision", "53"), ("scope", "-"), ("binding", "x = 2")];
    let outside = |found: &Error| assert_fault(found, FaultKind::OutsideDomain, &[("approx", 0)]);
    let mut session = Session::new();
    assume(&mut session, "x: negative");
    outside(&refused(&mut session, ("approx", "x", at_two)));
    // A value that the request gives is checked, whether the input holds the
    // symbol or not.
    outside(&refused(&mut session, ("approx", "3", at_two)));

    // A symbol without a value in the request is left out, and the line does
    // not show the assumptions.
    let mut session = Session::new();
    assume(&mut session, "y: positive");
    let root = ("approx", "sqrt(2)", none);
    assert_eq!(fields_in(&mut session, root), fields_outside(root));
    // The evaluation itself needs a value for a symbol that it comes to.
    let with_y = ("approx", "x + y", at_two);
    let found = refused(&mut session, with_y);
    assert_fault(&found, FaultKind::UnknownSymbol, &[("approx", 0)]);
    // All that the request itself writes is checked, as without a session.
    let written = [("precision", "53"), ("scope", "y: real")];
    let found = refused(&mut session, ("approx", "sqrt(2)", &written));
    assert_fault(&found, FaultKind::UnknownSymbol, &[("approx", 0)]);
    // It comes neither to a symbol that cancels nor to one in a branch that it
    // does not take.
    let cancelled = ("approx", "y - y + 1", none);
    assert_eq!(
        fields_in(&mut session, cancelled),
        fields_outside(cancelled)
    );
    let branches = ("approx", "piecewise(x > 0, x, y)", at_two);
    assert_eq!(
        fields_outside(branches),
        fields_outside(("approx", "2", none))
    );
    assert_eq!(fields_in(&mut session, branches), fields_outside(branches));
    // The same fact in the request needs a value there.
    let written = [
        ("precision", "53"),
        ("scope", "y: positive"),
        ("binding", "x = 2"),
    ];
    let found = refused(&mut session, ("approx", branches.1, &written));
    assert_fault(&found, FaultKind::UnknownSymbol, &[("approx", 0)]);

    // Of two facts of the session, the one about the symbol with a value is
    // checked, before the evaluation comes to the other symbol.
    let mut session = Session::new();
    assume(&mut session, "a: positive, x: negative");
    for input in ["a + x", "x + 0/a"] {
        outside(&refused(&mut session, ("approx", input, at_two)));
    }

    // A name that the session binds is replaced before anything is checked.
    let mut session = Session::new();
    bind(&mut session, "x", "eval", "2");
    assume(&mut session, "x: negative");
    assert_eq!(
        fields_in(&mut session, ("approx", "x", none)),
        fields_outside(("approx", "2", none))
    );
}

#[test]
fn a_stored_value_keeps_its_scope() {
    let mut session = Session::new();
    assume(&mut session, "x: positive");
    store(&mut session, "f", ("fexpr", "x", &[]));
    let read: RequestTexts = ("session-get", "", &[("name", "f")]);
    let stored = fields_in(&mut session, read);
    assert!(stored.ends_with("\tx: positive"), "{stored}");
    let clear = request(&session, ("assume", "-", &[("mode", "replace")]));
    assert!(session.execute(&clear, &mut fresh()).result().is_ok());
    assert_eq!(assumed(&session), "-");
    assert_eq!(fields_in(&mut session, read), stored);
}

#[test]
fn an_operation_without_a_scope_ignores_the_assumptions() {
    let requests: [RequestTexts; 2] = [
        ("roots", "x^2 - 2", &[]),
        ("divrem", "x^2", &[("divisor", "x - 1")]),
    ];
    for texts in requests {
        let work = |session: &mut Session| {
            let request = request(session, texts);
            let c = &mut fresh();
            let line = line(&session.execute(&request, c));
            (after_versions(&line), c.work_used())
        };
        let mut session = Session::new();
        let without = work(&mut session);
        assume(&mut session, "x: positive");
        assert_eq!(work(&mut session), without);
    }
}

#[test]
fn a_substituted_value_outside_the_assumptions_fails() {
    let mut session = Session::new();
    assume(&mut session, "x: positive");
    let found = refused(&mut session, ("f-subs", "x", &[("binding", "x = -1")]));
    assert_fault(&found, FaultKind::OutsideDomain, &[("f-subs", 0)]);
    let written = &[("scope", "x: positive"), ("binding", "x = -1")];
    let request = request(&Session::new(), ("f-subs", "x", written));
    let outside = error(execute(&request, &mut fresh()));
    assert_fault(&outside, FaultKind::OutsideDomain, &[("f-subs", 0)]);
}

// The operations with a scope read all their operands, then merge the scope
// with the assumptions of the session, then compute.
#[test]
fn a_scope_meets_the_session_after_every_operand() {
    let mut session = Session::new();
    assume(&mut session, "x: positive");
    let scope = ("scope", "x: negative");
    let precision = ("precision", "53");
    let later: [(RequestTexts, FaultKind, u64); 4] = [
        (
            ("f-diff", "x", &[scope, ("order", "1/2")]),
            FaultKind::OutsideDomain,
            2,
        ),
        (
            ("f-series", "x", &[scope, ("center", "0"), ("order", "1/2")]),
            FaultKind::OutsideDomain,
            3,
        ),
        (
            ("f-subs", "x", &[scope, ("binding", "x")]),
            FaultKind::InvalidBinding,
            2,
        ),
        (
            ("approx", "x", &[precision, scope, ("binding", "x")]),
            FaultKind::InvalidBinding,
            3,
        ),
    ];
    for (texts, kind, index) in later {
        let found = refused(&mut session, texts);
        assert_eq!(found.kind(), ErrorKind::Fault(kind), "{found:?}");
        assert_eq!(frames(&found), [(texts.0, index)]);
    }
    let merged: [(RequestTexts, u64); 6] = [
        (("f-diff", "x", &[scope]), 1),
        (("f-subs", "x", &[scope, ("binding", "x = 2")]), 1),
        (
            ("approx", "x", &[precision, scope, ("binding", "x = 2")]),
            2,
        ),
        // The input is not computed before the merge.
        (("fexpr", "0^(-1)", &[scope]), 1),
        (("approx", "0^(-1)", &[precision, scope]), 2),
        (("ask", "x", &[("property", "real"), scope]), 2),
    ];
    for (texts, index) in merged {
        let found = refused(&mut session, texts);
        assert_fault(
            &found,
            FaultKind::ContradictoryAssumptions,
            &[(texts.0, index)],
        );
    }
}

#[test]
fn clearing_keeps_the_assumptions() {
    let clear: [fn(&mut Session); 4] = [
        |session| {
            let request = at(session, "session-clear", "");
            assert!(session.execute(&request, &mut fresh()).result().is_ok());
        },
        |session| {
            let request = at(session, "session-clear", "").with_operand("name", "a");
            assert!(session.execute(&request, &mut fresh()).result().is_ok());
        },
        |session| {
            assert!(
                session
                    .remove("a", session.version(), &mut fresh())
                    .unwrap()
            )
        },
        |session| assert_eq!(session.clear(session.version(), &mut fresh()).unwrap(), 1),
    ];
    for clear in clear {
        let mut session = Session::new();
        bind(&mut session, "a", "eval", "1/3");
        assume(&mut session, "x: positive, y: real");
        let version = session.version();
        clear(&mut session);
        assert_eq!(session.version(), version + 1);
        assert_eq!(assumed(&session), "x: positive, y: real");
        // Only the bindings are counted, and only the assumptions retained.
        assert_eq!((session.len(), session.is_empty()), (0, true));
        assert_eq!(session.bindings.total(), Storage::new(3, 12));
        assert!(
            session
                .list_names(version + 1, &mut fresh())
                .unwrap()
                .is_empty()
        );
    }
}

#[test]
fn assumptions_share_the_storage_pool() {
    let limits = |bytes| Limits::new().with_max_storage_bytes(bytes);
    let required = |bytes| {
        let amount = LimitAmount::Required(bytes);
        (LimitField::StorageBytes, Some(LimitScope::Value), amount)
    };
    // The scope of two symbols costs 12 bytes, which fill the session.
    let mut session = Session::new();
    let fill = at(&session, "assume", "x: real, y: real");
    let found = error(session.execute(&fill, &mut context(limits(11))));
    assert_eq!(exceeded(&found), required(12));
    assert_eq!(frames(&found), [("assume", 0)]);
    assert_eq!(
        (session.version(), session.bindings.total()),
        (0, Storage::ZERO)
    );
    let outcome = session.execute(&fill, &mut context(limits(12)));
    assert_eq!(outcome.committed_context_version(), Some(1));
    assert_eq!(session.bindings.total(), Storage::new(3, 12));

    // Fewer facts stand beside the old ones until the commit.
    let before = state(&session);
    let fewer = request(&session, ("assume", "x: real", &[("mode", "replace")]));
    let found = error(session.execute(&fewer, &mut context(limits(12))));
    assert_eq!(exceeded(&found), required(12 + 10));
    assert_eq!(frames(&found), [("assume", 0)]);
    assert_eq!(state(&session), before);
    let outcome = session.execute(&fewer, &mut context(limits(12 + 10)));
    assert_eq!(outcome.committed_context_version(), Some(2));

    // A binding counts beside the assumptions.
    let before = state(&session);
    let set = at(&session, "eval", "2");
    let least = {
        let mut session = copy_of(&session);
        store(&mut session, "a", ("eval", "2", &[]));
        session.bindings.total().bytes
    };
    let found = error(session.define("a", &set, &mut context(limits(least - 1))));
    assert_eq!(exceeded(&found), required(least));
    assert_eq!(state(&session), before);
    let outcome = session.define("a", &set, &mut context(limits(least)));
    assert_eq!(outcome.committed_context_version(), Some(3));
    assert_total(&session, &["a"]);
}

#[test]
fn a_session_without_assumptions_counts_none() {
    let mut session = Session::new();
    assume(&mut session, "-");
    assert_eq!(session.bindings.total(), Storage::ZERO);
    bind(&mut session, "a", "eval", "1");
    let total = session.bindings.total();
    assert_eq!(
        total,
        storage_of(&session, "a").saturating_add(Storage::new(0, 1))
    );
    assume(&mut session, "x: real");
    let more = total.saturating_add(Storage::new(2, 10));
    assert_eq!(session.bindings.total(), more);
    let clear = request(&session, ("assume", "-", &[("mode", "replace")]));
    assert!(session.execute(&clear, &mut fresh()).result().is_ok());
    assert_eq!(session.bindings.total(), total);
}

#[test]
fn a_refused_assumption_changes_nothing() {
    let mut session = with_stored_kinds();
    assume(&mut session, "x: real, y: real");
    let before = state(&session);
    let held = session.bindings.total();
    let requests: [(RequestTexts, u64); 4] = [
        // The session, then a copy of its assumptions, or the merge.
        (("assumptions", "", &[]), 12),
        (("assume", "-", &[]), 12),
        (("assume", "z: real", &[]), 14),
        (("assume", "S", &[("mode", "replace")]), 10),
    ];
    for (texts, bytes) in requests {
        let request = request(&session, texts);
        let limits = Limits::new().with_max_storage_bytes(held.bytes + bytes - 1);
        let c = &mut context(limits);
        let found = error(session.execute(&request, c));
        let amount = LimitAmount::Required(held.bytes + bytes);
        assert_eq!(
            exceeded(&found),
            (LimitField::StorageBytes, Some(LimitScope::Value), amount),
            "{texts:?}"
        );
        assert_eq!(frames(&found), [(texts.0, 0)]);
        assert_eq!(c.retained(), Storage::ZERO);
        assert_eq!(state(&session), before);
    }
}

// An answer without facts still has the storage of a scope, next to what the
// session holds, however the scope is written.
#[test]
fn a_scope_without_facts_needs_its_storage() {
    let mut session = with_stored_kinds();
    let written: RequestTexts = ("assumptions", "", &[("scope", " - ")]);
    let read: RequestTexts = ("assumptions", "", &[("scope", "x: complex")]);
    for held in ["", "x: real"] {
        if !held.is_empty() {
            assume(&mut session, held);
        }
        let held = session.bindings.total();
        for texts in [written, read] {
            let request = request(&session, texts);
            let fits = Limits::new()
                .with_max_nodes(held.nodes + 1)
                .with_max_storage_bytes(held.bytes + 8);
            let c = &mut context(fits);
            assert!(session.execute(&request, c).result().is_ok(), "{texts:?}");
            for (limits, field, amount) in [
                (
                    fits.with_max_nodes(held.nodes),
                    LimitField::Nodes,
                    held.nodes + 1,
                ),
                (
                    fits.with_max_storage_bytes(held.bytes + 7),
                    LimitField::StorageBytes,
                    held.bytes + 8,
                ),
            ] {
                let found = error(session.execute(&request, &mut context(limits)));
                let amount = LimitAmount::Required(amount);
                assert_eq!(exceeded(&found), (field, Some(LimitScope::Value), amount));
                assert_eq!(frames(&found), [("assumptions", 1)], "{texts:?}");
            }
        }
    }
}

// The display of every scope is read back by `assume` and by the role `scope`
// of `assumptions`: one for each set of facts that a symbol can have, one with
// a symbol for each of them, and the one without facts.
#[test]
fn every_mask_reads_back_from_its_display() {
    let c = &mut fresh();
    let masks: Vec<u8> = (0..=63)
        .filter(|mask| Assumptions::mask_basis(*mask).is_some())
        .collect();
    assert_eq!(masks.len(), 26);
    let mut entries: Vec<Vec<(String, u8)>> = masks
        .iter()
        .map(|mask| vec![(String::from("x"), *mask)])
        .collect();
    entries.push(
        masks
            .iter()
            .map(|mask| (format!("x{mask}"), *mask))
            .collect(),
    );
    entries.push(Vec::new());
    for entries in entries {
        let scope = Assumptions::from_entries(&entries, c).unwrap();
        let text = scope.format_display(c).unwrap();
        let mut session = Session::new();
        assume(&mut session, &text);
        assert_eq!(session.bindings.assumptions(), &scope, "{text}");
        let read = request(&session, ("assumptions", "", &[("scope", text.as_str())]));
        let outcome = session.execute(&read, c);
        let Ok(Settled::Value(Answer::AssumptionScope(found))) = outcome.result() else {
            panic!("{text}: {outcome:?}");
        };
        assert_eq!(found, &scope, "{text}");
    }
}

/// What the requests on the assumptions and on names charge: the version,
/// one unit for each entry of the table, one more for each byte of a name, a
/// hyphen or a mode and one for each of those texts, one for each node and byte
/// of a scope that is copied, and one for a merge and for each symbol of it.
#[test]
fn the_charges_of_the_assumptions_are_exact() {
    let work = |session: &Session, texts: RequestTexts| {
        let mut session = copy_of(session);
        let request = request(&session, texts);
        let c = &mut fresh();
        let outcome = session.execute(&request, c);
        assert!(outcome.result().is_ok(), "{outcome:?}");
        c.work_used()
    };
    let empty = Session::new();
    // A scope without facts costs 1 node and 8 bytes, and `x: real` 2 and 10.
    assert_eq!(work(&empty, ("assume", "-", &[])), 1 + 2 + 9);
    let merge = ("assume", "-", &[("mode", "merge")][..]);
    assert_eq!(work(&empty, merge), 1 + 1 + 2 + 6 + 9);
    assert_eq!(work(&empty, ("assumptions", "", &[])), 1 + 9);
    let hyphen = ("assumptions", "", &[("scope", " - ")][..]);
    assert_eq!(work(&empty, hyphen), 1 + 1 + 2);

    let mut session = with_stored_kinds();
    assert_eq!(work(&session, ("assume", " S ", &[])), 1 + 2 + 12 + 12);
    let name = ("assumptions", "", &[("scope", "S")][..]);
    assert_eq!(work(&session, name), 1 + 1 + 2 + 12);
    let twice = ("assumptions", "", &[("scope", "S"), ("scope", "S")][..]);
    assert_eq!(work(&session, twice), 1 + 2 + 2 * (2 + 12) + 2);
    let plain = work(&session, ("fexpr", "2", &[]));
    let approx: RequestTexts = ("approx", "2", &[("precision", "16"), ("scope", "-")]);
    let approx_plain = work(&session, approx);
    assume(&mut session, "x: real, y: real");
    // The merge visits two symbols.
    assert_eq!(work(&session, ("fexpr", "2", &[])), plain + 1 + 2);
    let replace = ("assume", "S", &[("mode", "replace")][..]);
    assert_eq!(work(&session, replace), 1 + 1 + 2 + 12 + 8 + 12);
    assert_eq!(work(&session, ("assume", "S", &[])), 1 + 2 + 12 + 3 + 15);
    assert!(work(&session, approx) > approx_plain + 1 + 2);

    // Each operation merges once: with one fact in the session this costs as much
    // as the same fact in a named scope, but for the entry, the name and the copy.
    let named = with_stored_kinds();
    let mut assumed = with_stored_kinds();
    assume(&mut assumed, "x: real");
    for (operation, input, operands) in WITHOUT_SCOPE {
        let mut written = operands.to_vec();
        written.push(("scope", "S"));
        let omitted = work(&assumed, (operation, input, operands));
        let written = work(&named, (operation, input, &written));
        assert_eq!(omitted - (1 + 1), written - (1 + 2 + 12), "{operation}");
    }

    // The coefficient of a series copies its scope: `y: real` costs one node and
    // two bytes more than no facts.
    let coefficient: RequestTexts = ("series-coeff", "T", &[("power", "3")]);
    let mut session = Session::new();
    store(&mut session, "T", SINE);
    let plain = work(&session, coefficient);
    let operands = &[("center", "0"), ("order", "5"), ("scope", "y: real")];
    store(&mut session, "T", ("f-series", "sin(x)", operands));
    assert_eq!(work(&session, coefficient), plain + 1 + 2);
}

/// How often each operand index is the one of the error when the request of
/// `texts` has less work than it needs, over every such `max_work`.
fn stopped_at(session: &Session, texts: RequestTexts) -> BTreeMap<u64, u64> {
    let request = request(session, texts);
    let c = &mut fresh();
    assert!(copy_of(session).execute(&request, c).result().is_ok());
    let mut counts = BTreeMap::new();
    for max_work in 1..c.work_used() {
        let c = &mut context(Limits::new().with_max_work(max_work));
        let found = error(copy_of(session).execute(&request, c));
        // The variable and a required role have no frame.
        if let [(name, index)] = frames(&found)[..] {
            assert_eq!(name, texts.0);
            *counts.entry(index).or_insert(0) += 1;
        }
    }
    counts
}

#[test]
fn a_merge_that_is_stopped_names_the_written_scope() {
    let without = Session::new();
    let mut session = Session::new();
    assume(&mut session, "x: positive");
    // The operand of the scope, or 0 without one, and the work of the merge.
    let requests: [(RequestTexts, u64, u64); 3] = [
        (("fexpr", "2", &[]), 0, 1 + 1),
        (("fexpr", "2", &[("scope", "y: real")]), 1, 1 + 2),
        (
            ("approx", "2", &[("precision", "16"), ("scope", "-")]),
            2,
            1 + 1,
        ),
    ];
    for (texts, index, merge) in requests {
        let plain = stopped_at(&without, texts);
        let merged = stopped_at(&session, texts);
        assert!(plain.keys().eq(merged.keys()), "{texts:?}: {merged:?}");
        assert_eq!(merged[&index], plain[&index] + merge, "{texts:?}");
    }
}

// ---------------------------------------------------------------------------
// Operands that are one name

#[test]
fn a_coefficient_of_a_stored_series_can_be_stored() {
    let mut session = with_stored_kinds();
    let version = session.version();
    let operands = &[("name", "c"), ("operation", "series-coeff"), ("power", "3")];
    let request = request(&session, ("session-set", "T", operands));
    let outcome = session.execute(&request, &mut fresh());
    assert_eq!(outcome.committed_context_version(), Some(version + 1));
    let read = fields_in(&mut session, ("session-get", "", &[("name", "c")]));
    let fields: Vec<&str> = read.split('\t').collect();
    assert_eq!(fields[..2], ["function-value", "-1/6"]);
}

#[test]
fn a_coefficient_is_that_of_a_power_below_the_order() {
    let mut session = with_stored_kinds();
    store(&mut session, "k", ("eval", "3", &[]));
    for (power, expected) in [
        ("1", "1"),
        ("3", "-1/6"),
        ("k", "-1/6"),
        ("0", "0"),
        ("2", "0"),
        ("4", "0"),
        ("-2", "0"),
    ] {
        let found = fields_in(&mut session, ("series-coeff", " T ", &[("power", power)]));
        let fields: Vec<&str> = found.split('\t').collect();
        assert_eq!(fields[..2], ["function-value", expected], "{power}");
    }
    for (power, kind, index) in [
        ("5", FaultKind::Unsupported, 0),
        ("9", FaultKind::Unsupported, 0),
        ("1/2", FaultKind::OutsideDomain, 1),
        ("x", FaultKind::OutsideDomain, 1),
    ] {
        let found = refused(&mut session, ("series-coeff", "T", &[("power", power)]));
        assert_fault(&found, kind, &[("series-coeff", index)]);
    }
    // The order can be that of the lowest term and more, or 0.
    let to_zero = [("center", "0"), ("order", "0")];
    store(&mut session, "V", ("f-series", "1/x", &to_zero));
    let lowest = fields_in(&mut session, ("series-coeff", "V", &[("power", "-1")]));
    assert!(lowest.starts_with("function-value\t1\t"), "{lowest}");
    let found = refused(&mut session, ("series-coeff", "V", &[("power", "0")]));
    assert_fault(&found, FaultKind::Unsupported, &[("series-coeff", 0)]);

    // The magnitude of the power is limited, on both sides of zero, before it is
    // compared with the order.
    let width = crate::functions::MAX_SERIES_POWER;
    let beyond = width + 1;
    for power in [beyond.to_string(), format!("-{beyond}")] {
        let request = request(&session, ("series-coeff", "T", &[("power", &power)]));
        for limits in [Limits::new(), Limits::new().with_max_exponent(u64::MAX)] {
            let found = error(session.execute(&request, &mut context(limits)));
            let field = LimitField::Exponent;
            let amount = LimitAmount::Required(beyond);
            assert_eq!(exceeded(&found), (field, None, amount));
            let allowed = found.exceeded().unwrap().allowed();
            assert_eq!(allowed, limits.get(field).min(width));
            assert_eq!(frames(&found), [("series-coeff", 1)]);
        }
    }
    let found = refused(&mut session, ("series-coeff", "T", &[("power", "10^25")]));
    let amount = LimitAmount::Bound(u64::MAX);
    assert_eq!(exceeded(&found), (LimitField::Exponent, None, amount));
    assert_eq!(frames(&found), [("series-coeff", 1)]);

    // An expansion that was not computed has no coefficient of any power.
    let unevaluated = [("center", "0"), ("order", "3")];
    store(&mut session, "U", ("f-series", "log(x)", &unevaluated));
    let found = refused(&mut session, ("series-coeff", "U", &[("power", "0")]));
    assert_fault(&found, FaultKind::Unsupported, &[("series-coeff", 0)]);
}

#[test]
fn the_input_of_series_coeff_is_one_name() {
    let mut session = with_stored_kinds();
    // The name comes before the power.
    for (input, kind, span) in [
        ("T + 1", FaultKind::Syntax, (1, 2)),
        (" 2T ", FaultKind::Syntax, (1, 2)),
        ("\tpi ", FaultKind::Unsupported, (1, 3)),
        ("i", FaultKind::Unsupported, (0, 1)),
    ] {
        let found = refused(&mut session, ("series-coeff", input, &[("power", "1/0")]));
        assert_in_text(&found, kind, ("series-coeff", 0));
        assert_eq!(found.span(), Span::new(span.0, span.1), "{input:?}");
    }
    for (input, kind) in [
        ("n", FaultKind::UnknownSymbol),
        ("S", FaultKind::Unsupported),
        ("t", FaultKind::Unsupported),
    ] {
        let found = refused(&mut session, ("series-coeff", input, &[("power", "1/0")]));
        assert_fault(&found, kind, &[("series-coeff", 0)]);
    }
    let found = refused(&mut session, ("series-coeff", "T", &[("power", "1/0")]));
    assert_in_text(&found, FaultKind::DivisionByZero, ("series-coeff", 1));
}

/// Stands in the texts of a request where [`named`] puts the text under test.
const NAME: &str = "NAME";

/// The request of `texts` with `text` in place of [`NAME`].
fn named(session: &Session, texts: RequestTexts, text: &str) -> Request {
    let (operation, input, operands) = texts;
    let mut request = at(session, operation, &input.replace(NAME, text));
    for (role, given) in operands {
        request = request.with_operand(role, &given.replace(NAME, text));
    }
    request
}

// Every operand that takes the name of a stored scope or a stored series: the
// name gives what the scope written in its place gives, a name that is not
// bound and one of another kind, an expression among them, fail without a span,
// and the messages tell these two apart and are the same at every operand.
#[test]
fn a_whole_operand_that_is_a_name_reads_its_binding() {
    let scope = ("scope", NAME);
    let real = ("property", "real");
    let center = ("center", "0");
    let order = ("order", "3");
    let precision = ("precision", "53");
    // The request, the index of the operand and a part of the line with the
    // name `S`.
    let scopes: [(RequestTexts, u64, &str); 10] = [
        (("fexpr", "sqrt(x^2)", &[scope]), 1, "\tx: real"),
        (("f-refine", "sqrt(x^2)", &[scope]), 1, "\tabs(x)\t"),
        (("ask", "x", &[real, scope]), 2, "\ttrue; "),
        (("f-ask", "x", &[real, scope]), 2, "\ttrue; "),
        (("f-diff", "sin(x)", &[scope]), 1, "\tcos(x)\t"),
        (
            ("f-series", "exp(x)", &[center, order, scope]),
            3,
            "\tx: real",
        ),
        (("f-subs", "x", &[scope, ("binding", "x = y")]), 1, "\ty\t"),
        (
            ("approx", "x", &[precision, scope, ("binding", "x = 2")]),
            2,
            "[2, 2]",
        ),
        (("assume", NAME, &[]), 0, "\tx: real\t"),
        (("assumptions", "", &[scope]), 1, "\tx: real\t"),
    ];
    let mut session = with_stored_kinds();
    let unbound = refused(&mut session, ("session-get", "", &[("name", "n")]));
    let unbound = String::from(unbound.message());
    let mut others = BTreeSet::new();
    let mut check = |texts: RequestTexts, index: u64, names: &[&str]| {
        for name in names {
            let request = named(&session, texts, name);
            let found = error(copy_of(&session).execute(&request, &mut fresh()));
            let frame = &[(texts.0, index)];
            if *name == "n" {
                assert_fault(&found, FaultKind::UnknownSymbol, frame);
                assert_eq!(found.message(), unbound, "{texts:?}");
            } else {
                assert_fault(&found, FaultKind::Unsupported, frame);
                others.insert(String::from(found.message()));
            }
        }
    };
    for (texts, index, part) in scopes {
        let written = named(&session, texts, "x: real");
        let expected = run(&mut copy_of(&session), &written);
        assert!(expected.contains(part), "{expected}");
        for name in ["S", " S\n"] {
            let request = named(&session, texts, name);
            assert_eq!(run(&mut copy_of(&session), &request), expected);
        }
        check(texts, index, &["n", "d", "t", "T"]);

        // A reserved name is no name of a binding, and outside a session no
        // text is: the grammar reads both.
        let frame = (texts.0, index);
        let reserved = named(&session, texts, "pi");
        let found = error(copy_of(&session).execute(&reserved, &mut fresh()));
        assert_in_text(&found, FaultKind::Unsupported, frame);
        if !SESSION_ONLY.contains(&texts.0) {
            let outside = error(execute(&reserved, &mut fresh()));
            assert_in_text(&outside, FaultKind::Unsupported, frame);
            assert_eq!(outside.span(), found.span());
            let unread = named(&session, texts, "S");
            let outside = error(execute(&unread, &mut fresh()));
            assert_in_text(&outside, FaultKind::Syntax, frame);
        }
    }
    let coefficient: RequestTexts = ("series-coeff", NAME, &[("power", "3")]);
    check(coefficient, 0, &["n", "d", "t", "S"]);
    let request = named(&session, coefficient, "T");
    let found = after_versions(&run(&mut session, &request));
    assert!(found.starts_with("function-value\t-1/6\t"), "{found}");

    assert_eq!(others.len(), 1, "{others:?}");
    assert!(!others.contains(&unbound));
}

// ---------------------------------------------------------------------------
// The values of every kind

/// For each value kind but `term` and `list` that an answer has a request whose
/// value has it. The `list` of `session-vars` is another once the request has
/// bound it.
pub(crate) const TYPED_VALUES: [(&str, RequestTexts); 39] = [
    ("divrem", ("divrem", "x^3 - 1", &[("divisor", "x - 1")])),
    ("gcdex", ("gcdex", "x^2 - 1", &[("right", "x - 1")])),
    ("squarefree", ("squarefree", "x^2", &[])),
    ("roots", ("roots", "x^2 - 2", &[])),
    ("root-count", ("count-roots", "x - 1", &[])),
    ("function-value", ("fexpr", "log(x)", &[])),
    ("factorization", ("factor", "x^2 - 1", &[])),
    ("partial-fractions", ("apart", "1/(x^2 - 1)", &[])),
    ("rational-function", ("rat-diff", "1/(x - 1)", &[])),
    ("query", ("ask", "x", &[("property", "positive")])),
    (
        "multivariate-ring",
        (
            "poly-ring",
            "",
            &[("variables", "x, y"), ("monomial_order", "lex")],
        ),
    ),
    (
        "multivariate-polynomial",
        (
            "mpoly",
            "x + y",
            &[("variables", "x, y"), ("monomial_order", "lex")],
        ),
    ),
    (
        "multivariate-division",
        (
            "mdiv",
            "x^2 - y^2",
            &[
                ("variables", "x, y"),
                ("monomial_order", "lex"),
                ("divisor", "x - y"),
            ],
        ),
    ),
    (
        "multivariate-factorization",
        (
            "mfactor",
            "x^2 - y^2",
            &[("variables", "x, y"), ("monomial_order", "lex")],
        ),
    ),
    (
        "series",
        ("f-series", "sin(x)", &[("center", "0"), ("order", "4")]),
    ),
    ("real-algebraic", ("alg", "root(x^2 - 2, 1)", &[])),
    ("complex-algebraic", ("complex", "1 + i", &[])),
    ("complex-roots", ("complex-roots", "x^2 + 1", &[])),
    ("real-set", ("set", "Ico(0, 1)", &[])),
    ("relation", ("ineq", "x > 0", &[])),
    (
        "number-field",
        ("number-field", "x^2 + 1", &[("embedding", "i")]),
    ),
    (
        "field-element",
        ("field-element", "a^(-1)", &[("field", "field(x^2 + 1, 1)")]),
    ),
    ("precision", ("precision", "53", &[("rounding", "nearest")])),
    (
        "real-ball",
        ("ball", "16", &[("real_lower", "1"), ("real_upper", "2")]),
    ),
    (
        "complex-ball",
        (
            "ball",
            "16",
            &[
                ("real_lower", "1"),
                ("real_upper", "2"),
                ("imag_lower", "0"),
                ("imag_upper", "0"),
            ],
        ),
    ),
    (
        "rounded-real",
        ("round", "7/4", &[("bits", "2"), ("rounding", "nearest")]),
    ),
    (
        "assumption-scope",
        ("assumptions", "", &[("scope", "x: real, y: !integer")]),
    ),
    ("truth", ("col-equal", "1", &[("right", "1")])),
    ("text", ("literal", "\"a\"", &[])),
    ("tuple", ("literal", "tuple(1)", &[])),
    ("record", ("literal", "record(a: 1)", &[])),
    ("map", ("literal", "map(1: 2)", &[])),
    ("iterator", ("iter-range", "0", &[("end", "3")])),
    ("evidence", ("decode-value", "\"012420\"", &[])),
    (
        "binary64",
        ("decode-value", "\"014c3ff0000000000000\"", &[]),
    ),
    (
        "random-stream",
        (
            "decode-value",
            "\"014d01000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f2d01ff02ffff07ff\"",
            &[],
        ),
    ),
    (
        "polynomial",
        ("decode-value", "\"014e0001ff7801ff01ff0001ff01ff\"", &[]),
    ),
    (
        "user-function",
        (
            "decode-value",
            "\"014a01ff6601ff02ff1d01ff670001ff01ff790702ff000301ff7901001f2101ff6801ff2101ff6701ff0002ff01ff02ff01ff684a01ff680001ff01ff7a0301ff7aff01ff6c4501ff4a01ff680001ff01ff7a0301ff7aff\"",
            &[],
        ),
    ),
    (
        "program",
        (
            "decode-value",
            "\"014b03ff1c01ff7300ff01ff1e01ff6b1002ff0001ff01ff0002ff01ff01ff1c01ff730602ff000301ff730301ff6b1b0301ff73\"",
            &[],
        ),
    ),
];

// A value of each kind of an answer is bound, read back by both entries and
// counted at the cost of its kind.
#[test]
fn typed_values_are_stored_at_their_own_cost() {
    let mut kinds = BTreeSet::from(["term"]);
    for (kind, texts) in TYPED_VALUES {
        assert!(kinds.insert(kind), "{kind}");
        let mut session = Session::new();
        let plain = {
            let request = request(&session, texts);
            run(&mut session, &request)
        };
        let fields = plain
            .strip_prefix("answer\t0\t0\t0\t")
            .unwrap_or_else(|| panic!("{kind}: {plain}"));
        assert!(fields.starts_with(&format!("{kind}\t")), "{plain}");
        let request = request(&session, texts);
        let outcome = session.define("v", &request, &mut fresh());
        assert_eq!(line(&outcome), format!("committed\t0\t0\t0\t1\t{fields}"));

        let read = at(&session, "session-get", "").with_operand("name", "v");
        assert_eq!(
            run(&mut session, &read),
            format!("answer\t0\t1\t0\t{fields}")
        );
        let value = session.get("v", 1, &mut fresh()).unwrap().unwrap();
        assert_eq!(value.kind_name(), kind);
        assert_total(&session, &["v"]);
        assert!(value.storage().nodes >= 1, "{kind}");

        // A second binding of the same request holds an equal value, which is
        // another copy of the payload, at the same cost.
        let request = session_version(request, &session);
        let outcome = session.define("w", &request, &mut fresh());
        assert_eq!(outcome.committed_context_version(), Some(2), "{kind}");
        let other = session.get("w", 2, &mut fresh()).unwrap().unwrap();
        assert!(value.stored_eq(&other, &mut fresh()).unwrap(), "{kind}");
        assert_eq!(value.storage(), other.storage(), "{kind}");
        assert_total(&session, &["v", "w"]);
    }
    assert_eq!(kinds.len(), 40);

    let mut session = Session::new();
    bind(&mut session, "t", "simplify", "x + 1");
    let read = at(&session, "session-get", "").with_operand("name", "t");
    assert_eq!(run(&mut session, &read), "value\t0\t1\t0\t1 + x");
    assert_eq!(session.bindings.get("t").unwrap().kind_name(), "term");

    // The costs by the formulas of the kinds: a constant without factors
    // counts the name of its variable once, a truth value and its evidence one
    // node and one byte beside the 8 bytes of an empty scope, and a division
    // what its two terms cost.
    let cost = |texts: RequestTexts| {
        let mut session = Session::new();
        let request = request(&session, texts);
        let outcome = session.define("v", &request, &mut fresh());
        assert!(outcome.result().is_ok(), "{outcome:?}");
        storage_of(&session, "v")
    };
    assert_eq!(cost(("squarefree", "6", &[])), Storage::new(1, 7 + 1));
    let query = cost(("ask", "1", &[("property", "positive")]));
    assert_eq!(query, Storage::new(2, 1 + 8));
    let pair = cost(("divrem", "x^3 - 1", &[("divisor", "x - 1")]));
    let quotient = cost(("simplify", "x^2 + x + 1", &[]));
    let remainder = cost(("simplify", "0", &[]));
    assert_eq!(pair, quotient.saturating_add(remainder));
}

/// `request` for the present version of `session`.
fn session_version(request: Request, session: &Session) -> Request {
    request.with_context_version(session.version())
}

// `Session::get` gives values of the value model: the one that its
// constructors make of the payload of the answer, with the same kind and the
// same cost.
#[test]
fn session_values_are_values_of_the_value_model() {
    let c = &mut fresh();
    let mut session = Session::new();
    let request = at(&session, "factor", "x^2 - 1");
    let outcome = session.define("f", &request, c);
    let Ok(Settled::Value(Answer::Factorization(answer))) = outcome.result() else {
        panic!("{outcome:?}");
    };
    let kind = find_kind("factorization").unwrap();
    let made = Value::from_atom(kind, answer.clone(), c).unwrap();
    let read = session.get("f", 1, c).unwrap().unwrap();
    assert_eq!(
        (read.kind_id(), read.kind_tag()),
        (made.kind_id(), made.kind_tag())
    );
    assert_eq!(read.storage(), made.storage());
    assert!(read.stored_eq(&made, c).unwrap());
    assert!(
        read.downcast_atom::<crate::algebra::Factorization>()
            .is_some()
    );

    let request = at(&session, "simplify", "x + 1");
    let outcome = session.define("t", &request, c);
    let Ok(Settled::Value(Answer::Term(term))) = outcome.result() else {
        panic!("{outcome:?}");
    };
    let made = Value::from_term(term.clone(), c).unwrap();
    let read = session.get("t", 2, c).unwrap().unwrap();
    assert_eq!((read.kind_name(), read.storage()), ("term", made.storage()));
    assert!(read.stored_eq(&made, c).unwrap());

    use crate::Truth;
    use crate::number::{Integer, Rational};
    use crate::term::Term;
    use crate::value::{IteratorValue, Map, MapKey, Record, Tuple};

    let one = Value::from_term(Term::number(Rational::from(1_i64), c).unwrap(), c).unwrap();
    let two = Value::from_term(Term::number(Rational::from(2_i64), c).unwrap(), c).unwrap();
    let expected_values: [(&str, &str, Request, Value); 7] = [
        (
            "truth",
            "tr",
            at(&session, "col-equal", "1").with_operand("right", "1"),
            Value::from_truth(Truth::True, c).unwrap(),
        ),
        (
            "text",
            "tx",
            at(&session, "literal", "\"hi\""),
            Value::from_text(Text::new("hi", c).unwrap(), c).unwrap(),
        ),
        (
            "list",
            "ls",
            at(&session, "literal", "[1, 2]"),
            Value::from_list(
                List::from_values(&[one.clone(), two.clone()], c).unwrap(),
                c,
            )
            .unwrap(),
        ),
        (
            "tuple",
            "tp",
            at(&session, "literal", "(1, 2)"),
            Value::from_tuple(
                Tuple::from_values(&[one.clone(), two.clone()], c).unwrap(),
                c,
            )
            .unwrap(),
        ),
        (
            "record",
            "rc",
            at(&session, "literal", "{a: 1}"),
            Value::from_record(
                Record::from_entries(&[("a".to_owned(), one.clone())], c).unwrap(),
                c,
            )
            .unwrap(),
        ),
        (
            "map",
            "mp",
            at(&session, "literal", "{1: 2}"),
            Value::from_map(
                Map::from_entries(&[(MapKey::Integer(Integer::from(1_i64)), two)], c).unwrap(),
                c,
            )
            .unwrap(),
        ),
        (
            "iterator",
            "it",
            at(&session, "iter-range", "0").with_operand("end", "3"),
            Value::from_iterator(
                IteratorValue::range(
                    Integer::from(0_i64),
                    Integer::from(3_i64),
                    Integer::from(1_i64),
                    c,
                )
                .unwrap(),
                c,
            )
            .unwrap(),
        ),
    ];
    for (kind_name, binding_name, req, made) in expected_values {
        let req = req.with_context_version(session.version());
        let outcome = session.define(binding_name, &req, c);
        assert!(outcome.result().is_ok(), "{kind_name}: {outcome:?}");
        let read = session
            .get(binding_name, session.version(), c)
            .unwrap()
            .unwrap();
        let desc = find_kind(kind_name).unwrap();
        assert_eq!(read.descriptor(), desc, "{kind_name}");
        assert_eq!(
            (read.kind_id(), read.kind_tag()),
            (made.kind_id(), made.kind_tag()),
            "{kind_name}"
        );
        assert_eq!(read.storage(), made.storage(), "{kind_name}");
        assert!(read.stored_eq(&made, c).unwrap(), "{kind_name}");
    }
}

/// A list of the number 3, the text `ab` and an empty list.
fn small_list() -> Value {
    let c = &mut fresh();
    let mut session = Session::new();
    bind(&mut session, "n", "eval", "3");
    let number = session.bindings.get("n").unwrap().clone();
    let text = Value::from_text(Text::new("ab", c).unwrap(), c).unwrap();
    let empty = Value::from_list(List::from_values(&[], c).unwrap(), c).unwrap();
    let list = List::from_values(&[number, text, empty], c).unwrap();
    Value::from_list(list, c).unwrap()
}

// No operation of this release computes a list of other values than the
// names, so this test commits its list as step 9 does.
#[test]
fn collection_values_are_stored_whole() {
    let list = small_list();
    // The list and the text cost 8 bytes besides their contents, and so does
    // the empty list; the number 3 costs 6.
    assert_eq!(list.storage(), Storage::new(4, 8 + 6 + 10 + 8));
    let bind = |limits: Limits| {
        let mut session = Session::new();
        let change = super::Change::Bind(String::from("l"), small_list());
        let committed = session.commit(change, &context(limits));
        (session, committed)
    };
    // The name costs one byte more.
    for (exact, less, field, required) in [
        (
            Limits::new().with_max_storage_bytes(33),
            Limits::new().with_max_storage_bytes(32),
            LimitField::StorageBytes,
            33,
        ),
        (
            Limits::new().with_max_nodes(4),
            Limits::new().with_max_nodes(3),
            LimitField::Nodes,
            4,
        ),
    ] {
        let (session, committed) = bind(less);
        assert_eq!(
            exceeded(&committed.unwrap_err()),
            (
                field,
                Some(LimitScope::Value),
                LimitAmount::Required(required)
            )
        );
        assert_eq!((session.version(), session.len()), (0, 0));
        let (session, committed) = bind(exact);
        assert_eq!(committed.unwrap(), 1);
        assert_total(&session, &["l"]);
    }
    let (mut session, _) = bind(Limits::new());
    let read = at(&session, "session-get", "").with_operand("name", "l");
    assert_eq!(
        run(&mut session, &read),
        "answer\t0\t1\t0\tlist\tlist(3, \"ab\", list())\t-\t-"
    );
    let value = session.get("l", 1, &mut fresh()).unwrap().unwrap();
    assert!(value.stored_eq(&list, &mut fresh()).unwrap());
    // A list is no expression.
    let request = at(&session, "eval", "l + 1");
    let found = error(session.execute(&request, &mut fresh()));
    assert_fault(&found, FaultKind::Unsupported, &[("eval", 0)]);
}

// The nodes and bytes of a value of another kind than `term` are charged in
// one charge before the value is copied, when it is bound and when
// `session-get` reads it back, and a term is shared at no such charge. That the
// payload is not copied when the check or the charge fails is tested with a
// payload that counts its clones, in `src/command/values/tests.rs`.
#[test]
fn a_copy_is_charged_before_it_is_made() {
    let mut session = Session::new();
    let request = at(&session, "factor", "x^2 - 1");
    let c = &mut fresh();
    let outcome = session.define("f", &request, c);
    assert_eq!(outcome.committed_context_version(), Some(1));
    let bound = c.work_used();
    let cost = storage_of(&session, "f");
    let cost = cost.nodes + cost.bytes;
    let mut empty = Session::new();
    // The charge of the copy, then the unit of the value that holds it.
    for (budget, used) in [(bound - 1, bound - 1), (bound - 2, bound - 1 - cost)] {
        let c = &mut context(Limits::new().with_max_work(budget));
        let found = error(empty.define("f", &request, c));
        assert_eq!(exceeded(&found).0, LimitField::Work);
        assert_eq!(frames(&found), [("session-set", 0)]);
        assert_eq!(c.work_used(), used);
        assert_eq!(c.retained(), Storage::ZERO);
        assert_eq!((empty.version(), empty.len()), (0, 0));
    }

    let read = at(&session, "session-get", "").with_operand("name", "f");
    let before = state(&session);
    let c = &mut fresh();
    assert!(session.execute(&read, c).result().is_ok());
    let total = c.work_used();
    let c = &mut context(Limits::new().with_max_work(total - 1));
    let found = error(session.execute(&read, c));
    assert_eq!(exceeded(&found).0, LimitField::Work);
    assert_eq!(frames(&found), [("session-get", 1)], "the entry `name`");
    assert_eq!(c.work_used(), total - cost);
    assert_eq!(state(&session), before);
    // `Session::get` shares the value: the units of the version, of the name
    // and of the value.
    let c = &mut fresh();
    session.get("f", 1, c).unwrap().unwrap();
    assert_eq!(c.work_used(), 1 + 2 + 1);

    // The same request on a term costs less by the copy.
    bind(&mut session, "f", "eval", "1/3");
    let read = session_version(read, &session);
    let c = &mut fresh();
    assert!(session.execute(&read, c).result().is_ok());
    assert_eq!(c.work_used(), total - cost);
}

// ---------------------------------------------------------------------------
// Failures at every charge

/// A probe that counts its polls and reports cancellation from the poll
/// after the first `cancel_after` polls on.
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

/// A clock that counts its readings and stands at 0 for the first
/// `expire_after` of them and at 1 from then on.
#[derive(Clone)]
struct CountingClock {
    readings: Arc<AtomicU64>,
    expire_after: u64,
}

impl CountingClock {
    fn after(expire_after: u64) -> Self {
        Self {
            readings: Arc::new(AtomicU64::new(0)),
            expire_after,
        }
    }

    fn readings(&self) -> u64 {
        self.readings.load(Ordering::SeqCst)
    }
}

impl Clock for CountingClock {
    fn now(&mut self) -> u64 {
        let reading = self.readings.fetch_add(1, Ordering::SeqCst) + 1;
        u64::from(reading > self.expire_after)
    }

    fn fork(&self) -> Box<dyn Clock> {
        Box::new(self.clone())
    }
}

/// A context under `limits` that polls `probe` and reads `clock`, whose
/// deadline is the time 1.
fn observed(limits: Limits, probe: &CountingProbe, clock: &CountingClock) -> Context {
    Context::with_observers(limits, Box::new(clock.clone()), Box::new(probe.clone()))
        .with_deadline(1)
}

/// A context that is cancelled at the poll after the first `polls`.
fn cancelled_after(polls: u64) -> (Context, CountingProbe) {
    let probe = CountingProbe::after(polls);
    let c = observed(Limits::new(), &probe, &CountingClock::after(u64::MAX));
    (c, probe)
}

/// A session and one call on it that succeeds under the default limits.
struct Representative {
    id: &'static str,
    build: fn() -> Session,
    call: fn(&mut Session, &mut Context) -> Result<()>,
    /// The charge points of the call.
    points: u64,
    /// The least `max_nodes` and `max_storage_bytes` under which it succeeds.
    least: (u64, u64),
    /// The fault that the call ends with, if it is no success.
    fault: Option<FaultKind>,
    /// What does not fit under one node and under one byte less.
    scopes: [LimitScope; 2],
}

impl Representative {
    /// Whether `result` is what the call ends with when nothing stops it.
    fn ends_with(&self, result: &Result<()>) -> bool {
        let kind = result.as_ref().err().map(Error::kind);
        kind == self.fault.map(ErrorKind::Fault)
    }
}

/// What the calls that end with a value have in common.
const VALUE: Representative = Representative {
    id: "",
    build: Session::new,
    call: |_, _| Ok(()),
    points: 0,
    least: (0, 0),
    fault: None,
    scopes: [LimitScope::Value; 2],
};

/// A session that binds `a`, `b` and `c` to 1/3, 2 and a division.
fn three_bindings() -> Session {
    let mut session = Session::new();
    bind(&mut session, "a", "eval", "1/3");
    bind(&mut session, "b", "eval", "2");
    let request = request(&session, ("divrem", "x^2", &[("divisor", "x - 1")]));
    let outcome = session.define("c", &request, &mut fresh());
    assert!(outcome.result().is_ok(), "{outcome:?}");
    session
}

/// Executes the request of `texts` in `session`.
fn call(session: &mut Session, texts: RequestTexts, c: &mut Context) -> Result<()> {
    let request = request(session, texts);
    session.execute(&request, c).into_result().map(|_| ())
}

/// A session that assumes `facts`.
fn assuming(facts: &str) -> Session {
    let mut session = Session::new();
    assume(&mut session, facts);
    session
}

/// A session that binds `S` to the scope `x: real` and assumes `facts`, if there
/// are any.
fn with_stored_scope(facts: &str) -> Session {
    let mut session = Session::new();
    if !facts.is_empty() {
        assume(&mut session, facts);
    }
    store(&mut session, "S", REAL_X);
    session
}

/// A session that binds each name to the value of its request.
fn with_stored(values: &[(&str, RequestTexts)]) -> Session {
    let mut session = Session::new();
    for (name, texts) in values {
        store(&mut session, name, *texts);
    }
    session
}

/// A session that binds `a` to 3 and defines the functions `definitions`.
fn with_functions(definitions: &[&str]) -> Session {
    let mut session = Session::new();
    bind(&mut session, "a", "eval", "3");
    for definition in definitions {
        call(&mut session, ("fn", definition, &[]), &mut fresh()).unwrap();
    }
    session
}

const AFFINE: &str = "fn affine(x) = a*x + 1";
const FACT: &str = "fn fact(n) := { if n == 0 then { 1 } else { let r = call fact(n - 1); n*r } }";
const MAKE: &str = "fn make(a) := { fn add(x) = a + x; add }";

const INC: &str = "fn inc(x) = x + 1";
const LATE: &str = "fn late(x) := { if x > 2 then { true } else { false } }";

/// A session that defines `inc` and `late` and binds `r` to the integers from 0 to 4,
/// `m` to three times `inc` of them and `f` to those for which `late` is true.
fn with_applied() -> Session {
    let mut session = with_functions(&[INC, LATE]);
    store(&mut session, "r", ("iter-range", "0", &[("end", "5")]));
    for (name, operation, input, function) in [
        ("m", "iter-map", "r", "inc"),
        ("m", "iter-map", "m", "inc"),
        ("m", "iter-map", "m", "inc"),
        ("f", "iter-filter", "r", "late"),
    ] {
        store(
            &mut session,
            name,
            (operation, input, &[("function", function)]),
        );
    }
    session
}

const REPRESENTATIVES: [Representative; 51] = [
    Representative {
        id: "B01",
        build: Session::new,
        call: |session, c| {
            let operands = &[("name", "a"), ("operation", "eval")];
            call(session, ("session-set", "1/3", operands), c)
        },
        points: 29,
        least: (3, 7),
        ..VALUE
    },
    Representative {
        id: "B02",
        build: || {
            let mut session = Session::new();
            bind(&mut session, "a", "eval", "2");
            session
        },
        call: |session, c| {
            let operands = &[("name", "a"), ("operation", "simplify")];
            call(session, ("session-set", "(a + 1)^3", operands), c)
        },
        points: 38,
        least: (6, 16),
        ..VALUE
    },
    Representative {
        id: "B03",
        build: Session::new,
        call: |session, c| {
            let operands = &[("name", "p"), ("operation", "divrem"), ("divisor", "x - 1")];
            call(session, ("session-set", "x^3 - 1", operands), c)
        },
        points: 173,
        least: (11, 43),
        ..VALUE
    },
    Representative {
        id: "B04",
        build: Session::new,
        call: |session, c| {
            let operands = &[
                ("name", "r"),
                ("operation", "approx"),
                ("precision", "30"),
                ("scope", "-"),
            ];
            call(session, ("session-set", "sqrt(2)", operands), c)
        },
        points: 225,
        least: (6, 194),
        ..VALUE
    },
    Representative {
        id: "B05",
        build: three_bindings,
        call: |session, c| call(session, ("session-clear", "", &[("name", "b")]), c),
        points: 4,
        least: (5, 28),
        ..VALUE
    },
    Representative {
        id: "B06",
        build: three_bindings,
        call: |session, c| call(session, ("session-clear", "", &[]), c),
        points: 2,
        least: (1, 6),
        ..VALUE
    },
    Representative {
        id: "B07",
        build: || {
            let mut session = Session::new();
            bind(&mut session, "a", "eval", "1/3");
            session
        },
        call: |session, c| call(session, ("session-get", "", &[("name", "a")]), c),
        points: 5,
        least: (2, 13),
        ..VALUE
    },
    Representative {
        id: "B08",
        build: three_bindings,
        call: |session, c| call(session, ("session-vars", "", &[]), c),
        points: 20,
        least: (9, 65),
        ..VALUE
    },
    Representative {
        id: "B09",
        build: three_bindings,
        call: |session, c| call(session, ("eval", "a*b + 1", &[]), c),
        points: 31,
        least: (10, 38),
        ..VALUE
    },
    Representative {
        id: "B10 get",
        build: three_bindings,
        call: |session, c| session.get("c", 3, c).map(|_| ()),
        points: 3,
        least: (3, 15),
        ..VALUE
    },
    Representative {
        id: "B10 list_names",
        build: three_bindings,
        call: |session, c| session.list_names(3, c).map(|_| ()),
        points: 3,
        least: (3, 3),
        ..VALUE
    },
    Representative {
        id: "B10 remove",
        build: three_bindings,
        call: |session, c| session.remove("b", 3, c).map(|_| ()),
        points: 2,
        least: (0, 0),
        ..VALUE
    },
    Representative {
        id: "B10 clear",
        build: three_bindings,
        call: |session, c| session.clear(3, c).map(|_| ()),
        points: 1,
        least: (0, 0),
        ..VALUE
    },
    Representative {
        id: "I01",
        build: Session::new,
        call: |session, c| {
            call(
                session,
                ("assume", "x: positive&!integer, y: !real", &[]),
                c,
            )
        },
        points: 23,
        least: (3, 12),
        ..VALUE
    },
    Representative {
        id: "I02",
        build: || assuming("x: real"),
        call: |session, c| call(session, ("assume", "x: positive", &[]), c),
        points: 11,
        least: (4, 20),
        ..VALUE
    },
    Representative {
        id: "I03",
        build: || assuming("x: real, y: real"),
        call: |session, c| call(session, ("assume", "-", &[("mode", "replace")]), c),
        points: 5,
        least: (4, 20),
        ..VALUE
    },
    Representative {
        id: "I04",
        build: || with_stored_scope(""),
        call: |session, c| call(session, ("assume", "S", &[]), c),
        points: 4,
        least: (4, 21),
        ..VALUE
    },
    Representative {
        id: "I05",
        build: || assuming("x: real"),
        call: |session, c| call(session, ("assumptions", "", &[]), c),
        points: 2,
        least: (4, 20),
        ..VALUE
    },
    Representative {
        id: "I06",
        build: || with_stored_scope("y: real"),
        call: |session, c| {
            let operands = &[("scope", "S"), ("scope", "x: positive")];
            call(session, ("assumptions", "", operands), c)
        },
        points: 14,
        least: (6, 31),
        ..VALUE
    },
    Representative {
        id: "I07",
        build: || with_stored_scope(""),
        call: |session, c| {
            let operands = &[
                ("name", "S"),
                ("operation", "assumptions"),
                ("scope", "S"),
                ("scope", "x: positive"),
            ];
            call(session, ("session-set", "", operands), c)
        },
        points: 21,
        least: (4, 21),
        ..VALUE
    },
    Representative {
        id: "I08",
        build: || {
            let mut session = Session::new();
            store(&mut session, "T", SINE);
            session
        },
        call: |session, c| call(session, ("series-coeff", "T", &[("power", "3")]), c),
        points: 15,
        least: (14, 101),
        ..VALUE
    },
    Representative {
        id: "I09",
        build: || with_stored_scope("x: positive"),
        call: |session, c| call(session, ("f-refine", "sqrt(x^2)", &[("scope", "S")]), c),
        // The name `x` is looked up when the text is read, so that nothing walks over
        // the value for its symbols, 4 points in its term and 1 in its condition.
        points: 72,
        least: (10, 54),
        ..VALUE
    },
    Representative {
        id: "I10",
        build: || assuming("x: positive, y: real"),
        call: |session, c| {
            let operands = &[("precision", "16"), ("scope", "-"), ("binding", "x = 2")];
            call(session, ("approx", "x", operands), c)
        },
        points: 122,
        least: (9, 53),
        ..VALUE
    },
    Representative {
        id: "I11",
        build: || with_stored(&[("r", ("roots", "x^2 - 2", &[]))]),
        call: |session, c| call(session, ("refine", "r", &[("width", "1/4")]), c),
        points: 147,
        least: (42, 193),
        ..VALUE
    },
    Representative {
        id: "I12",
        build: || with_stored(&[("r", ("roots", "x^2 - 2", &[]))]),
        call: |session, c| call(session, ("alg-root", "r", &[("index", "1")]), c),
        points: 901,
        least: (42, 183),
        ..VALUE
    },
    Representative {
        id: "I13",
        build: || with_stored(&[("cr", ("complex-roots", "x^2 + 1", &[]))]),
        call: |session, c| call(session, ("complex-root", "cr", &[("index", "0")]), c),
        points: 12,
        least: (39, 197),
        ..VALUE
    },
    Representative {
        id: "I14",
        build: || {
            with_stored(&[
                ("s", ("set", "Icc(0, 1)", &[])),
                ("q", ("ineq", "x > 0", &[])),
            ])
        },
        call: |session, c| call(session, ("set-intersect", "s", &[("right", "q")]), c),
        points: 17,
        least: (27, 117),
        ..VALUE
    },
    Representative {
        id: "I15",
        build: || with_stored(&[("q", ("ineq", "x > 0", &[]))]),
        call: |session, c| call(session, ("rel-and", "q", &[("right", "x < 1")]), c),
        points: 133,
        least: (24, 108),
        ..VALUE
    },
    Representative {
        id: "I16",
        build: || with_stored(&[("f", ("rat-diff", "((x^2 - 1)/(x - 1))^2/2", &[]))]),
        call: |session, c| call(session, ("at", "f", &[("point", "3")]), c),
        points: 198,
        least: (22, 89),
        ..VALUE
    },
    Representative {
        id: "I17",
        build: || with_stored(&[("f", ("rat-diff", "((x^2 - 1)/(x - 1))^2/2", &[]))]),
        call: |session, c| call(session, ("at", "0*f", &[("point", "1")]), c),
        points: 177,
        least: (18, 86),
        fault: Some(FaultKind::OutsideDomain),
        ..VALUE
    },
    Representative {
        id: "I18",
        build: || with_stored(&[("a", ("alg", "root(x^2 - 2, 1)", &[]))]),
        call: |session, c| call(session, ("alg-compare", "a", &[("right", "a")]), c),
        points: 1798,
        least: (31, 136),
        ..VALUE
    },
    Representative {
        id: "I19",
        build: || with_stored(&[("w", ("complex", "i", &[]))]),
        call: |session, c| call(session, ("complex-equal", "w", &[("right", "i")]), c),
        points: 2487,
        least: (24, 125),
        ..VALUE
    },
    Representative {
        id: "I20",
        build: || with_stored(&[("h", ("fexpr", "sin(x)", &[]))]),
        call: |session, c| call(session, ("f-subs", "h", &[("binding", "x = h")]), c),
        points: 60,
        least: (9, 48),
        ..VALUE
    },
    Representative {
        id: "I21",
        build: || {
            with_stored(&[
                (
                    "B",
                    ("ball", "16", &[("real_lower", "1"), ("real_upper", "2")]),
                ),
                ("P", ("precision", "53", &[("rounding", "nearest")])),
            ])
        },
        call: |session, c| {
            call(
                session,
                ("approx", "B + 1", &[("precision", "P"), NO_FACTS]),
                c,
            )
        },
        points: 758,
        least: (19, 245),
        ..VALUE
    },
    Representative {
        id: "I22",
        build: || with_stored(&[("p", ("mpoly", "x + y", &[VARIABLES, LEX]))]),
        call: |session, c| {
            call(
                session,
                ("mdiv", "p", &[VARIABLES, LEX, ("divisor", "p")]),
                c,
            )
        },
        points: 161,
        least: (16, 51),
        ..VALUE
    },
    Representative {
        id: "I23",
        build: || {
            with_stored(&[
                (
                    "e",
                    ("field-element", "a^(-1)", &[("field", "field(x^2 + 1, 1)")]),
                ),
                ("K", ("number-field", "x^2 + 1", &[("embedding", "i")])),
            ])
        },
        call: |session, c| call(session, ("field-value", "e", &[("field", "K")]), c),
        points: 3768,
        least: (32, 146),
        ..VALUE
    },
    Representative {
        id: "I24",
        build: || with_stored(&[("r", ("roots", "x^2 - 2", &[]))]),
        call: |session, c| call(session, ("simplify", "r", &[]), c),
        points: 4,
        least: (42, 183),
        ..VALUE
    },
    Representative {
        id: "RB01",
        build: || with_functions(&[]),
        call: |session, c| call(session, ("fn", AFFINE, &[]), c),
        points: 47,
        least: (9, 46),
        ..VALUE
    },
    Representative {
        id: "RB02",
        build: || with_functions(&[]),
        call: |session, c| call(session, ("fn", FACT, &[]), c),
        points: 116,
        least: (21, 52),
        ..VALUE
    },
    Representative {
        id: "RB03",
        build: || with_functions(&[AFFINE]),
        call: |session, c| call(session, ("call", "call affine(2)", &[]), c),
        points: 85,
        least: (15, 60),
        ..VALUE
    },
    Representative {
        id: "RB04",
        build: || with_functions(&[FACT]),
        call: |session, c| call(session, ("call", "call fact(5)", &[]), c),
        points: 1_619,
        least: (42, 190),
        ..VALUE
    },
    Representative {
        id: "RB05",
        build: || with_functions(&[MAKE]),
        call: |session, c| call(session, ("call", "call make(2)", &[]), c),
        points: 58,
        least: (24, 99),
        scopes: [LimitScope::Frame; 2],
        ..VALUE
    },
    Representative {
        id: "RB06",
        build: || with_functions(&[]),
        call: |session, c| {
            let program = "{ let t = 0; for x in run iter-range(0, 4) do { let t = t + x }; t }";
            call(session, ("program", program, &[]), c)
        },
        points: 347,
        least: (16, 72),
        scopes: [LimitScope::Value, LimitScope::Frame],
        ..VALUE
    },
    Representative {
        id: "RB07",
        build: || with_functions(&[]),
        call: |session, c| {
            let program = "{ fn twice(x) = 2*x; if a > 2 then { call twice(a) } else { 0 } }";
            call(session, ("program", program, &[]), c)
        },
        points: 321,
        least: (21, 141),
        ..VALUE
    },
    Representative {
        id: "RB08",
        build: || with_functions(&[]),
        call: |session, c| call(session, ("program", "{ run approx(sqrt(2), 40) }", &[]), c),
        points: 288,
        least: (10, 267),
        ..VALUE
    },
    Representative {
        id: "RB09",
        build: || {
            let list = format!("[{}]", ["1"; 100].join(", "));
            with_stored(&[("l", ("literal", &list, &[]))])
        },
        call: |session, c| {
            call(
                session,
                ("program", "{ run col-concat(l, [a, 2]) }", &[]),
                c,
            )
        },
        points: 292,
        least: (308, 1_547),
        ..VALUE
    },
    Representative {
        id: "RB10",
        build: with_applied,
        call: |session, c| call(session, ("iter-map", "r", &[("function", "inc")]), c),
        points: 11,
        least: (77, 411),
        ..VALUE
    },
    Representative {
        id: "RB11",
        build: with_applied,
        call: |session, c| call(session, ("iter-filter", "r", &[("function", "late")]), c),
        points: 11,
        least: (85, 413),
        ..VALUE
    },
    Representative {
        id: "RB12",
        build: with_applied,
        call: |session, c| call(session, ("iter-collect", "m", &[]), c),
        points: 707,
        least: (98, 537),
        ..VALUE
    },
    Representative {
        id: "RB13",
        build: with_applied,
        call: |session, c| call(session, ("iter-step", "f", &[]), c),
        points: 252,
        least: (102, 523),
        ..VALUE
    },
    Representative {
        id: "RB14",
        build: || with_functions(&["fn sq(x) = x^2"]),
        call: |session, c| call(session, ("eval", "sq(3) + 1", &[]), c),
        points: 99,
        least: (10, 43),
        ..VALUE
    },
];

/// The least value of the storage limit that `limits` sets under which the
/// call of `case` succeeds: each failure names the amount that it needed.
fn least_storage(case: &Representative, field: LimitField, limits: fn(u64) -> Limits) -> u64 {
    let mut session = (case.build)();
    let mut value = 0;
    loop {
        let before = state(&session);
        let c = &mut context(limits(value));
        let result = (case.call)(&mut session, c);
        if case.ends_with(&result) {
            return value;
        }
        let found = result.unwrap_err();
        let (found_field, _, amount) = exceeded(&found);
        assert_eq!(found_field, field, "{}: {found:?}", case.id);
        assert!(amount.value() > value, "{}: {found:?}", case.id);
        assert_eq!(c.retained(), Storage::ZERO, "{}", case.id);
        assert_eq!(state(&session), before, "{}", case.id);
        value = amount.value();
    }
}

// Every representative call commits, returns its whole result or ends with its
// fault under exactly the work and the storage that it needs, and stops under one
// unit less, at a cancellation at each of its charge points and at an expiry at
// each reading of the clock. Every failure leaves the bindings, the assumptions,
// the version and the retained storage as they were.
#[test]
fn representative_requests_roll_back() {
    let mut measured = Vec::new();
    for case in &REPRESENTATIVES {
        let id = case.id;
        let fresh_session = case.build;
        let mut session = fresh_session();
        let before = state(&session);
        let unchanged = |session: &Session, c: &Context| {
            assert_eq!(state(session), before, "{id}");
            assert_eq!(c.retained(), Storage::ZERO, "{id}");
        };
        let probe = CountingProbe::after(u64::MAX);
        let clock = CountingClock::after(u64::MAX);
        let c = &mut observed(Limits::new(), &probe, &clock);
        let result = (case.call)(&mut session, c);
        assert!(case.ends_with(&result), "{id}: {result:?}");
        let (work, points, readings) = (c.work_used(), probe.polls(), clock.readings());
        assert_eq!(c.retained(), Storage::ZERO, "{id}");
        let after = state(&session);
        let succeeds = |limits: Limits| {
            let mut session = fresh_session();
            let c = &mut context(limits);
            let result = (case.call)(&mut session, c);
            assert!(case.ends_with(&result), "{id}: {result:?}");
            assert_eq!(state(&session), after, "{id}");
            assert_eq!(c.retained(), Storage::ZERO, "{id}");
        };

        let mut session = fresh_session();
        succeeds(Limits::new().with_max_work(work));
        let c = &mut context(Limits::new().with_max_work(work - 1));
        let found = (case.call)(&mut session, c).unwrap_err();
        assert_eq!(exceeded(&found).0, LimitField::Work, "{id}");
        unchanged(&session, c);

        let nodes: fn(u64) -> Limits = |value| Limits::new().with_max_nodes(value);
        let bytes: fn(u64) -> Limits = |value| Limits::new().with_max_storage_bytes(value);
        let mut least = Vec::new();
        let mut scopes = [LimitScope::Value; 2];
        for ((field, limits), scope) in [
            (LimitField::Nodes, nodes),
            (LimitField::StorageBytes, bytes),
        ]
        .into_iter()
        .zip(&mut scopes)
        {
            let needed = least_storage(case, field, limits);
            succeeds(limits(needed));
            if let Some(less) = needed.checked_sub(1) {
                let c = &mut context(limits(less));
                let found = (case.call)(&mut session, c).unwrap_err();
                let (found_field, found_scope, amount) = exceeded(&found);
                let required = LimitAmount::Required(needed);
                assert_eq!((found_field, amount), (field, required), "{id}");
                *scope = found_scope.unwrap();
                unchanged(&session, c);
            }
            least.push(needed);
        }

        for point in 0..points {
            let (mut c, probe) = cancelled_after(point);
            let found = (case.call)(&mut session, &mut c).unwrap_err();
            assert_eq!(found.kind(), ErrorKind::Cancelled, "{id}: {point}");
            assert_eq!(probe.polls(), point + 1, "{id}");
            unchanged(&session, &c);
        }
        for reading in 0..readings {
            let probe = CountingProbe::after(u64::MAX);
            let clock = CountingClock::after(reading);
            let c = &mut observed(Limits::new(), &probe, &clock);
            let found = (case.call)(&mut session, c).unwrap_err();
            assert_eq!(found.kind(), ErrorKind::DeadlineExceeded, "{id}: {reading}");
            unchanged(&session, c);
        }
        measured.push((id, points, (least[0], least[1]), scopes));
    }
    let expected: Vec<_> = REPRESENTATIVES
        .iter()
        .map(|case| (case.id, case.points, case.least, case.scopes))
        .collect();
    assert_eq!(measured, expected);
}

// A line of a commit is whole or not there at all, and a cancellation while
// it is written leaves the commit as it is.
#[test]
fn a_cancelled_committed_line_leaves_the_commit() {
    let cases: [(RequestTexts, u64); 3] = [
        (("eval", "1/3", &[]), 12),
        (("divrem", "x^3 - 1", &[("divisor", "x - 1")]), 27),
        (
            ("ball", "16", &[("real_lower", "1"), ("real_upper", "2")]),
            79,
        ),
    ];
    let mut measured = Vec::new();
    for (texts, _) in cases {
        let mut session = Session::new();
        let request = request(&session, texts);
        let outcome = session.define("a", &request, &mut fresh());
        assert_eq!(outcome.committed_context_version(), Some(1));
        let before = state(&session);
        let (mut c, probe) = cancelled_after(u64::MAX);
        let whole = serialize(&outcome, &mut c).unwrap();
        let points = probe.polls();
        for point in 0..points {
            let (mut c, probe) = cancelled_after(point);
            let found = serialize(&outcome, &mut c).unwrap_err();
            assert_eq!(found.kind(), ErrorKind::Cancelled);
            assert_eq!(probe.polls(), point + 1);
            assert!(c.output_used() < whole.len() as u64);
            assert_eq!(c.retained(), Storage::ZERO);
            assert_eq!(state(&session), before);
        }
        let (mut c, _) = cancelled_after(points);
        assert_eq!(serialize(&outcome, &mut c).unwrap(), whole);
        measured.push((texts, points));
    }
    assert_eq!(measured, cases);
}

/// The frames of `error` as pairs of a name and an operand index.
pub(crate) fn frames(error: &Error) -> Vec<(&str, u64)> {
    error
        .frames()
        .iter()
        .map(|frame| (frame.name(), frame.operand_index()))
        .collect()
}

// The operation that `session-set` runs enters its nested category under the
// entry frame of `session-set`, whose index counts the entries of the whole
// table: `name` and `operation` are 1 and 2.
#[test]
fn session_set_enters_the_nested_categories_of_the_operation_it_runs() {
    let point = ("point", "root(x^2 - 2, 1)");
    let faults: [(RequestTexts, FaultKind, u64, &str); 5] = [
        (
            ("alg-at", "0/(x^2 - 2)", &[point]),
            FaultKind::OutsideDomain,
            0,
            "algebraic-evaluation",
        ),
        (
            ("rel-and", "1/0 > 0", &[("right", "x > 0")]),
            FaultKind::DivisionByZero,
            0,
            "ineq",
        ),
        (
            ("rel-and", "x > 0", &[("right", "x < y")]),
            FaultKind::UnknownSymbol,
            3,
            "ineq",
        ),
        (
            ("rel-or", "x > 0", &[("right", "x < y")]),
            FaultKind::UnknownSymbol,
            3,
            "ineq",
        ),
        (
            ("rel-not", "1/0 > 0", &[]),
            FaultKind::DivisionByZero,
            0,
            "ineq",
        ),
    ];
    for (texts, kind, index, category) in faults {
        let mut session = Session::new();
        let request = request(&session, texts);
        let outcome = session.define("a", &request, &mut fresh());
        let text = line(&outcome);
        let found = error(outcome);
        assert_eq!(found.kind(), ErrorKind::Fault(kind), "{texts:?}");
        assert_eq!(frames(&found), [("session-set", index), (category, 0)]);
        assert!(text.starts_with("error-at\t"), "{text}");
        assert!(text.ends_with(&format!("\t{index}>{category}#0")), "{text}");
        assert_eq!((session.version(), session.len()), (0, 0));
    }

    // The two others fail there only by the limits and the interruption, here
    // by a cancellation at each of the last charge points of the request, at
    // most 64 of them, which reach into both categories. The nested frame of
    // `complex-embedding` names the entry of `field`, the third here.
    let field = ("field", "field(x^2 - 2, 1)");
    let interrupted: [(RequestTexts, &str, u64); 2] = [
        (
            ("contains", "Ico(0, 3)", &[("point", "1")]),
            "membership",
            0,
        ),
        (("field-value", "1 + 2*a", &[field]), "complex-embedding", 3),
    ];
    for (texts, category, index) in interrupted {
        let mut session = Session::new();
        let request = request(&session, texts);
        let (mut c, probe) = cancelled_after(u64::MAX);
        let outcome = session.define("a", &request, &mut c);
        assert_eq!(outcome.committed_context_version(), Some(1), "{outcome:?}");
        let mut session = Session::new();
        let mut entered = 0;
        let points = probe.polls();
        for point in points.saturating_sub(64)..points {
            let (mut c, _) = cancelled_after(point);
            let found = error(session.define("a", &request, &mut c));
            assert_eq!(found.kind(), ErrorKind::Cancelled);
            if found.frames().len() > 1 {
                assert_eq!(frames(&found), [("session-set", 0), (category, index)]);
                entered += 1;
            }
        }
        assert!(entered > 0, "{category}");
        assert_eq!((session.version(), session.len()), (0, 0));
    }
}

// ---------------------------------------------------------------------------
// Random sessions

/// The seed of the random sessions; session `i` has the seed `SEED + i`.
const SEED: u64 = 0x5EED_0000_0000_0305;

/// The random sessions, and the requests of each.
const SESSIONS: u64 = 256;
const REQUESTS: u64 = 40;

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

/// A request of a random session with its context, and whether it is made to
/// fail.
struct Drawn {
    request: Request,
    context: Context,
    fails: bool,
}

/// A session with the bindings, the assumptions and the version of `session`.
pub(crate) fn copy_of(session: &Session) -> Session {
    let mut copy = Session::new();
    for name in session.bindings.names() {
        let value = session.bindings.get(name).unwrap().clone();
        let change = super::Change::Bind(String::from(name), value);
        copy.bindings.apply(change);
    }
    let assumptions = session.bindings.assumptions().clone();
    copy.bindings.apply(super::Change::Assume(assumptions));
    copy.version = session.version;
    copy
}

/// The operations without a session that a random session runs, by themselves
/// or in `session-set`: `eval` and `simplify`, two on expressions in `x`, and
/// one for each nested category. Each comes with the names that `session-set`
/// binds its value to: `a` and `b` hold numbers, `c` a term in `x`, and `p` and
/// `q` values of other kinds.
fn draw_stateless(rng: &mut SplitMix64) -> (RequestTexts<'static>, &'static [&'static str]) {
    const NUMBERS: [&str; 6] = ["1/3", "a + 1", "a*b", "a - b/2", "1/(b^2 + 1)", "2"];
    const TERMS: [&str; 6] = ["x^2 - 1", "b*x", "(x + a)^3", "c/2 + x", "a - x", "c"];
    const NUMBER: &[&str] = &["a", "b"];
    const TERM: &[&str] = &["c"];
    const OTHER: &[&str] = &["p", "q"];
    match rng.below(11) {
        0..3 => {
            // One in 24 names a value that is no expression.
            let named = rng.below(24) == 0;
            let input = if named { "p + 1" } else { rng.pick(&NUMBERS) };
            (("eval", input, &[]), NUMBER)
        }
        3 | 4 => (("simplify", rng.pick(&TERMS), &[]), TERM),
        5 => (("diff", rng.pick(&TERMS), &[]), TERM),
        6 => {
            let operands: &[_] = rng.pick(&[
                &[("divisor", "x - 1")],
                &[("divisor", "x + a")],
                &[("divisor", "b")],
            ]);
            (("divrem", rng.pick(&TERMS), operands), OTHER)
        }
        7 => {
            let input = rng.pick(&["x^2 + 1", "x + a", "a*x", "0/(x^2 - 2)"]);
            (("alg-at", input, &[("point", "root(t^2 - 2, 1)")]), OTHER)
        }
        8 => {
            let input = rng.pick(&["1 + 2*a", "a^2", "a^(-1)"]);
            (
                ("field-value", input, &[("field", "field(t^2 - 2, 1)")]),
                OTHER,
            )
        }
        9 => {
            let input = rng.pick(&["Ico(0, 3)", "Icc(0, root(t^2 - 2, 1))", "Ioo(-1, 4)"]);
            let operands: &[_] = rng.pick(&[
                &[("point", "a")],
                &[("point", "1")],
                &[("point", "root(t^2 - 2, 1)")],
            ]);
            (("contains", input, operands), OTHER)
        }
        _ => {
            let input = rng.pick(&["x > 0", "x < a", "x^2 < 2", "1/0 > 0"]);
            let operands: &[_] = rng.pick(&[&[("right", "x < 2")], &[("right", "x > b")]]);
            (("rel-and", input, operands), OTHER)
        }
    }
}

/// The request of index `index` of a random session, for `session` as it is:
/// three in eight assign, the first two always, to `a` and `b`, and a quarter
/// carry an error on purpose, besides those of the names and the expressions
/// themselves.
fn draw(rng: &mut SplitMix64, index: u64, session: &Session) -> Drawn {
    const NAMES: [&str; 5] = ["a", "b", "c", "p", "q"];
    let set = |name: &str, (operation, input, operands): RequestTexts| {
        let mut request = Request::new("session-set", "x", input)
            .with_operand("name", name)
            .with_operand("operation", operation);
        for (role, text) in operands {
            request = request.with_operand(role, text);
        }
        request
    };
    let mut request = match (index, rng.below(16)) {
        (0, _) => set("a", ("eval", "1/3", &[])),
        (1, _) => set("b", ("eval", "2", &[])),
        (_, 0..6) => {
            let (texts, names) = draw_stateless(rng);
            // One in 32 has a name that shadows the variable or is no name.
            let name = if rng.below(32) == 0 {
                rng.pick(&["x", "2a", "pi"])
            } else {
                rng.pick(names)
            };
            set(name, texts)
        }
        (_, 6..8) => Request::new("session-get", "x", "").with_operand("name", rng.pick(&NAMES)),
        (_, 8) => Request::new("session-vars", "x", ""),
        (_, 9) => {
            let request = Request::new("session-clear", "x", "");
            if rng.below(16) == 0 {
                request
            } else {
                request.with_operand("name", rng.pick(&NAMES))
            }
        }
        _ => {
            let ((operation, input, operands), _) = draw_stateless(rng);
            let mut request = Request::new(operation, "x", input);
            for (role, text) in operands {
                request = request.with_operand(role, text);
            }
            request
        }
    }
    .with_context_version(session.version());
    let limits = Limits::new()
        .with_max_work(100_000)
        .with_max_nodes(2_000)
        .with_max_exponent(64);
    let mut context = context(limits);
    let fails = rng.below(4) == 0;
    if fails {
        match rng.below(8) {
            0 => {
                let version = session.version() + 1 + rng.below(3);
                request = request.with_context_version(version);
            }
            1 => request = request.with_operand("other", "1"),
            2 => context = self::context(limits.with_max_work(rng.below(2))),
            3 => request.operation = String::from("solve"),
            4 => context = context.with_deadline(0),
            _ => {
                // Cancelled at one of the charge points that the request has in
                // this session, half of the time at one of the last eight.
                let clock = CountingClock::after(u64::MAX);
                let probe = CountingProbe::after(u64::MAX);
                let _ = copy_of(session).execute(&request, &mut observed(limits, &probe, &clock));
                let points = probe.polls();
                let polls = if rng.below(2) == 0 {
                    rng.below(points)
                } else {
                    points - 1 - rng.below(points.min(8))
                };
                context = observed(limits, &CountingProbe::after(polls), &clock);
            }
        }
    }
    Drawn {
        request,
        context,
        fails,
    }
}

/// What a request of a random session did: its work, its outcome, its line and
/// the version after it.
type Trace = (u64, String, String, u64);

/// Runs `requests` random requests from `seed` in a new session, and checks
/// after each that the version counts the commits and that a request without
/// one left the session as it was. The names of the nested frames that an
/// assignment entered go to `entered`.
fn random_session(seed: u64, requests: u64, entered: &mut BTreeSet<String>) -> Vec<Trace> {
    let mut rng = SplitMix64(seed);
    let mut session = Session::new();
    let mut before = state(&session);
    let mut traces = Vec::new();
    for index in 0..requests {
        let Drawn {
            request,
            mut context,
            fails,
        } = draw(&mut rng, index, &session);
        let outcome = session.execute(&request, &mut context);
        let label = format!("request {index}: {request:?}: {outcome:?}");
        assert_eq!(context.retained(), Storage::ZERO, "{label}");
        assert!(!fails || outcome.result().is_err(), "{label}");
        let after = state(&session);
        match outcome.committed_context_version() {
            Some(version) => {
                assert_eq!(version, before.0 + 1, "{label}");
                assert_eq!(after.0, version, "{label}");
                assert!(outcome.result().is_ok(), "{label}");
            }
            None => assert_eq!(after, before, "{label}"),
        }
        if let (Err(found), "session-set") = (outcome.result(), request.operation.as_str()) {
            for frame in found.frames().iter().skip(1) {
                entered.insert(String::from(frame.name()));
            }
        }
        let text = line(&outcome);
        let committed = text.starts_with("committed\t");
        assert_eq!(committed, after.0 > before.0, "{label}");
        traces.push((context.work_used(), format!("{outcome:?}"), text, after.0));
        before = after;
    }
    traces
}

#[test]
fn random_sessions_do_not_panic() {
    let mut entered = BTreeSet::new();
    let (mut errors, mut commits) = (0, 0);
    for index in 0..SESSIONS {
        let seed = SEED + index;
        let run = AssertUnwindSafe(|| random_session(seed, REQUESTS, &mut entered));
        let traces = catch_unwind(run)
            .unwrap_or_else(|_| panic!("the random session {index} with the seed {seed:#x}"));
        for (_, _, text, _) in &traces {
            errors += u64::from(text.starts_with("error"));
            commits += u64::from(text.starts_with("committed\t"));
        }
    }
    // Assignments enter every nested category.
    let categories = [
        "algebraic-evaluation",
        "complex-embedding",
        "ineq",
        "membership",
    ];
    assert!(entered.iter().eq(&categories), "{entered:?}");
    // A quarter to a half of the requests fail, and at least a quarter commit.
    let requests = SESSIONS * REQUESTS;
    let quarter = requests / 4;
    assert!((quarter..2 * quarter).contains(&errors), "{errors} errors");
    assert!(commits >= quarter, "{commits} commits");
}

#[test]
fn the_same_requests_give_the_same_lines() {
    let run = || random_session(SEED, REQUESTS, &mut BTreeSet::new());
    let first = run();
    assert_eq!(first.len(), 40);
    assert_eq!(first, run());
    // The 40 requests have values, commits and errors among them.
    for head in ["value\t", "committed\t", "error"] {
        assert!(
            first.iter().any(|(_, _, text, _)| text.starts_with(head)),
            "{head}"
        );
    }
}
