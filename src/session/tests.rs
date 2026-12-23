//! Unit tests of the session environment: its entries, the check of the
//! version, the order and the storage of a commit, the rules of the names,
//! the replacement of bound names in operands, the values of every kind, what a
//! read costs, and the failure of representative and random requests at every
//! charge.
//!
//! They stand beside the module because they set the version of a session,
//! count the bindings that a read looks at and read the storage pool.

use std::collections::BTreeSet;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::command::{Answer, serialize};
use crate::context::{CancelFlag, CancelProbe, Clock, Storage, StorageCost};
use crate::value::{List, Text, Value, find_kind};
use crate::{
    Context, Error, ErrorKind, FaultKind, LimitAmount, LimitField, LimitId, LimitScope, Limits,
    MathState, Outcome, Request, Result, Settled, execute,
};

use super::Session;
use super::bindings::visits;

/// The operations that need a session.
const SESSION_ONLY: [&str; 4] = [
    "session-set",
    "session-clear",
    "session-get",
    "session-vars",
];

/// A name of 64 bytes, longer than the storage of a small value.
const LONG_NAME: &str = "n123456789012345678901234567890123456789012345678901234567890123";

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

/// The operation, the input and the operands by role of a request.
type RequestTexts<'a> = (&'a str, &'a str, &'a [(&'a str, &'a str)]);

/// The request of `texts` in the variable `x`, for the present version of
/// `session`.
fn request(session: &Session, texts: RequestTexts) -> Request {
    let (operation, input, operands) = texts;
    let mut request = at(session, operation, input);
    for (role, text) in operands {
        request = request.with_operand(role, text);
    }
    request
}

/// Binds `name` to the value of `operation` on `input`, which succeeds.
fn bind(session: &mut Session, name: &str, operation: &str, input: &str) {
    let request = at(session, operation, input);
    let outcome = session.define(name, &request, &mut fresh());
    assert!(outcome.result().is_ok(), "{name}: {outcome:?}");
    assert_eq!(outcome.committed_context_version(), Some(session.version()));
}

/// The line of `outcome` under the default limits, without its line feed.
fn line(outcome: &Outcome) -> String {
    let bytes = serialize(outcome, &mut fresh()).unwrap();
    let text = String::from_utf8(bytes).unwrap();
    text.strip_suffix('\n').unwrap().to_owned()
}

/// The line of `request` in `session` under the default limits.
fn run(session: &mut Session, request: &Request) -> String {
    line(&session.execute(request, &mut fresh()))
}

/// The text of the value of `operation` on `input` in `session`, which
/// commits nothing.
fn value(session: &mut Session, operation: &str, input: &str) -> String {
    let request = at(session, operation, input);
    let text = run(session, &request);
    let expected = format!("value\t0\t{}\t0\t", session.version());
    text.strip_prefix(&expected)
        .unwrap_or_else(|| panic!("{input}: {text}"))
        .to_owned()
}

/// The error of `outcome`, which commits nothing.
fn error(outcome: Outcome) -> Error {
    assert_eq!(outcome.committed_context_version(), None);
    outcome.into_result().unwrap_err()
}

/// Asserts that `error` is the fault `kind`, without a span, whose cause
/// frames are `frames`.
fn assert_fault(error: &Error, kind: FaultKind, frames: &[(&str, u64)]) {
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
fn exceeded(error: &Error) -> (LimitField, Option<LimitScope>, LimitAmount) {
    let exceeded = error
        .exceeded()
        .unwrap_or_else(|| panic!("no limit: {error:?}"));
    let LimitId::Field(field) = exceeded.id() else {
        panic!("a parameter: {error:?}");
    };
    (*field, exceeded.scope(), exceeded.amount())
}

/// What a session holds: its version and, for each name, the text and the
/// storage of the value.
fn state(session: &Session) -> (u64, Storage, Vec<(String, String, Storage)>) {
    let c = &mut fresh();
    let mut bindings = Vec::new();
    for name in session.list_names(session.version(), c).unwrap() {
        let value = session.get(&name, session.version(), c).unwrap().unwrap();
        let text = value.display(c).unwrap();
        bindings.push((name, text, value.storage()));
    }
    (session.version(), session.bindings.total(), bindings)
}

/// The storage of the value that `name` has in `session`.
fn storage_of(session: &Session, name: &str) -> Storage {
    session.bindings.get(name).unwrap().storage()
}

/// Asserts that `session` binds `names` and no other, and that it counts the
/// storage of their values and the bytes of the names, and nothing else.
fn assert_total(session: &Session, names: &[&str]) {
    assert_eq!(session.len(), names.len());
    let mut total = Storage::ZERO;
    for name in names {
        total = total
            .saturating_add(storage_of(session, name))
            .saturating_add(Storage::new(0, name.len() as u64));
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
        let request = at(&session, "session-clear", "").with_operand("name", name);
        let found = error(session.execute(&request, &mut fresh()));
        assert_fault(&found, kind, &[("session-clear", 1)]);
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
fn session_set_wraps_no_session_operation() {
    let mut session = Session::new();
    for name in SESSION_ONLY.into_iter().chain(["solve"]) {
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
    // `b/b` cancels and leaves its condition, in which `b` is replaced.
    let request = at(&session, "fexpr", "b/b").with_operand("scope", "x: real");
    let found = run(&mut session, &request);
    let written = Request::new("fexpr", "x", "(x - 1)/(x - 1)")
        .with_operand("scope", "x: real")
        .with_context_version(1);
    assert_eq!(found, line(&execute(&written, &mut fresh())));
    assert!(found.contains("!= 0"), "{found}");
    bind(&mut session, "b", "eval", "0");
    let request = at(&session, "fexpr", "b/b");
    let found = error(session.execute(&request, &mut fresh()));
    assert_fault(&found, FaultKind::OutsideDomain, &[("fexpr", 0)]);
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

    // An operand: what the stateless entry charges, the version, the walk for
    // the free symbols, the bytes of each of them and one unit, bound or not,
    // and the replacement of those that are bound.
    let third = session.bindings.get("ab").unwrap().as_term().unwrap();
    let third = [(String::from("ab"), third.clone())];
    for (input, names, replaced, value) in [
        ("fghij + uv", 6 + 3, false, "fghij + uv"),
        ("ab + fghij", 3 + 6, true, "1/3 + fghij"),
    ] {
        let mut request = Request::new("simplify", "x", input);
        let c = &mut fresh();
        assert!(execute(&request, c).result().is_ok());
        let stateless = c.work_used();
        let term = crate::syntax::parse(input, &mut fresh()).unwrap();
        let c = &mut fresh();
        assert_eq!(term.free_symbols(c).unwrap().len(), 2);
        if replaced {
            crate::functions::substitute_operand(&term, &third, c).unwrap();
        }
        let reading = c.work_used();
        request.context_version = 2;
        let c = &mut fresh();
        let outcome = session.execute(&request, c);
        assert_eq!(line(&outcome), format!("value\t0\t2\t0\t{value}"));
        assert_eq!(c.work_used(), stateless + 1 + reading + names, "{input}");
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

// ---------------------------------------------------------------------------
// The values of every kind

/// For each value kind but `term` and `list` a request whose value has it.
const TYPED_VALUES: [(&str, RequestTexts); 26] = [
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
    assert_eq!(kinds.len(), 27);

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
// names, and `session-vars` is not one that `session-set` runs, so this test
// commits its list as step 9 does.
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
}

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

const REPRESENTATIVES: [Representative; 13] = [
    Representative {
        id: "B01",
        build: Session::new,
        call: |session, c| {
            let operands = &[("name", "a"), ("operation", "eval")];
            call(session, ("session-set", "1/3", operands), c)
        },
        points: 29,
        least: (3, 7),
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
        points: 62,
        least: (6, 27),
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
    },
    Representative {
        id: "B05",
        build: three_bindings,
        call: |session, c| call(session, ("session-clear", "", &[("name", "b")]), c),
        points: 4,
        least: (5, 28),
    },
    Representative {
        id: "B06",
        build: three_bindings,
        call: |session, c| call(session, ("session-clear", "", &[]), c),
        points: 2,
        least: (1, 6),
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
    },
    Representative {
        id: "B08",
        build: three_bindings,
        call: |session, c| call(session, ("session-vars", "", &[]), c),
        points: 20,
        least: (9, 65),
    },
    Representative {
        id: "B09",
        build: three_bindings,
        call: |session, c| call(session, ("eval", "a*b + 1", &[]), c),
        points: 79,
        least: (10, 45),
    },
    Representative {
        id: "B10 get",
        build: three_bindings,
        call: |session, c| session.get("c", 3, c).map(|_| ()),
        points: 3,
        least: (3, 15),
    },
    Representative {
        id: "B10 list_names",
        build: three_bindings,
        call: |session, c| session.list_names(3, c).map(|_| ()),
        points: 3,
        least: (3, 3),
    },
    Representative {
        id: "B10 remove",
        build: three_bindings,
        call: |session, c| session.remove("b", 3, c).map(|_| ()),
        points: 2,
        least: (0, 0),
    },
    Representative {
        id: "B10 clear",
        build: three_bindings,
        call: |session, c| session.clear(3, c).map(|_| ()),
        points: 1,
        least: (0, 0),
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
        let Err(found) = (case.call)(&mut session, c) else {
            return value;
        };
        let (found_field, _, amount) = exceeded(&found);
        assert_eq!(found_field, field, "{}: {found:?}", case.id);
        assert!(amount.value() > value, "{}: {found:?}", case.id);
        assert_eq!(c.retained(), Storage::ZERO, "{}", case.id);
        assert_eq!(state(&session), before, "{}", case.id);
        value = amount.value();
    }
}

// Every representative call commits or returns its whole result under exactly
// the work and the storage that it needs, and fails under one unit less, at a
// cancellation at each of its charge points and at an expiry at each reading
// of the clock. Every failure leaves the bindings, the version and the
// retained storage as they were.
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
        (case.call)(&mut session, c).unwrap();
        let (work, points, readings) = (c.work_used(), probe.polls(), clock.readings());
        assert_eq!(c.retained(), Storage::ZERO, "{id}");
        let after = state(&session);
        let succeeds = |limits: Limits| {
            let mut session = fresh_session();
            let c = &mut context(limits);
            (case.call)(&mut session, c).unwrap_or_else(|found| panic!("{id}: {found:?}"));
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
        for (field, limits) in [
            (LimitField::Nodes, nodes),
            (LimitField::StorageBytes, bytes),
        ] {
            let needed = least_storage(case, field, limits);
            succeeds(limits(needed));
            if let Some(less) = needed.checked_sub(1) {
                let c = &mut context(limits(less));
                let found = (case.call)(&mut session, c).unwrap_err();
                assert_eq!(
                    exceeded(&found),
                    (
                        field,
                        Some(LimitScope::Value),
                        LimitAmount::Required(needed)
                    ),
                    "{id}"
                );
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
        measured.push((id, points, (least[0], least[1])));
    }
    let expected: Vec<_> = REPRESENTATIVES
        .iter()
        .map(|case| (case.id, case.points, case.least))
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
fn frames(error: &Error) -> Vec<(&str, u64)> {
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

/// A session with the bindings and the version of `session`.
fn copy_of(session: &Session) -> Session {
    let mut copy = Session::new();
    for name in session.bindings.names() {
        let value = session.bindings.get(name).unwrap().clone();
        let change = super::Change::Bind(String::from(name), value);
        copy.bindings.apply(change);
    }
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
