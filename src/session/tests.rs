//! Unit tests of the session environment: its entries, the check of the
//! version, the order and the storage of a commit, the rules of the names,
//! the replacement of bound names in operands, and what a read costs.
//!
//! They stand beside the module because they set the version of a session and
//! count the bindings that a read looks at.

use crate::command::{Answer, serialize};
use crate::context::{CancelFlag, Storage, StorageCost};
use crate::{
    Context, Error, ErrorKind, FaultKind, LimitAmount, LimitField, LimitId, LimitScope, Limits,
    MathState, Outcome, Request, Result, Settled, execute,
};

use super::Session;
use super::bindings::visits;

/// The operations of this release that need a session, and the one that a
/// later change adds.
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
        let text = value.as_term().unwrap().display(c).unwrap();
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
    }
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
fn a_value_that_is_not_an_expression_is_not_bound() {
    let mut session = Session::new();
    for (operation, input) in [("roots", "x^2 - 2"), ("set", "Ioo(0, 1)")] {
        let found = error(session.define("a", &at(&session, operation, input), &mut fresh()));
        assert_fault(&found, FaultKind::Unsupported, &[("session-set", 0)]);
    }
    assert_eq!((session.version(), session.len()), (0, 0));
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

/// The operation, the input and the operands by role of a request.
type RequestTexts<'a> = (&'a str, &'a str, &'a [(&'a str, &'a str)]);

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
                    assert!(commits < 128, "each step nests at least one level");
                    continue;
                }
                assert_eq!(state(&session), before);
                break error(outcome);
            };
            assert_eq!(exceeded(&found).0, LimitField::Depth, "{found:?}");
            assert!(commits > 32, "{commits}");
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
