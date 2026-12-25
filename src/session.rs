//! The session environment: named values that requests bind and read, and what
//! they assume of the symbols, under a version that every change advances.
//!
//! A [`Session`] runs requests as the stateless [`execute`](crate::execute)
//! does, and keeps the values that `session-set` binds and the assumptions that
//! `assume` adds. A symbol of an operand that the session binds is replaced by
//! its stored term when the operand is read, and an operation that computes
//! under a scope assumes what the session assumes as well. A request names the
//! version of the session that it was written for, and fails before it computes
//! anything when the session has another. It computes its whole result on the
//! session as it is and only then commits, so one that fails, is cancelled or
//! ends in a mathematical state leaves the session as it was.
//!
//! ```
//! use kalyx::command::serialize;
//! use kalyx::context::CancelFlag;
//! use kalyx::session::Session;
//! use kalyx::{Context, Limits, Request};
//!
//! let fresh = || Context::new(Limits::new(), CancelFlag::new());
//! let mut session = Session::new();
//!
//! // Binds `a` to the value of the request, which advances the version.
//! let mut context = fresh();
//! let outcome = session.define("a", &Request::new("eval", "x", "1/3"), &mut context);
//! assert_eq!(outcome.committed_context_version(), Some(1));
//! let line = serialize(&outcome, &mut context)?;
//! assert_eq!(line, b"committed\t0\t0\t0\t1\tterm\t1/3\t-\t-\n");
//!
//! // Every later request reads `a` as its value and names the version 1.
//! let mut context = fresh();
//! let request = Request::new("eval", "x", "a + 1/6").with_context_version(session.version());
//! let outcome = session.execute(&request, &mut context);
//! assert_eq!(serialize(&outcome, &mut context)?, b"value\t0\t1\t0\t1/2\n");
//! # Ok::<(), kalyx::Error>(())
//! ```
//!
//! The rules of this module are stated in the component contract,
//! `docs/components/session/contract.md`.

mod bindings;
#[cfg(test)]
pub(crate) mod tests;

pub(crate) use bindings::{Bindings, Change};

use crate::command::{self, Answer};
use crate::context::Storage;
use crate::value::Value;
use crate::{
    Context, Error, FaultKind, LimitAmount, LimitExceeded, LimitField, LimitId, LimitScope,
    Outcome, Request, Result, Settled,
};

/// Named values, assumptions and the version that counts their changes.
///
/// A new session has the version 0, no binding and no assumption. The session
/// holds no context, limits or clock: every method that charges takes the
/// context of its request last, and the bindings and the assumptions count
/// against the limits of that context for as long as a request runs.
///
/// A session holds reference-counted values, so it cannot move to another
/// thread:
///
/// ```compile_fail,E0277
/// let session = kalyx::session::Session::new();
/// std::thread::spawn(move || drop(session));
/// ```
#[derive(Debug, Default)]
pub struct Session {
    bindings: Bindings,
    version: u64,
}

impl Session {
    /// A session without bindings and assumptions, at version 0.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// The number of changes that the session has committed; charges nothing.
    #[must_use]
    pub fn version(&self) -> u64 {
        self.version
    }

    /// The number of bindings, without the assumptions; charges nothing.
    #[must_use]
    pub fn len(&self) -> usize {
        self.bindings.len()
    }

    /// Whether the session has no binding, whatever it assumes; charges nothing.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.bindings.is_empty()
    }

    /// Runs `request`, whose context version must be the
    /// [`version`](Session::version) of the session.
    ///
    /// The steps are those of the stateless [`execute`](crate::execute) with
    /// two more: after the operation is found, one unit is charged and the
    /// versions are compared, and `session-set`, `session-clear` and `assume`
    /// commit a value at the end, which advances the version by one and gives
    /// the outcome its [committed version](Outcome::committed_context_version).
    /// A commit stays when the line of the outcome does not fit its limits.
    ///
    /// While the request runs, the storage of the bindings and of the
    /// assumptions counts against `max_nodes` and `max_storage_bytes`;
    /// `session-clear` counts only what it keeps, the assumptions among it.
    ///
    /// # Errors
    ///
    /// The outcome holds the errors of the stateless entry, and, each without
    /// a span and without a frame and with the session unchanged:
    ///
    /// - `Fault(StaleEnvironment)` for a request of another version;
    /// - `Fault(Internal)` for a commit on a session whose version is
    ///   `u64::MAX`;
    /// - `ResourceLimit` naming `max_nodes` or `max_storage_bytes`, at the
    ///   scope `Value`, when the bindings and the assumptions after the commit
    ///   do not fit.
    pub fn execute(&mut self, request: &Request, context: &mut Context) -> Outcome {
        Outcome::of(request, self.run(request, context))
    }

    /// Binds `name` to the value of `request`: the outcome of
    /// [`execute`](Session::execute) on the request of the operation
    /// `session-set` with the entries `name` and `operation` before the
    /// operands of `request`.
    ///
    /// # Errors
    ///
    /// As [`execute`](Session::execute), and those of `name`, the operand of
    /// index 1, for a name that [`get`](Session::get) rejects.
    pub fn define(&mut self, name: &str, request: &Request, context: &mut Context) -> Outcome {
        let mut set = Request::new("session-set", &request.variable, &request.input)
            .with_operand("name", name)
            .with_operand("operation", &request.operation)
            .with_input_version(request.input_version)
            .with_context_version(request.context_version)
            .with_settings(request.settings.clone())
            .with_settings_version(request.settings_version);
        set.operands.extend_from_slice(&request.operands);
        self.execute(&set, context)
    }

    /// A copy of the value bound to `name`, or `None` when the session does
    /// not bind it. The copy shares the storage of the binding, and only its
    /// own storage, without that of the session, is checked.
    ///
    /// # Errors
    ///
    /// In this order: the request failures of the charge;
    /// `Fault(StaleEnvironment)` for another `expected_version`;
    /// `ResourceLimit` for a name beyond `max_input_bytes`; `Fault(Unsupported)`
    /// for a reserved name and `Fault(InvalidBinding)` for any other name that
    /// cannot be bound; and `ResourceLimit` for a value beyond the storage limits.
    pub fn get(
        &self,
        name: &str,
        expected_version: u64,
        context: &mut Context,
    ) -> Result<Option<Value>> {
        self.check_version(expected_version, context)?;
        check_name(name, context)?;
        match self.bindings.get(name) {
            Some(value) => Ok(Some(value.clone_checked(context)?)),
            None => Ok(None),
        }
    }

    /// The bound names, in the byte order of their UTF-8 text. The storage of
    /// the list, one node and the bytes of each name, is checked and charged
    /// before the list is allocated.
    ///
    /// # Errors
    ///
    /// Those of [`get`](Session::get) up to the version, and `ResourceLimit`
    /// when the list exceeds `max_nodes` or `max_storage_bytes`.
    pub fn list_names(&self, expected_version: u64, context: &mut Context) -> Result<Vec<String>> {
        self.check_version(expected_version, context)?;
        let count = self.bindings.len();
        // `usize` is 64 bits wide on every target of the library.
        context.charge(count as u64)?;
        let mut bytes: u64 = 0;
        for name in self.bindings.names() {
            bytes = bytes.saturating_add(name.len() as u64);
        }
        context.check_storage(Storage::new(count as u64, bytes), LimitScope::Value)?;
        context.charge(bytes)?;
        let mut names = Vec::with_capacity(count);
        for name in self.bindings.names() {
            names.push(String::from(name));
        }
        Ok(names)
    }

    /// Removes the binding of `name` and returns whether there was one. A
    /// success is a commit, also when there was none: it advances the version
    /// by one. It removes a binding only: the assumptions of the session are not
    /// bindings, so they stay.
    ///
    /// # Errors
    ///
    /// Those of [`get`](Session::get) up to the name, then `Fault(Internal)` on
    /// a session whose version is `u64::MAX`; the session stays unchanged.
    pub fn remove(
        &mut self,
        name: &str,
        expected_version: u64,
        context: &mut Context,
    ) -> Result<bool> {
        self.check_version(expected_version, context)?;
        check_name(name, context)?;
        let version = self.next_version()?;
        let removed = self.bindings.apply(Change::Remove(String::from(name)));
        self.version = version;
        Ok(removed > 0)
    }

    /// Removes every binding and returns their number. A success is a commit,
    /// also on a session without bindings: it advances the version by one. It
    /// removes and counts bindings only: the assumptions of the session are not
    /// bindings, so they stay.
    ///
    /// # Errors
    ///
    /// As [`remove`](Session::remove), without those of a name.
    pub fn clear(&mut self, expected_version: u64, context: &mut Context) -> Result<usize> {
        self.check_version(expected_version, context)?;
        let version = self.next_version()?;
        let removed = self.bindings.apply(Change::Clear);
        self.version = version;
        Ok(removed)
    }

    /// The steps of `request` in their order: the settings and the operation,
    /// step 2b, steps 3 to 8 on the session as it is, and the commit. The
    /// version is there when the request committed.
    fn run(
        &mut self,
        request: &Request,
        context: &mut Context,
    ) -> Result<(Settled<Answer>, Option<u64>)> {
        let found = command::find(request)?;
        self.check_version(request.context_version, context)?;
        let mark = context.mark();
        // `session-clear` holds what it keeps once it knows its name.
        let unheld = if found.is_clear() {
            Storage::ZERO
        } else {
            hold(self.bindings.total(), context)
        };
        let result = command::run_in_session(found, request, &self.bindings, context);
        context.restore(mark);
        let (settled, change) = match result {
            Ok(done) => done,
            Err(error) => return Err(with_unheld(error, unheld)),
        };
        match change {
            Some(change) => Ok((settled, Some(self.commit(change, context)?))),
            None => Ok((settled, None)),
        }
    }

    /// Step 9 of the order of a request: checks the version, then the storage
    /// of the session after `change`, applies the change and returns the new
    /// version. Neither check charges, and a failure of either changes
    /// nothing.
    fn commit(&mut self, change: Change, context: &Context) -> Result<u64> {
        let version = self.next_version()?;
        context.check_storage(self.bindings.total_after(&change), LimitScope::Value)?;
        self.bindings.apply(change);
        self.version = version;
        Ok(version)
    }

    /// Charges one unit, then compares `expected` with the version.
    fn check_version(&self, expected: u64, context: &mut Context) -> Result<()> {
        context.charge(1)?;
        if expected == self.version {
            Ok(())
        } else {
            Err(Error::new(
                FaultKind::StaleEnvironment,
                None,
                "the session has changed: the request names another version of it",
            ))
        }
    }

    /// The version after one more commit.
    fn next_version(&self) -> Result<u64> {
        match self.version.checked_add(1) {
            Some(version) => Ok(version),
            None => Err(Error::new(
                FaultKind::Internal,
                None,
                "the session cannot count another commit",
            )),
        }
    }
}

/// Checks that `name` is a name that a session binds: `Fault(Unsupported)` for
/// the reserved names `pi`, `i` and `undefined`, and `Fault(InvalidBinding)`
/// for a text that is no symbol name, both without a span. Checks its length
/// against `max_input_bytes` and charges its bytes and one unit more before it
/// reads them.
pub(crate) fn check_name(name: &str, context: &mut Context) -> Result<()> {
    // `usize` is 64 bits wide on every target of the library.
    let bytes = name.len() as u64;
    context.check(LimitField::InputBytes, bytes)?;
    context.charge(bytes.saturating_add(1))?;
    if crate::term::is_reserved(name.as_bytes()) {
        return Err(Error::new(
            FaultKind::Unsupported,
            None,
            "a reserved name cannot be bound: pi, i and undefined",
        ));
    }
    match crate::term::check_name(name) {
        Ok(()) => Ok(()),
        Err(_) => Err(Error::new(
            FaultKind::InvalidBinding,
            None,
            "a name to bind is a letter or `_` followed by letters, digits and `_`",
        )),
    }
}

/// Reserves `total`, the storage of the session, in `context`, as far as the
/// limits have room for it, and returns the rest that has none: a session may
/// hold more than the limits of a later request allow. The caller restores a
/// mark that it took before, so the token is dropped.
fn hold(total: Storage, context: &mut Context) -> Storage {
    let retained = context.retained();
    let limits = context.limits();
    let room = Storage::new(
        limits.get(LimitField::Nodes),
        limits.get(LimitField::StorageBytes),
    )
    .saturating_sub(retained);
    let held = Storage::new(total.nodes.min(room.nodes), total.bytes.min(room.bytes));
    match context.reserve(held) {
        Ok(_) => total.saturating_sub(held),
        // Unreachable, since `held` fits the room; then nothing is held.
        Err(_) => total,
    }
}

/// `error` with `unheld`, what [`hold`] found no room for, added to the storage
/// that it requires, `Bound(u64::MAX)` for a sum beyond a `u64`.
fn with_unheld(error: Error, unheld: Storage) -> Error {
    let Some(exceeded) = error.exceeded() else {
        return error;
    };
    let missing = match (exceeded.id(), exceeded.scope()) {
        (LimitId::Field(LimitField::Nodes), Some(_)) => unheld.nodes,
        (LimitId::Field(LimitField::StorageBytes), Some(_)) => unheld.bytes,
        _ => 0,
    };
    let LimitAmount::Required(amount) = exceeded.amount() else {
        return error;
    };
    if missing == 0 {
        return error;
    }
    let amount = match amount.checked_add(missing) {
        Some(sum) => LimitAmount::Required(sum),
        None => LimitAmount::Bound(u64::MAX),
    };
    let exceeded = LimitExceeded::new(
        exceeded.id().clone(),
        exceeded.scope(),
        exceeded.allowed(),
        amount,
    );
    let mut changed = Error::resource_limit(exceeded, error.span());
    for frame in error.frames().iter().rev() {
        changed = changed.with_outer_frame(frame.clone());
    }
    changed
}
