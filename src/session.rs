//! The session environment: named values that requests bind and read, under a
//! version that every change advances.
//!
//! A [`Session`] runs requests as the stateless [`execute`](crate::execute)
//! does, and keeps the values that `session-set` binds. A symbol of an operand
//! that the session binds is replaced by its stored term when the operand is
//! read. The request names the version of the session that it was written
//! for, and a request for another version fails before it computes anything.
//! A request computes its whole result on the bindings as they are and only
//! then commits: a request that fails, is cancelled or ends in a mathematical
//! state leaves the session as it was.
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
mod tests;

pub(crate) use bindings::{Bindings, Change};

use crate::command::{self, Answer};
use crate::context::Storage;
use crate::value::Value;
use crate::{
    Context, Error, FaultKind, LimitAmount, LimitExceeded, LimitField, LimitId, LimitScope,
    Outcome, Request, Result, Settled,
};

/// The operation that [`Session::define`] runs.
const SET: &str = "session-set";

/// Named values and the version that counts their changes.
///
/// A new session has the version 0 and no binding. The session holds no
/// context, limits or clock: every method that charges takes the context of
/// its request last, and the bindings count against the limits of that
/// context for as long as a request runs.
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
    /// A session without bindings, at version 0.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// The number of changes that the session has committed; charges nothing.
    #[must_use]
    pub fn version(&self) -> u64 {
        self.version
    }

    /// The number of bindings; charges nothing.
    #[must_use]
    pub fn len(&self) -> usize {
        self.bindings.len()
    }

    /// Whether the session has no binding; charges nothing.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.bindings.is_empty()
    }

    /// Runs `request` in this session and returns its outcome, whose context
    /// version must be the [`version`](Session::version) of the session.
    ///
    /// The steps are those of the stateless [`execute`](crate::execute) with
    /// two more: after the operation is found, the entry charges one unit and
    /// compares the versions, and a mutating operation (`session-set`,
    /// `session-clear`) that ends in a value is committed at the end, which
    /// advances the version by one. The committed version is in
    /// [`Outcome::committed_context_version`]. The commit is done when this
    /// method returns, and nothing undoes it when the line of the outcome
    /// does not fit its limits.
    ///
    /// While the request runs, the storage of the bindings counts against
    /// `max_nodes` and `max_storage_bytes`; `session-clear` counts only the
    /// bindings that it keeps.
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
    ///   scope `Value`, when the bindings after the commit do not fit.
    pub fn execute(&mut self, request: &Request, context: &mut Context) -> Outcome {
        let result = self.run(request, context);
        Outcome::of_session(request, result)
    }

    /// Binds `name` to the value of `request`: the outcome of
    /// [`execute`](Session::execute) on the request of the operation
    /// `session-set` with the entries `name` and `operation` before the
    /// operands of `request`.
    ///
    /// # Errors
    ///
    /// As [`execute`](Session::execute); among them, for the operand of
    /// index 1, `Fault(Unsupported)` for the reserved names `pi`, `i` and
    /// `undefined` and `Fault(InvalidBinding)` for a name that is no symbol
    /// name.
    pub fn define(&mut self, name: &str, request: &Request, context: &mut Context) -> Outcome {
        let mut set = Request::new(SET, &request.variable, &request.input)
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
    /// The request failures of the charges, first of all that of the one unit
    /// charged before the version is compared; `Fault(StaleEnvironment)` when
    /// `expected_version` is not the version of the session; the errors of a
    /// name that cannot be bound, `Fault(Unsupported)` for a reserved name and
    /// `Fault(InvalidBinding)` for any other; and `ResourceLimit` for a name
    /// longer than `max_input_bytes` or a value that exceeds `max_nodes` or
    /// `max_storage_bytes`.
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
    /// The request failures of the charges, first of all that of the one unit
    /// charged before the version is compared; `Fault(StaleEnvironment)` when
    /// `expected_version` is not the version of the session; and
    /// `ResourceLimit` when the list exceeds `max_nodes` or
    /// `max_storage_bytes`.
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
    /// by one.
    ///
    /// # Errors
    ///
    /// The errors of the charge, the version and the name in the order of
    /// [`get`](Session::get), and then `Fault(Internal)`, without a span and
    /// without a frame, on a session whose version is `u64::MAX`. The session
    /// stays unchanged.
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
    /// also on a session without bindings: it advances the version by one.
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
    /// step 2b, steps 3 to 8 on the bindings as they are, and the commit. The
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
    /// of the bindings after `change`, applies the change and returns the new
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

/// Checks that `name` is a name that a session binds: a symbol name that is
/// not reserved. Checks its length and charges its bytes and one unit more
/// before it reads them.
///
/// # Errors
///
/// All without a span: `ResourceLimit` naming `max_input_bytes`, the request
/// failures of the charge, `Fault(Unsupported)` for the reserved names `pi`,
/// `i` and `undefined`, and `Fault(InvalidBinding)` for a text that is no
/// symbol name.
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

/// Reserves `total`, the storage of the bindings, in `context`, as far as the
/// limits have room for it, and returns the rest that has none. A session may
/// hold more than the limits of a later request allow, and the reservation of
/// all the room makes the first check of storage in that request fail.
///
/// The caller restores a mark that it took before, so the token is dropped.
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

/// `error` with the storage `unheld` that [`hold`] found no room for added to
/// the amount that it reports as required: the sum that the request needs
/// with all the bindings. A sum that does not fit in a `u64` is reported as
/// `Bound(u64::MAX)`, as the context does. Any other error stays as it is.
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
