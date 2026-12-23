//! The operations that need a session: `session-set`, `session-get`,
//! `session-vars` and `session-clear`.
//!
//! [`run`] runs steps 3 to 8 of the order of a request on the bindings of a
//! session, which it only reads. A mutating operation returns its change with
//! its answer, and [`Session::execute`](crate::session::Session::execute)
//! commits it at step 9.

use crate::context::Storage;
use crate::number::{Integer, Rational};
use crate::session::{Bindings, Change};
use crate::term::Term;
use crate::value::{List, Text, Value};
use crate::{Context, Error, FaultKind, LimitScope, Result, Settled};

use super::dispatch::{self, CommandOperation, signature};
use super::metadata::{RoleMeta, RolePresence};
use super::operands::{self, Entry, Signature, Table};
use super::values::{answer_of, value_of};
use super::{Answer, Found, Request};

/// The position of the role `name` in the signatures of this module.
const NAME: usize = 0;

/// The signature of `session-set`: required `"name"` and `"operation"`. The
/// table also holds the roles of the operation that `operation` names.
pub(super) const SET_SIGNATURE: Signature = Signature {
    roles: &[
        RoleMeta::new("name", RolePresence::Required, "symbol"),
        RoleMeta::new("operation", RolePresence::Required, "operation"),
    ],
};

/// The signature of `session-get`: required `"name"`.
pub(super) const GET_SIGNATURE: Signature = Signature {
    roles: &[RoleMeta::new("name", RolePresence::Required, "symbol")],
};

/// The signature of `session-vars`, which reads no role and not the input.
pub(super) const VARS_SIGNATURE: Signature = Signature { roles: &[] };

/// The signature of `session-clear`: optional `"name"`.
pub(super) const CLEAR_SIGNATURE: Signature = Signature {
    roles: &[RoleMeta::new("name", RolePresence::Optional, "symbol")],
};

/// Runs the operation `found` on `request` in the session that holds
/// `bindings`: steps 3 to 8 of the order of a request, for every operation of
/// the dispatch table. The change is there exactly when a mutating operation
/// ended in a value.
///
/// The caller restores a mark that it took before the call, which gives back
/// what `session-clear` reserves.
pub(crate) fn run(
    found: Found,
    request: &Request,
    bindings: &Bindings,
    context: &mut Context,
) -> Result<(Settled<Answer>, Option<Change>)> {
    let Found { name, operation } = found;
    match operation {
        CommandOperation::SessionSet => set(name, request, bindings, context),
        CommandOperation::SessionGet => {
            let answer = get(name, request, bindings, context)?;
            Ok((Settled::Value(answer), None))
        }
        CommandOperation::SessionVars => {
            let answer = vars(name, request, bindings, context)?;
            Ok((Settled::Value(answer), None))
        }
        CommandOperation::SessionClear => clear(name, request, bindings, context),
        _ => {
            let settled = dispatch::run(name, operation, request, Some(bindings), context)?;
            Ok((settled, None))
        }
    }
}

/// `session-set`: the value of the operation that the role `operation`
/// names, of any kind, bound to the name of the role `name`. The errors of the
/// operation carry the entry frame of `session-set`, the operation of the
/// request.
fn set(
    name: &'static str,
    request: &Request,
    bindings: &Bindings,
    context: &mut Context,
) -> Result<(Settled<Answer>, Option<Change>)> {
    let (target, operation, table) = check_set_table(name, request, bindings, context)?;
    let answer = match dispatch::run_checked(name, operation, table, request, context)? {
        Settled::Value(answer) => answer,
        Settled::State(state) => return Ok((Settled::State(state), None)),
    };
    let value = operands::in_operand(value_of(&answer, context), name, 0)?;
    let change = Change::Bind(String::from(target), value);
    Ok((Settled::Value(answer), Some(change)))
}

/// Steps 3 and 4 of `session-set`: the name to bind, the operation to run
/// and the table of the roles of that operation.
///
/// An entry before `operation` whose role is not one of `session-set` is kept
/// and judged when `operation` is read, in the order of the table and with
/// its own operand index. Without `operation`, that role is reported missing
/// and the kept entries are not judged.
fn check_set_table<'a>(
    name: &'static str,
    request: &'a Request,
    bindings: &'a Bindings,
    context: &mut Context,
) -> Result<(&'a str, CommandOperation, Table<'a>)> {
    let mut own = operands::empty_roles(&SET_SIGNATURE);
    let mut kept = Vec::new();
    let mut wrapped = None;
    let mut entry = 0;
    while entry < request.operands.len() {
        let operand = &request.operands[entry];
        let index = operands::charge_entry(name, entry, context)?;
        entry += 1;
        if operand.role == "name" || operand.role == "operation" {
            operands::take_entry(name, &SET_SIGNATURE, &mut own, index, operand)?;
            if operand.role == "operation" {
                let operation =
                    operands::in_operand(wrapped_operation(&operand.text), name, index)?;
                let signature = signature(operation);
                let mut roles = operands::empty_roles(&signature);
                for (index, operand) in kept.drain(..) {
                    operands::take_entry(name, &signature, &mut roles, index, operand)?;
                }
                wrapped = Some((operation, signature, roles));
            }
            continue;
        }
        match &mut wrapped {
            Some((_, signature, roles)) => {
                operands::take_entry(name, signature, roles, index, operand)?;
            }
            None => kept.push((index, operand)),
        }
    }
    operands::check_required(&SET_SIGNATURE, &own, context)?;
    let (Some(target), Some((operation, signature, roles))) = (own[NAME].first(), wrapped) else {
        return Err(missing_entry());
    };
    operands::check_required(&signature, &roles, context)?;
    let table = Table {
        roles,
        bindings: Some(bindings),
        bound_name: Some(*target),
    };
    Ok((target.text, operation, table))
}

/// The operation named `text` that `session-set` runs, any operation of the
/// dispatch table that needs no session; every other name is `Unsupported`.
fn wrapped_operation(text: &str) -> Result<CommandOperation> {
    let (_, operation) = dispatch::lookup(text)?;
    if dispatch::requires_session(operation) {
        return Err(Error::new(
            FaultKind::Unsupported,
            None,
            "session-set runs only an operation that needs no session",
        ));
    }
    Ok(operation)
}

/// `session-get`: the value bound to the name of the role `name`, whose copy
/// counts against the limits together with the bindings of the session.
fn get(
    name: &'static str,
    request: &Request,
    bindings: &Bindings,
    context: &mut Context,
) -> Result<Answer> {
    let mut table = operands::check_table(name, &GET_SIGNATURE, &request.operands, context)?;
    let Some(&entry) = table.roles[NAME].first() else {
        return Err(missing_entry());
    };
    table.bound_name = Some(entry);
    operands::start(name, &table, request, context)?;
    let Some(value) = bindings.get(entry.text) else {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::UnknownSymbol,
                None,
                "the session holds no binding of this name",
            ),
            name,
            entry.index,
        ));
    };
    let copy = operands::in_operand(value.clone_checked(context), name, entry.index)?;
    operands::in_operand(answer_of(copy, context), name, entry.index)
}

/// `session-vars`: the bound names in their byte order, as a list of texts;
/// the operation reads nothing of the request but its table, which must be
/// empty.
fn vars(
    name: &'static str,
    request: &Request,
    bindings: &Bindings,
    context: &mut Context,
) -> Result<Answer> {
    operands::check_table(name, &VARS_SIGNATURE, &request.operands, context)?;
    let list = operands::in_operand(name_list(bindings, context), name, 0)?;
    Ok(Answer::List(list))
}

/// The names of `bindings` as a value of the kind `list`. One unit is charged
/// for each name, and the storage of the whole list is checked before any of
/// it is built.
fn name_list(bindings: &Bindings, context: &mut Context) -> Result<Value> {
    let count = bindings.len();
    // `usize` is 64 bits wide on every target of the library.
    context.charge(count as u64)?;
    // A list costs one node and eight bytes, and so does each text, with its
    // bytes.
    let mut storage = Storage::new(1, 8);
    for name in bindings.names() {
        let text = Storage::new(1, (name.len() as u64).saturating_add(8));
        storage = storage.saturating_add(text);
    }
    context.check_storage(storage, LimitScope::Value)?;
    let mut names = Vec::with_capacity(count);
    for name in bindings.names() {
        let text = Text::new(name, context)?;
        names.push(Value::from_text(text, context)?);
    }
    let list = List::from_values(&names, context)?;
    Value::from_list(list, context)
}

/// `session-clear`: removes the binding of the name of the role `name`, or
/// every binding without that role; the answer is the number of bindings
/// removed. A name that is not bound removes nothing and commits all the same.
///
/// Only what the session keeps is held against the limits while the answer
/// is built, and nothing when even that does not fit, which step 9 reports.
/// So a session over the limits of a request can be cleared by it.
fn clear(
    name: &'static str,
    request: &Request,
    bindings: &Bindings,
    context: &mut Context,
) -> Result<(Settled<Answer>, Option<Change>)> {
    let mut table = operands::check_table(name, &CLEAR_SIGNATURE, &request.operands, context)?;
    table.bound_name = table.roles[NAME].first().copied();
    operands::start(name, &table, request, context)?;
    let (removed, change) = match table.bound_name {
        Some(Entry { text, .. }) => (
            u64::from(bindings.get(text).is_some()),
            Change::Remove(String::from(text)),
        ),
        None => (bindings.len() as u64, Change::Clear),
    };
    // The caller gives the reservation back when it restores its mark.
    let _ = context.reserve(bindings.total_after(&change));
    let count = operands::in_operand(
        Term::number(Rational::from(Integer::from(removed)), context),
        name,
        0,
    )?;
    Ok((Settled::Value(Answer::Term(count)), Some(change)))
}

/// The error of a required entry that step 4 let through.
fn missing_entry() -> Error {
    Error::new(
        FaultKind::Internal,
        None,
        "a required entry of a session operation is missing after its check",
    )
}
