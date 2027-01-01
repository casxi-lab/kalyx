//! The operations that need a session: `session-set`, `session-get`,
//! `session-vars`, `session-clear`, `assume`, `assumptions`, `series-coeff`,
//! `fn` and `call`.
//!
//! [`run`] runs steps 3 to 8 of the order of a request on the bindings and the
//! assumptions of a session, which it only reads. A mutating operation returns
//! its change with its answer, and
//! [`Session::execute`](crate::session::Session::execute) commits it at step 9.

use crate::context::{Storage, StorageCost};
use crate::functions::{MAX_SERIES_POWER, SeriesExpansion};
use crate::number::{Integer, Rational};
use crate::session::{Bindings, Change};
use crate::term::Term;
use crate::value::{List, Text, Value};
use crate::{Context, Error, FaultKind, LimitField, LimitScope, Result, Settled, Span};

use super::bindings::ascii_trim_bounds;
use super::dispatch::{self, CommandOperation, signature};
use super::metadata::{RoleMeta, RolePresence};
use super::operands::{self, Entry, Reading, Signature, Table, settled};
use super::program;
use super::values::{answer_of, copied, value_of};
use super::{Answer, Found, Request};

/// The position of the role `name` in the signatures of this module.
const NAME: usize = 0;

/// The position of the only role of `assume`, `assumptions` and
/// `series-coeff`.
const ROLE: usize = 0;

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

/// The signature of `assume`: optional `"mode"`.
pub(super) const ASSUME_SIGNATURE: Signature = Signature {
    roles: &[RoleMeta::new("mode", RolePresence::Optional, "assume_mode")],
};

/// The signature of `assumptions`, which does not read the input: repeatable
/// `"scope"`.
pub(super) const ASSUMPTIONS_SIGNATURE: Signature = Signature {
    roles: &[RoleMeta::new(
        "scope",
        RolePresence::Repeatable,
        "scope_input",
    )],
};

/// The signature of `series-coeff`: required `"power"`.
pub(super) const SERIES_COEFF_SIGNATURE: Signature = Signature {
    roles: &[RoleMeta::new("power", RolePresence::Required, "input")],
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
        CommandOperation::SessionClear => clear(name, request, bindings, context),
        CommandOperation::Assume => assume(name, request, bindings, context),
        CommandOperation::Fn => function(name, request, bindings, context),
        _ => {
            let signature = signature(operation);
            let mut table = operands::check_table(name, &signature, &request.operands, context)?;
            table.bindings = Some(bindings.named());
            let settled = run_checked(name, operation, table, request, bindings, context)?;
            Ok((settled, None))
        }
    }
}

/// Steps 5 to 8 of the order of a request for an operation that commits
/// nothing, the one of the request or the one that `session-set` runs under its
/// own name `name`: as the stateless entry has them for an operation that needs
/// no session.
fn run_checked(
    name: &'static str,
    operation: CommandOperation,
    table: Table<'_>,
    request: &Request,
    bindings: &Bindings,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    let answer = match operation {
        CommandOperation::SessionVars => vars(name, &table, request, bindings, context)?,
        CommandOperation::Assumptions => assumptions(name, &table, request, bindings, context)?,
        CommandOperation::SeriesCoeff => {
            let answer = series_coeff(name, &table, request, context);
            return settled(answer.map(Settled::Value));
        }
        CommandOperation::Call => return settled(program::call(name, &table, request, context)),
        _ => return dispatch::run_checked(name, operation, table, request, context),
    };
    Ok(Settled::Value(answer))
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
    let answer = match run_checked(name, operation, table, request, bindings, context)? {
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
        bindings: Some(bindings.named()),
        bound_name: Some(*target),
        binds: operands::Binds::Nothing,
    };
    Ok((target.text, operation, table))
}

/// The operation named `text` that `session-set` runs: any operation of the
/// dispatch table that needs no session, and one that needs a session when it
/// commits nothing and reads no role of the name of a role of `session-set`,
/// whose entry its own table could not hold; every other name is `Unsupported`.
fn wrapped_operation(text: &str) -> Result<CommandOperation> {
    let (_, operation) = dispatch::lookup(text)?;
    if dispatch::requires_session(operation) {
        let roles = signature(operation).roles;
        let mut runs = !dispatch::mutates(operation);
        let mut role = 0;
        while role < roles.len() {
            runs = runs && !matches!(roles[role].name, "name" | "operation");
            role += 1;
        }
        if !runs {
            return Err(Error::new(
                FaultKind::Unsupported,
                None,
                "session-set runs no operation that changes the session or that reads a role name or operation",
            ));
        }
    }
    Ok(operation)
}

/// `session-get`: the value bound to the name of the role `name`, whose copy
/// counts against the limits together with the bindings and the assumptions of
/// the session.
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
            Error::new(FaultKind::UnknownSymbol, None, operands::UNBOUND),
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
    table: &Table<'_>,
    request: &Request,
    bindings: &Bindings,
    context: &mut Context,
) -> Result<Answer> {
    operands::start(name, table, request, context)?;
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

/// `assume`: the assumptions of the session once the facts of the input are
/// added to them or, with the mode `replace`, put in their place. The input is a
/// scope, `-` for no fact, or the name of a stored scope. The request commits
/// also when nothing changes.
///
/// The answer and the change hold a copy each. The assumptions that the session
/// gives up stay held against the limits until the commit, so even fewer facts
/// may not fit a session that is full.
fn assume(
    name: &'static str,
    request: &Request,
    bindings: &Bindings,
    context: &mut Context,
) -> Result<(Settled<Answer>, Option<Change>)> {
    let mut table = operands::check_table(name, &ASSUME_SIGNATURE, &request.operands, context)?;
    table.bindings = Some(bindings.named());
    operands::start(name, &table, request, context)?;
    // `-` and a name do not reach the parser, whose check of an input without an
    // operand table this is.
    let input = request.input.as_str();
    // `usize` is 64 bits wide on every target of the library.
    let bytes = input.len() as u64;
    let whole = Span::new(0, input.len());
    operands::in_operand(
        context.check_at(LimitField::InputBytes, bytes, whole),
        name,
        0,
    )?;
    let written = operands::in_operand(operands::read_facts(&table, input, context), name, 0)?;
    let replaces = match table.roles[ROLE].first() {
        Some(entry) => operands::in_operand(is_replace(entry.text, context), name, entry.index)?,
        None => false,
    };
    let scope = if replaces {
        written
    } else {
        let merged = operands::with_session_scope(&table, written, context);
        operands::in_operand(merged, name, 0)?
    };
    let kept = operands::in_operand(copied(&scope, scope.storage(), context), name, 0)?;
    let answer = Settled::Value(Answer::AssumptionScope(scope));
    Ok((answer, Some(Change::Assume(kept))))
}

/// Whether `text`, the mode of `assume`, is `replace` and not `merge`, with
/// ASCII white space around it allowed; `Fault(Syntax)` with the span of the word
/// for any other. Charges the bytes of the text and one unit.
fn is_replace(text: &str, context: &mut Context) -> Result<bool> {
    // `usize` is 64 bits wide on every target of the library.
    context.charge((text.len() as u64).saturating_add(1))?;
    let (start, end) = ascii_trim_bounds(text, 0, text.len());
    match text.get(start..end) {
        Some("merge") => Ok(false),
        Some("replace") => Ok(true),
        _ => Err(Error::new(
            FaultKind::Syntax,
            Span::new(start, end),
            "expected merge or replace",
        )),
    }
}

/// `assumptions`: what the session assumes, or, with entries of the role
/// `scope`, what these scopes assume together without the session, merged in the
/// order of the table once all are read. An error of a merge names the entry
/// that it added.
fn assumptions(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    bindings: &Bindings,
    context: &mut Context,
) -> Result<Answer> {
    operands::start(name, table, request, context)?;
    let mut scopes = Vec::with_capacity(table.roles[ROLE].len());
    for entry in &table.roles[ROLE] {
        let scope = operands::read_facts(table, entry.text, context);
        scopes.push((operands::in_operand(scope, name, entry.index)?, entry.index));
    }
    let mut scopes = scopes.into_iter();
    let Some((mut merged, _)) = scopes.next() else {
        let scope = bindings.assumptions();
        let copy = operands::in_operand(copied(scope, scope.storage(), context), name, 0)?;
        return Ok(Answer::AssumptionScope(copy));
    };
    for (scope, index) in scopes {
        merged = operands::in_operand(merged.merge(&scope, context), name, index)?;
    }
    Ok(Answer::AssumptionScope(merged))
}

/// `fn`: the user function that the input defines, bound to its name. It has
/// captured the values that the session binds to its free names.
///
/// The answer and the change share the function.
fn function(
    name: &'static str,
    request: &Request,
    bindings: &Bindings,
    context: &mut Context,
) -> Result<(Settled<Answer>, Option<Change>)> {
    let signature = signature(CommandOperation::Fn);
    let table = operands::check_table(name, &signature, &request.operands, context)?;
    operands::start(name, &table, request, context)?;
    let defined = program::definition(&request.input, bindings.named(), context);
    let (target, value) = operands::in_operand(defined, name, 0)?;
    let copy = operands::in_operand(value.clone_checked(context), name, 0)?;
    let answer = operands::in_operand(answer_of(copy, context), name, 0)?;
    let change = Change::Bind(target, value);
    Ok((Settled::Value(answer), Some(change)))
}

/// `series-coeff`: the coefficient of the power of the role `power` in the
/// series that the session binds to the name of the input, with the assumptions of
/// the series and its condition, joined with that of the negative powers that only
/// the other coefficients write. The series is read in place and not copied.
fn series_coeff(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Answer> {
    operands::start(name, table, request, context)?;
    let value = operands::stored_value(table, &request.input, context);
    let value = operands::in_operand(value, name, 0)?;
    let series: &SeriesExpansion = operands::in_operand(operands::payload_of(value), name, 0)?;
    let Some(&entry) = table.roles[ROLE].first() else {
        return Err(missing_entry().into());
    };
    let power = operands::read_entry(name, table, entry, context)?;
    let power = operands::in_operand(power_of(&power, context), name, entry.index)?;
    let coefficient = operands::in_operand(series.coefficient(power, context), name, 0)?;
    Ok(Answer::FunctionValue(coefficient))
}

/// The power `term` of `series-coeff`: an integer, which may be negative and
/// whose magnitude is checked as the order of a series is.
fn power_of(term: &Term, context: &Context) -> Result<i64> {
    let Some(number) = term.as_number().filter(|number| number.is_integer()) else {
        return Err(Error::new(
            FaultKind::OutsideDomain,
            None,
            "the power of a series coefficient must be an integer",
        ));
    };
    let magnitude = number.numerator().magnitude_u64();
    context.check_width_at(LimitField::Exponent, MAX_SERIES_POWER, magnitude, None)?;
    match magnitude.map(i64::try_from) {
        Some(Ok(power)) if number.is_negative() => Ok(-power),
        Some(Ok(power)) => Ok(power),
        _ => Err(Error::new(
            FaultKind::Internal,
            None,
            "an admitted power of a series coefficient did not fit in i64",
        )),
    }
}

/// The error of a required entry that step 4 let through.
fn missing_entry() -> Error {
    Error::new(
        FaultKind::Internal,
        None,
        "a required entry of a session operation is missing after its check",
    )
}
