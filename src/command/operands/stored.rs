//! The operands of a session that are, as a whole, the name of a stored value.
//!
//! The functions look at the whole text of an operand, without the ASCII white
//! space around it, and return what the value that it names gives to the
//! operand, or `None` for a text that the caller reads by the grammar instead,
//! always so outside a session. An operand that also takes an expression reads a
//! name without a fitting value as one, so [`stored_if`] then returns `None` and
//! charges nothing. For the others such a name is an error without a span:
//! `Fault(UnknownSymbol)` without a binding and `Fault(Unsupported)` with a value
//! of another kind.

#[cfg(test)]
mod tests;

use crate::command::values::copied;
use crate::context::StorageCost;
use crate::real_roots::FieldElement;
use crate::real_sets::{RealRelation, RealSet};
use crate::term::Term;
use crate::value::Value;
use crate::{Completeness, Context, Error, FaultKind, LimitField, Result, Span};

use super::{Entry, Reading, Table, payload_of, stored_whole, trimmed};

/// The terms of the entries of each role of a signature, in its order.
pub(in crate::command) type RoleTerms = Vec<Vec<Term>>;

/// What `take` finds in the value that `text` as a whole names, for an operand
/// that also takes an expression; `None` when `take` finds nothing there. The
/// bytes of the name and one unit are charged only for a value that is found.
///
/// # Errors
///
/// Those of [`check_length`] and the request failures of the charge.
pub(in crate::command) fn stored_if<'a, T>(
    table: &Table<'a>,
    text: &str,
    take: impl FnOnce(&'a Value) -> Option<T>,
    context: &mut Context,
) -> Result<Option<T>> {
    let (name, _) = trimmed(text);
    let value = table.bindings.and_then(|bindings| bindings.get(name));
    let Some(found) = value.and_then(take) else {
        return Ok(None);
    };
    check_length(text, context)?;
    // `usize` is 64 bits wide on every target of the library.
    context.charge((name.len() as u64).saturating_add(1))?;
    Ok(Some(found))
}

/// A copy of the payload of the value that `text` as a whole names, for an
/// operand that takes no expression.
///
/// # Errors
///
/// Those of [`check_length`], [`stored_whole`], [`payload_of`] and the copy.
pub(in crate::command) fn stored_copy<T: Clone + 'static>(
    table: &Table<'_>,
    text: &str,
    context: &mut Context,
) -> Result<Option<T>> {
    match named_value(table, text, context)? {
        Some(value) => copied(payload_of(value)?, value.storage(), context).map(Some),
        None => Ok(None),
    }
}

/// A copy of the set that `text` as a whole names: a stored set, or the
/// solution set of a stored relation in whatever variable.
///
/// # Errors
///
/// Those of [`stored_copy`], and `Fault(Unsupported)` for a relation that is not
/// solved completely.
pub(in crate::command) fn stored_set(
    table: &Table<'_>,
    text: &str,
    context: &mut Context,
) -> Result<Option<RealSet>> {
    let Some(value) = named_value(table, text, context)? else {
        return Ok(None);
    };
    let set = match value.downcast_atom::<RealRelation>() {
        Some(relation) if relation.completeness() == Completeness::Complete => relation.solutions(),
        Some(_) => {
            return Err(Error::new(
                FaultKind::Unsupported,
                None,
                "the relation bound to this name is not solved completely, so its solution set may miss solutions",
            ));
        }
        None => payload_of(value)?,
    };
    copied(set, set.storage(), context).map(Some)
}

/// A copy of the relation in `variable` that `text` as a whole names, solved
/// completely or not. `true` and `false` are truth values and not names.
///
/// # Errors
///
/// Those of [`stored_copy`], and `Fault(VariableMismatch)` for a relation in
/// another variable.
pub(in crate::command) fn stored_relation(
    table: &Table<'_>,
    text: &str,
    variable: &str,
    context: &mut Context,
) -> Result<Option<RealRelation>> {
    if matches!(trimmed(text).0, "true" | "false") {
        return Ok(None);
    }
    let Some(value) = named_value(table, text, context)? else {
        return Ok(None);
    };
    let relation: &RealRelation = payload_of(value)?;
    if relation.variable() != variable {
        return Err(Error::new(
            FaultKind::VariableMismatch,
            None,
            "the relation bound to this name is not in the variable of the request",
        ));
    }
    copied(relation, value.storage(), context).map(Some)
}

/// A copy of the field element that `text` as a whole names. The generator `a`
/// is not a name here, and a name without a binding is an expression, whose
/// lookup is charged only when the session binds anything.
///
/// # Errors
///
/// Those of [`payload_of`], also for an expression bound to the name, of the
/// copy and of the charge.
pub(in crate::command) fn stored_element(
    table: &Table<'_>,
    text: &str,
    context: &mut Context,
) -> Result<Option<FieldElement>> {
    let (name, _) = trimmed(text);
    let Some(bindings) = table.bindings.filter(|bindings| !bindings.is_empty()) else {
        return Ok(None);
    };
    if name == "a" || crate::term::check_name(name).is_err() {
        return Ok(None);
    }
    // `usize` is 64 bits wide on every target of the library.
    context.charge((name.len() as u64).saturating_add(1))?;
    match bindings.get(name) {
        Some(value) => copied(payload_of(value)?, value.storage(), context).map(Some),
        None => Ok(None),
    }
}

/// The terms of the entries of the roles of `table`, read as
/// [`read`](super::read) reads them after the input, for an operation whose
/// input can be a stored value.
pub(in crate::command) fn read_roles(
    name: &'static str,
    table: &Table<'_>,
    context: &mut Context,
) -> Reading<RoleTerms> {
    let mut roles = Vec::with_capacity(table.roles.len());
    for entries in &table.roles {
        let read = |entry: &Entry<'_>| super::read_entry(name, table, *entry, context);
        roles.push(entries.iter().map(read).collect::<Reading<_>>()?);
    }
    Ok(roles)
}

/// [`stored_whole`] after the check of the length of `text` in a session, so
/// that a name that is too long fails as every other text of its length does.
fn named_value<'a>(
    table: &Table<'a>,
    text: &str,
    context: &mut Context,
) -> Result<Option<&'a Value>> {
    if table.bindings.is_some() {
        check_length(text, context)?;
    }
    stored_whole(table, text, context)
}

/// Checks the bytes of `text` against `max_input_bytes` as the parser does
/// before it reads a text, with the same error; charges nothing. Without an
/// operand table, no other check covers an input that is a name.
fn check_length(text: &str, context: &Context) -> Result<()> {
    let whole = Span::new(0, text.len());
    // `usize` is 64 bits wide on every target of the library.
    context.check_at(LimitField::InputBytes, text.len() as u64, whole)
}
