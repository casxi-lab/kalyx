//! The `deps` operation of the command entry: direct lexical-scope session
//! dependency extraction without substituting stored values or evaluating user
//! functions.

use std::collections::BTreeMap;

use crate::assumptions::Assumptions;
use crate::dependencies::{CompiledUnit, extract_with};
use crate::session::NamedValues;
use crate::{Context, Error, FaultKind, Result, Settled, Span};

use super::metadata::{RoleMeta, RolePresence};
use super::operands::{self, Entry, Reading, Signature, Table};
use super::{Answer, Request};

/// The message for an unrecognized `kind` keyword.
const UNKNOWN_KIND: &str = "unknown kind: deps takes expr, fn, program or call";

/// The signature of `deps`: optional `"kind"`, read as a `deps_kind` keyword
/// (defaulting to `"expr"`).
pub(super) const DEPS_SIGNATURE: Signature = Signature {
    roles: &[RoleMeta::new("kind", RolePresence::Optional, "deps_kind")],
};

/// The compiled unit grammar selected by the optional `kind` role of `deps`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DepsKind {
    Expr,
    Fn,
    Program,
    Call,
}

/// `deps`: compiles `input` under the grammar selected by optional `kind`
/// (`expr`, `fn`, `program`, or `call`; default `expr`) using the session's
/// user-function call table, intersects direct free read names with the
/// session binding key set without reading any stored values, and returns the
/// sorted names as [`Answer::List`].
pub(super) fn deps(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let kind = match table.roles.first().and_then(|entries| entries.first()) {
        Some(&entry) => read_kind(name, entry, context)?,
        None => DepsKind::Expr,
    };
    let (none, nothing) = (BTreeMap::new(), Assumptions::new());
    let names = table.bindings.unwrap_or(NamedValues::new(&none, &nothing));
    let extracted = match kind {
        DepsKind::Expr => {
            let unit = operands::in_operand(
                operands::read_expr_with_calls(names, &request.input, context),
                name,
                0,
            )?;
            operands::in_operand(
                extract_with(
                    CompiledUnit::Expr(&unit),
                    |candidate| names.contains_name(candidate),
                    context,
                ),
                name,
                0,
            )?
        }
        DepsKind::Fn => {
            let unit = operands::in_operand(
                operands::read_user_function(names, &request.input, context),
                name,
                0,
            )?;
            operands::in_operand(
                extract_with(
                    CompiledUnit::Function(&unit),
                    |candidate| names.contains_name(candidate),
                    context,
                ),
                name,
                0,
            )?
        }
        DepsKind::Program => {
            let unit = operands::in_operand(
                operands::read_program(names, &request.input, context),
                name,
                0,
            )?;
            operands::in_operand(
                extract_with(
                    CompiledUnit::Program(&unit),
                    |candidate| names.contains_name(candidate),
                    context,
                ),
                name,
                0,
            )?
        }
        DepsKind::Call => {
            let unit =
                operands::in_operand(operands::read_call(names, &request.input, context), name, 0)?;
            operands::in_operand(
                extract_with(
                    CompiledUnit::Call(&unit),
                    |candidate| names.contains_name(candidate),
                    context,
                ),
                name,
                0,
            )?
        }
    };
    let list = operands::in_operand(extracted.to_list_value(context), name, 0)?;
    Ok(Settled::Value(Answer::List(list)))
}

/// Reads `entry` as a `deps_kind` keyword (`expr`, `fn`, `program` or `call`),
/// trimming leading and trailing ASCII whitespace and charging its bytes plus
/// one work unit.
///
/// # Errors
///
/// `Fault(Syntax)` with the span of the trimmed text when it is not one of the
/// four keywords.
fn read_kind(name: &'static str, entry: Entry<'_>, context: &mut Context) -> Result<DepsKind> {
    let Entry { index, text } = entry;
    // `usize` is 64 bits wide on every target of the library.
    let charge = (text.len() as u64).saturating_add(1);
    operands::in_operand(context.charge(charge), name, index)?;
    let (word, start) = operands::trimmed(text);
    match word {
        "expr" => Ok(DepsKind::Expr),
        "fn" => Ok(DepsKind::Fn),
        "program" => Ok(DepsKind::Program),
        "call" => Ok(DepsKind::Call),
        _ => {
            let span = Span::new(start, start + word.len());
            let error = Error::new(FaultKind::Syntax, span, UNKNOWN_KIND);
            Err(operands::at_operand(error, name, index))
        }
    }
}
