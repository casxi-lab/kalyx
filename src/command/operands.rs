//! The operand table of a request: its check against the signature of the
//! operation, the byte sum of its text operands and the reading of its
//! operands.
//!
//! The operand index 0 is the input of a request, and an index $k \ge 1$ is
//! the entry `operands[k-1]` of its table. A signature lists the roles of the
//! table that an operation reads, in its order, each required, optional or
//! repeatable; every signature reads the input first. Expression operands are
//! read by `parse` (`input`), `fexpr`, `f-refine`, `ask`, `f-ask`, `f-diff`,
//! `f-series` and `f-subs` read their optional `scope` role with `parse_scope`
//! (`scope_input`), `f-diff` reads its optional `order` role with `parse`
//! (`input`), `f-series` reads its required `center` and `order` roles with
//! `parse` (`input`), and `ask` and `f-ask` read their required `property`
//! role as a `Property` keyword.
//! Unary operations without table roles use [`Signature::INPUT_ONLY`], while
//! multi-operand operations declare required and optional roles in their
//! signatures and unit tests also exercise synthetic signatures with repeatable
//! roles.
//!
//! This module is the one place of the command entry that reads the text of
//! an operand with the grammar. In a session, the functions that take the
//! [`Table`], which carries the bindings, replace each free symbol that the
//! session binds by its stored term, once and all at the same time, and
//! [`read_scope`] takes a whole text that is one name as the name of a stored
//! scope; no binding enters what the others read. Outside a session they do and
//! charge what the parser does and charges. The table also gives the assumptions
//! of the session, which [`with_session_scope`] merges with a scope once the
//! operands are read. What else a session brings to an operand, such as its user
//! functions, belongs here and in the table.

pub(super) mod stored;

use crate::assumptions::Assumptions;
use crate::coefficient::NumberField;
use crate::context::{Context, StorageCost};
use crate::functions::{FunctionValue, substitute_operand};
use crate::real_sets::RealSet;
use crate::session::Bindings;
use crate::syntax::{self, SyntaxTree};
use crate::term::Term;
use crate::value::Value;
use crate::{CauseFrame, Error, FaultKind, LimitField, LimitScope, Result};

use super::bindings::ascii_trim_bounds;
use super::metadata::{RoleMeta, RolePresence};
use super::values::copied;
use super::{Operand, Request};

/// The message of a name that the session does not bind.
pub(super) const UNBOUND: &str = "the session holds no binding of this name";

/// The signature of an operation: the roles of the operand table that it
/// reads, in their order. The input, the operand 0, comes before them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Signature {
    /// The roles of the table, in the order of the signature.
    pub(super) roles: &'static [RoleMeta],
}

impl Signature {
    /// The signature that reads the input alone and no role of the table,
    /// the signature of `eval`, `expand`, `diff`, `discriminant`, `squarefree`,
    /// `roots`, `simplify`, `factor`, `apart`, `rat-diff`, `alg`, `minpoly`,
    /// `complex`, `complex-roots`, `conjugate`, `norm2`, `complex-minpoly`,
    /// `complex-real`, `complex-imag`, `ineq`, `interval`, `set`,
    /// `set-complement`, and `rel-not`.
    pub(super) const INPUT_ONLY: Self = Self { roles: &[] };
}

/// An entry of the operand table that a role of the signature took: its
/// operand index and its text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Entry<'a> {
    /// The operand index of the entry, at least 1.
    pub(super) index: u64,
    /// The text of the entry.
    pub(super) text: &'a str,
}

/// The operand table of a request after its check: for each role of the
/// signature, in its order, the entries that took it, in the order of the
/// table; with what the session of the request adds to the reading of its
/// operands.
#[derive(Clone, Debug)]
pub(super) struct Table<'a> {
    /// The entries of each role of the signature.
    pub(super) roles: Vec<Vec<Entry<'a>>>,
    /// The bindings and the assumptions of the session that runs the request, or
    /// `None` for the stateless entry.
    pub(super) bindings: Option<&'a Bindings>,
    /// The entry with the name of a session operation, which [`start`] checks
    /// before the first operand is read.
    pub(super) bound_name: Option<Entry<'a>>,
}

/// The operands of a request after they are read: the term of the input and,
/// for each role of the signature, the terms of its entries in the order of
/// the table. An optional role that the table does not hold has no term, and
/// the operation applies its default.
#[derive(Clone, Debug)]
pub(super) struct Operands {
    /// The term of the input, the operand 0.
    pub(super) input: Term,
    /// The terms of each role of the signature.
    pub(super) roles: Vec<Vec<Term>>,
}

/// The error `error` with the entry frame of the operation `name` at the
/// operand `index` as its outermost cause frame.
pub(super) fn at_operand(error: Error, name: &'static str, index: u64) -> Error {
    error.with_outer_frame(CauseFrame::new(name, index))
}

/// The result `result` of a step at the operand `index` of the operation
/// `name`, with the entry frame on its error.
pub(super) fn in_operand<T>(result: Result<T>, name: &'static str, index: u64) -> Result<T> {
    match result {
        Ok(value) => Ok(value),
        Err(error) => Err(at_operand(error, name, index)),
    }
}

/// Steps 3 and 4 of the order of a request: checks the operand table
/// `operands` of the operation `name` against `signature`.
///
/// Step 3 takes the entries in the order of the table: each first charges
/// one work unit, then its role is looked up in the signature, compared byte
/// for byte, so the comparison reads at most the bytes of the longest role
/// of the signature. Step 4 takes the required roles of the signature in its
/// order: each first charges one work unit, then the table must hold it. An
/// empty table with a signature without required roles charges nothing.
///
/// # Errors
///
/// At step 3, with the entry frame of the entry and without a span:
/// `Fault(Unsupported)` for a role that the signature does not read, and
/// `Fault(Syntax)` for the second entry of a role that is not repeatable;
/// the request failures of the charge carry that frame as well. At step 4,
/// without a frame and without a span: `Fault(Syntax)` for a required role
/// that the table does not hold, whose message names the role of the
/// signature, and the request failures of the charge.
pub(super) fn check_table<'a>(
    name: &'static str,
    signature: &Signature,
    operands: &'a [Operand],
    context: &mut Context,
) -> Result<Table<'a>> {
    let mut roles = empty_roles(signature);
    let mut entry = 0;
    while entry < operands.len() {
        let index = charge_entry(name, entry, context)?;
        take_entry(name, signature, &mut roles, index, &operands[entry])?;
        entry += 1;
    }
    check_required(signature, &roles, context)?;
    Ok(Table {
        roles,
        bindings: None,
        bound_name: None,
    })
}

/// No entry for each role of `signature`.
pub(super) fn empty_roles<'a>(signature: &Signature) -> Vec<Vec<Entry<'a>>> {
    let mut roles = Vec::with_capacity(signature.roles.len());
    let mut position = 0;
    while position < signature.roles.len() {
        roles.push(Vec::new());
        position += 1;
    }
    roles
}

/// The first part of step 3 for the entry at the position `entry` of the
/// operand table: charges its unit and returns its operand index.
pub(super) fn charge_entry(name: &'static str, entry: usize, context: &mut Context) -> Result<u64> {
    // `usize` is 64 bits wide on every target of the library.
    let index = (entry as u64).saturating_add(1);
    in_operand(context.charge(1), name, index)?;
    Ok(index)
}

/// The second part of step 3 for the entry `operand` of the operand index
/// `index`, with its faults: adds it to the entries `roles` of the role of
/// `signature` that it names; charges nothing.
pub(super) fn take_entry<'a>(
    name: &'static str,
    signature: &Signature,
    roles: &mut [Vec<Entry<'a>>],
    index: u64,
    operand: &'a Operand,
) -> Result<()> {
    let Some(role) = find_role(signature, &operand.role) else {
        return Err(at_operand(
            Error::new(
                FaultKind::Unsupported,
                None,
                "unknown role: the operation reads no operand of this role",
            ),
            name,
            index,
        ));
    };
    let taken = &mut roles[role];
    if !matches!(
        signature.roles[role].presence,
        RolePresence::Repeatable | RolePresence::RequiredRepeatable
    ) && !taken.is_empty()
    {
        return Err(at_operand(
            Error::new(
                FaultKind::Syntax,
                None,
                "a second operand of a role that the operation reads at most once",
            ),
            name,
            index,
        ));
    }
    taken.push(Entry {
        index,
        text: &operand.text,
    });
    Ok(())
}

/// Step 4, with its errors, for the required roles of `signature` and their
/// entries `roles`.
pub(super) fn check_required(
    signature: &Signature,
    roles: &[Vec<Entry<'_>>],
    context: &mut Context,
) -> Result<()> {
    let mut required = 0;
    while required < signature.roles.len() {
        let role = signature.roles[required];
        if matches!(
            role.presence,
            RolePresence::Required | RolePresence::RequiredRepeatable
        ) {
            context.charge(1)?;
            if roles[required].is_empty() {
                let mut message = String::from("missing operand: the operation requires the role ");
                message.push_str(role.name);
                return Err(Error::new(FaultKind::Syntax, None, message));
            }
        }
        required += 1;
    }
    Ok(())
}

/// The position in `signature` of the role named `role`, compared byte for
/// byte.
fn find_role(signature: &Signature, role: &str) -> Option<usize> {
    let mut position = 0;
    while position < signature.roles.len() {
        if signature.roles[position].name == role {
            return Some(position);
        }
        position += 1;
    }
    None
}

/// Step 6 of the order of a request: with a nonempty operand table, checks
/// the byte sum of every text operand of `request`, its input and each entry
/// of the table, against `max_input_bytes`; not a charge point. An empty
/// table leaves the check of the input to the parser, as `parse` checks every
/// source text before it reads it.
///
/// # Errors
///
/// `ResourceLimit` naming `max_input_bytes`, without a span and without a
/// frame, with `Required` of the byte sum, or `Bound(u64::MAX)` when the sum
/// does not fit in a `u64`, which exceeds every value of the limit.
pub(super) fn check_input_bytes(request: &Request, context: &Context) -> Result<()> {
    if request.operands.is_empty() {
        return Ok(());
    }
    let mut lengths = Vec::with_capacity(request.operands.len().saturating_add(1));
    // `usize` is 64 bits wide on every target of the library.
    lengths.push(request.input.len() as u64);
    let mut entry = 0;
    while entry < request.operands.len() {
        lengths.push(request.operands[entry].text.len() as u64);
        entry += 1;
    }
    check_byte_sum(&lengths, context)
}

/// Checks the sum of the byte lengths `lengths` against `max_input_bytes`,
/// adding them with checked addition; charges nothing.
///
/// # Errors
///
/// As [`check_input_bytes`].
pub(super) fn check_byte_sum(lengths: &[u64], context: &Context) -> Result<()> {
    context.check_bound_at(LimitField::InputBytes, byte_sum(lengths), None)
}

/// The sum of `lengths` by checked addition, or `None` when it does not fit
/// in a `u64`.
fn byte_sum(lengths: &[u64]) -> Option<u64> {
    let mut sum: u64 = 0;
    let mut position = 0;
    while position < lengths.len() {
        sum = sum.checked_add(lengths[position])?;
        position += 1;
    }
    Some(sum)
}

/// Step 6 of the order of a request, [`check_input_bytes`], and the start of
/// step 7: the check of the name of a session operation, whose errors carry
/// the entry frame of `name` at the entry of that name. Every operation calls
/// it before it reads its first operand, so nothing is computed before.
pub(super) fn start(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<()> {
    check_input_bytes(request, context)?;
    let Some(Entry { index, text }) = table.bound_name else {
        return Ok(());
    };
    in_operand(crate::session::check_name(text, context), name, index)
}

/// [`read_term`] for the text of `entry`, with the entry frame of the
/// operation `name` at the index of the entry on an error.
pub(super) fn read_entry(
    name: &'static str,
    table: &Table<'_>,
    entry: Entry<'_>,
    context: &mut Context,
) -> Result<Term> {
    in_operand(read_term(table, entry.text, context), name, entry.index)
}

/// Reads `text` as an expression with the start symbol `input`, then replaces
/// the symbols that the session of `table` binds.
///
/// # Errors
///
/// The errors of `parse`, each with its span into `text`, and those of the
/// replacement, without a span: `Fault(Unsupported)` for a name bound to a
/// value that is no term, the faults of the operations of the term, such as
/// `Fault(DivisionByZero)`, and the request failures of the charges.
pub(super) fn read_term(table: &Table<'_>, text: &str, context: &mut Context) -> Result<Term> {
    let term = syntax::parse(text, context)?;
    replace_bound(table, term, context)
}

/// Reads `text` as a condition with the start symbol `condition_input`, then
/// replaces the symbols that the session of `table` binds, with the errors of
/// `parse_condition` and of the replacement, as [`read_term`].
pub(super) fn read_condition(table: &Table<'_>, text: &str, context: &mut Context) -> Result<Term> {
    let condition = syntax::parse_condition(text, context)?;
    replace_bound(table, condition, context)
}

/// Reads `text` as an expression in which the names are not those of the
/// session, such as the generator `a` of a number field.
pub(super) fn read_unbound_term(text: &str, context: &mut Context) -> Result<Term> {
    syntax::parse(text, context)
}

/// Reads `text` as a real set, whose end points the parser evaluates, so a
/// name in them is not replaced.
pub(super) fn read_set(text: &str, context: &mut Context) -> Result<RealSet> {
    syntax::parse_real_set(text, context)
}

/// Reads `text` as a number field, whose only name is its own variable.
pub(super) fn read_field(text: &str, context: &mut Context) -> Result<NumberField> {
    syntax::parse_number_field(text, context)
}

/// Reads `text` as the assumptions of a scope, whose names are the symbols
/// that the facts are about, or, in a session, as the name of a stored scope,
/// which is copied.
///
/// # Errors
///
/// The errors of `parse_scope`, with their spans, and those of [`stored_whole`],
/// [`payload_of`] and the copy, without one.
pub(super) fn read_scope(
    table: &Table<'_>,
    text: &str,
    context: &mut Context,
) -> Result<Assumptions> {
    match stored_whole(table, text, context)? {
        Some(value) => copied(payload_of(value)?, value.storage(), context),
        None => syntax::parse_scope(text, context),
    }
}

/// [`read_scope`] for an operand that also takes `-`, a scope without facts,
/// which charges what a name of its one byte charges and has its storage checked
/// as that of every other scope is.
pub(super) fn read_facts(
    table: &Table<'_>,
    text: &str,
    context: &mut Context,
) -> Result<Assumptions> {
    let (name, _) = trimmed(text);
    if name == "-" {
        context.charge(2)?;
        let empty = Assumptions::new();
        context.check_storage(empty.storage(), LimitScope::Value)?;
        return Ok(empty);
    }
    read_scope(table, text, context)
}

/// The assumptions of the session of `table`, when it assumes anything.
pub(super) fn session_scope<'a>(table: &Table<'a>) -> Option<&'a Assumptions> {
    let scope = table.bindings?.assumptions();
    if scope.is_empty() { None } else { Some(scope) }
}

/// The scope of a request that wrote the scope `written`, empty when it wrote
/// none: what its session assumes merged with it, or `written` itself, without a
/// charge, when there is nothing to merge. An operation calls it once it has
/// read all its operands.
///
/// # Errors
///
/// Those of [`Assumptions::merge`], without a span.
pub(super) fn with_session_scope(
    table: &Table<'_>,
    written: Assumptions,
    context: &mut Context,
) -> Result<Assumptions> {
    match session_scope(table) {
        Some(scope) => scope.merge(&written, context),
        None => Ok(written),
    }
}

/// The value that `text` as a whole names in the session of `table`; `None`,
/// without a charge, outside a session and for a text that is not one symbol
/// name, which the caller reads by the grammar.
///
/// # Errors
///
/// As [`stored_value`].
fn stored_whole<'a>(
    table: &Table<'a>,
    text: &str,
    context: &mut Context,
) -> Result<Option<&'a Value>> {
    let (name, _) = trimmed(text);
    if table.bindings.is_none() || crate::term::check_name(name).is_err() {
        return Ok(None);
    }
    Ok(Some(stored_value(table, text, context)?))
}

/// The value bound to the name `text`, which may have white space around it, in
/// the session of `table`. Charges the bytes of the name and one unit before it
/// checks the name and looks it up.
///
/// # Errors
///
/// `Fault(Syntax)` for a text that is no symbol name and `Fault(Unsupported)`
/// for a reserved name, both with their span in `text`; `Fault(UnknownSymbol)`,
/// without a span, for a name that is not bound; and the request failures of
/// the charge.
pub(super) fn stored_value<'a>(
    table: &Table<'a>,
    text: &str,
    context: &mut Context,
) -> Result<&'a Value> {
    let (name, start) = trimmed(text);
    // `usize` is 64 bits wide on every target of the library.
    context.charge((name.len() as u64).saturating_add(1))?;
    if let Err(error) = crate::term::check_name(name) {
        return Err(error.with_span_offset(start));
    }
    match table.bindings.and_then(|bindings| bindings.get(name)) {
        Some(value) => Ok(value),
        None => Err(Error::new(FaultKind::UnknownSymbol, None, UNBOUND)),
    }
}

/// The payload of `value`, to which the name that is a whole operand is bound;
/// `Fault(Unsupported)`, without a span, for a value of another kind.
pub(super) fn payload_of<T: 'static>(value: &Value) -> Result<&T> {
    match value.downcast_atom() {
        Some(payload) => Ok(payload),
        None => Err(Error::new(
            FaultKind::Unsupported,
            None,
            "the value bound to this name is not of a kind that this operand takes",
        )),
    }
}

/// `text` without the ASCII white space around it, and the offset of what is
/// left.
fn trimmed(text: &str) -> (&str, usize) {
    let (start, end) = ascii_trim_bounds(text, 0, text.len());
    (text.get(start..end).unwrap_or_default(), start)
}

/// The syntax tree of an operand that becomes a function value once the
/// operands after it are read.
pub(super) struct FunctionText<'a> {
    text: &'a str,
    tree: SyntaxTree,
}

impl<'a> FunctionText<'a> {
    /// Reads `text` as an expression with the start symbol `input`, without
    /// building a value.
    pub(super) fn read(text: &'a str, context: &mut Context) -> Result<Self> {
        let tree = syntax::read_tree(text, context)?;
        Ok(Self { text, tree })
    }

    /// The function value of the text under the assumptions `scope`, with the
    /// symbols that the session of `table` binds replaced by their stored terms.
    ///
    /// The value is built from the text first, so a part of the text that
    /// cancels keeps its domain condition, and the stored terms then enter
    /// both the term and the condition. The assumptions are about the symbols
    /// of the value after the replacement and stay as they are given. The
    /// errors are those of [`FunctionValue::parse`], then of [`bound_terms`] and
    /// [`FunctionValue::substitute`], the latter without a span.
    pub(super) fn build(
        self,
        table: &Table<'_>,
        scope: Assumptions,
        context: &mut Context,
    ) -> Result<FunctionValue> {
        let value = FunctionValue::build_from_syntax_tree(self.text, self.tree, scope, context)?;
        let mut terms = bound_terms(table, value.term(), context)?;
        for (name, term) in bound_terms(table, value.condition(), context)? {
            if terms.iter().all(|(known, _)| *known != name) {
                terms.push((name, term));
            }
        }
        if terms.is_empty() {
            return Ok(value);
        }
        let mut replacements = Vec::with_capacity(terms.len());
        for (name, term) in terms {
            let replacement = FunctionValue::from_term(&term, Assumptions::new(), context)?;
            replacements.push((name, replacement));
        }
        let unscoped = FunctionValue::new(
            value.term().clone(),
            value.condition().clone(),
            Assumptions::new(),
            context,
        )?;
        let replaced = unscoped.substitute(&replacements, context)?;
        FunctionValue::new(
            replaced.term().clone(),
            replaced.condition().clone(),
            value.assumptions().clone(),
            context,
        )
    }
}

/// Reads `text` as a function value without assumptions: both steps of
/// [`FunctionText`] at once.
pub(super) fn read_function(
    table: &Table<'_>,
    text: &str,
    context: &mut Context,
) -> Result<FunctionValue> {
    FunctionText::read(text, context)?.build(table, Assumptions::new(), context)
}

/// `term`, a value or a condition, with every free symbol that the session of
/// `table` binds replaced by its stored term, all at the same time: a symbol
/// of a stored term is not looked up again. Outside a session, and in a
/// session without bindings, `term` itself, and nothing is charged.
fn replace_bound(table: &Table<'_>, term: Term, context: &mut Context) -> Result<Term> {
    let terms = bound_terms(table, &term, context)?;
    if terms.is_empty() {
        return Ok(term);
    }
    substitute_operand(&term, &terms, context)
}

/// The free symbols of `term` that the session of `table` binds, with their
/// stored terms, in the byte order of the names; `Fault(Unsupported)` for a
/// name bound to a value that is no term. Charges the walk of `term` and, for
/// each free symbol, its bytes and one unit before it is looked up.
fn bound_terms(
    table: &Table<'_>,
    term: &Term,
    context: &mut Context,
) -> Result<Vec<(String, Term)>> {
    let mut terms = Vec::new();
    let Some(bindings) = table.bindings else {
        return Ok(terms);
    };
    if bindings.is_empty() || term.as_number().is_some() {
        return Ok(terms);
    }
    for symbol in term.free_symbols(context)? {
        context.charge((symbol.len() as u64).saturating_add(1))?;
        let Some(value) = bindings.get(&symbol) else {
            continue;
        };
        let Some(stored) = value.as_term() else {
            return Err(Error::new(
                FaultKind::Unsupported,
                None,
                "a name of the expression is bound to a value that is not an expression",
            ));
        };
        terms.push((symbol, stored.clone()));
    }
    Ok(terms)
}

/// Steps 6 and 7 of the order of a request: checks the byte sum of the text
/// operands of `request`, then reads its operands in the order of the
/// signature that gave `table`: the input, then the entries of each role, a
/// repeatable role in the order of the table.
///
/// # Errors
///
/// The errors of [`start`], and the errors of [`read_term`] for an operand,
/// each with the entry frame of the operation `name` at the index of the
/// operand.
pub(super) fn read(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<Operands> {
    start(name, table, request, context)?;
    let input = in_operand(read_term(table, &request.input, context), name, 0)?;
    let mut roles = Vec::with_capacity(table.roles.len());
    let mut role = 0;
    while role < table.roles.len() {
        let entries = &table.roles[role];
        let mut terms = Vec::with_capacity(entries.len());
        let mut entry = 0;
        while entry < entries.len() {
            terms.push(read_entry(name, table, entries[entry], context)?);
            entry += 1;
        }
        roles.push(terms);
        role += 1;
    }
    Ok(Operands { input, roles })
}
