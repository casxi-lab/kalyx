//! The operand table of a request: its check against the signature of the
//! operation, the byte sum of its text operands and the reading of its
//! operands.
//!
//! The operand index 0 is the input of a request, and an index $k \ge 1$ is
//! the entry `operands[k-1]` of its table. A signature lists the roles of the
//! table that an operation reads, in its order, each required, optional or
//! repeatable; every signature reads the input first. Expression operands are
//! read by `parse` (`input`), `fexpr`, `f-refine`, `ask`, `f-ask`, `f-diff`,
//! and `f-series` read their optional literal `scope` role with `parse_scope`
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
//! an operand with the grammar: every operation reads its operands with
//! [`read`], [`read_term`], [`read_condition`], [`read_function`],
//! [`FunctionText`], [`read_unbound_term`], [`read_set`], [`read_field`] and
//! [`read_scope`]. In a session, the first five replace each free symbol that
//! the session binds by its stored term, once and all at the same time; the
//! others read names or sets, which no binding enters. A [`Table`] carries
//! the bindings of the session, and no bindings outside a session, where
//! these functions do and charge what the parser does and charges. Whatever
//! else a session brings to the reading of an operand, such as its user
//! functions, belongs here and in the table.

use crate::assumptions::Assumptions;
use crate::coefficient::NumberField;
use crate::context::Context;
use crate::functions::{FunctionValue, substitute_operand};
use crate::real_sets::RealSet;
use crate::session::Bindings;
use crate::syntax::{self, SyntaxTree};
use crate::term::Term;
use crate::{CauseFrame, Error, FaultKind, LimitField, Result};

use super::metadata::{RoleMeta, RolePresence};
use super::{Operand, Request};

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
    /// The bindings of the session that runs the request, or `None` for the
    /// stateless entry.
    pub(super) bindings: Option<&'a Bindings>,
    /// The entry with the name that `session-set` binds, checked by
    /// [`start`] before the first operand is read.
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
///
/// # Errors
///
/// The request failures of the charge, with the entry frame of the entry.
pub(super) fn charge_entry(name: &'static str, entry: usize, context: &mut Context) -> Result<u64> {
    // `usize` is 64 bits wide on every target of the library.
    let index = (entry as u64).saturating_add(1);
    in_operand(context.charge(1), name, index)?;
    Ok(index)
}

/// The second part of step 3 for the entry `operand` of the operand index
/// `index`: adds it to the entries `roles` of the role of `signature` that it
/// names; charges nothing.
///
/// # Errors
///
/// The faults of step 3, as [`check_table`].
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

/// Step 4 for the required roles of `signature`, in its order, against their
/// entries `roles`.
///
/// # Errors
///
/// As step 4 of [`check_table`].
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
/// step 7: the check of the name that `session-set` binds. Every operation
/// that reads an operand calls it before the first one, so that name is
/// checked before anything is computed.
///
/// # Errors
///
/// The error of the byte sum, and the errors of [`check_bound_name`].
pub(super) fn start(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Result<()> {
    check_input_bytes(request, context)?;
    match table.bound_name {
        Some(entry) => check_bound_name(name, entry, context),
        None => Ok(()),
    }
}

/// Checks that the text of `entry` is a name that a session binds; charges
/// its bytes and one unit more first.
///
/// # Errors
///
/// The errors of [`crate::session::check_name`] and the request failures of
/// the charge, each with the entry frame of the operation `name` at the index
/// of the entry.
pub(super) fn check_bound_name(
    name: &'static str,
    entry: Entry<'_>,
    context: &mut Context,
) -> Result<()> {
    in_operand(
        crate::session::check_name(entry.text, context),
        name,
        entry.index,
    )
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
/// replaces the symbols that the session of `table` binds.
///
/// # Errors
///
/// As [`read_term`], with the errors of `parse_condition`.
pub(super) fn read_condition(table: &Table<'_>, text: &str, context: &mut Context) -> Result<Term> {
    let condition = syntax::parse_condition(text, context)?;
    replace_bound(table, condition, context)
}

/// Reads `text` as an expression in which the names are not those of the
/// session, such as the generator `a` of a number field.
///
/// # Errors
///
/// The errors of `parse`.
pub(super) fn read_unbound_term(text: &str, context: &mut Context) -> Result<Term> {
    syntax::parse(text, context)
}

/// Reads `text` as a real set with the start symbol `set_input`, whose end
/// points the parser evaluates, so a name in them is not replaced.
///
/// # Errors
///
/// The errors of `parse_real_set`.
pub(super) fn read_set(text: &str, context: &mut Context) -> Result<RealSet> {
    syntax::parse_real_set(text, context)
}

/// Reads `text` as a number field with the start symbol `field_input`, whose
/// only name is its own variable.
///
/// # Errors
///
/// The errors of `parse_number_field`.
pub(super) fn read_field(text: &str, context: &mut Context) -> Result<NumberField> {
    syntax::parse_number_field(text, context)
}

/// Reads `text` as assumptions with the start symbol `scope_input`, whose
/// names are the symbols that the facts are about.
///
/// # Errors
///
/// The errors of `parse_scope`.
pub(super) fn read_scope(text: &str, context: &mut Context) -> Result<Assumptions> {
    syntax::parse_scope(text, context)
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
    ///
    /// # Errors
    ///
    /// The errors of the parser, each with its span into `text`.
    pub(super) fn read(text: &'a str, context: &mut Context) -> Result<Self> {
        let tree = syntax::read_tree(text, context)?;
        Ok(Self { text, tree })
    }

    /// The function value of the text under the assumptions `scope`, in which
    /// the symbols that the session of `table` binds are replaced by their
    /// stored terms.
    ///
    /// The value is built from the text first, so a part of the text that
    /// cancels keeps its domain condition, and the stored terms then enter
    /// both the term and the condition. The assumptions are about the symbols
    /// of the value after the replacement and stay as they are given.
    ///
    /// # Errors
    ///
    /// The errors of [`FunctionValue::parse`] and of
    /// [`FunctionValue::substitute`], and `Fault(Unsupported)`, without a
    /// span, for a name bound to a value that is no term.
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
///
/// # Errors
///
/// As the steps of [`FunctionText`].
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
/// stored terms, in the byte order of the names. Charges the walk of `term`
/// and, for each free symbol, its bytes and one unit before it is looked up.
///
/// # Errors
///
/// `Fault(Unsupported)`, without a span, for a name bound to a value that is
/// no term, and the request failures of the charges.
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
            let Entry { index, text } = entries[entry];
            terms.push(in_operand(read_term(table, text, context), name, index)?);
            entry += 1;
        }
        roles.push(terms);
        role += 1;
    }
    Ok(Operands { input, roles })
}
