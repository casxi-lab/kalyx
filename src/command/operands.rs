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
//! [`Table`], which carries the bindings, read an expression or a condition into
//! its syntax tree, give each name in it that the session binds its stored value,
//! all at the same time, and only then build the operand. The module `terms` says
//! what a value of each kind is in an expression. An operand with such a name in
//! the first operand of a `derivative` or a `substitute` is built with its names
//! as symbols, which [`replace_bound`] then replaces by the stored terms.
//! [`read_scope`] and the module `stored` take a whole text that is one name as
//! the name of a stored value; no binding enters what the others read. Outside a
//! session they do and charge what the parser does and charges.
//! [`read_literal_operand`] reads a `literal_input`: a whole text that is one
//! bound name is that value, a bound name inside a container is copied whole,
//! and the operations that need a value reject one unbound name, also outside
//! a session. The table also
//! gives the assumptions of the session, which [`with_session_scope`] merges with
//! a scope once the operands are read. What else a session brings to an operand,
//! such as its user functions, belongs here and in the table.

pub(super) mod stored;
mod terms;

use std::collections::{BTreeMap, BTreeSet};

use crate::assumptions::Assumptions;
use crate::coefficient::{NumberField, Rationals};
use crate::context::{Context, StorageCost};
use crate::functions::{FunctionValue, NamedValue, Names, build_from_syntax, substitute_operand};
use crate::multivariate::MultivariateRing;
use crate::numerical::framework::ApproxInput;
use crate::real_sets::RealSet;
use crate::session::Bindings;
use crate::syntax::tree::{SyntaxLiteral, SyntaxRange, SyntaxShape, text_at};
use crate::syntax::{self, SyntaxElement, SyntaxTerms, SyntaxTree};
use crate::term::Term;
use crate::value::{LiteralItem, LiteralSource, Value, is_identifier};
use crate::{CauseFrame, Error, ErrorKind, FaultKind, LimitField, LimitScope, Result, Span};

use super::bindings::ascii_trim_bounds;
use super::metadata::{RoleMeta, RolePresence};
use super::values::copied;
use super::{Operand, Request};
use terms::{Takes, ball_of, named_value};

/// The message of a name that the session does not bind.
pub(super) const UNBOUND: &str = "the session holds no binding of this name";

/// The message of a whole operand that is one symbol, outside a session.
const NO_SESSION_BINDING: &str =
    "the symbol has no value: this entry runs a request without a session";

/// The message of a name in an expression whose value no expression has there.
const NOT_AN_EXPRESSION: &str =
    "a name of the expression is bound to a value that is not an expression";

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
    /// `set-complement`, `rel-not`, `col-len`, `literal`, `iter-repeat`,
    /// `iter-list`, `iter-collect`, and `iter-step`.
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
/// table leaves the check of the input to its reader, the parser or the
/// operation, before it reads it.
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

/// The functions of the parser that build the term of a text and read its tree.
type Grammar = (
    fn(&str, &mut Context) -> Result<Term>,
    fn(&str, &mut Context) -> Result<SyntaxTree>,
);

/// Reads `text` as an expression with the start symbol `input`, in which the
/// names that the session of `table` binds stand for their stored values.
///
/// # Errors
///
/// The errors of `parse` for the text with the values written out, with a span
/// into `text` unless such a name is written there, and `Fault(Unsupported)`,
/// without a span, for a value that no expression has. In a text with such a name
/// in a `derivative` or a `substitute`, `Fault(Unsupported)` for every value that is
/// no `term`, those of `parse` for the text itself, with their spans, and those of
/// the replacement without one.
pub(super) fn read_term(table: &Table<'_>, text: &str, context: &mut Context) -> Result<Term> {
    let grammar: Grammar = (syntax::parse, syntax::read_tree);
    read_named(table, text, grammar, Takes::Term, context)
}

/// [`read_term`] for an operand in the polynomial ring `ring`, whose names may
/// also stand for multivariate values. A text that is one name as a whole fails
/// with `Fault(VariableMismatch)`, without a span, for a value of another ring.
pub(super) fn read_ring_term(
    table: &Table<'_>,
    ring: &MultivariateRing<Rationals>,
    text: &str,
    context: &mut Context,
) -> Result<Term> {
    let is_name = crate::term::check_name(trimmed(text).0).is_ok();
    let grammar: Grammar = (syntax::parse, syntax::read_tree);
    let takes = Takes::Ring(is_name.then_some(ring));
    read_named(table, text, grammar, takes, context)
}

/// [`read_term`] for a condition, with the start symbol `condition_input`.
pub(super) fn read_condition(table: &Table<'_>, text: &str, context: &mut Context) -> Result<Term> {
    let grammar: Grammar = (syntax::parse_condition, syntax::read_condition_tree);
    read_named(table, text, grammar, Takes::Term, context)
}

/// Reads `text` by `grammar`, with values of the kinds of `takes` for its names.
/// The parser alone reads it where the session of `table` binds nothing.
fn read_named(
    table: &Table<'_>,
    text: &str,
    (parse, read): Grammar,
    takes: Takes<'_>,
    context: &mut Context,
) -> Result<Term> {
    let Some(bindings) = table.bindings.filter(|bindings| !bindings.is_empty()) else {
        return parse(text, context);
    };
    let tree = read(text, context)?;
    let root = tree.nodes.len().saturating_sub(1);
    let Some(names) = Names::find(bindings, text, &tree, takes, context)? else {
        let term = SyntaxTerms::new(tree).term(text, root, context)?;
        return replace_bound(bindings, term, context);
    };
    let mark = context.mark();
    let result = names.build(text, tree, context);
    context.restore(mark);
    result.map_err(|error| names.locate(error))
}

impl<'a> Names<'a> {
    /// The names of `text` with the syntax tree `tree` that `bindings` binds,
    /// without those in the polynomial of a `root` or a `croot` and those that a
    /// `substitute` replaces in its first operand.
    ///
    /// Charges for each distinct name, from the left to the right, its bytes and
    /// one unit, bound or not, and what the term of its value costs. Only a
    /// request failure is an error.
    ///
    /// When one of the names is in the first operand of a `derivative` or a
    /// `substitute`, this charges nothing and returns `None`, or
    /// `Fault(Unsupported)`, without a span, when a value is no term.
    fn find(
        bindings: &'a Bindings,
        text: &str,
        tree: &SyntaxTree,
        takes: Takes<'_>,
        context: &mut Context,
    ) -> Result<Option<Self>> {
        // The first operands around a node, from the outermost: where the call starts
        // and the names that it hides, `None` for every name. A node comes after those
        // below it, so backwards a call comes first.
        let mut around: Vec<(usize, Option<BTreeSet<&str>>)> = Vec::new();
        let mut ahead = Vec::new();
        let mut found = Vec::new();
        let mut in_call = false;
        for (index, node) in tree.nodes.iter().enumerate().rev() {
            let start = node.range.start;
            while around.pop_if(|(call, _)| start < *call).is_some() {}
            if let Some((_, call)) = ahead.pop_if(|(operand, _)| *operand == index) {
                around.push(call);
            }
            match &node.shape {
                SyntaxShape::Derivative { expr, .. } => {
                    ahead.push((*expr, (start, Some(BTreeSet::new()))));
                }
                SyntaxShape::Substitute { target, bindings } => {
                    let hides = bindings.iter().map(|left| text_at(text, left.name));
                    ahead.push((*target, (start, Some(hides.collect::<Result<_>>()?))));
                }
                SyntaxShape::RealRoot { polynomial, .. }
                | SyntaxShape::ComplexRoot { polynomial, .. } => {
                    ahead.push((*polynomial, (start, None)));
                }
                SyntaxShape::Symbol => {
                    let name = text_at(text, node.range)?;
                    let mut hides = around.iter().map(|(_, hides)| hides.as_ref());
                    if hides.all(|hides| hides.is_some_and(|hides| !hides.contains(name))) {
                        in_call |= !around.is_empty() && bindings.get(name).is_some();
                        found.push((index, node.range, name));
                    }
                }
                _ => {}
            }
        }
        if in_call {
            let mut values = found.iter().filter_map(|(.., name)| bindings.get(name));
            if values.any(|value| value.as_term().is_none()) {
                return Err(Error::new(FaultKind::Unsupported, None, NOT_AN_EXPRESSION));
            }
            return Ok(None);
        }
        let mut names = Self::default();
        let mut known = BTreeMap::new();
        for (index, range, name) in found.into_iter().rev() {
            if !known.contains_key(name) {
                // `usize` is 64 bits wide on every target of the library.
                context.charge((name.len() as u64).saturating_add(1))?;
                let value = bindings.get(name);
                known.insert(name, value.map(|_| names.values.len()));
                if let Some(value) = value {
                    let value = fault_apart(named_value(name, value, takes, context))?;
                    names.values.push((String::from(name), value));
                }
            }
            if let Some(&Some(position)) = known.get(name) {
                names.ranges.push(range);
                names.nodes.insert(index, position);
            }
        }
        Ok(Some(names))
    }

    /// The term of `text` with these names, whose values stand in its syntax tree
    /// `tree` as if they were written there.
    fn build(&self, text: &str, tree: SyntaxTree, context: &mut Context) -> Result<Term> {
        let root = tree.nodes.len().saturating_sub(1);
        let mut terms = SyntaxTerms::new(tree);
        for (&node, &position) in &self.nodes {
            let value = self.values[position].1.as_ref();
            let value = value.map(|value| value.term.clone());
            terms.place(node, value.map_err(Error::clone))?;
        }
        let term = terms.term(text, root, context)?;
        context.check_storage(term.storage(), LimitScope::Value)?;
        Ok(term)
    }

    /// The symbols of these values, also those that a call in one binds.
    fn symbols(&self, context: &mut Context) -> Result<BTreeSet<String>> {
        let mut symbols = BTreeSet::new();
        let mut terms = Vec::new();
        for value in self.values.iter().filter_map(|value| value.1.as_ref().ok()) {
            terms.push(&value.term);
            if let Some((condition, assumptions)) = &value.stored {
                terms.push(condition);
                let entries = assumptions.entries();
                symbols.extend(entries.map(|(symbol, _)| String::from(symbol)));
            }
        }
        while let Some(term) = terms.pop() {
            context.charge(1)?;
            symbols.extend(term.as_symbol().map(String::from));
            terms.extend(term.children());
        }
        Ok(symbols)
    }

    /// The balls among the values of these names, each by a symbol that now stands
    /// for it, since no term holds a ball: its name with as many `_` after it as
    /// make it none of `taken`, no word of `text` and no symbol of a value.
    fn name_balls(
        &mut self,
        bindings: &Bindings,
        text: &str,
        taken: &BTreeSet<String>,
        context: &mut Context,
    ) -> Result<BTreeMap<String, ApproxInput>> {
        let mut found = Vec::new();
        for (position, (name, _)) in self.values.iter().enumerate() {
            let ball = bindings.get(name).map(|value| ball_of(value, context));
            if let Some(Some(ball)) = ball.transpose()? {
                found.push((position, ball));
            }
        }
        let mut balls = BTreeMap::new();
        if found.is_empty() {
            return Ok(balls);
        }
        let mut used = &(&words(text) | taken) | &self.symbols(context)?;
        for (position, ball) in found {
            let symbol = fresh_symbol(&self.values[position].0, &mut used);
            let term = Term::symbol(&symbol, context)?;
            self.values[position].1 = Ok(NamedValue { term, stored: None });
            balls.insert(symbol, ApproxInput::Enclosure(Box::new(ball)));
        }
        Ok(balls)
    }

    /// `error`, without its span if one of these names is written there.
    fn locate(&self, error: Error) -> Error {
        let named = error.span().is_some_and(|span| {
            let mut ranges = self.ranges.iter();
            ranges.any(|name| span.start() < name.end && name.start < span.end())
        });
        if named { error.without_span() } else { error }
    }
}

/// `term`, a value or a condition, with every free symbol that `bindings` binds
/// replaced by its stored term, all at the same time: a symbol of a stored term is
/// not looked up again.
fn replace_bound(bindings: &Bindings, term: Term, context: &mut Context) -> Result<Term> {
    let terms = bound_terms(bindings, &term, context)?;
    if terms.is_empty() {
        return Ok(term);
    }
    substitute_operand(&term, &terms, context)
}

/// The free symbols of `term` that `bindings` binds, with their stored terms, in the
/// byte order of the names; `Fault(Unsupported)` for a name bound to a value that is
/// no term. Charges the walk of `term` and, for each free symbol, its bytes and one
/// unit before it is looked up.
fn bound_terms(
    bindings: &Bindings,
    term: &Term,
    context: &mut Context,
) -> Result<Vec<(String, Term)>> {
    let mut terms = Vec::new();
    if term.as_number().is_some() {
        return Ok(terms);
    }
    for symbol in term.free_symbols(context)? {
        // `usize` is 64 bits wide on every target of the library.
        context.charge((symbol.len() as u64).saturating_add(1))?;
        let Some(value) = bindings.get(&symbol) else {
            continue;
        };
        let Some(stored) = value.as_term() else {
            return Err(Error::new(FaultKind::Unsupported, None, NOT_AN_EXPRESSION));
        };
        terms.push((symbol, stored.clone()));
    }
    Ok(terms)
}

/// The words of `text`, among which are all its names.
fn words(text: &str) -> BTreeSet<String> {
    let words = text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'));
    words.map(String::from).collect()
}

/// `name` with as many `_` after it as make it none of `used`, which then has it.
fn fresh_symbol(name: &str, used: &mut BTreeSet<String>) -> String {
    let mut symbol = format!("{name}_");
    while used.contains(&symbol) {
        symbol.push('_');
    }
    used.insert(symbol.clone());
    symbol
}

/// `result` with a fault as a value; a request failure is an error at once.
fn fault_apart<T>(result: Result<T>) -> Result<Result<T>> {
    match result {
        Err(error) if !matches!(error.kind(), ErrorKind::Fault(_)) => Err(error),
        result => Ok(result),
    }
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

    /// The function value of the text under the assumptions `scope`, in which the
    /// names that the session of `table` binds stand for their stored values. The
    /// assumptions of a stored function value are merged with `scope`.
    ///
    /// # Errors
    ///
    /// As [`read_term`], with those of [`FunctionValue::parse`], and
    /// `Fault(ContradictoryAssumptions)`, without a span, for a stored value whose
    /// assumptions contradict `scope`.
    pub(super) fn build(
        self,
        table: &Table<'_>,
        scope: Assumptions,
        context: &mut Context,
    ) -> Result<FunctionValue> {
        Ok(self.build_numeric(table, scope, None, context)?.0)
    }

    /// [`FunctionText::build`] for `approx` with `taken`, the symbols that the
    /// request has a value or a fact for: its names may also stand for rounded
    /// numbers and for balls, and the symbols of the balls are none of `taken`.
    pub(super) fn build_numeric(
        self,
        table: &Table<'_>,
        scope: Assumptions,
        taken: Option<&BTreeSet<String>>,
        context: &mut Context,
    ) -> Result<NumericFunction> {
        let (text, tree) = (self.text, self.tree);
        let (mut balls, mut facts) = (BTreeMap::new(), BTreeSet::new());
        let Some(bindings) = table.bindings.filter(|bindings| !bindings.is_empty()) else {
            let value = FunctionValue::build_from_syntax_tree(text, tree, scope, context)?;
            return Ok((value, balls, facts));
        };
        let takes = taken.map_or(Takes::Function, |_| Takes::Numeric);
        let Some(mut names) = Names::find(bindings, text, &tree, takes, context)? else {
            let value = FunctionValue::build_from_syntax_tree(text, tree, scope, context)?;
            return Ok((replace_bound_in(bindings, value, context)?, balls, facts));
        };
        if let Some(taken) = taken {
            balls = names.name_balls(bindings, text, taken, context)?;
        }
        let mark = context.mark();
        let value = build_from_syntax(text, tree, &mut names, scope, context);
        context.restore(mark);
        let value = value.map_err(|error| names.locate(error))?;
        for stored in names.reached {
            facts.extend(stored.entries().map(|(symbol, _)| String::from(symbol)));
        }
        Ok((value, balls, facts))
    }
}

/// `value` with every free symbol of its term and its condition that `bindings` binds
/// replaced by its stored term, all at the same time. A part of the text that cancels
/// keeps its condition, which the stored terms also enter. A negative power that a
/// stored term writes adds nothing to the condition: this is not a binding of the
/// request, whose poles `f-subs` reports. The assumptions are about
/// the symbols of the value after the replacement and stay as they are. The errors are
/// those of [`bound_terms`] and [`FunctionValue::substitute_names`], without a span.
fn replace_bound_in(
    bindings: &Bindings,
    value: FunctionValue,
    context: &mut Context,
) -> Result<FunctionValue> {
    let mut terms = bound_terms(bindings, value.term(), context)?;
    for (name, term) in bound_terms(bindings, value.condition(), context)? {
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
    let unscoped = value.with_assumptions(Assumptions::new(), context)?;
    let replaced = unscoped.substitute_names(&replacements, context)?;
    replaced.with_assumptions(value.assumptions().clone(), context)
}

/// The function value of a text of `approx`, the balls by the symbols that stand
/// for them in it, and the symbols of the facts that its stored values brought.
pub(super) type NumericFunction = (
    FunctionValue,
    BTreeMap<String, ApproxInput>,
    BTreeSet<String>,
);

/// Reads `text` as a function value without assumptions but for those of its
/// stored values: both steps of [`FunctionText`] at once.
pub(super) fn read_function(
    table: &Table<'_>,
    text: &str,
    context: &mut Context,
) -> Result<FunctionValue> {
    FunctionText::read(text, context)?.build(table, Assumptions::new(), context)
}

/// Reads the text of `entry` as a record field identifier, without looking up
/// session bindings. Charges its bytes and one unit before checking the
/// trimmed text.
///
/// # Errors
///
/// `Fault(Syntax)` with the span of the trimmed text at `entry.index` when the
/// text is not a valid identifier; and the request failures of the charge.
pub(super) fn read_identifier_entry<'a>(
    name: &'static str,
    entry: Entry<'a>,
    context: &mut Context,
) -> Result<&'a str> {
    // `usize` is 64 bits wide on every target of the library.
    in_operand(
        context.charge((entry.text.len() as u64).saturating_add(1)),
        name,
        entry.index,
    )?;
    let (start, end) = ascii_trim_bounds(entry.text, 0, entry.text.len());
    let Some(trimmed) = entry.text.get(start..end) else {
        return Err(at_operand(
            Error::new(
                FaultKind::Internal,
                None,
                "invalid UTF-8 boundary in field identifier",
            ),
            name,
            entry.index,
        ));
    };
    if !is_identifier(trimmed) {
        return Err(at_operand(
            Error::new(
                FaultKind::Syntax,
                Span::new(start, end),
                "field name must be a valid identifier",
            ),
            name,
            entry.index,
        ));
    }
    Ok(trimmed)
}

/// Reads `text`, the input of `name`, with `literal_input` and the bindings of
/// `table`. When `require_bound_symbol` is true, a whole text that is one
/// unparenthesized symbol without a binding fails with `Fault(UnknownSymbol)`,
/// without a span, also outside a session.
pub(super) fn read_literal_input(
    name: &'static str,
    table: &Table<'_>,
    text: &str,
    require_bound_symbol: bool,
    context: &mut Context,
) -> Result<Value> {
    in_operand(
        read_literal_operand(table, text, require_bound_symbol, context),
        name,
        0,
    )
}

/// [`read_literal_input`] for `entry`, with the entry frame at `entry.index`.
pub(super) fn read_literal_entry(
    name: &'static str,
    table: &Table<'_>,
    entry: Entry<'_>,
    require_bound_symbol: bool,
    context: &mut Context,
) -> Result<Value> {
    in_operand(
        read_literal_operand(table, entry.text, require_bound_symbol, context),
        name,
        entry.index,
    )
}

/// Reads `text` with `literal_input`, restoring any temporary reservation on
/// `context` before returning.
fn read_literal_operand(
    table: &Table<'_>,
    text: &str,
    require_bound_symbol: bool,
    context: &mut Context,
) -> Result<Value> {
    let mark = context.mark();
    let result = read_literal_operand_inner(table, text, require_bound_symbol, context);
    context.restore(mark);
    result
}

/// Core 5-step literal operand reader:
/// 1. Bound whole-name fast path in a non-empty session (excluding `true`/`false`).
/// 2. Parse `text` with `syntax::read_literal_tree`.
/// 3. Post-parse unbound bare-name rejection when `require_bound_symbol` holds.
/// 4. Stateless / empty-session fast path via `Value::from_literal`.
/// 5. Non-empty session compound/expression resolution via `Value::from_literal_with`.
fn read_literal_operand_inner(
    table: &Table<'_>,
    text: &str,
    require_bound_symbol: bool,
    context: &mut Context,
) -> Result<Value> {
    if !matches!(trimmed(text).0, "true" | "false")
        && let Some(value) = stored::stored_if(table, text, Some, context)?
    {
        return value.clone_checked(context);
    }
    let tree = syntax::read_literal_tree(text, None, context)?;
    if require_bound_symbol
        && let [node] = tree.nodes.as_slice()
        && matches!(node.shape, SyntaxShape::Symbol)
        && !is_parenthesized_symbol(text, node.range, text.len())
    {
        let message = if table.bindings.is_some() {
            UNBOUND
        } else {
            NO_SESSION_BINDING
        };
        return Err(Error::new(FaultKind::UnknownSymbol, None, message));
    }
    let Some(bindings) = table.bindings.filter(|bindings| !bindings.is_empty()) else {
        return Value::from_literal(text, tree, context);
    };
    let root = tree.nodes.len().saturating_sub(1);
    let (whole_slots, expr_plans) = scan_literal_tree(text, &tree, bindings)?;
    // Every place of a bound name, so that an error of a container that opens
    // before its elements are built has no span over one of them. The names of
    // a plan with `in_call` join when their values take their places.
    let mut bound_ranges = Vec::new();
    for &range in whole_slots.values() {
        if bindings.get(text_at(text, range)?).is_some() {
            bound_ranges.push(range);
        }
    }
    for plan in expr_plans.values().filter(|plan| !plan.in_call) {
        for &(_, range, name) in &plan.symbols {
            if bindings.get(name).is_some() {
                bound_ranges.push(range);
            }
        }
    }
    let mut source = SessionLiteral {
        terms: SyntaxTerms::new(tree),
        bindings,
        whole_slots,
        expr_plans,
        bound_ranges,
    };
    Value::from_literal_with(text, root, &mut source, context)
        .map_err(|error| strip_bound_span(error, &source.bound_ranges))
}

/// Whether the symbol at `range` is wrapped in grouping parentheses inside
/// `source[..enclosing_end]`: true iff the first non-ASCII-whitespace byte
/// after `range.end` before `enclosing_end` is `b')'`.
fn is_parenthesized_symbol(source: &str, range: SyntaxRange, enclosing_end: usize) -> bool {
    let Some(tail) = source.as_bytes().get(range.end..enclosing_end) else {
        return false;
    };
    tail.iter()
        .find(|byte| !byte.is_ascii_whitespace())
        .is_some_and(|byte| *byte == b')')
}

/// Planned symbol resolution for an expression subtree inside a literal.
struct ExprPlan<'a> {
    range: SyntaxRange,
    in_call: bool,
    symbols: Vec<(usize, SyntaxRange, &'a str)>,
}

/// Pre-scans `tree` iteratively into whole-value symbol slots and expression
/// subtree resolution plans without charging work.
fn scan_literal_tree<'a>(
    text: &'a str,
    tree: &SyntaxTree,
    bindings: &Bindings,
) -> Result<(BTreeMap<usize, SyntaxRange>, BTreeMap<usize, ExprPlan<'a>>)> {
    let mut whole_slots = BTreeMap::new();
    let mut expr_plans = BTreeMap::new();
    if tree.nodes.is_empty() {
        return Ok((whole_slots, expr_plans));
    }
    let root = tree.nodes.len() - 1;
    let mut stack = vec![(root, text.len())];
    while let Some((index, enclosing_end)) = stack.pop() {
        let Some(node) = tree.nodes.get(index) else {
            continue;
        };
        match &node.shape {
            SyntaxShape::Literal(
                SyntaxLiteral::List(elements) | SyntaxLiteral::Tuple(elements),
            ) => {
                let inner_end = node.range.end.saturating_sub(1);
                for &elem in elements {
                    stack.push((elem, inner_end));
                }
            }
            SyntaxShape::Literal(SyntaxLiteral::Record(entries) | SyntaxLiteral::Map(entries)) => {
                let inner_end = node.range.end.saturating_sub(1);
                for entry in entries {
                    stack.push((entry.value, inner_end));
                }
            }
            SyntaxShape::Literal(SyntaxLiteral::Truth(_) | SyntaxLiteral::Text(_)) => {}
            SyntaxShape::Symbol if !is_parenthesized_symbol(text, node.range, enclosing_end) => {
                whole_slots.insert(index, node.range);
            }
            _ => {
                let plan = scan_expr_subtree(text, tree, index, bindings)?;
                if plan.in_call || !plan.symbols.is_empty() {
                    expr_plans.insert(index, plan);
                }
            }
        }
    }
    Ok((whole_slots, expr_plans))
}

/// Step of the iterative expression-subtree scanner.
enum ExprScanStep<'a> {
    Visit(usize),
    PushScope(Option<BTreeSet<&'a str>>),
    PopScope,
}

/// Iteratively collects visible symbols in left-to-right source order inside
/// the expression rooted at `expr_root`, descending into collection literals
/// and tracking `Derivative`, `Substitute`, `RealRoot`, and `ComplexRoot`
/// hiding scopes identically to `Names::find`.
fn scan_expr_subtree<'a>(
    text: &'a str,
    tree: &SyntaxTree,
    expr_root: usize,
    bindings: &Bindings,
) -> Result<ExprPlan<'a>> {
    let range = tree
        .nodes
        .get(expr_root)
        .map_or(SyntaxRange::new(0, text.len()), |node| node.range);
    let mut hiding: Vec<Option<BTreeSet<&'a str>>> = Vec::new();
    let mut symbols = Vec::new();
    let mut in_call = false;
    let mut stack = vec![ExprScanStep::Visit(expr_root)];
    while let Some(step) = stack.pop() {
        match step {
            ExprScanStep::PushScope(scope) => hiding.push(scope),
            ExprScanStep::PopScope => {
                hiding.pop();
            }
            ExprScanStep::Visit(index) => {
                let Some(node) = tree.nodes.get(index) else {
                    continue;
                };
                match &node.shape {
                    SyntaxShape::Number(_)
                    | SyntaxShape::Constant
                    | SyntaxShape::Undefined
                    | SyntaxShape::Truth(_)
                    | SyntaxShape::Literal(SyntaxLiteral::Truth(_) | SyntaxLiteral::Text(_)) => {}
                    SyntaxShape::Literal(
                        SyntaxLiteral::List(elements) | SyntaxLiteral::Tuple(elements),
                    ) => {
                        for &element in elements.iter().rev() {
                            stack.push(ExprScanStep::Visit(element));
                        }
                    }
                    SyntaxShape::Literal(
                        SyntaxLiteral::Record(entries) | SyntaxLiteral::Map(entries),
                    ) => {
                        for entry in entries.iter().rev() {
                            stack.push(ExprScanStep::Visit(entry.value));
                        }
                    }
                    SyntaxShape::Symbol => {
                        let name = text_at(text, node.range)?;
                        let visible = hiding
                            .iter()
                            .all(|scope| scope.as_ref().is_some_and(|set| !set.contains(name)));
                        if visible {
                            in_call |= !hiding.is_empty() && bindings.get(name).is_some();
                            symbols.push((index, node.range, name));
                        }
                    }
                    SyntaxShape::Negate(child)
                    | SyntaxShape::Reciprocal(child)
                    | SyntaxShape::Defined(child)
                    | SyntaxShape::Not(child) => stack.push(ExprScanStep::Visit(*child)),
                    SyntaxShape::Power { base, exponent, .. } => {
                        stack.push(ExprScanStep::Visit(*exponent));
                        stack.push(ExprScanStep::Visit(*base));
                    }
                    SyntaxShape::Sum(operands) | SyntaxShape::Product(operands) => {
                        for operand in operands.iter().rev() {
                            stack.push(ExprScanStep::Visit(operand.node));
                        }
                    }
                    SyntaxShape::Call { arguments, .. }
                    | SyntaxShape::UserCall { arguments, .. }
                    | SyntaxShape::And(arguments)
                    | SyntaxShape::Or(arguments) => {
                        for &arg in arguments.iter().rev() {
                            stack.push(ExprScanStep::Visit(arg));
                        }
                    }
                    SyntaxShape::Piecewise {
                        condition,
                        then_branch,
                        else_branch,
                    } => {
                        stack.push(ExprScanStep::Visit(*else_branch));
                        stack.push(ExprScanStep::Visit(*then_branch));
                        stack.push(ExprScanStep::Visit(*condition));
                    }
                    SyntaxShape::Derivative { expr, order, .. } => {
                        stack.push(ExprScanStep::Visit(*order));
                        stack.push(ExprScanStep::PopScope);
                        stack.push(ExprScanStep::Visit(*expr));
                        stack.push(ExprScanStep::PushScope(Some(BTreeSet::new())));
                    }
                    SyntaxShape::Substitute { target, bindings } => {
                        let mut hides = BTreeSet::new();
                        for binding in bindings {
                            hides.insert(text_at(text, binding.name)?);
                        }
                        for binding in bindings.iter().rev() {
                            stack.push(ExprScanStep::Visit(binding.value));
                        }
                        stack.push(ExprScanStep::PopScope);
                        stack.push(ExprScanStep::Visit(*target));
                        stack.push(ExprScanStep::PushScope(Some(hides)));
                    }
                    SyntaxShape::RealRoot { polynomial, index }
                    | SyntaxShape::ComplexRoot { polynomial, index } => {
                        stack.push(ExprScanStep::Visit(*index));
                        stack.push(ExprScanStep::PopScope);
                        stack.push(ExprScanStep::Visit(*polynomial));
                        stack.push(ExprScanStep::PushScope(None));
                    }
                    SyntaxShape::Comparison { left, right, .. } => {
                        stack.push(ExprScanStep::Visit(*right));
                        stack.push(ExprScanStep::Visit(*left));
                    }
                    SyntaxShape::Predicate { operand, .. } => {
                        stack.push(ExprScanStep::Visit(*operand));
                    }
                }
            }
        }
    }
    Ok(ExprPlan {
        range,
        in_call,
        symbols,
    })
}

/// Session-aware [`LiteralSource`] resolving whole-value container slots and
/// expression subtrees against the active session's bindings.
struct SessionLiteral<'a> {
    terms: SyntaxTerms,
    bindings: &'a Bindings,
    whole_slots: BTreeMap<usize, SyntaxRange>,
    expr_plans: BTreeMap<usize, ExprPlan<'a>>,
    bound_ranges: Vec<SyntaxRange>,
}

impl LiteralSource for &mut SessionLiteral<'_> {
    fn item(&mut self, source: &str, index: usize, context: &mut Context) -> Result<LiteralItem> {
        if let Some(range) = self.whole_slots.remove(&index) {
            let name = text_at(source, range)?;
            // `usize` is 64 bits wide on every target of the library.
            context.charge((name.len() as u64).saturating_add(1))?;
            if let Some(stored) = self.bindings.get(name) {
                return Ok(LiteralItem::Bound(stored.clone(), range));
            }
            return Ok(element_to_item(self.terms.element(source, index, context)?));
        }
        if let Some(plan) = self.expr_plans.remove(&index) {
            if plan.in_call {
                if plan
                    .symbols
                    .iter()
                    .filter_map(|(.., name)| self.bindings.get(name))
                    .any(|value| value.as_term().is_none())
                {
                    return Err(Error::new(FaultKind::Unsupported, None, NOT_AN_EXPRESSION));
                }
                let term = self.terms.term(source, index, context)?;
                for (_, sym_range, name) in plan.symbols {
                    if self.bindings.get(name).is_some() {
                        self.bound_ranges.push(sym_range);
                    }
                }
                let replaced = replace_bound(self.bindings, term, context)?;
                return Ok(LiteralItem::Term(replaced, plan.range));
            }
            let mut known: BTreeMap<&str, Option<Result<Term>>> = BTreeMap::new();
            for (sym_index, _, name) in plan.symbols {
                if !known.contains_key(name) {
                    // `usize` is 64 bits wide on every target of the library.
                    context.charge((name.len() as u64).saturating_add(1))?;
                    let resolved = match self.bindings.get(name) {
                        Some(value) => {
                            let named =
                                fault_apart(named_value(name, value, Takes::Term, context))?;
                            Some(named.map(|v| v.term))
                        }
                        None => None,
                    };
                    known.insert(name, resolved);
                }
                if let Some(Some(term_result)) = known.get(name) {
                    self.terms.place(sym_index, term_result.clone())?;
                }
            }
            let term = self.terms.term(source, index, context)?;
            return Ok(LiteralItem::Term(term, plan.range));
        }
        Ok(element_to_item(self.terms.element(source, index, context)?))
    }
}

/// Converts a [`SyntaxElement`] into a [`LiteralItem`].
fn element_to_item(element: SyntaxElement) -> LiteralItem {
    match element {
        SyntaxElement::Literal(literal, range) => LiteralItem::Literal(literal, range),
        SyntaxElement::Term(term, range) => LiteralItem::Term(term, range),
    }
}

/// Returns `error` without its span if the span overlaps any range of a bound
/// session name that contributed to the operand.
fn strip_bound_span(error: Error, bound_ranges: &[SyntaxRange]) -> Error {
    let overlaps = error.span().is_some_and(|span| {
        bound_ranges
            .iter()
            .any(|name| span.start() < name.end && name.start < span.end())
    });
    if overlaps {
        error.without_span()
    } else {
        error
    }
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
    let roles = stored::read_roles(name, table, context)?;
    Ok(Operands { input, roles })
}
