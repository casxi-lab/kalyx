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
//! what a value of each kind is in an expression. [`read_scope`] and the module
//! `stored` take a whole text that is one name as the name of a stored value; no
//! binding enters what the others read. Outside a session they do and charge what
//! the parser does and charges. The table also gives the assumptions of the
//! session, which [`with_session_scope`] merges with a scope once the operands are
//! read. What else a session brings to an operand, such as its user functions,
//! belongs here and in the table.

pub(super) mod stored;
mod terms;

use std::collections::{BTreeMap, BTreeSet};
use std::mem;

use crate::assumptions::Assumptions;
use crate::coefficient::{NumberField, Rationals};
use crate::context::{Context, StorageCost};
use crate::functions::{
    FunctionValue, NamedValue, Names, build_from_syntax, pairs_in, pole_bases, substitute_operand,
};
use crate::multivariate::MultivariateRing;
use crate::numerical::framework::ApproxInput;
use crate::real_sets::RealSet;
use crate::session::Bindings;
use crate::syntax::tree::{SyntaxNode, SyntaxShape, text_at};
use crate::syntax::{self, SyntaxTerms, SyntaxTree};
use crate::term::Term;
use crate::value::Value;
use crate::{CauseFrame, Error, ErrorKind, FaultKind, LimitField, LimitScope, Result};

use super::bindings::ascii_trim_bounds;
use super::metadata::{RoleMeta, RolePresence};
use super::values::copied;
use super::{Operand, Request};
use terms::{Takes, ball_of, named_value};

/// The message of a name that the session does not bind.
pub(super) const UNBOUND: &str = "the session holds no binding of this name";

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
/// without a span, for a value that no expression has.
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
    let mut names = Names::find(bindings, text, &tree, takes, context)?;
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
    fn find(
        bindings: &'a Bindings,
        text: &str,
        tree: &SyntaxTree,
        takes: Takes<'_>,
        context: &mut Context,
    ) -> Result<Self> {
        // The first operands around a node, from the outermost: where the form
        // starts, its node and the names that it hides, `None` for every name. A
        // node comes after those below it, so backwards a form comes first.
        let mut around: Vec<(usize, usize, Option<BTreeSet<&str>>)> = Vec::new();
        let mut ahead = Vec::new();
        let mut found = Vec::new();
        for (index, node) in tree.nodes.iter().enumerate().rev() {
            let start = node.range.start;
            while around.pop_if(|(form, ..)| start < *form).is_some() {}
            if let Some((_, form)) = ahead.pop_if(|(operand, _)| *operand == index) {
                around.push(form);
            }
            match &node.shape {
                SyntaxShape::Derivative { expr, .. } => {
                    ahead.push((*expr, (start, index, Some(BTreeSet::new()))));
                }
                SyntaxShape::Substitute { target, bindings } => {
                    let hides = bindings.iter().map(|left| text_at(text, left.name));
                    ahead.push((*target, (start, index, Some(hides.collect::<Result<_>>()?))));
                }
                SyntaxShape::RealRoot { polynomial, .. }
                | SyntaxShape::ComplexRoot { polynomial, .. } => {
                    ahead.push((*polynomial, (start, index, None)));
                }
                SyntaxShape::Symbol => {
                    let name = text_at(text, node.range)?;
                    let mut hides = around.iter().map(|(.., hides)| hides.as_ref());
                    if hides.all(|hides| hides.is_some_and(|hides| !hides.contains(name))) {
                        found.push((index, node.range, name, around.first().map(|form| form.1)));
                    }
                }
                _ => {}
            }
        }
        let mut names = Self::default();
        let mut known = BTreeMap::new();
        for (index, range, name, form) in found.into_iter().rev() {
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
            let Some(&Some(position)) = known.get(name) else {
                continue;
            };
            names.ranges.push(range);
            match form {
                Some(form) if names.values[position].1.is_ok() => {
                    names.forms.entry(form).or_default().push((index, position));
                }
                _ => {
                    names.nodes.insert(index, position);
                }
            }
        }
        Ok(names)
    }

    /// Gives each name in a form another symbol in the values that have it, so that
    /// a value has no symbol which a value still replaces. A name, or the symbol for
    /// its poles, is then left in what `text` builds only where a product or a power
    /// that dropped the form kept a pole with it. `back` has its value for there, and
    /// then the names for the others.
    ///
    /// Beside a form a value that has a `substitute` enters only then, wherever its
    /// name is, since what drops such a call keeps the poles with the symbols that it
    /// binds. A text without a form has the values from the start, as if written.
    fn set_apart(&mut self, text: &str, context: &mut Context) -> Result<()> {
        if self.forms.is_empty() {
            return Ok(());
        }
        let mut held = BTreeSet::new();
        for (position, (_, value)) in self.values.iter().enumerate() {
            if let Ok(value) = value
                && has_substitute(&value.term, context)?
            {
                held.insert(position);
            }
        }
        let inner = self.forms.values().flatten().map(|name| name.1);
        let named = &inner.collect() | &held;
        let symbols = self.symbols(context)?;
        let mut used = &words(text) | &symbols;
        let mut others = BTreeMap::new();
        for position in &named {
            let name = &self.values[*position].0;
            if symbols.contains(name) {
                let other = fresh_symbol(name, &mut used);
                others.insert(name.clone(), Term::symbol(&other, context)?);
                self.back[4].insert(other, Term::symbol(name, context)?);
            }
        }
        for (position, (name, value)) in self.values.iter_mut().enumerate() {
            let Ok(value) = value else { continue };
            let condition = value.stored.as_mut().map(|stored| &mut stored.0);
            for term in condition.into_iter().chain([&mut value.term]) {
                *term = replaced(term, &others, context)?;
            }
            if named.contains(&position) {
                let mut alone = Term::symbol(name, context)?;
                let held = held.contains(&position);
                let at = if held { 2 } else { 0 };
                self.back[at + 1].insert(name.clone(), value.term.clone());
                let poles = pole_bases(&value.term, context)?;
                if held || !poles.is_empty() {
                    let mut mark = fresh_symbol(name, &mut used);
                    while !used.insert(format!("{mark}_")) {
                        mark = fresh_symbol(name, &mut used);
                    }
                    self.back[at + 1].insert(mark.clone(), Term::product(&poles, context)?);
                    alone = beside(&alone, &mark, context)?;
                    self.back[at].insert(mark.clone(), Term::symbol(&mark, context)?);
                }
                self.named.insert(position, (alone, poles));
            }
        }
        Ok(())
    }

    /// The term of `text` with these names. The forms are built before the rest,
    /// and a fault of one is reported when the building comes to it.
    ///
    /// The names in the first operand of a form are symbols, which their values
    /// replace once it is built, so that no symbol of a value is captured. The poles
    /// of a value stand in a call around its name, as those of a symbol that neither
    /// `text` nor a value has, so that they stay where the name cancels, as those of
    /// a written value do, and only there.
    fn build(&mut self, text: &str, mut tree: SyntaxTree, context: &mut Context) -> Result<Term> {
        self.set_apart(text, context)?;
        // The forms move behind the root, and a node for the built one stays.
        let count = tree.nodes.len();
        for &form in self.forms.keys() {
            let range = tree.nodes[form].range;
            let shape = mem::replace(&mut tree.nodes[form].shape, SyntaxShape::Symbol);
            tree.nodes.push(SyntaxNode { range, shape });
        }
        let mut terms = SyntaxTerms::new(tree);
        for (&node, &position) in &self.nodes {
            let value = self.values[position].1.clone();
            let held = self.held(position).cloned();
            terms.place(node, value.map(|value| held.unwrap_or(value.term)))?;
        }
        for &(node, position) in self.forms.values().flatten() {
            terms.place(node, Ok(self.named[&position].0.clone()))?;
        }
        for (moved, &form) in (count..).zip(self.forms.keys()) {
            let mut term = terms.term(text, moved, context);
            for values in &self.back[..2] {
                term = term.and_then(|term| replaced(&term, values, context));
            }
            terms.place(form, fault_apart(term)?)?;
        }
        let mut term = terms.term(text, count.saturating_sub(1), context)?;
        for back in &self.back {
            term = replaced(&term, back, context)?;
        }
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

/// `term` with the terms of `pairs` for its symbols.
fn replaced(term: &Term, pairs: &BTreeMap<String, Term>, context: &mut Context) -> Result<Term> {
    let pairs = pairs_in(pairs, &[term], context)?;
    if pairs.is_empty() {
        return Ok(term.clone());
    }
    substitute_operand(term, &pairs, true, context)
}

/// The value `term` in a call that keeps a pole at 0 of the symbol `mark` where the
/// value cancels.
fn beside(term: &Term, mark: &str, context: &mut Context) -> Result<Term> {
    let pole = Term::symbol(mark, context)?.power(-1, context)?;
    let bound = format!("{mark}_");
    let value = Term::symbol(&bound, context)?;
    let value = Term::product(&[value, pole.power(0, context)?], context)?;
    Term::substitute(&value, &[(&bound, term.clone())], context)
}

/// Whether a `substitute` in `term` has a pole.
fn has_substitute(term: &Term, context: &mut Context) -> Result<bool> {
    let mut terms = vec![term];
    while let Some(term) = terms.pop() {
        if term.has_negative_power() {
            context.charge(1)?;
            if term.as_substitute_target().is_some() {
                return Ok(true);
            }
            terms.extend(term.children());
        }
    }
    Ok(false)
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
        let mut names = Names::find(bindings, text, &tree, takes, context)?;
        if let Some(taken) = taken {
            balls = names.name_balls(bindings, text, taken, context)?;
        }
        names.set_apart(text, context)?;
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
