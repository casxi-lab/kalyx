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
//! what a value of each kind is in an expression, and the module `places` where the
//! names are written. Where a `derivative` or a `substitute` around a name would bind
//! a symbol of its value, `places` writes the operand again with another symbol, and
//! this text is read instead.
//! [`read_scope`] and the module `stored` take a whole text that is one name as
//! the name of a stored value; no binding enters what the others read. Outside a
//! session they do and charge what the parser does and charges.
//! [`read_literal_operand`] reads a `literal_input`: a whole text that is one
//! bound name is that value, a bound name inside a container is copied whole,
//! and the operations that need a value reject one unbound name, also outside
//! a session. The table also
//! gives the assumptions of the session, which [`with_session_scope`] merges with
//! a scope once the operands are read, and which [`read_function`] gives to a right side
//! with a call when it reads it. The module `calls` runs the calls of the user
//! functions of the session in an operand, and then another text is read here, in which
//! names stand for their values. What else a session brings to an operand belongs here
//! and in the table.

mod calls;
pub(super) mod given;
mod places;
pub(super) mod stored;
mod terms;

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

use crate::assumptions::Assumptions;
use crate::coefficient::{NumberField, Rationals};
use crate::context::{Context, StorageCost};
use crate::functions::{FunctionValue, NamedValue, Names, build_from_syntax};
use crate::multivariate::MultivariateRing;
use crate::numerical::framework::ApproxInput;
use crate::program::{self, CompiledCall, CompiledExpr, CompiledFunction, CompiledProgram};
use crate::real_sets::RealSet;
use crate::session::NamedValues;
use crate::syntax::tree::{SyntaxLiteral, SyntaxRange, SyntaxShape, text_at};
use crate::syntax::{self, SyntaxElement, SyntaxTerms, SyntaxTree, UserCallTable};
use crate::term::Term;
use crate::value::{LiteralItem, LiteralSource, Value, is_identifier};
use crate::{
    CauseFrame, Error, ErrorKind, FaultKind, LimitField, LimitScope, MathState, Result, Settled,
    Span,
};

use super::bindings::ascii_trim_bounds;
use super::metadata::{RoleMeta, RolePresence};
use super::values::copied;
use super::{Answer, Operand, Request};
pub(super) use calls::decide;
use places::{Places, Read};
pub(super) use terms::Takes;
use terms::ball_of;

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
    /// `iter-list`, `iter-collect`, `iter-step`, `encode-value`, `decode-value`,
    /// and `value-digest`.
    pub(super) const INPUT_ONLY: Self = Self { roles: &[] };
}

/// Why the reading of an operand, and with it the operation, ends early: an error, or
/// the state in which the call of a user function in the operand has ended.
#[derive(Debug)]
pub(super) enum Stop {
    Error(Error),
    State(MathState),
}

impl From<Error> for Stop {
    fn from(error: Error) -> Self {
        Self::Error(error)
    }
}

impl Stop {
    /// This with the span of an error moved by `offset` bytes.
    pub(super) fn with_span_offset(self, offset: usize) -> Self {
        match self {
            Self::Error(error) => Self::Error(error.with_span_offset(offset)),
            Self::State(state) => Self::State(state),
        }
    }
}

/// What can get the entry frame of an operation: an error, and a stop that is one.
pub(super) trait Framed {
    /// This with `frame` as its outermost cause frame, if it is an error.
    fn framed(self, frame: CauseFrame) -> Self;
}

impl Framed for Error {
    fn framed(self, frame: CauseFrame) -> Self {
        self.with_outer_frame(frame)
    }
}

impl Framed for Stop {
    fn framed(self, frame: CauseFrame) -> Self {
        match self {
            Self::Error(error) => Self::Error(error.framed(frame)),
            Self::State(state) => Self::State(state),
        }
    }
}

/// The result of reading an operand, and of an operation that reads operands.
pub(super) type Reading<T> = std::result::Result<T, Stop>;

/// What the operation gives that has ended with `reading`: a state is a result of a
/// request and no error.
pub(super) fn settled(reading: Reading<Settled<Answer>>) -> Result<Settled<Answer>> {
    match reading {
        Ok(settled) => Ok(settled),
        Err(Stop::State(state)) => Ok(Settled::State(state)),
        Err(Stop::Error(error)) => Err(error),
    }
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
    pub(super) bindings: Option<NamedValues<'a>>,
    /// The entry with the name of a session operation, which [`start`] checks
    /// before the first operand is read.
    pub(super) bound_name: Option<Entry<'a>>,
    /// The symbols of the operation itself.
    pub(super) binds: Binds<'a>,
}

/// The symbols that an operation binds in its operands, such as the variable of `diff`.
/// They are not those of these names outside the request, so a function that an operand
/// calls uses no fact of the session about them. An operand that is a number, such as the
/// `point` of `at`, is outside, and so is the right side of a `binding` of `subs`.
#[derive(Clone, Copy, Debug)]
pub(super) enum Binds<'a> {
    /// None.
    Nothing,
    /// This variable, in the input.
    Input(&'a str),
    /// This variable, in the input and in the operands of the roles.
    Operands(&'a str),
    /// The variables in the entry of the first role, in the elements of their ring.
    Ring,
    /// The names before the `=` of the entries of the first role, in the input.
    Left,
}

impl<'a> Table<'a> {
    /// The table without entries whose operands can use `names`.
    pub(super) const fn naming(names: NamedValues<'a>) -> Self {
        Self {
            roles: Vec::new(),
            bindings: Some(names),
            bound_name: None,
            binds: Binds::Nothing,
        }
    }

    /// The table without entries for an operand in which the operation binds nothing.
    pub(super) const fn outside(&self) -> Self {
        Self {
            roles: Vec::new(),
            bindings: self.bindings,
            bound_name: None,
            binds: Binds::Nothing,
        }
    }

    /// The symbols that the operation binds in the operand that is read, for the bytes of
    /// the texts that name them. A name that is none is left to the reading of its text.
    fn bound_symbols(&self, context: &mut Context) -> Result<BTreeSet<String>> {
        let entries = self.roles.first().map_or(&[][..], Vec::as_slice);
        let mut symbols = BTreeSet::new();
        match self.binds {
            Binds::Nothing => {}
            Binds::Input(variable) | Binds::Operands(variable) => {
                context.charge((variable.len() as u64).saturating_add(1))?;
                symbols.insert(String::from(variable));
            }
            Binds::Ring | Binds::Left => {
                let name = |text| String::from(trimmed(text).0);
                for entry in entries {
                    context.charge((entry.text.len() as u64).saturating_add(1))?;
                    if matches!(self.binds, Binds::Ring) {
                        symbols.extend(entry.text.split(',').map(name));
                    } else if let Some((left, _)) = entry.text.split_once('=') {
                        symbols.insert(name(left));
                    }
                }
            }
        }
        Ok(symbols)
    }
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
pub(super) fn at_operand<E: Framed>(error: E, name: &'static str, index: u64) -> E {
    error.framed(CauseFrame::new(name, index))
}

/// The result `result` of a step at the operand `index` of the operation
/// `name`, with the entry frame on its error.
pub(super) fn in_operand<T, E: Framed>(
    result: std::result::Result<T, E>,
    name: &'static str,
    index: u64,
) -> std::result::Result<T, E> {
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
        binds: Binds::Nothing,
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
/// operation `name` at the index of the entry on an error. The operand is outside the
/// symbols of the operation but for [`Binds::Operands`].
pub(super) fn read_entry(
    name: &'static str,
    table: &Table<'_>,
    entry: Entry<'_>,
    context: &mut Context,
) -> Reading<Term> {
    let term = match table.binds {
        Binds::Operands(_) => read_term(table, entry.text, context),
        _ => read_term(&table.outside(), entry.text, context),
    };
    in_operand(term, name, entry.index)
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
/// without a span, for a value that no expression has. No error has a span when
/// another text is read instead of `text`, as [`Names::read`] says.
pub(super) fn read_term(table: &Table<'_>, text: &str, context: &mut Context) -> Reading<Term> {
    read_calling(table, text, Takes::Term, context)
}

/// [`read_term`] for an operand in the polynomial ring `ring`, whose names may
/// also stand for multivariate values. A text that is one name as a whole fails
/// with `Fault(VariableMismatch)`, without a span, for a value of another ring.
pub(super) fn read_ring_term(
    table: &Table<'_>,
    ring: &MultivariateRing<Rationals>,
    text: &str,
    context: &mut Context,
) -> Reading<Term> {
    let is_name = crate::term::check_name(trimmed(text).0).is_ok();
    read_calling(table, text, Takes::Ring(is_name.then_some(ring)), context)
}

/// Reads `text` with the start symbol `input`, where it can call the user functions of
/// the session of `table`, with values of the kinds of `takes` for its names.
fn read_calling(
    table: &Table<'_>,
    text: &str,
    takes: Takes<'_>,
    context: &mut Context,
) -> Reading<Term> {
    let grammar: Grammar = (syntax::parse, syntax::read_tree);
    let by = program::Grammar::Expression;
    match calls::read(table, text, by, context)? {
        None => Ok(read_named(table, text, grammar, takes, context)?),
        Some(tree) if calls::has_call(&tree) => {
            let by = (by, takes);
            calls::read_without(table, (text, tree), by, context, |table, text, context| {
                read_named(table, text, grammar, takes, context)
            })
        }
        Some(tree) => Ok(term_of_tree(
            table,
            (text, tree),
            grammar.1,
            takes,
            context,
        )?),
    }
}

/// [`read_term`] for a condition, with the start symbol `condition_input`.
pub(super) fn read_condition(
    table: &Table<'_>,
    text: &str,
    context: &mut Context,
) -> Reading<Term> {
    let grammar: Grammar = (syntax::parse_condition, syntax::read_condition_tree);
    Ok(read_named(table, text, grammar, Takes::Term, context)?)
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
    if table.bindings.is_none_or(NamedValues::is_empty) {
        return parse(text, context);
    }
    let tree = read(text, context)?;
    term_of_tree(table, (text, tree), read, takes, context)
}

/// The term of `text`, whose tree, which `read` gives, is `tree`, with values of the
/// kinds of `takes` for the names that the session of `table` binds.
fn term_of_tree(
    table: &Table<'_>,
    (text, tree): (&str, SyntaxTree),
    read: Read,
    takes: Takes<'_>,
    context: &mut Context,
) -> Result<Term> {
    let nothing = (BTreeMap::new(), Assumptions::new());
    let bindings = table
        .bindings
        .unwrap_or(NamedValues::new(&nothing.0, &nothing.1));
    let places = Places::find(text, &tree.nodes, 0)?;
    let read = (read, syntax::read_tree as Read);
    let (names, apart) = Names::read(bindings, places, read, takes, context)?;
    let (text, tree) = apart.unwrap_or((Cow::Borrowed(text), tree));
    let mark = context.mark();
    let result = names.build(&text, tree, context);
    context.restore(mark);
    result.map_err(|error| names.locate(error))
}

impl<'a> Names<'a> {
    /// The term of `text` with these names, whose values stand in its syntax tree
    /// `tree` as if they were written there.
    fn build(&self, text: &str, tree: SyntaxTree, context: &mut Context) -> Result<Term> {
        let root = tree.nodes.len().saturating_sub(1);
        let mut terms = SyntaxTerms::new(tree);
        self.place(&mut terms)?;
        let term = terms.term(text, root, context)?;
        context.check_storage(term.storage(), LimitScope::Value)?;
        Ok(term)
    }

    /// Puts the values of these names into the places of `terms` where they are written.
    fn place(&self, terms: &mut SyntaxTerms) -> Result<()> {
        for (&node, &position) in &self.nodes {
            let value = self.values[position].1.as_ref();
            let value = value.map(|value| value.term.clone());
            terms.place(node, value.map_err(Error::clone))?;
        }
        Ok(())
    }

    /// Whether a value of a name that is not open in `bindings` has one of `symbols`.
    fn has_symbol_of(
        &self,
        bindings: NamedValues<'_>,
        symbols: &BTreeSet<String>,
        context: &mut Context,
    ) -> Result<bool> {
        for (name, value) in &self.values {
            let Ok(value) = value else {
                continue;
            };
            if bindings.is_open(name) {
                continue;
            }
            let condition = value.stored.as_ref().map(|(condition, _)| condition);
            for term in std::iter::once(&value.term).chain(condition) {
                let free = term.free_symbols(context)?;
                if free.iter().any(|symbol| symbols.contains(symbol)) {
                    return Ok(true);
                }
            }
        }
        Ok(false)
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
        bindings: NamedValues<'_>,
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
        if named || self.is_rewritten {
            error.without_span()
        } else {
            error
        }
    }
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
/// read all its operands, and [`read_function`] for a right side with a call.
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
pub(super) fn trimmed(text: &str) -> (&str, usize) {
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
    /// Reads `text` as an expression with the start symbol `input`, which can call the
    /// user functions of the session of `table`, without building a value.
    pub(super) fn read(table: &Table<'_>, text: &'a str, context: &mut Context) -> Result<Self> {
        match calls::read(table, text, program::Grammar::Expression, context)? {
            Some(tree) => Ok(Self { text, tree }),
            None => Self::read_text(text, context),
        }
    }

    /// [`FunctionText::read`] for a text that calls no user function.
    pub(super) fn read_text(text: &'a str, context: &mut Context) -> Result<Self> {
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
    ) -> Reading<FunctionValue> {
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
    ) -> Reading<NumericFunction> {
        if !calls::has_call(&self.tree) {
            return Ok(self.build_text(table, scope, taken, context)?);
        }
        let operand = (self.text, self.tree);
        let takes = taken.map_or(Takes::Function, |_| Takes::Numeric);
        let by = (program::Grammar::Expression, takes);
        calls::read_without(table, operand, by, context, |table, text, context| {
            FunctionText::read_text(text, context)?.build_text(table, scope, taken, context)
        })
    }

    /// [`FunctionText::build_numeric`] for a text that calls no user function.
    pub(super) fn build_text(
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
        let places = Places::find(text, &tree.nodes, 0)?;
        let read: (Read, Read) = (syntax::read_tree, syntax::read_tree);
        let (mut names, apart) = Names::read(bindings, places, read, takes, context)?;
        let (text, tree) = apart.unwrap_or((Cow::Borrowed(text), tree));
        if let Some(taken) = taken {
            balls = names.name_balls(bindings, &text, taken, context)?;
        }
        let mark = context.mark();
        let value = build_from_syntax(&text, tree, &mut names, scope, context);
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
/// stored values: both steps of [`FunctionText`] at once. A text with a call has those
/// of the session of `table`, which the functions have used, as a stored value has.
pub(super) fn read_function(
    table: &Table<'_>,
    text: &str,
    context: &mut Context,
) -> Reading<FunctionValue> {
    let read = FunctionText::read(table, text, context)?;
    let scope = if calls::has_call(&read.tree) {
        with_session_scope(table, Assumptions::new(), context)?
    } else {
        Assumptions::new()
    };
    read.build(table, scope, context)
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
) -> Reading<Value> {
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
) -> Reading<Value> {
    in_operand(
        read_literal_operand(table, entry.text, require_bound_symbol, context),
        name,
        entry.index,
    )
}

/// Reads `text` with `literal_input`.
fn read_literal_operand(
    table: &Table<'_>,
    text: &str,
    require_bound_symbol: bool,
    context: &mut Context,
) -> Reading<Value> {
    let by = program::Grammar::Literal;
    match calls::read(table, text, by, context)? {
        None => Ok(read_literal_text(
            table,
            text,
            require_bound_symbol,
            context,
        )?),
        Some(tree) if calls::has_call(&tree) => {
            let by = (by, Takes::Term);
            calls::read_without(table, (text, tree), by, context, |table, text, context| {
                read_literal_text(table, text, false, context)
            })
        }
        Some(tree) => {
            let mark = context.mark();
            let result = literal_of_tree(table, (text, tree), require_bound_symbol, context);
            context.restore(mark);
            Ok(result?)
        }
    }
}

/// The value of `text` with the start symbol `literal_input`, restoring any temporary
/// reservation on `context` before returning.
fn read_literal_text(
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
    literal_of_tree(table, (text, tree), require_bound_symbol, context)
}

/// Steps 3 to 5 of [`read_literal_operand_inner`] for `text`, whose tree is `tree`.
fn literal_of_tree(
    table: &Table<'_>,
    (text, tree): (&str, SyntaxTree),
    require_bound_symbol: bool,
    context: &mut Context,
) -> Result<Value> {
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
    let (whole_slots, expressions) = scan_literal_tree(text, &tree)?;
    // Every place of a bound name, so that an error of a container that opens
    // before its elements are built has no span over one of them.
    let mut bound_ranges = Vec::new();
    for &range in whole_slots.values() {
        if bindings.get(text_at(text, range)?).is_some() {
            bound_ranges.push(range);
        }
    }
    for places in expressions.values() {
        bound_ranges.extend(places.bound_ranges(bindings));
    }
    let mut source = SessionLiteral {
        terms: SyntaxTerms::new(tree),
        bindings,
        whole_slots,
        expressions,
        bound_ranges,
    };
    Value::from_literal_with(text, root, &mut source, context)
        .map_err(|error| strip_bound_span(error, &source.bound_ranges))
}

/// The compiled expression that `text` writes, which can call the functions of
/// `names`, without substituting stored values or evaluating calls.
pub(super) fn read_expr_with_calls(
    names: NamedValues<'_>,
    text: &str,
    context: &mut Context,
) -> Result<CompiledExpr> {
    syntax::parse_with_calls(text, &user_calls(names, context)?, context)
}

/// The program that `text` writes, which can call the functions of `names`.
pub(super) fn read_program(
    names: NamedValues<'_>,
    text: &str,
    context: &mut Context,
) -> Result<CompiledProgram> {
    syntax::parse_program(text, &user_calls(names, context)?, context)
}

/// The call form that `text` writes, in which the functions of `names` have the
/// numbers of arguments that they take.
pub(super) fn read_call(
    names: NamedValues<'_>,
    text: &str,
    context: &mut Context,
) -> Result<CompiledCall> {
    syntax::parse_call(text, &user_calls(names, context)?, context)
}

/// The function that `text` defines, whose body can call the functions of `names`.
pub(super) fn read_user_function(
    names: NamedValues<'_>,
    text: &str,
    context: &mut Context,
) -> Result<CompiledFunction> {
    syntax::parse_user_function(text, &user_calls(names, context)?, context)
}

/// The functions that `names` have as values, which the reader of a program has to
/// know. Charges one unit for each name and the bytes of those of the functions. Without
/// a name nothing is charged, so the first charge is that of the text.
fn user_calls(names: NamedValues<'_>, context: &mut Context) -> Result<UserCallTable> {
    let mut calls = UserCallTable::new();
    if names.is_empty() {
        return Ok(calls);
    }
    // `usize` is 64 bits wide on every target of the library.
    context.charge(names.len() as u64)?;
    for (name, value) in names.iter() {
        if let Some(function) = value.as_user_function() {
            context.charge(name.len() as u64)?;
            calls.insert(name, function.definition().params().len());
        }
    }
    Ok(calls)
}

/// The value of the expression `text` of a program, in which the names of `names`
/// stand for their values: that of an operand with the start symbol of `grammar` in a
/// session which binds them. An error has no span, since nobody wrote the text.
pub(super) fn read_program_text(
    names: NamedValues<'_>,
    text: &str,
    grammar: program::Grammar,
    context: &mut Context,
) -> Result<Value> {
    let table = Table::naming(names);
    let value = match grammar {
        program::Grammar::Literal => read_literal_text(&table, text, false, context),
        program::Grammar::Expression => {
            let grammar: Grammar = (syntax::parse, syntax::read_tree);
            read_named(&table, text, grammar, Takes::Term, context)
                .and_then(|term| Value::from_term(term, context))
        }
    };
    value.map_err(Error::without_span)
}

/// The term for which the name of `value` stands in an expression of a program.
pub(super) fn program_term(value: &Value, context: &mut Context) -> Result<Term> {
    terms::term_of(value, Takes::Term, context).map_err(Error::without_span)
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

/// Pre-scans `tree` iteratively into whole-value symbol slots and the places of the
/// names in each expression, without charging work.
fn scan_literal_tree<'t>(
    text: &'t str,
    tree: &SyntaxTree,
) -> Result<(BTreeMap<usize, SyntaxRange>, BTreeMap<usize, Places<'t>>)> {
    let mut whole_slots = BTreeMap::new();
    let mut expressions = BTreeMap::new();
    if tree.nodes.is_empty() {
        return Ok((whole_slots, expressions));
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
                // The nodes below one come right before it, in its range.
                let above = tree.nodes[..index].iter().rev();
                let below = above.take_while(|below| below.range.start >= node.range.start);
                let first = index - below.count();
                let places = Places::find(text, &tree.nodes[first..=index], first)?;
                if !places.is_empty() {
                    expressions.insert(index, places);
                }
            }
        }
    }
    Ok((whole_slots, expressions))
}

/// Session-aware [`LiteralSource`] resolving whole-value container slots and
/// expression subtrees against the active session's bindings.
struct SessionLiteral<'a, 't> {
    terms: SyntaxTerms,
    bindings: NamedValues<'a>,
    whole_slots: BTreeMap<usize, SyntaxRange>,
    expressions: BTreeMap<usize, Places<'t>>,
    bound_ranges: Vec<SyntaxRange>,
}

impl LiteralSource for &mut SessionLiteral<'_, '_> {
    fn item(&mut self, source: &str, index: usize, context: &mut Context) -> Result<LiteralItem> {
        if let Some(range) = self.whole_slots.remove(&index) {
            let name = text_at(source, range)?;
            // `usize` is 64 bits wide on every target of the library.
            context.charge((name.len() as u64).saturating_add(1))?;
            if let Some(stored) = self.bindings.get(name) {
                return Ok(LiteralItem::Bound(stored.clone(), range));
            }
        } else if let Some(places) = self.expressions.remove(&index) {
            let range = places.range();
            let read: Read = |text, context| syntax::read_literal_tree(text, None, context);
            let read = (read, read);
            let (names, apart) = Names::read(self.bindings, places, read, Takes::Term, context)?;
            let term = if let Some((text, tree)) = apart {
                let root = tree.nodes.len().saturating_sub(1);
                let mut terms = SyntaxTerms::new(tree);
                names.place(&mut terms)?;
                terms
                    .term(&text, root, context)
                    .map_err(Error::without_span)?
            } else {
                names.place(&mut self.terms)?;
                self.terms.term(source, index, context)?
            };
            return Ok(LiteralItem::Term(term, range));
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
) -> Reading<Operands> {
    start(name, table, request, context)?;
    let input = in_operand(read_term(table, &request.input, context), name, 0)?;
    let roles = stored::read_roles(name, table, context)?;
    Ok(Operands { input, roles })
}
