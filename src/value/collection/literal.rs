//! The values of literals, the second stage of
//! [`parse_literal`](crate::syntax::parse_literal).
//!
//! The parser reads the whole input into a syntax tree first, so this module
//! only sees literals without syntax errors and without repeated keys. It
//! builds the stored form of the value from the innermost elements outwards,
//! with one explicit stack of the open containers: an element is built once
//! and then moved into its container, and nothing is copied. One running total
//! holds the cost of the whole literal. It grows, and is checked, before a key
//! or an element is taken, so the first part that does not fit is the one
//! reported. Only the finished form goes through a constructor of [`Value`],
//! once, which computes its cost and caches it. A bound value of a session is
//! the exception: inside a container `to_tree` copies a collection and shares
//! any other value, and at the top level `clone_checked` shares it.
//!
//! Building through the public constructors would copy every container into
//! the one around it instead, with work that grows with the square of the
//! nesting.
//!
//! The order of the steps, their charges and their spans are stated in the
//! component contract of the parser, `docs/components/syntax/contract.md`.

use crate::context::{Storage, StorageCost};
use crate::syntax::tree::{SyntaxEntry, SyntaxLiteral, SyntaxRange};
use crate::syntax::{SyntaxElement, SyntaxTerms, SyntaxTree};
use crate::term::Term;
use crate::value::{TRUTH_STORAGE, Value, truth_from_bool};
use crate::{Context, Error, FaultKind, LimitField, Result};

use super::key::{self, Key, MapKey};
use super::tree::{self, CostSum, Tree};
use super::{List, Map, Record, Text, Tuple, grow, to_tree};

#[cfg(test)]
mod tests;

/// The work units charged for taking a key or an element, besides its cost,
/// and for closing a container, besides the ordering of its keys.
const LITERAL_CHARGE: u64 = 1;

/// The contents of an open container: what is still to be built, with the next
/// one last, and what is built, in the order of the source. An entry whose
/// value is being built is still among those to be built.
enum LiteralContent {
    List(Vec<usize>, Vec<Tree<Value>>),
    Tuple(Vec<usize>, Vec<Tree<Value>>),
    Record(Vec<SyntaxEntry>, Vec<(MapKey, Tree<Value>)>),
    Map(Vec<SyntaxEntry>, Vec<(MapKey, Tree<Value>)>),
}

/// An open container of the literal, with its range.
struct LiteralFrame {
    content: LiteralContent,
    range: SyntaxRange,
}

/// The next step of building a literal.
enum LiteralStep {
    /// Build the element whose node has this index; the range is the one of
    /// the entry that it is the value of.
    Build(usize, Option<SyntaxRange>),
    /// Move this element into the innermost open container.
    Place(Tree<Value>),
    /// Go on with the innermost open container: with its next element, or by
    /// closing it when there is none.
    Continue,
}

/// One element of a literal, taken from a [`LiteralSource`] with its range.
pub(crate) enum LiteralItem {
    /// A truth value, a string or a collection, whose elements and values are
    /// still in the source.
    Literal(SyntaxLiteral, SyntaxRange),
    /// The canonical term of an expression node.
    Term(Term, SyntaxRange),
    /// A stored value from a session binding, taken whole without checking
    /// `max_depth`.
    Bound(Value, SyntaxRange),
}

/// Source of elements for building a literal value.
pub(crate) trait LiteralSource {
    /// Returns the element at node `index` of `source`.
    fn item(&mut self, source: &str, index: usize, context: &mut Context) -> Result<LiteralItem>;
}

impl LiteralSource for SyntaxTerms {
    fn item(&mut self, source: &str, index: usize, context: &mut Context) -> Result<LiteralItem> {
        match self.element(source, index, context)? {
            SyntaxElement::Literal(literal, range) => Ok(LiteralItem::Literal(literal, range)),
            SyntaxElement::Term(term, range) => Ok(LiteralItem::Term(term, range)),
        }
    }
}

/// The finished root of a literal build: either a stored tree to wrap through
/// [`finished`] or a bound value already checked and cloned at top level.
enum LiteralRoot {
    Tree(Tree<Value>),
    Bound(Value),
}

/// A literal that is being built.
struct LiteralBuild<S> {
    /// The nodes that are not built yet.
    nodes: S,
    /// The open containers, the innermost last.
    frames: Vec<LiteralFrame>,
    /// The cost of every key and element taken so far.
    total: Storage,
    /// The finished root of the whole literal, once it is built.
    root: Option<LiteralRoot>,
}

impl Value {
    /// The value of the literal of `source` that the parser read into `tree`.
    ///
    /// # Errors
    ///
    /// The errors of building a term, with `Fault(Unsupported)` for a truth
    /// value, a string or a collection that a term reaches; `ResourceLimit`
    /// with `LimitField::Depth` for a term whose depth and the containers
    /// around it together exceed `max_depth`; `ResourceLimit` for the cost of
    /// the value and for the charges; `Cancelled` and `DeadlineExceeded` on
    /// interruption; and `Fault(Internal)` for a tree that the parser does not
    /// make. Every error has a span.
    pub(crate) fn from_literal(
        source: &str,
        tree: SyntaxTree,
        context: &mut Context,
    ) -> Result<Self> {
        let root = tree.nodes.len().saturating_sub(1);
        Self::from_literal_with(source, root, SyntaxTerms::new(tree), context)
    }

    /// The value of the literal of `source` rooted at `root`, reading elements
    /// from `nodes`.
    ///
    /// Bound values yielded as [`LiteralItem::Bound`] are never checked
    /// against `max_depth`: at top level they are returned via
    /// [`Value::clone_checked`], and inside a container their storage is added
    /// to the running total and converted with [`to_tree`].
    ///
    /// # Errors
    ///
    /// As [`from_literal`](Self::from_literal), with any error returned by
    /// `nodes`.
    pub(crate) fn from_literal_with<S: LiteralSource>(
        source: &str,
        root: usize,
        nodes: S,
        context: &mut Context,
    ) -> Result<Self> {
        let whole = SyntaxRange::new(0, source.len());
        match build_root(source, root, nodes, context)? {
            Some(LiteralRoot::Tree(tree)) => spanned(finished(tree, context), whole),
            Some(LiteralRoot::Bound(value)) => Ok(value),
            None => Err(broken(whole)),
        }
    }
}

/// Builds the root of the literal of `source` starting at `root` from `nodes`.
fn build_root<S: LiteralSource>(
    source: &str,
    root: usize,
    nodes: S,
    context: &mut Context,
) -> Result<Option<LiteralRoot>> {
    let mut literal = LiteralBuild {
        nodes,
        frames: Vec::new(),
        total: Storage::ZERO,
        root: None,
    };
    let mut step = LiteralStep::Build(root, None);
    while let Some(next) = literal.advance(source, step, context)? {
        step = next;
    }
    Ok(literal.root)
}

impl<S: LiteralSource> LiteralBuild<S> {
    /// Does `step` and returns the one after it, or `None` when the literal is
    /// built.
    fn advance(
        &mut self,
        source: &str,
        step: LiteralStep,
        context: &mut Context,
    ) -> Result<Option<LiteralStep>> {
        match step {
            LiteralStep::Build(index, entry) => {
                let element = self.nodes.item(source, index, context)?;
                self.build(element, entry, context)
            }
            LiteralStep::Place(element) => match self.frames.last_mut() {
                Some(frame) => {
                    frame.place(element)?;
                    Ok(Some(LiteralStep::Continue))
                }
                None => {
                    self.root = Some(LiteralRoot::Tree(element));
                    Ok(None)
                }
            },
            LiteralStep::Continue => match self.frames.pop() {
                Some(frame) => Ok(Some(self.go_on(frame, context)?)),
                None => Err(broken(SyntaxRange::new(0, source.len()))),
            },
        }
    }

    /// Takes `element` into the literal: a container is opened, a top-level
    /// bound value finishes the build directly, and anything else is placed.
    fn build(
        &mut self,
        element: LiteralItem,
        entry: Option<SyntaxRange>,
        context: &mut Context,
    ) -> Result<Option<LiteralStep>> {
        match element {
            LiteralItem::Term(term, range) => {
                let depth = (self.frames.len() as u64).saturating_add(term.depth());
                context.check_at(LimitField::Depth, depth, range.span())?;
                let place = place_of(entry, range);
                self.take(Ok(term.storage()), place, context)?;
                let value = spanned(Value::from_term(term, context), place)?;
                Ok(Some(LiteralStep::Place(Tree::Atom(value))))
            }
            LiteralItem::Bound(value, range) => {
                if self.frames.is_empty() {
                    let cloned = spanned(value.clone_checked(context), range)?;
                    self.root = Some(LiteralRoot::Bound(cloned));
                    return Ok(None);
                }
                let place = place_of(entry, range);
                self.take(Ok(value.storage()), place, context)?;
                let tree = spanned(to_tree(&value, context), place)?;
                Ok(Some(LiteralStep::Place(tree)))
            }
            LiteralItem::Literal(SyntaxLiteral::Truth(truth), range) => {
                let place = place_of(entry, range);
                self.take(Ok(TRUTH_STORAGE), place, context)?;
                let truth = truth_from_bool(truth);
                let value = spanned(Value::from_truth(truth, context), place)?;
                Ok(Some(LiteralStep::Place(Tree::Atom(value))))
            }
            LiteralItem::Literal(SyntaxLiteral::Text(text), range) => {
                self.take(tree::text_cost(&text), place_of(entry, range), context)?;
                Ok(Some(LiteralStep::Place(Tree::Text(text))))
            }
            LiteralItem::Literal(SyntaxLiteral::List(mut elements), range) => {
                elements.reverse();
                let content = LiteralContent::List(elements, Vec::new());
                Ok(Some(self.open(content, range, entry, context)?))
            }
            LiteralItem::Literal(SyntaxLiteral::Tuple(mut elements), range) => {
                elements.reverse();
                let content = LiteralContent::Tuple(elements, Vec::new());
                Ok(Some(self.open(content, range, entry, context)?))
            }
            LiteralItem::Literal(SyntaxLiteral::Record(mut entries), range) => {
                entries.reverse();
                let content = LiteralContent::Record(entries, Vec::new());
                Ok(Some(self.open(content, range, entry, context)?))
            }
            LiteralItem::Literal(SyntaxLiteral::Map(mut entries), range) => {
                entries.reverse();
                let content = LiteralContent::Map(entries, Vec::new());
                Ok(Some(self.open(content, range, entry, context)?))
            }
        }
    }

    /// Opens the container `content`.
    fn open(
        &mut self,
        content: LiteralContent,
        range: SyntaxRange,
        entry: Option<SyntaxRange>,
        context: &mut Context,
    ) -> Result<LiteralStep> {
        self.take(Ok(tree::container()), place_of(entry, range), context)?;
        self.frames.push(LiteralFrame { content, range });
        Ok(LiteralStep::Continue)
    }

    /// Goes on with `frame`, the innermost open container: takes the key of
    /// its next entry, if it has entries, and returns the step that builds the
    /// next element, or closes the container.
    fn go_on(&mut self, frame: LiteralFrame, context: &mut Context) -> Result<LiteralStep> {
        let step = match &frame.content {
            LiteralContent::List(elements, _) | LiteralContent::Tuple(elements, _) => {
                match elements.last() {
                    Some(index) => LiteralStep::Build(*index, None),
                    None => return frame.close(context),
                }
            }
            LiteralContent::Record(entries, _) | LiteralContent::Map(entries, _) => {
                match entries.last() {
                    Some(entry) => {
                        let cost = Storage::new(0, entry.key.logical_bytes());
                        self.take(Ok(cost), entry.key_range, context)?;
                        LiteralStep::Build(entry.value, Some(entry.range))
                    }
                    None => return frame.close(context),
                }
            }
        };
        self.frames.push(frame);
        Ok(step)
    }

    /// Adds `part` to the cost of the literal, checks the sum, and charges the
    /// part, with the span of `place`.
    fn take(&mut self, part: CostSum, place: SyntaxRange, context: &mut Context) -> Result<()> {
        let part = match part {
            Ok(part) => part,
            // The check of an amount beyond u64::MAX fails under every limit.
            Err(field) => return context.check_bound_at(field, None, place.span()),
        };
        self.total = spanned(grow(self.total, part, context), place)?;
        let units = part.nodes.saturating_add(part.bytes);
        context.charge_at(units.saturating_add(LITERAL_CHARGE), place.span())
    }
}

impl LiteralFrame {
    /// Moves `element` into the container, as its next element or with the key
    /// of the entry that it is the value of.
    fn place(&mut self, element: Tree<Value>) -> Result<()> {
        match &mut self.content {
            LiteralContent::List(elements, built) | LiteralContent::Tuple(elements, built) => {
                elements.pop();
                built.push(element);
            }
            LiteralContent::Record(entries, built) | LiteralContent::Map(entries, built) => {
                match entries.pop() {
                    Some(entry) => built.push((entry.key, element)),
                    None => return Err(broken(self.range)),
                }
            }
        }
        Ok(())
    }

    /// Closes the container, whose elements are all built, and returns the
    /// step that moves it into the one around it.
    fn close(self, context: &mut Context) -> Result<LiteralStep> {
        let range = self.range;
        context.charge_at(LITERAL_CHARGE, range.span())?;
        let tree = match self.content {
            LiteralContent::List(_, built) => Tree::List(built),
            LiteralContent::Tuple(_, built) => Tree::Tuple(built),
            LiteralContent::Record(_, built) => {
                let (keys, values) = in_key_order(built, range, context)?;
                Tree::Record(names_of(keys, range)?, values)
            }
            LiteralContent::Map(_, built) => {
                let (keys, values) = in_key_order(built, range, context)?;
                Tree::Map(keys, values)
            }
        };
        Ok(LiteralStep::Place(tree))
    }
}

/// The keys of `entries` in strictly increasing order and their values, moved
/// out of `entries`, for the container of `range`. The parser refuses repeated
/// keys, so one that is found here is a broken invariant.
fn in_key_order(
    entries: Vec<(MapKey, Tree<Value>)>,
    range: SyntaxRange,
    context: &mut Context,
) -> Result<(Vec<MapKey>, Vec<Tree<Value>>)> {
    let order = spanned(tree::sorted_order(&entries, context), range)?;
    if spanned(tree::has_repeated_key(&entries, &order, context), range)? {
        return Err(broken(range));
    }
    context.charge_at(order.len() as u64, range.span())?;
    Ok(moved_in_order(entries, &order))
}

/// The keys and the values of `entries` in the order `order`, which has every
/// position once.
fn moved_in_order(
    mut entries: Vec<(MapKey, Tree<Value>)>,
    order: &[usize],
) -> (Vec<MapKey>, Vec<Tree<Value>>) {
    let mut keys = Vec::with_capacity(order.len());
    let mut values = Vec::with_capacity(order.len());
    let mut index = 0;
    while index < order.len() {
        let nothing = (MapKey::Bool(false), Tree::List(Vec::new()));
        let (key, value) = std::mem::replace(&mut entries[order[index]], nothing);
        keys.push(key);
        values.push(value);
        index += 1;
    }
    (keys, values)
}

/// The names that are the keys of a record of `range`: the parser gives each of
/// them as a text key, and only identifiers.
fn names_of(mut keys: Vec<MapKey>, range: SyntaxRange) -> Result<Vec<String>> {
    keys.reverse();
    let mut names = Vec::with_capacity(keys.len());
    while let Some(key) = keys.pop() {
        match key {
            MapKey::Text(name) if key::is_identifier(&name) => names.push(name),
            _ => return Err(broken(range)),
        }
    }
    Ok(names)
}

/// The value whose stored form is `root`, moved out of it.
pub(crate) fn finished(mut root: Tree<Value>, context: &mut Context) -> Result<Value> {
    match &mut root {
        Tree::Atom(value) => Ok(value.clone()),
        Tree::Text(text) => Value::from_text(Text(std::mem::take(text)), context),
        Tree::List(items) => Value::from_list(List(std::mem::take(items)), context),
        Tree::Tuple(items) => Value::from_tuple(Tuple(std::mem::take(items)), context),
        Tree::Record(keys, values) => {
            let (keys, values) = (std::mem::take(keys), std::mem::take(values));
            Value::from_record(Record { keys, values }, context)
        }
        Tree::Map(keys, values) => {
            let (keys, values) = (std::mem::take(keys), std::mem::take(values));
            Value::from_map(Map { keys, values }, context)
        }
    }
}

/// Where the cost of the element of `range` is reported: at the entry `entry`
/// that it is the value of, if any, and at the element otherwise.
const fn place_of(entry: Option<SyntaxRange>, range: SyntaxRange) -> SyntaxRange {
    match entry {
        Some(entry) => entry,
        None => range,
    }
}

/// `result` with the span of `range` on an error that has none.
fn spanned<T>(result: Result<T>, range: SyntaxRange) -> Result<T> {
    match result {
        Ok(value) => Ok(value),
        Err(error) => Err(error.with_default_span(range.span())),
    }
}

/// The fault of a syntax tree that the parser does not make.
fn broken(range: SyntaxRange) -> Error {
    Error::new(
        FaultKind::Internal,
        range.span(),
        "a literal whose syntax tree is broken",
    )
}
