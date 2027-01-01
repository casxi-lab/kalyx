//! Collection values: strings, lists, tuples, records and maps.
//!
//! The payloads [`Text`], [`List`], [`Tuple`], [`Record`] and [`Map`] hold
//! the stored forms of their values, trees over [`Value`] from the `tree`
//! module; records and maps also hold their keys in a separate vector in
//! strictly increasing order. An atom position of a tree never holds a
//! collection value, so every collection value has exactly one stored form,
//! and no traversal recurses through `Value`.
//!
//! Every constructor computes the cost of its result first, checks it against
//! the limits of the context, charges it, and only then allocates the result.
//! The traversals charge one unit for every step, and no charge depends on
//! which atoms are shared.
//!
//! A container stores its elements as parts of one tree and not as
//! [`Value`]s, so an accessor that reads one returns a copy and takes the
//! context: it checks and charges the cost of the copy first, as a
//! constructor does. Positions count from zero. The `operation` module has
//! the operations that take a [`Value`] of any kind, the `display` module the
//! canonical text and the `iteration` module the iterators, whose values are
//! atoms of a tree.
//!
//! The cost formulas and the complexity table are stated in the component
//! contract, `docs/components/value/contract.md#collection-values`.

mod display;
mod iteration;
mod key;
mod literal;
mod operation;
#[cfg(test)]
mod tests;
mod text;
mod tree;

use std::cmp::Ordering;
use std::fmt;
use std::slice;
use std::vec;

use crate::context::{Storage, StorageCost};
use crate::{Context, Error, FaultKind, LimitField, LimitScope, Result, Truth};

use super::Value;
use display::{Names, write_container};
use tree::{Atom, CostSum};

pub(super) use iteration::same_closures;

pub(crate) use display::{quoted, write_integer, write_quoted};
pub(crate) use iteration::{
    Call, EnumerationKind, Iterated, Iteration, Node, Progress, Stage, applied_forecast,
    check_depth, own_cost, range_count, release_captures, zip_forecast,
};
pub(crate) use key::{Key, is_identifier};
pub(crate) use literal::{LiteralItem, LiteralSource, finished};
pub(crate) use tree::{Tree, add_cost, compare_keys, container};

pub use iteration::{IteratorAdvance, IteratorForecast, IteratorStep, IteratorValue};
pub use key::MapKey;

/// What the envelope of a [`Value`] needs of a collection payload: its cost,
/// computed once when the value is made, the two equalities and the display.
pub(super) trait Collection: Clone + fmt::Debug + 'static {
    /// The cost computed from the stored form, charging one unit for every
    /// step.
    fn cost(&self, context: &mut Context) -> Result<CostSum>;
    /// The three-valued equality of two payloads of one kind.
    fn equal(&self, other: &Self, context: &mut Context) -> Result<Truth>;
    /// The two-valued equality of the stored forms of two payloads of one kind.
    fn stored_equal(&self, other: &Self, context: &mut Context) -> Result<bool>;
    /// Appends the canonical display to `out`, charging every piece of text as
    /// output before it is written.
    fn write_display(&self, out: &mut String, context: &mut Context) -> Result<()>;
}

/// The message for a position that is not below the length.
const OUT_OF_RANGE: &str = "the position is out of range";

/// A string: Unicode scalar values stored as UTF-8, without normalization.
///
/// A string is data: it is never parsed or evaluated as an expression. Its
/// value costs one node and eight bytes plus its UTF-8 bytes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Text(String);

/// A list: values of any kinds, in the order in which they were given.
#[derive(Clone)]
pub struct List(pub(crate) Vec<Tree<Value>>);

/// A tuple: values of any kinds, in order. A tuple is never equal to a list.
#[derive(Clone)]
pub struct Tuple(pub(crate) Vec<Tree<Value>>);

/// A record: identifier keys in strictly increasing UTF-8 byte order, each
/// with a value of any kind.
#[derive(Clone)]
pub struct Record {
    pub(crate) keys: Vec<String>,
    pub(crate) values: Vec<Tree<Value>>,
}

/// A map: typed keys in strictly increasing [`MapKey`] order, each with a
/// value of any kind. A map is never equal to a record.
#[derive(Clone)]
pub struct Map {
    pub(crate) keys: Vec<MapKey>,
    pub(crate) values: Vec<Tree<Value>>,
}

impl Text {
    /// The string `text`.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit` when the cost of the string exceeds
    /// `max_nodes` or `max_storage_bytes` or its charge exceeds `max_work`,
    /// and `Cancelled` or `DeadlineExceeded` on interruption.
    pub fn new(text: &str, context: &mut Context) -> Result<Self> {
        let cost = admitted(tree::text_cost(text), context)?;
        charge_copy(cost, context)?;
        Ok(Self(text.to_owned()))
    }

    /// The characters of the string.
    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl List {
    /// The list of copies of `values`, in their order.
    ///
    /// # Errors
    ///
    /// As [`Text::new`].
    pub fn from_values(values: &[Value], context: &mut Context) -> Result<Self> {
        Ok(Self(sequence(values, context)?))
    }

    /// The number of elements.
    #[must_use]
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether the list has no elements.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// A copy of the element at `position`, counted from zero.
    ///
    /// ```
    /// use kalyx::context::CancelFlag;
    /// use kalyx::value::{List, Value};
    /// use kalyx::{Context, ErrorKind, FaultKind, Limits, Truth};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// let no = Value::from_truth(Truth::False, &mut context)?;
    /// let yes = Value::from_truth(Truth::True, &mut context)?;
    /// let list = List::from_values(&[no, yes], &mut context)?;
    /// assert_eq!(list.get(1, &mut context)?.as_truth(), Some(Truth::True));
    /// let error = list.get(2, &mut context).unwrap_err();
    /// assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Unsupported));
    /// for item in list.iter(&mut context)? {
    ///     assert!(item.as_truth().is_some());
    /// }
    /// # Ok::<(), kalyx::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// `Fault(Unsupported)` when the list has no element at `position`;
    /// otherwise as [`Text::new`], for the cost of the element.
    pub fn get(&self, position: usize, context: &mut Context) -> Result<Value> {
        element(&self.0, position, context)
    }

    /// A copy of the list.
    ///
    /// # Errors
    ///
    /// As [`Text::new`], for the cost of the list.
    pub(crate) fn copied(&self, context: &mut Context) -> Result<Self> {
        let cost = admitted(sequence_cost(&self.0, context)?, context)?;
        charge_copy(cost, context)?;
        Ok(Self(tree::copy_items(&self.0, context)?))
    }

    /// Exchanges the elements at two positions of the list.
    pub(crate) fn swap(&mut self, first: usize, second: usize) {
        self.0.swap(first, second);
    }

    /// Copies of the elements, in their order.
    ///
    /// # Errors
    ///
    /// As [`Text::new`], for the cost of a copy of the whole list, which is
    /// made before the first element is returned.
    pub fn iter(&self, context: &mut Context) -> Result<vec::IntoIter<Value>> {
        Ok(copies(&self.0, context)?.into_iter())
    }
}

impl Tuple {
    /// The list of the elements of this tuple, which costs `storage` as the tuple
    /// does; charges a copy of it.
    ///
    /// # Errors
    ///
    /// `ResourceLimit` when the list does not fit, and the request failures of the
    /// charges.
    pub(crate) fn to_list(&self, storage: Storage, context: &mut Context) -> Result<List> {
        context.check_storage(storage, LimitScope::Value)?;
        charge_copy(storage, context)?;
        Ok(List(tree::copy_items(&self.0, context)?))
    }

    /// The tuple of copies of `values`, in their order.
    ///
    /// # Errors
    ///
    /// As [`Text::new`].
    pub fn from_values(values: &[Value], context: &mut Context) -> Result<Self> {
        Ok(Self(sequence(values, context)?))
    }

    /// The number of elements.
    #[must_use]
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether the tuple has no elements.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// A copy of the element at `position`, counted from zero.
    ///
    /// # Errors
    ///
    /// `Fault(Unsupported)` when the tuple has no element at `position`;
    /// otherwise as [`Text::new`], for the cost of the element.
    pub fn get(&self, position: usize, context: &mut Context) -> Result<Value> {
        element(&self.0, position, context)
    }

    /// Copies of the elements, in their order.
    ///
    /// # Errors
    ///
    /// As [`Text::new`], for the cost of a copy of the whole tuple, which is
    /// made before the first element is returned.
    pub fn iter(&self, context: &mut Context) -> Result<vec::IntoIter<Value>> {
        Ok(copies(&self.0, context)?.into_iter())
    }
}

impl Record {
    /// The record of copies of `entries`, which may come in any order.
    ///
    /// # Errors
    ///
    /// `Fault(InvalidBinding)` when a key is not an identifier or when two
    /// entries have equal keys, in this order and before the cost of the
    /// record is computed; otherwise as [`Text::new`].
    pub fn from_entries(entries: &[(String, Value)], context: &mut Context) -> Result<Self> {
        check_identifiers(entries, context)?;
        let (keys, values) = keyed(entries, context)?;
        Ok(Self { keys, values })
    }

    /// The number of entries.
    #[must_use]
    pub fn len(&self) -> usize {
        self.keys.len()
    }

    /// Whether there are no entries.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.keys.is_empty()
    }

    /// The keys, in strictly increasing UTF-8 byte order.
    #[must_use]
    pub fn keys(&self) -> &[String] {
        &self.keys
    }

    /// Copies of the values, in the order of their keys.
    ///
    /// # Errors
    ///
    /// As [`Text::new`], for the cost of a list of the values.
    pub fn values(&self, context: &mut Context) -> Result<Vec<Value>> {
        copies(&self.values, context)
    }

    /// A copy of the value whose key is `key`.
    ///
    /// # Errors
    ///
    /// `Fault(Unsupported)` when the record has no such key; otherwise as
    /// [`Text::new`], for the cost of the value.
    pub fn get(&self, key: &str, context: &mut Context) -> Result<Value> {
        // The search compares strings with strings: the copy of `key` is
        // charged before it is made.
        context.charge(charge_of_key(key.len() as u64))?;
        value_of(&self.keys, &self.values, &key.to_owned(), context)
    }

    /// Copies of the entries, in the order of their keys.
    ///
    /// # Errors
    ///
    /// As [`Text::new`], for the cost of a copy of the whole record, which is
    /// made before the first entry is returned.
    pub fn iter(&self, context: &mut Context) -> Result<vec::IntoIter<(String, Value)>> {
        Ok(entries(&self.keys, &self.values, context)?.into_iter())
    }
}

impl Map {
    /// The map of copies of `entries`, which may come in any order.
    ///
    /// # Errors
    ///
    /// `Fault(InvalidBinding)` when two entries have equal keys, before the
    /// cost of the map is computed; otherwise as [`Text::new`].
    pub fn from_entries(entries: &[(MapKey, Value)], context: &mut Context) -> Result<Self> {
        let (keys, values) = keyed(entries, context)?;
        Ok(Self { keys, values })
    }

    /// The number of entries.
    #[must_use]
    pub fn len(&self) -> usize {
        self.keys.len()
    }

    /// Whether there are no entries.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.keys.is_empty()
    }

    /// The keys, in strictly increasing order.
    #[must_use]
    pub fn keys(&self) -> &[MapKey] {
        &self.keys
    }

    /// Copies of the values, in the order of their keys.
    ///
    /// # Errors
    ///
    /// As [`Text::new`], for the cost of a list of the values.
    pub fn values(&self, context: &mut Context) -> Result<Vec<Value>> {
        copies(&self.values, context)
    }

    /// A copy of the value whose key is `key`.
    ///
    /// # Errors
    ///
    /// `Fault(Unsupported)` when the map has no such key; otherwise as
    /// [`Text::new`], for the cost of the value.
    pub fn get(&self, key: &MapKey, context: &mut Context) -> Result<Value> {
        context.charge(1)?;
        value_of(&self.keys, &self.values, key, context)
    }

    /// Copies of the entries, in the order of their keys.
    ///
    /// # Errors
    ///
    /// As [`Text::new`], for the cost of a copy of the whole map, which is
    /// made before the first entry is returned.
    pub fn iter(&self, context: &mut Context) -> Result<vec::IntoIter<(MapKey, Value)>> {
        Ok(entries(&self.keys, &self.values, context)?.into_iter())
    }
}

/// `cost`, checked against the limits as the cost of one value; a sum beyond
/// `u64::MAX` exceeds the limit of the component that overflowed.
pub(crate) fn admitted(cost: CostSum, context: &Context) -> Result<Storage> {
    match cost {
        Ok(cost) => {
            context.check_storage(cost, LimitScope::Value)?;
            Ok(cost)
        }
        Err(field) => {
            // The check of an amount beyond u64::MAX fails under every limit.
            context.check_bound_at(field, None, None)?;
            Ok(Storage::new(u64::MAX, u64::MAX))
        }
    }
}

/// The sum of `total` and `part`, checked against the limits as the cost of
/// one value; a sum beyond `u64::MAX` exceeds every limit, and the nodes are
/// reported before the bytes. A constructor adds its parts one by one and so
/// reports the first addition that exceeds a limit.
pub(crate) fn grow(total: Storage, part: Storage, context: &Context) -> Result<Storage> {
    let nodes = total.nodes.checked_add(part.nodes);
    let bytes = total.bytes.checked_add(part.bytes);
    context.check_bound_at(LimitField::Nodes, nodes, None)?;
    context.check_bound_at(LimitField::StorageBytes, bytes, None)?;
    // Exact: both sums fit in a u64.
    Ok(total.saturating_add(part))
}

/// Charges the copy of a value of cost `cost`: its nodes and its bytes.
fn charge_copy(cost: Storage, context: &mut Context) -> Result<()> {
    context.charge(cost.nodes.saturating_add(cost.bytes))
}

/// The stored forms of `values`, after the cost of the sequence is checked and
/// charged.
fn sequence(values: &[Value], context: &mut Context) -> Result<Vec<Tree<Value>>> {
    let cost = sequence_total(values, context)?;
    charge_copy(cost, context)?;
    let mut items = Vec::with_capacity(values.len());
    let mut index = 0;
    while index < values.len() {
        items.push(to_tree(&values[index], context)?);
        index += 1;
    }
    Ok(items)
}

/// The cost of a list or tuple of `values`, from their cached costs.
fn sequence_total(values: &[Value], context: &mut Context) -> Result<Storage> {
    let mut total = admitted(Ok(tree::container()), context)?;
    let mut index = 0;
    while index < values.len() {
        context.charge(1)?;
        total = grow(total, values[index].storage(), context)?;
        index += 1;
    }
    Ok(total)
}

/// Refuses a key that is not an identifier, charging its bytes and one unit.
fn check_identifiers(entries: &[(String, Value)], context: &mut Context) -> Result<()> {
    let mut index = 0;
    while index < entries.len() {
        let name = &entries[index].0;
        context.charge(name.logical_bytes().saturating_add(1))?;
        if !key::is_identifier(name) {
            return Err(Error::new(
                FaultKind::InvalidBinding,
                None,
                "a record key is not an identifier",
            ));
        }
        index += 1;
    }
    Ok(())
}

/// The keys of `entries` in strictly increasing order and the stored forms of
/// their values, after the cost of the container is checked and charged.
fn keyed<K: Key>(
    entries: &[(K, Value)],
    context: &mut Context,
) -> Result<(Vec<K>, Vec<Tree<Value>>)> {
    let order = tree::sorted_order(entries, context)?;
    if tree::has_repeated_key(entries, &order, context)? {
        return Err(Error::new(
            FaultKind::InvalidBinding,
            None,
            "two entries have the same key",
        ));
    }
    let cost = keyed_total(entries, context)?;
    charge_copy(cost, context)?;
    let mut keys = Vec::with_capacity(order.len());
    let mut values = Vec::with_capacity(order.len());
    let mut index = 0;
    while index < order.len() {
        let entry = &entries[order[index]];
        keys.push(entry.0.copy());
        values.push(to_tree(&entry.1, context)?);
        index += 1;
    }
    Ok((keys, values))
}

/// The cost of a record or map of `entries`, from the cached costs of their
/// values.
fn keyed_total<K: Key>(entries: &[(K, Value)], context: &mut Context) -> Result<Storage> {
    let mut total = admitted(Ok(tree::container()), context)?;
    let mut index = 0;
    while index < entries.len() {
        context.charge(1)?;
        let (key, value) = &entries[index];
        total = grow(total, Storage::new(0, key.logical_bytes()), context)?;
        total = grow(total, value.storage(), context)?;
        index += 1;
    }
    Ok(total)
}

/// The stored form of a copy of `value`: a collection value becomes the
/// container or string of the tree, and any other value becomes an atom that
/// shares its payload. Every step is charged; the caller charges the cost.
pub(super) fn to_tree(value: &Value, context: &mut Context) -> Result<Tree<Value>> {
    if let Some(text) = value.as_text() {
        return Ok(Tree::Text(text.0.clone()));
    }
    if let Some(list) = value.as_list() {
        return Ok(Tree::List(tree::copy_items(&list.0, context)?));
    }
    if let Some(tuple) = value.as_tuple() {
        return Ok(Tree::Tuple(tree::copy_items(&tuple.0, context)?));
    }
    if let Some(record) = value.as_record() {
        let keys = tree::copy_keys(&record.keys, context)?;
        return Ok(Tree::Record(
            keys,
            tree::copy_items(&record.values, context)?,
        ));
    }
    if let Some(map) = value.as_map() {
        let keys = tree::copy_keys(&map.keys, context)?;
        return Ok(Tree::Map(keys, tree::copy_items(&map.values, context)?));
    }
    Ok(Tree::Atom(value.duplicate()))
}

/// The value whose stored form is a copy of `tree`, the inverse of
/// [`to_tree`]: the cost of the tree is computed, checked and charged before
/// the copy is made.
fn from_tree(tree: &Tree<Value>, context: &mut Context) -> Result<Value> {
    let cost = tree::cost_items(slice::from_ref(tree), context)?;
    let cost = admitted(cost, context)?;
    charge_copy(cost, context)?;
    match tree {
        Tree::Atom(value) => Ok(value.duplicate()),
        Tree::Text(text) => Value::from_text(Text(text.clone()), context),
        Tree::List(items) => {
            let items = tree::copy_items(items, context)?;
            Value::from_list(List(items), context)
        }
        Tree::Tuple(items) => {
            let items = tree::copy_items(items, context)?;
            Value::from_tuple(Tuple(items), context)
        }
        Tree::Record(keys, values) => {
            let keys = tree::copy_keys(keys, context)?;
            let values = tree::copy_items(values, context)?;
            Value::from_record(Record { keys, values }, context)
        }
        Tree::Map(keys, values) => {
            let keys = tree::copy_keys(keys, context)?;
            let values = tree::copy_items(values, context)?;
            Value::from_map(Map { keys, values }, context)
        }
    }
}

/// A copy of the element of `items` at `position`, counted from zero.
fn element(items: &[Tree<Value>], position: usize, context: &mut Context) -> Result<Value> {
    context.charge(1)?;
    if position >= items.len() {
        return Err(unsupported(OUT_OF_RANGE));
    }
    from_tree(&items[position], context)
}

/// A copy of the value whose key in `keys` is `key`.
fn value_of<K: Key>(
    keys: &[K],
    values: &[Tree<Value>],
    key: &K,
    context: &mut Context,
) -> Result<Value> {
    match tree::find_key(keys, key, context)? {
        Some(position) => from_tree(&values[position], context),
        None => Err(unsupported("no entry has this key")),
    }
}

/// The error of an operand that an operation or accessor does not take.
fn unsupported(message: &'static str) -> Error {
    Error::new(FaultKind::Unsupported, None, message)
}

/// Copies of all elements of `items`, after the cost of a list of them is
/// checked.
fn copies(items: &[Tree<Value>], context: &mut Context) -> Result<Vec<Value>> {
    let cost = sequence_cost(items, context)?;
    admitted(cost, context)?;
    let mut values = Vec::with_capacity(items.len());
    let mut index = 0;
    while index < items.len() {
        values.push(from_tree(&items[index], context)?);
        index += 1;
    }
    Ok(values)
}

/// Copies of all entries of a record or map, after the cost of the container
/// is checked.
fn entries<K: Key>(
    keys: &[K],
    values: &[Tree<Value>],
    context: &mut Context,
) -> Result<Vec<(K, Value)>> {
    let cost = keyed_cost(keys, values, context)?;
    admitted(cost, context)?;
    let mut entries = Vec::with_capacity(keys.len());
    let mut index = 0;
    while index < keys.len() {
        context.charge(charge_of_key(keys[index].logical_bytes()))?;
        let key = keys[index].copy();
        entries.push((key, from_tree(&values[index], context)?));
        index += 1;
    }
    Ok(entries)
}

/// The charge of a copy of a key of `bytes` bytes: one unit and its bytes.
const fn charge_of_key(bytes: u64) -> u64 {
    bytes.saturating_add(1)
}

/// A value at an atom position of a tree. Its cost is cached.
impl Atom for Value {
    fn cost(&self, _context: &mut Context) -> Result<Storage> {
        Ok(self.storage())
    }

    fn check(&self, context: &mut Context) -> Result<()> {
        context.check_storage(self.storage(), LimitScope::Value)
    }

    fn same(&self, other: &Self, context: &mut Context) -> Result<Truth> {
        self.equal(other, context)
    }

    fn same_stored(&self, other: &Self, context: &mut Context) -> Result<bool> {
        self.stored_eq(other, context)
    }

    fn duplicate(&self) -> Self {
        self.clone()
    }
}

/// The cost of a list or tuple with the elements `items`.
fn sequence_cost(items: &[Tree<Value>], context: &mut Context) -> Result<CostSum> {
    match tree::cost_items(items, context)? {
        Ok(cost) => Ok(tree::add_cost(tree::container(), cost)),
        Err(field) => Ok(Err(field)),
    }
}

/// The cost of a record or map with the keys `keys` and the values `values`.
fn keyed_cost<K: Key>(
    keys: &[K],
    values: &[Tree<Value>],
    context: &mut Context,
) -> Result<CostSum> {
    let overhead = match tree::key_cost(keys, context)? {
        Ok(cost) => cost,
        Err(field) => return Ok(Err(field)),
    };
    match tree::cost_items(values, context)? {
        Ok(cost) => Ok(tree::add_cost(overhead, cost)),
        Err(field) => Ok(Err(field)),
    }
}

impl Collection for Text {
    fn cost(&self, context: &mut Context) -> Result<CostSum> {
        context.charge(1)?;
        Ok(tree::text_cost(&self.0))
    }

    fn equal(&self, other: &Self, context: &mut Context) -> Result<Truth> {
        Ok(super::truth_from_bool(self.stored_equal(other, context)?))
    }

    fn stored_equal(&self, other: &Self, context: &mut Context) -> Result<bool> {
        Ok(tree::compare_keys(&self.0, &other.0, context)? == Ordering::Equal)
    }

    fn write_display(&self, out: &mut String, context: &mut Context) -> Result<()> {
        write_quoted(&self.0, out, context)
    }
}

impl Collection for List {
    fn cost(&self, context: &mut Context) -> Result<CostSum> {
        sequence_cost(&self.0, context)
    }

    fn equal(&self, other: &Self, context: &mut Context) -> Result<Truth> {
        tree::equal_items(&self.0, &other.0, context)
    }

    fn stored_equal(&self, other: &Self, context: &mut Context) -> Result<bool> {
        tree::stored_equal_items(&self.0, &other.0, context)
    }

    fn write_display(&self, out: &mut String, context: &mut Context) -> Result<()> {
        write_container("list(", Names::Absent, &self.0, out, context)
    }
}

impl Collection for Tuple {
    fn cost(&self, context: &mut Context) -> Result<CostSum> {
        sequence_cost(&self.0, context)
    }

    fn equal(&self, other: &Self, context: &mut Context) -> Result<Truth> {
        tree::equal_items(&self.0, &other.0, context)
    }

    fn stored_equal(&self, other: &Self, context: &mut Context) -> Result<bool> {
        tree::stored_equal_items(&self.0, &other.0, context)
    }

    fn write_display(&self, out: &mut String, context: &mut Context) -> Result<()> {
        write_container("tuple(", Names::Absent, &self.0, out, context)
    }
}

impl Collection for Record {
    fn cost(&self, context: &mut Context) -> Result<CostSum> {
        keyed_cost(&self.keys, &self.values, context)
    }

    fn equal(&self, other: &Self, context: &mut Context) -> Result<Truth> {
        if !tree::same_keys(&self.keys, &other.keys, context)? {
            return Ok(Truth::False);
        }
        tree::equal_items(&self.values, &other.values, context)
    }

    fn stored_equal(&self, other: &Self, context: &mut Context) -> Result<bool> {
        if !tree::same_keys(&self.keys, &other.keys, context)? {
            return Ok(false);
        }
        tree::stored_equal_items(&self.values, &other.values, context)
    }

    fn write_display(&self, out: &mut String, context: &mut Context) -> Result<()> {
        write_container(
            "record(",
            Names::Fields(&self.keys),
            &self.values,
            out,
            context,
        )
    }
}

impl Collection for Map {
    fn cost(&self, context: &mut Context) -> Result<CostSum> {
        keyed_cost(&self.keys, &self.values, context)
    }

    fn equal(&self, other: &Self, context: &mut Context) -> Result<Truth> {
        if !tree::same_keys(&self.keys, &other.keys, context)? {
            return Ok(Truth::False);
        }
        tree::equal_items(&self.values, &other.values, context)
    }

    fn stored_equal(&self, other: &Self, context: &mut Context) -> Result<bool> {
        if !tree::same_keys(&self.keys, &other.keys, context)? {
            return Ok(false);
        }
        tree::stored_equal_items(&self.values, &other.values, context)
    }

    fn write_display(&self, out: &mut String, context: &mut Context) -> Result<()> {
        write_container("map(", Names::Keys(&self.keys), &self.values, out, context)
    }
}

/// The cost of `collection`, computed from its stored form.
pub(super) fn measure<C: Collection>(collection: &C, context: &mut Context) -> Result<Storage> {
    let cost = collection.cost(context)?;
    admitted(cost, context)
}

// The debug forms are shallow: a debug form of the elements would have to
// walk the nesting.
impl fmt::Debug for List {
    /// The number of elements.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("List")
            .field("len", &self.len())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for Tuple {
    /// The number of elements.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Tuple")
            .field("len", &self.len())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for Record {
    /// The number of entries.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Record")
            .field("len", &self.len())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for Map {
    /// The number of entries.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Map")
            .field("len", &self.len())
            .finish_non_exhaustive()
    }
}
