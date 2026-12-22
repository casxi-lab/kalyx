//! The stored form of collection values, generic over the atoms they hold,
//! and its traversals.
//!
//! A collection value is stored as a [`Tree`]: an atom, a string, or a
//! container of further trees; records and maps hold their keys in a separate
//! vector of the same length. Every traversal is one loop over one stack of
//! tuples that borrow a slice of children, hold the position reached in it and
//! own the partial results, so no traversal depends on the native recursion
//! depth. These functions are written in the code shapes that the proof tools
//! translate (see `docs/formal-verification.md`): one loop per function, no
//! closures or iterator adapters, no range indexing of slices and no string
//! literals. They report what the value layer turns into errors as a
//! fieldless enumeration: [`SliceBounds`], or the [`LimitField`] that an
//! overflowing cost exceeds.
//!
//! A tree holds no cost: the cost of a value is cached once, in the envelope
//! of [`Value`](crate::value::Value).

use std::cmp::Ordering;

use super::key::{Key, MapKey};
use crate::context::Storage;
use crate::{Context, LimitField, Result, Truth};

/// The stored form of a collection value over the atom type `A`.
///
/// An atom position never holds a collection value, so every collection value
/// has exactly one stored form. The type implements `Drop`, `Clone`,
/// `PartialEq` and `Eq` by hand, since derived implementations recurse; code
/// therefore never moves children out of it by a pattern but borrows them or
/// takes them with `std::mem::take`.
pub(super) enum Tree<A> {
    Atom(A),
    Text(String),
    List(Vec<Tree<A>>),
    Tuple(Vec<Tree<A>>),
    Record(Vec<String>, Vec<Tree<A>>),
    Map(Vec<MapKey>, Vec<Tree<A>>),
}

/// Where the range from `lo` up to but excluding `hi` lies in a value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum SliceBounds {
    /// The range lies within the value.
    Within,
    /// The end lies beyond the length.
    EndBeyond,
    /// The end lies within the length and the start after the end.
    StartAfterEnd,
}

/// What collection values need of the atoms they hold.
pub(super) trait Atom: Sized {
    /// The cost of the atom, at least one node; an atom that does not hold its
    /// cost charges for computing it.
    fn cost(&self, context: &mut Context) -> Result<Storage>;
    /// Revalidates the atom under the limits of `context`.
    fn check(&self, context: &mut Context) -> Result<()>;
    /// The three-valued test of two atoms: `True` for equal stored forms,
    /// `False` only where the stored forms decide that the values differ, and
    /// `Unknown` otherwise.
    fn same(&self, other: &Self, context: &mut Context) -> Result<Truth>;
    /// The two-valued test whether two atoms have equal stored forms.
    fn same_stored(&self, other: &Self, context: &mut Context) -> Result<bool>;
    /// An uncharged copy; callers charge the cost first.
    fn duplicate(&self) -> Self;
}

impl<A> Drop for Tree<A> {
    fn drop(&mut self) {
        let mut stack = take_children(self);
        while let Some(mut item) = stack.pop() {
            let mut children = take_children(&mut item);
            stack.append(&mut children);
        }
    }
}

impl<A: Clone> Clone for Tree<A> {
    fn clone(&self) -> Self {
        let mut copies = clone_items(std::slice::from_ref(self));
        match copies.pop() {
            Some(copy) => copy,
            None => Tree::List(Vec::new()),
        }
    }
}

impl<A: PartialEq> PartialEq for Tree<A> {
    fn eq(&self, other: &Self) -> bool {
        eq_items(std::slice::from_ref(self), std::slice::from_ref(other))
    }
}

impl<A: Eq> Eq for Tree<A> {}

/// Moves the children of a container out, leaving it empty.
fn take_children<A>(item: &mut Tree<A>) -> Vec<Tree<A>> {
    match item {
        Tree::List(items) | Tree::Tuple(items) | Tree::Record(_, items) | Tree::Map(_, items) => {
            std::mem::take(items)
        }
        Tree::Atom(_) | Tree::Text(_) => Vec::new(),
    }
}

/// The children of a container that the caller owns.
fn take_children_of<A>(mut item: Tree<A>) -> Vec<Tree<A>> {
    take_children(&mut item)
}

const fn smaller(a: u64, b: u64) -> u64 {
    if a < b { a } else { b }
}

/// A checked sum of costs: the sum, or the limit of the component that
/// overflowed in the first addition that did not fit in a `u64`.
pub(super) type CostSum = std::result::Result<Storage, LimitField>;

/// The sum of two costs. When both components overflow, the nodes are
/// reported.
pub(super) fn add_cost(a: Storage, b: Storage) -> CostSum {
    match (a.nodes.checked_add(b.nodes), a.bytes.checked_add(b.bytes)) {
        (Some(nodes), Some(bytes)) => Ok(Storage::new(nodes, bytes)),
        (None, _) => Err(LimitField::Nodes),
        (Some(_), None) => Err(LimitField::StorageBytes),
    }
}

/// The overhead of a container, one node and eight bytes.
pub(super) const fn container() -> Storage {
    Storage::new(1, 8)
}

/// The cost of a string, one node and eight bytes plus its UTF-8 bytes.
pub(super) fn text_cost(text: &str) -> CostSum {
    match (text.len() as u64).checked_add(8) {
        Some(bytes) => Ok(Storage::new(1, bytes)),
        None => Err(LimitField::StorageBytes),
    }
}

// Type aliases only name the tuples of the traversals. A container being
// copied holds its CopyShape with copied keys, its source elements, the
// position of the next one to copy and the copies made so far.
enum CopyShape {
    List,
    Tuple,
    Record(Vec<String>),
    Map(Vec<MapKey>),
}

type Copying<'a, A> = (CopyShape, &'a [Tree<A>], usize, Vec<Tree<A>>);
type Pair<'a, A> = (&'a [Tree<A>], &'a [Tree<A>], usize);
type Walk<'a, A> = (&'a [Tree<A>], usize);

fn finish<A>(shape: CopyShape, built: Vec<Tree<A>>) -> Tree<A> {
    match shape {
        CopyShape::List => Tree::List(built),
        CopyShape::Tuple => Tree::Tuple(built),
        CopyShape::Record(keys) => Tree::Record(keys, built),
        CopyShape::Map(keys) => Tree::Map(keys, built),
    }
}

/// A copy of the elements `items`, charging one unit for every step before it
/// is made. The caller charges the cost of the copy first.
pub(super) fn copy_items<A: Atom>(
    items: &[Tree<A>],
    context: &mut Context,
) -> Result<Vec<Tree<A>>> {
    let mut result = Vec::new();
    let mut frames: Vec<Copying<'_, A>> = Vec::new();
    frames.push((CopyShape::List, items, 0, Vec::new()));
    while let Some((shape, items, next, mut built)) = frames.pop() {
        context.charge(1)?;
        if next < items.len() {
            match &items[next] {
                Tree::Atom(atom) => {
                    built.push(Tree::Atom(atom.duplicate()));
                    frames.push((shape, items, next + 1, built));
                }
                Tree::Text(text) => {
                    built.push(Tree::Text(text.clone()));
                    frames.push((shape, items, next + 1, built));
                }
                Tree::List(children) => {
                    frames.push((shape, items, next + 1, built));
                    frames.push((CopyShape::List, children, 0, Vec::new()));
                }
                Tree::Tuple(children) => {
                    frames.push((shape, items, next + 1, built));
                    frames.push((CopyShape::Tuple, children, 0, Vec::new()));
                }
                Tree::Record(names, children) => {
                    let copied = copy_keys(names, context)?;
                    frames.push((shape, items, next + 1, built));
                    frames.push((CopyShape::Record(copied), children, 0, Vec::new()));
                }
                Tree::Map(names, children) => {
                    let copied = copy_keys(names, context)?;
                    frames.push((shape, items, next + 1, built));
                    frames.push((CopyShape::Map(copied), children, 0, Vec::new()));
                }
            }
        } else {
            let done = finish(shape, built);
            match frames.pop() {
                Some((up_shape, up_items, up_next, mut siblings)) => {
                    siblings.push(done);
                    frames.push((up_shape, up_items, up_next, siblings));
                }
                None => result = take_children_of(done),
            }
        }
    }
    Ok(result)
}

/// A copy of the elements from `lo` up to but excluding `hi`, one element at a
/// time; the caller has checked that `lo <= hi <= items.len()`.
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the element and slice operations of release 0.3 call it"
    )
)]
pub(super) fn copy_range<A: Atom>(
    items: &[Tree<A>],
    lo: usize,
    hi: usize,
    context: &mut Context,
) -> Result<Vec<Tree<A>>> {
    let mut result = Vec::new();
    let mut index = lo;
    while index < hi {
        let mut copies = copy_items(std::slice::from_ref(&items[index]), context)?;
        result.append(&mut copies);
        index += 1;
    }
    Ok(result)
}

/// An uncharged copy of the elements `items`, for `Clone`.
pub(super) fn clone_items<A: Clone>(items: &[Tree<A>]) -> Vec<Tree<A>> {
    let mut result = Vec::new();
    let mut frames: Vec<Copying<'_, A>> = Vec::new();
    frames.push((CopyShape::List, items, 0, Vec::new()));
    while let Some((shape, items, next, mut built)) = frames.pop() {
        if next < items.len() {
            match &items[next] {
                Tree::Atom(atom) => {
                    built.push(Tree::Atom(atom.clone()));
                    frames.push((shape, items, next + 1, built));
                }
                Tree::Text(text) => {
                    built.push(Tree::Text(text.clone()));
                    frames.push((shape, items, next + 1, built));
                }
                Tree::List(children) => {
                    frames.push((shape, items, next + 1, built));
                    frames.push((CopyShape::List, children, 0, Vec::new()));
                }
                Tree::Tuple(children) => {
                    frames.push((shape, items, next + 1, built));
                    frames.push((CopyShape::Tuple, children, 0, Vec::new()));
                }
                Tree::Record(names, children) => {
                    let copied = clone_keys(names);
                    frames.push((shape, items, next + 1, built));
                    frames.push((CopyShape::Record(copied), children, 0, Vec::new()));
                }
                Tree::Map(names, children) => {
                    let copied = clone_keys(names);
                    frames.push((shape, items, next + 1, built));
                    frames.push((CopyShape::Map(copied), children, 0, Vec::new()));
                }
            }
        } else {
            let done = finish(shape, built);
            match frames.pop() {
                Some((up_shape, up_items, up_next, mut siblings)) => {
                    siblings.push(done);
                    frames.push((up_shape, up_items, up_next, siblings));
                }
                None => result = take_children_of(done),
            }
        }
    }
    result
}

/// Three-valued equality of two element slices: values of different kinds,
/// strings with different bytes and containers of different lengths answer
/// `False`; otherwise atoms answer by their test, and the answer is `False` if
/// any comparison is, `Unknown` if any other is and `True` otherwise. Every
/// compared pair is charged one unit, and two strings are charged the length
/// of the shorter plus one before their bytes are compared.
pub(super) fn equal_items<A: Atom>(
    left: &[Tree<A>],
    right: &[Tree<A>],
    context: &mut Context,
) -> Result<Truth> {
    if left.len() != right.len() {
        return Ok(Truth::False);
    }
    equal_walk(left, right, context)
}

fn equal_walk<A: Atom>(
    left: &[Tree<A>],
    right: &[Tree<A>],
    context: &mut Context,
) -> Result<Truth> {
    let mut answer = Truth::True;
    let mut pairs: Vec<Pair<'_, A>> = Vec::new();
    pairs.push((left, right, 0));
    while let Some((xs, ys, next)) = pairs.pop() {
        context.charge(1)?;
        if next < xs.len() {
            pairs.push((xs, ys, next + 1));
            match &xs[next] {
                Tree::Atom(p) => match &ys[next] {
                    Tree::Atom(q) => match p.same(q, context)? {
                        Truth::False => return Ok(Truth::False),
                        Truth::Unknown => answer = Truth::Unknown,
                        Truth::True => {}
                    },
                    _ => return Ok(Truth::False),
                },
                Tree::Text(a) => match &ys[next] {
                    Tree::Text(b) => {
                        let bytes = smaller(a.len() as u64, b.len() as u64);
                        context.charge(bytes.saturating_add(1))?;
                        if a != b {
                            return Ok(Truth::False);
                        }
                    }
                    _ => return Ok(Truth::False),
                },
                Tree::List(cs) => match &ys[next] {
                    Tree::List(ds) if cs.len() == ds.len() => pairs.push((cs, ds, 0)),
                    _ => return Ok(Truth::False),
                },
                Tree::Tuple(cs) => match &ys[next] {
                    Tree::Tuple(ds) if cs.len() == ds.len() => pairs.push((cs, ds, 0)),
                    _ => return Ok(Truth::False),
                },
                Tree::Record(ks, cs) => match &ys[next] {
                    Tree::Record(ls, ds) if cs.len() == ds.len() => {
                        if !same_keys(ks, ls, context)? {
                            return Ok(Truth::False);
                        }
                        pairs.push((cs, ds, 0));
                    }
                    _ => return Ok(Truth::False),
                },
                Tree::Map(ks, cs) => match &ys[next] {
                    Tree::Map(ls, ds) if cs.len() == ds.len() => {
                        if !same_keys(ks, ls, context)? {
                            return Ok(Truth::False);
                        }
                        pairs.push((cs, ds, 0));
                    }
                    _ => return Ok(Truth::False),
                },
            }
        }
    }
    Ok(answer)
}

/// Two-valued equality of the stored forms of two element slices, charged as
/// [`equal_items`]; it differs from that function only in the test of the
/// atoms, [`Atom::same_stored`].
pub(super) fn stored_equal_items<A: Atom>(
    left: &[Tree<A>],
    right: &[Tree<A>],
    context: &mut Context,
) -> Result<bool> {
    if left.len() != right.len() {
        return Ok(false);
    }
    stored_equal_walk(left, right, context)
}

fn stored_equal_walk<A: Atom>(
    left: &[Tree<A>],
    right: &[Tree<A>],
    context: &mut Context,
) -> Result<bool> {
    let mut pairs: Vec<Pair<'_, A>> = Vec::new();
    pairs.push((left, right, 0));
    while let Some((xs, ys, next)) = pairs.pop() {
        context.charge(1)?;
        if next < xs.len() {
            pairs.push((xs, ys, next + 1));
            match (&xs[next], &ys[next]) {
                (Tree::Atom(p), Tree::Atom(q)) => {
                    if !p.same_stored(q, context)? {
                        return Ok(false);
                    }
                }
                (Tree::Text(a), Tree::Text(b)) => {
                    if compare_keys(a, b, context)? != Ordering::Equal {
                        return Ok(false);
                    }
                }
                (Tree::List(cs), Tree::List(ds)) | (Tree::Tuple(cs), Tree::Tuple(ds))
                    if cs.len() == ds.len() =>
                {
                    pairs.push((cs, ds, 0));
                }
                (Tree::Record(ks, cs), Tree::Record(ls, ds)) if cs.len() == ds.len() => {
                    if !same_keys(ks, ls, context)? {
                        return Ok(false);
                    }
                    pairs.push((cs, ds, 0));
                }
                (Tree::Map(ks, cs), Tree::Map(ls, ds)) if cs.len() == ds.len() => {
                    if !same_keys(ks, ls, context)? {
                        return Ok(false);
                    }
                    pairs.push((cs, ds, 0));
                }
                _ => return Ok(false),
            }
        }
    }
    Ok(true)
}

/// Uncharged equality of stored forms, for `==`.
pub(super) fn eq_items<A: PartialEq>(left: &[Tree<A>], right: &[Tree<A>]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    eq_walk(left, right)
}

fn eq_walk<A: PartialEq>(left: &[Tree<A>], right: &[Tree<A>]) -> bool {
    let mut pairs: Vec<Pair<'_, A>> = Vec::new();
    pairs.push((left, right, 0));
    while let Some((xs, ys, next)) = pairs.pop() {
        if next < xs.len() {
            pairs.push((xs, ys, next + 1));
            match &xs[next] {
                Tree::Atom(p) => match &ys[next] {
                    Tree::Atom(q) if p == q => {}
                    _ => return false,
                },
                Tree::Text(a) => match &ys[next] {
                    Tree::Text(b) if a == b => {}
                    _ => return false,
                },
                Tree::List(cs) => match &ys[next] {
                    Tree::List(ds) if cs.len() == ds.len() => pairs.push((cs, ds, 0)),
                    _ => return false,
                },
                Tree::Tuple(cs) => match &ys[next] {
                    Tree::Tuple(ds) if cs.len() == ds.len() => pairs.push((cs, ds, 0)),
                    _ => return false,
                },
                Tree::Record(ks, cs) => match &ys[next] {
                    Tree::Record(ls, ds) if cs.len() == ds.len() && ks == ls => {
                        pairs.push((cs, ds, 0));
                    }
                    _ => return false,
                },
                Tree::Map(ks, cs) => match &ys[next] {
                    Tree::Map(ls, ds) if cs.len() == ds.len() && ks == ls => {
                        pairs.push((cs, ds, 0));
                    }
                    _ => return false,
                },
            }
        }
    }
    true
}

/// The cost of the elements `items`: one node and eight bytes for every
/// container, the bytes of every key of a record or map, one node and eight
/// bytes plus its length for every string and the cost of every atom,
/// charging one unit for every step. The first sum that overflows ends the
/// walk.
pub(super) fn cost_items<A: Atom>(items: &[Tree<A>], context: &mut Context) -> Result<CostSum> {
    let mut total = Storage::ZERO;
    let mut frames: Vec<Walk<'_, A>> = Vec::new();
    frames.push((items, 0));
    while let Some((items, next)) = frames.pop() {
        context.charge(1)?;
        if next < items.len() {
            frames.push((items, next + 1));
            let part = match &items[next] {
                Tree::Atom(atom) => atom.cost(context)?,
                Tree::Text(text) => match text_cost(text) {
                    Ok(cost) => cost,
                    Err(field) => return Ok(Err(field)),
                },
                Tree::List(children) | Tree::Tuple(children) => {
                    frames.push((children, 0));
                    container()
                }
                Tree::Record(keys, children) => {
                    frames.push((children, 0));
                    match key_cost(keys, context)? {
                        Ok(cost) => cost,
                        Err(field) => return Ok(Err(field)),
                    }
                }
                Tree::Map(keys, children) => {
                    frames.push((children, 0));
                    match key_cost(keys, context)? {
                        Ok(cost) => cost,
                        Err(field) => return Ok(Err(field)),
                    }
                }
            };
            total = match add_cost(total, part) {
                Ok(sum) => sum,
                Err(field) => return Ok(Err(field)),
            };
        }
    }
    Ok(Ok(total))
}

/// The cost of the elements from `lo` up to but excluding `hi`, one element at
/// a time; the caller has checked that `lo <= hi <= items.len()`.
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the element and slice operations of release 0.3 call it"
    )
)]
pub(super) fn cost_range<A: Atom>(
    items: &[Tree<A>],
    lo: usize,
    hi: usize,
    context: &mut Context,
) -> Result<CostSum> {
    let mut total = Storage::ZERO;
    let mut index = lo;
    while index < hi {
        let part = match cost_items(std::slice::from_ref(&items[index]), context)? {
            Ok(cost) => cost,
            Err(field) => return Ok(Err(field)),
        };
        total = match add_cost(total, part) {
            Ok(sum) => sum,
            Err(field) => return Ok(Err(field)),
        };
        index += 1;
    }
    Ok(Ok(total))
}

/// Revalidates every atom of the elements `items` under the limits of
/// `context`, charging one unit for every step.
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the collection operations of release 0.3 revalidate their operands with it"
    )
)]
pub(super) fn check_items<A: Atom>(items: &[Tree<A>], context: &mut Context) -> Result<()> {
    let mut frames: Vec<Walk<'_, A>> = Vec::new();
    frames.push((items, 0));
    while let Some((items, next)) = frames.pop() {
        context.charge(1)?;
        if next < items.len() {
            frames.push((items, next + 1));
            match &items[next] {
                Tree::Atom(atom) => atom.check(context)?,
                Tree::Text(_) => {}
                Tree::List(children)
                | Tree::Tuple(children)
                | Tree::Record(_, children)
                | Tree::Map(_, children) => frames.push((children, 0)),
            }
        }
    }
    Ok(())
}

/// Where the range from `lo` up to but excluding `hi` lies in a value of
/// length `length`: an end beyond the length before a start after the end.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the slice operation of release 0.3 calls it")
)]
pub(super) fn slice_bounds(length: usize, lo: usize, hi: usize) -> SliceBounds {
    if hi > length {
        SliceBounds::EndBeyond
    } else if lo > hi {
        SliceBounds::StartAfterEnd
    } else {
        SliceBounds::Within
    }
}

/// The copies of `left` followed by the copies of `right`.
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the concatenation operation of release 0.3 calls it"
    )
)]
pub(super) fn concat_items<A: Atom>(
    left: &[Tree<A>],
    right: &[Tree<A>],
    context: &mut Context,
) -> Result<Vec<Tree<A>>> {
    let mut result = copy_items(left, context)?;
    let mut tail = copy_items(right, context)?;
    result.append(&mut tail);
    Ok(result)
}

/// The overhead of a keyed container, counting the logical bytes of each key.
pub(super) fn key_cost<K: Key>(keys: &[K], context: &mut Context) -> Result<CostSum> {
    let mut total = container();
    let mut index = 0;
    while index < keys.len() {
        context.charge(1)?;
        total = match total.bytes.checked_add(keys[index].logical_bytes()) {
            Some(bytes) => Storage::new(total.nodes, bytes),
            None => return Ok(Err(LimitField::StorageBytes)),
        };
        index += 1;
    }
    Ok(Ok(total))
}

pub(super) fn copy_keys<K: Key>(keys: &[K], context: &mut Context) -> Result<Vec<K>> {
    let mut copies = Vec::new();
    let mut index = 0;
    while index < keys.len() {
        context.charge(1)?;
        copies.push(keys[index].copy());
        index += 1;
    }
    Ok(copies)
}

fn clone_keys<K: Key>(keys: &[K]) -> Vec<K> {
    let mut copies = Vec::new();
    let mut index = 0;
    while index < keys.len() {
        copies.push(keys[index].copy());
        index += 1;
    }
    copies
}

/// Compares keys only after charging an upper bound on the byte comparison.
pub(super) fn compare_keys<K: Key>(a: &K, b: &K, context: &mut Context) -> Result<Ordering> {
    let work = smaller(a.logical_bytes(), b.logical_bytes());
    context.charge(work.saturating_add(1))?;
    Ok(a.order(b))
}

pub(super) fn same_keys<K: Key>(a: &[K], b: &[K], context: &mut Context) -> Result<bool> {
    if a.len() != b.len() {
        return Ok(false);
    }
    same_keys_walk(a, b, context)
}

fn same_keys_walk<K: Key>(a: &[K], b: &[K], context: &mut Context) -> Result<bool> {
    let mut index = 0;
    while index < a.len() {
        if compare_keys(&a[index], &b[index], context)? != Ordering::Equal {
            return Ok(false);
        }
        index += 1;
    }
    Ok(true)
}

/// The position of a key in strictly increasing keys; every comparison is charged.
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the field and lookup accessors of release 0.3 call it"
    )
)]
pub(super) fn find_key<K: Key>(
    keys: &[K],
    key: &K,
    context: &mut Context,
) -> Result<Option<usize>> {
    let mut lo = 0;
    let mut hi = keys.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        match compare_keys(&keys[mid], key, context)? {
            Ordering::Less => lo = mid + 1,
            Ordering::Greater => hi = mid,
            Ordering::Equal => return Ok(Some(mid)),
        }
    }
    Ok(None)
}

/// The positions of `entries` in ascending order of their keys, by a bottom-up
/// merge sort over the positions: for $n$ entries, at most
/// $n \lceil \log_2 n \rceil$ charged comparisons, and one unit for every
/// position that a merge places. The entries themselves are not moved.
pub(super) fn sorted_order<K: Key, V>(
    entries: &[(K, V)],
    context: &mut Context,
) -> Result<Vec<usize>> {
    let mut order = first_positions(entries.len());
    let mut width: usize = 1;
    while width < entries.len() {
        order = merge_pass(entries, &order, width, context)?;
        width = width.saturating_mul(2);
    }
    Ok(order)
}

/// The positions `0..length`.
fn first_positions(length: usize) -> Vec<usize> {
    let mut positions = Vec::with_capacity(length);
    let mut index = 0;
    while index < length {
        positions.push(index);
        index += 1;
    }
    positions
}

/// One pass of the merge sort: merges each pair of neighboring runs of
/// `width` positions.
fn merge_pass<K: Key, V>(
    entries: &[(K, V)],
    order: &[usize],
    width: usize,
    context: &mut Context,
) -> Result<Vec<usize>> {
    let mut merged = Vec::with_capacity(order.len());
    let mut start = 0;
    while start < order.len() {
        let middle = advance(start, width, order.len());
        let end = advance(middle, width, order.len());
        merge_runs(entries, order, (start, middle, end), &mut merged, context)?;
        start = end;
    }
    Ok(merged)
}

/// `start + width`, but at most `length`; `start` is at most `length`.
const fn advance(start: usize, width: usize, length: usize) -> usize {
    if width > length - start {
        length
    } else {
        start + width
    }
}

/// Merges the sorted runs `start..middle` and `middle..end` of `order` onto
/// `merged`, charging one unit per position placed.
fn merge_runs<K: Key, V>(
    entries: &[(K, V)],
    order: &[usize],
    run: (usize, usize, usize),
    merged: &mut Vec<usize>,
    context: &mut Context,
) -> Result<()> {
    let (start, middle, end) = run;
    let mut left = start;
    let mut right = middle;
    while left < middle || right < end {
        context.charge(1)?;
        if takes_left(entries, order, (left, middle, right, end), context)? {
            merged.push(order[left]);
            left += 1;
        } else {
            merged.push(order[right]);
            right += 1;
        }
    }
    Ok(())
}

/// Whether the next position comes from the left run: when the right run is
/// used up, or when the left key is not greater than the right one.
fn takes_left<K: Key, V>(
    entries: &[(K, V)],
    order: &[usize],
    cursors: (usize, usize, usize, usize),
    context: &mut Context,
) -> Result<bool> {
    let (left, middle, right, end) = cursors;
    if left >= middle {
        return Ok(false);
    }
    if right >= end {
        return Ok(true);
    }
    let a = &entries[order[left]].0;
    let b = &entries[order[right]].0;
    Ok(compare_keys(a, b, context)? != Ordering::Greater)
}

/// Whether two neighbors of `entries` in the ascending order `order` have
/// equal keys, charging every comparison.
pub(super) fn has_repeated_key<K: Key, V>(
    entries: &[(K, V)],
    order: &[usize],
    context: &mut Context,
) -> Result<bool> {
    let mut index = 1;
    while index < order.len() {
        let previous = &entries[order[index - 1]].0;
        let key = &entries[order[index]].0;
        if compare_keys(previous, key, context)? == Ordering::Equal {
            return Ok(true);
        }
        index += 1;
    }
    Ok(false)
}
