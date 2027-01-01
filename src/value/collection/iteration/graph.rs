//! The three walks over everything that an iterator or a user function holds:
//! the equality of two stored forms, the check of the nesting, and the release
//! of the last reference.
//!
//! An iterator holds values, and a value can be an iterator again or hold
//! iterators: the value that a stage repeats, the element that waits in a
//! zip, and the elements of a list, tuple, record or map at any depth; the
//! two sides of a zip and the source of a `map` or a `filter` are nodes themselves,
//! and the function of these two is a value. A user function holds the values
//! that it has captured, which can be or hold functions and iterators in the
//! same way. A walk that entered such a value through [`Value`] would recurse
//! once for every level. The walks here are loops over worklists instead.
//!
//! The worklists of the equality and of the nesting hold a position in every
//! open container and not its elements, so their length follows the nesting and
//! not the number of siblings. The release drops the values of a stage before
//! the iterators and functions in them, so an entry of its worklist holds a
//! reference to each of these: the number of entries follows the nesting, but
//! the size of an entry follows the number of them side by side. The loop that
//! finds them in a value holds positions again.

use std::cmp::Ordering;
use std::rc::Rc;
use std::slice;
use std::vec;

use super::super::tree::{self, Tree};
use super::{Node, Stage};
use crate::number::Integer;
use crate::program::Closure;
use crate::value::Value;
use crate::{Context, LimitField, Result};

/// Two parts whose stored forms remain to be compared.
enum Pair<'a> {
    /// The stages of two nodes.
    Nodes(&'a Node, &'a Node),
    /// The elements of two containers of one length from a position on.
    Trees(&'a [Tree<Value>], &'a [Tree<Value>], usize),
    /// The sources of two enumerations or the captures of two functions,
    /// equally many, from a position on.
    Values(&'a [Value], &'a [Value], usize),
}

/// Whether two nodes have equal stored forms, down to the last value that they
/// hold. Every step charges one unit, beside what the comparisons of keys,
/// strings and atoms charge; that both sides may be one node shortens nothing.
///
/// The cost and the forecast of a node and the lengths of the sources of an
/// enumeration follow from what is compared, so they are not compared.
pub(super) fn stored_equal(left: &Node, right: &Node, context: &mut Context) -> Result<bool> {
    equal_pairs(vec![Pair::Nodes(left, right)], context)
}

/// Whether two functions have equal stored forms: equal definitions, and equal
/// stored forms captured under the same names. It charges as [`stored_equal`]
/// does, beside the comparison of the definitions.
pub(crate) fn same_closures(
    left: &Closure,
    right: &Closure,
    context: &mut Context,
) -> Result<bool> {
    let mut work = Vec::new();
    Ok(pair_closures(left, right, &mut work, context)? && equal_pairs(work, context)?)
}

/// Whether the two parts of every pair have equal stored forms.
fn equal_pairs(mut work: Vec<Pair<'_>>, context: &mut Context) -> Result<bool> {
    while let Some(pair) = work.pop() {
        #[cfg(test)]
        record_work_peak(work.len() + 1);
        context.charge(1)?;
        let same = match pair {
            Pair::Nodes(a, b) => pair_stages(&a.stage, &b.stage, &mut work, context)?,
            Pair::Trees(a, b, next) if next < a.len() => {
                work.push(Pair::Trees(a, b, next + 1));
                pair_trees(&a[next], &b[next], &mut work, context)?
            }
            Pair::Values(a, b, next) if next < a.len() => {
                work.push(Pair::Values(a, b, next + 1));
                pair_values(&a[next], &b[next], &mut work, context)?
            }
            Pair::Trees(..) | Pair::Values(..) => true,
        };
        if !same {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Compares what two stages hold themselves, and pushes the rest on `work`.
fn pair_stages<'a>(
    left: &'a Stage,
    right: &'a Stage,
    work: &mut Vec<Pair<'a>>,
    context: &mut Context,
) -> Result<bool> {
    match (left, right) {
        (
            Stage::Range { next, end, step },
            Stage::Range {
                next: other_next,
                end: other_end,
                step: other_step,
            },
        ) => Ok(same_integers(next, other_next, context)?
            && same_integers(end, other_end, context)?
            && same_integers(step, other_step, context)?),
        (
            Stage::Count { next, step },
            Stage::Count {
                next: other_next,
                step: other_step,
            },
        ) => {
            Ok(same_integers(next, other_next, context)?
                && same_integers(step, other_step, context)?)
        }
        (Stage::Repeat(value), Stage::Repeat(other)) => pair_values(value, other, work, context),
        (
            Stage::List { source, position },
            Stage::List {
                source: other_source,
                position: other_position,
            },
        ) => Ok(position == other_position && pair_values(source, other_source, work, context)?),
        (
            Stage::Zip {
                left,
                right,
                pending,
            },
            Stage::Zip {
                left: other_left,
                right: other_right,
                pending: other_pending,
            },
        ) => {
            work.push(Pair::Nodes(right, other_right));
            work.push(Pair::Nodes(left, other_left));
            match (pending, other_pending) {
                (Some(value), Some(other)) => pair_values(value, other, work, context),
                (None, None) => Ok(true),
                (Some(_), None) | (None, Some(_)) => Ok(false),
            }
        }
        (
            Stage::Enumeration {
                kind,
                sources,
                k,
                positions,
                done,
                ..
            },
            Stage::Enumeration {
                kind: other_kind,
                sources: other_sources,
                k: other_k,
                positions: other_positions,
                done: other_done,
                ..
            },
        ) => {
            let same = kind == other_kind
                && k == other_k
                && done == other_done
                && sources.len() == other_sources.len()
                && same_positions(positions, other_positions, context)?;
            if same {
                work.push(Pair::Values(sources, other_sources, 0));
            }
            Ok(same)
        }
        (
            Stage::Map { source, function },
            Stage::Map {
                source: other_source,
                function: other_function,
            },
        )
        | (
            Stage::Filter { source, function },
            Stage::Filter {
                source: other_source,
                function: other_function,
            },
        ) => {
            work.push(Pair::Nodes(source, other_source));
            pair_values(function, other_function, work, context)
        }
        _ => Ok(false),
    }
}

/// Compares two values as far as they hold no others, and pushes the parts of
/// two containers and the roots of two iterators on `work`.
fn pair_values<'a>(
    left: &'a Value,
    right: &'a Value,
    work: &mut Vec<Pair<'a>>,
    context: &mut Context,
) -> Result<bool> {
    if let (Some(a), Some(b)) = (left.as_iterator(), right.as_iterator()) {
        work.push(Pair::Nodes(&a.root, &b.root));
        return Ok(true);
    }
    if let (Some(a), Some(b)) = (left.as_user_function(), right.as_user_function()) {
        return pair_closures(&a.closure, &b.closure, work, context);
    }
    if let (Some(a), Some(b)) = (left.as_list(), right.as_list()) {
        return Ok(pair_items(&a.0, &b.0, work));
    }
    if let (Some(a), Some(b)) = (left.as_tuple(), right.as_tuple()) {
        return Ok(pair_items(&a.0, &b.0, work));
    }
    if let (Some(a), Some(b)) = (left.as_record(), right.as_record()) {
        return Ok(
            tree::same_keys(&a.keys, &b.keys, context)? && pair_items(&a.values, &b.values, work)
        );
    }
    if let (Some(a), Some(b)) = (left.as_map(), right.as_map()) {
        return Ok(
            tree::same_keys(&a.keys, &b.keys, context)? && pair_items(&a.values, &b.values, work)
        );
    }
    // Two strings, two atoms or two values of different kinds: the comparison
    // meets no value inside them.
    left.stored_eq(right, context)
}

/// Compares the definitions of two functions and the names of their captures,
/// and pushes the captured values on `work`.
fn pair_closures<'a>(
    left: &'a Closure,
    right: &'a Closure,
    work: &mut Vec<Pair<'a>>,
    context: &mut Context,
) -> Result<bool> {
    let same = left.same_definition(right, context)?;
    if same {
        work.push(Pair::Values(&left.values, &right.values, 0));
    }
    Ok(same)
}

/// As [`pair_values`], for two elements of containers.
fn pair_trees<'a>(
    left: &'a Tree<Value>,
    right: &'a Tree<Value>,
    work: &mut Vec<Pair<'a>>,
    context: &mut Context,
) -> Result<bool> {
    match (left, right) {
        (Tree::Atom(a), Tree::Atom(b)) => pair_values(a, b, work, context),
        (Tree::Text(a), Tree::Text(b)) => Ok(tree::compare_keys(a, b, context)? == Ordering::Equal),
        (Tree::List(a), Tree::List(b)) | (Tree::Tuple(a), Tree::Tuple(b)) => {
            Ok(pair_items(a, b, work))
        }
        (Tree::Record(keys, a), Tree::Record(other_keys, b)) => {
            Ok(tree::same_keys(keys, other_keys, context)? && pair_items(a, b, work))
        }
        (Tree::Map(keys, a), Tree::Map(other_keys, b)) => {
            Ok(tree::same_keys(keys, other_keys, context)? && pair_items(a, b, work))
        }
        _ => Ok(false),
    }
}

/// Pushes the elements of two containers on `work` when there are equally
/// many; otherwise the containers differ.
fn pair_items<'a>(
    left: &'a [Tree<Value>],
    right: &'a [Tree<Value>],
    work: &mut Vec<Pair<'a>>,
) -> bool {
    if left.len() != right.len() {
        return false;
    }
    work.push(Pair::Trees(left, right, 0));
    true
}

fn same_integers(left: &Integer, right: &Integer, context: &mut Context) -> Result<bool> {
    Ok(left.cmp_scratch(right, context)? == Ordering::Equal)
}

fn same_positions(left: &[usize], right: &[usize], context: &mut Context) -> Result<bool> {
    if left.len() != right.len() {
        return Ok(false);
    }
    let mut index = 0;
    while index < left.len() {
        context.charge(1)?;
        if left[index] != right[index] {
            return Ok(false);
        }
        index += 1;
    }
    Ok(true)
}

/// Parts that remain to be visited, with the number of the levels around them.
enum Visit<'a> {
    /// A node.
    Node(&'a Node, u64),
    /// The elements of a container from a position on.
    Trees(&'a [Tree<Value>], usize, u64),
    /// Values side by side from a position on.
    Values(&'a [Value], usize, u64),
}

/// The levels of a string, a term or any other value that is no container, no
/// iterator, no function and no program.
const LEAF_LEVELS: u64 = 0;

/// Refuses a value of more than `max_depth` levels: every list, tuple, record
/// and map and every stage of an iterator adds one to what is in it, a user
/// function and a program have the depth that they keep, and any other value has
/// [`LEAF_LEVELS`]. Returns the number of levels. The sides of a zip and the element that
/// waits in it, the source and the function of a `map` or a `filter`, the sources of an
/// enumeration and the value of any other stage are one level below the stage. Every step charges one unit, and the walk ends
/// at the first level beyond the limit.
///
/// # Errors
///
/// `ResourceLimit` naming `max_depth`; otherwise the request failures of the
/// charge.
pub(crate) fn check_depth(value: &Value, context: &mut Context) -> Result<u64> {
    let mut deepest = 0;
    let mut work = vec![Visit::Values(slice::from_ref(value), 0, 0)];
    while let Some(visit) = work.pop() {
        #[cfg(test)]
        record_work_peak(work.len() + 1);
        context.charge(1)?;
        match visit {
            Visit::Node(node, around) => {
                let level = enter(around, 1, context)?;
                deepest = deepest.max(level);
                visit_stage(&node.stage, level, &mut work);
            }
            Visit::Trees(items, next, level) if next < items.len() => {
                work.push(Visit::Trees(items, next + 1, level));
                match &items[next] {
                    Tree::Atom(value) => {
                        deepest = deepest.max(visit_value(value, level, &mut work, context)?);
                    }
                    Tree::Text(_) => {
                        enter(level, LEAF_LEVELS, context)?;
                    }
                    Tree::List(children)
                    | Tree::Tuple(children)
                    | Tree::Record(_, children)
                    | Tree::Map(_, children) => {
                        let level = enter(level, 1, context)?;
                        deepest = deepest.max(level);
                        work.push(Visit::Trees(children, 0, level));
                    }
                }
            }
            Visit::Values(values, next, level) if next < values.len() => {
                work.push(Visit::Values(values, next + 1, level));
                deepest = deepest.max(visit_value(&values[next], level, &mut work, context)?);
            }
            Visit::Trees(..) | Visit::Values(..) => {}
        }
    }
    Ok(deepest)
}

/// The number of levels after `levels` more, checked against `max_depth`.
fn enter(around: u64, levels: u64, context: &Context) -> Result<u64> {
    // Exact: the levels of a value in memory fit in a u64.
    let level = around.saturating_add(levels);
    context.check(LimitField::Depth, level)?;
    Ok(level)
}

/// Pushes the parts of `value` on `work`; `level` counts the levels around it.
/// Returns the levels with those of `value` that are known here.
fn visit_value<'a>(
    value: &'a Value,
    level: u64,
    work: &mut Vec<Visit<'a>>,
    context: &Context,
) -> Result<u64> {
    let items = if let Some(iterator) = value.as_iterator() {
        work.push(Visit::Node(&iterator.root, level));
        return Ok(level);
    } else if let Some(function) = value.as_user_function() {
        return enter(level, function.closure.depth, context);
    } else if let Some(list) = value.as_list() {
        &list.0
    } else if let Some(tuple) = value.as_tuple() {
        &tuple.0
    } else if let Some(record) = value.as_record() {
        &record.values
    } else if let Some(map) = value.as_map() {
        &map.values
    } else {
        return enter(level, value.program_depth().unwrap_or(LEAF_LEVELS), context);
    };
    let level = enter(level, 1, context)?;
    work.push(Visit::Trees(items, 0, level));
    Ok(level)
}

/// Pushes the nodes and values that `stage` holds on `work`.
fn visit_stage<'a>(stage: &'a Stage, level: u64, work: &mut Vec<Visit<'a>>) {
    match stage {
        Stage::Range { .. } | Stage::Count { .. } => {}
        Stage::Repeat(value) | Stage::List { source: value, .. } => {
            work.push(Visit::Values(slice::from_ref(value), 0, level));
        }
        Stage::Zip {
            left,
            right,
            pending,
        } => {
            work.push(Visit::Node(right, level));
            work.push(Visit::Node(left, level));
            if let Some(value) = pending {
                work.push(Visit::Values(slice::from_ref(value), 0, level));
            }
        }
        Stage::Map { source, function } | Stage::Filter { source, function } => {
            work.push(Visit::Node(source, level));
            work.push(Visit::Values(slice::from_ref(function), 0, level));
        }
        Stage::Enumeration { sources, .. } => work.push(Visit::Values(sources, 0, level)),
    }
}

/// What holds values that can nest: the root of an iterator, or a function.
enum Root {
    Stages(Rc<Node>),
    Function(Rc<Closure>),
}

/// Drops `stage`, taken from a node without another holder.
///
/// A node or a function whose last reference goes away gives the iterators and
/// functions in it to the worklist before the rest of it is dropped, so no drop
/// of a value reaches the last reference of one. A node, function or value with
/// another holder only loses a reference, and what it holds is not visited.
pub(super) fn release(stage: Stage) {
    let mut work = Vec::new();
    push_roots(stage, &mut work);
    release_roots(work);
}

/// Drops the captures `values`, taken from a function without another holder,
/// as [`release`] drops a stage.
pub(crate) fn release_captures(values: Vec<Value>) {
    let mut work = Vec::new();
    push_captures(values, &mut work);
    release_roots(work);
}

/// Drops the roots in `work` and everything that they alone hold.
fn release_roots(mut work: Vec<vec::IntoIter<Root>>) {
    while let Some(mut roots) = work.pop() {
        #[cfg(test)]
        record_work_peak(work.len() + 1);
        let root = roots.next();
        // An entry that is used up does not stay, so a chain needs only one.
        if !roots.as_slice().is_empty() {
            work.push(roots);
        }
        match root {
            Some(Root::Stages(node)) => {
                if let Some(mut node) = Rc::into_inner(node) {
                    push_roots(node.take_stage(), &mut work);
                }
            }
            Some(Root::Function(closure)) => {
                if let Some(mut closure) = Rc::into_inner(closure) {
                    push_captures(closure.take_values(), &mut work);
                }
            }
            None => {}
        }
    }
}

/// Drops `values` but for the iterators and functions in them, which go on
/// `work` as one entry if there are any.
fn push_captures(values: Vec<Value>, work: &mut Vec<vec::IntoIter<Root>>) {
    let mut roots = Vec::new();
    for value in values {
        drop_value(value, &mut roots);
    }
    if !roots.is_empty() {
        work.push(roots.into_iter());
    }
}

/// Drops `stage` but for the nodes and functions in it, which go on `work` as
/// one entry if there are any.
fn push_roots(stage: Stage, work: &mut Vec<vec::IntoIter<Root>>) {
    let mut roots = Vec::new();
    match stage {
        Stage::Range { .. } | Stage::Count { .. } => {}
        Stage::Repeat(value) | Stage::List { source: value, .. } => drop_value(value, &mut roots),
        Stage::Zip {
            left,
            right,
            pending,
        } => {
            roots.push(Root::Stages(left));
            roots.push(Root::Stages(right));
            if let Some(value) = pending {
                drop_value(value, &mut roots);
            }
        }
        Stage::Map { source, function } | Stage::Filter { source, function } => {
            roots.push(Root::Stages(source));
            drop_value(function, &mut roots);
        }
        Stage::Enumeration { sources, .. } => {
            for source in sources {
                drop_value(source, &mut roots);
            }
        }
    }
    if !roots.is_empty() {
        work.push(roots.into_iter());
    }
}

/// Drops `value`. When this is its last reference, `roots` first gets one of
/// its own to every iterator and function in the value, which therefore stays.
fn drop_value(value: Value, roots: &mut Vec<Root>) {
    if Rc::strong_count(&value.0) > 1 {
        return;
    }
    if let Some(root) = root_of(&value) {
        roots.push(root);
    } else if let Some(list) = value.as_list() {
        keep_roots(&list.0, roots);
    } else if let Some(tuple) = value.as_tuple() {
        keep_roots(&tuple.0, roots);
    } else if let Some(record) = value.as_record() {
        keep_roots(&record.values, roots);
    } else if let Some(map) = value.as_map() {
        keep_roots(&map.values, roots);
    }
}

/// A reference to what an iterator or a function holds.
fn root_of(value: &Value) -> Option<Root> {
    if let Some(iterator) = value.as_iterator() {
        return Some(Root::Stages(Rc::clone(&iterator.root)));
    }
    let function = value.as_user_function()?;
    Some(Root::Function(Rc::clone(&function.closure)))
}

/// Puts a reference to every iterator and function among the elements `items`,
/// at any depth, on `roots`.
fn keep_roots(items: &[Tree<Value>], roots: &mut Vec<Root>) {
    let mut open = vec![(items, 0)];
    while let Some((items, next)) = open.pop() {
        #[cfg(test)]
        record_work_peak(open.len() + 1);
        if next < items.len() {
            open.push((items, next + 1));
            match &items[next] {
                Tree::Atom(value) => roots.extend(root_of(value)),
                Tree::Text(_) => {}
                Tree::List(children)
                | Tree::Tuple(children)
                | Tree::Record(_, children)
                | Tree::Map(_, children) => open.push((children, 0)),
            }
        }
    }
}

#[cfg(test)]
thread_local! {
    static WORK_PEAK: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
}

#[cfg(test)]
pub(super) fn record_work_peak(pending: usize) {
    WORK_PEAK.with(|peak| {
        if let Some(previous) = peak.get() {
            peak.set(Some(previous.max(pending)));
        }
    });
}

/// The result of `run` and the largest number of entries that a worklist of
/// this module held during it.
#[cfg(test)]
pub(super) fn with_work_peak<T>(run: impl FnOnce() -> T) -> (T, usize) {
    WORK_PEAK.with(|peak| {
        assert!(peak.replace(Some(0)).is_none());
        let value = run();
        (value, peak.replace(None).unwrap_or(0))
    })
}
