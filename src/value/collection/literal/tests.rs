//! Unit tests of the building of literals from syntax trees that are made here
//! without a reading: one under limits that the reading would exceed first, and
//! trees that break what the parser ensures. The comparisons of the keys are
//! counted here too. Everything that an input shows is tested in
//! `tests/literals.rs`.

use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use super::*;
use crate::context::{CancelFlag, CancelProbe, MonotonicClock};
use crate::number::Integer;
use crate::syntax::tree::{SyntaxNode, SyntaxShape};
use crate::{ErrorKind, LimitId, Limits};

/// The source of the trees below, whose text the building does not read.
const SOURCE: &str = "[true, \"ab\"]";

fn context(limits: Limits) -> Context {
    Context::new(limits, CancelFlag::new())
}

fn node(literal: SyntaxLiteral, start: usize, end: usize) -> SyntaxNode {
    SyntaxNode {
        shape: SyntaxShape::Literal(literal),
        range: SyntaxRange::new(start, end),
    }
}

/// The tree of a truth value, a string and `root`, which holds them.
fn tree(root: SyntaxLiteral) -> SyntaxTree {
    let nodes = vec![
        node(SyntaxLiteral::Truth(true), 1, 5),
        node(SyntaxLiteral::Text(String::from("ab")), 7, 11),
        node(root, 0, 12),
    ];
    SyntaxTree { nodes }
}

fn entry(key: MapKey, value: usize) -> SyntaxEntry {
    SyntaxEntry {
        key,
        key_range: SyntaxRange::new(1, 2),
        value,
        range: SyntaxRange::new(1, 5),
    }
}

fn text(key: &str) -> MapKey {
    MapKey::Text(String::from(key))
}

fn place(error: &Error) -> (usize, usize) {
    let span = error.span().unwrap();
    (span.start(), span.end())
}

// This tree has as many syntax nodes as its value has nodes, so from an input
// the reading would exceed these limits of the nodes first. An input reaches
// the check when it holds a quotient, whose value can have more nodes than its
// syntax: `tests/literals.rs` has `[x/y]`. Here the limits stop at each part.
#[test]
fn the_nodes_of_the_value_are_checked_before_its_bytes() {
    let build = |nodes, bytes| {
        let limits = Limits::new()
            .with_max_nodes(nodes)
            .with_max_storage_bytes(bytes);
        let list = tree(SyntaxLiteral::List(vec![0, 1]));
        Value::from_literal(SOURCE, list, &mut context(limits))
    };
    // (1, 8) for the list, (1, 1) for the truth value, (1, 10) for the string.
    let value = build(3, 19).unwrap();
    assert_eq!(value.storage(), Storage::new(3, 19));
    for (nodes, bytes, field, span) in [
        (3, 18, LimitField::StorageBytes, (7, 11)),
        (2, 19, LimitField::Nodes, (7, 11)),
        (2, 18, LimitField::Nodes, (7, 11)),
        (1, 8, LimitField::Nodes, (1, 5)),
        (0, 0, LimitField::Nodes, (0, 12)),
    ] {
        let error = build(nodes, bytes).unwrap_err();
        assert_eq!(error.exceeded().unwrap().id(), &LimitId::Field(field));
        assert_eq!(place(&error), span, "{nodes} and {bytes}");
    }
}

#[test]
fn a_tree_that_the_parser_does_not_make_is_an_internal_fault() {
    let empty = SyntaxTree { nodes: Vec::new() };
    for (tree, span) in [
        (empty, (0, 12)),
        // A node that is held twice, itself, or outside the tree.
        (tree(SyntaxLiteral::List(vec![0, 0])), (0, 12)),
        (tree(SyntaxLiteral::Tuple(vec![2])), (0, 12)),
        (tree(SyntaxLiteral::List(vec![3])), (0, 12)),
        // Repeated keys, and keys of a record that are no names.
        (
            tree(SyntaxLiteral::Map(vec![
                entry(MapKey::Bool(true), 0),
                entry(MapKey::Bool(true), 1),
            ])),
            (0, 12),
        ),
        (
            tree(SyntaxLiteral::Record(vec![
                entry(text("a"), 0),
                entry(text("a"), 1),
            ])),
            (0, 12),
        ),
        (
            tree(SyntaxLiteral::Record(vec![entry(text("a b"), 0)])),
            (0, 12),
        ),
        (
            tree(SyntaxLiteral::Record(vec![entry(MapKey::Bool(true), 0)])),
            (0, 12),
        ),
    ] {
        let error = Value::from_literal(SOURCE, tree, &mut context(Limits::new())).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Internal));
        assert_eq!(place(&error), span);
    }
}

/// A probe that counts its readings, one for every charge.
#[derive(Clone)]
struct Readings(Arc<AtomicU64>);

impl CancelProbe for Readings {
    fn is_cancelled(&mut self) -> bool {
        self.0.fetch_add(1, Ordering::Relaxed);
        false
    }

    fn fork(&self) -> Box<dyn CancelProbe> {
        Box::new(self.clone())
    }
}

/// The comparisons of putting entries with the integer keys `count - 1` down to
/// 0 in order and of checking that no key is repeated: the charges are one for
/// each comparison, one for each position in each pass of the sort, and one for
/// moving the entries.
fn comparisons_of_reversed(count: usize) -> u64 {
    let entries: Vec<(MapKey, Tree<Value>)> = (0..count)
        .rev()
        .map(|key| {
            let key = MapKey::Integer(Integer::from(key as u64));
            (key, Tree::Text(String::new()))
        })
        .collect();
    let readings = Arc::new(AtomicU64::new(0));
    let probe = Readings(Arc::clone(&readings));
    let limits = Limits::new().with_max_work(u64::MAX);
    let clock = Box::new(MonotonicClock::new());
    let mut context = Context::with_observers(limits, clock, Box::new(probe));
    let whole = SyntaxRange::new(0, 0);
    let (keys, values) = in_key_order(entries, whole, &mut context).unwrap();
    assert!(keys.windows(2).all(|pair| pair[0] < pair[1]));
    assert_eq!((keys.len(), values.len()), (count, count));
    let passes = u64::from(count.next_power_of_two().trailing_zeros());
    readings.load(Ordering::Relaxed) - count as u64 * passes - 1
}

#[test]
fn doubling_the_keys_of_a_literal_multiplies_the_comparisons_by_at_most_two_and_a_half() {
    let small = comparisons_of_reversed(1_000);
    let large = comparisons_of_reversed(2_000);
    assert_eq!((small, large), (5_931, 12_863));
    assert!(2 * large <= 5 * small, "{small} and {large}");
}
