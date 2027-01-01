//! Tests of the collection core: the trees and their traversals, the strings,
//! the cost formulas, the sort and the order of the keys, the collection
//! values, their accessors, their operations and their display.

use std::cell::Cell;
use std::cmp::Ordering;
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{self, AtomicU64};

use super::key::Key;
use super::text::{char_count, char_offset, concat_text, text_slice};
use super::tree::{
    Atom, CostSum, SliceBounds, Tree, add_cost, check_items, clone_items, concat_items, container,
    copy_items, copy_range, cost_items, cost_range, eq_items, equal_items, find_key,
    has_repeated_key, slice_bounds, sorted_order, stored_equal_items,
};
use super::{
    Collection, IteratorValue, List, Map, MapKey, Record, Text, Tuple, keyed_total, sequence_total,
};
use crate::coefficient::Rationals;
use crate::context::{CancelFlag, CancelProbe, Clock, Storage, StorageCost};
use crate::number::{Integer, Rational};
use crate::polynomial::PolynomialRing;
use crate::term::Term;
use crate::test_support::{Sequence, case};
use crate::value::{Binary64Value, ErasedPolynomial, KIND_LIST, KindDescriptor, Value};
use crate::{
    Context, Error, ErrorKind, FaultKind, LimitAmount, LimitField, LimitScope, Limits, Result,
    Truth, parse,
};

/// The atoms of these tests. Numbers are decided classes, symbols are not,
/// a broken atom fails its cost and its check, and a huge atom has a cost
/// that overflows every sum.
#[derive(Clone, Debug, Eq, PartialEq)]
enum Item {
    Number(u64),
    Symbol(char),
    Broken,
    Huge,
}

impl Atom for Item {
    fn cost(&self, context: &mut Context) -> Result<Storage> {
        context.charge(1)?;
        match self {
            Item::Number(n) => Ok(Storage::new(1, 1 + *n)),
            Item::Symbol(_) => Ok(Storage::new(1, 2)),
            Item::Broken => Err(broken()),
            Item::Huge => Ok(Storage::new(1, u64::MAX)),
        }
    }

    fn check(&self, context: &mut Context) -> Result<()> {
        context.charge(1)?;
        match self {
            Item::Broken => Err(broken()),
            Item::Number(_) | Item::Symbol(_) | Item::Huge => Ok(()),
        }
    }

    fn same(&self, other: &Self, context: &mut Context) -> Result<Truth> {
        context.charge(1)?;
        Ok(if self == other {
            Truth::True
        } else if matches!((self, other), (Item::Number(_), Item::Number(_))) {
            Truth::False
        } else {
            Truth::Unknown
        })
    }

    fn same_stored(&self, other: &Self, context: &mut Context) -> Result<bool> {
        context.charge(1)?;
        Ok(self == other)
    }

    fn duplicate(&self) -> Self {
        self.clone()
    }
}

/// The error of a result whose value has no debug form.
fn failure<T>(result: Result<T>) -> Error {
    match result {
        Ok(_) => panic!("expected an error"),
        Err(error) => error,
    }
}

fn broken() -> Error {
    Error::new(FaultKind::Unsupported, None, "broken atom")
}

/// The field of `Limits` that `error` names.
fn limit_of(error: &Error) -> LimitField {
    match error.exceeded().expect("a limit error").id() {
        crate::LimitId::Field(field) => *field,
        other => panic!("{other:?}"),
    }
}

/// An independent model of stored forms, walked by native recursion: test
/// values are shallow.
#[derive(Clone, Debug, Eq, PartialEq)]
enum Model {
    Atom(Item),
    Text(String),
    List(Vec<Model>),
    Tuple(Vec<Model>),
}

fn build(model: &Model) -> Tree<Item> {
    match model {
        Model::Atom(item) => Tree::Atom(item.clone()),
        Model::Text(text) => Tree::Text(text.clone()),
        Model::List(items) => Tree::List(items.iter().map(build).collect()),
        Model::Tuple(items) => Tree::Tuple(items.iter().map(build).collect()),
    }
}

/// The model of a tree, read back by native recursion.
fn read(tree: &Tree<Item>) -> Model {
    match tree {
        Tree::Atom(item) => Model::Atom(item.clone()),
        Tree::Text(text) => Model::Text(text.clone()),
        Tree::List(items) => Model::List(items.iter().map(read).collect()),
        Tree::Tuple(items) => Model::Tuple(items.iter().map(read).collect()),
        Tree::Record(_, _) | Tree::Map(_, _) => {
            panic!("keyed values use their own reference cases")
        }
    }
}

fn read_all(trees: &[Tree<Item>]) -> Vec<Model> {
    trees.iter().map(read).collect()
}

fn item_cost(item: &Item) -> Storage {
    match item {
        Item::Number(n) => Storage::new(1, 1 + *n),
        Item::Symbol(_) => Storage::new(1, 2),
        Item::Broken | Item::Huge => panic!("not generated"),
    }
}

/// The cost formula: one node and eight bytes for a container, one node and
/// eight bytes plus its length for a string, and the cost of each atom.
fn model_cost(model: &Model) -> Storage {
    match model {
        Model::Atom(item) => item_cost(item),
        Model::Text(text) => Storage::new(1, 8 + text.len() as u64),
        Model::List(items) | Model::Tuple(items) => {
            items.iter().fold(Storage::new(1, 8), |sum, item| {
                let part = model_cost(item);
                Storage::new(sum.nodes + part.nodes, sum.bytes + part.bytes)
            })
        }
    }
}

/// The steps of a walk over `items`: one for each element and one that
/// finishes, for the slice and for every container below it.
fn steps(items: &[Model]) -> u64 {
    let nested: u64 = items
        .iter()
        .map(|item| match item {
            Model::List(children) | Model::Tuple(children) => steps(children),
            Model::Atom(_) | Model::Text(_) => 0,
        })
        .sum();
    items.len() as u64 + 1 + nested
}

fn atoms(items: &[Model]) -> u64 {
    items
        .iter()
        .map(|item| match item {
            Model::Atom(_) => 1,
            Model::List(children) | Model::Tuple(children) => atoms(children),
            Model::Text(_) => 0,
        })
        .sum()
}

/// Three-valued equality by recursion: different kinds and different strings
/// are false, and elements combine with false first, then unknown.
fn model_equal(a: &Model, b: &Model) -> Truth {
    match (a, b) {
        (Model::Atom(p), Model::Atom(q)) => {
            if p == q {
                Truth::True
            } else if matches!((p, q), (Item::Number(_), Item::Number(_))) {
                Truth::False
            } else {
                Truth::Unknown
            }
        }
        (Model::Text(s), Model::Text(t)) => {
            if s == t {
                Truth::True
            } else {
                Truth::False
            }
        }
        (Model::List(xs), Model::List(ys)) | (Model::Tuple(xs), Model::Tuple(ys)) => {
            models_equal(xs, ys)
        }
        _ => Truth::False,
    }
}

fn models_equal(xs: &[Model], ys: &[Model]) -> Truth {
    if xs.len() != ys.len() {
        return Truth::False;
    }
    let answers: Vec<Truth> = xs.iter().zip(ys).map(|(x, y)| model_equal(x, y)).collect();
    if answers.contains(&Truth::False) {
        Truth::False
    } else if answers.contains(&Truth::Unknown) {
        Truth::Unknown
    } else {
        Truth::True
    }
}

const TEXTS: [&str; 5] = ["", "a", "é", "€a", "😀\""];

fn generate(sequence: &mut Sequence, depth: u32) -> Model {
    let choice = if depth == 0 {
        sequence.next_in(0, 2)
    } else {
        sequence.next_in(0, 4)
    };
    match choice {
        0 => Model::Atom(Item::Number(sequence.next_in(0, 3) as u64)),
        1 => Model::Atom(Item::Symbol(*sequence.pick(&['x', 'y']))),
        2 => Model::Text((*sequence.pick(&TEXTS)).to_owned()),
        kind => {
            let length = sequence.next_in(0, 3);
            let items = (0..length).map(|_| generate(sequence, depth - 1)).collect();
            if kind == 3 {
                Model::List(items)
            } else {
                Model::Tuple(items)
            }
        }
    }
}

/// A variant of `model`: unchanged, with one element changed, with a kind
/// changed, shortened, or replaced by an independent value.
fn perturb(sequence: &mut Sequence, model: &Model) -> Model {
    match sequence.next_in(0, 4) {
        0 => model.clone(),
        1 => match model {
            Model::List(items) | Model::Tuple(items) if !items.is_empty() => {
                let mut items = items.clone();
                let at = sequence.index(items.len());
                items[at] = perturb(sequence, &items[at]);
                match model {
                    Model::List(_) => Model::List(items),
                    _ => Model::Tuple(items),
                }
            }
            _ => generate(sequence, 0),
        },
        2 => match model {
            Model::List(items) => Model::Tuple(items.clone()),
            Model::Tuple(items) => Model::List(items.clone()),
            other => other.clone(),
        },
        3 => match model {
            Model::List(items) if !items.is_empty() => Model::List(items[1..].to_vec()),
            Model::Tuple(items) if !items.is_empty() => Model::Tuple(items[1..].to_vec()),
            other => other.clone(),
        },
        _ => generate(sequence, 2),
    }
}

fn context(max_work: u64) -> Context {
    Context::new(Limits::new().with_max_work(max_work), CancelFlag::new())
}

fn number(n: u64) -> Model {
    Model::Atom(Item::Number(n))
}

fn text(s: &str) -> Model {
    Model::Text(s.to_owned())
}

/// The list holding the numbers 5 and 7 and the one-character string `a`.
fn witness() -> Model {
    Model::List(vec![number(5), number(7), text("a")])
}

mod copies {
    use super::*;

    #[test]
    fn copies_every_kind_and_charges_one_unit_per_step() {
        let mut sequence = Sequence::new(0xC011_0001);
        for _ in 0..200 {
            let model = generate(&mut sequence, 3);
            let items = [build(&model)];
            let mut context = context(1_000_000);
            let copy = copy_items(&items, &mut context).unwrap();
            assert_eq!(read_all(&copy), vec![model.clone()]);
            assert_eq!(context.work_used(), steps(std::slice::from_ref(&model)));
        }
    }

    #[test]
    fn every_budget_below_the_work_fails_with_nothing_built() {
        let model = Model::List(vec![
            witness(),
            Model::Tuple(vec![text("é"), Model::List(vec![])]),
        ]);
        let items = [build(&model)];
        let work = steps(std::slice::from_ref(&model));
        for budget in 0..work {
            let mut context = context(budget);
            let error = failure(copy_items(&items, &mut context));
            assert_eq!(error.kind(), ErrorKind::ResourceLimit);
            assert_eq!(context.work_used(), budget);
        }
        let mut context = context(work);
        assert_eq!(
            read_all(&copy_items(&items, &mut context).unwrap()),
            vec![model]
        );
        assert_eq!(context.work_used(), work);
    }

    #[test]
    fn a_cancelled_context_fails_at_the_first_charge() {
        let items = [build(&witness())];
        let token = CancelFlag::new();
        token.cancel();
        let mut context = Context::new(Limits::new(), token);
        let error = failure(copy_items(&items, &mut context));
        assert_eq!(error.kind(), ErrorKind::Cancelled);
        assert_eq!(context.work_used(), 0);
    }

    #[test]
    fn ranges_copy_and_cost_the_elements_they_cover() {
        let mut sequence = Sequence::new(0xC011_0002);
        for _ in 0..40 {
            let length = sequence.next_in(0, 5) as usize;
            let models: Vec<Model> = (0..length).map(|_| generate(&mut sequence, 2)).collect();
            let items: Vec<Tree<Item>> = models.iter().map(build).collect();
            for lo in 0..=length {
                for hi in lo..=length {
                    case(format!("{models:?} [{lo}, {hi})"), || {
                        let mut context = context(1_000_000);
                        let copy = copy_range(&items, lo, hi, &mut context).unwrap();
                        assert_eq!(read_all(&copy), models[lo..hi].to_vec());
                        let expected = models[lo..hi].iter().fold(Storage::ZERO, |sum, item| {
                            add_cost(sum, model_cost(item)).unwrap()
                        });
                        let cost = cost_range(&items, lo, hi, &mut context).unwrap().unwrap();
                        assert_eq!(cost, expected);
                    });
                }
            }
        }
    }

    #[test]
    fn concatenation_copies_both_operands_in_order() {
        let mut sequence = Sequence::new(0xC011_0003);
        for _ in 0..100 {
            let left: Vec<Model> = (0..sequence.next_in(0, 3))
                .map(|_| generate(&mut sequence, 2))
                .collect();
            let right: Vec<Model> = (0..sequence.next_in(0, 3))
                .map(|_| generate(&mut sequence, 2))
                .collect();
            let (l, r): (Vec<_>, Vec<_>) = (
                left.iter().map(build).collect(),
                right.iter().map(build).collect(),
            );
            let mut context = context(1_000_000);
            let joined = concat_items(&l, &r, &mut context).unwrap();
            assert_eq!(joined.len(), left.len() + right.len());
            assert_eq!(read_all(&joined), [left.clone(), right.clone()].concat());
            // The cost of the concatenation is the sum of the operand costs
            // less one container overhead.
            let whole = model_cost(&Model::List([left.clone(), right.clone()].concat()));
            let parts = add_cost(
                model_cost(&Model::List(left)),
                model_cost(&Model::List(right)),
            )
            .unwrap();
            assert_eq!(whole, parts.saturating_sub(container()));
        }
    }

    #[test]
    fn clone_and_eq_agree_with_the_stored_forms() {
        let mut sequence = Sequence::new(0xC011_0004);
        for _ in 0..200 {
            let a = generate(&mut sequence, 3);
            let b = perturb(&mut sequence, &a);
            let (ta, tb) = (build(&a), build(&b));
            assert_eq!(read(&ta.clone()), a);
            assert_eq!(
                read_all(&clone_items(std::slice::from_ref(&ta))),
                vec![a.clone()]
            );
            assert_eq!(ta == tb, a == b, "{a:?} and {b:?}");
            assert_eq!(
                eq_items(std::slice::from_ref(&ta), std::slice::from_ref(&tb)),
                a == b
            );
        }
    }
}

mod equality {
    use super::*;

    #[test]
    fn agrees_with_a_recursive_reference() {
        let mut sequence = Sequence::new(0xC011_0005);
        let mut seen = [0usize; 3];
        for _ in 0..400 {
            let a = generate(&mut sequence, 3);
            let b = perturb(&mut sequence, &a);
            let mut context = context(1_000_000);
            let answer = equal_items(
                std::slice::from_ref(&build(&a)),
                std::slice::from_ref(&build(&b)),
                &mut context,
            )
            .unwrap();
            assert_eq!(answer, model_equal(&a, &b), "{a:?} and {b:?}");
            // The stored forms are compared in two values.
            let stored = stored_equal_items(&[build(&a)], &[build(&b)], &mut context).unwrap();
            assert_eq!(stored, a == b, "{a:?} and {b:?}");
            seen[answer as usize] += 1;
            // Equal stored forms are true, and false needs a difference.
            if a == b {
                assert_eq!(answer, Truth::True);
            }
        }
        assert!(seen.iter().all(|count| *count > 0), "{seen:?}");
    }

    #[test]
    fn values_of_different_kinds_are_false() {
        let values = [
            number(1),
            text("1"),
            Model::List(vec![number(1)]),
            Model::Tuple(vec![number(1)]),
        ];
        for (i, a) in values.iter().enumerate() {
            for (j, b) in values.iter().enumerate() {
                let mut context = context(1_000);
                let answer = equal_items(
                    std::slice::from_ref(&build(a)),
                    std::slice::from_ref(&build(b)),
                    &mut context,
                )
                .unwrap();
                assert_eq!(answer == Truth::False, i != j, "{a:?} and {b:?}");
            }
        }
    }

    #[test]
    fn false_takes_precedence_over_unknown() {
        let a = Model::List(vec![Model::Atom(Item::Symbol('x')), number(1)]);
        let b = Model::List(vec![Model::Atom(Item::Symbol('y')), number(2)]);
        let c = Model::List(vec![Model::Atom(Item::Symbol('y')), number(1)]);
        let mut context = context(1_000);
        let (ta, tb, tc) = (build(&a), build(&b), build(&c));
        assert_eq!(
            equal_items(
                std::slice::from_ref(&ta),
                std::slice::from_ref(&tb),
                &mut context
            )
            .unwrap(),
            Truth::False
        );
        assert_eq!(
            equal_items(
                std::slice::from_ref(&ta),
                std::slice::from_ref(&tc),
                &mut context
            )
            .unwrap(),
            Truth::Unknown
        );
    }

    #[test]
    fn strings_are_charged_by_the_shorter_length_before_comparing() {
        // One unit for the step of the pair, the shorter length plus one for
        // the bytes, and, for equal strings, one unit for the step that
        // finishes the slice.
        for (a, b, answer, work) in [
            ("abc", "abd", Truth::False, 1 + 4),
            ("abc", "abc", Truth::True, 1 + 4 + 1),
            ("ab", "abc", Truth::False, 1 + 3),
            ("", "", Truth::True, 1 + 1 + 1),
        ] {
            let mut context = context(1_000);
            let result = equal_items(
                &[Tree::<Item>::Text(a.to_owned())],
                &[Tree::Text(b.to_owned())],
                &mut context,
            )
            .unwrap();
            assert_eq!((result, context.work_used()), (answer, work), "{a} and {b}");
        }
    }

    #[test]
    fn slices_of_different_lengths_are_false_without_a_charge() {
        let mut context = context(0);
        let answer = equal_items(&[build(&number(1))], &[], &mut context).unwrap();
        assert_eq!(answer, Truth::False);
    }
}

mod costs {
    use super::*;

    #[test]
    fn agree_with_the_cost_formula() {
        let mut sequence = Sequence::new(0xC011_0006);
        for _ in 0..200 {
            let model = generate(&mut sequence, 3);
            let items = [build(&model)];
            let mut context = context(1_000_000);
            let cost = cost_items(&items, &mut context).unwrap().unwrap();
            let expected = model_cost(&model);
            assert_eq!(cost, expected);
            // Every element costs at least one node, so a container has at
            // most as many elements as nodes.
            if let Model::List(children) | Model::Tuple(children) = &model {
                assert!((children.len() as u64) < cost.nodes);
            }
            let models = std::slice::from_ref(&model);
            assert_eq!(context.work_used(), steps(models) + atoms(models));
        }
    }

    #[test]
    fn of_the_witness_list() {
        // With these atoms the number n costs one node and n + 1 bytes.
        let items = [build(&witness())];
        let mut context = context(1_000);
        let cost = cost_items(&items, &mut context).unwrap().unwrap();
        assert_eq!(cost, Storage::new(4, 8 + 6 + 8 + 9));
    }

    #[test]
    fn are_monotone_under_nesting() {
        let mut sequence = Sequence::new(0xC011_0007);
        for _ in 0..100 {
            let model = generate(&mut sequence, 2);
            let inner = cost_items(&[build(&model)], &mut context(1_000_000))
                .unwrap()
                .unwrap();
            let outer = cost_items(
                &[build(&Model::Tuple(vec![model]))],
                &mut context(1_000_000),
            )
            .unwrap()
            .unwrap();
            assert!(inner.nodes < outer.nodes && inner.bytes < outer.bytes);
        }
    }

    #[test]
    fn name_the_component_that_overflows() {
        let huge = Model::Atom(Item::Huge);
        for model in [
            Model::List(vec![huge.clone()]),
            Model::List(vec![number(1), huge.clone()]),
            Model::Tuple(vec![Model::List(vec![huge.clone(), huge])]),
        ] {
            let mut context = context(1_000);
            assert_eq!(
                cost_items(&[build(&model)], &mut context).unwrap(),
                Err(LimitField::StorageBytes),
                "{model:?}"
            );
        }
        let items = [Tree::Atom(Item::Huge), Tree::Atom(Item::Huge)];
        assert_eq!(
            cost_range(&items, 0, 2, &mut context(1_000)).unwrap(),
            Err(LimitField::StorageBytes)
        );
        for (nodes, bytes, field) in [
            (u64::MAX, 0, LimitField::Nodes),
            (0, u64::MAX, LimitField::StorageBytes),
            (u64::MAX, u64::MAX, LimitField::Nodes),
        ] {
            assert_eq!(
                add_cost(Storage::new(nodes, bytes), container()),
                Err(field)
            );
        }
    }

    #[test]
    fn errors_of_atoms_end_the_walk() {
        let items = [build(&Model::List(vec![
            number(1),
            Model::Tuple(vec![Model::Atom(Item::Broken)]),
        ]))];
        let error = cost_items(&items, &mut context(1_000)).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Unsupported));
        let error = check_items(&items, &mut context(1_000)).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Unsupported));
    }

    #[test]
    fn revalidation_checks_every_atom_once() {
        let mut sequence = Sequence::new(0xC011_0008);
        for _ in 0..100 {
            let model = generate(&mut sequence, 3);
            let mut context = context(1_000_000);
            check_items(&[build(&model)], &mut context).unwrap();
            let models = std::slice::from_ref(&model);
            assert_eq!(context.work_used(), steps(models) + atoms(models));
        }
    }
}

mod budgets {
    use super::*;

    fn limits(nodes: u64, bytes: u64) -> Limits {
        Limits::new()
            .with_max_nodes(nodes)
            .with_max_storage_bytes(bytes)
    }

    /// The strings `aé` and `b`, whose list costs three nodes and 28 bytes.
    fn strings() -> [Value; 2] {
        [values::string("aé"), values::string("b")]
    }

    /// The field that stops the list of [`strings`] under `context`.
    fn stopped(context: &mut Context) -> LimitField {
        limit_of(&List::from_values(&strings(), context).unwrap_err())
    }

    #[test]
    fn the_value_budget_is_max_nodes_and_max_storage_bytes() {
        let mut exact = Context::new(limits(3, 28), CancelFlag::new());
        let list = List::from_values(&strings(), &mut exact).unwrap();
        assert_eq!(list.len(), 2);
        for (nodes, bytes, field) in [
            (2, 28, LimitField::Nodes),
            (3, 27, LimitField::StorageBytes),
        ] {
            let mut context = Context::new(limits(nodes, bytes), CancelFlag::new());
            assert_eq!(stopped(&mut context), field);
        }
        // One addition that exceeds both limits reports the nodes.
        let mut both = Context::new(limits(1, 8), CancelFlag::new());
        assert_eq!(stopped(&mut both), LimitField::Nodes);
    }

    /// The construction adds its parts one by one and reports the first
    /// addition that exceeds a limit; the revalidation of the finished value
    /// checks the whole cost, nodes first. Both refuse the same values.
    #[test]
    fn construction_reports_the_first_addition_that_exceeds_a_limit() {
        let bit = || values::truth(Truth::True);
        // The list costs (4, 21); the string alone takes it to (2, 19).
        let items = [values::string("aaa"), bit(), bit()];
        let whole = values::list(&items);
        assert_eq!(whole.storage(), Storage::new(4, 21));
        let narrow = || Context::new(limits(2, 10), CancelFlag::new());
        let error = List::from_values(&items, &mut narrow()).unwrap_err();
        assert_eq!(limit_of(&error), LimitField::StorageBytes);
        let error = whole.clone_checked(&mut narrow()).unwrap_err();
        assert_eq!(limit_of(&error), LimitField::Nodes);
        let list = whole.as_list().unwrap().clone();
        let error = Value::from_list(list, &mut narrow()).unwrap_err();
        assert_eq!(limit_of(&error), LimitField::Nodes);

        // The key of an entry is added before its value.
        let entry = [(MapKey::Bool(true), bit())];
        let whole = values::map(&entry);
        assert_eq!(whole.storage(), Storage::new(2, 10));
        let narrow = || Context::new(limits(1, 8), CancelFlag::new());
        let error = Map::from_entries(&entry, &mut narrow()).unwrap_err();
        assert_eq!(limit_of(&error), LimitField::StorageBytes);
        let error = whole.clone_checked(&mut narrow()).unwrap_err();
        assert_eq!(limit_of(&error), LimitField::Nodes);
    }

    #[test]
    fn what_the_context_retains_counts() {
        let mut context = Context::new(limits(10, 100), CancelFlag::new());
        let held = context.reserve(Storage::new(7, 72)).unwrap();
        let list = List::from_values(&strings(), &mut context).unwrap();
        Value::from_list(list, &mut context).unwrap();
        for (more, field) in [
            (Storage::new(1, 0), LimitField::Nodes),
            (Storage::new(0, 1), LimitField::StorageBytes),
        ] {
            let extra = context.reserve(more).unwrap();
            let before = context.work_used();
            let error = List::from_values(&strings(), &mut context).unwrap_err();
            assert_eq!(limit_of(&error), field);
            assert_eq!(error.exceeded().unwrap().scope(), Some(LimitScope::Value));
            // The check comes before the charge of the copy.
            assert!(context.work_used() - before <= 2);
            context.release(extra);
        }
        context.release(held);
        assert_eq!(context.retained(), Storage::ZERO);
    }

    #[test]
    fn slice_bounds_report_the_end_before_the_start() {
        for length in 0..4 {
            for lo in 0..6 {
                for hi in 0..6 {
                    let expected = if hi > length {
                        SliceBounds::EndBeyond
                    } else if lo > hi {
                        SliceBounds::StartAfterEnd
                    } else {
                        SliceBounds::Within
                    };
                    assert_eq!(slice_bounds(length, lo, hi), expected, "{length} {lo} {hi}");
                }
            }
        }
    }
}

mod strings {
    use super::*;

    const CHARACTERS: [char; 8] = ['a', '"', '\n', 'é', 'ß', '€', '中', '😀'];

    fn generated(sequence: &mut Sequence) -> String {
        (0..sequence.next_in(0, 6))
            .map(|_| *sequence.pick(&CHARACTERS))
            .collect()
    }

    #[test]
    fn count_characters_and_charge_every_byte() {
        let mut first = context(1_000);
        assert_eq!(char_count("aé", &mut first).unwrap(), 2);
        assert_eq!(first.work_used(), 3);
        let mut sequence = Sequence::new(0xC011_0009);
        for _ in 0..200 {
            let text = generated(&mut sequence);
            let mut context = context(1_000);
            assert_eq!(
                char_count(&text, &mut context).unwrap(),
                text.chars().count()
            );
            assert_eq!(context.work_used(), text.len() as u64);
        }
    }

    #[test]
    fn find_the_offsets_of_characters() {
        let text = "aé€😀";
        let offsets: Vec<usize> = (0..6)
            .map(|k| char_offset(text, k, &mut context(1_000)).unwrap())
            .collect();
        assert_eq!(offsets, [0, 1, 3, 6, 10, 10]);
        let mut sequence = Sequence::new(0xC011_000A);
        for _ in 0..200 {
            let text = generated(&mut sequence);
            for k in 0..=text.chars().count() + 1 {
                let mut context = context(1_000);
                let found = text.char_indices().nth(k).map(|(at, _)| at);
                let offset = char_offset(&text, k, &mut context).unwrap();
                assert_eq!(offset, found.unwrap_or(text.len()), "{text:?} {k}");
                // The scan charges every byte up to and including the first
                // byte of the character it finds.
                let scanned = found.map_or(text.len(), |at| at + 1);
                assert_eq!(context.work_used(), scanned as u64);
            }
        }
    }

    #[test]
    fn slice_by_character_positions() {
        assert_eq!(
            text_slice("aé€😀", 1, 3, &mut context(1_000)).unwrap(),
            "é€"
        );
        let mut sequence = Sequence::new(0xC011_000B);
        for _ in 0..100 {
            let text = generated(&mut sequence);
            let length = text.chars().count();
            for lo in 0..=length {
                for hi in lo..=length {
                    let slice = text_slice(&text, lo, hi, &mut context(1_000)).unwrap();
                    let expected: String = text.chars().skip(lo).take(hi - lo).collect();
                    assert_eq!(slice, expected, "{text:?} [{lo}, {hi})");
                }
            }
        }
    }

    #[test]
    fn concatenate_with_a_charge_per_byte() {
        let mut context = context(1_000);
        assert_eq!(concat_text("aé", "€", &mut context).unwrap(), "aé€");
        assert_eq!(context.work_used(), 6);
        let error = concat_text("aé", "€", &mut self::context(5)).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::ResourceLimit);
    }

    #[test]
    fn scans_stop_at_the_first_failed_charge() {
        let text = "aé€😀";
        for budget in 0..text.len() as u64 {
            let mut context = context(budget);
            let error = char_count(text, &mut context).unwrap_err();
            assert_eq!(error.kind(), ErrorKind::ResourceLimit);
            assert_eq!(context.work_used(), budget);
        }
    }
}

/// A stack far below the default, on which a walk that recursed over the
/// nesting would overflow.
const STACK: usize = 64 * 1024;

fn on_small_stack(run: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(run)
        .unwrap()
        .join()
        .unwrap();
}

mod nesting {
    use super::*;

    const DEPTH: usize = 100_000;

    /// A list nested `depth` deep around a tuple of a number and a string,
    /// built directly.
    fn deep(depth: usize) -> Tree<Item> {
        let mut tree = Tree::Tuple(vec![
            Tree::Atom(Item::Number(1)),
            Tree::Text("é".to_owned()),
        ]);
        for _ in 0..depth {
            tree = Tree::List(vec![tree]);
        }
        tree
    }

    #[test]
    fn deep_values_are_walked_without_native_recursion() {
        on_small_stack(|| {
            let mut context = context(u64::MAX);
            let items = [deep(DEPTH)];
            let copy = copy_items(&items, &mut context).unwrap();
            assert!(eq_items(&items, &copy));
            assert!(items[0] == copy[0].clone());
            assert_eq!(
                equal_items(&items, &copy, &mut context).unwrap(),
                Truth::True
            );
            assert!(stored_equal_items(&items, &copy, &mut context).unwrap());
            let cost = cost_items(&items, &mut context).unwrap().unwrap();
            let depth = DEPTH as u64;
            assert_eq!(cost, Storage::new(depth + 3, 8 * (depth + 1) + 2 + 10));
            check_items(&items, &mut context).unwrap();
            let range = cost_range(&items, 0, 1, &mut context).unwrap().unwrap();
            assert_eq!(range, cost);
            let copy = copy_range(&items, 0, 1, &mut context).unwrap();
            let joined = concat_items(&items, &copy, &mut context).unwrap();
            assert_eq!(joined.len(), 2);
            drop(joined);
            drop(copy);
            drop(items);
        });
    }

    #[test]
    fn failures_discard_partial_copies_without_native_recursion() {
        on_small_stack(|| {
            let items = [deep(DEPTH)];
            // The copy fails when it has finished the innermost containers
            // and holds them in its frames.
            let error = failure(copy_items(&items, &mut context(DEPTH as u64 + 10)));
            assert_eq!(error.kind(), ErrorKind::ResourceLimit);
            let error = failure(copy_range(&items, 0, 1, &mut context(DEPTH as u64 + 10)));
            assert_eq!(error.kind(), ErrorKind::ResourceLimit);
        });
    }
}

/// The keyed containers of the trees, which the generated models leave out.
mod keyed_trees {
    use super::*;

    /// A record of the number 1 and a map of two keys, whose values are a
    /// string and a symbol.
    fn sample(text: &str, symbol: char) -> Tree<Item> {
        Tree::Record(
            vec!["a".to_owned(), "b_c".to_owned()],
            vec![
                Tree::Atom(Item::Number(1)),
                Tree::Map(
                    vec![MapKey::Bool(true), MapKey::Integer(Integer::from(256_i64))],
                    vec![
                        Tree::Text(text.to_owned()),
                        Tree::Atom(Item::Symbol(symbol)),
                    ],
                ),
            ],
        )
    }

    /// The three-valued and the two-valued answer for two trees.
    fn compare(a: &Tree<Item>, b: &Tree<Item>) -> (Truth, bool) {
        let (a, b) = (std::slice::from_ref(a), std::slice::from_ref(b));
        let answer = equal_items(a, b, &mut context(1_000)).unwrap();
        let stored = stored_equal_items(a, b, &mut context(1_000)).unwrap();
        assert_eq!(stored, eq_items(a, b));
        (answer, stored)
    }

    #[test]
    fn are_copied_with_their_keys_and_charged_per_key() {
        let items = [sample("x", 'y')];
        // Two steps for the slice, three for the values of each container and
        // two for the keys of each.
        let mut copying = context(1_000);
        let copy = copy_items(&items, &mut copying).unwrap();
        assert!(copy[0] == items[0]);
        assert!(items[0].clone() == items[0]);
        assert_eq!(copying.work_used(), 12);
        // The atoms charge one unit each beside the steps.
        let mut costing = context(1_000);
        let cost = cost_items(&items, &mut costing).unwrap().unwrap();
        let record = 8 + 1 + 3;
        let map = 8 + 1 + 13;
        assert_eq!(cost, Storage::new(5, record + 2 + map + 9 + 2));
        assert_eq!(costing.work_used(), 12 + 2);
        // The check reads no key.
        let mut checking = context(1_000);
        check_items(&items, &mut checking).unwrap();
        assert_eq!(checking.work_used(), 8 + 2);
    }

    #[test]
    fn compare_their_keys_before_their_values() {
        let a = sample("x", 'y');
        assert_eq!(compare(&a, &a), (Truth::True, true));
        assert_eq!(compare(&a, &sample("x", 'z')), (Truth::Unknown, false));
        assert_eq!(compare(&a, &sample("z", 'y')), (Truth::False, false));
        let one = || vec![Tree::Atom(Item::Symbol('x'))];
        let record = |key: &str| Tree::Record(vec![key.to_owned()], one());
        let map = |key: MapKey| Tree::Map(vec![key], one());
        assert_eq!(compare(&record("a"), &record("b")), (Truth::False, false));
        let text = || MapKey::Text("a".to_owned());
        assert_eq!(
            compare(&map(text()), &map(MapKey::Bool(true))),
            (Truth::False, false)
        );
        // A record and a map with the same text key and value are different.
        assert_eq!(compare(&record("a"), &map(text())), (Truth::False, false));
        let empty = Tree::Record(vec![], vec![]);
        assert_eq!(compare(&record("a"), &empty), (Truth::False, false));
    }
}

/// The sort and the search of the keys, over keys that count comparisons.
mod keys {
    use super::*;

    struct Counted {
        value: u64,
        comparisons: Rc<Cell<u64>>,
    }

    impl Key for Counted {
        fn logical_bytes(&self) -> u64 {
            8
        }

        fn order(&self, other: &Self) -> Ordering {
            self.comparisons.set(self.comparisons.get() + 1);
            self.value.cmp(&other.value)
        }

        fn copy(&self) -> Self {
            Self {
                value: self.value,
                comparisons: Rc::clone(&self.comparisons),
            }
        }
    }

    /// Entries with the keys `values` and the counter of their comparisons.
    fn counted(values: &[u64]) -> (Vec<(Counted, ())>, Rc<Cell<u64>>) {
        let comparisons = Rc::new(Cell::new(0));
        let entries = values
            .iter()
            .map(|value| {
                let key = Counted {
                    value: *value,
                    comparisons: Rc::clone(&comparisons),
                };
                (key, ())
            })
            .collect();
        (entries, comparisons)
    }

    /// The comparisons of sorting the keys `n - 1` down to `0`.
    fn comparisons_of_reversed(n: u64) -> u64 {
        let reversed: Vec<u64> = (0..n).rev().collect();
        let (entries, comparisons) = counted(&reversed);
        let mut context = context(u64::MAX);
        let order = sorted_order(&entries, &mut context).unwrap();
        let ascending: Vec<usize> = (0..n as usize).rev().collect();
        assert_eq!(order, ascending);
        comparisons.get()
    }

    // The insertion sort that this sort replaces makes n (n - 1) / 2
    // comparisons on reversed keys, a ratio of about 4.
    #[test]
    fn doubling_the_keys_multiplies_the_comparisons_by_at_most_two_and_a_half() {
        let small = comparisons_of_reversed(1_024);
        let large = comparisons_of_reversed(2_048);
        assert!(2 * large <= 5 * small, "{small} and {large}");
        assert!(small <= 1_024 * 10, "{small}");
        assert!(large <= 2_048 * 11, "{large}");
    }

    #[test]
    fn the_sort_agrees_with_a_stable_reference() {
        let mut sequence = Sequence::new(0xC011_000C);
        for _ in 0..200 {
            let length = sequence.next_in(0, 20);
            let values: Vec<u64> = (0..length)
                .map(|_| sequence.next_in(0, 15) as u64)
                .collect();
            let (entries, _) = counted(&values);
            let mut expected: Vec<usize> = (0..values.len()).collect();
            expected.sort_by_key(|position| values[*position]);
            let mut context = context(1_000_000);
            let order = sorted_order(&entries, &mut context).unwrap();
            assert_eq!(order, expected, "{values:?}");
            let repeated = expected.windows(2).any(|w| values[w[0]] == values[w[1]]);
            assert_eq!(
                has_repeated_key(&entries, &order, &mut context).unwrap(),
                repeated,
                "{values:?}"
            );
        }
    }

    #[test]
    fn the_search_finds_every_key_in_logarithmic_comparisons() {
        for length in 0..40_u64 {
            let (entries, comparisons) = counted(&(0..length).map(|k| 2 * k).collect::<Vec<_>>());
            let keys: Vec<Counted> = entries.into_iter().map(|(key, ())| key).collect();
            let bound = u64::from(u64::BITS - length.leading_zeros());
            for value in 0..=2 * length {
                let (wanted, _) = counted(&[value]);
                comparisons.set(0);
                let mut context = context(1_000);
                let found = find_key(&keys, &wanted[0].0, &mut context).unwrap();
                let present = value % 2 == 0 && value < 2 * length;
                assert_eq!(found, present.then_some(value as usize / 2));
                assert!(comparisons.get() <= bound, "{value} in {length}");
                // Every comparison is charged eight bytes and one unit.
                assert_eq!(context.work_used(), 9 * comparisons.get());
            }
        }
    }

    #[test]
    fn map_keys_are_ordered_by_kind_and_then_by_value() {
        let integer = |n: i64| MapKey::Integer(Integer::from(n));
        let text = |s: &str| MapKey::Text(s.to_owned());
        // n * 2^64: such keys share their low 64 bits, and those of one sign
        // lie on the same side of every machine integer.
        let wide = |n: i64| {
            let mut context = context(1_000);
            let half = Integer::from(1_i64 << 32);
            let product = Integer::from(n).multiply(&half, &mut context).unwrap();
            MapKey::Integer(product.multiply(&half, &mut context).unwrap())
        };
        let ascending = [
            MapKey::Bool(false),
            MapKey::Bool(true),
            wide(-2),
            wide(-1),
            integer(i64::MIN),
            integer(-256),
            integer(-1),
            integer(0),
            integer(255),
            integer(256),
            integer(i64::MAX),
            wide(1),
            wide(2),
            text(""),
            text("1"),
            text("Z"),
            text("a"),
            text("e\u{301}"),
            text("\u{e9}"),
        ];
        for (i, a) in ascending.iter().enumerate() {
            for (j, b) in ascending.iter().enumerate() {
                assert_eq!(a.order(b), i.cmp(&j), "{a:?} and {b:?}");
            }
        }
    }

    #[test]
    fn an_unknown_truth_value_is_not_a_key() {
        assert_eq!(MapKey::from_truth(Truth::True).unwrap(), MapKey::Bool(true));
        assert_eq!(
            MapKey::from_truth(Truth::False).unwrap(),
            MapKey::Bool(false)
        );
        let error = MapKey::from_truth(Truth::Unknown).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Unsupported));
    }
}

/// The three laws of a total order, on generated map keys of all three kinds.
/// Every law is a predicate over an order, so that each test also shows that
/// it rejects the faulty order that it is meant to find.
mod key_order {
    use super::*;

    const GROUPS: usize = 256;

    type Order = fn(&MapKey, &MapKey) -> Ordering;

    /// A key from small pools, so that equal keys and keys of different kinds
    /// with the same digits are frequent. Half of the integers are multiples
    /// of `u64::MAX`, so that different integers of one sign beyond a machine
    /// word meet too.
    fn generate_key(sequence: &mut Sequence) -> MapKey {
        const DIGITS: [i64; 7] = [-2, -1, 0, 1, 2, 9, 10];
        match sequence.next_in(0, 2) {
            0 => MapKey::Bool(sequence.next_in(0, 1) == 1),
            1 => {
                let integer = Integer::from(*sequence.pick(&DIGITS));
                if sequence.next_in(0, 1) == 0 {
                    return MapKey::Integer(integer);
                }
                let wide = Integer::from(u64::MAX);
                MapKey::Integer(integer.multiply(&wide, &mut context(1_000)).unwrap())
            }
            _ => {
                if sequence.next_in(0, 1) == 0 {
                    return MapKey::Text(sequence.pick(&DIGITS).to_string());
                }
                let words = ["", "a", "ab", "b", "true", "e\u{301}", "\u{e9}", "中", "😀"];
                MapKey::Text((*sequence.pick(&words)).to_owned())
            }
        }
    }

    /// The first of 256 generated groups of `N` keys for which `law` fails.
    fn refuted<const N: usize>(seed: u64, law: impl Fn(&[MapKey; N]) -> bool) -> Option<usize> {
        let mut sequence = Sequence::new(seed);
        let mut kinds = [0_u32; 3];
        let mut failed = None;
        for group in 0..GROUPS {
            let keys: [MapKey; N] = std::array::from_fn(|_| generate_key(&mut sequence));
            for key in &keys {
                kinds[match key {
                    MapKey::Bool(_) => 0,
                    MapKey::Integer(_) => 1,
                    MapKey::Text(_) => 2,
                }] += 1;
            }
            if failed.is_none() && !law(&keys) {
                failed = Some(group);
            }
        }
        assert!(kinds.iter().all(|count| *count > 60), "{kinds:?}");
        failed
    }

    fn at_most(order: Order, a: &MapKey, b: &MapKey) -> bool {
        order(a, b) != Ordering::Greater
    }

    // Finds an order that never answers that two keys are equal, under which
    // a repeated key is stored twice and a stored key is not found.
    #[test]
    fn the_order_of_map_keys_is_reflexive() {
        let law = |order: Order| {
            move |[key]: &[MapKey; 1]| {
                order(key, &key.copy()) == Ordering::Equal && at_most(order, key, key)
            }
        };
        assert_eq!(refuted(0xC011_0010, law(MapKey::order)), None);
        let never_equal: Order = |a, b| a.cmp(b).then(Ordering::Less);
        assert!(refuted(0xC011_0010, law(never_equal)).is_some());
    }

    // Finds an order that decides two kinds in one direction only, and one
    // under which different keys are equal, such as texts by their length or
    // integers by their nearest machine integer: the stored order then depends
    // on the order of the input, or two different keys are refused as a
    // repeated one.
    #[test]
    fn the_order_of_map_keys_is_antisymmetric() {
        let law = |order: Order| {
            move |[a, b]: &[MapKey; 2]| {
                let equal = at_most(order, a, b) && at_most(order, b, a);
                order(a, b) == order(b, a).reverse() && equal == (a == b)
            }
        };
        assert_eq!(refuted(0xC011_0011, law(MapKey::order)), None);
        let one_sided: Order = |a, b| {
            let same = std::mem::discriminant(a) == std::mem::discriminant(b);
            if same { a.cmp(b) } else { Ordering::Less }
        };
        assert!(refuted(0xC011_0011, law(one_sided)).is_some());
        let by_length: Order = |a, b| match (a, b) {
            (MapKey::Text(s), MapKey::Text(t)) => s.len().cmp(&t.len()),
            _ => a.cmp(b),
        };
        assert!(refuted(0xC011_0011, law(by_length)).is_some());
        let saturating: Order = |a, b| match (a, b) {
            (MapKey::Integer(m), MapKey::Integer(n)) => {
                let (low, high) = (Integer::from(i64::MIN), Integer::from(i64::MAX));
                m.clamp(&low, &high).cmp(n.clamp(&low, &high))
            }
            _ => a.cmp(b),
        };
        assert!(refuted(0xC011_0011, law(saturating)).is_some());
    }

    // Finds an order that compares two keys of one kind by their values but
    // an integer and a text by their digits: 2 < 10 as integers and
    // 10 < "2" <= 2 as texts. The binary search then misses stored keys.
    #[test]
    fn the_order_of_map_keys_is_transitive() {
        let law = |order: Order| {
            move |keys: &[MapKey; 3]| {
                let at = |i: usize, j: usize| at_most(order, &keys[i], &keys[j]);
                [
                    [0, 1, 2],
                    [0, 2, 1],
                    [1, 0, 2],
                    [1, 2, 0],
                    [2, 0, 1],
                    [2, 1, 0],
                ]
                .iter()
                .all(|[a, b, c]| !(at(*a, *b) && at(*b, *c)) || at(*a, *c))
            }
        };
        assert_eq!(refuted(0xC011_0012, law(MapKey::order)), None);
        let by_digits: Order = |a, b| match (a, b) {
            (MapKey::Integer(n), MapKey::Text(t)) => n.to_string().cmp(t),
            (MapKey::Text(t), MapKey::Integer(n)) => t.cmp(&n.to_string()),
            _ => a.cmp(b),
        };
        assert!(refuted(0xC011_0012, law(by_digits)).is_some());
    }
}

/// Collection values over the atoms of the library.
mod values {
    use super::*;

    /// A context that no budget of these tests reaches.
    pub(super) fn wide() -> Context {
        Context::new(
            Limits::new()
                .with_max_nodes(1_000_000)
                .with_max_storage_bytes(10_000_000)
                .with_max_work(1_000_000_000),
            CancelFlag::new(),
        )
    }

    pub(super) fn truth(value: Truth) -> Value {
        Value::from_truth(value, &mut wide()).unwrap()
    }

    pub(super) fn number(n: i64) -> Value {
        let mut context = wide();
        let term = Term::number(Rational::from(n), &mut context).unwrap();
        Value::from_term(term, &mut context).unwrap()
    }

    pub(super) fn symbol(name: &str) -> Value {
        let mut context = wide();
        let term = Term::symbol(name, &mut context).unwrap();
        Value::from_term(term, &mut context).unwrap()
    }

    pub(super) fn string(text: &str) -> Value {
        let mut context = wide();
        let text = Text::new(text, &mut context).unwrap();
        Value::from_text(text, &mut context).unwrap()
    }

    pub(super) fn list(items: &[Value]) -> Value {
        let mut context = wide();
        let list = List::from_values(items, &mut context).unwrap();
        Value::from_list(list, &mut context).unwrap()
    }

    pub(super) fn tuple(items: &[Value]) -> Value {
        let mut context = wide();
        let tuple = Tuple::from_values(items, &mut context).unwrap();
        Value::from_tuple(tuple, &mut context).unwrap()
    }

    pub(super) fn record(entries: &[(&str, Value)]) -> Value {
        let mut context = wide();
        let entries: Vec<(String, Value)> = entries
            .iter()
            .map(|(name, value)| ((*name).to_owned(), value.clone()))
            .collect();
        let record = Record::from_entries(&entries, &mut context).unwrap();
        Value::from_record(record, &mut context).unwrap()
    }

    pub(super) fn map(entries: &[(MapKey, Value)]) -> Value {
        let mut context = wide();
        let map = Map::from_entries(entries, &mut context).unwrap();
        Value::from_map(map, &mut context).unwrap()
    }

    pub(super) fn display(value: &Value) -> String {
        value.display(&mut wide()).unwrap()
    }

    /// The list of 5, 7 and the one-character string `a`.
    pub(super) fn witness() -> Value {
        list(&[number(5), number(7), string("a")])
    }

    /// The cost of a value made under `limits` from the stored form of
    /// `value`, a list.
    fn cost_under(value: &Value, limits: Limits) -> Result<Storage> {
        let mut context = Context::new(limits.with_max_work(1_000_000), CancelFlag::new());
        let list = value.as_list().expect("a list").clone();
        Ok(Value::from_list(list, &mut context)?.storage())
    }

    /// The three-valued and the two-valued equality.
    fn compare(a: &Value, b: &Value) -> (Truth, bool) {
        (
            a.equal(b, &mut wide()).unwrap(),
            a.stored_eq(b, &mut wide()).unwrap(),
        )
    }

    #[test]
    fn the_witness_costs_four_nodes_and_thirty_one_bytes() {
        // One node and eight bytes for the list; a number costs one node and
        // the bit lengths of its numerator and denominator plus three bytes,
        // 3 + 1 + 3 for both 5 and 7; the string costs one node and eight
        // bytes plus its one byte.
        assert_eq!(witness().storage(), Storage::new(4, 31));
        let list = witness().as_list().unwrap().clone();
        assert_eq!(list.len(), 3);
        assert!(!list.is_empty());
        assert_eq!(string("aé").storage(), Storage::new(1, 11));
        assert_eq!(tuple(&[]).storage(), Storage::new(1, 8));
    }

    #[test]
    fn each_limit_of_the_value_budget_is_exact() {
        let value = witness();
        type With = fn(Limits, u64) -> Limits;
        let cases: [(With, u64, LimitField); 2] = [
            (Limits::with_max_nodes, 4, LimitField::Nodes),
            (Limits::with_max_storage_bytes, 31, LimitField::StorageBytes),
        ];
        for (with, exact, field) in cases {
            assert_eq!(
                cost_under(&value, with(Limits::new(), exact)).unwrap(),
                Storage::new(4, 31)
            );
            let error = cost_under(&value, with(Limits::new(), exact - 1)).unwrap_err();
            assert_eq!(error.kind(), ErrorKind::ResourceLimit);
            assert_eq!(limit_of(&error), field);
        }
    }

    #[test]
    fn stored_values_are_revalidated_under_the_receiving_limits() {
        // The list costs 9 nodes and the tuple around it 10.
        let atoms: [Value; 8] = std::array::from_fn(|_| truth(Truth::True));
        let value = tuple(&[list(&atoms)]);
        let items = &value.as_tuple().unwrap().0;
        let at = |nodes| Context::new(Limits::new().with_max_nodes(nodes), CancelFlag::new());
        check_items(items, &mut at(1)).unwrap();
        let error = check_items(items, &mut at(0)).unwrap_err();
        assert_eq!(limit_of(&error), LimitField::Nodes);
        assert_eq!(
            value.clone_checked(&mut at(10)).unwrap().storage(),
            value.storage()
        );
        let error = value.clone_checked(&mut at(9)).unwrap_err();
        assert_eq!(limit_of(&error), LimitField::Nodes);
        let error = List::from_values(&[value], &mut at(10)).unwrap_err();
        assert_eq!(limit_of(&error), LimitField::Nodes);
    }

    /// The polynomial `text` in `x` over the rationals.
    fn polynomial(text: &str) -> Value {
        let mut context = wide();
        let ring = PolynomialRing::new(Rationals, "x", &mut context).unwrap();
        let term = parse(text, &mut context).unwrap();
        let expanded = ring.expand(&term, &mut context).unwrap();
        let erased = ErasedPolynomial::from_rationals(ring, expanded, &mut context).unwrap();
        Value::from_polynomial(erased, &mut context).unwrap()
    }

    fn binary64(bits: u64) -> Value {
        let mut context = wide();
        let value = Binary64Value::from_bits(bits, &mut context).unwrap();
        Value::from_binary64(value, &mut context).unwrap()
    }

    #[test]
    fn atoms_answer_by_their_kinds() {
        let unknown = truth(Truth::Unknown);
        for (a, b, answer) in [
            (number(5), number(5), Truth::True),
            (number(5), number(7), Truth::False),
            (truth(Truth::True), truth(Truth::False), Truth::False),
            (truth(Truth::True), number(1), Truth::False),
            (truth(Truth::True), unknown.clone(), Truth::Unknown),
            (symbol("x"), symbol("x"), Truth::True),
            (symbol("x"), symbol("y"), Truth::Unknown),
            (symbol("x"), number(1), Truth::Unknown),
            (number(1), symbol("x"), Truth::Unknown),
            (number(5), polynomial("5"), Truth::False),
            (polynomial("x + 1"), polynomial("x + 1"), Truth::True),
            (polynomial("x + 1"), polynomial("x + 2"), Truth::False),
        ] {
            assert_eq!(a.same(&b, &mut wide()).unwrap(), answer, "{a:?} and {b:?}");
            // A container of one atom answers as the atom does.
            assert_eq!(compare(&list(&[a]), &list(&[b])).0, answer);
        }
        // The stored forms of two unknown truth values are equal, and a
        // difference decides against an unknown component.
        let left = list(&[number(5), unknown.clone()]);
        let right = list(&[number(7), unknown]);
        assert_eq!(compare(&left, &left), (Truth::Unknown, true));
        assert_eq!(compare(&left, &right), (Truth::False, false));
        // Different symbols leave a list undecided and its stored form unequal.
        let left = list(&[number(5), symbol("x")]);
        let right = list(&[number(5), symbol("y")]);
        assert_eq!(compare(&left, &right), (Truth::Unknown, false));
        let right = list(&[number(7), symbol("y")]);
        assert_eq!(compare(&left, &right), (Truth::False, false));
    }

    /// The work of the constructors: one unit for every part, the nodes and
    /// bytes of the result, and one unit for every step of the copies.
    #[test]
    fn constructors_charge_their_parts_their_cost_and_their_steps() {
        let work = |run: &dyn Fn(&mut Context)| {
            let mut context = wide();
            run(&mut context);
            context.work_used()
        };
        let text = Text::new("aé", &mut wide()).unwrap();
        assert_eq!(work(&|c| drop(Text::new("aé", c).unwrap())), 1 + 11);
        assert_eq!(
            work(&|c| drop(Value::from_text(text.clone(), c).unwrap())),
            2
        );
        for n in [0_u64, 1, 64, 128] {
            let atoms: Vec<Value> = (0..n).map(|_| truth(Truth::True)).collect();
            let inner = List::from_values(&atoms, &mut wide()).unwrap();
            // n parts and the cost (1 + n, 8 + n); atoms are shared.
            let built = work(&|c| drop(List::from_values(&atoms, c).unwrap()));
            assert_eq!(built, n + (1 + n) + (8 + n), "{n} atoms");
            let built = work(&|c| drop(Tuple::from_values(&atoms, c).unwrap()));
            assert_eq!(built, n + (1 + n) + (8 + n), "{n} atoms");
            // One traversal, n steps and the end, and one unit for the value.
            let cached = work(&|c| drop(Value::from_list(inner.clone(), c).unwrap()));
            assert_eq!(cached, (n + 1) + 1, "{n} atoms");
            // One part, the cost (2 + n, 16 + n) and the copy of the inner list.
            let nested = [Value::from_list(inner, &mut wide()).unwrap()];
            let built = work(&|c| drop(List::from_values(&nested, c).unwrap()));
            assert_eq!(built, 1 + (2 + n) + (16 + n) + (n + 1), "{n} atoms");
        }
    }

    #[test]
    fn equality_compares_stored_forms_and_kinds() {
        let different = |a: &Value, b: &Value| {
            assert_eq!(compare(a, b), (Truth::False, false), "{a:?} and {b:?}");
        };
        assert_eq!(compare(&witness(), &witness()), (Truth::True, true));
        let items = [number(5)];
        different(&list(&items), &tuple(&items));
        different(&list(&items), &number(5));
        different(&string("5"), &number(5));
        assert_eq!(compare(&string("é"), &string("é")), (Truth::True, true));
        // A precomposed and a decomposed character are different strings.
        different(&string("\u{e9}"), &string("e\u{301}"));
        // A record and a map with one text key and the same value.
        let text = MapKey::Text("a".to_owned());
        different(&record(&[("a", number(5))]), &map(&[(text, number(5))]));
        different(&record(&[("a", number(5))]), &record(&[("b", number(5))]));
    }

    #[test]
    fn displays_determine_the_kind() {
        let one = |n: i64| [number(n)];
        for (value, text) in [
            (witness(), "list(5, 7, \"a\")"),
            (list(&[]), "list()"),
            (tuple(&[]), "tuple()"),
            (tuple(&one(5)), "tuple(5)"),
            (
                list(&[list(&[number(1), number(2)]), list(&[number(3), number(4)])]),
                "list(list(1, 2), list(3, 4))",
            ),
            (
                tuple(&[tuple(&[]), list(&[string("")])]),
                "tuple(tuple(), list(\"\"))",
            ),
            (string("aé"), "\"aé\""),
            (
                string("q\"b\\n\nr\rt\tc\u{1}d\u{7f}e\u{85}"),
                "\"q\\\"b\\\\n\\nr\\rt\\tc\\u{1}d\\u{7f}e\\u{85}\"",
            ),
            (
                record(&[("b", number(2)), ("a", list(&one(1)))]),
                "record(a: list(1), b: 2)",
            ),
            (
                map(&[
                    (MapKey::Text("b".to_owned()), number(2)),
                    (MapKey::Integer(Integer::from(-1_i64)), record(&[])),
                    (MapKey::Bool(false), map(&[])),
                ]),
                "map(false: map(), -1: record(), \"b\": 2)",
            ),
            // The other kinds display as they do on their own.
            (
                list(&[
                    truth(Truth::Unknown),
                    symbol("x"),
                    polynomial("x + 1/2"),
                    binary64(0x3ff8_0000_0000_0000),
                ]),
                "list(unknown, x, Q:x:(0,1/2),(1,1), binary64(0x3ff8000000000000))",
            ),
        ] {
            assert_eq!(display(&value), text);
        }
    }

    // The debug forms name the kind and count the elements; they never show an
    // element, so they do not walk the nesting.
    #[test]
    fn debug_output_names_every_kind() {
        let nested = tuple(&[list(&[])]);
        let value = list(&[number(5), string("a"), nested.clone()]);
        assert_eq!(
            format!("{value:?}"),
            format!(
                "Value {{ kind: \"list\", tag: 69, storage: {:?}, .. }}",
                value.storage()
            )
        );
        let list = format!("{:?}", value.as_list().unwrap());
        assert_eq!(list, "List { len: 3, .. }");
        let tuple = format!("{:?}", nested.as_tuple().unwrap());
        assert_eq!(tuple, "Tuple { len: 1, .. }");
        let text = format!("{:?}", string("a\"").as_text().unwrap());
        assert_eq!(text, "Text(\"a\\\"\")");
        let record = format!("{:?}", record(&[]).as_record().unwrap());
        assert_eq!(record, "Record { len: 0, .. }");
        let map = format!("{:?}", map(&[]).as_map().unwrap());
        assert_eq!(map, "Map { len: 0, .. }");
    }

    #[test]
    fn collection_values_are_not_scalar_expressions() {
        for value in [witness(), tuple(&[]), string("1"), record(&[]), map(&[])] {
            assert!(value.as_term().is_none());
            assert!(value.as_truth().is_none());
            assert!(value.as_polynomial().is_none());
            assert!(value.as_binary64().is_none());
            let readable = [
                value.as_text().is_some(),
                value.as_list().is_some(),
                value.as_tuple().is_some(),
                value.as_record().is_some(),
                value.as_map().is_some(),
            ];
            assert_eq!(readable.iter().filter(|read| **read).count(), 1);
        }
        assert!(number(1).as_list().is_none());
    }

    #[test]
    fn entries_are_stored_in_key_order_and_repeated_keys_are_refused() {
        let value = record(&[("b", number(2)), ("_", number(0)), ("a", number(1))]);
        let stored = value.as_record().unwrap();
        assert_eq!(stored.keys(), ["_", "a", "b"]);
        assert_eq!((stored.len(), stored.is_empty()), (3, false));
        let ordered = record(&[("_", number(0)), ("a", number(1)), ("b", number(2))]);
        assert_eq!(compare(&value, &ordered), (Truth::True, true));

        let integer = |n: i64| MapKey::Integer(Integer::from(n));
        let entries = [(integer(2), number(2)), (MapKey::Bool(true), number(1))];
        let value = map(&entries);
        let stored = value.as_map().unwrap();
        assert_eq!(stored.keys(), [MapKey::Bool(true), integer(2)]);
        assert_eq!((stored.len(), stored.is_empty()), (2, false));

        let twice = [
            (integer(2), number(1)),
            (integer(3), number(1)),
            (integer(2), number(2)),
        ];
        let error = Map::from_entries(&twice, &mut wide()).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::InvalidBinding));
        let twice = ["a", "a"].map(|name| (name.to_owned(), number(1)));
        let error = Record::from_entries(&twice, &mut wide()).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::InvalidBinding));
        for name in ["", "1a", "a b", "é", "a-b"] {
            let entry = [(name.to_owned(), number(1))];
            let error = Record::from_entries(&entry, &mut wide()).unwrap_err();
            assert_eq!(
                error.kind(),
                ErrorKind::Fault(FaultKind::InvalidBinding),
                "{name:?}"
            );
        }
    }

    /// A list nested `depth` deep around one truth value, built directly.
    fn deep(depth: usize) -> List {
        let mut tree = Tree::Atom(truth(Truth::True));
        for _ in 1..depth {
            tree = Tree::List(vec![tree]);
        }
        List(vec![tree])
    }

    fn walk_deep_value(depth: usize, limits: Limits) {
        let mut context = Context::new(limits, CancelFlag::new());
        let list = deep(depth);
        let copy = Value::from_list(list.clone(), &mut context).unwrap();
        let value = Value::from_list(list, &mut context).unwrap();
        let nodes = depth as u64;
        assert_eq!(value.storage(), Storage::new(nodes + 1, 8 * nodes + 1));
        assert_eq!(value.equal(&copy, &mut context).unwrap(), Truth::True);
        assert!(value.stored_eq(&copy, &mut context).unwrap());
        let items = &value.as_list().unwrap().0;
        check_items(items, &mut context).unwrap();
        let copies = copy_items(items, &mut context).unwrap();
        assert!(value.as_term().is_none());
        drop(copies);
        drop(copy);
        drop(value);
    }

    #[test]
    fn deep_values_are_handled_without_native_recursion() {
        on_small_stack(|| {
            // The default node budget admits 8,191 nested lists around one
            // atom.
            walk_deep_value(8_191, Limits::new().with_max_work(10_000_000));
            let limits = Limits::new().with_max_work(10_000_000);
            let mut context = Context::new(limits, CancelFlag::new());
            let error = Value::from_list(deep(8_192), &mut context).unwrap_err();
            assert_eq!(limit_of(&error), LimitField::Nodes);
            walk_deep_value(
                100_000,
                Limits::new()
                    .with_max_nodes(200_000)
                    .with_max_storage_bytes(1_000_000)
                    .with_max_work(100_000_000),
            );
        });
    }
}

/// The operations of `Value` on collection values, and the display of their
/// results.
mod operations {
    use super::incremental::generate_value;
    use super::values::{
        display, list, map, number, record, string, symbol, truth, tuple, wide, witness,
    };
    use super::*;

    /// Whether two values have equal stored forms and costs.
    fn same(a: &Value, b: &Value) -> bool {
        a.storage() == b.storage() && a.stored_eq(b, &mut wide()).unwrap()
    }

    fn element(value: &Value, position: usize) -> Result<Value> {
        value.element(position, &mut wide())
    }

    fn slice(value: &Value, start: usize, end: usize) -> Result<Value> {
        value.slice(start, end, &mut wide())
    }

    #[test]
    fn ex1_list_length_element_and_slice() {
        let items = [number(5), number(7), string("a")];
        for (value, sliced) in [
            (witness(), "list(7, \"a\")"),
            (tuple(&items), "tuple(7, \"a\")"),
        ] {
            assert_eq!(value.length(&mut wide()).unwrap(), 3);
            assert!(same(&element(&value, 1).unwrap(), &number(7)));
            assert_eq!(display(&slice(&value, 1, 3).unwrap()), sliced);
            assert!(same(&slice(&value, 0, 3).unwrap(), &value));
            for at in 0..=3 {
                let empty = slice(&value, at, at).unwrap();
                assert_eq!(empty.length(&mut wide()).unwrap(), 0);
            }
        }
        let fields = record(&[("x", number(1)), ("y", number(2))]);
        assert_eq!(fields.length(&mut wide()).unwrap(), 2);
        let entry = map(&[(MapKey::Bool(true), number(1))]);
        assert_eq!(entry.length(&mut wide()).unwrap(), 1);
    }

    #[test]
    fn ex2_strings_count_characters() {
        let value = string("aé");
        assert_eq!(value.length(&mut wide()).unwrap(), 2);
        for (found, expected) in [
            (element(&value, 1), "é"),
            (element(&value, 0), "a"),
            (slice(&value, 1, 2), "é"),
            (slice(&value, 0, 2), "aé"),
            (slice(&value, 1, 1), ""),
        ] {
            assert!(same(&found.unwrap(), &string(expected)), "{expected}");
        }
    }

    #[test]
    fn ex3_concatenation_and_display() {
        for (left, right, text) in [
            (list(&[]), list(&[number(1)]), "list(1)"),
            (tuple(&[number(5)]), tuple(&[]), "tuple(5)"),
            (string("a"), string("é"), "\"aé\""),
            (
                witness(),
                list(&[list(&[number(8)])]),
                "list(5, 7, \"a\", list(8))",
            ),
        ] {
            let joined = left.concatenate(&right, &mut wide()).unwrap();
            assert_eq!(display(&joined), text);
        }
        let half = parse("1/2", &mut wide()).unwrap();
        let half = Value::from_term(half, &mut wide()).unwrap();
        let value = list(&[witness(), tuple(&[number(5)]), string("a"), half]);
        assert_eq!(
            display(&value),
            "list(list(5, 7, \"a\"), tuple(5), \"a\", 1/2)"
        );
        assert_eq!(display(&tuple(&[number(1)])), "tuple(1)");
    }

    #[test]
    fn ex7_equality_is_three_valued() {
        let one = |value: Value| list(&[value]);
        for (left, right, answer) in [
            (witness(), witness(), Truth::True),
            (one(number(5)), tuple(&[number(5)]), Truth::False),
            (one(number(5)), list(&[number(5), number(7)]), Truth::False),
            (one(number(5)), one(number(7)), Truth::False),
            (one(symbol("k")), one(number(2)), Truth::Unknown),
            (
                list(&[symbol("k"), number(1)]),
                list(&[number(2), number(2)]),
                Truth::False,
            ),
            (string("é"), string("e\u{301}"), Truth::False),
            (string("é"), string("aé"), Truth::False),
            (list(&[]), number(1), Truth::False),
            (string("1"), number(1), Truth::False),
            (number(1), number(1), Truth::True),
            (number(1), number(2), Truth::False),
            (symbol("k"), number(2), Truth::Unknown),
        ] {
            let found = left.equal(&right, &mut wide()).unwrap();
            assert_eq!(found, answer, "{} and {}", display(&left), display(&right));
        }
    }

    // The kind comes before the position or the key, and an end beyond the
    // length before a start after the end; a start beyond the length with an
    // end within it is a start after the end.
    #[test]
    fn errors_name_the_operation_and_keep_their_order() {
        let c = &mut wide();
        let unsupported = FaultKind::Unsupported;
        let fields = record(&[("a", number(1))]);
        let entry = map(&[(MapKey::Integer(Integer::from(2_i64)), number(1))]);
        let key = |text: &str| MapKey::Text(text.to_owned());
        let not_a_sequence = "element access: the value is not a string, a list or a tuple";
        let not_sliceable = "slice: the value is not a string, a list or a tuple";
        let not_joinable = "concatenation: the values are not two strings, two lists or two tuples";
        let position = "the position is out of range";
        let end = "slice: the end is out of range";
        let start = "slice: the start is after the end";
        let interval = FaultKind::InvalidInterval;
        let fails = |found: Result<Value>, kind: FaultKind, message: &str| {
            let error = found.unwrap_err();
            assert_eq!(error.kind(), ErrorKind::Fault(kind), "{message}");
            assert_eq!(error.message(), message);
        };
        for value in [number(1), truth(Truth::True), fields.clone(), entry.clone()] {
            fails(value.element(99, c), unsupported, not_a_sequence);
            fails(value.slice(2, 1, c), unsupported, not_sliceable);
            fails(value.concatenate(&value, c), unsupported, not_joinable);
        }
        for value in [
            witness(),
            string("aé中"),
            tuple(&[number(1), number(2), number(3)]),
        ] {
            fails(value.element(3, c), unsupported, position);
            fails(value.element(usize::MAX, c), unsupported, position);
            fails(value.slice(0, 4, c), unsupported, end);
            fails(value.slice(7, 5, c), unsupported, end);
            fails(value.slice(2, 1, c), interval, start);
            fails(value.slice(5, 1, c), interval, start);
        }
        for (left, right) in [
            (list(&[number(1)]), tuple(&[number(1)])),
            (string("a"), list(&[])),
            (list(&[]), number(1)),
        ] {
            fails(left.concatenate(&right, c), unsupported, not_joinable);
            fails(right.concatenate(&left, c), unsupported, not_joinable);
        }
        let missing = "no entry has this key";
        fails(fields.field("z", c), unsupported, missing);
        fails(fields.field("1z", c), unsupported, missing);
        fails(entry.lookup(&key("q"), c), unsupported, missing);
        // The text `2` is not the integer 2.
        fails(entry.lookup(&key("2"), c), unsupported, missing);
        let not_a_record = "field access: the value is not a record";
        fails(entry.field("a", c), unsupported, not_a_record);
        let not_a_lookup = "lookup: the value is not a map";
        fails(fields.lookup(&key("a"), c), unsupported, not_a_lookup);
        let test = |value: &Value, c: &mut Context| {
            let found = value.contains_key(&key("a"), c)?;
            Ok(truth(crate::value::truth_from_bool(found)))
        };
        let not_a_map = "membership: the value is not a map";
        fails(test(&witness(), c), unsupported, not_a_map);
        assert!(same(&test(&entry, c).unwrap(), &truth(Truth::False)));
        let length = |value: &Value, c: &mut Context| Ok(number(value.length(c)? as i64));
        let not_a_collection = "length: the value is not a collection value";
        fails(length(&number(1), c), unsupported, not_a_collection);
        // No operation charges before it has checked the kinds.
        let c = &mut Context::new(Limits::new().with_max_work(0), CancelFlag::new());
        fails(length(&number(1), c), unsupported, not_a_collection);
        fails(fields.element(0, c), unsupported, not_a_sequence);
        fails(entry.slice(0, 0, c), unsupported, not_sliceable);
        let pair = tuple(&[number(1)]);
        fails(witness().concatenate(&pair, c), unsupported, not_joinable);
        fails(entry.field("a", c), unsupported, not_a_record);
        fails(fields.lookup(&key("a"), c), unsupported, not_a_lookup);
        fails(test(&witness(), c), unsupported, not_a_map);
        assert_eq!(c.work_used(), 0);
    }

    #[test]
    fn a_type_mismatch_comes_before_the_cost_of_the_result() {
        // Under this limit the list and the tuple fit, and their sum does not.
        let limits = Limits::new().with_max_storage_bytes(40);
        let mut context = Context::new(limits, CancelFlag::new());
        let items = [number(5), number(7), string("a")];
        let error = witness().concatenate(&tuple(&items), &mut context);
        let kind = ErrorKind::Fault(FaultKind::Unsupported);
        assert_eq!(error.unwrap_err().kind(), kind);
        assert_eq!(context.work_used(), 0);
        let error = witness().concatenate(&witness(), &mut context);
        assert_eq!(limit_of(&error.unwrap_err()), LimitField::StorageBytes);
    }

    #[test]
    fn slices_and_concatenations_of_generated_values() {
        let mut sequence = Sequence::new(0x51_1CE5);
        for index in 0..100 {
            let width = sequence.index(6);
            let items: Vec<Value> = (0..width)
                .map(|_| generate_value(&mut sequence, 2))
                .collect();
            let mut ends = [0; 3];
            for end in &mut ends {
                *end = sequence.index(width + 1);
            }
            ends.sort_unstable();
            let [a, b, c] = ends;
            case(format!("list {index}, {ends:?}"), || {
                let value = list(&items);
                assert!(same(&slice(&value, 0, width).unwrap(), &value));
                let (left, right) = (slice(&value, a, b).unwrap(), slice(&value, b, c).unwrap());
                let joined = left.concatenate(&right, &mut wide()).unwrap();
                assert!(same(&joined, &slice(&value, a, c).unwrap()));
                assert_eq!(joined.length(&mut wide()).unwrap(), c - a);
                let sum = add_cost(left.storage(), right.storage()).unwrap();
                assert_eq!(joined.storage(), sum.saturating_sub(container()));
                // Element k of a slice is element a + k of the source.
                for k in 0..b - a {
                    let found = element(&left, k).unwrap();
                    assert!(same(&found, &element(&value, a + k).unwrap()));
                    assert!(same(&found, &items[a + k]));
                }
            });
        }
        for index in 0..100 {
            let characters: Vec<char> = (0..sequence.index(9))
                .map(|_| *sequence.pick(&['a', '"', '\n', 'é', '€', '中', '😀']))
                .collect();
            let x = sequence.index(characters.len() + 1);
            let y = sequence.index(characters.len() + 1);
            let (lo, hi) = (x.min(y), x.max(y));
            case(format!("string {index}, {lo}..{hi}"), || {
                let value = string(&characters.iter().collect::<String>());
                let expected: String = characters[lo..hi].iter().collect();
                assert!(same(&slice(&value, lo, hi).unwrap(), &string(&expected)));
            });
        }
    }

    #[test]
    fn results_cost_exactly_what_was_admitted() {
        let tail = list(&[string("bc")]);
        let join = |limits: Limits| {
            let mut context = Context::new(limits, CancelFlag::new());
            witness().concatenate(&tail, &mut context)
        };
        let cost = join(Limits::new()).unwrap().storage();
        assert_eq!(cost, Storage::new(5, 41));
        type With = fn(Limits, u64) -> Limits;
        let cases: [(With, u64, LimitField); 2] = [
            (Limits::with_max_nodes, cost.nodes, LimitField::Nodes),
            (
                Limits::with_max_storage_bytes,
                cost.bytes,
                LimitField::StorageBytes,
            ),
        ];
        for (with, exact, field) in cases {
            join(with(Limits::new(), exact)).unwrap();
            let error = join(with(Limits::new(), exact - 1)).unwrap_err();
            assert_eq!(limit_of(&error), field);
        }
    }

    // The answer of every operation, and of the display, by its text.
    #[test]
    fn every_operation_needs_its_exact_work() {
        type Run = fn(&Value, &mut Context) -> Result<String>;
        fn shown(value: &Value) -> String {
            value.display(&mut wide()).unwrap()
        }
        let runs: [(&str, Run); 9] = [
            ("length", |_, c| Ok(string("aé").length(c)?.to_string())),
            ("element", |value, c| Ok(shown(&value.element(2, c)?))),
            ("slice", |value, c| Ok(shown(&value.slice(1, 3, c)?))),
            ("concatenation", |value, c| {
                Ok(shown(&value.concatenate(value, c)?))
            }),
            ("equality", |value, c| {
                Ok(format!("{:?}", value.equal(&witness(), c)?))
            }),
            ("field", |value, c| {
                Ok(shown(&record(&[("a", value.clone())]).field("a", c)?))
            }),
            ("lookup", |value, c| {
                let key = MapKey::Bool(true);
                Ok(shown(
                    &map(&[(key.clone(), value.clone())]).lookup(&key, c)?,
                ))
            }),
            ("membership", |value, c| {
                let key = MapKey::Bool(true);
                let value = map(&[(key.clone(), value.clone())]);
                Ok(value.contains_key(&key, c)?.to_string())
            }),
            ("display", |value, c| value.display(c)),
        ];
        let value = witness();
        for (label, run) in runs {
            let mut measured = wide();
            let expected = run(&value, &mut measured).unwrap();
            let work = measured.work_used();
            assert!(work > 0, "{label}");
            let at = |budget| Context::new(Limits::new().with_max_work(budget), CancelFlag::new());
            for budget in 0..work {
                let mut context = at(budget);
                let error = run(&value, &mut context).unwrap_err();
                assert_eq!(limit_of(&error), LimitField::Work, "{label} at {budget}");
                assert!(context.work_used() <= budget, "{label} at {budget}");
            }
            for budget in [work, work + 1, 10 * work] {
                let mut context = at(budget);
                assert_eq!(run(&value, &mut context).unwrap(), expected, "{label}");
                assert_eq!(context.work_used(), work, "{label}");
            }
        }
    }

    // The operands hold `n` truth values, or `n` characters of two bytes.
    #[test]
    fn work_follows_the_parts_that_are_read_or_copied() {
        let work = |run: &dyn Fn(&mut Context)| {
            let mut context = wide();
            run(&mut context);
            context.work_used()
        };
        let of = |n: u64| vec![truth(Truth::True); n as usize];
        for n in [3, 40, 400] {
            let value = list(&of(n));
            assert_eq!(work(&|c| assert_eq!(value.length(c).unwrap() as u64, n)), 1);
            let text = string(&"é".repeat(n as usize));
            let bytes = work(&|c| assert_eq!(text.length(c).unwrap() as u64, n));
            assert_eq!(bytes, 2 * n);
            // The operation, two steps for the cost and two for the copy of
            // every element, the cost of the result and its traversal.
            let slice = work(&|c| drop(value.slice(1, 3, c).unwrap()));
            assert_eq!(slice, 1 + 2 * 4 + (3 + 10) + (3 + 1), "{n} elements");
            // The operation, the cost, the steps of the two copies, and the
            // traversal of the result.
            let joined = work(&|c| drop(value.concatenate(&value, c).unwrap()));
            let cost = (1 + 2 * n) + (8 + 2 * n);
            assert_eq!(joined, 1 + cost + 2 * (n + 1) + (2 * n + 1) + 1);
            // A key of one byte is compared once.
            let key = MapKey::Bool(true);
            let entry = map(&[(key.clone(), value.clone())]);
            let found = work(&|c| assert!(entry.contains_key(&key, c).unwrap()));
            assert_eq!(found, 1 + 2);
            // One step for every element and the end, and the output bytes.
            let mut context = wide();
            value.display(&mut context).unwrap();
            assert_eq!(context.work_used(), n + 1 + context.output_used());
            let mut context = wide();
            text.display(&mut context).unwrap();
            assert_eq!(context.work_used(), 2 * n + 2);
        }
    }

    // The string holds `n` characters of two bytes. Making a value of the bytes
    // of a result charges two units, and its cost is its node, 8 bytes and its
    // text.
    #[test]
    fn work_of_strings_follows_the_bytes_that_are_read_or_copied() {
        let work = |run: &dyn Fn(&mut Context) -> Result<Value>, expected: &str| {
            let mut context = wide();
            assert!(same(&run(&mut context).unwrap(), &string(expected)));
            context.work_used()
        };
        for n in [3, 40, 400] {
            let source = "é".repeat(n as usize);
            let text = string(&source);
            // The operation, the count of the characters, two searches for each
            // end, which read up to the first byte of its character, and the
            // cost of the result.
            let element = work(&|c| text.element(1, c), "é");
            assert_eq!(element, 1 + 2 * n + 2 * (3 + 5) + (1 + 8 + 2) + 2);
            let slice = work(&|c| text.slice(0, 2, c), "éé");
            assert_eq!(slice, 1 + 2 * n + 2 * (1 + 5) + (1 + 8 + 4) + 2);
            // The operation, the cost of the result, and the bytes of the copy.
            let right = string("aé");
            let joined = work(&|c| text.concatenate(&right, c), &format!("{source}aé"));
            let bytes = 2 * n + 3;
            assert_eq!(joined, 1 + (1 + 8 + bytes) + bytes + 2);
        }
    }

    #[test]
    fn copies_are_charged_their_cost_and_leave_operands_unchanged() {
        let value = witness();
        let mut context = wide();
        let copy = list(&[witness()]).element(0, &mut context).unwrap();
        assert!(same(&copy, &value));
        // The copy of the four nodes and 31 bytes of the witness.
        assert!(context.work_used() >= 35);
        let mut tight = Context::new(Limits::new().with_max_work(20), CancelFlag::new());
        let error = value.concatenate(&value, &mut tight).unwrap_err();
        assert_eq!(limit_of(&error), LimitField::Work);
        assert!(same(&value, &witness()));
    }

    /// A list nested `depth` deep around the number 1, built directly.
    fn nested(depth: usize) -> Value {
        let mut tree = Tree::Atom(number(1));
        for _ in 1..depth {
            tree = Tree::List(vec![tree]);
        }
        Value::from_list(List(vec![tree]), &mut wide()).unwrap()
    }

    /// Operates on a value nested `depth` deep, at least two, under `limits`,
    /// reads its element also as the field of a record and as the entry of a
    /// map, displays it, and drops every result on this thread. Texts are
    /// compared with `assert!`, so a failure does not print them.
    fn operate_on_deep_value(depth: usize, limits: Limits) {
        let value = nested(depth);
        let c = &mut Context::new(limits, CancelFlag::new());
        let inner = nested(depth - 1);
        assert!(same(&value.element(0, c).unwrap(), &inner));
        let fields = record(&[("a", inner.clone())]);
        assert!(same(&fields.field("a", c).unwrap(), &inner));
        let key = MapKey::Bool(true);
        let entries = map(&[(key.clone(), inner.clone())]);
        assert!(same(&entries.lookup(&key, c).unwrap(), &inner));
        assert!(same(&value.slice(0, 1, c).unwrap(), &value));
        let joined = value.concatenate(&list(&[]), c).unwrap();
        assert!(same(&joined, &value));
        assert_eq!(value.equal(&joined, c).unwrap(), Truth::True);
        assert_eq!(value.length(c).unwrap(), 1);
        assert!(value.as_term().is_none());
        let text = value.display(c).unwrap();
        let expected = format!("{}1{}", "list(".repeat(depth), ")".repeat(depth));
        assert!(text == expected, "the display of {depth} nested lists");
        assert_eq!(c.output_used(), 6 * depth as u64 + 1);
        // The debug form shows the outermost level only.
        assert!(format!("{value:?}").len() < 100);
        let list = value.as_list().unwrap();
        assert_eq!(format!("{list:?}"), "List { len: 1, .. }");
        // A slice that fails at the last charge of its copy discards the part
        // that it has copied.
        let mut measured = wide();
        drop(value.slice(0, 1, &mut measured).unwrap());
        // The last charges make the value of the copy: its cost, two steps for
        // every list, and one unit.
        let work = measured.work_used() - 2 * depth as u64 - 1;
        let limits = wide().limits().with_max_work(work - 1);
        let error = value.slice(0, 1, &mut Context::new(limits, CancelFlag::new()));
        assert_eq!(limit_of(&error.unwrap_err()), LimitField::Work);
    }

    #[test]
    fn deep_values_are_operated_on_without_native_recursion() {
        on_small_stack(|| {
            operate_on_deep_value(2, Limits::new());
            // The default node budget admits 8,191 nested lists around one
            // atom.
            operate_on_deep_value(8_191, Limits::new().with_max_work(10_000_000));
            operate_on_deep_value(
                100_000,
                Limits::new()
                    .with_max_nodes(200_000)
                    .with_max_storage_bytes(1_000_000)
                    .with_max_output_bytes(1_000_000)
                    .with_max_work(100_000_000),
            );
        });
    }
}

/// The accessors that read an element, an entry or all of them.
mod accessors {
    use super::values::{list, map, number, record, string, truth, tuple, wide};
    use super::*;

    fn integer(n: i64) -> MapKey {
        MapKey::Integer(Integer::from(n))
    }

    fn key(text: &str) -> MapKey {
        MapKey::Text(text.to_owned())
    }

    /// The elements 1, `é` and the list of 2 and 3.
    fn elements() -> [Value; 3] {
        [
            number(1),
            string("é"),
            list(&[truth(Truth::Unknown), number(3)]),
        ]
    }

    fn stored_equal(a: &Value, b: &Value) -> bool {
        // The cached cost of a copy is the cost of the value it copies.
        a.stored_eq(b, &mut wide()).unwrap() && a.storage() == b.storage()
    }

    fn all_equal(found: &[Value], expected: &[Value]) -> bool {
        found.len() == expected.len()
            && found
                .iter()
                .zip(expected)
                .all(|(found, expected)| stored_equal(found, expected))
    }

    fn unsupported(result: Result<Value>) {
        let error = result.unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Unsupported));
    }

    // Rejects positions counted from one and a position equal to the length.
    #[test]
    fn elements_are_read_by_positions_counted_from_zero() {
        let expected = elements();
        let list = List::from_values(&expected, &mut wide()).unwrap();
        let tuple = Tuple::from_values(&expected, &mut wide()).unwrap();
        for (position, element) in expected.iter().enumerate() {
            let found = list.get(position, &mut wide()).unwrap();
            assert!(stored_equal(&found, element), "{position}");
            let found = tuple.get(position, &mut wide()).unwrap();
            assert!(stored_equal(&found, element), "{position}");
        }
        for position in [3, 4, usize::MAX] {
            unsupported(list.get(position, &mut wide()));
            unsupported(tuple.get(position, &mut wide()));
        }
        unsupported(List(Vec::new()).get(0, &mut wide()));
        unsupported(Tuple(Vec::new()).get(0, &mut wide()));
    }

    // Rejects a search that finds the neighbor of a missing key and one that
    // takes keys of different kinds with the same digits for equal.
    #[test]
    fn values_are_read_by_their_keys() {
        let [one, text, nested] = elements();
        let value = record(&[
            ("c", nested.clone()),
            ("a", one.clone()),
            ("b", text.clone()),
        ]);
        let stored = value.as_record().unwrap();
        for (name, expected) in [("a", &one), ("b", &text), ("c", &nested)] {
            let found = stored.get(name, &mut wide()).unwrap();
            assert!(stored_equal(&found, expected), "{name}");
        }
        for name in ["", "A", "aa", "d", "not an identifier"] {
            unsupported(stored.get(name, &mut wide()));
        }

        let entries = [
            (key("2"), nested.clone()),
            (integer(1), one.clone()),
            (MapKey::Bool(true), text.clone()),
        ];
        let value = map(&entries);
        let stored = value.as_map().unwrap();
        for (key, expected) in &entries {
            let found = stored.get(key, &mut wide()).unwrap();
            assert!(stored_equal(&found, expected), "{key:?}");
        }
        for missing in [MapKey::Bool(false), integer(2), key("1"), key("true")] {
            unsupported(stored.get(&missing, &mut wide()));
        }
        let empty = map(&[]);
        unsupported(empty.as_map().unwrap().get(&integer(0), &mut wide()));
    }

    // Rejects an iteration in the order of the input of a keyed container,
    // one that drops or repeats an entry, and values paired with other keys.
    #[test]
    fn iteration_follows_the_stored_order() {
        let expected = elements();
        let list = List::from_values(&expected, &mut wide()).unwrap();
        let found: Vec<Value> = list.iter(&mut wide()).unwrap().collect();
        assert!(all_equal(&found, &expected));
        assert_eq!((list.len(), list.is_empty()), (3, false));
        let tuple = Tuple::from_values(&expected, &mut wide()).unwrap();
        let found: Vec<Value> = tuple.iter(&mut wide()).unwrap().collect();
        assert!(all_equal(&found, &expected));
        assert_eq!((tuple.len(), tuple.is_empty()), (3, false));

        let [one, text, nested] = elements();
        let value = record(&[
            ("c", nested.clone()),
            ("a", one.clone()),
            ("b", text.clone()),
        ]);
        let stored = value.as_record().unwrap();
        assert!(all_equal(&stored.values(&mut wide()).unwrap(), &expected));
        let (names, found): (Vec<String>, Vec<Value>) = stored.iter(&mut wide()).unwrap().unzip();
        assert_eq!(names, ["a", "b", "c"]);
        assert!(all_equal(&found, &expected));
        assert_eq!((stored.len(), stored.is_empty()), (3, false));

        let value = map(&[
            (key("1"), nested),
            (integer(1), text),
            (MapKey::Bool(true), one),
        ]);
        let stored = value.as_map().unwrap();
        assert!(all_equal(&stored.values(&mut wide()).unwrap(), &expected));
        let entries: Vec<(MapKey, Value)> = stored.iter(&mut wide()).unwrap().collect();
        assert!(stored_equal(&map(&entries), &value));
        let (keys, found): (Vec<MapKey>, Vec<Value>) = entries.into_iter().unzip();
        assert_eq!(keys, stored.keys());
        assert!(all_equal(&found, &expected));
        assert_eq!((stored.len(), stored.is_empty()), (3, false));
    }

    #[test]
    fn empty_containers_yield_nothing() {
        let list = List::from_values(&[], &mut wide()).unwrap();
        assert!(list.is_empty() && list.iter(&mut wide()).unwrap().next().is_none());
        let tuple = Tuple::from_values(&[], &mut wide()).unwrap();
        assert!(tuple.is_empty() && tuple.iter(&mut wide()).unwrap().next().is_none());
        let record = Record::from_entries(&[], &mut wide()).unwrap();
        assert!(record.is_empty() && record.keys().is_empty());
        assert_eq!((list.len(), tuple.len(), record.len()), (0, 0, 0));
        assert!(record.values(&mut wide()).unwrap().is_empty());
        assert!(record.iter(&mut wide()).unwrap().next().is_none());
        let map = Map::from_entries(&[], &mut wide()).unwrap();
        assert!(map.is_empty() && map.keys().is_empty());
        assert_eq!(map.len(), 0);
        assert!(map.values(&mut wide()).unwrap().is_empty());
        assert!(map.iter(&mut wide()).unwrap().next().is_none());
    }

    /// Reading one element costs what the element costs, whatever else the
    /// container holds; reading all of them costs a constant number of
    /// traversals and the copies.
    #[test]
    fn reads_charge_the_values_that_they_copy() {
        let work = |run: &dyn Fn(&mut Context)| {
            let mut context = wide();
            run(&mut context);
            context.work_used()
        };
        for atoms in [0_u64, 3, 64] {
            let inner: Vec<Value> = (0..atoms).map(|_| truth(Truth::True)).collect();
            let inner = list(&inner);
            // The position, one traversal of the element and the end, its
            // cost (1 + n, 8 + n), its copy, and the value made from it.
            let read = 1 + (2 + atoms + 1) + (9 + 2 * atoms) + (atoms + 1) + (atoms + 2);
            for others in [0, 200] {
                let mut items = vec![inner.clone()];
                items.resize(1 + others, truth(Truth::False));
                let list = List::from_values(&items, &mut wide()).unwrap();
                let found = work(&|c| drop(list.get(0, c).unwrap()));
                assert_eq!(found, read, "{atoms} atoms beside {others}");
            }
        }
        // For n atoms: one traversal of n steps and the end, and for each atom
        // two steps, its cost (1, 1) and no copy.
        for n in [0_u64, 1, 64, 128] {
            let items: Vec<Value> = (0..n).map(|_| truth(Truth::True)).collect();
            let list = List::from_values(&items, &mut wide()).unwrap();
            assert_eq!(work(&|c| drop(list.iter(c).unwrap())), n + 1 + 4 * n);
        }
        // A key of a record is charged before it is copied for the search.
        let stored = record(&[("a", truth(Truth::True))]);
        let stored = stored.as_record().unwrap();
        let long = "b".repeat(1_000);
        let found = work(&|c| assert!(stored.get(&long, c).is_err()));
        assert_eq!(found, 1_001 + 2);
    }

    // Rejects a read that copies before it checks the limits of the context
    // that receives the copy, and an iteration that checks its elements one
    // by one only.
    #[test]
    fn copies_are_admitted_under_the_receiving_limits() {
        // The elements cost (1, 5), (1, 10) and (3, 15), and the list (6, 38).
        let value = list(&elements());
        assert_eq!(value.storage(), Storage::new(6, 38));
        let stored = value.as_list().unwrap();
        let under = |nodes, bytes| {
            let limits = Limits::new()
                .with_max_nodes(nodes)
                .with_max_storage_bytes(bytes);
            Context::new(limits, CancelFlag::new())
        };
        let nested = elements()[2].storage();
        assert_eq!(nested, Storage::new(3, 15));
        assert!(stored.get(2, &mut under(3, 15)).is_ok());
        assert!(stored.get(0, &mut under(2, 14)).is_ok());
        for (nodes, bytes, field) in [
            (2, 15, LimitField::Nodes),
            (3, 14, LimitField::StorageBytes),
        ] {
            let error = stored.get(2, &mut under(nodes, bytes)).unwrap_err();
            assert_eq!(limit_of(&error), field);
        }
        assert!(stored.iter(&mut under(6, 38)).is_ok());
        for (nodes, bytes, field) in [
            (5, 38, LimitField::Nodes),
            (6, 37, LimitField::StorageBytes),
        ] {
            let error = stored.iter(&mut under(nodes, bytes)).unwrap_err();
            assert_eq!(limit_of(&error), field);
            assert_eq!(error.exceeded().unwrap().scope(), Some(LimitScope::Value));
        }
        // The keys count for the entries and not for the values.
        let value = record(&[("ab", truth(Truth::True))]);
        let stored = value.as_record().unwrap();
        assert!(stored.values(&mut under(2, 9)).is_ok());
        assert!(stored.iter(&mut under(2, 11)).is_ok());
        let error = stored.iter(&mut under(2, 10)).unwrap_err();
        assert_eq!(limit_of(&error), LimitField::StorageBytes);
    }

    #[test]
    fn a_payload_is_borrowed_by_the_accessor_of_its_kind_only() {
        let iterator = IteratorValue::repeat(&number(1), &mut wide()).unwrap();
        let iterator = Value::from_iterator(iterator, &mut wide()).unwrap();
        let kinds = [
            string("a"),
            list(&[]),
            tuple(&[]),
            record(&[]),
            map(&[]),
            iterator,
            number(1),
        ];
        for (at, value) in kinds.iter().enumerate() {
            let found = [
                value.as_text().is_some(),
                value.as_list().is_some(),
                value.as_tuple().is_some(),
                value.as_record().is_some(),
                value.as_map().is_some(),
                value.as_iterator().is_some(),
            ];
            assert_eq!(found, std::array::from_fn(|kind| kind == at), "{value:?}");
        }
        assert_eq!(kinds[0].as_text().unwrap().as_str(), "a");
    }
}

/// The six cost formulas. Each test names the wrong formulas it rejects.
mod formulas {
    use super::values::{list, map, record, string, truth, tuple};
    use super::*;

    /// The bytes that `key` adds to a map of one truth value.
    fn map_key_bytes(key: MapKey) -> u64 {
        let cost = map(&[(key, truth(Truth::True))]).storage();
        // A key adds no node: one for the map and one for the truth value.
        assert_eq!(cost.nodes, 2);
        cost.bytes - 9
    }

    // Rejects a container without a cost of its own, a cost for each element
    // slot, and a formula that differs between the four kinds.
    #[test]
    fn a_container_costs_one_node_and_eight_bytes() {
        let empty = [list(&[]), tuple(&[]), record(&[]), map(&[])];
        for value in empty {
            assert_eq!(value.storage(), Storage::new(1, 8), "{value:?}");
        }
        for n in 0..5_u64 {
            let items = vec![truth(Truth::True); n as usize];
            for value in [list(&items), tuple(&items)] {
                assert_eq!(value.storage(), Storage::new(1 + n, 8 + n), "{value:?}");
                let nested = list(&[value]);
                assert_eq!(nested.storage(), Storage::new(2 + n, 16 + n));
            }
        }
    }

    // Rejects counting characters (13 bytes for the last string) or UTF-16
    // code units (14), and leaving out the eight bytes of the overhead.
    #[test]
    fn a_string_costs_one_node_and_eight_bytes_plus_its_utf8_bytes() {
        for (text, bytes) in [("", 8), ("a", 9), ("é", 10), ("aé中😀b", 19)] {
            assert_eq!(string(text).storage(), Storage::new(1, bytes), "{text}");
        }
    }

    // Rejects a key without a cost, a key counted as a string value, which
    // would add a node and eight more bytes, and one byte for each key.
    #[test]
    fn a_record_key_adds_its_utf8_bytes_and_no_node() {
        let value = record(&[("abc", truth(Truth::True)), ("d", truth(Truth::True))]);
        assert_eq!(value.storage(), Storage::new(3, 8 + (3 + 1) + (1 + 1)));
    }

    // Rejects counting characters and counting the key as a string value.
    #[test]
    fn a_text_map_key_adds_its_utf8_bytes() {
        for (text, bytes) in [("", 0), ("a", 1), ("é", 2), ("aé中😀b", 11)] {
            assert_eq!(
                map_key_bytes(MapKey::Text(text.to_owned())),
                bytes,
                "{text}"
            );
        }
    }

    // Rejects a fixed width, the bit length without the four bytes, whole
    // bytes in place of bits, and a cost that reads the sign.
    #[test]
    fn an_integer_map_key_adds_its_bit_length_plus_four_bytes() {
        for (n, bytes) in [
            (0_i64, 4),
            (1, 5),
            (-1, 5),
            (255, 12),
            (256, 13),
            (-256, 13),
        ] {
            let key = MapKey::Integer(Integer::from(n));
            assert_eq!(map_key_bytes(key), bytes, "{n}");
        }
        let wide = MapKey::Integer(Integer::from(u64::MAX));
        assert_eq!(map_key_bytes(wide), 68);
    }

    // Rejects a key without a cost and the four bytes of an integer key.
    #[test]
    fn a_truth_map_key_adds_one_byte() {
        for key in [false, true] {
            assert_eq!(map_key_bytes(MapKey::Bool(key)), 1, "{key}");
        }
    }
}

/// The cached cost under the changes of a collection.
mod incremental {
    use super::values::{list, map, number, record, string, truth, tuple, wide};
    use super::*;
    use std::collections::BTreeMap;

    use crate::program::UserFunction;
    use crate::program::function_tests::definition;

    /// A value of any kind, nested at most `depth` deep.
    pub(super) fn generate_value(sequence: &mut Sequence, depth: u32) -> Value {
        let choice = sequence.next_in(0, if depth == 0 { 2 } else { 6 });
        if choice <= 2 {
            return match choice {
                0 => truth(*sequence.pick(&[Truth::True, Truth::False, Truth::Unknown])),
                1 => number(sequence.next_in(-300, 300)),
                _ => string(sequence.pick(&TEXTS)),
            };
        }
        let length = sequence.next_in(0, 3);
        let items: Vec<Value> = (0..length)
            .map(|_| generate_value(sequence, depth - 1))
            .collect();
        match choice {
            3 => list(&items),
            4 => tuple(&items),
            5 => {
                let names = ["a", "bc", "_d"];
                let entries: Vec<(&str, Value)> = names.into_iter().zip(items).collect();
                record(&entries)
            }
            _ => {
                let keys = [
                    MapKey::Text("é".to_owned()),
                    MapKey::Bool(true),
                    MapKey::Integer(Integer::from(sequence.next_in(-300, 300))),
                ];
                let entries: Vec<(MapKey, Value)> = keys.into_iter().zip(items).collect();
                map(&entries)
            }
        }
    }

    fn key_bytes(key: &MapKey) -> u64 {
        match key {
            MapKey::Bool(_) => 1,
            MapKey::Integer(integer) => integer.bits() + 4,
            MapKey::Text(text) => text.len() as u64,
        }
    }

    /// The cost of a container of `items` whose keys take `keys` bytes.
    fn recount_items(items: &[Tree<Value>], keys: u64) -> Storage {
        items.iter().fold(Storage::new(1, 8 + keys), |sum, item| {
            let part = recount_tree(item);
            Storage::new(sum.nodes + part.nodes, sum.bytes + part.bytes)
        })
    }

    /// The cost of a tree from its stored form, by native recursion and
    /// without a cached cost of any container.
    fn recount_tree(tree: &Tree<Value>) -> Storage {
        match tree {
            Tree::Atom(value) => {
                assert!(value.as_list().is_none(), "an atom is not a collection");
                value.storage()
            }
            Tree::Text(text) => Storage::new(1, 8 + text.len() as u64),
            Tree::List(items) | Tree::Tuple(items) => recount_items(items, 0),
            Tree::Record(keys, items) => {
                recount_items(items, keys.iter().map(|key| key.len() as u64).sum())
            }
            Tree::Map(keys, items) => recount_items(items, keys.iter().map(key_bytes).sum()),
        }
    }

    /// The stored form of `value` as the only element of a slice.
    fn stored(value: &Value) -> Vec<Tree<Value>> {
        List::from_values(std::slice::from_ref(value), &mut wide())
            .unwrap()
            .0
    }

    /// The running cost after a part of cost `old` is replaced by one of cost
    /// `new`, in checked arithmetic.
    fn exchanged(total: Storage, old: Storage, new: Storage) -> Storage {
        let nodes = total.nodes.checked_sub(old.nodes).unwrap();
        let bytes = total.bytes.checked_sub(old.bytes).unwrap();
        add_cost(Storage::new(nodes, bytes), new).unwrap()
    }

    // Every step changes the elements by one operation of the trees and the
    // running cost by the cost of the part that changed; the cost that the
    // value caches must be the running cost and the cost recounted from the
    // stored form.
    #[test]
    fn sequences_keep_their_cost_under_random_changes() {
        let mut sequence = Sequence::new(0xC011_000D);
        let mut seen = [0_u32; 6];
        for round in 0..40 {
            let mut items: Vec<Tree<Value>> = Vec::new();
            let mut total = container();
            for step in 0..20 {
                let mut context = wide();
                let length = items.len();
                let value = generate_value(&mut sequence, 2);
                let part = stored(&value);
                let operation = sequence.index(6);
                seen[operation] += 1;
                match operation {
                    // Construction from values.
                    0 => {
                        let values = [value, generate_value(&mut sequence, 1)];
                        items = List::from_values(&values, &mut context).unwrap().0;
                        total = sequence_total(&values, &mut context).unwrap();
                    }
                    // Insertion.
                    1 => {
                        let at = sequence.index(length + 1);
                        let head = copy_range(&items, 0, at, &mut context).unwrap();
                        let tail = copy_range(&items, at, length, &mut context).unwrap();
                        let head = concat_items(&head, &part, &mut context).unwrap();
                        items = concat_items(&head, &tail, &mut context).unwrap();
                        total = add_cost(total, value.storage()).unwrap();
                    }
                    // Deletion, and replacement of one element.
                    2 | 3 if length > 0 => {
                        let at = sequence.index(length);
                        let old = cost_range(&items, at, at + 1, &mut context)
                            .unwrap()
                            .unwrap();
                        let mut head = copy_range(&items, 0, at, &mut context).unwrap();
                        let tail = copy_range(&items, at + 1, length, &mut context).unwrap();
                        let mut new = Storage::ZERO;
                        if operation == 3 {
                            head = concat_items(&head, &part, &mut context).unwrap();
                            new = value.storage();
                        }
                        items = concat_items(&head, &tail, &mut context).unwrap();
                        total = exchanged(total, old, new);
                    }
                    // A slice.
                    4 => {
                        let lo = sequence.index(length + 1);
                        let hi = lo + sequence.index(length - lo + 1);
                        let kept = cost_range(&items, lo, hi, &mut context).unwrap().unwrap();
                        items = copy_range(&items, lo, hi, &mut context).unwrap();
                        total = add_cost(container(), kept).unwrap();
                    }
                    // Concatenation; also the deletion from an empty sequence.
                    _ => {
                        let right = list(&[value, generate_value(&mut sequence, 1)]);
                        let other = &right.as_list().unwrap().0;
                        items = concat_items(&items, other, &mut context).unwrap();
                        total = exchanged(total, container(), right.storage());
                    }
                }
                case(format!("round {round}, step {step}"), || {
                    let mut context = wide();
                    let copy = copy_items(&items, &mut context).unwrap();
                    let list = Value::from_list(List(copy), &mut context).unwrap();
                    let copy = copy_items(&items, &mut context).unwrap();
                    let tuple = Value::from_tuple(Tuple(copy), &mut context).unwrap();
                    assert_eq!(list.storage(), total);
                    assert_eq!(tuple.storage(), total);
                    assert_eq!(recount_items(&items, 0), total);
                });
            }
        }
        assert!(seen.iter().all(|count| *count > 50), "{seen:?}");
    }

    /// Checks the cost of the map of `entries`, and of the record of the
    /// entries with text keys, against the running cost and a recount.
    fn check_entries(entries: &[(MapKey, Value)], total: Storage) {
        let mut context = wide();
        assert_eq!(keyed_total(entries, &mut context).unwrap(), total);
        let value = map(entries);
        assert_eq!(value.storage(), total);
        let stored = value.as_map().unwrap();
        let keys = stored.keys.iter().map(key_bytes).sum();
        assert_eq!(recount_items(&stored.values, keys), total);

        let named: Vec<(&str, Value)> = entries
            .iter()
            .filter_map(|(key, value)| match key {
                MapKey::Text(text) => Some((text.as_str(), value.clone())),
                _ => None,
            })
            .collect();
        let value = record(&named);
        let stored = value.as_record().unwrap();
        let keys = stored.keys.iter().map(|key| key.len() as u64).sum();
        assert_eq!(recount_items(&stored.values, keys), value.storage());
    }

    #[test]
    fn keyed_containers_keep_their_cost_under_random_changes() {
        let mut sequence = Sequence::new(0xC011_000E);
        for round in 0..40 {
            let mut entries: Vec<(MapKey, Value)> = Vec::new();
            let mut total = container();
            for step in 0..20 {
                let key = match sequence.next_in(0, 2) {
                    0 => MapKey::Bool(sequence.next_in(0, 1) == 1),
                    1 => MapKey::Integer(Integer::from(sequence.next_in(-3, 3) * 100)),
                    _ => MapKey::Text((*sequence.pick(&["a", "bc", "_d", "e1"])).to_owned()),
                };
                let value = generate_value(&mut sequence, 2);
                let present = entries.iter().position(|(other, _)| *other == key);
                match present {
                    // Replacement of the value, or deletion of the entry.
                    Some(at) if sequence.next_in(0, 1) == 0 => {
                        total = exchanged(total, entries[at].1.storage(), value.storage());
                        entries[at].1 = value;
                    }
                    Some(at) => {
                        let (key, old) = entries.remove(at);
                        let old = add_cost(old.storage(), Storage::new(0, key_bytes(&key)));
                        total = exchanged(total, old.unwrap(), Storage::ZERO);
                    }
                    // Insertion at any position of the input.
                    None => {
                        let part = Storage::new(0, key_bytes(&key));
                        total = add_cost(add_cost(total, part).unwrap(), value.storage()).unwrap();
                        let at = sequence.index(entries.len() + 1);
                        entries.insert(at, (key, value));
                    }
                }
                case(format!("round {round}, step {step}"), || {
                    check_entries(&entries, total);
                });
            }
        }
    }

    /// An atom of any cost.
    #[derive(Clone, Debug)]
    struct Weight(Storage);

    impl crate::value::AtomPayload for Weight {
        fn write_display(&self, out: &mut String, context: &mut Context) -> Result<()> {
            crate::value::polynomial::push_charged(out, "weight", context)
        }

        fn atom_storage(&self) -> Storage {
            self.0
        }

        fn clone_box(&self) -> Box<dyn crate::value::AtomPayload> {
            Box::new(self.clone())
        }

        fn stored_eq(
            &self,
            other: &dyn crate::value::AtomPayload,
            _context: &mut Context,
        ) -> Result<bool> {
            let other = other.as_any().downcast_ref::<Self>();
            Ok(other.is_some_and(|other| self.0 == other.0))
        }

        fn value_equal(
            &self,
            other: &dyn crate::value::AtomPayload,
            context: &mut Context,
        ) -> Result<Truth> {
            Ok(crate::value::truth_from_bool(
                self.stored_eq(other, context)?,
            ))
        }

        fn as_any(&self) -> &dyn std::any::Any {
            self
        }
    }

    fn unlimited() -> Context {
        Context::new(
            Limits::new()
                .with_max_nodes(u64::MAX)
                .with_max_storage_bytes(u64::MAX)
                .with_max_work(u64::MAX),
            CancelFlag::new(),
        )
    }

    fn weight(nodes: u64, bytes: u64) -> Value {
        let kind = KindDescriptor::extension("test-weight", 0x66, false).unwrap();
        let payload = Weight(Storage::new(nodes, bytes));
        Value::from_atom(kind, payload, &mut unlimited()).unwrap()
    }

    fn overflows(error: &Error, field: LimitField) {
        assert_eq!(limit_of(error), field);
        let amount = error.exceeded().unwrap().amount();
        assert_eq!(amount, LimitAmount::Bound(u64::MAX));
    }

    #[test]
    fn a_sum_beyond_u64_exceeds_every_limit() {
        // The last sum that fits, and the first one that does not.
        let fits = [weight(1, u64::MAX - 8)];
        assert_eq!(
            sequence_total(&fits, &mut unlimited()).unwrap(),
            Storage::new(2, u64::MAX)
        );
        for (nodes, bytes, field) in [
            (1, u64::MAX - 7, LimitField::StorageBytes),
            (u64::MAX, 1, LimitField::Nodes),
            (u64::MAX, u64::MAX, LimitField::Nodes),
        ] {
            let values = [weight(nodes, bytes)];
            let error = List::from_values(&values, &mut unlimited()).unwrap_err();
            overflows(&error, field);
            let error = Tuple::from_values(&values, &mut unlimited()).unwrap_err();
            overflows(&error, field);
        }
        // The byte of a key overflows the bytes that fit without it.
        let error = Map::from_entries(&[(MapKey::Bool(true), fits[0].clone())], &mut unlimited());
        overflows(&error.unwrap_err(), LimitField::StorageBytes);
        let named = [("a".to_owned(), fits[0].clone())];
        let error = Record::from_entries(&named, &mut unlimited());
        overflows(&error.unwrap_err(), LimitField::StorageBytes);
        // The traversal that computes the cached cost finds the overflow too.
        for (nodes, bytes, field) in [
            (1, u64::MAX, LimitField::StorageBytes),
            (u64::MAX, 1, LimitField::Nodes),
            (u64::MAX, u64::MAX, LimitField::Nodes),
        ] {
            let items = || vec![Tree::Atom(weight(nodes, bytes))];
            let error = Value::from_list(List(items()), &mut unlimited()).unwrap_err();
            overflows(&error, field);
            let map = Map {
                keys: vec![MapKey::Bool(true)],
                values: items(),
            };
            let error = Value::from_map(map, &mut unlimited()).unwrap_err();
            overflows(&error, field);
        }
    }

    // A function adds the costs of what it has captured by the same rule.
    #[test]
    fn a_function_beyond_u64_exceeds_every_limit() {
        for (nodes, bytes, field) in [
            (1, u64::MAX, LimitField::StorageBytes),
            (u64::MAX, 1, LimitField::Nodes),
            (u64::MAX, u64::MAX, LimitField::Nodes),
        ] {
            let captures = BTreeMap::from([("a".to_owned(), weight(nodes, bytes))]);
            let function = definition("fn f() = 1");
            let error = UserFunction::new(function, captures, &mut unlimited()).unwrap_err();
            overflows(&error, field);
        }
    }

    // A list or tuple around one atom of these costs is made from its stored
    // form, which charges its steps and not its cost.
    #[test]
    fn a_concatenation_beyond_u64_exceeds_every_limit() {
        let around = |nodes, bytes| [Tree::Atom(weight(nodes, bytes))].into();
        for (nodes, bytes, field) in [
            (u64::MAX - 1, 1, LimitField::Nodes),
            (1, u64::MAX - 8, LimitField::StorageBytes),
        ] {
            let small = Value::from_list(List(around(1, 1)), &mut unlimited()).unwrap();
            let large = Value::from_list(List(around(nodes, bytes)), &mut unlimited()).unwrap();
            for (left, right) in [(&large, &small), (&small, &large)] {
                let error = left.concatenate(right, &mut unlimited()).unwrap_err();
                overflows(&error, field);
            }
            let small = Value::from_tuple(Tuple(around(1, 1)), &mut unlimited()).unwrap();
            let large = Value::from_tuple(Tuple(around(nodes, bytes)), &mut unlimited()).unwrap();
            let error = large.concatenate(&small, &mut unlimited()).unwrap_err();
            overflows(&error, field);
            // The overhead of one container is subtracted before the sum, so
            // the cost of this concatenation fits, and its charge does not.
            let error = large.concatenate(&tuple(&[]), &mut unlimited());
            assert_eq!(limit_of(&error.unwrap_err()), LimitField::Work);
        }
    }
}

/// The cost of a value is computed when it is made and never again.
mod depth_independence {
    use super::values::{truth, wide};
    use super::*;

    /// A list that counts the calls of its cost function.
    #[derive(Clone, Debug)]
    struct Probe {
        list: List,
        calls: Rc<Cell<u64>>,
    }

    impl Collection for Probe {
        fn cost(&self, context: &mut Context) -> Result<CostSum> {
            self.calls.set(self.calls.get() + 1);
            self.list.cost(context)
        }

        fn equal(&self, other: &Self, context: &mut Context) -> Result<Truth> {
            self.list.equal(&other.list, context)
        }

        fn stored_equal(&self, other: &Self, context: &mut Context) -> Result<bool> {
            self.list.stored_equal(&other.list, context)
        }

        fn write_display(&self, out: &mut String, context: &mut Context) -> Result<()> {
            self.list.write_display(out, context)
        }
    }

    #[test]
    fn copies_and_comparisons_of_deep_lists_compute_no_cost() {
        const COPIES: u64 = 50;
        for depth in [4_u64, 64, 256] {
            let mut value = truth(Truth::True);
            for _ in 1..depth {
                value = super::values::list(&[value]);
            }
            let calls = Rc::new(Cell::new(0));
            let probe = Probe {
                list: List::from_values(&[value], &mut wide()).unwrap(),
                calls: Rc::clone(&calls),
            };
            let value = Value::from_collection(KIND_LIST, probe, &mut wide()).unwrap();
            assert_eq!(calls.get(), 1, "depth {depth}");
            let cost = Storage::new(depth + 1, 8 * depth + 1);
            assert_eq!(value.storage(), cost, "depth {depth}");

            calls.set(0);
            let mut copying = wide();
            let copies: Vec<Value> = (0..COPIES)
                .map(|_| value.clone_checked(&mut copying).unwrap())
                .collect();
            assert!(copies.iter().all(|copy| copy.storage() == cost));
            assert_eq!(copying.work_used(), COPIES, "depth {depth}");
            let mut comparing = wide();
            assert_eq!(
                value.equal(&copies[0], &mut comparing).unwrap(),
                Truth::True
            );
            // One unit for each of the two values, the list and its atom, and
            // two steps for each list; a traversal for the cost would add
            // two more steps for each list.
            assert_eq!(comparing.work_used(), 2 + 2 * depth, "depth {depth}");
            assert_eq!(calls.get(), 0, "depth {depth}");
        }
    }
}

/// Cancellation and deadlines inside the construction of keyed containers.
mod interruption {
    use super::values::string;
    use super::*;

    /// A probe that reports cancellation from its reading `at` on.
    #[derive(Clone)]
    pub(super) struct CancelAt {
        pub(super) readings: Arc<AtomicU64>,
        pub(super) at: u64,
    }

    impl CancelProbe for CancelAt {
        fn is_cancelled(&mut self) -> bool {
            self.readings.fetch_add(1, atomic::Ordering::Relaxed) + 1 >= self.at
        }

        fn fork(&self) -> Box<dyn CancelProbe> {
            Box::new(self.clone())
        }
    }

    /// A clock that advances by one at every reading.
    #[derive(Clone)]
    pub(super) struct Ticks(pub(super) u64);

    impl Clock for Ticks {
        fn now(&mut self) -> u64 {
            self.0 += 1;
            self.0
        }

        fn fork(&self) -> Box<dyn Clock> {
            Box::new(self.clone())
        }
    }

    const WIDTH: u64 = 4_000;

    fn limits() -> Limits {
        Limits::new()
            .with_max_nodes(10_000)
            .with_max_storage_bytes(1_000_000)
            .with_max_work(u64::MAX)
    }

    /// Builds the record or the map of `WIDTH` reversed keys.
    fn build_keyed(record: bool, context: &mut Context) -> Result<usize> {
        let empty = string("");
        let names = (0..WIDTH).rev().map(|i| format!("k{i:08}"));
        if record {
            let entries: Vec<(String, Value)> = names.map(|name| (name, empty.clone())).collect();
            Ok(Record::from_entries(&entries, context)?.len())
        } else {
            let entries: Vec<(MapKey, Value)> = names
                .map(|name| (MapKey::Text(name), empty.clone()))
                .collect();
            Ok(Map::from_entries(&entries, context)?.len())
        }
    }

    #[test]
    fn keyed_running_interruption_returns_no_value() {
        for record in [false, true] {
            // The readings of an undisturbed run, to interrupt it halfway.
            let readings = Arc::new(AtomicU64::new(0));
            let probe = |at| CancelAt {
                readings: Arc::clone(&readings),
                at,
            };
            let mut whole =
                Context::with_observers(limits(), Box::new(Ticks(0)), Box::new(probe(u64::MAX)));
            assert_eq!(build_keyed(record, &mut whole).unwrap(), WIDTH as usize);
            let polls = readings.swap(0, atomic::Ordering::Relaxed);

            let mut cancelled =
                Context::with_observers(limits(), Box::new(Ticks(0)), Box::new(probe(polls / 2)));
            let error = build_keyed(record, &mut cancelled).unwrap_err();
            assert_eq!(error.kind(), ErrorKind::Cancelled);
            assert!(cancelled.work_used() > WIDTH + 100);
            assert!(cancelled.work_used() < whole.work_used());
            assert_eq!(cancelled.retained(), Storage::ZERO);

            // The clock is read once for every window of small charges.
            let mut expiring =
                Context::with_observers(limits(), Box::new(Ticks(0)), Box::new(CancelFlag::new()))
                    .with_deadline(polls / 2 / u64::from(crate::context::POLL_WINDOW));
            let error = build_keyed(record, &mut expiring).unwrap_err();
            assert_eq!(error.kind(), ErrorKind::DeadlineExceeded);
            assert!(expiring.work_used() > WIDTH + 100);
            assert!(expiring.work_used() < whole.work_used());
            assert_eq!(expiring.retained(), Storage::ZERO);
        }
    }
}

/// The resource bounds of the constructions, reads, operations and displays of
/// collection values: exact limits, interruption at the charges, deadlines,
/// unchanged inputs, deep nesting and random requests.
mod resources {
    use super::incremental::generate_value;
    use super::interruption::{CancelAt, Ticks};
    use super::values::{display, list, map, number, record, string, truth, tuple, wide};
    use super::*;
    use crate::value::truth_from_bool;

    /// The temporary that every request below finds reserved.
    const HELD: Storage = Storage::new(2, 16);

    /// The operation of a request, over inputs that it borrows. An answer that
    /// is no value, such as a length or a display text, becomes a value outside
    /// the context of the request.
    type Run<'a> = &'a dyn Fn(&mut Context) -> Result<Value>;

    /// The value or the fault that a request ends with.
    type Expected = std::result::Result<Value, FaultKind>;

    /// The limit, beside the work, that the answer of a request has to meet.
    #[derive(Clone, Copy)]
    enum Bound {
        /// The nodes and bytes of the value.
        Storage,
        /// The bytes of the display text.
        Output,
        /// None, for a length, a truth value or a test.
        Free,
    }

    /// Generates one request and passes on its label, its end and its operation.
    type Generate = fn(&mut Sequence, &mut dyn FnMut(&str, Expected, Run<'_>));

    /// One request, with its inputs and independent copies of them.
    struct Request<'a> {
        label: String,
        run: Run<'a>,
        bound: Bound,
        expected: Expected,
        inputs: Vec<(Value, Value)>,
    }

    fn stored_equal(a: &Value, b: &Value) -> bool {
        a.storage() == b.storage() && a.stored_eq(b, &mut wide()).unwrap()
    }

    /// Limits that no request below reaches.
    fn roomy() -> Limits {
        Limits::new()
            .with_max_nodes(20_000)
            .with_max_storage_bytes(1_000_000)
            .with_max_work(u64::MAX)
    }

    /// A context whose probe cancels from its reading `at` on, and the count of
    /// the readings. Every charge reads the probe once.
    fn cancelling(limits: Limits, at: u64) -> (Context, Arc<AtomicU64>) {
        let readings = Arc::new(AtomicU64::new(0));
        let probe = CancelAt {
            readings: Arc::clone(&readings),
            at,
        };
        let context = Context::with_observers(limits, Box::new(Ticks(0)), Box::new(probe));
        (context, readings)
    }

    /// Runs `run` beside the reservation `HELD`, which it must leave as it is,
    /// also when it fails.
    fn beside(run: Run<'_>, context: &mut Context) -> Result<Value> {
        let held = context.reserve(HELD).unwrap();
        let result = run(context);
        assert_eq!(context.retained(), HELD);
        context.release(held);
        assert_eq!(context.retained(), Storage::ZERO);
        result
    }

    /// The charges to interrupt, of `charges` in all: every one, or for a long
    /// request the first and the last 64 and 64 evenly spaced ones between them.
    fn interrupted(charges: u64) -> Vec<u64> {
        if charges <= 4_096 {
            return (1..=charges).collect();
        }
        let spread = (0..64).map(|i| 65 + i * (charges - 128) / 64);
        (1..=64)
            .chain(spread)
            .chain(charges - 63..=charges)
            .collect()
    }

    /// Every charge of `charges`, however long the request is.
    fn every_charge(charges: u64) -> Vec<u64> {
        (1..=charges).collect()
    }

    impl Request<'_> {
        fn ends_as_expected(&self, result: &Result<Value>) {
            let label = &self.label;
            match (result, &self.expected) {
                (Ok(found), Ok(value)) => assert!(stored_equal(found, value), "{label}"),
                (Err(error), Err(kind)) => {
                    assert_eq!(error.kind(), ErrorKind::Fault(*kind), "{label}")
                }
                (found, _) => panic!("{label}: {found:?}"),
            }
        }

        /// The request passes with exactly the work and the storage that it needs
        /// and names the limit when it has one unit less; every interruption ends
        /// it as `Cancelled` or `DeadlineExceeded`. `points` chooses the charges to
        /// cancel at from their number, which is returned.
        fn check(&self, points: fn(u64) -> Vec<u64>) -> u64 {
            let label = &self.label;
            let (mut context, readings) = cancelling(roomy(), u64::MAX);
            self.ends_as_expected(&beside(self.run, &mut context));
            let charges = readings.load(atomic::Ordering::Relaxed);
            let work = context.work_used();
            assert!(charges > 0 && work >= charges, "{label}");

            let mut exact = Context::new(roomy().with_max_work(work), CancelFlag::new());
            self.ends_as_expected(&beside(self.run, &mut exact));
            assert_eq!(exact.work_used(), work, "{label}");
            self.is_limited(roomy().with_max_work(work - 1), LimitField::Work);
            if let (Bound::Output, Ok(value)) = (self.bound, &self.expected) {
                let bytes = value.as_text().unwrap().as_str().len() as u64;
                let limits = roomy().with_max_output_bytes(bytes);
                let mut exact = Context::new(limits, CancelFlag::new());
                self.ends_as_expected(&beside(self.run, &mut exact));
                assert_eq!(exact.output_used(), bytes, "{label}");
                self.is_limited(
                    limits.with_max_output_bytes(bytes - 1),
                    LimitField::OutputBytes,
                );
            }
            if let (Bound::Storage, Ok(value)) = (self.bound, &self.expected) {
                let nodes = value.storage().nodes + HELD.nodes;
                let bytes = value.storage().bytes + HELD.bytes;
                let limits = roomy().with_max_nodes(nodes).with_max_storage_bytes(bytes);
                let mut exact = Context::new(limits, CancelFlag::new());
                self.ends_as_expected(&beside(self.run, &mut exact));
                self.is_limited(limits.with_max_nodes(nodes - 1), LimitField::Nodes);
                self.is_limited(
                    limits.with_max_storage_bytes(bytes - 1),
                    LimitField::StorageBytes,
                );
            }

            for at in points(charges) {
                let (mut context, _) = cancelling(roomy(), at);
                let error = beside(self.run, &mut context).unwrap_err();
                assert_eq!(error.kind(), ErrorKind::Cancelled, "{label}, charge {at}");
            }
            // The first charge reads the clock, which is past the deadline.
            let mut expired =
                Context::with_observers(roomy(), Box::new(Ticks(5)), Box::new(CancelFlag::new()))
                    .with_deadline(1);
            let error = beside(self.run, &mut expired).unwrap_err();
            assert_eq!(error.kind(), ErrorKind::DeadlineExceeded, "{label}");

            for (input, snapshot) in &self.inputs {
                assert!(stored_equal(input, snapshot), "{label}: an input changed");
            }
            charges
        }

        /// Ends the request at every reading of the clock in turn, each time as
        /// `DeadlineExceeded`, and returns the number of the readings.
        fn expire(&self) -> u64 {
            let mut readings = 0;
            loop {
                let cancel = Box::new(CancelFlag::new());
                let mut context = Context::with_observers(roomy(), Box::new(Ticks(0)), cancel)
                    .with_deadline(readings + 1);
                match beside(self.run, &mut context) {
                    Err(error) => {
                        let label = &self.label;
                        assert_eq!(error.kind(), ErrorKind::DeadlineExceeded, "{label}");
                        readings += 1;
                    }
                    found => {
                        self.ends_as_expected(&found);
                        return readings;
                    }
                }
            }
        }

        fn is_limited(&self, limits: Limits, field: LimitField) {
            let mut context = Context::new(limits, CancelFlag::new());
            let error = beside(self.run, &mut context).unwrap_err();
            assert_eq!(error.kind(), ErrorKind::ResourceLimit, "{}", self.label);
            assert_eq!(limit_of(&error), field, "{}", self.label);
        }
    }

    /// Checks a request whose answer is a value, and returns the number of its
    /// charges.
    fn check(
        label: impl Into<String>,
        inputs: Vec<(Value, Value)>,
        expected: Expected,
        run: Run<'_>,
    ) -> u64 {
        check_at(interrupted, label, inputs, expected, run)
    }

    /// Checks a request whose answer is no value, at every one of its charges,
    /// and returns their number.
    fn check_answer(
        bound: Bound,
        label: impl Into<String>,
        inputs: Vec<(Value, Value)>,
        expected: Expected,
        run: Run<'_>,
    ) -> u64 {
        let request = Request {
            label: label.into(),
            run,
            bound,
            expected,
            inputs,
        };
        request.check(every_charge)
    }

    fn check_at(
        points: fn(u64) -> Vec<u64>,
        label: impl Into<String>,
        inputs: Vec<(Value, Value)>,
        expected: Expected,
        run: Run<'_>,
    ) -> u64 {
        let request = Request {
            label: label.into(),
            run,
            bound: Bound::Storage,
            expected,
            inputs,
        };
        request.check(points)
    }

    fn construct_text(source: &str, context: &mut Context) -> Result<Value> {
        Value::from_text(Text::new(source, context)?, context)
    }

    fn construct_list(items: &[Value], context: &mut Context) -> Result<Value> {
        Value::from_list(List::from_values(items, context)?, context)
    }

    fn construct_tuple(items: &[Value], context: &mut Context) -> Result<Value> {
        Value::from_tuple(Tuple::from_values(items, context)?, context)
    }

    fn construct_record(entries: &[(String, Value)], context: &mut Context) -> Result<Value> {
        Value::from_record(Record::from_entries(entries, context)?, context)
    }

    fn construct_map(entries: &[(MapKey, Value)], context: &mut Context) -> Result<Value> {
        Value::from_map(Map::from_entries(entries, context)?, context)
    }

    /// `count` lists or tuples nested around one truth value, built directly.
    fn nested(count: usize, tuples: bool) -> Value {
        let mut tree = Tree::Atom(truth(Truth::True));
        for _ in 1..count {
            let items = vec![tree];
            tree = if tuples {
                Tree::Tuple(items)
            } else {
                Tree::List(items)
            };
        }
        if tuples {
            Value::from_tuple(Tuple(vec![tree]), &mut wide()).unwrap()
        } else {
            Value::from_list(List(vec![tree]), &mut wide()).unwrap()
        }
    }

    #[test]
    fn a_string_is_constructed_within_its_exact_bounds() {
        let source = MIXED;
        assert_eq!((source.chars().count(), source.len()), (5, 11));
        check("a string", Vec::new(), Ok(string(source)), &|c| {
            construct_text(source, c)
        });
    }

    fn deep_sequences(depth: usize, points: fn(u64) -> Vec<u64>) {
        on_small_stack(move || {
            for tuples in [false, true] {
                let inner = [nested(depth - 1, tuples)];
                let snapshot = nested(depth - 1, tuples);
                let expected = nested(depth, tuples);
                assert_eq!(expected.storage().nodes, depth as u64 + 1);
                check_at(
                    points,
                    format!("{depth} levels, tuples {tuples}"),
                    vec![(inner[0].clone(), snapshot)],
                    Ok(expected),
                    &|c| {
                        if tuples {
                            construct_tuple(&inner, c)
                        } else {
                            construct_list(&inner, c)
                        }
                    },
                );
            }
        });
    }

    // Every charge is interrupted at 64 levels, and 192 of them at 8,191 levels,
    // the deepest nesting that the default node limit admits.
    #[test]
    fn deep_sequences_are_constructed_within_their_exact_bounds() {
        deep_sequences(64, interrupted);
        deep_sequences(8_191, interrupted);
    }

    #[test]
    #[ignore = "slow: 8191 levels cancelled at every one of 32765 charges"]
    fn the_deepest_sequences_are_cancelled_at_every_charge() {
        deep_sequences(8_191, every_charge);
    }

    /// A record and a map of `count` entries, whose keys come in descending order.
    fn wide_keyed_containers(count: i64, points: fn(u64) -> Vec<u64>) {
        let shared: Vec<(Value, Value)> = [Truth::False, Truth::True]
            .iter()
            .map(|value| (truth(*value), truth(*value)))
            .collect();
        let at = |n: i64| shared[n as usize % 2].0.clone();

        let names: Vec<(String, Value)> = (0..count)
            .rev()
            .map(|n| (format!("k{n:05}"), at(n)))
            .collect();
        let ascending: Vec<(&str, Value)> = names
            .iter()
            .rev()
            .map(|(name, value)| (name.as_str(), value.clone()))
            .collect();
        let expected = record(&ascending);
        assert_eq!(expected.as_record().unwrap().len() as i64, count);
        check_at(
            points,
            format!("a record of {count}"),
            shared.clone(),
            Ok(expected),
            &|c| construct_record(&names, c),
        );

        let entries: Vec<(MapKey, Value)> = (0..count)
            .rev()
            .map(|n| (MapKey::Integer(Integer::from(n)), at(n)))
            .collect();
        let ascending: Vec<(MapKey, Value)> = entries.iter().rev().cloned().collect();
        check_at(
            points,
            format!("a map of {count}"),
            shared.clone(),
            Ok(map(&ascending)),
            &|c| construct_map(&entries, c),
        );
    }

    // Every charge is interrupted for 40 entries, and 192 of them for 4,000.
    #[test]
    fn wide_keyed_containers_are_constructed_within_their_exact_bounds() {
        wide_keyed_containers(40, interrupted);
        wide_keyed_containers(4_000, interrupted);
    }

    #[test]
    #[ignore = "slow: 4000 entries cancelled at every one of about 90000 charges"]
    fn wide_keyed_containers_are_cancelled_at_every_charge() {
        wide_keyed_containers(4_000, every_charge);
    }

    fn nested_pair() -> Value {
        list(&[number(2), number(3)])
    }

    #[test]
    fn elements_are_read_within_their_exact_bounds() {
        let items = || [number(1), string("é"), nested_pair()];
        for (label, build) in [
            ("a list", list as fn(&[Value]) -> Value),
            ("a tuple", tuple),
        ] {
            let value = build(&items());
            for (position, expected) in [
                (0, Ok(number(1))),
                (2, Ok(nested_pair())),
                (3, Err(FaultKind::Unsupported)),
            ] {
                let inputs = vec![(value.clone(), build(&items()))];
                check(
                    format!("element {position} of {label}"),
                    inputs,
                    expected,
                    &|c| match value.as_list() {
                        Some(list) => list.get(position, c),
                        None => value.as_tuple().unwrap().get(position, c),
                    },
                );
            }
        }
    }

    #[test]
    fn values_of_keys_are_read_within_their_exact_bounds() {
        let value = sample_record();
        for (name, expected) in [
            ("a", Ok(number(1))),
            ("c", Ok(nested_pair())),
            ("d", Err(FaultKind::Unsupported)),
        ] {
            let inputs = vec![(value.clone(), sample_record())];
            check(format!("field {name}"), inputs, expected, &|c| {
                value.as_record().unwrap().get(name, c)
            });
        }

        let text = || MapKey::Text("c".to_owned());
        let value = sample_map();
        for (key, expected) in [
            (MapKey::Bool(true), Ok(number(1))),
            (text(), Ok(nested_pair())),
            (MapKey::Bool(false), Err(FaultKind::Unsupported)),
        ] {
            let inputs = vec![(value.clone(), sample_map())];
            check(format!("key {key:?}"), inputs, expected, &|c| {
                value.as_map().unwrap().get(&key, c)
            });
        }
    }

    /// An operation on all of a collection value.
    type Whole = fn(&Value, &mut Context) -> Result<Value>;

    /// A value of every kind of stored form, and `others` truth values.
    fn parts(others: usize) -> Vec<Value> {
        let mut parts = vec![
            number(1),
            string("é"),
            nested_pair(),
            tuple(&[number(4)]),
            record(&[("a", number(5))]),
            map(&[(MapKey::Bool(true), number(6))]),
        ];
        parts.resize(parts.len() + others, truth(Truth::True));
        parts
    }

    /// The list, the tuple, the record and the map of `parts(others)`.
    fn containers(others: usize) -> [Value; 4] {
        let parts = parts(others);
        let named = |(n, value): (usize, &Value)| (format!("k{n:03}"), value.clone());
        let fields: Vec<(String, Value)> = parts.iter().enumerate().map(named).collect();
        let keyed = |(n, value): (usize, &Value)| {
            let key = MapKey::Integer(Integer::from(n as i64));
            (key, value.clone())
        };
        let entries: Vec<(MapKey, Value)> = parts.iter().enumerate().map(keyed).collect();
        [
            list(&parts),
            tuple(&parts),
            construct_record(&fields, &mut wide()).unwrap(),
            map(&entries),
        ]
    }

    // What a read returns becomes a value outside the context of the request.
    // The read admits the cost of that value: of the container for `iter`, and
    // of a list, without the keys, for `values`. Rejects a read that admits
    // another cost or one element at a time, that returns the elements copied
    // before a failure, or that reports a limit or an interruption as another
    // error. The keys and the elements are traversed once each, at one unit for
    // every step, before the first copy, which takes at most 7 readings of the
    // clock with 200 more elements; the later deadlines pass between the copies.
    #[test]
    fn containers_are_read_within_their_exact_bounds() {
        const READS: [(&str, usize, Whole); 6] = [
            ("iter of a list", 0, |value, c| {
                let items: Vec<Value> = value.as_list().unwrap().iter(c)?.collect();
                Ok(list(&items))
            }),
            ("iter of a tuple", 1, |value, c| {
                let items: Vec<Value> = value.as_tuple().unwrap().iter(c)?.collect();
                Ok(tuple(&items))
            }),
            ("iter of a record", 2, |value, c| {
                let fields: Vec<(String, Value)> = value.as_record().unwrap().iter(c)?.collect();
                construct_record(&fields, &mut wide())
            }),
            ("iter of a map", 3, |value, c| {
                let entries: Vec<(MapKey, Value)> = value.as_map().unwrap().iter(c)?.collect();
                Ok(map(&entries))
            }),
            ("values of a record", 2, |value, c| {
                Ok(list(&value.as_record().unwrap().values(c)?))
            }),
            ("values of a map", 3, |value, c| {
                Ok(list(&value.as_map().unwrap().values(c)?))
            }),
        ];
        for others in [0, 200] {
            let (values, copies) = (containers(others), containers(others));
            for (label, at, read) in READS {
                let of_values = label.starts_with("values");
                let request = Request {
                    label: format!("{label}, {others} more"),
                    run: &|c| read(&values[at], c),
                    bound: Bound::Storage,
                    expected: Ok(copies[if of_values { 0 } else { at }].clone()),
                    inputs: vec![(values[at].clone(), copies[at].clone())],
                };
                assert!(request.expire() > others as u64 / 20, "{label}");
                request.check(interrupted);
            }
        }
    }

    /// Checks one constructor each for a string, a list, a tuple, a record and a
    /// map. It is given a value of that kind and makes an equal one.
    fn constructors(cases: [(&str, Whole); 5]) {
        let build = || {
            let [list, tuple, record, map] = containers(0);
            [string("é"), list, tuple, record, map]
        };
        for (((label, construct), value), copy) in cases.into_iter().zip(build()).zip(build()) {
            let inputs = vec![(value.clone(), copy.clone())];
            check(label, inputs, Ok(copy), &|c| construct(&value, c));
        }
    }

    // The parts are read and the payload becomes a value outside the context of
    // the request, so the limits and the interruptions meet only the
    // construction of the payload. With one unit of work less, `construct_text`
    // and its like fail only when the payload becomes a value.
    #[test]
    fn payloads_are_constructed_within_their_exact_bounds() {
        constructors([
            ("Text::new", |value, c| {
                let text = Text::new(value.as_text().unwrap().as_str(), c)?;
                Value::from_text(text, &mut wide())
            }),
            ("List::from_values", |value, c| {
                let items = value.as_list().unwrap().iter(&mut wide())?;
                let list = List::from_values(&items.collect::<Vec<_>>(), c)?;
                Value::from_list(list, &mut wide())
            }),
            ("Tuple::from_values", |value, c| {
                let items = value.as_tuple().unwrap().iter(&mut wide())?;
                let tuple = Tuple::from_values(&items.collect::<Vec<_>>(), c)?;
                Value::from_tuple(tuple, &mut wide())
            }),
            ("Record::from_entries", |value, c| {
                let entries = value.as_record().unwrap().iter(&mut wide())?;
                let record = Record::from_entries(&entries.collect::<Vec<_>>(), c)?;
                Value::from_record(record, &mut wide())
            }),
            ("Map::from_entries", |value, c| {
                let entries = value.as_map().unwrap().iter(&mut wide())?;
                let map = Map::from_entries(&entries.collect::<Vec<_>>(), c)?;
                Value::from_map(map, &mut wide())
            }),
        ]);
    }

    // The payload is made outside the context of the request, so the limits and
    // the interruptions meet only the construction of the value.
    #[test]
    fn payloads_become_values_within_their_exact_bounds() {
        constructors([
            ("from_text", |value, c| {
                Value::from_text(value.as_text().unwrap().clone(), c)
            }),
            ("from_list", |value, c| {
                Value::from_list(value.as_list().unwrap().clone(), c)
            }),
            ("from_tuple", |value, c| {
                Value::from_tuple(value.as_tuple().unwrap().clone(), c)
            }),
            ("from_record", |value, c| {
                Value::from_record(value.as_record().unwrap().clone(), c)
            }),
            ("from_map", |value, c| {
                Value::from_map(value.as_map().unwrap().clone(), c)
            }),
        ]);
    }

    /// A string of characters of one to four bytes.
    const MIXED: &str = "aé中😀b";

    fn five() -> [Value; 5] {
        [number(1), string("é"), nested_pair(), number(4), number(5)]
    }

    fn sample_record() -> Value {
        record(&[("a", number(1)), ("b", string("é")), ("c", nested_pair())])
    }

    fn sample_map() -> Value {
        map(&[
            (MapKey::Bool(true), number(1)),
            (MapKey::Integer(Integer::from(2_i64)), string("é")),
            (MapKey::Text("c".to_owned()), nested_pair()),
        ])
    }

    /// A list that holds a value of every collection kind.
    fn every_kind() -> Value {
        let pair = tuple(&[number(1), truth(Truth::True)]);
        list(&[string(MIXED), pair, sample_record(), sample_map()])
    }

    // The representative requests below also have a fixed number of charges, so
    // that a charge which is left out is found: the bounds that `check` tries
    // are measured, and would follow it.
    #[test]
    fn lengths_are_counted_within_their_exact_bounds() {
        for (build, length, charges) in [
            ((|| string(MIXED)) as fn() -> Value, 5, 11),
            (sample_map, 3, 1),
        ] {
            let value = build();
            let inputs = vec![(value.clone(), build())];
            let expected = Ok(number(length));
            let found = check_answer(Bound::Free, "a length", inputs, expected, &|c| {
                Ok(number(value.length(c)? as i64))
            });
            assert_eq!(found, charges, "the length {length}");
        }
    }

    #[test]
    fn elements_of_values_are_read_within_their_exact_bounds() {
        for (build, expected, charges, refused) in [
            ((|| string(MIXED)) as fn() -> Value, string("中"), 37, 12),
            (|| list(&five()), nested_pair(), 14, 1),
            (|| tuple(&five()), nested_pair(), 14, 1),
        ] {
            let value = build();
            for (position, expected, charges) in [
                (2, Ok(expected), charges),
                (5, Err(FaultKind::Unsupported), refused),
            ] {
                let label = format!("element {position} of {}", value.kind_name());
                let inputs = vec![(value.clone(), build())];
                let found = check(&label, inputs, expected, &|c| value.element(position, c));
                assert_eq!(found, charges, "{label}");
            }
        }
    }

    #[test]
    fn nested_values_are_compared_within_their_exact_bounds() {
        let (value, copy) = (every_kind(), every_kind());
        let inputs = vec![(value.clone(), every_kind()), (copy.clone(), every_kind())];
        let expected = Ok(truth(Truth::True));
        let charges = check_answer(Bound::Free, "an equality", inputs, expected, &|c| {
            Ok(truth(value.equal(&copy, c)?))
        });
        // One for the lists, 22 steps over the elements and the ends, one for
        // each of the 6 keys and 3 strings, one for the truth value and three
        // for each of the 7 numbers: the value, the terms and the numbers.
        assert_eq!(charges, 54);
    }

    #[test]
    fn fields_and_entries_are_found_within_their_exact_bounds() {
        let missing = || Err(FaultKind::Unsupported);
        let (fields, entries) = (sample_record(), sample_map());
        for (name, expected, charges) in [("c", Ok(nested_pair()), 16), ("d", missing(), 3)] {
            let inputs = vec![(fields.clone(), sample_record())];
            let found = check(format!("field {name}"), inputs, expected, &|c| {
                fields.field(name, c)
            });
            assert_eq!(found, charges, "field {name}");
        }
        let text = MapKey::Text("c".to_owned());
        for (key, expected, charges) in [
            (text, Ok(nested_pair()), 16),
            (MapKey::Bool(false), missing(), 3),
        ] {
            let inputs = vec![(entries.clone(), sample_map())];
            let found = check(format!("lookup of {key:?}"), inputs, expected, &|c| {
                entries.lookup(&key, c)
            });
            assert_eq!(found, charges, "lookup of {key:?}");
        }
        let three = MapKey::Integer(Integer::from(3_i64));
        for (key, present) in [(MapKey::Bool(true), true), (three, false)] {
            let label = format!("membership of {key:?}");
            let inputs = vec![(entries.clone(), sample_map())];
            let expected = Ok(truth(truth_from_bool(present)));
            let charges = check_answer(Bound::Free, &label, inputs, expected, &|c| {
                Ok(truth(truth_from_bool(entries.contains_key(&key, c)?)))
            });
            assert_eq!(charges, 3, "{label}");
        }
    }

    // A failed display returns the error alone, so no part of the text.
    #[test]
    fn displays_are_written_within_their_exact_bounds() {
        let escapes = || string("q\"b\\n\nr\rt\tc\u{1}d\u{7f}e\u{85}é😀");
        for (build, bytes, charges) in [
            (escapes as fn() -> Value, 43, 20),
            (|| list(&five()), 31, 31),
            (|| tuple(&five()), 32, 31),
            (sample_record, 36, 29),
            (sample_map, 38, 31),
            (every_kind, 113, 86),
        ] {
            let value = build();
            let text = display(&value);
            assert_eq!(text.len(), bytes, "{text}");
            let inputs = vec![(value.clone(), build())];
            let expected = Ok(string(&text));
            let found = check_answer(Bound::Output, &text, inputs, expected, &|c| {
                Ok(string(&value.display(c)?))
            });
            assert_eq!(found, charges, "{text}");
        }
    }

    #[test]
    fn slices_are_made_within_their_exact_bounds() {
        for (label, build, expected, charges, refused) in [
            (
                "a string",
                (&|| string(MIXED)) as &dyn Fn() -> Value,
                string("é中😀"),
                41,
                12,
            ),
            ("a list", &|| list(&five()), list(&five()[1..4]), 28, 1),
            ("a tuple", &|| tuple(&five()), tuple(&five()[1..4]), 28, 1),
        ] {
            let value = build();
            for (lo, hi, expected, charges) in [
                (1, 4, Ok(expected), charges),
                (0, 6, Err(FaultKind::Unsupported), refused),
                (3, 2, Err(FaultKind::InvalidInterval), refused),
            ] {
                let label = format!("{lo}..{hi} of {label}");
                let inputs = vec![(value.clone(), build())];
                let found = check(&label, inputs, expected, &|c| value.slice(lo, hi, c));
                assert_eq!(found, charges, "{label}");
            }
        }
    }

    #[test]
    fn concatenations_are_made_within_their_exact_bounds() {
        let left = || [number(1), number(2), number(3)];
        let right = || [string("é"), list(&[number(4)]), number(5)];
        let both = [left(), right()].concat();
        type Pair<'a> = &'a dyn Fn() -> (Value, Value);
        for (label, build, expected, charges) in [
            (
                "strings",
                (&|| (string("aé"), string("中😀"))) as Pair<'_>,
                string("aé中😀"),
                5,
            ),
            (
                "lists",
                &|| (list(&left()), list(&right())),
                list(&both),
                22,
            ),
            (
                "tuples",
                &|| (tuple(&left()), tuple(&right())),
                tuple(&both),
                22,
            ),
        ] {
            let (a, b) = build();
            let (first, second) = build();
            let inputs = vec![(a.clone(), first), (b.clone(), second)];
            let found = check(label, inputs, Ok(expected), &|c| a.concatenate(&b, c));
            assert_eq!(found, charges, "{label}");
        }
    }

    /// A request over generated parts, and the value or the fault that plain
    /// vectors give for it.
    fn random_request(sequence: &mut Sequence, run: &mut dyn FnMut(&str, Expected, Run<'_>)) {
        const NAMES: [&str; 6] = ["a", "b", "b1", "_c", "1x", ""];
        let length = sequence.index(5);
        let parts: Vec<Value> = (0..length).map(|_| generate_value(sequence, 2)).collect();
        let ordered = sequence.next_in(0, 1) == 0;
        let build = if ordered { list } else { tuple };
        match sequence.next_in(0, 7) {
            0 => run("a sequence", Ok(build(&parts)), &|c| {
                if ordered {
                    construct_list(&parts, c)
                } else {
                    construct_tuple(&parts, c)
                }
            }),
            1 => {
                let entries: Vec<(String, Value)> = parts
                    .into_iter()
                    .map(|value| ((*sequence.pick(&NAMES)).to_owned(), value))
                    .collect();
                let mut sorted: Vec<(&str, Value)> = entries
                    .iter()
                    .map(|(name, value)| (name.as_str(), value.clone()))
                    .collect();
                sorted.sort_by_key(|(name, _)| *name);
                let valid = sorted.iter().all(|(name, _)| !["1x", ""].contains(name))
                    && sorted.windows(2).all(|pair| pair[0].0 != pair[1].0);
                let expected = if valid {
                    Ok(record(&sorted))
                } else {
                    Err(FaultKind::InvalidBinding)
                };
                run("a record", expected, &|c| construct_record(&entries, c));
            }
            2 => {
                let entries: Vec<(MapKey, Value)> = parts
                    .into_iter()
                    .map(|value| {
                        let number = sequence.next_in(-3, 3);
                        let key = match sequence.next_in(0, 2) {
                            0 => MapKey::Bool(number > 0),
                            1 => MapKey::Integer(Integer::from(number)),
                            _ => MapKey::Text(number.to_string()),
                        };
                        (key, value)
                    })
                    .collect();
                let wanted = MapKey::Integer(Integer::from(sequence.next_in(-3, 3)));
                let repeated = entries
                    .iter()
                    .enumerate()
                    .any(|(at, entry)| entries[..at].iter().any(|other| other.0 == entry.0));
                if repeated {
                    let expected = Err(FaultKind::InvalidBinding);
                    run("a map", expected, &|c| construct_map(&entries, c));
                    return;
                }
                let value = map(&entries);
                if ordered {
                    run("a map", Ok(value), &|c| construct_map(&entries, c));
                    return;
                }
                let found = entries.iter().find(|(key, _)| *key == wanted);
                let expected = match found {
                    Some((_, value)) => Ok(value.clone()),
                    None => Err(FaultKind::Unsupported),
                };
                run("a lookup", expected, &|c| {
                    value.as_map().unwrap().get(&wanted, c)
                });
            }
            3 => {
                let value = build(&parts);
                let position = sequence.index(length + 2);
                let expected = parts.get(position).cloned().ok_or(FaultKind::Unsupported);
                run("an element", expected, &|c| match value.as_list() {
                    Some(list) => list.get(position, c),
                    None => value.as_tuple().unwrap().get(position, c),
                });
            }
            4 => {
                let (lo, hi) = (sequence.index(length + 2), sequence.index(length + 2));
                let kind = if hi > length {
                    Some(FaultKind::Unsupported)
                } else if lo > hi {
                    Some(FaultKind::InvalidInterval)
                } else {
                    None
                };
                let characters: Vec<char> = "é中a😀".chars().take(length).collect();
                let strings = sequence.next_in(0, 2) == 0;
                let source: String = characters.iter().collect();
                let value = if strings {
                    string(&source)
                } else {
                    build(&parts)
                };
                let expected = match kind {
                    Some(kind) => Err(kind),
                    None if strings => Ok(string(&characters[lo..hi].iter().collect::<String>())),
                    None => Ok(build(&parts[lo..hi])),
                };
                run("a slice", expected, &|c| value.slice(lo, hi, c));
            }
            5 => {
                let source: String = (0..length)
                    .map(|_| *sequence.pick(&['a', 'é', '中', '😀']))
                    .collect();
                let expected = Ok(string(&source));
                run("a string", expected, &|c| construct_text(&source, c));
            }
            6 => {
                let names = &["_c", "a", "b", "b1"][..length];
                let entries: Vec<(&str, Value)> = names.iter().copied().zip(parts).collect();
                let value = record(&entries);
                let wanted = *sequence.pick(&NAMES);
                let expected = match entries.iter().find(|(name, _)| *name == wanted) {
                    Some((_, value)) => Ok(value.clone()),
                    None => Err(FaultKind::Unsupported),
                };
                run("a field", expected, &|c| {
                    value.as_record().unwrap().get(wanted, c)
                });
            }
            _ => {
                let at = sequence.index(length + 1);
                let (left, right) = (build(&parts[..at]), build(&parts[at..]));
                run("a concatenation", Ok(build(&parts)), &|c| {
                    left.concatenate(&right, c)
                });
            }
        }
    }

    // Every request runs with room to spare, where plain vectors decide its
    // result, then under random limits and an interruption, where it ends with the
    // same result or with the error of the request that stopped it, and then with
    // room again, where its unchanged inputs give the same result. Finds a panic,
    // a result that depends on the limits, a limit or an interruption that is
    // reported as another error, and a failure that changes its inputs.
    fn check_random_requests(seed: u64, request: Generate) {
        let mut sequence = Sequence::new(seed);
        let mut ends = [0_u32; 4];
        for index in 0..256 {
            let mut draws = [0_i64; 4];
            for draw in &mut draws {
                *draw = sequence.next_in(0, 99);
            }
            request(&mut sequence, &mut |label, expected, run| {
                case(format!("request {index}, {label}"), || {
                    let request = Request {
                        label: format!("request {index}, {label}"),
                        run,
                        bound: Bound::Free,
                        expected,
                        inputs: Vec::new(),
                    };
                    let (mut context, readings) = cancelling(roomy(), u64::MAX);
                    request.ends_as_expected(&beside(run, &mut context));
                    let part = |whole: u64, percent: i64| whole * percent as u64 / 50;
                    let charges = readings.load(atomic::Ordering::Relaxed);
                    let cost = match &request.expected {
                        Ok(value) => value.storage(),
                        Err(_) => container(),
                    };
                    let tight = Limits::new()
                        .with_max_work(part(context.work_used(), draws[0]))
                        .with_max_nodes(HELD.nodes + part(cost.nodes, 25 + draws[1]))
                        .with_max_storage_bytes(HELD.bytes + part(cost.bytes, 25 + draws[2]))
                        .with_max_output_bytes(part(context.output_used(), 25 + draws[1]));
                    let (mut context, _) = cancelling(tight, 1 + part(charges, draws[3]));
                    let result = beside(run, &mut context);
                    match result.as_ref().map_err(Error::kind) {
                        Err(ErrorKind::ResourceLimit) => {
                            ends[0] += 1;
                            assert!(matches!(
                                limit_of(result.as_ref().unwrap_err()),
                                LimitField::Work
                                    | LimitField::Nodes
                                    | LimitField::StorageBytes
                                    | LimitField::OutputBytes
                            ));
                        }
                        Err(ErrorKind::Cancelled) => ends[1] += 1,
                        Err(_) => {
                            ends[2] += 1;
                            request.ends_as_expected(&result);
                        }
                        Ok(_) => {
                            ends[3] += 1;
                            request.ends_as_expected(&result);
                        }
                    }
                    let mut context = Context::new(roomy(), CancelFlag::new());
                    request.ends_as_expected(&beside(run, &mut context));
                });
            });
        }
        assert!(ends.iter().all(|count| *count >= 10), "{ends:?}");
    }

    #[test]
    fn random_requests_end_with_their_value_or_a_listed_error() {
        check_random_requests(0xC011_0013, random_request);
    }

    /// An independent model of a value, with the entries of records and maps in
    /// the order of their keys. Its functions recurse: the values are shallow.
    #[derive(Clone, Debug, PartialEq)]
    enum Plain {
        Number(i64),
        Text(Vec<char>),
        List(Vec<Plain>),
        Tuple(Vec<Plain>),
        Record(Vec<(&'static str, Plain)>),
        Map(Vec<(MapKey, Plain)>),
    }

    const FIELDS: [&str; 4] = ["_c", "a", "b", "b1"];

    /// Keys of the three kinds in increasing order, with their display.
    fn plain_keys() -> [(MapKey, &'static str); 5] {
        let text = |text: &str| MapKey::Text(text.to_owned());
        [
            (MapKey::Bool(false), "false"),
            (MapKey::Bool(true), "true"),
            (MapKey::Integer(Integer::from(-7_i64)), "-7"),
            (text("\t"), "\"\\t\""),
            (text("é"), "\"é\""),
        ]
    }

    impl Plain {
        /// A value of the kind that `kind` counts, from a number to a map.
        fn generate(sequence: &mut Sequence, kind: usize, depth: u32) -> Self {
            const CHARACTERS: [char; 8] = ['a', '"', '\\', '\n', '\u{1}', '\u{85}', 'é', '😀'];
            let length = sequence.index(5);
            if kind == 0 {
                return Plain::Number(sequence.next_in(-3, 3));
            }
            if kind == 1 {
                return Plain::Text((0..length).map(|_| *sequence.pick(&CHARACTERS)).collect());
            }
            let kinds = if depth == 0 { 2 } else { 6 };
            let mut part = || {
                let kind = sequence.index(kinds);
                Plain::generate(sequence, kind, depth.saturating_sub(1))
            };
            match kind {
                2 => Plain::List((0..length).map(|_| part()).collect()),
                3 => Plain::Tuple((0..length).map(|_| part()).collect()),
                4 => Plain::Record(
                    FIELDS[..length]
                        .iter()
                        .map(|name| (*name, part()))
                        .collect(),
                ),
                _ => {
                    let keys = plain_keys().into_iter().take(length);
                    Plain::Map(keys.map(|(key, _)| (key, part())).collect())
                }
            }
        }

        fn value(&self) -> Value {
            let values = |parts: &[Plain]| parts.iter().map(Plain::value).collect::<Vec<_>>();
            match self {
                Plain::Number(n) => number(*n),
                Plain::Text(text) => string(&text.iter().collect::<String>()),
                Plain::List(parts) => list(&values(parts)),
                Plain::Tuple(parts) => tuple(&values(parts)),
                Plain::Record(fields) => {
                    let fields = fields.iter().map(|(name, part)| (*name, part.value()));
                    record(&fields.collect::<Vec<_>>())
                }
                Plain::Map(entries) => {
                    let entries = entries
                        .iter()
                        .map(|(key, part)| (key.clone(), part.value()));
                    map(&entries.collect::<Vec<_>>())
                }
            }
        }

        fn show(&self) -> String {
            let shown = |parts: &[Plain]| {
                let parts: Vec<String> = parts.iter().map(Plain::show).collect();
                parts.join(", ")
            };
            match self {
                Plain::Number(n) => n.to_string(),
                Plain::Text(text) => {
                    let text: String = text.iter().collect();
                    let text = text.replace('\\', "\\\\").replace('"', "\\\"");
                    let text = text.replace('\n', "\\n").replace('\u{1}', "\\u{1}");
                    format!("\"{}\"", text.replace('\u{85}', "\\u{85}"))
                }
                Plain::List(parts) => format!("list({})", shown(parts)),
                Plain::Tuple(parts) => format!("tuple({})", shown(parts)),
                Plain::Record(fields) => {
                    let show = |(name, part): &(&str, Plain)| format!("{name}: {}", part.show());
                    let fields: Vec<String> = fields.iter().map(show).collect();
                    format!("record({})", fields.join(", "))
                }
                Plain::Map(entries) => {
                    let show = |(key, part): &(MapKey, Plain)| {
                        let keys = plain_keys();
                        let (_, name) = keys.iter().find(|(other, _)| other == key).unwrap();
                        format!("{name}: {}", part.show())
                    };
                    let entries: Vec<String> = entries.iter().map(show).collect();
                    format!("map({})", entries.join(", "))
                }
            }
        }

        /// The number of parts, or `None` for a number.
        fn length(&self) -> Option<usize> {
            match self {
                Plain::Number(_) => None,
                Plain::Text(text) => Some(text.len()),
                Plain::List(parts) | Plain::Tuple(parts) => Some(parts.len()),
                Plain::Record(fields) => Some(fields.len()),
                Plain::Map(entries) => Some(entries.len()),
            }
        }

        /// The part of a string, list or tuple at the positions `lo..hi`.
        fn range(&self, lo: usize, hi: usize) -> std::result::Result<Plain, FaultKind> {
            let length = match self {
                Plain::Text(_) | Plain::List(_) | Plain::Tuple(_) => self.length().unwrap(),
                _ => return Err(FaultKind::Unsupported),
            };
            if hi > length {
                return Err(FaultKind::Unsupported);
            }
            if lo > hi {
                return Err(FaultKind::InvalidInterval);
            }
            Ok(match self {
                Plain::Text(text) => Plain::Text(text[lo..hi].to_vec()),
                Plain::List(parts) => Plain::List(parts[lo..hi].to_vec()),
                Plain::Tuple(parts) => Plain::Tuple(parts[lo..hi].to_vec()),
                other => other.clone(),
            })
        }
    }

    /// One of the eight operations or the display, on generated operands of a
    /// kind that it takes or, one time in eight, of any kind, and the answer or
    /// the fault that the model gives for it.
    fn random_operation(sequence: &mut Sequence, run: &mut dyn FnMut(&str, Expected, Run<'_>)) {
        let choice = sequence.index(9);
        let taken: &[usize] = match choice {
            1..=3 => &[1, 2, 3],
            5 => &[4],
            6 | 7 => &[5],
            _ => &[0, 1, 2, 3, 4, 5],
        };
        let any = sequence.index(8) == 0;
        let kind = *sequence.pick(if any { &[0, 1, 2, 3, 4, 5] } else { taken });
        let plain = Plain::generate(sequence, kind, 2);
        let value = plain.value();
        let positions = plain.length().unwrap_or(0) + 2;
        let (lo, hi) = (sequence.index(positions), sequence.index(positions));
        let answer = |plain: Plain| plain.value();
        match choice {
            0 => {
                let length = plain.length().map(|length| number(length as i64));
                run("a length", length.ok_or(FaultKind::Unsupported), &|c| {
                    Ok(number(value.length(c)? as i64))
                });
            }
            1 => {
                let element = match plain.range(lo, lo + 1) {
                    Ok(Plain::List(parts) | Plain::Tuple(parts)) => Ok(parts[0].value()),
                    other => other.map(answer),
                };
                run("an element", element, &|c| value.element(lo, c));
            }
            2 => run("a slice", plain.range(lo, hi).map(answer), &|c| {
                value.slice(lo, hi, c)
            }),
            3 => {
                let kind = if any { sequence.index(6) } else { kind };
                let other = Plain::generate(sequence, kind, 1);
                let right = other.value();
                let joined = match (plain, other) {
                    (Plain::Text(a), Plain::Text(b)) => Ok(Plain::Text([a, b].concat())),
                    (Plain::List(a), Plain::List(b)) => Ok(Plain::List([a, b].concat())),
                    (Plain::Tuple(a), Plain::Tuple(b)) => Ok(Plain::Tuple([a, b].concat())),
                    _ => Err(FaultKind::Unsupported),
                };
                run("a concatenation", joined.map(answer), &|c| {
                    value.concatenate(&right, c)
                });
            }
            4 => {
                let other = if any {
                    Plain::generate(sequence, kind, 1)
                } else {
                    plain.clone()
                };
                let right = other.value();
                let equal = truth(truth_from_bool(plain == other));
                run("an equality", Ok(equal), &|c| {
                    Ok(truth(value.equal(&right, c)?))
                });
            }
            5 => {
                let name = *sequence.pick(&FIELDS);
                let field = match &plain {
                    Plain::Record(fields) => fields.iter().find(|(other, _)| *other == name),
                    _ => None,
                };
                let field = field.map(|(_, part)| part.value());
                run("a field", field.ok_or(FaultKind::Unsupported), &|c| {
                    value.field(name, c)
                });
            }
            6 | 7 => {
                let (key, _) = sequence.pick(&plain_keys()).clone();
                let found = match &plain {
                    Plain::Map(entries) => Ok(entries.iter().find(|(other, _)| *other == key)),
                    _ => Err(FaultKind::Unsupported),
                };
                if choice == 6 {
                    let part = found.and_then(|entry| entry.ok_or(FaultKind::Unsupported));
                    run("a lookup", part.map(|(_, part)| part.value()), &|c| {
                        value.lookup(&key, c)
                    });
                } else {
                    let present = found.map(|entry| truth(truth_from_bool(entry.is_some())));
                    run("a membership", present, &|c| {
                        Ok(truth(truth_from_bool(value.contains_key(&key, c)?)))
                    });
                }
            }
            _ => run("a display", Ok(string(&plain.show())), &|c| {
                Ok(string(&value.display(c)?))
            }),
        }
    }

    // The operations through the methods of `Value`, checked as above against a
    // model that shares no code with them.
    #[test]
    fn random_operations_agree_with_a_plain_model() {
        check_random_requests(0xC011_0014, random_operation);
    }
}
