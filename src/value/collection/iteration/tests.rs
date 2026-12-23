//! Tests of iterators: the stages that the constructors store, their refusals,
//! the costs and the forecasts, the equality, the display and the release of
//! nested iterators, and the resource bounds of each. The arithmetic of
//! enumerations is tested in `enumeration`.

use std::rc::Rc;
use std::slice;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use super::enumeration::EnumerationKind;
use super::graph::with_work_peak;
use super::{IteratorForecast, IteratorValue, Node, Stage, admit_stage, grow, zip_forecast};
use crate::context::{CancelFlag, CancelProbe, Clock, Storage, StorageCost};
use crate::number::{Integer, Rational};
use crate::term::Term;
use crate::value::{List, Map, MapKey, Record, Text, Tuple, Value};
use crate::{
    Context, Error, ErrorKind, FaultKind, LimitAmount, LimitField, LimitId, Limits, Result, Truth,
};

/// Limits that no request below reaches.
fn roomy() -> Limits {
    Limits::new()
        .with_max_nodes(1_000_000)
        .with_max_storage_bytes(10_000_000)
        .with_max_work(1_000_000_000)
}

fn wide() -> Context {
    Context::new(roomy(), CancelFlag::new())
}

fn integer(n: i64) -> Integer {
    Integer::from(n)
}

fn number(n: i64) -> Value {
    let term = Term::number(Rational::from(n), &mut wide()).unwrap();
    Value::from_term(term, &mut wide()).unwrap()
}

fn truth(value: bool) -> Value {
    Value::from_truth(crate::value::truth_from_bool(value), &mut wide()).unwrap()
}

fn text(text: &str) -> Value {
    Value::from_text(Text::new(text, &mut wide()).unwrap(), &mut wide()).unwrap()
}

fn list_of(items: &[Value]) -> Value {
    let list = List::from_values(items, &mut wide()).unwrap();
    Value::from_list(list, &mut wide()).unwrap()
}

fn tuple_of(items: &[Value]) -> Value {
    let tuple = Tuple::from_values(items, &mut wide()).unwrap();
    Value::from_tuple(tuple, &mut wide()).unwrap()
}

fn record_of(key: &str, value: &Value) -> Value {
    let entries = [(key.to_owned(), value.clone())];
    let record = Record::from_entries(&entries, &mut wide()).unwrap();
    Value::from_record(record, &mut wide()).unwrap()
}

fn map_of(key: i64, value: &Value) -> Value {
    let entries = [(MapKey::Integer(integer(key)), value.clone())];
    let map = Map::from_entries(&entries, &mut wide()).unwrap();
    Value::from_map(map, &mut wide()).unwrap()
}

fn range(start: i64, end: i64, step: i64) -> IteratorValue {
    IteratorValue::range(integer(start), integer(end), integer(step), &mut wide()).unwrap()
}

fn counter(start: i64, step: i64) -> IteratorValue {
    IteratorValue::counter(integer(start), integer(step), &mut wide()).unwrap()
}

fn repeat(value: &Value) -> IteratorValue {
    IteratorValue::repeat(value, &mut wide()).unwrap()
}

fn elements(value: &Value) -> IteratorValue {
    IteratorValue::list(value, &mut wide()).unwrap()
}

fn zip(left: &IteratorValue, right: &IteratorValue) -> IteratorValue {
    left.zip(right, &mut wide()).unwrap()
}

/// `iterator` as a value.
fn valued(iterator: IteratorValue) -> Value {
    Value::from_iterator(iterator, &mut wide()).unwrap()
}

/// The zip of `left` and `right` in the state in which the left side has
/// yielded `value` and the right side has not answered yet. No constructor
/// makes this state; a step does.
fn waiting(left: &IteratorValue, right: &IteratorValue, value: &Value) -> IteratorValue {
    let context = &mut wide();
    let forecast = zip_forecast(left.forecast(), right.forecast(), true, context).unwrap();
    let sides = grow(left.root.cost, right.root.cost, context).unwrap();
    let held = grow(sides, value.storage(), context).unwrap();
    let cost = admit_stage(&forecast, held, context).unwrap();
    let stage = Stage::Zip {
        left: left.root.clone(),
        right: right.root.clone(),
        pending: Some(value.clone()),
    };
    IteratorValue::new(stage, cost, forecast)
}

fn list(items: &[i64]) -> Value {
    let items: Vec<Value> = items.iter().map(|n| number(*n)).collect();
    list_of(&items)
}

/// The list of the numbers from 1 to `n`.
fn first(n: i64) -> Value {
    list(&(1..=n).collect::<Vec<_>>())
}

/// The field of `Limits` that `error` names.
fn limit_of(error: &Error) -> LimitField {
    match error.exceeded().expect("a limit error").id() {
        LimitId::Field(field) => *field,
        other => panic!("{other:?}"),
    }
}

/// The numbers of the list `value`.
fn numbers(value: &Value) -> String {
    let items = value.as_list().expect("a list").iter(&mut wide()).unwrap();
    let texts: Vec<String> = items
        .map(|item| {
            let term = item.as_term().expect("a term");
            term.as_number().expect("a number").to_string()
        })
        .collect();
    format!("({})", texts.join(" "))
}

/// Every field of the root stage. A retained value is a list of numbers.
fn stored(iterator: &IteratorValue) -> String {
    fields(&iterator.root.stage)
}

fn fields(stage: &Stage) -> String {
    match stage {
        Stage::Range { next, end, step } => format!("range {next} {end} {step}"),
        Stage::Count { next, step } => format!("count {next} {step}"),
        Stage::Repeat(value) => format!("repeat {}", numbers(value)),
        Stage::List { source, position } => format!("list {} at {position}", numbers(source)),
        Stage::Zip {
            left,
            right,
            pending,
        } => {
            let (left, right) = (fields(&left.stage), fields(&right.stage));
            format!("zip [{left}] [{right}], {}", pending.is_some())
        }
        Stage::Enumeration {
            kind,
            sources,
            lengths,
            k,
            positions,
            done,
        } => {
            let name = match kind {
                EnumerationKind::Product => "product",
                EnumerationKind::Permutation => "permutation",
                EnumerationKind::Combination => "combination",
            };
            let sources: Vec<String> = sources.iter().map(numbers).collect();
            let sources = sources.join(" ");
            format!("{name} [{sources}] {lengths:?}, {k} at {positions:?}, {done}")
        }
    }
}

fn exactly(count: u64) -> IteratorForecast {
    IteratorForecast::Exact(Integer::from(count))
}

/// A constructor with fixed arguments.
type Construct = Box<dyn Fn(&mut Context) -> Result<IteratorValue>>;

/// One input of each constructor, and a range whose forecast takes two bytes,
/// with the stage that it stores, its forecast, the cost of the whole iterator
/// and the work of its construction. The work is worked out by hand: one unit
/// for the call, the nodes and the bytes of the iterator, and what the comment
/// at the row adds.
fn inputs() -> Vec<(
    &'static str,
    Construct,
    &'static str,
    IteratorForecast,
    Storage,
    u64,
)> {
    // The sources are made here, so that a request pays for its iterator only.
    // A number from 1 to 5 costs one node and five to seven bytes, and a list
    // (1, 8) more than its elements.
    let pair = first(2);
    let triple = first(3);
    let numbers = first(5);
    let four = first(4);
    let pair_and_triple = [pair.clone(), triple.clone()];
    let (left, right) = (range(0, 3, 1), elements(&triple));
    vec![
        (
            "range(-5, 5, 4)",
            Box::new(|c| IteratorValue::range(integer(-5), integer(5), integer(4), c)),
            "range -5 5 4",
            exactly(3),
            Storage::new(5, 24 + 1 + 3 * 7),
            // A comparison, two differences, two absolute values, a quotient.
            1 + 6 + (5 + 46),
        ),
        (
            "range(0, 256, 1)",
            Box::new(|c| IteratorValue::range(integer(0), integer(256), integer(1), c)),
            "range 0 256 1",
            exactly(256),
            Storage::new(5, 24 + 2 + 4 + 13 + 5),
            1 + 6 + (5 + 48),
        ),
        (
            "counter(0, 1)",
            Box::new(|c| IteratorValue::counter(integer(0), integer(1), c)),
            "count 0 1",
            IteratorForecast::Never,
            Storage::new(4, 24 + 4 + 5),
            1 + (4 + 33),
        ),
        (
            "repeat(list(1, 2))",
            Box::new(move |c| IteratorValue::repeat(&pair, c)),
            "repeat (1 2)",
            IteratorForecast::Never,
            Storage::new(2 + 3, 24 + 8 + 5 + 6),
            1 + (5 + 43),
        ),
        (
            "list(list(1, 2, 3))",
            Box::new(move |c| IteratorValue::list(&triple, c)),
            "list (1 2 3) at 0",
            exactly(3),
            Storage::new(2 + 4, 24 + 1 + 8 + 5 + 6 + 6),
            1 + (6 + 50),
        ),
        (
            "zip(range(0, 3, 1), list(1, 2, 3))",
            Box::new(move |c| left.zip(&right, c)),
            "zip [range 0 3 1] [list (1 2 3) at 0], false",
            exactly(3),
            Storage::new(2 + 4 + 5, 24 + 1 + (17 + 4 + 6 + 5) + (17 + 25)),
            // A comparison of the forecasts and a copy of the smaller one.
            1 + (1 + 1) + (11 + 99),
        ),
        (
            "product(2 elements, 3 elements)",
            Box::new(move |c| IteratorValue::product(&pair_and_triple, c)),
            "product [(1 2) (1 2 3)] [2, 3], 0 at [0, 0], false",
            exactly(6),
            Storage::new(2 + 3 + 4, 24 + 1 + 4 * 8 + 19 + 25),
            // Two sources in each of four loops, which look for an empty one,
            // read the lengths, add the costs and copy the sources; the count
            // and the first positions as in `enumeration`.
            1 + 4 * 2 + (1 + 3 + 3 + 2) + (1 + 3 + 18 + 3) + (9 + 101),
        ),
        (
            "permutations(4 elements, 2)",
            Box::new(move |c| IteratorValue::permutations(&four, 2, c)),
            "permutation [(1 2 3 4)] [4], 2 at [0, 1], false",
            exactly(12),
            Storage::new(2 + 5, 24 + 1 + 3 * 8 + 25 + 7),
            // One source in three loops, the count and the first positions.
            1 + 3 + (1 + 3 + 2) + (1 + 18 + 3) + (7 + 81),
        ),
        (
            "combinations(5 elements, 2)",
            Box::new(move |c| IteratorValue::combinations(&numbers, 2, c)),
            "combination [(1 2 3 4 5)] [5], 2 at [0, 1], false",
            exactly(10),
            Storage::new(2 + 6, 24 + 1 + 3 * 8 + 25 + 7 + 7),
            // As for the permutations, with two steps of the greatest common
            // divisor, a quotient and a product for each factor of the count.
            1 + 3 + (1 + 3 + 2 * 4) + (1 + 18 + 3) + (8 + 88),
        ),
    ]
}

#[test]
fn constructors_store_the_first_state_with_its_forecast_and_cost() {
    for (label, construct, stage, forecast, storage, _) in inputs() {
        let iterator = construct(&mut wide()).unwrap();
        assert_eq!(stored(&iterator), stage, "{label}");
        assert_eq!(iterator.forecast(), &forecast, "{label}");
        assert_eq!(iterator.storage(), storage, "{label}");
    }
}

#[test]
fn ranges_forecast_the_integers_before_their_end() {
    for start in -4..=4 {
        for end in -4..=4 {
            for step in [-7, -3, -2, -1, 1, 2, 3, 7] {
                let mut next = start;
                let mut count = 0;
                while (step > 0 && next < end) || (step < 0 && next > end) {
                    next += step;
                    count += 1;
                }
                let range =
                    IteratorValue::range(integer(start), integer(end), integer(step), &mut wide())
                        .unwrap();
                assert_eq!(range.forecast(), &exactly(count), "{start} {end} {step}");
                assert_eq!(stored(&range), format!("range {start} {end} {step}"));
            }
        }
    }
    // The distance has one bit more than the bounds may have.
    let limits = roomy().with_max_integer_bits(3);
    let mut context = Context::new(limits, CancelFlag::new());
    let range = IteratorValue::range(integer(-7), integer(7), integer(1), &mut context).unwrap();
    assert_eq!(range.forecast(), &exactly(14));
}

#[test]
fn zero_steps_and_values_that_are_no_list_are_refused() {
    for result in [
        IteratorValue::range(integer(0), integer(1), integer(0), &mut wide()),
        IteratorValue::counter(integer(0), integer(0), &mut wide()),
    ] {
        assert_eq!(
            result.unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::InvalidInterval)
        );
    }

    let truth = Value::from_truth(Truth::True, &mut wide()).unwrap();
    // The kinds of all sources are read before an empty one ends the product.
    let sources = [first(0), truth.clone()];
    for result in [
        IteratorValue::list(&truth, &mut wide()),
        IteratorValue::product(&sources, &mut wide()),
        IteratorValue::permutations(&truth, 1, &mut wide()),
        IteratorValue::combinations(&truth, 1, &mut wide()),
    ] {
        assert_eq!(
            result.unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::Unsupported)
        );
    }

    // The bits of an argument are checked before a step of zero is refused.
    let limits = roomy().with_max_integer_bits(3);
    for result in [
        IteratorValue::range(integer(8), integer(0), integer(0), &mut tight(limits)),
        IteratorValue::range(integer(0), integer(8), integer(0), &mut tight(limits)),
        IteratorValue::range(integer(0), integer(0), integer(8), &mut tight(limits)),
        IteratorValue::counter(integer(8), integer(0), &mut tight(limits)),
        IteratorValue::counter(integer(0), integer(8), &mut tight(limits)),
    ] {
        assert_eq!(limit_of(&result.unwrap_err()), LimitField::IntegerBits);
    }
}

fn tight(limits: Limits) -> Context {
    Context::new(limits, CancelFlag::new())
}

#[test]
fn choices_of_no_positions_are_the_product_without_factors() {
    let source = first(3);
    let empty = "product [] [], 0 at [], false";
    for iterator in [
        IteratorValue::permutations(&source, 0, &mut wide()).unwrap(),
        IteratorValue::combinations(&source, 0, &mut wide()).unwrap(),
        IteratorValue::permutations(&first(0), 0, &mut wide()).unwrap(),
        IteratorValue::combinations(&first(0), 0, &mut wide()).unwrap(),
        IteratorValue::product(&[], &mut wide()).unwrap(),
    ] {
        assert_eq!(stored(&iterator), empty);
        assert_eq!(iterator.forecast(), &exactly(1));
        assert_eq!(iterator.storage(), Storage::new(2, 25));
    }

    for result in [
        IteratorValue::permutations(&number(1), 0, &mut wide()),
        IteratorValue::combinations(&number(1), 0, &mut wide()),
    ] {
        assert_eq!(
            result.unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::Unsupported)
        );
    }

    let product = IteratorValue::product(&[first(2), first(1)], &mut wide()).unwrap();
    assert_eq!(
        stored(&product),
        "product [(1 2) (1)] [2, 1], 0 at [0, 0], false"
    );
}

#[test]
fn enumerations_without_a_choice_are_the_empty_list() {
    for iterator in [
        IteratorValue::permutations(&first(2), 3, &mut wide()).unwrap(),
        IteratorValue::combinations(&first(2), usize::MAX, &mut wide()).unwrap(),
        IteratorValue::product(&[first(2), first(0), first(3)], &mut wide()).unwrap(),
    ] {
        assert_eq!(stored(&iterator), "list () at 0");
        assert_eq!(iterator.forecast(), &exactly(0));
        assert_eq!(iterator.storage(), Storage::new(3, 32));
    }
}

#[test]
fn wide_graph_revalidation_does_not_preallocate_an_uncharged_worklist() {
    let sources: Vec<Value> = (0..40).map(|_| list(&[1])).collect();
    let mut context = tight(Limits::new().with_max_storage_bytes(100));
    let error = IteratorValue::product(&sources, &mut context).unwrap_err();
    assert_eq!(limit_of(&error), LimitField::StorageBytes);
}

#[test]
fn range_retained_number_lower_bound_precedes_large_forecast_arithmetic() {
    let large = integer(1).shl_bits(20_000);
    // The work suffices for the first charge and not for the arithmetic of the
    // count, which would name the work.
    let limits = Limits::new()
        .with_max_integer_bits(30_000)
        .with_max_work(1)
        .with_max_storage_bytes(64);
    let mut context = tight(limits);
    let error =
        IteratorValue::range(large.clone().negated(), large, integer(1), &mut context).unwrap_err();
    assert_eq!(limit_of(&error), LimitField::StorageBytes);
    assert_eq!(context.work_used(), 1);
}

/// A probe that reports cancellation from its reading `at` on. Every charge
/// reads the probe once.
#[derive(Clone)]
struct CancelAt {
    readings: Arc<AtomicU64>,
    at: u64,
}

impl CancelProbe for CancelAt {
    fn is_cancelled(&mut self) -> bool {
        self.readings.fetch_add(1, Ordering::Relaxed) + 1 >= self.at
    }

    fn fork(&self) -> Box<dyn CancelProbe> {
        Box::new(self.clone())
    }
}

/// A clock that advances by one at every reading.
#[derive(Clone)]
struct Ticks(u64);

impl Clock for Ticks {
    fn now(&mut self) -> u64 {
        self.0 += 1;
        self.0
    }

    fn fork(&self) -> Box<dyn Clock> {
        Box::new(self.clone())
    }
}

/// The temporary that every request below finds reserved.
const HELD: Storage = Storage::new(2, 16);

/// Runs `run` beside the reservation `HELD`, which it must leave as it is, also
/// when it fails.
fn beside<T>(run: impl Fn(&mut Context) -> Result<T>, context: &mut Context) -> Result<T> {
    let held = context.reserve(HELD).unwrap();
    let result = run(context);
    assert_eq!(context.retained(), HELD);
    context.release(held);
    assert_eq!(context.retained(), Storage::ZERO);
    result
}

/// `run` passes with exactly the work `work` and names the limit when it has
/// one unit less; cancelled at any of its charges, or past its deadline, it
/// returns the error alone.
fn needs_work<T: std::fmt::Debug>(label: &str, work: u64, run: impl Fn(&mut Context) -> Result<T>) {
    let readings = Arc::new(AtomicU64::new(0));
    let cancelling = |at| {
        let probe = CancelAt {
            readings: Arc::clone(&readings),
            at,
        };
        Context::with_observers(roomy(), Box::new(Ticks(0)), Box::new(probe))
    };
    let mut whole = cancelling(u64::MAX);
    beside(&run, &mut whole).unwrap();
    let charges = readings.swap(0, Ordering::Relaxed);
    assert_eq!(whole.work_used(), work, "{label}");

    let mut exact = tight(roomy().with_max_work(work));
    beside(&run, &mut exact).unwrap();
    assert_eq!(exact.work_used(), work, "{label}");
    let error = beside(&run, &mut tight(roomy().with_max_work(work - 1))).unwrap_err();
    assert_eq!(limit_of(&error), LimitField::Work, "{label}");

    for at in 1..=charges {
        readings.store(0, Ordering::Relaxed);
        let error = beside(&run, &mut cancelling(at)).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Cancelled, "{label}, charge {at}");
    }
    // The first charge reads the clock, which is past the deadline.
    let mut expired =
        Context::with_observers(roomy(), Box::new(Ticks(5)), Box::new(CancelFlag::new()))
            .with_deadline(1);
    let error = beside(&run, &mut expired).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::DeadlineExceeded, "{label}");
}

/// `run` passes beside `HELD` with exactly the storage `storage` of its result
/// and names the limit when it has one node or one byte less.
fn needs_storage<T: std::fmt::Debug>(
    label: &str,
    storage: Storage,
    run: impl Fn(&mut Context) -> Result<T>,
) {
    let nodes = storage.nodes + HELD.nodes;
    let bytes = storage.bytes + HELD.bytes;
    let limits = roomy().with_max_nodes(nodes).with_max_storage_bytes(bytes);
    beside(&run, &mut tight(limits)).unwrap();
    for (limits, field) in [
        (limits.with_max_nodes(nodes - 1), LimitField::Nodes),
        (
            limits.with_max_storage_bytes(bytes - 1),
            LimitField::StorageBytes,
        ),
    ] {
        let error = beside(&run, &mut tight(limits)).unwrap_err();
        assert_eq!(limit_of(&error), field, "{label}");
    }
}

/// Every constructor passes with exactly the work and the storage of its row
/// and names the limit when it has one unit less. A failure leaves the
/// arguments as they were, so the last run stores the same stage.
#[test]
fn iterators_are_built_within_their_exact_bounds() {
    for (label, construct, stage, _, storage, work) in inputs() {
        needs_work(label, work, &construct);
        needs_storage(label, storage, &construct);
        assert_eq!(stored(&construct(&mut wide()).unwrap()), stage, "{label}");
    }
}

/// `iterator`, whose root nothing else holds, with its stage changed to a
/// state that no constructor makes.
fn changed(mut iterator: IteratorValue, change: impl FnOnce(&mut Stage)) -> IteratorValue {
    change(&mut Rc::get_mut(&mut iterator.root).unwrap().stage);
    iterator
}

/// `iterator` over a list, moved to `position`.
fn moved_to(iterator: IteratorValue, to: usize) -> IteratorValue {
    changed(iterator, |stage| match stage {
        Stage::List { position, .. } => *position = to,
        _ => panic!("not a list"),
    })
}

/// An enumeration, moved to the positions `to`, and finished if `over`.
fn placed_at(iterator: IteratorValue, to: &[usize], over: bool) -> IteratorValue {
    changed(iterator, |stage| match stage {
        Stage::Enumeration {
            positions, done, ..
        } => {
            *positions = to.to_vec();
            *done = over;
        }
        _ => panic!("not an enumeration"),
    })
}

fn product(sources: &[Value]) -> IteratorValue {
    IteratorValue::product(sources, &mut wide()).unwrap()
}

fn permutations(source: &Value, k: usize) -> IteratorValue {
    IteratorValue::permutations(source, k, &mut wide()).unwrap()
}

fn combinations(source: &Value, k: usize) -> IteratorValue {
    IteratorValue::combinations(source, k, &mut wide()).unwrap()
}

// ---------------------------------------------------------------------------
// Costs and forecasts

/// The cost of an iterator without its own `(1, 8)`, by the formulas of the
/// contract and by native recursion over the stages.
fn formula(node: &Node) -> Storage {
    let own = match &node.forecast {
        IteratorForecast::Exact(count) => 16 + count.bits().div_ceil(8),
        IteratorForecast::Unknown | IteratorForecast::Never => 16,
    };
    let number = |n: &Integer| Storage::new(1, n.bits() + 4);
    let parts = match &node.stage {
        Stage::Range { next, end, step } => vec![number(next), number(end), number(step)],
        Stage::Count { next, step } => vec![number(next), number(step)],
        Stage::Repeat(value) | Stage::List { source: value, .. } => vec![value.storage()],
        Stage::Zip {
            left,
            right,
            pending,
        } => {
            let waiting = pending.as_ref().map(StorageCost::storage);
            [formula(left), formula(right)]
                .into_iter()
                .chain(waiting)
                .collect()
        }
        Stage::Enumeration {
            sources, positions, ..
        } => {
            let words = (positions.len() + sources.len()) as u64;
            std::iter::once(Storage::new(0, 8 * words))
                .chain(sources.iter().map(StorageCost::storage))
                .collect()
        }
    };
    parts
        .into_iter()
        .fold(Storage::new(1, own), Storage::saturating_add)
}

/// The costs are worked out by hand from the formulas: (1, 8) for the
/// iterator, (1, 16) and the bytes of the forecast for every stage, one node
/// and the bits plus four for an integer, eight bytes for every position and
/// every source of an enumeration, and the cost of every value held.
#[test]
fn iterator_costs_follow_the_formula_and_each_limit_is_exact() {
    let yes = truth(true);
    let (one, two, three) = (
        list_of(slice::from_ref(&yes)),
        list_of(&[yes.clone(), yes.clone()]),
        list_of(&[yes.clone(), yes.clone(), yes.clone()]),
    );
    let short = range(0, 2, 1);
    let long = range(0, 256, 1);
    let always = counter(0, 1);
    let pairs = zip(&long, &always);
    for (label, iterator, nodes, bytes) in [
        ("range(0, 2, 1)", short.clone(), 5, 24 + 1 + 4 + 6 + 5),
        ("range(0, 256, 1)", long.clone(), 5, 24 + 2 + 4 + 13 + 5),
        ("an empty range", range(0, 0, 1), 5, 24 + 4 + 4 + 5),
        ("counter(-8, 3)", counter(-8, 3), 4, 24 + 8 + 6),
        ("repeat a string", repeat(&text("é")), 3, 24 + 10),
        ("the empty list", elements(&list_of(&[])), 3, 24 + 8),
        ("a list of three", elements(&three), 2 + 4, 24 + 1 + 11),
        // The stage (1, 16) with two bytes for 256, and both sides.
        (
            "range and counter",
            pairs.clone(),
            1 + 1 + 4 + 3,
            26 + 40 + 25,
        ),
        (
            "two counters",
            zip(&always, &always),
            1 + 1 + 3 + 3,
            24 + 25 + 25,
        ),
        (
            "a nested zip",
            zip(&short, &pairs),
            2 + 4 + 8,
            24 + 1 + 32 + 83,
        ),
        // The left side has yielded the last of its 256, which still waits.
        (
            "a waiting element",
            waiting(&range(256, 256, 1), &long, &yes),
            1 + 1 + 4 + 4 + 1,
            24 + 1 + (16 + 13 + 13 + 5) + 40 + 1,
        ),
        (
            "a product",
            product(&[one, two]),
            2 + 2 + 3,
            25 + 32 + 9 + 10,
        ),
        ("permutations", permutations(&three, 2), 2 + 4, 25 + 24 + 11),
        ("combinations", combinations(&three, 2), 2 + 4, 25 + 24 + 11),
        ("no positions", combinations(&three, 0), 2, 25),
    ] {
        let storage = Storage::new(nodes, bytes);
        assert_eq!(iterator.storage(), storage, "{label}");
        let computed = formula(&iterator.root).saturating_add(Storage::new(1, 8));
        assert_eq!(computed, storage, "{label}");
        let value = valued(iterator.clone());
        assert_eq!(value.storage(), storage, "{label}");
        assert_eq!(
            repeat(&value).storage(),
            storage.saturating_add(Storage::new(2, 24))
        );

        let make = |c: &mut Context| Value::from_iterator(iterator.clone(), c);
        needs_work(label, 1, make);
        needs_storage(label, storage, make);
    }
}

/// The cost of the two sides is checked before the cost of the stage is added,
/// so the error names the limit that the sides exceed; a cost beyond `u64::MAX`
/// exceeds every limit.
#[test]
fn a_zip_names_the_first_limit_that_its_cost_exceeds() {
    let side = counter(0, 1);
    let refused = |nodes, bytes| {
        let limits = roomy().with_max_nodes(nodes).with_max_storage_bytes(bytes);
        limit_of(&side.zip(&side, &mut tight(limits)).unwrap_err())
    };
    // The sides cost (3, 25) each, and the whole iterator (8, 74).
    assert_eq!(refused(5, 74), LimitField::Nodes);
    assert_eq!(refused(6, 49), LimitField::StorageBytes);
    assert_eq!(refused(6, 50), LimitField::Nodes);
    assert_eq!(refused(8, 73), LimitField::StorageBytes);

    // Both sides count, also when they are one node, so 58 zips of an iterator
    // with itself cost 41 * 2^58 - 16 bytes beside the envelope.
    let unlimited = || {
        let limits = Limits::new()
            .with_max_nodes(u64::MAX)
            .with_max_storage_bytes(u64::MAX)
            .with_max_work(u64::MAX);
        tight(limits)
    };
    let mut iterator = side.clone();
    for _ in 0..58 {
        iterator = iterator.zip(&iterator, &mut unlimited()).unwrap();
    }
    assert_eq!(
        iterator.storage(),
        Storage::new(4 << 58, (41 << 58) - 16 + 8)
    );
    let error = iterator.zip(&iterator, &mut unlimited()).unwrap_err();
    assert_eq!(limit_of(&error), LimitField::StorageBytes);
    let amount = error.exceeded().unwrap().amount();
    assert_eq!(amount, LimitAmount::Bound(u64::MAX));
}

#[test]
fn a_zip_forecasts_the_side_that_ends_first() {
    let never = IteratorForecast::Never;
    let unknown = IteratorForecast::Unknown;
    // The two sides, the forecast and its work without and with an element of
    // the left side that waits: one unit for the sum and one for a comparison
    // of two numbers, and the bytes of the number that is copied.
    for (left, right, plain, work, waiting, more) in [
        (exactly(3), exactly(5), exactly(3), 2, exactly(4), 3),
        (exactly(5), exactly(3), exactly(3), 2, exactly(3), 3),
        (exactly(255), exactly(255), exactly(255), 2, exactly(255), 3),
        (exactly(255), exactly(256), exactly(255), 2, exactly(256), 4),
        (exactly(0), exactly(1), exactly(0), 1, exactly(1), 3),
        (exactly(4), never.clone(), exactly(4), 1, exactly(5), 2),
        (never.clone(), exactly(4), exactly(4), 1, exactly(4), 1),
        (
            never.clone(),
            never.clone(),
            never.clone(),
            0,
            never.clone(),
            0,
        ),
        (
            exactly(0),
            unknown.clone(),
            exactly(0),
            0,
            unknown.clone(),
            1,
        ),
        (
            exactly(1),
            unknown.clone(),
            unknown.clone(),
            0,
            unknown.clone(),
            1,
        ),
        (unknown.clone(), exactly(0), exactly(0), 0, exactly(0), 0),
        (
            unknown.clone(),
            exactly(1),
            unknown.clone(),
            0,
            unknown.clone(),
            0,
        ),
        (
            never.clone(),
            unknown.clone(),
            unknown.clone(),
            0,
            unknown.clone(),
            0,
        ),
        (unknown.clone(), never, unknown.clone(), 0, unknown, 0),
    ] {
        for (pending, forecast, work) in [(false, plain, work), (true, waiting, more)] {
            let mut context = wide();
            let found = zip_forecast(&left, &right, pending, &mut context).unwrap();
            assert_eq!(found, forecast, "{left:?}, {right:?}, {pending}");
            assert_eq!(context.work_used(), work, "{left:?}, {right:?}, {pending}");
        }
    }
}

#[test]
fn the_forecast_is_checked_without_a_charge() {
    let refused = |iterator: &IteratorValue, limits: Limits, held: Storage| {
        let mut context = tight(limits);
        let _held = context.reserve(held).unwrap();
        let error = iterator.preflight(&context).unwrap_err();
        limit_of(&error)
    };
    // The list of five elements costs at least six nodes and eight bytes.
    let five = range(0, 5, 1);
    for held in [Storage::ZERO, HELD] {
        let (nodes, bytes) = (6 + held.nodes, 8 + held.bytes);
        let limits = roomy().with_max_nodes(nodes).with_max_storage_bytes(bytes);
        let flag = CancelFlag::new();
        let mut context = Context::new(limits, flag.clone());
        let _held = context.reserve(held).unwrap();
        five.preflight(&context).unwrap();
        // It reads no cancellation either, and changes nothing.
        flag.cancel();
        five.preflight(&context).unwrap();
        assert_eq!(context.work_used(), 0);
        assert_eq!(context.retained(), held);

        let fewer_nodes = limits.with_max_nodes(nodes - 1);
        let fewer_bytes = limits.with_max_storage_bytes(bytes - 1);
        assert_eq!(refused(&five, fewer_nodes, held), LimitField::Nodes);
        assert_eq!(refused(&five, fewer_bytes, held), LimitField::StorageBytes);
        let fewer = fewer_nodes.with_max_storage_bytes(bytes - 1);
        assert_eq!(refused(&five, fewer, held), LimitField::Nodes);
    }

    // No limit admits an endless iterator or a list beyond the machine's words.
    let unlimited = Limits::new()
        .with_max_nodes(u64::MAX)
        .with_max_storage_bytes(u64::MAX);
    let beyond = integer(1).shl_bits(64);
    let up_to =
        |end: Integer| IteratorValue::range(integer(0), end, integer(1), &mut wide()).unwrap();
    for iterator in [
        counter(0, 1),
        repeat(&number(1)),
        up_to(beyond.clone()),
        up_to(Integer::from(u64::MAX)),
    ] {
        assert_eq!(
            refused(&iterator, unlimited, Storage::ZERO),
            LimitField::Nodes
        );
    }
    up_to(Integer::from(u64::MAX - 1))
        .preflight(&tight(unlimited))
        .unwrap();

    // An unknown number may be zero, so only the empty list is certain.
    let stage = Stage::Count {
        next: integer(0),
        step: integer(1),
    };
    let unknown = IteratorValue::new(stage, Storage::new(3, 25), IteratorForecast::Unknown);
    let limits = roomy().with_max_nodes(1).with_max_storage_bytes(8);
    unknown.preflight(&tight(limits)).unwrap();
    assert_eq!(
        refused(&unknown, limits.with_max_nodes(0), Storage::ZERO),
        LimitField::Nodes
    );
}

// ---------------------------------------------------------------------------
// Equality

/// One iterator for each stored form, built anew by every call. Some yield the
/// same sequence, as the empty ones and the two ranges of 0 and 2 do.
fn forms() -> Vec<IteratorValue> {
    let one = number(1);
    let pair_and_triple = [first(2), first(3)];
    let pairs = || product(&pair_and_triple);
    let side = || range(0, 1, 1);
    vec![
        range(0, 0, 1),
        range(1, 0, 1),
        range(0, 0, 2),
        range(0, 3, 2),
        range(0, 4, 2),
        counter(0, 1),
        counter(1, 1),
        counter(0, 2),
        repeat(&one),
        repeat(&number(2)),
        repeat(&truth(true)),
        repeat(&text("a")),
        repeat(&text("b")),
        repeat(&list_of(&[])),
        repeat(&list(&[1])),
        repeat(&list(&[1, 1])),
        repeat(&list_of(&[text("1")])),
        repeat(&list_of(&[list(&[1])])),
        repeat(&list_of(&[tuple_of(&[number(1)])])),
        repeat(&list_of(&[record_of("a", &one)])),
        repeat(&list_of(&[record_of("b", &one)])),
        repeat(&list_of(&[map_of(1, &one)])),
        repeat(&list_of(&[map_of(2, &one)])),
        repeat(&tuple_of(&[number(1)])),
        repeat(&record_of("a", &one)),
        repeat(&record_of("b", &one)),
        repeat(&record_of("a", &number(2))),
        repeat(&map_of(1, &one)),
        repeat(&map_of(2, &one)),
        repeat(&map_of(1, &number(2))),
        repeat(&valued(repeat(&one))),
        elements(&first(0)),
        elements(&first(2)),
        elements(&first(3)),
        moved_to(elements(&first(3)), 1),
        pairs(),
        placed_at(pairs(), &[0, 1], false),
        placed_at(pairs(), &[1, 2], false),
        placed_at(pairs(), &[1, 2], true),
        product(&[first(2), first(4)]),
        product(&[first(2), first(3), first(1)]),
        product(&[]),
        permutations(&first(3), 2),
        combinations(&first(3), 2),
        permutations(&first(3), 1),
        product(&[first(3)]),
        zip(&side(), &counter(0, 1)),
        zip(&counter(0, 1), &side()),
        zip(&side(), &counter(0, 2)),
        waiting(&side(), &counter(0, 1), &one),
        waiting(&side(), &counter(0, 1), &number(2)),
        zip(&zip(&side(), &side()), &side()),
        zip(&side(), &zip(&side(), &side())),
    ]
}

#[test]
fn equal_iterators_compare_by_their_stored_forms() {
    let context = &mut wide();
    let left: Vec<Value> = forms().into_iter().map(valued).collect();
    let right: Vec<Value> = forms().into_iter().map(valued).collect();
    for (i, a) in left.iter().enumerate() {
        for (j, b) in right.iter().enumerate() {
            let expected = if i == j { Truth::True } else { Truth::Unknown };
            assert_eq!(a.stored_eq(b, context).unwrap(), i == j, "{i}, {j}");
            assert_eq!(a.equal(b, context).unwrap(), expected, "{i}, {j}");
        }
        // The answer is the same inside a container, beside equal elements.
        let (own, other) = (list_of(slice::from_ref(a)), list_of(&[right[i].clone()]));
        assert_eq!(own.equal(&other, context).unwrap(), Truth::True, "{i}");
        let other = list_of(&[right[(i + 1) % right.len()].clone()]);
        assert_eq!(own.equal(&other, context).unwrap(), Truth::Unknown, "{i}");
        assert!(!own.stored_eq(&other, context).unwrap(), "{i}");
        // A value of another kind is no iterator.
        assert_eq!(a.equal(&number(1), context).unwrap(), Truth::False, "{i}");
        assert!(!a.stored_eq(&number(1), context).unwrap(), "{i}");
    }

    // The stored form decides, also when it holds an undecided truth value.
    let unknown = || {
        let value = Value::from_truth(Truth::Unknown, &mut wide()).unwrap();
        valued(repeat(&value))
    };
    let answer = unknown().equal(&unknown(), context).unwrap();
    assert_eq!(answer, Truth::True);
}

/// The work of a comparison, worked out by hand: one unit for the values, one
/// for each node, integer and position, one for each element of a container or
/// source of an enumeration and one more at its end, one for each atom, and one
/// more than the bytes of each key and string.
#[test]
fn iterators_are_compared_within_their_exact_bounds() {
    type Make = fn() -> IteratorValue;
    let cases: [(&str, Make, u64); 10] = [
        ("a range", || range(-5, 5, 4), 1 + 1 + 3),
        ("a counter", || counter(0, 1), 1 + 1 + 2),
        ("a string", || repeat(&text("é")), 1 + 1 + (1 + 3)),
        (
            "a zip of a range and a list",
            || {
                let list = list_of(&[truth(true), text("é")]);
                zip(&range(0, 3, 1), &elements(&list))
            },
            1 + 1 + (1 + 3) + (1 + (1 + 1) + (1 + 3) + 1),
        ),
        (
            "a zip with a waiting element",
            || waiting(&range(0, 0, 1), &counter(0, 1), &truth(true)),
            1 + 1 + 1 + (1 + 3) + (1 + 2),
        ),
        (
            "lists and iterators in turn",
            || {
                let inner = valued(repeat(&list_of(&[truth(true)])));
                repeat(&list_of(&[inner, truth(false)]))
            },
            1 + 1 + (1 + (1 + (1 + 1) + 1) + (1 + 1) + 1),
        ),
        (
            "a product",
            || {
                let two = list_of(&[truth(false), truth(true)]);
                product(&[list_of(&[truth(true)]), two])
            },
            1 + 1 + 2 + (1 + (1 + 1) + 1) + (1 + (1 + 1) + (1 + 1) + 1) + 1,
        ),
        (
            "keyed containers in a tuple",
            || {
                let (record, map) = (record_of("a", &truth(true)), map_of(2, &truth(true)));
                elements(&list_of(&[tuple_of(&[record, map])]))
            },
            // The bytes of the key 2 are those of the integer, 2 + 4.
            1 + 1 + (1 + (1 + (1 + 1) + 3) + (1 + (6 + 1) + 3) + 1 + 1),
        ),
        (
            "a map",
            || repeat(&map_of(2, &truth(true))),
            1 + 1 + (6 + 1) + 3,
        ),
        (
            "a record",
            || repeat(&record_of("ab", &truth(true))),
            1 + 1 + (2 + 1) + (1 + 1) + 1,
        ),
    ];
    for (label, make, work) in cases {
        let (left, right) = (valued(make()), valued(make()));
        needs_work(label, work, |c| {
            assert!(left.stored_eq(&right, c)?);
            Ok(())
        });
        needs_work(label, work, |c| {
            assert_eq!(left.equal(&right, c)?, Truth::True);
            Ok(())
        });
        // One value on both sides needs the same work.
        needs_work(label, work, |c| left.stored_eq(&left, c));
        // The failures above have left the values as they were.
        assert!(left.stored_eq(&valued(make()), &mut wide()).unwrap());
    }
}

/// An iterator that reaches `value` only through a list, a further iterator
/// and a list in it.
fn capture_in_repeated_list(value: &Value) -> IteratorValue {
    let inner = valued(repeat(&list_of(slice::from_ref(value))));
    repeat(&list_of(&[inner]))
}

#[test]
fn iterator_leaf_fallback_matches_independent_pair_classes() {
    // Equal numbers and strings stored apart, unequal leaves of one kind and
    // leaves of different kinds, with the number of the class of each.
    let leaves = || {
        let unknown = Value::from_truth(Truth::Unknown, &mut wide()).unwrap();
        [
            (0, number(0)),
            (0, number(0)),
            (1, number(1)),
            (2, truth(false)),
            (3, truth(true)),
            (4, text("é")),
            (4, text("é")),
            (5, text("e\u{301}")),
            (6, unknown),
        ]
    };
    let context = &mut wide();
    let left = leaves().map(|(class, leaf)| (class, capture_in_repeated_list(&leaf)));
    let right = leaves().map(|(class, leaf)| (class, capture_in_repeated_list(&leaf)));
    for (i, (class, a)) in left.iter().enumerate() {
        for (j, (other_class, b)) in right.iter().enumerate() {
            let expected = class == other_class;
            assert_eq!(a.equals(b, context).unwrap(), expected, "pair {i}, {j}");
            let (a, b) = (valued(a.clone()), valued(b.clone()));
            assert_eq!(a.stored_eq(&b, context).unwrap(), expected, "{i}, {j}");
        }
    }
}

// ---------------------------------------------------------------------------
// Nesting: the worklists of the equality and the release

/// Runs `run` on a native stack of 256 KiB.
fn on_small_stack(run: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(run)
        .unwrap()
        .join()
        .unwrap();
}

/// The answer of `stored_eq`, and the largest worklist that it needed.
fn compared(left: &Value, right: &Value) -> (bool, usize) {
    with_work_peak(|| left.stored_eq(right, &mut wide()).unwrap())
}

/// The largest worklist that the drop of `value` needed.
fn dropped(value: Value) -> usize {
    with_work_peak(|| drop(value)).1
}

#[test]
fn iterator_worklists_follow_depth_instead_of_sibling_width() {
    /// Makes one iterator that holds all the given elements side by side.
    type Hold = fn(&[Value]) -> IteratorValue;
    let holders: [(&str, Hold); 3] = [
        ("numbers", |items| repeat(&list_of(items))),
        ("iterators", |items| {
            let items: Vec<Value> = items.iter().map(|item| valued(repeat(item))).collect();
            repeat(&list_of(&items))
        }),
        ("sources", |items| {
            let source = |item: &Value| list_of(&[valued(repeat(item))]);
            product(&items.iter().map(source).collect::<Vec<_>>())
        }),
    ];
    for width in [1, 17, 8192] {
        for (label, hold) in holders {
            let same = vec![number(1); width];
            let mut different = same.clone();
            different[width - 1] = number(2);
            let hold = |items: &[Value]| valued(hold(items));
            let (left, right, other) = (hold(&same), hold(&same), hold(&different));
            let (equal, peak) = compared(&left, &right);
            assert!(equal && peak <= 8, "{width} {label}, equality peak {peak}");
            let (equal, peak) = compared(&left, &other);
            assert!(!equal && peak <= 8, "{width} {label}, unequal peak {peak}");
            for value in [left, right, other] {
                let peak = dropped(value);
                assert!(peak <= 8, "{width} {label}, release peak {peak}");
            }
        }
    }
}

/// Puts an iterator one level deeper, into an iterator that is its only
/// holder.
type Wrap = fn(&Value) -> Value;

/// One way for every place where an iterator can hold another one: in a value
/// that a stage holds directly, in the elements of a container, in those of
/// containers inside containers, in the sources of an enumeration and on
/// either side of a zip. The number counts the entries that the worklist of
/// the equality keeps for every level: a position in each container and among
/// the sources, and the sides of a zip that are still to come.
const CHAINS: [(&str, usize, Wrap); 11] = [
    ("a list", 1, |v| {
        valued(repeat(&list_of(slice::from_ref(v))))
    }),
    ("the value repeated", 0, |v| valued(repeat(v))),
    ("the left side of a zip", 1, |v| {
        valued(zip(v.as_iterator().unwrap(), &counter(0, 1)))
    }),
    ("the right side of a zip", 0, |v| {
        valued(zip(&counter(0, 1), v.as_iterator().unwrap()))
    }),
    ("a waiting element", 2, |v| {
        valued(waiting(&range(0, 0, 1), &counter(0, 1), v))
    }),
    ("a list cursor", 1, |v| {
        valued(elements(&list_of(slice::from_ref(v))))
    }),
    ("a source", 2, |v| {
        valued(product(&[list_of(slice::from_ref(v))]))
    }),
    ("a tuple", 1, |v| {
        valued(repeat(&tuple_of(slice::from_ref(v))))
    }),
    ("a record", 1, |v| valued(repeat(&record_of("a", v)))),
    ("a map", 1, |v| valued(repeat(&map_of(1, v)))),
    ("each container inside a container", 5, |v| {
        let record = record_of("a", &map_of(1, v));
        valued(repeat(&list_of(&[list_of(&[tuple_of(&[record])])])))
    }),
];

fn nested(wrap: Wrap, depth: usize, leaf: i64) -> Value {
    let mut value = valued(repeat(&number(leaf)));
    for _ in 0..depth {
        value = wrap(&value);
    }
    value
}

#[test]
fn iterator_worklists_bound_deep_shared_and_final_owner_paths() {
    on_small_stack(|| {
        for (label, kept, wrap) in CHAINS {
            for depth in [1, 100, 5_000] {
                let label = format!("{label}, depth {depth}");
                let bound = kept * depth + 8;
                let left = nested(wrap, depth, 7);
                let right = nested(wrap, depth, 7);
                let shared = left.clone();
                let (equal, peak) = compared(&left, &right);
                assert!(equal && peak <= bound, "{label}, equality peak {peak}");
                assert!(!compared(&left, &nested(wrap, depth, 8)).0, "{label}");
                assert!(left.display(&mut wide()).unwrap().starts_with("iterator("));

                // Only a reference goes away, and what it shares stays whole.
                assert_eq!(dropped(left), 0, "{label}, shared");
                let outer = wrap(&shared);
                assert!(dropped(outer) <= kept.max(2), "{label}, shared inside");
                assert!(compared(&shared, &right).0, "{label}");

                for value in [shared, right] {
                    let peak = dropped(value);
                    assert!(peak <= bound, "{label}, final owner peak {peak}");
                }
            }
        }
    });
}

#[test]
fn iterator_leaf_fallback_keeps_deep_mixed_captures_on_a_fixed_stack() {
    on_small_stack(|| {
        let (_, _, wrap) = CHAINS[0];
        let deep = |leaf| capture_in_repeated_list(&nested(wrap, 5_000, leaf));
        let (left, right, unequal) = (deep(17), deep(17), deep(18));
        let shared = left.clone();
        let context = &mut wide();
        assert!(left.equals(&shared, context).unwrap());
        assert!(left.equals(&right, context).unwrap());
        assert!(!left.equals(&unequal, context).unwrap());
        let [left, right, unequal] = [left, right, unequal].map(valued);
        assert_eq!(left.equal(&right, context).unwrap(), Truth::True);
        assert_eq!(left.equal(&unequal, context).unwrap(), Truth::Unknown);
        drop((left, right, unequal, shared));
    });
}

/// A node or a value that a chain holds twice goes away with the second of its
/// holders and not before.
#[test]
fn parts_held_twice_are_released_with_their_last_holder() {
    let context = &mut wide();
    let inner = valued(repeat(&list_of(&[valued(range(0, 3, 1))])));
    let twice = inner.as_iterator().unwrap();
    let held = [
        valued(zip(twice, twice)),
        valued(repeat(&list_of(&[inner.clone(), inner.clone()]))),
        valued(product(&[
            list_of(slice::from_ref(&inner)),
            list_of(slice::from_ref(&inner)),
        ])),
        valued(waiting(twice, twice, &inner)),
    ];
    // A list with another holder is not searched for the iterators in it.
    let list = list_of(slice::from_ref(&inner));
    assert_eq!(dropped(valued(elements(&list))), 0);
    drop(list);

    let root = Rc::clone(&twice.root);
    let references = Rc::strong_count(&root);
    assert!(references > 2);
    for value in held {
        drop(value);
        let fresh = valued(repeat(&list_of(&[valued(range(0, 3, 1))])));
        assert!(inner.stored_eq(&fresh, context).unwrap());
    }
    drop(inner);
    assert_eq!(Rc::strong_count(&root), 1);
}

// ---------------------------------------------------------------------------
// Display

/// The work is the bytes of the text and one unit for each length and each
/// position.
#[test]
fn iterators_are_displayed_within_their_exact_bounds() {
    let deep = nested(CHAINS[0].2, 100, 7);
    let rows = [
        (
            range(-5, 5, 4),
            "iterator(range, next=-5, end=5, step=4)",
            0,
        ),
        (counter(0, 1), "iterator(count, next=0, step=1)", 0),
        (repeat(&deep), "iterator(repeat, value=iterator)", 0),
        (
            moved_to(elements(&list_of(&[deep.clone(), deep.clone()])), 1),
            "iterator(list, position=1, length=2)",
            0,
        ),
        (
            zip(deep.as_iterator().unwrap(), &counter(0, 1)),
            "iterator(zip, pending=none)",
            0,
        ),
        (
            waiting(&range(0, 0, 1), &counter(0, 1), &number(1)),
            "iterator(zip, pending=term)",
            0,
        ),
        (
            product(&[first(2), first(3)]),
            "iterator(enumeration, kind=product, lengths=[2, 3], positions=[0, 0], done=false)",
            4,
        ),
        (
            placed_at(permutations(&first(3), 3), &[2, 1, 0], true),
            "iterator(enumeration, kind=permutation, lengths=[3], positions=[2, 1, 0], done=true)",
            4,
        ),
        (
            combinations(&first(3), 2),
            "iterator(enumeration, kind=combination, lengths=[3], positions=[0, 1], done=false)",
            3,
        ),
        (
            product(&[]),
            "iterator(enumeration, kind=product, lengths=[], positions=[], done=false)",
            0,
        ),
    ];
    for (iterator, text, places) in rows {
        let value = valued(iterator);
        let bytes = text.len() as u64;
        needs_work(text, bytes + places, |c| {
            assert_eq!(value.display(c)?, text);
            Ok(())
        });
        let limits = roomy().with_max_output_bytes(bytes);
        let mut exact = tight(limits);
        assert_eq!(value.display(&mut exact).unwrap(), text);
        assert_eq!(exact.output_used(), bytes);
        for fewer in [0, bytes / 2, bytes - 1] {
            let mut context = tight(limits.with_max_output_bytes(fewer));
            let error = value.display(&mut context).unwrap_err();
            assert_eq!(limit_of(&error), LimitField::OutputBytes, "{text}");
        }
    }

    // The bits of every integer are checked before its decimal conversion.
    let narrow = || tight(roomy().with_max_integer_bits(3));
    for iterator in [
        range(8, 0, 1),
        range(0, 8, 1),
        range(0, 0, 8),
        counter(8, 1),
        counter(0, 8),
    ] {
        let error = iterator.format_display(&mut narrow()).unwrap_err();
        assert_eq!(limit_of(&error), LimitField::IntegerBits);
    }
}
