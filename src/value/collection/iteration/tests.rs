//! Tests of iterators: the stages that the constructors store, their refusals,
//! the costs and the forecasts, the steps and the list of the elements, the
//! equality, the display, the depth and the release of nested iterators, and the
//! resource bounds of each. The arithmetic of enumerations is tested in
//! `enumeration`.

use std::rc::Rc;
use std::slice;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use super::driver::{Calls, Cursor, Poll, with_calls};
use super::enumeration::{EnumerationKind, advance};
use super::graph::{check_depth, with_work_peak};
use super::{
    IteratorAdvance, IteratorForecast, IteratorStep, IteratorValue, Node, Stage, admit_stage, grow,
    zip_forecast,
};
use crate::context::{CancelFlag, CancelProbe, Clock, Storage, StorageCost};
use crate::number::{Integer, Rational};
use crate::program::function_tests::function;
use crate::term::Term;
use crate::test_support::{Sequence, case};
use crate::value::{List, Map, MapKey, Record, Text, Tuple, Value};
use crate::{
    Context, Error, ErrorKind, FaultKind, LimitAmount, LimitField, LimitId, Limits, MathState,
    Request, Result, Settled, Truth, execute,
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

/// The results of the function `source` for the elements of `iterator`.
fn map(iterator: &IteratorValue, source: &str) -> IteratorValue {
    iterator.map(&function(source, &[]), &mut wide()).unwrap()
}

/// The elements of `iterator` that the function `source` accepts.
fn filter(iterator: &IteratorValue, source: &str) -> IteratorValue {
    let function = function(source, &[]);
    iterator.filter(&function, &mut wide()).unwrap()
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
        Stage::Map { source, function } => {
            format!("map [{}] by {}", fields(&source.stage), name_of(function))
        }
        Stage::Filter { source, function } => {
            format!(
                "filter [{}] by {}",
                fields(&source.stage),
                name_of(function)
            )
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

/// The name of the function `value`.
fn name_of(value: &Value) -> &str {
    let function = value.as_user_function().expect("a function");
    function.definition().name()
}

fn exactly(count: u64) -> IteratorForecast {
    IteratorForecast::Exact(Integer::from(count))
}

/// A constructor with fixed arguments.
type Construct = Box<dyn Fn(&mut Context) -> Result<IteratorValue>>;

/// One input of each constructor, and a range whose forecast takes two bytes,
/// with the stage that it stores, its forecast, the cost of the whole iterator,
/// the work of its construction and the number of its charges. The work is
/// worked out by hand: one unit for the call, the nodes and the bytes of the
/// iterator, and what the comment at the row adds. The charges are the units but
/// that a product of two numbers, a copy of positions and the cost of the
/// iterator are one charge each.
fn inputs() -> Vec<(
    &'static str,
    Construct,
    &'static str,
    IteratorForecast,
    Storage,
    u64,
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
            1 + 6 + 1,
        ),
        (
            "range(0, 256, 1)",
            Box::new(|c| IteratorValue::range(integer(0), integer(256), integer(1), c)),
            "range 0 256 1",
            exactly(256),
            Storage::new(5, 24 + 2 + 4 + 13 + 5),
            1 + 6 + (5 + 48),
            1 + 6 + 1,
        ),
        (
            "counter(0, 1)",
            Box::new(|c| IteratorValue::counter(integer(0), integer(1), c)),
            "count 0 1",
            IteratorForecast::Never,
            Storage::new(4, 24 + 4 + 5),
            1 + (4 + 33),
            1 + 1,
        ),
        (
            "repeat(list(1, 2))",
            Box::new(move |c| IteratorValue::repeat(&pair, c)),
            "repeat (1 2)",
            IteratorForecast::Never,
            Storage::new(2 + 3, 24 + 8 + 5 + 6),
            1 + (5 + 43),
            1 + 1,
        ),
        (
            "list(list(1, 2, 3))",
            Box::new(move |c| IteratorValue::list(&triple, c)),
            "list (1 2 3) at 0",
            exactly(3),
            Storage::new(2 + 4, 24 + 1 + 8 + 5 + 6 + 6),
            1 + (6 + 50),
            1 + 1,
        ),
        (
            "zip(range(0, 3, 1), list(1, 2, 3))",
            Box::new(move |c| left.zip(&right, c)),
            "zip [range 0 3 1] [list (1 2 3) at 0], false",
            exactly(3),
            Storage::new(2 + 4 + 5, 24 + 1 + (17 + 4 + 6 + 5) + (17 + 25)),
            // A comparison of the forecasts and a copy of the smaller one.
            1 + (1 + 1) + (11 + 99),
            1 + 2 + 1,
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
            1 + 4 * 2 + (1 + 3 + 3 + 2) + (1 + 3 + 1 + 3) + 1,
        ),
        (
            "permutations(4 elements, 2)",
            Box::new(move |c| IteratorValue::permutations(&four, 2, c)),
            "permutation [(1 2 3 4)] [4], 2 at [0, 1], false",
            exactly(12),
            Storage::new(2 + 5, 24 + 1 + 3 * 8 + 25 + 7),
            // One source in three loops, the count and the first positions.
            1 + 3 + (1 + 3 + 2) + (1 + 18 + 3) + (7 + 81),
            1 + 3 + (1 + 3 + 2) + (1 + 1 + 3) + 1,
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
            1 + 3 + (1 + 3 + 2 * 4) + (1 + 1 + 3) + 1,
        ),
    ]
}

#[test]
fn constructors_store_the_first_state_with_its_forecast_and_cost() {
    for (label, construct, stage, forecast, storage, ..) in inputs() {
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
/// returns the error alone. The answer is the number of the charges.
fn needs_work<T: std::fmt::Debug>(
    label: &str,
    work: u64,
    run: impl Fn(&mut Context) -> Result<T>,
) -> u64 {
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
    charges
}

/// `run` passes beside `HELD` with exactly the storage `storage`, the most that
/// it holds at a time, and names the limit when it has one node or one byte less.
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

/// Every constructor, step and list of elements passes with exactly the work and
/// the storage of its row and names the limit when it has one unit less. A
/// failure leaves its iterator as it was: it equals one that was made apart.
#[test]
fn iterators_are_built_and_stepped_within_their_exact_bounds() {
    for (label, construct, stage, _, storage, work, charges) in inputs() {
        assert_eq!(needs_work(label, work, &construct), charges, "{label}");
        needs_storage(label, storage, &construct);
        assert_eq!(stored(&construct(&mut wide()).unwrap()), stage, "{label}");
    }
    let all_steps = steps().into_iter().chain(steps_with_functions());
    for (label, make, before, [work, charges], storage, outcome) in all_steps {
        let label = format!("{label}, step {}", before + 1);
        let iterator = after(&make(), before);
        let run = |c: &mut Context| step(&iterator, c);
        assert_eq!(needs_work(&label, work, run), charges, "{label}");
        needs_storage(&label, storage, run);
        same_state(&label, &iterator, &after(&make(), before));
        let advance = step(&iterator, &mut wide()).unwrap();
        assert_eq!(shown(&advance.outcome), outcome, "{label}");
    }
    let all_lists = lists().into_iter().chain([list_with_a_function()]);
    for (label, make, [work, charges], storage, elements) in all_lists {
        let iterator = make();
        let run = |c: &mut Context| materialize(&iterator, c);
        assert_eq!(needs_work(label, work, run), charges, "{label}");
        needs_storage(label, storage, run);
        same_state(label, &iterator, &make());
        // Another holder of the iterator changes neither.
        let held = iterator.clone();
        let mut context = wide();
        let list = materialize(&iterator, &mut context).unwrap();
        assert_eq!(context.work_used(), work, "{label}");
        assert_eq!(list.display(&mut context).unwrap(), elements, "{label}");
        same_state(label, &held, &make());
    }
}

/// An iterator that every call builds anew.
type Make = Box<dyn Fn() -> IteratorValue>;

/// A label, an iterator, the steps before, the work and the charges, the most
/// that is held at a time, and the outcome.
type StepBounds = (&'static str, Make, usize, [u64; 2], Storage, &'static str);

/// As [`StepBounds`], for the list of all elements.
type ListBounds = (&'static str, Make, [u64; 2], Storage, &'static str);

/// The steps with exact bounds, all worked out by hand. A step is one unit, two
/// for each stage on its path, the work of the leaf, and for each `zip` on the
/// path its new forecast, its own cost and the pair that it completes. A stage
/// costs (1, 16) itself, with the bytes of its forecast and its integers and
/// positions, and is charged both numbers. A number n costs one node and its
/// bits and four bytes: 4 for 0, 5 for 1, 6 for 2 and 3, 7 for 4 to 7, 8 for 8
/// to 15 and 9 for 16. The charges follow the same sum with one for every copy.
fn steps() -> Vec<StepBounds> {
    let zips = || -> Make {
        Box::new(|| {
            let pairs = zip(&range(0, 2, 1), &elements(&first(3)));
            zip(&zip(&pairs, &counter(0, 1)), &repeat(&text("é")))
        })
    };
    let zips_label = "zip(zip(zip(range, list), counter), repeat)";
    vec![
        (
            "range(-5, 5, 4)",
            Box::new(|| range(-5, 5, 4)),
            0,
            [
                // Before the end? -5 as a value, -1 and before the end, one
                // element less, and the stage with -1, 5 and 4.
                1 + 2 + 1 + ((1 + 7) + 2) + 2 + 1 + (4 + 17 + 5 + 7 + 7),
                1 + 2 + 1 + 3 + 2 + 1 + 1,
            ],
            // The iterator before the step, and -5.
            Storage::new(5 + 1, 46 + 7),
            "-5",
        ),
        (
            zips_label,
            zips(),
            0,
            [
                // The range as above, with 0, then 1, 2 and 1.
                1 + 2 * 4
                    + (1 + ((1 + 4) + 2) + 2 + 1 + (4 + 17 + 5 + 6 + 5))
                    // The left side with 0 that waits, 2, beside 3.
                    + ((1 + 1 + 1) + 18)
                    + 2 * (1 + 18),
                1 + 2 * 4 + (1 + 3 + 2 + 1 + 1) + (3 + 1) + 2 * (1 + 1),
            ],
            // The iterator (18, 184), one byte more for the 1 of the range, and 0:
            // (1, 8), three zips (1, 17), the range (4, 17 + 15), the list
            // (1 + 4, 17 + 25), the counter (3, 16 + 9) and the string (2, 16 + 10).
            Storage::new(18 + 1, 184 + 1 + 4),
            "skip",
        ),
        (
            zips_label,
            zips(),
            1,
            [
                1 + 2 * 4
                    // Reads the 1 of the list, and has one element less.
                    + ((1 + 2 + (1 + 5)) + 1 + 18)
                    // tuple(0, 1): two parts, the copy, and the walk of its cost.
                    + ((2 + (3 + 17) + 3 + 1) + (1 + 1) + 18)
                    + ((1 + 1) + 18)
                    + (1 + 18),
                1 + 2 * 4 + (1 + 2 + 1 + 1 + 1) + (2 + 1 + 3 + 1 + 2 + 1) + (2 + 1) + 2,
            ],
            // Without the 0 that waited, and with tuple(0, 1).
            Storage::new(18 + 3, 185 + 17),
            "skip",
        ),
        (
            zips_label,
            zips(),
            2,
            [
                1 + 2 * 3
                    // 0 as a value, 1, and the stage with 1 and 1.
                    + (((1 + 4) + 2) + 1 + (3 + 16 + 5 + 5))
                    // tuple(tuple(0, 1), 0): the copy of the inner tuple takes 3
                    // steps, and the walk of the cost 3 for each tuple.
                    + ((2 + (5 + 29) + 3 + 6 + 1) + 1 + 18)
                    + ((1 + 1) + 18),
                1 + 2 * 3 + (3 + 1 + 1) + (2 + 1 + 3 + 6 + 1 + 1 + 1) + (2 + 1),
            ],
            // One byte more for the 1 of the counter, and the nested tuple.
            Storage::new(18 + 5, 186 + 29),
            "skip",
        ),
        (
            zips_label,
            zips(),
            3,
            [
                1 + 2 * 2
                    + ((1 + 10) + 17)
                    // tuple(tuple(tuple(0, 1), 0), "é"): as before, one tuple more.
                    + ((2 + (7 + 47) + 6 + 9 + 1) + 1 + 18),
                1 + 2 * 2 + (1 + 1) + (2 + 1 + 6 + 9 + 1 + 1 + 1),
            ],
            Storage::new(18 + 7, 186 + 47),
            "tuple(tuple(tuple(0, 1), 0), \"é\")",
        ),
        (
            "zip(list, zip(counter, repeat))",
            Box::new(|| {
                let inner = zip(&counter(0, 1), &repeat(&text("é")));
                zip(&elements(&first(3)), &inner)
            }),
            2,
            [
                1 + 2 * 3
                    + ((1 + 10) + 17)
                    // tuple(0, "é") in the inner zip, whose forecast has no byte.
                    + ((2 + (3 + 22) + 3 + 1) + 17)
                    // tuple(1, tuple(0, "é")) in the outer one: the copy of the
                    // inner tuple, and the walk of the cost of both.
                    + ((2 + (5 + 35) + 3 + 6 + 1) + 1 + 18),
                1 + 2 * 3 + (1 + 1) + (2 + 1 + 3 + 1 + 1 + 1) + (2 + 1 + 3 + 6 + 1 + 1 + 1),
            ],
            // The iterator without the 1 and the 0 that waited, and the outer
            // tuple: (1, 8), two zips (1, 17) and (1, 16), the list
            // (1 + 4, 17 + 25), the counter (3, 16 + 10) and the string
            // (2, 16 + 10). Before the step it is (15, 144), and at the inner
            // tuple (14, 140) beside (3, 22).
            Storage::new(13 + 5, 135 + 35),
            "tuple(1, tuple(0, \"é\"))",
        ),
        (
            "permutations(3 elements, 3)",
            Box::new(|| permutations(&first(3), 3)),
            5,
            [
                // One source and three positions, and the empty tuple with 3, 2
                // and 1: two steps for the cost of each, its copy and two steps
                // for the copy.
                1 + 2
                    + (1 + 3)
                    + (9 + 3 * 4 + (7 + 7 + 6) + (4 + 1))
                    // The next positions after [2, 1, 0]: they are valid, by one
                    // unit for each, one at the end, and 1 + 2 + 3 for those
                    // before each; a copy; and none is free at the last place, by
                    // 1 and 2 before the first candidate, 1 and 1 before the
                    // second and 1 at the end, nor at the others.
                    + (1 + (4 + 6) + (3 + 24) + ((1 + 3 + 2 + 1) + (1 + 2 + 1) + (1 + 1) + 1))
                    // No element is left, so the forecast has no byte.
                    + 1
                    + (1 + 16 + 8 * 4),
                1 + 2 + 1 + (1 + 3 * 5 + 5) + (1 + 10 + 1 + 14) + 1 + 1,
            ],
            // The iterator (6, 82), the tuple, and the copy of the positions.
            Storage::new(6 + 4 + 1, 82 + 25 + 24),
            "tuple(3, 2, 1)",
        ),
    ]
}

/// The lists of all elements with exact bounds. As [`steps`], without the first
/// unit of each step, and with one unit for the call, the empty list, the copy of
/// each element into the list and the walk of the cost of the result.
fn lists() -> Vec<ListBounds> {
    let list_of_lists = list_of(&[first(2), list(&[3]), list(&[])]);
    let five = first(5);
    vec![
        (
            "range(0, 16)",
            Box::new(|| range(0, 16, 1)),
            [
                1 + 9
                    // For each integer 2 + 1 + 3 + 2 + 1 beside its bytes, then
                    // the stage: (4, 16) with 16 and 1, the byte of 15 forecasts
                    // and the bytes of the next integer.
                    + (16 * 9 + 113 + 16 * (20 + 9 + 5) + 15 + (113 - 4 + 9))
                    + (16 + 113)
                    // The end, and the walk of the result.
                    + (2 + 1)
                    + (17 + 1),
                2 + 16 * (2 + 1 + 3 + 2 + 1 + 1) + 16 + 3 + 18,
            ],
            // The integers have 4 + 5 + 2 * 6 + 4 * 7 + 8 * 8 = 113 bytes. The
            // list of all of them, and the iterator at its end.
            Storage::new(17 + 5, (8 + 113) + (24 + 9 + 9 + 5)),
            "list(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15)",
        ),
        (
            "list(list(1, 2), list(3), list())",
            Box::new(move || elements(&list_of_lists)),
            [
                // A list of n elements is read by 1, n + 3 for its cost, its
                // copy, n + 1 for the copy and n + 2 for the value, and copied
                // again by its cost and n + 1.
                1 + 9
                    + (2 + (1 + 5 + (3 + 19) + 3 + 4) + 1 + 18 + (22 + 3))
                    + (2 + (1 + 4 + (2 + 14) + 2 + 3) + 1 + 18 + (16 + 2))
                    + (2 + (1 + 3 + (1 + 8) + 1 + 2) + 1 + 17 + (9 + 1))
                    + 2
                    + (4 + 3 + 2 + 1 + 1),
                2 + (2 + (1 + 5 + 1 + 3 + 4) + 2 + (1 + 3))
                    + (2 + (1 + 4 + 1 + 2 + 3) + 2 + (1 + 2))
                    + (2 + (1 + 3 + 1 + 1 + 2) + 2 + (1 + 1))
                    + 2
                    + 11,
            ],
            // The first two lists in the result, the iterator, and the last list.
            Storage::new(6 + 9 + 1, (8 + 19 + 14) + (24 + 1 + 49) + 8),
            "list(list(1, 2), list(3), list())",
        ),
        (
            "zip(range(0, 4), list(1, 2, 3, 4))",
            Box::new(|| zip(&range(0, 4, 1), &elements(&first(4)))),
            [
                1 + 9
                    // The left side: 4 for the path; the range as above, with 4
                    // and 1 and three forecasts of one byte; and the zip, whose
                    // forecast adds the element that waits.
                    + 4 * (4 + 1 + 3 + 2 + 1 + (20 + 7 + 5))
                    + (4 + 5 + 6 + 6)
                    + (5 + 6 + 6 + 7)
                    + 3
                    + 4 * (3 + 18)
                    // The right side: the element m, the pair (n, m) and the zip.
                    + 4 * (4 + 1 + 2 + 1 + 1 + 17)
                    + (5 + 6 + 6 + 7)
                    + 3
                    + 4 * (2 + (3 + 8) + 3 + 1)
                    + (9 + 11 + 12 + 13)
                    + 4 * (1 + 17)
                    + 2 * 3
                    // The pairs in the list, the end of the range, and the walk.
                    + (4 * (11 + 3) + (9 + 11 + 12 + 13))
                    + (4 + 1)
                    + (5 + 4 * 3 + 1),
                2 + 4 * (4 + (1 + 3 + 2 + 1 + 1) + (3 + 1))
                    + 4 * (4 + (1 + 2 + 1 + 1 + 1) + (2 + 1 + 3 + 1) + 2 + 1)
                    + 4 * (1 + 3)
                    + 5
                    + 18,
            ],
            // Three pairs in the list; the iterator at the end of both sides,
            // without a byte in their forecasts and one in its own; the last pair.
            Storage::new(
                10 + 12 + 3,
                (8 + 17 + 19 + 20) + (24 + 1 + (16 + 7 + 7 + 5) + (16 + 32)) + 21,
            ),
            "list(tuple(0, 1), tuple(1, 2), tuple(2, 3), tuple(3, 4))",
        ),
        (
            "product(2 elements, 3 elements)",
            Box::new(|| product(&[first(2), first(3)])),
            [
                1 + 9
                    // The path, two sources and two positions, and the tuple of two
                    // numbers.
                    + 6 * (2 + (2 + 2) + (9 + 2 * (2 + 1 + 2) + 4))
                    + (10 + 11 + 11 + 11 + 12 + 12)
                    // The next positions: no empty source, valid positions, the
                    // copy, 1, 1, 2, 1, 1 and 3 steps, and five copies back.
                    + (6 * (1 + 3 + 3 + 18) + 9 + 5 * 18)
                    + 6 * (1 + (1 + 16 + 32))
                    + 5
                    + (6 * (11 + 3) + 67)
                    + 2
                    + (7 + 6 * 3 + 1),
                2 + 6 * (2 + 1 + (1 + 2 * 5 + 4) + (1 + 3 + 3 + 1) + 2 + (1 + 3)) + 9 + 5 + 2 + 26,
            ],
            // Five tuples in the list, the iterator, the last tuple, and the
            // copy of its positions.
            Storage::new(16 + 9 + 3 + 1, (8 + 5 * 8 + 55) + 101 + 20 + 16),
            "list(tuple(1, 1), tuple(1, 2), tuple(1, 3), tuple(2, 1), tuple(2, 2), tuple(2, 3))",
        ),
        (
            "permutations(4 elements, 2)",
            Box::new(|| permutations(&first(4), 2)),
            [
                1 + 9
                    // Every number is in six tuples: 6 * (5 + 6 + 6 + 7) bytes.
                    + 12 * (2 + (1 + 2) + (9 + 2 * (2 + 1 + 2) + 4))
                    + 144
                    // The next positions: 3 + 3 to find them valid, the copy, the
                    // search, and eleven copies back. The search takes 5 units
                    // when the next position is free, 2 more when it is the first
                    // one, 10 with a new first position, and 7 at the end.
                    + (12 * (1 + 6 + 18) + (6 * 5 + 2 * 7 + 3 * 10 + 7) + 11 * 18)
                    + 12 * (1 + (1 + 16 + 24))
                    + 11
                    + (12 * (11 + 3) + 144)
                    + 2
                    + (13 + 12 * 3 + 1),
                2 + 12 * (2 + 1 + (1 + 2 * 5 + 4) + (1 + 6 + 1) + 2 + (1 + 3)) + 81 + 11 + 2 + 50,
            ],
            // As for the product; the last tuple has the numbers 4 and 3.
            Storage::new(34 + 7 + 3 + 1, (8 + 11 * 8 + 144 - 13) + 81 + 21 + 16),
            "list(tuple(1, 2), tuple(1, 3), tuple(1, 4), tuple(2, 1), tuple(2, 3), tuple(2, 4), \
             tuple(3, 1), tuple(3, 2), tuple(3, 4), tuple(4, 1), tuple(4, 2), tuple(4, 3))",
        ),
        (
            "combinations(5 elements, 2)",
            Box::new(move || combinations(&five, 2)),
            [
                1 + 9
                    // Every number is in four tuples: 4 * (5 + 6 + 6 + 7 + 7).
                    + 10 * (2 + (1 + 2) + (9 + 2 * (2 + 1 + 2) + 4))
                    + 124
                    // The search takes 2 units when the last position moves, 4
                    // when the first one does, and 3 at the end.
                    + (10 * (1 + 3 + 18) + (6 * 2 + 3 * 4 + 3) + 9 * 18)
                    + 10 * (1 + (1 + 16 + 24))
                    + 9
                    + (10 * (11 + 3) + 124)
                    + 2
                    + (11 + 10 * 3 + 1),
                2 + 10 * (2 + 1 + (1 + 2 * 5 + 4) + (1 + 3 + 1) + 2 + (1 + 3)) + 27 + 9 + 2 + 42,
            ],
            // The last tuple has the numbers 4 and 5.
            Storage::new(28 + 8 + 3 + 1, (8 + 9 * 8 + 124 - 14) + 88 + 22 + 16),
            "list(tuple(1, 2), tuple(1, 3), tuple(1, 4), tuple(1, 5), tuple(2, 3), tuple(2, 4), \
             tuple(2, 5), tuple(3, 4), tuple(3, 5), tuple(4, 5))",
        ),
    ]
}

/// One step by the public operation.
fn step(iterator: &IteratorValue, context: &mut Context) -> Result<IteratorAdvance> {
    Ok(iterator.step(context)?.into_value().expect("a value"))
}

/// All elements by the public operation.
fn materialize(iterator: &IteratorValue, context: &mut Context) -> Result<Value> {
    Ok(iterator
        .materialize(context)?
        .into_value()
        .expect("a value"))
}

/// `iterator` after `count` steps.
fn after(iterator: &IteratorValue, count: usize) -> IteratorValue {
    let mut iterator = iterator.clone();
    for _ in 0..count {
        iterator = step(&iterator, &mut wide()).unwrap().next;
    }
    iterator
}

/// `iterator` after `count` polls of one cursor, which moves the nodes that it
/// holds alone, and the work of these.
fn driven(iterator: &IteratorValue, count: usize) -> (IteratorValue, u64) {
    let mut context = wide();
    let mut cursor = Cursor::new(iterator);
    for _ in 0..count {
        let Poll::Complete(next, _) = cursor.poll(&mut context).unwrap() else {
            panic!("a step without a function stops");
        };
        cursor = next;
    }
    assert_eq!(context.retained(), Storage::ZERO);
    (cursor.finish().unwrap(), context.work_used())
}

fn shown(outcome: &IteratorStep) -> String {
    match outcome {
        IteratorStep::Done => "done".to_owned(),
        IteratorStep::Skip => "skip".to_owned(),
        IteratorStep::Yield(value) => value.display(&mut wide()).unwrap(),
    }
}

/// Two iterators that were made apart have equal stored forms, costs and
/// forecasts, and the costs follow the formula.
fn same_state(label: &str, left: &IteratorValue, right: &IteratorValue) {
    assert!(left.equals(right, &mut wide()).unwrap(), "{label}");
    assert_eq!(left.storage(), right.storage(), "{label}");
    assert_eq!(left.forecast(), right.forecast(), "{label}");
    let computed = formula(&left.root).saturating_add(Storage::new(1, 8));
    assert_eq!(left.storage(), computed, "{label}");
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
// Steps

/// The elements of `iterator` in a list, one step after another; the list that
/// `materialize` makes is the same.
fn run_through(iterator: &IteratorValue) -> Value {
    let mut items = Vec::new();
    let mut state = iterator.clone();
    loop {
        assert!(items.len() < 1_000, "{}", stored_name(&state));
        let advance = step(&state, &mut wide()).unwrap();
        state = advance.next;
        match advance.outcome {
            IteratorStep::Done => break,
            IteratorStep::Skip => {}
            IteratorStep::Yield(value) => items.push(value),
        }
    }
    let stepped = list_of(&items);
    let whole = materialize(iterator, &mut wide()).unwrap();
    assert!(whole.stored_eq(&stepped, &mut wide()).unwrap());
    assert_eq!(whole.storage(), stepped.storage());
    whole
}

fn pairs_of(pairs: &[&[i64]]) -> Value {
    let tuple = |items: &&[i64]| {
        let items: Vec<Value> = items.iter().map(|n| number(*n)).collect();
        tuple_of(&items)
    };
    list_of(&pairs.iter().map(tuple).collect::<Vec<_>>())
}

fn same_value(label: &str, value: &Value, expected: &Value) {
    let same = value.stored_eq(expected, &mut wide()).unwrap();
    let shown = value.display(&mut wide()).unwrap();
    assert!(same, "{label}: {shown}");
}

#[test]
fn signed_big_ranges_have_exact_remaining_forecasts_and_no_sentinel_overflow() {
    for (start, end, by, elements) in [
        (0, 7, 3, "(0 3 6)"),
        (5, 0, -2, "(5 3 1)"),
        (0, 0, 1, "()"),
        (0, 5, -1, "()"),
        (-5, 5, 4, "(-5 -1 3)"),
    ] {
        assert_eq!(numbers(&run_through(&range(start, end, by))), elements);
    }

    // 6 lies past the end and has three bits, but the end is stored in its
    // place, and no integer that is not yielded is checked.
    let limits = |bits| roomy().with_max_integer_bits(bits);
    let list = materialize(&range(0, 4, 3), &mut tight(limits(3))).unwrap();
    assert_eq!(numbers(&list), "(0 3)");
    let mut context = tight(limits(2));
    let exact = IteratorValue::range(integer(0), integer(3), integer(1), &mut context).unwrap();
    assert_eq!(
        numbers(&materialize(&exact, &mut context).unwrap()),
        "(0 1 2)"
    );
    assert_eq!(stored(&after(&range(0, 4, 3), 1)), "range 3 4 3");
    assert_eq!(stored(&after(&range(0, 4, 3), 2)), "range 4 4 3");
    assert_eq!(stored(&after(&range(5, 0, -2), 3)), "range 0 0 -2");

    let large = integer(1).shl_bits(100);
    let bounds = (large.clone().negated(), large.clone());
    let range = IteratorValue::range(bounds.0, bounds.1, large.clone(), &mut wide()).unwrap();
    assert_eq!(range.forecast(), &exactly(2));
    let first = step(&range, &mut wide()).unwrap();
    assert_eq!(shown(&first.outcome), large.clone().negated().to_string());
    assert_eq!(first.next.forecast(), &exactly(1));
    assert_eq!(range.forecast(), &exactly(2));
    let second = step(&first.next, &mut wide()).unwrap();
    assert_eq!(shown(&second.outcome), "0");
    assert_eq!(second.next.forecast(), &exactly(0));
    assert_eq!(
        stored(&second.next),
        format!("range {large} {large} {large}")
    );
    assert_eq!(
        shown(&step(&second.next, &mut wide()).unwrap().outcome),
        "done"
    );

    let zero = IteratorValue::range(integer(0), integer(1), integer(0), &mut wide());
    let kind = zero.unwrap_err().kind();
    assert_eq!(kind, ErrorKind::Fault(FaultKind::InvalidInterval));
}

#[test]
fn positional_enumerations_match_independent_fixed_oracles() {
    let triple = first(3);
    let expected: [(IteratorValue, &[&[i64]]); 9] = [
        (
            product(&[list(&[0, 1]), list(&[0, 1])]),
            &[&[0, 0], &[0, 1], &[1, 0], &[1, 1]],
        ),
        (
            product(&[list(&[4, 5]), list(&[7]), list(&[1, 2])]),
            &[&[4, 7, 1], &[4, 7, 2], &[5, 7, 1], &[5, 7, 2]],
        ),
        (combinations(&triple, 2), &[&[1, 2], &[1, 3], &[2, 3]]),
        (
            permutations(&triple, 2),
            &[&[1, 2], &[1, 3], &[2, 1], &[2, 3], &[3, 1], &[3, 2]],
        ),
        // Equal elements at two positions are two choices.
        (permutations(&list(&[1, 1]), 2), &[&[1, 1], &[1, 1]]),
        (product(&[]), &[&[]]),
        (combinations(&first(0), 0), &[&[]]),
        (permutations(&first(0), 0), &[&[]]),
        (product(&[first(0), first(1)]), &[]),
    ];
    for (iterator, tuples) in expected {
        let label = stored(&iterator);
        assert_eq!(iterator.forecast(), &exactly(tuples.len() as u64));
        same_value(&label, &run_through(&iterator), &pairs_of(tuples));
    }
}

#[test]
fn huge_natural_choice_counts_are_empty_instead_of_word_conversion_errors() {
    let source = first(1);
    for iterator in [
        permutations(&source, usize::MAX),
        combinations(&source, usize::MAX),
    ] {
        assert_eq!(iterator.forecast(), &exactly(0));
        assert_eq!(numbers(&run_through(&iterator)), "()");
    }
    let sources = vec![first(0); 40];
    let mut context = tight(roomy().with_max_storage_bytes(100));
    let product = IteratorValue::product(&sources, &mut context).unwrap();
    assert_eq!(product.forecast(), &exactly(0));
    assert_eq!(numbers(&materialize(&product, &mut context).unwrap()), "()");
}

/// The elements keep their containers, down to the keys, whichever stage yields
/// them. The records and the maps differ in their keys only.
#[test]
fn elements_keep_the_containers_and_keys_that_they_hold() {
    let one = number(1);
    let deep = |key: &str, n| {
        let inside = list_of(&[tuple_of(&[map_of(n, &record_of(key, &text("é")))])]);
        record_of(key, &tuple_of(&[inside, valued(repeat(&one))]))
    };
    let make = || {
        [
            record_of("a", &one),
            record_of("b", &one),
            map_of(1, &one),
            map_of(2, &one),
            deep("a", 1),
            deep("b", 2),
            map_of(1, &list_of(&[deep("a", 2)])),
            text("é"),
        ]
    };
    let (items, again) = (make(), make());
    let source = list_of(&items);
    same_value("a list", &run_through(&elements(&source)), &list_of(&again));
    let indexed = |n: usize| tuple_of(&[number(n as i64), again[n].clone()]);
    let expected: Vec<Value> = (0..again.len()).map(indexed).collect();
    let pairs = zip(&range(0, 8, 1), &elements(&source));
    same_value("a zip", &run_through(&pairs), &list_of(&expected));
    let choices = |k: usize| -> Vec<Value> {
        let count = again.len().pow(k as u32);
        let at = |n: usize| {
            (0..k)
                .rev()
                .map(move |place| n / 8_usize.pow(place as u32) % 8)
        };
        let tuple = |n| tuple_of(&at(n).map(|i| again[i].clone()).collect::<Vec<_>>());
        (0..count).map(tuple).collect()
    };
    let both = product(&[source.clone(), source.clone()]);
    same_value("a product", &run_through(&both), &list_of(&choices(2)));
    let single = permutations(&source, 1);
    same_value("choices", &run_through(&single), &list_of(&choices(1)));
    for (item, expected) in items.iter().zip(&again) {
        let advance = step(&repeat(item), &mut wide()).unwrap();
        let IteratorStep::Yield(value) = advance.outcome else {
            panic!("a repeated value never ends");
        };
        same_value("a repeated value", &value, expected);
        same_state("a repeated value", &advance.next, &repeat(expected));
    }
}

#[test]
fn zip_takes_three_steps_and_ends_with_the_input_it_consults() {
    let steps = |iterator: &IteratorValue, count: usize| -> Vec<String> {
        let outcome = |n| shown(&step(&after(iterator, n), &mut wide()).unwrap().outcome);
        (0..count).map(outcome).collect()
    };
    let ones = zip(&elements(&list(&[1])), &elements(&list(&[7])));
    assert_eq!(steps(&ones, 4), ["skip", "tuple(1, 7)", "done", "done"]);
    // The first step asks the left side only, and the pair is still to come.
    let state = after(&ones, 1);
    assert_eq!(stored(&state), "zip [list (1) at 1] [list (7) at 0], true");
    assert_eq!(state.forecast(), &exactly(1));

    let always = repeat(&number(9));
    let empty = range(0, 0, 1);
    assert_eq!(steps(&zip(&empty, &always), 1), ["done"]);
    assert_eq!(steps(&zip(&always, &empty), 2), ["skip", "done"]);
    for pairs in [zip(&empty, &always), zip(&always, &empty)] {
        assert_eq!(numbers(&run_through(&pairs)), "()");
    }

    // The element that waits counts to the left side: 255 are left there, and
    // the forecast stays at 256 with its two bytes. The stage costs (1, 18), the
    // left range (1, 17) with 1 (1, 5), 256 (1, 13) and 1 (1, 5), the right one
    // (1, 18) with 0 (1, 4), 256 and 1, and the 0 that waits (1, 4).
    let long = range(0, 256, 1);
    let state = after(&zip(&long, &long), 1);
    assert_eq!(state.forecast(), &exactly(256));
    let sides = Storage::new(4 + 4, (17 + 23) + (18 + 22));
    let whole = Storage::new(1 + 1 + sides.nodes + 1, 8 + 18 + sides.bytes + 4);
    assert_eq!(state.storage(), whole);
    assert_eq!(
        formula(&state.root).saturating_add(Storage::new(1, 8)),
        whole
    );

    // Two sides that are one node move apart.
    let side = range(0, 2, 1);
    let twice = zip(&side, &side);
    let expected = pairs_of(&[&[0, 0], &[1, 1]]);
    same_value("one node", &run_through(&twice), &expected);
    assert_eq!(stored(&side), "range 0 2 1");
}

/// A step that goes on computes the cost of each node on its path once, and one
/// that ends the iterator computes none; no other node is read.
#[test]
fn a_step_computes_the_cost_of_the_nodes_on_its_path_only() {
    let pairs = zip(&elements(&first(1)), &range(0, 2, 1));
    let nested = zip(&zip(&pairs, &counter(0, 1)), &repeat(&number(1)));
    let calls = |iterator: &IteratorValue| {
        let ((), calls) = with_calls(|| drop(step(iterator, &mut wide()).unwrap()));
        (calls.nodes, calls.elements)
    };
    let found: Vec<_> = (0..5).map(|n| calls(&after(&nested, n))).collect();
    assert_eq!(found, [(4, 1), (4, 0), (3, 0), (2, 0), (0, 0)]);
}

/// The last of the steps for one element completes a pair at every `zip` whose
/// left element waits: at all of them when they nest through the right sides,
/// and at the outermost one alone through the left sides.
#[test]
fn one_step_completes_a_pair_at_every_zip_whose_left_element_waits() {
    let count = counter(0, 1);
    for d in [1, 2, 50, 100] {
        let (mut left, mut right) = (count.clone(), count.clone());
        for _ in 0..d {
            left = zip(&left, &count);
            right = zip(&count, &right);
        }
        // By hand, for the call, the path, the 0 of the leaf with 2 + 5 units,
        // the next integer, the counter (3, 16 + 5 + 5) and each zip (1, 16) on
        // the path. The tuple around j zeros and one more costs
        // (2j + 1, 12j + 4); its pair takes 2, that cost, 3(j - 1) for the copy of
        // the inner one, 3j for the walk and 1, which is 20j + 5.
        let pair = |j: u64| 2 + (2 * j + 1 + 12 * j + 4) + 3 * (j - 1) + 3 * j + 1;
        let leaf = 7 + 1 + 29;
        let once = 1 + 2 * 2 + leaf + 17 + pair(d);
        let all = 1 + 2 * (d + 1) + leaf + 17 * d + (1..=d).map(pair).sum::<u64>();
        assert_eq!((once, all), (20 * d + 64, 10 * d * d + 34 * d + 40));
        for (iterator, work) in [(left, once), (right, all)] {
            let last = after(&iterator, d as usize);
            let mut context = wide();
            let advance = step(&last, &mut context).unwrap();
            assert!(matches!(advance.outcome, IteratorStep::Yield(_)), "{d}");
            assert_eq!(context.work_used(), work, "{d}");
        }
    }
}

#[test]
fn a_forecast_rejects_before_the_first_step() {
    let cancelled = CancelFlag::new();
    cancelled.cancel();
    let expired = |limits| {
        let probe = Box::new(CancelFlag::new());
        Context::with_observers(limits, Box::new(Ticks(5)), probe).with_deadline(1)
    };
    let nodes = roomy().with_max_nodes(HELD.nodes + 5);
    let bytes = roomy().with_max_storage_bytes(HELD.bytes + 7);
    for (iterator, limits, field) in [
        (range(0, 5, 1), nodes, LimitField::Nodes),
        (range(0, 5, 1), bytes, LimitField::StorageBytes),
        (counter(0, 1), roomy(), LimitField::Nodes),
        (repeat(&number(1)), roomy(), LimitField::Nodes),
        (
            zip(&counter(0, 1), &counter(0, 1)),
            roomy(),
            LimitField::Nodes,
        ),
        // The function would fail at the first element.
        (
            map(&range(0, 5, 1), "fn bad(x) = 1/0"),
            nodes,
            LimitField::Nodes,
        ),
    ] {
        let contexts = [
            tight(limits),
            Context::new(limits, cancelled.clone()),
            expired(limits),
        ];
        for mut context in contexts {
            let run = |c: &mut Context| materialize(&iterator, c);
            let error = beside(run, &mut context).unwrap_err();
            assert_eq!(limit_of(&error), field, "{}", stored_name(&iterator));
            assert_eq!(context.work_used(), 0);
        }
    }
}

fn stored_name(iterator: &IteratorValue) -> String {
    iterator.format_display(&mut wide()).unwrap()
}

#[test]
fn a_counter_reports_the_integer_limit_only_at_the_step_that_needs_it() {
    let limits = roomy().with_max_integer_bits(3);
    for (iterator, elements) in [
        (counter(5, 1), ["5", "6", "7"]),
        (counter(-1, -3), ["-1", "-4", "-7"]),
    ] {
        let mut state = iterator;
        for element in elements {
            let advance = step(&state, &mut tight(limits)).unwrap();
            assert_eq!(shown(&advance.outcome), element);
            state = advance.next;
        }
        // The state holds the next integer, of four bits, and the step that would
        // yield it fails and changes nothing.
        let before = stored(&state);
        for _ in 0..2 {
            let mut context = tight(limits);
            let error = beside(|c| step(&state, c), &mut context).unwrap_err();
            assert_eq!(limit_of(&error), LimitField::IntegerBits);
            assert_eq!(stored(&state), before);
        }
        assert!(step(&state, &mut wide()).is_ok());
    }
}

/// A finished iterator keeps what it goes through, and so does one cursor that
/// is polled again: neither changes any more.
#[test]
fn finished_iterators_stay_finished_and_keep_their_stage() {
    let short = || range(0, 1, 1);
    let long = || range(0, 2, 1);
    let one_or_two = || product(&[first(1), first(2)]);
    type Make<'a> = &'a dyn Fn() -> IteratorValue;
    let cases: [(Make, usize, &str); 12] = [
        (&long, 2, "range 2 2 1"),
        (&|| range(1, 0, 1), 0, "range 1 0 1"),
        (&|| elements(&first(2)), 2, "list (1 2) at 2"),
        (&|| elements(&first(0)), 0, "list () at 0"),
        (
            &one_or_two,
            2,
            "product [(1) (1 2)] [1, 2], 0 at [0, 1], true",
        ),
        (&|| product(&[]), 1, "product [] [], 0 at [], true"),
        (
            &|| permutations(&first(2), 2),
            2,
            "permutation [(1 2)] [2], 2 at [1, 0], true",
        ),
        (
            &|| combinations(&first(3), 2),
            3,
            "combination [(1 2 3)] [3], 2 at [1, 2], true",
        ),
        (
            &|| zip(&short(), &long()),
            2,
            "zip [range 1 1 1] [range 1 2 1], false",
        ),
        // The left side has one element more, which waits for good.
        (
            &|| zip(&long(), &short()),
            3,
            "zip [range 2 2 1] [range 1 1 1], true",
        ),
        (
            &|| zip(&zip(&long(), &short()), &counter(0, 1)),
            4,
            "zip [zip [range 2 2 1] [range 1 1 1], true] [count 1 1], false",
        ),
        (
            &|| zip(&counter(0, 1), &zip(&long(), &short())),
            5,
            "zip [count 2 1] [zip [range 2 2 1] [range 1 1 1], true], true",
        ),
    ];
    for (make, count, state) in cases {
        let last = after(&make(), count);
        assert_eq!(stored(&last), state);
        assert_eq!(last.forecast(), &exactly(0), "{state}");
        let done = step(&last, &mut wide()).unwrap();
        assert_eq!(shown(&done.outcome), "done", "{state}");
        // The step holds the iterator, although it changes nothing.
        needs_storage(state, last.storage(), |c| step(&last, c));
        for finished in [
            done.next,
            after(&make(), count + 2),
            driven(&make(), count).0,
            driven(&make(), count + 1).0,
            driven(&make(), count + 2).0,
        ] {
            assert_eq!(stored(&finished), state);
            same_state(state, &finished, &last);
        }
    }
}

/// A step works on the nodes in place when nothing else holds them, and the
/// work is the same.
#[test]
fn the_work_of_a_step_does_not_depend_on_other_holders() {
    let tuples = || permutations(&first(3), 2);
    let cases: [(&dyn Fn() -> IteratorValue, usize); 7] = [
        (&|| range(-5, 5, 4), 4),
        (&|| counter(0, 7), 9),
        (&|| repeat(&text("é")), 3),
        (&|| elements(&first(3)), 4),
        (&tuples, 7),
        (&|| product(&[first(2), first(2)]), 5),
        (&|| zip(&zip(&tuples(), &counter(0, 1)), &tuples()), 26),
    ];
    for (make, count) in cases {
        let mut work = 0;
        for n in 0..count {
            let mut context = wide();
            step(&after(&make(), n), &mut context).unwrap();
            // The unit of the call is not one of the cursor.
            work += context.work_used() - 1;
        }
        let (state, alone) = driven(&make(), count);
        let label = stored_name(&state);
        assert_eq!(alone, work, "{label}");
        same_state(&label, &state, &after(&make(), count));
    }
}

/// It is the same where functions are called: a `map` and a `filter` in a `zip` that
/// nothing else holds, and ones that do not change, since another iterator holds them.
#[test]
fn the_work_with_functions_does_not_depend_on_other_holders() {
    let make = || {
        let left = map(&range(0, 3, 1), "fn inc(x) = x + 1");
        let right = filter(&counter(0, 1), BIG);
        (zip(&left, &right), [left, right])
    };
    let collect = |iterator: &IteratorValue| {
        let mut context = wide();
        let list = materialize(iterator, &mut context).unwrap();
        assert_eq!(context.retained(), Storage::ZERO);
        (list.display(&mut wide()).unwrap(), context.work_used())
    };
    let (shared, parts) = make();
    let before = parts.each_ref().map(stored);
    let with = collect(&shared);
    assert_eq!(with.0, "list(tuple(1, 2), tuple(2, 3), tuple(3, 4))");
    assert_eq!(parts.each_ref().map(stored), before);
    let (alone, parts) = make();
    drop(parts);
    assert_eq!(collect(&alone), with);

    // And step by step, where the iterator of the step before is held or is not.
    let steps = |is_held: bool| {
        let (mut iterator, parts) = make();
        let mut held = is_held.then(|| parts.to_vec());
        drop(parts);
        let mut context = wide();
        let mut seen = Vec::new();
        for _ in 0..9 {
            let advance = step(&iterator, &mut context).unwrap();
            seen.push(shown(&advance.outcome));
            let before = std::mem::replace(&mut iterator, advance.next);
            if let Some(held) = &mut held {
                held.push(before);
            }
        }
        (seen, stored(&iterator), context.work_used())
    };
    assert_eq!(steps(true), steps(false));
}

#[test]
fn cancellation_deadline_and_stricter_receiving_limits_cover_retained_inputs() {
    let iterator = range(0, 2, 1);
    let flag = CancelFlag::new();
    flag.cancel();
    let mut context = Context::new(roomy(), flag);
    let error = step(&iterator, &mut context).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Cancelled);
    assert_eq!(context.work_used(), 0);
    let probe = Box::new(CancelFlag::new());
    let mut context = Context::with_observers(roomy(), Box::new(Ticks(5)), probe).with_deadline(1);
    let error = step(&iterator, &mut context).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::DeadlineExceeded);
    assert_eq!(context.work_used(), 0);
    same_state("no step", &iterator, &range(0, 2, 1));

    // The receiver allows one bit: the step that yields 0 passes, although the
    // iterator holds 3 and 4, and the step that yields 3 fails.
    let retained = range(0, 4, 3);
    let limits = roomy().with_max_integer_bits(1);
    let first = step(&retained, &mut tight(limits)).unwrap();
    assert_eq!(shown(&first.outcome), "0");
    for error in [
        step(&first.next, &mut tight(limits)).unwrap_err(),
        materialize(&retained, &mut tight(limits)).unwrap_err(),
    ] {
        assert_eq!(limit_of(&error), LimitField::IntegerBits);
    }
    same_state("stricter bits", &first.next, &after(&range(0, 4, 3), 1));

    let readings = Arc::new(AtomicU64::new(0));
    let probe = Box::new(CancelAt { readings, at: 5 });
    let mut context = Context::with_observers(roomy(), Box::new(Ticks(0)), probe);
    let error = beside(|c| materialize(&iterator, c), &mut context).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Cancelled);
    assert!(context.work_used() > 0);
    same_state("cancelled", &iterator, &range(0, 2, 1));
}

#[test]
fn accumulator_admission_includes_the_live_cursor_before_append() {
    let iterator = elements(&first(2));
    let cursor = iterator.storage();
    assert_eq!(cursor, Storage::new(5, 24 + 1 + 19));
    // The list with the first element, and with both.
    let (one, two) = (Storage::new(2, 8 + 5), Storage::new(3, 8 + 5 + 6));
    let refused = |nodes, bytes| {
        let limits = roomy().with_max_nodes(nodes).with_max_storage_bytes(bytes);
        let error = materialize(&iterator, &mut tight(limits)).unwrap_err();
        limit_of(&error)
    };
    // The cursor fits beside the first list, and each list fits by itself; the
    // cursor and the second list do not fit together.
    let nodes = cursor.nodes + one.nodes;
    let bytes = cursor.bytes + two.bytes;
    assert!(two.nodes <= nodes);
    assert_eq!(refused(nodes, bytes), LimitField::Nodes);
    assert_eq!(refused(nodes + 1, bytes - 1), LimitField::StorageBytes);
    let limits = roomy()
        .with_max_nodes(nodes + 1)
        .with_max_storage_bytes(bytes);
    let list = materialize(&iterator, &mut tight(limits)).unwrap();
    assert_eq!(numbers(&list), "(1 2)");
    same_state("refused", &iterator, &elements(&first(2)));

    // The empty list counts from the first step on: beside the cursor alone, and
    // beside one that holds a byte more than after its only element.
    for (count, storage) in [
        (0, Storage::new(1 + 3, 8 + 24 + 8)),
        (1, Storage::new(1 + 4 + 1, 8 + (24 + 1 + 13) + 5)),
    ] {
        let iterator = elements(&first(count));
        needs_storage("a short list", storage, |c| materialize(&iterator, c));
    }
}

/// A value that does not fit is refused before its copy is charged: the work is
/// that of the call, of the way to the leaf and of reading what is refused.
#[test]
fn values_beyond_a_limit_are_refused_before_their_charge() {
    let nodes = |nodes| roomy().with_max_nodes(nodes);
    let choices = permutations(&first(3), 3);
    for (iterator, limits, field, work) in [
        (
            counter(4, 1),
            roomy().with_max_integer_bits(2),
            LimitField::IntegerBits,
            2,
        ),
        (counter(0, 1), nodes(4), LimitField::Nodes, 2),
        (repeat(&number(1)), nodes(3), LimitField::Nodes, 2),
        // The access of the element and two steps for its cost.
        (elements(&first(1)), nodes(4), LimitField::Nodes, 2 + 3),
        // One source and three positions; then the empty tuple with its (1, 8), and
        // two steps for the cost of the first element, which fits by itself and not in
        // the tuple.
        (choices.clone(), nodes(6), LimitField::Nodes, 2 + 4),
        (choices, nodes(7), LimitField::Nodes, 2 + 4 + 9 + 2),
    ] {
        let mut context = tight(limits);
        let error = step(&iterator, &mut context).unwrap_err();
        assert_eq!(limit_of(&error), field, "{}", stored_name(&iterator));
        assert_eq!(context.work_used(), work, "{}", stored_name(&iterator));
        assert_eq!(context.retained(), Storage::ZERO);
    }
}

#[test]
fn existing_iterator_measurement_does_not_recount_frames_but_copy_reserves_pending() {
    let limits = roomy().with_max_nodes(100);
    let iterator = range(0, 2, 1);
    let framed = || {
        let mut context = tight(limits);
        let frame = context.enter_frame().unwrap();
        context.set_frame_cost(&frame, Storage::new(96, 0)).unwrap();
        context
    };
    let reserved = || {
        let mut context = tight(limits);
        let _ = context.reserve(Storage::new(96, 8)).unwrap();
        context
    };
    for (mut context, frames) in [(framed(), 1), (reserved(), 0)] {
        let (work, retained) = (context.work_used(), context.retained());
        assert_eq!(iterator.storage(), Storage::new(5, 40));
        assert_eq!(iterator.forecast(), &exactly(2));
        assert_eq!(context.work_used(), work);
        for error in [
            step(&iterator, &mut context).unwrap_err(),
            materialize(&iterator, &mut context).unwrap_err(),
        ] {
            assert_eq!(limit_of(&error), LimitField::Nodes);
            assert_eq!(context.retained(), retained);
            assert_eq!(context.open_frames(), frames);
        }
    }
    // The step needs (6, 45): the iterator after it, whose next integer has one
    // bit more, and the integer that it yields.
    let mut context = tight(limits.with_max_nodes(96 + 6));
    let _ = context.reserve(Storage::new(96, 8)).unwrap();
    let advance = step(&iterator, &mut context).unwrap();
    assert_eq!(shown(&advance.outcome), "0");
    assert_eq!(advance.next.storage(), Storage::new(5, 41));
    let run = |c: &mut Context| step(&iterator, c);
    needs_storage("a range", Storage::new(6, 45), run);
}

/// The limits stop the collection also when the work has none, element by
/// element: the forecast passes, since it counts one node for each of the 16
/// pairs. A string of 40 bytes costs (1, 48), so the iterator costs
/// `(12, 24 + 1 + 32 + 2 * 200)`, and the list with n pairs `(1 + 3n, 8 + 104n)`.
#[test]
fn storage_limits_hold_without_a_work_limit() {
    let source = list_of(&vec![text(&"0123456789".repeat(4)); 4]);
    let pairs = product(&[source.clone(), source]);
    assert_eq!(pairs.storage(), Storage::new(12, 457));
    for (nodes, bytes, field) in [
        (40, 1_000_000, LimitField::Nodes),
        (1_000, 1_000, LimitField::StorageBytes),
    ] {
        let limits = Limits::new()
            .with_max_work(u64::MAX)
            .with_max_nodes(nodes)
            .with_max_storage_bytes(bytes);
        let mut context = tight(limits);
        pairs.preflight(&context).unwrap();
        let error = materialize(&pairs, &mut context).unwrap_err();
        assert_eq!(limit_of(&error), field);
        assert!(context.work_used() > 0);
        assert_eq!(context.retained(), Storage::ZERO);
    }
}

// ---------------------------------------------------------------------------
// Growth

/// `larger` is at most two and a half times `smaller`.
fn grows_with_the_steps(smaller: u64, larger: u64) {
    assert!(2 * larger <= 5 * smaller, "{smaller}, {larger}");
}

fn truths(length: usize) -> Value {
    list_of(&vec![truth(true); length])
}

// A loop of a program makes the steps that `iter-step` makes, and a program without a
// loop makes none.
#[test]
fn a_loop_of_a_program_makes_the_steps_of_its_iterator() {
    let steps = |input: &str| {
        let request = Request::new("program", "", input);
        let (outcome, calls) = with_calls(|| execute(&request, &mut wide()));
        assert!(outcome.result().is_ok(), "{input}");
        calls.nodes
    };
    assert_eq!(steps("{ [1, 2, 3] }"), 0);
    let [three, six] = ["[1, 2, 3]", "[1, 2, 3, 4, 5, 6]"]
        .map(|list| steps(&format!("{{ for x in {list} do {{ x }} }}")));
    assert_eq!(six - three, 3);
}

#[test]
fn doubling_a_list_multiplies_the_cost_calls_of_its_materialization_by_at_most_two_and_a_half() {
    let [smaller, larger] = [1_024, 2_048].map(|length| {
        let iterator = elements(&truths(length));
        let mut context = wide();
        let (list, calls) = with_calls(|| materialize(&iterator, &mut context).unwrap());
        assert_eq!(list.as_list().unwrap().len(), length);
        // One cost of a node and one element for each step but the last.
        let (nodes, elements) = (length as u64, length as u64);
        assert_eq!(calls, Calls { nodes, elements });
        (calls, context.work_used())
    });
    grows_with_the_steps(smaller.0.nodes, larger.0.nodes);
    grows_with_the_steps(smaller.0.elements, larger.0.elements);
    grows_with_the_steps(smaller.1, larger.1);
}

#[test]
fn doubling_the_steps_multiplies_the_cost_calls_by_at_most_two_and_a_half() {
    let [smaller, larger] = [1_024, 2_048].map(|steps| {
        let mut iterator = elements(&truths(2 * steps));
        let mut context = wide();
        let ((), calls) = with_calls(|| {
            for _ in 0..steps {
                iterator = step(&iterator, &mut context).unwrap().next;
            }
        });
        let (nodes, elements) = (steps as u64, steps as u64);
        assert_eq!(calls, Calls { nodes, elements });
        (calls, context.work_used())
    });
    grows_with_the_steps(smaller.0.nodes, larger.0.nodes);
    grows_with_the_steps(smaller.0.elements, larger.0.elements);
    grows_with_the_steps(smaller.1, larger.1);

    // The work of a step does not depend on the length of the list: the call, the
    // path, the element with its copy (1, 1), one element less, and the stage
    // (1, 16) with a forecast of two bytes.
    for length in [1_025, 2_047] {
        let mut context = wide();
        step(&elements(&truths(length)), &mut context).unwrap();
        let work = 1 + 2 + (1 + 2 + (1 + 1)) + 1 + (1 + 16 + 2);
        assert_eq!(context.work_used(), work, "{length}");
    }
}

/// The charges of the worst move of `k` positions below `n`: all but the first
/// have no next value, so each place is searched, and then the first one moves
/// and all others are chosen again.
fn worst_move(n: usize, k: usize) -> u64 {
    let readings = Arc::new(AtomicU64::new(0));
    let probe = Box::new(CancelAt {
        readings: Arc::clone(&readings),
        at: u64::MAX,
    });
    let mut context = Context::with_observers(roomy(), Box::new(Ticks(0)), probe);
    let mut positions: Vec<usize> = (n - k + 1..n).chain([0]).rev().collect();
    let kind = EnumerationKind::Permutation;
    assert!(advance(kind, &[n], k, &mut positions, &mut context).unwrap());
    assert_eq!(positions[0], 1);
    readings.load(Ordering::Relaxed)
}

/// The numbers come from a separate model of the algorithm.
#[test]
fn the_work_of_a_permutation_step_is_cubic_in_its_positions_only() {
    let whole = [16, 32, 64].map(|n| worst_move(n, n));
    assert_eq!(whole, [1_923, 13_059, 95_747]);
    assert!(whole[1] <= 8 * whole[0] && whole[2] <= 8 * whole[1]);
    for n in [256, 512, 1_024] {
        assert_eq!(worst_move(n, 8), 323, "{n}");
    }
}

// ---------------------------------------------------------------------------
// Functions

/// Gives true for a number above 1.
const BIG: &str = "fn big(x) := { if x > 1 then { true } else { false } }";

/// The outcome of each of the first `count` steps.
fn outcomes(iterator: &IteratorValue, count: usize) -> Vec<String> {
    let outcome = |n| shown(&step(&after(iterator, n), &mut wide()).unwrap().outcome);
    (0..count).map(outcome).collect()
}

#[test]
fn a_map_gives_results_and_a_filter_gives_elements() {
    let three = range(0, 3, 1);
    let next = map(&three, "fn inc(x) = x + 1");
    assert_eq!(stored(&next), "map [range 0 3 1] by inc");
    assert_eq!(outcomes(&next, 5), ["1", "2", "3", "done", "done"]);
    assert_eq!(numbers(&run_through(&next)), "(1 2 3)");
    assert_eq!(stored(&after(&next, 4)), "map [range 3 3 1] by inc");

    let more = function("fn add(x) = x + k", &[("k", &number(10))]);
    let added = three.map(&more, &mut wide()).unwrap();
    assert_eq!(numbers(&run_through(&added)), "(10 11 12)");

    let big = filter(&range(0, 4, 1), BIG);
    assert_eq!(stored(&big), "filter [range 0 4 1] by big");
    assert_eq!(
        outcomes(&big, 6),
        ["skip", "skip", "2", "3", "done", "done"]
    );
    assert_eq!(numbers(&run_through(&big)), "(2 3)");

    // One in the other, and below a `zip`, which passes a skip on.
    let both = filter(&map(&three, "fn inc(x) = x + 1"), BIG);
    assert_eq!(numbers(&run_through(&both)), "(2 3)");
    let both = map(&filter(&three, BIG), "fn inc(x) = x + 1");
    assert_eq!(numbers(&run_through(&both)), "(3)");
    let pairs = zip(&list_iterator(&[7, 8, 9]), &filter(&range(0, 4, 1), BIG));
    let steps = [
        "skip",
        "skip",
        "skip",
        "tuple(7, 2)",
        "skip",
        "tuple(8, 3)",
        "skip",
        "done",
        "done",
    ];
    assert_eq!(outcomes(&pairs, 9), steps);

    // An element of any kind is the argument, and so is the result of any kind.
    let item = tuple_of(&[text("a"), number(2)]);
    let first = map(&repeat(&item), "fn first(t) := { run col-elem(t, 0) }");
    assert_eq!(outcomes(&first, 1), ["\"a\""]);
}

fn list_iterator(items: &[i64]) -> IteratorValue {
    elements(&list(items))
}

/// What a step and the list of all elements end in, and that both leave the iterator
/// as it was.
fn ends_in(iterator: &IteratorValue, check: impl Fn(Result<Settled<()>>)) {
    let before = stored(iterator);
    let mut context = wide();
    let done = |state: Option<MathState>| state.map_or(Settled::Value(()), Settled::State);
    check(beside(
        |c| Ok(done(iterator.step(c)?.state())),
        &mut context,
    ));
    check(beside(
        |c| Ok(done(iterator.materialize(c)?.state())),
        &mut context,
    ));
    assert_eq!(stored(iterator), before);
}

#[test]
fn a_filter_decides_by_a_truth_value_and_a_function_may_end_in_a_state() {
    let source = list_iterator(&[1, 2]);
    let undecided = |result: Result<Settled<()>>| {
        assert!(matches!(result, Ok(Settled::State(MathState::Undecided))));
    };
    ends_in(
        &filter(&source, "fn same(x) := { run col-equal(x, y) }"),
        undecided,
    );
    let branch = "fn sign(x) := { if y > 0 then { x } else { -x } }";
    ends_in(&map(&source, branch), undecided);
    ends_in(&filter(&source, branch), undecided);

    let fault = |kind: FaultKind| {
        move |result: Result<Settled<()>>| {
            let error = result.expect_err("an error");
            assert_eq!(error.kind(), ErrorKind::Fault(kind));
            assert_eq!((error.span(), error.frames().len()), (None, 0));
        }
    };
    ends_in(
        &filter(&source, "fn same(x) = x"),
        fault(FaultKind::Unsupported),
    );
    for apply in [map, filter] {
        let pole = apply(&source, "fn pole(x) = 1/(x - x)");
        ends_in(&pole, fault(FaultKind::DivisionByZero));
        let two = apply(&source, "fn two(x, y) = x");
        ends_in(&two, fault(FaultKind::InvalidBinding));
        let none = apply(&source, "fn none() = 1");
        ends_in(&none, fault(FaultKind::InvalidBinding));
    }

    // An error at a later element gives no part of the list, and the elements before
    // it come from the steps.
    let inverse = map(&range(-1, 2, 1), "fn inv(x) = 1/x");
    assert_eq!(outcomes(&inverse, 1), ["-1"]);
    let error = after(&inverse, 1).step(&mut wide()).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));
    let error = materialize(&inverse, &mut wide()).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));

    // Without an element nothing is called.
    let empty = map(&range(0, 0, 1), "fn two(x, y) = x");
    assert_eq!(outcomes(&empty, 1), ["done"]);
    for value in [number(1), list(&[1])] {
        for apply in [IteratorValue::map, IteratorValue::filter] {
            let error = apply(&source, &value, &mut wide()).unwrap_err();
            assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Unsupported));
        }
    }
}

/// The body gives its argument. The function costs (5, 12), for its name, its
/// parameter and its three nodes.
const ID: &str = "fn id(x) := { x }";

/// The steps with functions. A result takes one unit more, and so does the copy of the
/// element for the function of a `filter`. A call of `id` takes 13 units: one each to
/// open the frame, to count it, to set its cost, for the block, for the expression, for
/// the return and to go on with the step, and three each to bind and to read `x`. These
/// are nine charges, and one of no unit when the first call of the step starts the
/// machine; the forecast of the stage is another one.
fn steps_with_functions() -> Vec<StepBounds> {
    // While the function reads `x`, there are the iterator, which is the source (2, 17)
    // with (1, 8) and the stage (1, 16) with the function, the frame with the name and
    // the value, and the value that is read. A `filter` keeps the element as well.
    let held = Storage::new(3 + 6, 25 + 28);
    let (mapped, kept) = (
        Storage::new(held.nodes + 2, held.bytes + 3),
        Storage::new(held.nodes + 3, held.bytes + 4),
    );
    let call = 13 + 17;
    vec![
        (
            "map(repeat(true), id)",
            Box::new(|| map(&repeat(&truth(true)), ID)),
            0,
            [1 + 2 * 2 + 1 + (2 + 17) + call, 6 + 2 + (1 + 9) + 2],
            mapped,
            "true",
        ),
        (
            "filter(repeat(true), id)",
            Box::new(|| filter(&repeat(&truth(true)), ID)),
            0,
            [1 + 2 * 2 + 2 + (2 + 17) + call, 7 + 2 + (1 + 9) + 2],
            kept,
            "true",
        ),
        (
            "filter(repeat(false), id)",
            Box::new(|| filter(&repeat(&truth(false)), ID)),
            0,
            [1 + 2 * 2 + 2 + (2 + 17) + call, 7 + 2 + (1 + 9) + 2],
            kept,
            "skip",
        ),
        (
            "map(map(repeat(true), id), id)",
            Box::new(|| map(&map(&repeat(&truth(true)), ID), ID)),
            0,
            [1 + 2 * 3 + 2 + (2 + 17) + 2 * call, 9 + 2 + 1 + 2 * (9 + 2)],
            Storage::new(mapped.nodes + 6, mapped.bytes + 28),
            "true",
        ),
        (
            "map(range(0, 0), id)",
            Box::new(|| map(&range(0, 0, 1), ID)),
            0,
            // The range is at its end, and nothing is called.
            [1 + 2 * 2 + 1, 6],
            Storage::new(5 + 6, 37 + 28),
            "done",
        ),
    ]
}

/// The list of all elements with a function.
fn list_with_a_function() -> ListBounds {
    (
        "map(list(true, false), id)",
        Box::new(|| {
            let source = list_of(&[truth(true), truth(false)]);
            map(&elements(&source), ID)
        }),
        [
            1 + 9
                // The path, the element of the list, its forecast and its stage; the
                // call, and the forecast and the stage of the `map`.
                + 2 * (2 * 2 + 1 + (1 + 2 + 2) + 1 + 13)
                + 2 * (18 + 17)
                + 1
                // The elements in the list, the end, and the walk of the result.
                + 2 * 2
                + 2 * 2
                + (3 + 1),
            2 + 1 + 2 * (2 * 2 + 1 + (1 + 2 + 1 + 1 + 1) + 9 + 2) + 2 + 2 * 2 + 4,
        ],
        // The list with one element, the iterator without the byte of the forecast of
        // its source, and the call as in a step.
        Storage::new(2 + 11 + 2, 9 + 63 + 3),
        "list(true, false)",
    )
}

/// A `map` has the forecast of its source, and a `filter` only when this is 0 or
/// `Never`.
#[test]
fn a_filter_forecasts_only_the_end_and_endlessness() {
    use IteratorForecast::{Never, Unknown};
    let unknown = filter(&range(0, 2, 1), BIG);
    let rows = [
        (range(0, 0, 1), exactly(0), exactly(0)),
        (range(0, 300, 1), exactly(300), Unknown),
        (counter(0, 1), Never, Never),
        (unknown.clone(), Unknown, Unknown),
    ];
    for (source, mapped, kept) in rows {
        assert_eq!(map(&source, "fn id(x) = x").forecast(), &mapped);
        assert_eq!(filter(&source, BIG).forecast(), &kept);
    }
    // The last step that takes an element from the source settles it.
    assert_eq!(after(&unknown, 1).forecast(), &Unknown);
    assert_eq!(after(&unknown, 2).forecast(), &exactly(0));

    // A list of an unknown length is made, and a source without end is refused.
    assert_eq!(
        numbers(&run_through(&filter(
            &range(0, 300, 1),
            "fn no(x) := { false }"
        ))),
        "()"
    );
    let error = materialize(&filter(&counter(0, 1), BIG), &mut wide()).unwrap_err();
    assert_eq!(limit_of(&error), LimitField::Nodes);
}

// ---------------------------------------------------------------------------
// Random requests

/// An independent model of an iterator: what it yields, by plain integers and
/// indices. The choices of an enumeration are all made at once.
#[derive(Clone)]
enum Model {
    Range { next: i64, end: i64, step: i64 },
    Count { next: i64, step: i64 },
    Repeat(Value),
    Items { items: Vec<Value>, next: usize },
    Zip(Box<Model>, Box<Model>, Option<Value>),
}

impl Model {
    fn step(&mut self) -> IteratorStep {
        match self {
            Self::Range { next, end, step } => {
                if (*step > 0 && *next >= *end) || (*step < 0 && *next <= *end) {
                    return IteratorStep::Done;
                }
                *next += *step;
                IteratorStep::Yield(number(*next - *step))
            }
            Self::Count { next, step } => {
                *next += *step;
                IteratorStep::Yield(number(*next - *step))
            }
            Self::Repeat(value) => IteratorStep::Yield(value.clone()),
            Self::Items { items, next } => match items.get(*next) {
                None => IteratorStep::Done,
                Some(value) => {
                    *next += 1;
                    IteratorStep::Yield(value.clone())
                }
            },
            Self::Zip(left, right, pending) => match pending.take() {
                None => match left.step() {
                    IteratorStep::Yield(value) => {
                        *pending = Some(value);
                        IteratorStep::Skip
                    }
                    outcome => outcome,
                },
                Some(first) => match right.step() {
                    IteratorStep::Yield(value) => IteratorStep::Yield(tuple_of(&[first, value])),
                    outcome => {
                        *pending = Some(first);
                        outcome
                    }
                },
            },
        }
    }

    fn ends(&self) -> bool {
        match self {
            Self::Range { .. } | Self::Items { .. } => true,
            Self::Count { .. } | Self::Repeat(_) => false,
            Self::Zip(left, right, _) => left.ends() || right.ends(),
        }
    }

    /// The elements to come, and the steps up to and including the one that ends
    /// the model.
    fn rest(&self) -> (Vec<Value>, usize) {
        let mut model = self.clone();
        let mut items = Vec::new();
        let mut steps = 1;
        loop {
            match model.step() {
                IteratorStep::Done => return (items, steps),
                IteratorStep::Skip => {}
                IteratorStep::Yield(value) => items.push(value),
            }
            steps += 1;
        }
    }

    fn forecast(&self) -> IteratorForecast {
        if self.ends() {
            exactly(self.rest().0.len() as u64)
        } else {
            IteratorForecast::Never
        }
    }
}

fn random_value(sequence: &mut Sequence, depth: usize) -> Value {
    let kinds = if depth == 0 { 4 } else { 9 };
    match sequence.index(kinds) {
        0 => number(sequence.next_in(-9, 300)),
        1 => truth(sequence.index(2) == 0),
        2 => text(sequence.pick(&["", "a", "é"])),
        3 => list_of(&[]),
        kind @ (4 | 5) => {
            let length = sequence.index(3);
            let items: Vec<Value> = (0..length)
                .map(|_| random_value(sequence, depth - 1))
                .collect();
            if kind == 4 {
                list_of(&items)
            } else {
                tuple_of(&items)
            }
        }
        6 => {
            let key = *sequence.pick(&["a", "b"]);
            record_of(key, &random_value(sequence, depth - 1))
        }
        7 => {
            let key = *sequence.pick(&[1, 2]);
            map_of(key, &random_value(sequence, depth - 1))
        }
        _ => valued(repeat(&random_value(sequence, depth - 1))),
    }
}

/// An iterator made by the constructor that `kind` counts, with its model; a zip
/// has at most `depth` stages above its leaves.
fn random_iterator(sequence: &mut Sequence, kind: usize, depth: usize) -> (IteratorValue, Model) {
    let source = |sequence: &mut Sequence, most: usize| -> Vec<Value> {
        let length = sequence.index(most + 1);
        (0..length).map(|_| random_value(sequence, 2)).collect()
    };
    // All choices of one position below each width that `keep` takes, by
    // counting.
    let choices = |sources: &[&[Value]], keep: fn(&[usize]) -> bool| {
        let count: usize = sources.iter().map(|source| source.len()).product();
        let mut items = Vec::new();
        for mut index in 0..count {
            let mut positions = Vec::new();
            for source in sources.iter().rev() {
                positions.insert(0, index % source.len());
                index /= source.len();
            }
            if keep(&positions) {
                let chosen = positions.iter().zip(sources);
                let tuple: Vec<Value> = chosen.map(|(at, from)| from[*at].clone()).collect();
                items.push(tuple_of(&tuple));
            }
        }
        Model::Items { items, next: 0 }
    };
    let step = |sequence: &mut Sequence| *sequence.pick(&[-7, -3, -1, 1, 2, 5]);
    match kind {
        0 => {
            let (start, by) = (sequence.next_in(-9, 300), step(sequence));
            let end = start + sequence.next_in(-2, 7) * by + sequence.next_in(-1, 1);
            let model = Model::Range {
                next: start,
                end,
                step: by,
            };
            (range(start, end, by), model)
        }
        1 => {
            let (start, by) = (sequence.next_in(-9, 300), step(sequence));
            let model = Model::Count {
                next: start,
                step: by,
            };
            (counter(start, by), model)
        }
        2 => {
            let value = random_value(sequence, 2);
            (repeat(&value), Model::Repeat(value))
        }
        3 => {
            let items = source(sequence, 6);
            (elements(&list_of(&items)), Model::Items { items, next: 0 })
        }
        4 => {
            let count = sequence.index(4);
            let sources: Vec<Vec<Value>> = (0..count).map(|_| source(sequence, 3)).collect();
            let lists: Vec<Value> = sources.iter().map(|items| list_of(items)).collect();
            let slices: Vec<&[Value]> = sources.iter().map(Vec::as_slice).collect();
            (product(&lists), choices(&slices, |_| true))
        }
        5 | 6 => {
            let items = source(sequence, 4);
            let k = sequence.index(4);
            let sources = vec![items.as_slice(); k];
            if kind == 5 {
                let distinct = |positions: &[usize]| {
                    let places = 0..positions.len();
                    places
                        .into_iter()
                        .all(|i| !positions[..i].contains(&positions[i]))
                };
                (
                    permutations(&list_of(&items), k),
                    choices(&sources, distinct),
                )
            } else {
                let increasing =
                    |positions: &[usize]| positions.windows(2).all(|pair| pair[0] < pair[1]);
                (
                    combinations(&list_of(&items), k),
                    choices(&sources, increasing),
                )
            }
        }
        _ => {
            let kinds = if depth <= 1 { 7 } else { 8 };
            let kind = sequence.index(kinds);
            let (left, left_model) = random_iterator(sequence, kind, depth - 1);
            let (right, right_model) = if sequence.index(4) == 0 {
                (left.clone(), left_model.clone())
            } else {
                let kind = sequence.index(kinds);
                random_iterator(sequence, kind, depth - 1)
            };
            let model = Model::Zip(Box::new(left_model), Box::new(right_model), None);
            (zip(&left, &right), model)
        }
    }
}

/// Compares every step of an iterator with its model: the outcome, the forecast,
/// and the cost by its formula. An iterator that ends is stepped to its end and
/// gives the same list at once, and one cursor reaches the same state with the
/// same work. Then the request runs under a limit or a cancellation at random,
/// where it ends with the same result or with the error of what stopped it, and
/// leaves its iterator equal to one that was made apart.
#[test]
fn random_requests_end_with_their_value_or_a_listed_error() {
    let mut sequence = Sequence::new(0xC011_0049);
    // Values, elements, refused forecasts, work, nodes, bytes, cancellations.
    let mut ends = [0_u32; 7];
    for index in 0..256_u64 {
        let draw = sequence.next_in(0, 99) as u64;
        case(format!("request {index}"), || {
            let make = || random_iterator(&mut Sequence::new(index), index as usize % 8, 3);
            let (iterator, mut model) = make();
            let (expected, count) = if model.ends() {
                let (items, count) = model.rest();
                (Some(items), count)
            } else {
                (None, 12)
            };
            let mut state = iterator.clone();
            let mut work = 0;
            for _ in 0..count {
                let mut context = wide();
                let advance = beside(|c| step(&state, c), &mut context).unwrap();
                work += context.work_used() - 1;
                state = advance.next;
                match (&advance.outcome, &model.step()) {
                    (IteratorStep::Yield(value), IteratorStep::Yield(expected)) => {
                        same_value("an element", value, expected);
                        ends[1] += 1;
                    }
                    (outcome, expected) => assert_eq!(shown(outcome), shown(expected)),
                }
                assert_eq!(state.forecast(), &model.forecast());
                let cost = formula(&state.root).saturating_add(Storage::new(1, 8));
                assert_eq!(state.storage(), cost);
            }
            let (same, alone) = driven(&iterator, count);
            same_state("one cursor", &same, &state);
            assert_eq!(alone, work);

            // An iterator without an end is refused, and its request is a step.
            let run = |c: &mut Context| match &expected {
                Some(_) => Ok(Some(materialize(&iterator, c)?)),
                None => match step(&iterator, c)?.outcome {
                    IteratorStep::Yield(value) => Ok(Some(value)),
                    _ => Ok(None),
                },
            };
            let readings = Arc::new(AtomicU64::new(0));
            let cancelling = |at| {
                readings.store(0, Ordering::Relaxed);
                let readings = Arc::clone(&readings);
                let probe = Box::new(CancelAt { readings, at });
                Context::with_observers(roomy(), Box::new(Ticks(0)), probe)
            };
            let mut context = cancelling(u64::MAX);
            let whole = beside(run, &mut context).unwrap();
            let charges = readings.load(Ordering::Relaxed);
            if let Some(items) = &expected {
                same_value("the list", whole.as_ref().unwrap(), &list_of(items));
            } else {
                let mut context = wide();
                let error = materialize(&iterator, &mut context).unwrap_err();
                assert_eq!(limit_of(&error), LimitField::Nodes);
                assert_eq!(context.work_used(), 0);
                ends[2] += 1;
            }

            let part = |whole: u64| whole * draw / 80;
            let result_cost = whole.as_ref().map_or(Storage::ZERO, StorageCost::storage);
            let cost = iterator.storage().saturating_add(result_cost);
            let (nodes, bytes) = (HELD.nodes + part(cost.nodes), HELD.bytes + part(cost.bytes));
            let (end, mut context) = match index / 8 % 4 {
                0 => (3, tight(roomy().with_max_work(part(context.work_used())))),
                1 => (4, tight(roomy().with_max_nodes(nodes))),
                2 => (5, tight(roomy().with_max_storage_bytes(bytes))),
                _ => (6, cancelling(1 + part(charges))),
            };
            match beside(run, &mut context) {
                Ok(value) => {
                    ends[0] += 1;
                    match (&value, &whole) {
                        (Some(value), Some(whole)) => same_value("the result", value, whole),
                        _ => assert!(value.is_none() && whole.is_none()),
                    }
                }
                Err(error) => {
                    ends[end] += 1;
                    let field = [
                        LimitField::Work,
                        LimitField::Nodes,
                        LimitField::StorageBytes,
                    ];
                    match field.get(end - 3) {
                        Some(field) => assert_eq!(limit_of(&error), *field),
                        None => assert_eq!(error.kind(), ErrorKind::Cancelled),
                    }
                }
            }
            same_state("after the request", &iterator, &make().0);
        });
    }
    assert!(ends.iter().all(|count| *count >= 20), "{ends:?}");
}

// ---------------------------------------------------------------------------
// Depth

/// The levels that each way of [`CHAINS`] adds, counted by hand: one for each
/// stage and one for each container.
const LEVELS: [u64; 14] = [2, 1, 1, 1, 1, 2, 2, 2, 2, 2, 6, 1, 1, 2];

/// `value` has exactly `levels` levels: they are admitted, and one less is
/// refused.
fn has_levels(label: &str, value: &Value, levels: u64) {
    let check = |most| check_depth(value, &mut tight(roomy().with_max_depth(most)));
    check(levels).unwrap_or_else(|error| panic!("{label}: {error}"));
    if levels > 0 {
        let error = check(levels - 1).unwrap_err();
        assert_eq!(limit_of(&error), LimitField::Depth, "{label}");
    }
}

/// Four levels around a string: a list, a stage, a tuple and a record.
fn four_levels() -> Value {
    let inner = tuple_of(&[record_of("a", &text("é"))]);
    list_of(&[valued(repeat(&inner))])
}

#[test]
fn a_value_of_exactly_max_depth_levels_is_admitted() {
    let mut context = tight(roomy().with_max_depth(4));
    check_depth(&four_levels(), &mut context).unwrap();
    // Two steps for the value alone and two for each container with one element,
    // one for the stage and two for its value.
    assert_eq!(context.work_used(), 2 + 2 + (1 + 2) + 2 + 2);

    has_levels("a string", &text("é"), 0);
    has_levels("a number", &number(1), 0);
    has_levels("the empty list", &list_of(&[]), 1);
    has_levels("a range", &valued(range(0, 1, 1)), 1);
    has_levels("a count", &valued(counter(0, 1)), 1);
    has_levels("four levels", &four_levels(), 4);
    // The deepest part decides, wherever it is.
    let parts = [number(1), four_levels(), text("é"), list_of(&[])];
    has_levels("side by side", &list_of(&parts), 5);
    let sources = [first(1), list_of(&[four_levels()]), first(2)];
    has_levels("a source", &valued(product(&sources)), 6);
    for ((label, _, wrap), levels) in CHAINS.into_iter().zip(LEVELS) {
        // The value that is wrapped has a stage around a number. The function of the
        // innermost stage is one level deeper: it has two levels beside its source, or
        // three where it captures the value.
        let wrapped = wrap(&valued(counter(0, 1)));
        let applies = stored_name(wrapped.as_iterator().unwrap()).contains("function=");
        let inner = 1 + u64::from(applies);
        for depth in 1..=3 {
            let label = format!("{label}, depth {depth}");
            let value = nested(wrap, depth, 7);
            has_levels(&label, &value, inner + depth as u64 * levels);
        }
    }
}

#[test]
fn one_level_beyond_max_depth_is_refused() {
    let limits = roomy().with_max_depth(4);
    let context = &mut tight(limits);
    let deeper = list_of(&[four_levels()]);
    let error = check_depth(&deeper, context).unwrap_err();
    assert_eq!(limit_of(&error), LimitField::Depth);

    // Neither a constructor nor a step reads the depth of what an iterator
    // holds.
    let iterator = IteratorValue::list(&deeper, context).unwrap();
    let zip = iterator.zip(&iterator, context).unwrap();
    assert!(step(&zip, context).is_ok());
    let list = materialize(&iterator, context).unwrap();
    same_value("the elements", &list, &deeper);
    let tuples = IteratorValue::permutations(&deeper, 1, context).unwrap();
    let tuples = materialize(&tuples, context).unwrap();
    same_value(
        "the choices",
        &tuples,
        &list_of(&[tuple_of(&[four_levels()])]),
    );

    // What a step makes is checked by its own constructor: an integer is a term
    // of depth 1, and an element that is read or repeated is not looked into.
    for integers in [range(0, 1, 1), counter(0, 1)] {
        let error = step(&integers, &mut tight(roomy().with_max_depth(0))).unwrap_err();
        assert_eq!(limit_of(&error), LimitField::Depth);
        assert!(step(&integers, &mut tight(roomy().with_max_depth(1))).is_ok());
    }
    for values in [elements(&deeper), repeat(&deeper)] {
        assert!(step(&values, &mut tight(roomy().with_max_depth(0))).is_ok());
    }

    // The walk ends at the first level beyond the limit: the value, then a step
    // for each stage and one for its value, up to the fifth stage.
    let deep = nested(CHAINS[1].2, 1_000, 7);
    let context = &mut tight(limits);
    let error = check_depth(&deep, context).unwrap_err();
    assert_eq!(limit_of(&error), LimitField::Depth);
    assert_eq!(context.work_used(), 1 + 2 * 4 + 1);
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
        Stage::Map { source, function } | Stage::Filter { source, function } => {
            vec![formula(source), function.storage()]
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
        map(&side(), "fn f(x) = x"),
        map(&side(), "fn g(x) = x"),
        map(&side(), "fn f(y) = y"),
        map(&side(), "fn f(x) = x + k"),
        map(&counter(0, 1), "fn f(x) = x"),
        map(&map(&side(), "fn f(x) = x"), "fn f(x) = x"),
        side().map(&captured(1), &mut wide()).unwrap(),
        side().map(&captured(2), &mut wide()).unwrap(),
        filter(&side(), "fn f(x) = x"),
        filter(&counter(0, 1), "fn f(x) = x"),
    ]
}

/// A function that has captured `n` as `k`.
fn captured(n: i64) -> Value {
    function("fn f(x) = x + k", &[("k", &number(n))])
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
                let context = &mut wide();
                let (result, peak) = with_work_peak(|| check_depth(&value, context));
                assert!(result.is_ok() && peak <= 8, "{width} {label}, depth {peak}");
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
const CHAINS: [(&str, usize, Wrap); 14] = [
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
    ("the source of a map", 1, |v| {
        valued(map(v.as_iterator().unwrap(), "fn f(x) = x"))
    }),
    ("the source of a filter", 1, |v| {
        valued(filter(v.as_iterator().unwrap(), "fn f(x) = x"))
    }),
    ("a captured value", 2, |v| {
        let function = function("fn f(x) = x + k", &[("k", v)]);
        valued(counter(0, 1).map(&function, &mut wide()).unwrap())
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

/// Builds, steps, compares, copies, displays and releases a chain on a small
/// stack. `make` builds it anew by every call, and `outcome` is that of the first
/// step.
fn passes_every_operation(make: impl Fn() -> IteratorValue, outcome: &str) {
    let (iterator, again) = (make(), make());
    let advance = step(&iterator, &mut wide()).unwrap();
    assert_eq!(advance.outcome.name(), outcome);
    let other = step(&again, &mut wide()).unwrap();
    assert!(advance.next.equals(&other.next, &mut wide()).unwrap());
    // The step has left the chain as it was.
    assert!(iterator.equals(&make(), &mut wide()).unwrap());
    let copy = iterator.clone();
    drop((iterator, advance));
    let (value, again) = (valued(copy), valued(again));
    assert!(value.stored_eq(&again, &mut wide()).unwrap());
    let copy = value.clone_checked(&mut wide()).unwrap();
    assert!(copy.display(&mut wide()).unwrap().starts_with("iterator("));
    assert!(check_depth(&copy, &mut wide()).is_err());
    drop((value, again, other));
    drop(copy);
}

impl IteratorStep {
    fn name(&self) -> &'static str {
        match self {
            Self::Done => "done",
            Self::Skip => "skip",
            Self::Yield(value) => value.kind_name(),
        }
    }
}

#[test]
fn a_hundred_thousand_nested_zips_use_a_fixed_stack() {
    on_small_stack(|| {
        let chain = |end| {
            let side = counter(0, 1);
            let mut iterator = range(0, end, 1);
            for _ in 0..100_000 {
                iterator = zip(&iterator, &side);
            }
            iterator
        };
        passes_every_operation(|| chain(0), "done");
        passes_every_operation(|| chain(1), "skip");
        let list = materialize(&chain(0), &mut wide()).unwrap();
        assert_eq!(numbers(&list), "()");
    });
}

#[test]
fn a_hundred_thousand_nested_maps_and_filters_use_a_fixed_stack() {
    on_small_stack(|| {
        let (next, every) = (
            function("fn inc(x) = x + 1", &[]),
            function("fn all(x) := { true }", &[]),
        );
        let maps = || {
            let mut iterator = range(0, 2, 1);
            for _ in 0..100_000 {
                iterator = iterator.map(&next, &mut wide()).unwrap();
            }
            iterator
        };
        passes_every_operation(maps, "term");
        let list = materialize(&maps(), &mut wide()).unwrap();
        assert_eq!(numbers(&list), "(100000 100001)");
        let filters = || {
            let mut iterator = range(0, 2, 1);
            for _ in 0..100_000 {
                iterator = iterator.filter(&every, &mut wide()).unwrap();
            }
            iterator
        };
        passes_every_operation(filters, "term");
        assert_eq!(
            numbers(&materialize(&filters(), &mut wide()).unwrap()),
            "(0 1)"
        );
    });
}

#[test]
fn a_hundred_thousand_alternating_lists_and_iterators_use_a_fixed_stack() {
    on_small_stack(|| {
        // Every turn adds a list and an iterator.
        let chain = || {
            let mut iterator = repeat(&number(7));
            for _ in 0..50_000 {
                iterator = repeat(&list_of(&[valued(iterator)]));
            }
            iterator
        };
        passes_every_operation(chain, "list");
        let whole = list_of(&[valued(chain())]);
        let list = materialize(&elements(&whole), &mut wide()).unwrap();
        assert!(
            list.stored_eq(&list_of(&[valued(chain())]), &mut wide())
                .unwrap()
        );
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
