//! Tests of the constructors of iterators: the stages that they store, their
//! refusals and their resource bounds. The arithmetic of enumerations is
//! tested in `enumeration`.

use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use super::enumeration::EnumerationKind;
use super::{IteratorForecast, IteratorValue, Stage};
use crate::context::{CancelFlag, CancelProbe, Clock, Storage};
use crate::number::{Integer, Rational};
use crate::term::Term;
use crate::value::{List, Value};
use crate::{Context, Error, ErrorKind, FaultKind, LimitField, LimitId, Limits, Result, Truth};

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

fn list_of(items: &[Value]) -> Value {
    let list = List::from_values(items, &mut wide()).unwrap();
    Value::from_list(list, &mut wide()).unwrap()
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
    match &iterator.root.stage {
        Stage::Range { next, end, step } => format!("range {next} {end} {step}"),
        Stage::Count { next, step } => format!("count {next} {step}"),
        Stage::Repeat(value) => format!("repeat {}", numbers(value)),
        Stage::List { source, position } => format!("list {} at {position}", numbers(source)),
        Stage::Zip { .. } => panic!("no constructor makes a zip"),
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

/// The cost of the value of `iterator`: one node and eight bytes beside the
/// root.
fn cost(iterator: &IteratorValue) -> Storage {
    iterator.root.cost.saturating_add(Storage::new(1, 8))
}

#[test]
fn constructors_store_the_first_state_with_its_forecast_and_cost() {
    for (label, construct, stage, forecast, storage, _) in inputs() {
        let iterator = construct(&mut wide()).unwrap();
        assert_eq!(stored(&iterator), stage, "{label}");
        assert_eq!(iterator.forecast(), &forecast, "{label}");
        assert_eq!(cost(&iterator), storage, "{label}");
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
        assert_eq!(cost(&iterator), Storage::new(2, 25));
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
        assert_eq!(cost(&iterator), Storage::new(3, 32));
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

/// Runs `construct` beside the reservation `HELD`, which it must leave as it
/// is, also when it fails.
fn beside(construct: &Construct, context: &mut Context) -> Result<IteratorValue> {
    let held = context.reserve(HELD).unwrap();
    let result = construct(context);
    assert_eq!(context.retained(), HELD);
    context.release(held);
    assert_eq!(context.retained(), Storage::ZERO);
    result
}

/// Every constructor passes with exactly the work and the storage of its row
/// and names the limit when it has one unit less; cancelled at any of its
/// charges, or past its deadline, it returns the error alone. A failure leaves
/// the arguments as they were, so the last run stores the same stage.
#[test]
fn iterators_are_built_within_their_exact_bounds() {
    for (label, construct, stage, _, storage, work) in inputs() {
        let limited = |limits, field| {
            let error = beside(&construct, &mut tight(limits)).unwrap_err();
            assert_eq!(limit_of(&error), field, "{label}");
        };
        let readings = Arc::new(AtomicU64::new(0));
        let cancelling = |at| {
            let probe = CancelAt {
                readings: Arc::clone(&readings),
                at,
            };
            Context::with_observers(roomy(), Box::new(Ticks(0)), Box::new(probe))
        };
        let mut whole = cancelling(u64::MAX);
        beside(&construct, &mut whole).unwrap();
        let charges = readings.swap(0, Ordering::Relaxed);
        assert_eq!(whole.work_used(), work, "{label}");

        let mut exact = tight(roomy().with_max_work(work));
        beside(&construct, &mut exact).unwrap();
        assert_eq!(exact.work_used(), work, "{label}");
        limited(roomy().with_max_work(work - 1), LimitField::Work);

        let nodes = storage.nodes + HELD.nodes;
        let bytes = storage.bytes + HELD.bytes;
        let limits = roomy().with_max_nodes(nodes).with_max_storage_bytes(bytes);
        beside(&construct, &mut tight(limits)).unwrap();
        limited(limits.with_max_nodes(nodes - 1), LimitField::Nodes);
        limited(
            limits.with_max_storage_bytes(bytes - 1),
            LimitField::StorageBytes,
        );

        for at in 1..=charges {
            readings.store(0, Ordering::Relaxed);
            let error = beside(&construct, &mut cancelling(at)).unwrap_err();
            assert_eq!(error.kind(), ErrorKind::Cancelled, "{label}, charge {at}");
        }
        // The first charge reads the clock, which is past the deadline.
        let mut expired =
            Context::with_observers(roomy(), Box::new(Ticks(5)), Box::new(CancelFlag::new()))
                .with_deadline(1);
        let error = beside(&construct, &mut expired).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::DeadlineExceeded, "{label}");

        assert_eq!(stored(&construct(&mut wide()).unwrap()), stage, "{label}");
    }
}
