//! The resource bounds of the constructions, reads, slices and concatenations
//! of collection values: exact limits, interruption at the charges, unchanged
//! inputs, deep nesting and random requests. Slices and concatenations have no
//! public operation yet and are composed here of the functions of the trees
//! and strings that they are planned to call.

use super::incremental::generate_value;
use super::interruption::{CancelAt, Ticks};
use super::values::{list, map, number, record, string, truth, tuple, wide};
use super::*;
use crate::value::collection::{admitted, charge_copy};
use crate::value::collection::{text, tree};

/// The temporary that every request below finds reserved.
const HELD: Storage = Storage::new(2, 16);

/// The operation of a request, over inputs that it borrows.
type Run<'a> = &'a dyn Fn(&mut Context) -> Result<Value>;

/// The value or the fault that a request ends with.
type Expected = std::result::Result<Value, FaultKind>;

/// One request, with its inputs and independent copies of them.
struct Request<'a> {
    label: String,
    run: Run<'a>,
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

impl Request<'_> {
    fn ends_as_expected(&self, result: &Result<Value>) {
        let label = &self.label;
        match (result, &self.expected) {
            (Ok(found), Ok(value)) => assert!(stored_equal(found, value), "{label}"),
            (Err(error), Err(kind)) => assert_eq!(error.kind(), ErrorKind::Fault(*kind), "{label}"),
            (found, _) => panic!("{label}: {found:?}"),
        }
    }

    /// The request passes with exactly the work and the storage that it needs
    /// and names the limit when it has one unit less; every interruption ends
    /// it as `Cancelled` or `DeadlineExceeded`.
    fn check(&self) {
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
        if let Ok(value) = &self.expected {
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

        for at in interrupted(charges) {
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
    }

    fn is_limited(&self, limits: Limits, field: LimitField) {
        let mut context = Context::new(limits, CancelFlag::new());
        let error = beside(self.run, &mut context).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::ResourceLimit, "{}", self.label);
        assert_eq!(limit_of(&error), field, "{}", self.label);
    }
}

fn check(label: impl Into<String>, inputs: Vec<(Value, Value)>, expected: Expected, run: Run<'_>) {
    let request = Request {
        label: label.into(),
        run,
        expected,
        inputs,
    };
    request.check();
}

fn fault(kind: FaultKind, message: &'static str) -> Error {
    Error::new(kind, None, message)
}

/// Whether the range `lo..hi` lies within a value of `length` elements.
fn within(length: usize, lo: usize, hi: usize) -> Result<()> {
    match slice_bounds(length, lo, hi) {
        SliceBounds::Within => Ok(()),
        SliceBounds::EndBeyond => Err(fault(FaultKind::Unsupported, "the end is out of range")),
        SliceBounds::StartAfterEnd => Err(fault(
            FaultKind::InvalidInterval,
            "the start is after the end",
        )),
    }
}

/// The elements `lo..hi`, after their cost with a container is admitted and
/// charged.
fn slice_items(
    items: &[Tree<Value>],
    lo: usize,
    hi: usize,
    context: &mut Context,
) -> Result<Vec<Tree<Value>>> {
    context.charge(1)?;
    within(items.len(), lo, hi)?;
    let cost = cost_range(items, lo, hi, context)?.and_then(|cost| add_cost(container(), cost));
    let cost = admitted(cost, context)?;
    charge_copy(cost, context)?;
    copy_range(items, lo, hi, context)
}

/// The characters `lo..hi` of `source` as a value.
fn slice_text(source: &str, lo: usize, hi: usize, context: &mut Context) -> Result<Value> {
    context.charge(1)?;
    within(char_count(source, context)?, lo, hi)?;
    let start = char_offset(source, lo, context)?;
    let end = char_offset(source, hi, context)?;
    let cost = admitted(tree::text_cost(&source[start..end]), context)?;
    charge_copy(cost, context)?;
    let slice = text::text_slice(source, lo, hi, context)?;
    Value::from_text(Text(slice), context)
}

/// The elements of `left` and then those of `right`, after their cost with a
/// container is admitted and charged.
fn join_items(
    left: &[Tree<Value>],
    right: &[Tree<Value>],
    context: &mut Context,
) -> Result<Vec<Tree<Value>>> {
    let tail = cost_items(right, context)?;
    let cost = cost_items(left, context)?
        .and_then(|cost| add_cost(container(), cost))
        .and_then(|cost| add_cost(cost, tail?));
    let cost = admitted(cost, context)?;
    charge_copy(cost, context)?;
    concat_items(left, right, context)
}

fn join_text(left: &str, right: &str, context: &mut Context) -> Result<Value> {
    let cost =
        tree::text_cost(left).and_then(|cost| add_cost(cost, Storage::new(0, right.len() as u64)));
    let cost = admitted(cost, context)?;
    charge_copy(cost, context)?;
    Value::from_text(Text(concat_text(left, right, context)?), context)
}

fn slice(value: &Value, lo: usize, hi: usize, context: &mut Context) -> Result<Value> {
    if let Some(text) = value.as_text() {
        return slice_text(text.as_str(), lo, hi, context);
    }
    if let Some(list) = value.as_list() {
        return Value::from_list(List(slice_items(&list.0, lo, hi, context)?), context);
    }
    let items = &value.as_tuple().unwrap().0;
    Value::from_tuple(Tuple(slice_items(items, lo, hi, context)?), context)
}

fn join(left: &Value, right: &Value, context: &mut Context) -> Result<Value> {
    if let (Some(left), Some(right)) = (left.as_text(), right.as_text()) {
        return join_text(left.as_str(), right.as_str(), context);
    }
    if let (Some(left), Some(right)) = (left.as_list(), right.as_list()) {
        return Value::from_list(List(join_items(&left.0, &right.0, context)?), context);
    }
    let (left, right) = (left.as_tuple().unwrap(), right.as_tuple().unwrap());
    Value::from_tuple(Tuple(join_items(&left.0, &right.0, context)?), context)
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
    let source = "aé中😀b";
    assert_eq!((source.chars().count(), source.len()), (5, 11));
    check("a string", Vec::new(), Ok(string(source)), &|c| {
        construct_text(source, c)
    });
}

// Every charge is interrupted at 64 levels, and 192 of them at 8,191 levels,
// the deepest nesting that the default node limit admits.
#[test]
fn deep_sequences_are_constructed_within_their_exact_bounds() {
    on_small_stack(|| {
        for depth in [64, 8_191] {
            for tuples in [false, true] {
                let inner = [nested(depth - 1, tuples)];
                let snapshot = nested(depth - 1, tuples);
                let expected = nested(depth, tuples);
                assert_eq!(expected.storage().nodes, depth as u64 + 1);
                check(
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
        }
    });
}

// Every charge is interrupted for 40 entries, and 192 of them for 4,000. The
// keys come in descending order.
#[test]
fn wide_keyed_containers_are_constructed_within_their_exact_bounds() {
    for count in [40_i64, 4_000] {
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
        check(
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
        check(
            format!("a map of {count}"),
            shared.clone(),
            Ok(map(&ascending)),
            &|c| construct_map(&entries, c),
        );
    }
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
    let build = || record(&[("a", number(1)), ("b", string("é")), ("c", nested_pair())]);
    let value = build();
    for (name, expected) in [
        ("a", Ok(number(1))),
        ("c", Ok(nested_pair())),
        ("d", Err(FaultKind::Unsupported)),
    ] {
        let inputs = vec![(value.clone(), build())];
        check(format!("field {name}"), inputs, expected, &|c| {
            value.as_record().unwrap().get(name, c)
        });
    }

    let text = || MapKey::Text("c".to_owned());
    let build = || {
        map(&[
            (MapKey::Bool(true), number(1)),
            (MapKey::Integer(Integer::from(2_i64)), string("é")),
            (text(), nested_pair()),
        ])
    };
    let value = build();
    for (key, expected) in [
        (MapKey::Bool(true), Ok(number(1))),
        (text(), Ok(nested_pair())),
        (MapKey::Bool(false), Err(FaultKind::Unsupported)),
    ] {
        let inputs = vec![(value.clone(), build())];
        check(format!("key {key:?}"), inputs, expected, &|c| {
            value.as_map().unwrap().get(&key, c)
        });
    }
}

#[test]
fn slices_are_made_within_their_exact_bounds() {
    let items = || [number(1), string("é"), nested_pair(), number(4), number(5)];
    for (label, build, expected) in [
        (
            "a string",
            (&|| string("aé中😀b")) as &dyn Fn() -> Value,
            string("é中😀"),
        ),
        ("a list", &|| list(&items()), list(&items()[1..4])),
        ("a tuple", &|| tuple(&items()), tuple(&items()[1..4])),
    ] {
        let value = build();
        for (lo, hi, expected) in [
            (1, 4, Ok(expected)),
            (0, 6, Err(FaultKind::Unsupported)),
            (3, 2, Err(FaultKind::InvalidInterval)),
        ] {
            let inputs = vec![(value.clone(), build())];
            check(format!("{lo}..{hi} of {label}"), inputs, expected, &|c| {
                slice(&value, lo, hi, c)
            });
        }
    }
}

#[test]
fn concatenations_are_made_within_their_exact_bounds() {
    let left = || [number(1), number(2), number(3)];
    let right = || [string("é"), list(&[number(4)]), number(5)];
    let both = [left(), right()].concat();
    type Pair<'a> = &'a dyn Fn() -> (Value, Value);
    for (label, build, expected) in [
        (
            "strings",
            (&|| (string("aé"), string("中😀"))) as Pair<'_>,
            string("aé中😀"),
        ),
        ("lists", &|| (list(&left()), list(&right())), list(&both)),
        (
            "tuples",
            &|| (tuple(&left()), tuple(&right())),
            tuple(&both),
        ),
    ] {
        let (a, b) = build();
        let (first, second) = build();
        let inputs = vec![(a.clone(), first), (b.clone(), second)];
        check(label, inputs, Ok(expected), &|c| join(&a, &b, c));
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
    match sequence.next_in(0, 5) {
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
            run("a slice", expected, &|c| slice(&value, lo, hi, c));
        }
        _ => {
            let at = sequence.index(length + 1);
            let (left, right) = (build(&parts[..at]), build(&parts[at..]));
            run("a concatenation", Ok(build(&parts)), &|c| {
                join(&left, &right, c)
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
#[test]
fn random_requests_end_with_their_value_or_a_listed_error() {
    let mut sequence = Sequence::new(0xC011_0013);
    let mut ends = [0_u32; 4];
    for index in 0..256 {
        let mut draws = [0_i64; 4];
        for draw in &mut draws {
            *draw = sequence.next_in(0, 99);
        }
        random_request(&mut sequence, &mut |label, expected, run| {
            case(format!("request {index}, {label}"), || {
                let request = Request {
                    label: format!("request {index}, {label}"),
                    run,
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
                    .with_max_storage_bytes(HELD.bytes + part(cost.bytes, 25 + draws[2]));
                let (mut context, _) = cancelling(tight, 1 + part(charges, draws[3]));
                let result = beside(run, &mut context);
                match result.as_ref().map_err(Error::kind) {
                    Err(ErrorKind::ResourceLimit) => {
                        ends[0] += 1;
                        assert!(matches!(
                            limit_of(result.as_ref().unwrap_err()),
                            LimitField::Work | LimitField::Nodes | LimitField::StorageBytes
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
