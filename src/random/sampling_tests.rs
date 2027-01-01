//! Unit tests of the uniform integers and the permutations: the vectors of
//! `vectors/random_stream.tsv`, the words that every offset takes, all orders
//! of short lists, and what the operations check and charge.

use std::collections::BTreeSet;

use super::sampling::{offset_below, offset_up_to, shuffle};
use super::tests::{context, hex, integer, rows, seeded};
use super::{RandomAlgorithm, RandomStream, SampleResult};
use crate::context::{CancelFlag, Storage};
use crate::number::{Integer, Rational};
use crate::term::Term;
use crate::test_support::Sequence;
use crate::value::{List, Value};
use crate::{Context, Error, ErrorKind, FaultKind, LimitField, LimitId, Limits};

/// The list of the integers from 0 to `length - 1`.
fn positions(length: u64) -> List {
    let c = &mut context();
    let values: Vec<Value> = (0..length)
        .map(|number| {
            let term = Term::number(Rational::from(Integer::from(number)), c).unwrap();
            Value::from_term(term, c).unwrap()
        })
        .collect();
    List::from_values(&values, c).unwrap()
}

/// The integers that `list` holds, each followed by a space but the last.
fn text_of_list(list: &List) -> String {
    let values = list.iter(&mut context()).unwrap();
    let texts: Vec<String> = values
        .map(|value| value.display(&mut context()).unwrap())
        .collect();
    texts.join(" ")
}

fn text_of(values: &[Integer]) -> String {
    let texts: Vec<String> = values.iter().map(Integer::to_string).collect();
    texts.join(" ")
}

/// The blocks that an operation used and what it gave, as a vector writes them.
fn outcome(consumed: u64, text: &str) -> String {
    format!("{consumed}; {}", if text.is_empty() { "-" } else { text })
}

/// The stream of the seed `seed` at the block `counter`.
fn stream_at(seed: &str, counter: u64) -> RandomStream {
    let root = seeded(seed);
    RandomStream::from_fields(root.algorithm(), *root.key(), counter, Vec::new())
}

/// Checks that `result` goes on after the blocks that it used of `stream`.
fn assert_goes_on<T>(result: &SampleResult<T>, stream: &RandomStream) {
    assert_eq!(result.algorithm, RandomAlgorithm::ChaCha20);
    assert_eq!(result.stream.counter(), stream.counter() + result.consumed);
    assert_eq!(result.stream.key(), stream.key());
    assert_eq!(result.stream.fork_path(), stream.fork_path());
}

fn assert_outside_domain(error: &Error) {
    assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
}

fn assert_limit(error: &Error, field: LimitField) {
    assert_eq!(error.kind(), ErrorKind::ResourceLimit, "{error:?}");
    assert_eq!(error.exceeded().unwrap().id(), &LimitId::Field(field));
}

// ---------------------------------------------------------------------------
// The vectors

#[test]
fn a_stream_gives_the_integers_of_its_vectors() {
    for [id, input, expected] in rows("integers") {
        let parts: Vec<&str> = input.split("; ").collect();
        let [seed, counter, low, high, count] = parts[..] else {
            panic!("{id}: {input}");
        };
        let stream = stream_at(seed, counter.parse().unwrap());
        let (low, high) = (integer(low), integer(high));
        let count = count.parse().unwrap();
        let c = &mut context();
        let result = stream.integers(&low, &high, count, c).unwrap();
        assert_eq!(
            outcome(result.consumed, &text_of(&result.value)),
            expected,
            "{id}"
        );
        assert_goes_on(&result, &stream);
    }
}

#[test]
fn a_stream_gives_the_orders_of_its_vectors() {
    for [id, input, expected] in rows("permute") {
        let parts: Vec<&str> = input.split("; ").collect();
        let [seed, counter, length] = parts[..] else {
            panic!("{id}: {input}");
        };
        let stream = stream_at(seed, counter.parse().unwrap());
        let list = positions(length.parse().unwrap());
        let result = stream.permute(&list, &mut context()).unwrap();
        let found = outcome(result.consumed, &text_of_list(&result.value));
        assert_eq!(found, expected, "{id}");
        assert_goes_on(&result, &stream);
    }
}

// Three dice, a fork, a permutation from the fork, and three more dice.
#[test]
fn a_chain_of_operations_has_the_results_of_its_vector() {
    let [[id, input, expected]] = rows("chain")[..] else {
        panic!("one chain");
    };
    let steps = "42; integers 1 6 3; fork 5; permute 6 of the fork; integers 1 6 3";
    assert_eq!(input, steps, "{id}");
    let c = &mut context();
    let (one, six) = (integer("1"), integer("6"));
    let first = seeded("42").integers(&one, &six, 3, c).unwrap();
    let fork = first.stream.fork(5, c).unwrap();
    let order = fork.permute(&positions(6), c).unwrap();
    let second = first.stream.integers(&one, &six, 3, c).unwrap();
    let found = [
        text_of(&first.value),
        hex(fork.key()),
        text_of_list(&order.value),
        text_of(&second.value),
        second.stream.counter().to_string(),
    ];
    assert_eq!(found.join("; "), expected, "{id}");
}

// The table of the contract. A call goes on in its last block, and the next call
// starts at a new one.
#[test]
fn one_call_for_two_integers_is_not_two_calls_for_one() {
    let (zero, million) = (integer("0"), integer("1000000"));
    let c = &mut context();
    let both = seeded("42").integers(&zero, &million, 2, c).unwrap();
    assert_eq!(
        (text_of(&both.value), both.consumed),
        ("86981 849033".into(), 1)
    );
    let first = seeded("42").integers(&zero, &million, 1, c).unwrap();
    let second = first.stream.integers(&zero, &million, 1, c).unwrap();
    let singles = [&first.value[0], &second.value[0]].map(Integer::to_string);
    assert_eq!(singles, ["86981", "571452"]);
    assert_eq!((first.consumed, second.consumed), (1, 1));
}

// ---------------------------------------------------------------------------
// Every result has the same probability

// The words whose product with the size has the high half `offset` stand next to
// each other, and the low half grows by the size from one to the next. It starts
// below the size, so of these words at most the first has a low half below
// 2^64 mod size and is rejected. The test looks at the words at both ends of each
// of these intervals and next to them, and counts the words between them.
#[test]
fn every_offset_below_a_size_takes_the_same_number_of_words() {
    const WORDS: u128 = 1 << 64;
    for size in 2..=64_u64 {
        let start = |offset: u64| (u128::from(offset) * WORDS).div_ceil(u128::from(size));
        let at = |word: u128| offset_below(size, u64::try_from(word).unwrap());
        for offset in 0..size {
            let (first, end) = (start(offset), start(offset + 1));
            let first = if at(first).is_none() {
                first + 1
            } else {
                first
            };
            for word in [first, first + 1, first.midpoint(end), end - 1] {
                assert_eq!(at(word), Some(offset), "{size} {word}");
            }
            if first > 0 {
                assert_ne!(at(first - 1), Some(offset), "{size}");
            }
            if end < WORDS {
                assert_ne!(at(end), Some(offset), "{size}");
            }
            assert_eq!(end - first, WORDS / u128::from(size), "{size} {offset}");
        }
        assert_eq!(start(size), WORDS);
    }
}

#[test]
fn a_candidate_above_the_greatest_offset_is_rejected() {
    let greatest = integer("18446744073709551616");
    for (words, offset) in [
        ([0, 0], Some("0")),
        ([u64::MAX, 0], Some("18446744073709551615")),
        ([0, 1], Some("18446744073709551616")),
        ([1, 1], None),
        // The bits from 2^65 on are dropped.
        ([5, 2], Some("5")),
        ([0, u64::MAX], Some("18446744073709551616")),
        ([u64::MAX, u64::MAX], None),
    ] {
        assert_eq!(offset_up_to(&greatest, &words), offset.map(integer));
    }
    // A greatest offset of whole words drops no bit.
    let greatest = integer("340282366920938463463374607431768211455");
    let all = offset_up_to(&greatest, &[u64::MAX, u64::MAX]);
    assert_eq!(all, Some(greatest));
}

// Each sequence of picks gives another order, so equal probabilities of the picks
// are equal probabilities of the orders.
#[test]
fn every_order_of_a_short_list_comes_from_one_sequence_of_picks() {
    let mut sequences = 0;
    for length in 0..=6_u64 {
        let count: u64 = (1..=length).product();
        let mut orders = BTreeSet::new();
        for index in 0..count {
            let (mut list, mut left) = (positions(length), index);
            shuffle(&mut list, &mut context(), |size, _| {
                let pick = left % size;
                left /= size;
                Ok(pick)
            })
            .unwrap();
            assert_eq!(left, 0);
            orders.insert(text_of_list(&list));
        }
        assert_eq!(orders.len() as u64, count, "{length}");
        sequences += count;
    }
    assert_eq!(sequences, 874);
}

// ---------------------------------------------------------------------------
// Checks and charges

#[test]
fn a_range_without_integers_and_a_stream_without_blocks_are_outside_the_domain() {
    let (one, six) = (integer("1"), integer("6"));
    let root = seeded("42");
    let c = &mut context();
    assert_outside_domain(&root.integers(&six, &one, 1, c).unwrap_err());
    assert_eq!(c.work_used(), 0);
    let end = stream_at("42", u64::MAX);
    assert_outside_domain(&end.integers(&one, &six, 1, c).unwrap_err());
    assert_outside_domain(&end.permute(&positions(2), c).unwrap_err());
    // What needs no word is possible at the end too.
    let same = end.integers(&six, &six, 3, c).unwrap();
    assert_eq!((same.consumed, text_of(&same.value)), (0, "6 6 6".into()));
    assert_eq!(same.stream, end);
    assert_eq!(end.integers(&one, &six, 0, c).unwrap().consumed, 0);
    assert_eq!(end.permute(&positions(1), c).unwrap().consumed, 0);
    // The last block has eight words, and the ninth integer finds none.
    let last = stream_at("42", u64::MAX - 1);
    let (zero, most) = (integer("0"), integer("18446744073709551615"));
    let eight = last.integers(&zero, &most, 8, c).unwrap();
    assert_eq!(eight.stream, end);
    assert_outside_domain(&last.integers(&zero, &most, 9, c).unwrap_err());
}

// The bound of the difference has one bit more than the longer bound. It is
// compared once, before anything is drawn, and no result of 256 streams is above
// it, whatever they draw.
#[test]
fn the_bits_of_the_bounds_decide_and_not_the_integers_that_are_drawn() {
    let most = integer("18446744073709551615");
    let low = most.clone().negated();
    let under = |bits: u64| {
        let limits = Limits::new().with_max_integer_bits(bits);
        Context::new(limits, CancelFlag::new())
    };
    let mut sequence = Sequence::new(0x5712_0020);
    for _ in 0..256 {
        let seed = Integer::from(sequence.next_in(-1_000_000, 1_000_000));
        let stream = RandomStream::from_seed(&seed, &mut context()).unwrap();
        let c = &mut under(64);
        let error = stream.integers(&low, &most, 2, c).unwrap_err();
        assert_limit(&error, LimitField::IntegerBits);
        assert_eq!(c.work_used(), 0);
        let found = stream.integers(&low, &most, 2, &mut under(65)).unwrap();
        for value in found.value {
            assert!(low <= value && value <= most);
        }
    }
}

#[test]
fn the_number_of_integers_is_compared_before_the_first_is_drawn() {
    let (one, six) = (integer("1"), integer("6"));
    for count in [8_193, u64::MAX] {
        let c = &mut context();
        let error = seeded("42").integers(&one, &six, count, c).unwrap_err();
        assert_limit(&error, LimitField::Nodes);
        assert_eq!(c.work_used(), 0);
    }
}

// Each call breaks the rule of the check that fails and those of the checks after it.
#[test]
fn the_checks_of_integers_are_made_in_their_order() {
    let one = integer("1");
    let low = integer("-18446744073709551615");
    let high = integer("18446744073709551615");
    let limits = Limits::new()
        .with_max_nodes(7)
        .with_max_integer_bits(64)
        .with_max_storage_bytes(47);
    let c = &mut Context::new(limits, CancelFlag::new());
    let root = seeded("42");
    assert_outside_domain(&root.integers(&high, &low, 8, c).unwrap_err());
    let error = root.integers(&low, &high, 8, c).unwrap_err();
    assert_limit(&error, LimitField::Nodes);
    let error = root.integers(&low, &high, 7, c).unwrap_err();
    assert_limit(&error, LimitField::IntegerBits);
    let error = root.integers(&one, &one, 7, c).unwrap_err();
    assert_limit(&error, LimitField::StorageBytes);
}

// The difference of the bounds, the labels, the integers, the rejections and the
// blocks.
#[test]
fn integers_charge_what_the_contract_states() {
    let root = seeded("42");
    let child = root.fork(1, &mut context()).unwrap();
    let work = |stream: &RandomStream, [low, high]: [&str; 2], count: u64| {
        let c = &mut context();
        let result = stream.integers(&integer(low), &integer(high), count, c);
        (result.unwrap().consumed, c.work_used())
    };
    assert_eq!(work(&root, ["1", "6"], 0), (0, 1));
    assert_eq!(work(&child, ["1", "6"], 0), (0, 1 + 1));
    assert_eq!(work(&root, ["7", "7"], 3), (0, 1 + 3));
    assert_eq!(work(&root, ["1", "6"], 9), (2, 1 + 9 + 2 * 64));
    let wide = ["0", "9223372036854775808"];
    assert_eq!(work(&root, wide, 12), (4, 1 + 12 + 14 + 4 * 64));
    let wider = [
        "-1000000000000000000000000000000",
        "1000000000000000000000000000000",
    ];
    assert_eq!(work(&root, wider, 5), (2, 1 + 5 + 2 + 2 * 64));
}

// The copy of the list, the labels, the places and the blocks.
#[test]
fn a_permutation_charges_what_the_contract_states() {
    let root = seeded("42");
    let child = root.fork(1, &mut context()).unwrap();
    // The copy of n integers charges 3(n + 1) units and the bytes of the list, 8
    // and for each integer 4 and its bits.
    for (length, copy) in [(0, 11), (1, 18), (2, 26), (9, 95), (10, 106)] {
        let list = positions(length);
        for (stream, labels) in [(&root, 0), (&child, 1)] {
            let c = &mut context();
            let blocks = stream.permute(&list, c).unwrap().consumed;
            assert_eq!(blocks, length.saturating_sub(1).div_ceil(8));
            let places = length.saturating_sub(1);
            assert_eq!(c.work_used(), copy + labels + places + 64 * blocks);
        }
    }
}

#[test]
fn a_result_that_does_not_fit_fails_with_its_storage() {
    let (one, six) = (integer("1"), integer("6"));
    let root = seeded("42");
    let under = |bytes: u64| {
        let limits = Limits::new().with_max_storage_bytes(bytes);
        Context::new(limits, CancelFlag::new())
    };
    // The stream costs 48 bytes, and the nine dice 1, 6, 5, 5, 1, 2, 5, 6, 4 cost
    // four bytes each and their bits.
    let needed = 9 * 4 + 1 + 3 + 3 + 3 + 1 + 2 + 3 + 3 + 3;
    assert!(root.integers(&one, &six, 9, &mut under(needed)).is_ok());
    let error = root.integers(&one, &six, 9, &mut under(needed - 1));
    assert_limit(&error.unwrap_err(), LimitField::StorageBytes);
    // The first seven dice cost 44 bytes, and the eighth is the last one drawn.
    let c = &mut under(48);
    let error = root.integers(&one, &six, 1_000, c).unwrap_err();
    assert_limit(&error, LimitField::StorageBytes);
    assert_eq!(c.work_used(), 1 + 8 + 64);
    let c = &mut under(47);
    let error = root.permute(&positions(1), c).unwrap_err();
    assert_limit(&error, LimitField::StorageBytes);
    assert_eq!((c.work_used(), c.retained()), (0, Storage::ZERO));
}
