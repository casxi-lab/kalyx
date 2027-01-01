//! Mutation tests of the decoder of values. Six operators change 146 seeds: a
//! valid encoding of every value kind and of the states of containers and
//! iterators, and inputs that are already malformed. Whatever the input is,
//! decoding it gives a value whose encoding is this input again, or fails with
//! one of the errors of `docs/components/encoding/contract.md`, and never
//! panics.
//!
//! 10,000 mutations run by default, in four tests, and 100,000 others in four
//! ignored ones. A mutation that fails is reported with its index and its
//! bytes; the seeds, the operators and the choice of a mutation are described
//! in `tests/support/encoding_mutations.rs`. The seeds are compared with
//! constructed values in `src/encoding/seed_tests.rs`.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    reason = "integration tests unwrap setup values and panic with context on failed assertions"
)]

#[path = "support/encoding_mutations.rs"]
mod encoding_mutations;
#[allow(
    dead_code,
    reason = "the test support module also serves other integration test files"
)]
mod support;

use std::collections::{BTreeMap, HashSet};
use std::fmt;

use encoding_mutations::{
    FieldKind, Plan, SEEDS, SHELLS, Seed, Spelling, Tally, Verdict, from_hex, judged, mutated,
    number, number_value, seeds, tight_limits, wrapped,
};
use kalyx::context::{CancelFlag, Storage};
use kalyx::encoding::{decode_value, encode_value};
use kalyx::value::{VALUE_KINDS, Value};
use kalyx::{Context, Limits};
use support::case;

/// The seed of the generated mutations.
const RUN: u64 = 0x5EED_0000_0004_0200;

fn decoded(bytes: &[u8], limits: Limits) -> kalyx::Result<Value> {
    let mut context = Context::new(limits, CancelFlag::new());
    let result = decode_value(bytes, &mut context);
    assert_eq!(context.retained(), Storage::default());
    result
}

/// The value that `bytes` encode under the default limits.
fn value_of(bytes: &[u8]) -> Value {
    let value = decoded(bytes, Limits::new()).unwrap();
    let mut context = Context::new(Limits::new(), CancelFlag::new());
    assert_eq!(encode_value(&value, &mut context).unwrap(), bytes);
    value
}

fn is_valid(seed: &Seed) -> bool {
    seed.expected == "ok"
}

// ---------------------------------------------------------------------------
// The seeds

#[test]
fn the_seed_table_has_the_seeds_of_each_group_and_of_every_kind() {
    let seeds = seeds();
    assert_eq!(seeds.len(), SEEDS);
    let mut groups = BTreeMap::new();
    for seed in &seeds {
        *groups.entry(seed.group).or_insert(0) += 1;
        assert!(["light", "heavy", "malformed"].contains(&seed.class));
        assert_eq!(is_valid(seed), seed.class != "malformed", "{}", seed.name);
        assert_eq!(is_valid(seed), seed.group <= "G08", "{}", seed.name);
    }
    let sizes: Vec<i32> = groups.into_values().collect();
    assert_eq!(
        sizes,
        [53, 5, 5, 4, 3, 5, 5, 2, 11, 10, 4, 6, 5, 10, 4, 6, 8]
    );
    let names: HashSet<&str> = seeds.iter().map(|seed| seed.name).collect();
    assert_eq!(names.len(), SEEDS);

    let kinds = seeds.iter().filter(|seed| seed.group == "G01");
    let kinds: Vec<(&str, u8)> = kinds
        .map(|seed| (seed.name, Spelling::read(seed.fields).bytes[1]))
        .collect();
    let expected = VALUE_KINDS.iter().map(|kind| (kind.name(), kind.tag()));
    assert_eq!(kinds, expected.collect::<Vec<_>>());
}

#[test]
fn the_seeds_decode_to_a_value_or_to_the_error_of_their_row() {
    let mut refused = Vec::new();
    for seed in seeds() {
        let bytes = Spelling::read(seed.fields).bytes;
        case(seed.name, || {
            let result = decoded(&bytes, Limits::new());
            let verdict = judged(&bytes, &result).unwrap();
            if is_valid(&seed) {
                assert_eq!(verdict, Verdict::Value);
                value_of(&bytes);
            } else {
                assert_eq!(format!("{verdict:?}"), seed.expected);
            }
            // The tight limits change a result to an exceeded limit only.
            let result = decoded(&bytes, tight_limits());
            let tight = judged(&bytes, &result).unwrap();
            if tight != verdict {
                assert_eq!(tight, Verdict::ResourceLimit);
                refused.push(seed.name);
            }
        });
    }
    println!("other results under the tight limits: {refused:?}");
}

#[test]
fn the_fields_of_a_seed_are_the_whole_of_it() {
    for seed in seeds() {
        let read = Spelling::read(seed.fields);
        case(seed.name, || {
            let digits: String = seed
                .fields
                .chars()
                .filter(|digit| digit.is_ascii_digit() || digit.is_ascii_uppercase())
                .collect();
            assert_eq!(read.bytes, from_hex(&digits));
            let mut end = 0;
            for (kind, place) in &read.fields {
                assert_eq!(place.start, end);
                assert!(place.end > end);
                end = place.end;
                let bytes = &read.bytes[place.clone()];
                match kind {
                    FieldKind::Tag | FieldKind::Code => assert_eq!(bytes.len(), 1),
                    FieldKind::Number | FieldKind::Length => {
                        assert_eq!(number(number_value(bytes)), bytes);
                    }
                    FieldKind::Other => {}
                }
            }
            assert_eq!(end, read.bytes.len());
            for payload in &read.payloads {
                let length = number_value(&read.bytes[payload.length.clone()]);
                assert_eq!(length, payload.content.len() as u128);
                assert_eq!(payload.length.end, payload.content.start);
            }
        });
    }
}

#[test]
fn the_tables_and_the_inner_values_of_the_valid_seeds_are_marked() {
    let mut with_length = HashSet::new();
    for seed in seeds().iter().filter(|seed| is_valid(seed)) {
        let read = Spelling::read(seed.fields);
        case(seed.name, || {
            for table in &read.tables {
                let count = table.count.clone().expect("a table with its count");
                let count = number_value(&read.bytes[count]);
                // The positions of a product stand behind its `k`, which is 0.
                let is_product = seed.name.starts_with("iterator-product") && count == 0;
                assert!(is_product || count == table.entries.len() as u128);
            }
            for body in &read.bodies {
                value_of(&[&[0x01][..], &read.bytes[body.clone()]].concat());
            }
            assert!(read.payloads.len() <= 1);
            for payload in &read.payloads {
                assert_eq!(payload.content.end, read.bytes.len());
                with_length.insert(read.bytes[1]);
            }
        });
    }
    // The kinds whose payload begins with its length.
    let mut tags: Vec<u8> = with_length.into_iter().collect();
    tags.sort_unstable();
    let expected = (0x00..=0x0F).chain(0x12..=0x16).chain(0x1C..=0x22);
    assert_eq!(tags, expected.collect::<Vec<u8>>());
}

#[test]
fn a_value_in_one_or_three_shells_is_a_value() {
    for outer in SHELLS {
        let body = wrapped(outer, "t23 c11");
        value_of(&Spelling::read(&format!("01 {body}")).bytes);
        for inner in SHELLS {
            let body = wrapped(outer, &wrapped(inner, &wrapped(outer, "t44 n01FF 61")));
            value_of(&Spelling::read(&format!("01 {body}")).bytes);
        }
    }
}

// ---------------------------------------------------------------------------
// The mutations

/// A mutation, as it is reported when it fails.
struct Report<'a> {
    index: u64,
    plan: Plan,
    seed: &'a str,
    input: &'a [u8],
}

impl fmt::Display for Report<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self {
            index,
            plan,
            seed,
            input,
        } = self;
        write!(f, "mutation {index} of `{seed}`, {plan:?}: {input:02X?}")
    }
}

/// Decodes the mutations with the `count` indices from `first` on, and judges
/// each result.
fn check(first: u64, count: u64) {
    let seeds = seeds();
    let mut tally = Tally::new();
    for index in first..first + count {
        let plan = Plan::new(index);
        let input = mutated(&seeds, RUN, index);
        let report = Report {
            index,
            plan,
            seed: seeds[plan.seed].name,
            input: &input,
        };
        case(report, || {
            let result = decoded(&input, plan.limits());
            tally.add(plan, judged(&input, &result).unwrap());
        });
    }
    println!("mutations from {first} on, {count}:\n{tally}");
    assert_eq!(tally.total(), count);
    assert!(tally.used.iter().all(|is_used| *is_used));
    for results in tally.counts.iter().flatten() {
        assert!(results.iter().sum::<u64>() > 0);
    }
    // Only the entries with a digest or a class of storage verify a value.
    assert_eq!(tally.of(Verdict::VerificationFailure), 0);
    for verdict in [
        Verdict::Value,
        Verdict::ResourceLimit,
        Verdict::InvalidEncoding,
        Verdict::Unsupported,
    ] {
        assert!(tally.of(verdict) > 0, "{verdict:?}");
    }
}

#[test]
fn every_operator_meets_every_seed_under_both_limits() {
    for first in [0, 2_500, 10_000] {
        let plans: HashSet<Plan> = (first..first + 1_752).map(Plan::new).collect();
        assert_eq!(plans.len(), 6 * SEEDS * 2);
    }
}

#[test]
fn mutations_0_to_2499_give_a_value_or_a_known_error() {
    check(0, 2_500);
}

#[test]
fn mutations_2500_to_4999_give_a_value_or_a_known_error() {
    check(2_500, 2_500);
}

#[test]
fn mutations_5000_to_7499_give_a_value_or_a_known_error() {
    check(5_000, 2_500);
}

#[test]
fn mutations_7500_to_9999_give_a_value_or_a_known_error() {
    check(7_500, 2_500);
}

#[test]
#[ignore = "slow: 25,000 mutations"]
fn soak_mutations_10000_to_34999_give_a_value_or_a_known_error() {
    check(10_000, 25_000);
}

#[test]
#[ignore = "slow: 25,000 mutations"]
fn soak_mutations_35000_to_59999_give_a_value_or_a_known_error() {
    check(35_000, 25_000);
}

#[test]
#[ignore = "slow: 25,000 mutations"]
fn soak_mutations_60000_to_84999_give_a_value_or_a_known_error() {
    check(60_000, 25_000);
}

#[test]
#[ignore = "slow: 25,000 mutations"]
fn soak_mutations_85000_to_109999_give_a_value_or_a_known_error() {
    check(85_000, 25_000);
}
