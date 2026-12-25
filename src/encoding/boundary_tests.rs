//! Resource boundaries, cancellation at every charge point, the state left by
//! a failure, and fixed-seed random inputs, for the entries of the encoding.
//!
//! The representative inputs are a rational with a numerator of 4,000 bits
//! and the denominator 3, and the binary64 value $-0.0$.

use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use super::codes::StoredClass;
use super::tests::{
    NEGATIVE_ZERO, Verdict, assert_same, binary64, context_with, decoded, default_context, encoded,
    exceeded_field, number, number_value, rational,
};
use super::*;
use crate::context::{CancelFlag, CancelProbe, Clock, Storage};
use crate::number::Integer;
use crate::test_support::{Sequence, case};
use crate::{ErrorKind, Limits};

/// What the caller holds while an entry runs.
pub(super) const HELD: Storage = Storage::new(1, 8);

/// A clock that always reads the same time.
#[derive(Clone, Copy)]
struct FixedClock(u64);

impl Clock for FixedClock {
    fn now(&mut self) -> u64 {
        self.0
    }

    fn fork(&self) -> Box<dyn Clock> {
        Box::new(*self)
    }
}

/// A probe that counts its polls and reports cancellation after `allowed` of
/// them.
#[derive(Clone)]
struct CountingProbe {
    polls: Arc<AtomicU64>,
    allowed: u64,
}

impl CountingProbe {
    fn new(allowed: u64) -> Self {
        Self {
            polls: Arc::new(AtomicU64::new(0)),
            allowed,
        }
    }
}

impl CancelProbe for CountingProbe {
    fn is_cancelled(&mut self) -> bool {
        self.polls.fetch_add(1, Ordering::Relaxed) >= self.allowed
    }

    fn fork(&self) -> Box<dyn CancelProbe> {
        Box::new(self.clone())
    }
}

/// $(2^{3999} + 3) / 3$, whose parts have no common factor.
fn wide_number() -> Value {
    let numerator = Integer::from(1_u64).shl_bits(3999);
    let numerator = numerator.increment().increment().increment();
    assert_eq!(numerator.bits(), 4000);
    let value = rational(numerator, Integer::from(3_u64));
    assert_eq!(value.denominator().bits(), 2);
    number_value(value)
}

fn negative_zero() -> Value {
    binary64(NEGATIVE_ZERO)
}

/// Runs `operation` in `context` while the caller holds [`HELD`], and checks
/// that it retains nothing, and that a failure charged no output.
pub(super) fn run<T>(
    context: &mut Context,
    operation: &impl Fn(&mut Context) -> Result<T>,
) -> Result<T> {
    let held = context.reserve(HELD).unwrap();
    let result = operation(context);
    assert_eq!(context.retained(), HELD);
    if result.is_err() {
        assert_eq!(context.output_used(), 0);
    }
    context.release(held);
    result
}

pub(super) fn with_limit(limits: Limits, field: LimitField, amount: u64) -> Limits {
    match field {
        LimitField::Work => limits.with_max_work(amount),
        LimitField::InputBytes => limits.with_max_input_bytes(amount),
        LimitField::OutputBytes => limits.with_max_output_bytes(amount),
        LimitField::Depth => limits.with_max_depth(amount),
        LimitField::Nodes => limits.with_max_nodes(amount),
        LimitField::StorageBytes => limits.with_max_storage_bytes(amount),
        LimitField::IntegerBits => limits.with_max_integer_bits(amount),
        LimitField::Exponent => limits.with_max_exponent(amount),
        LimitField::Frames => limits.with_max_frames(amount),
    }
}

/// Checks `operation`, which needs `needs` besides its work: it succeeds with
/// exactly that and the work it charges, exceeds the field that has one less,
/// and is cancelled at every charge point.
pub(super) fn check_boundaries<T>(
    needs: &[(LimitField, u64)],
    operation: impl Fn(&mut Context) -> Result<T>,
) {
    let clock = || Box::new(FixedClock(0));
    let probe = CountingProbe::new(u64::MAX);
    let mut ample = Context::with_observers(Limits::new(), clock(), Box::new(probe.clone()));
    assert!(run(&mut ample, &operation).is_ok());
    let work = ample.work_used();
    let charges = probe.polls.load(Ordering::Relaxed);
    assert!(work > 0 && charges > 0);

    let mut exact = Limits::new().with_max_work(work);
    for (field, amount) in needs {
        exact = with_limit(exact, *field, *amount);
    }
    let context = &mut context_with(exact);
    assert!(run(context, &operation).is_ok());
    assert_eq!(context.work_used(), work);

    for (field, amount) in needs.iter().chain(&[(LimitField::Work, work)]) {
        let limits = with_limit(exact, *field, *amount - 1);
        let result = run(&mut context_with(limits), &operation);
        assert_eq!(exceeded_field(result), *field);
    }

    for allowed in 0..charges {
        let probe = Box::new(CountingProbe::new(allowed));
        let context = &mut Context::with_observers(exact, clock(), probe);
        let error = run(context, &operation).err().unwrap();
        assert_eq!(error.kind(), ErrorKind::Cancelled, "charge {allowed}");
    }

    let late = Context::with_observers(exact, Box::new(FixedClock(2)), Box::new(CancelFlag::new()));
    let error = run(&mut late.with_deadline(1), &operation).err().unwrap();
    assert_eq!(error.kind(), ErrorKind::DeadlineExceeded);
}

/// The nodes and the bytes that a context needs for `value` next to [`HELD`].
fn storage_needs(value: &Value) -> [(LimitField, u64); 2] {
    let cost = value.storage();
    [
        (LimitField::Nodes, cost.nodes + HELD.nodes),
        (LimitField::StorageBytes, cost.bytes + HELD.bytes),
    ]
}

/// Checks every entry on `value` and that `value` is the same afterwards.
/// `bits` are the most bits of the integers of a number, which has the depth 1.
fn check_entries(value: &Value, bits: Option<u64>) {
    let bytes = encoded(value);
    let length = bytes.len() as u64;
    let digest = sha256(&bytes);
    let mut common = storage_needs(value).to_vec();
    if let Some(bits) = bits {
        common.extend([(LimitField::IntegerBits, bits), (LimitField::Depth, 1)]);
    }
    let and = |field, amount| [&common[..], &[(field, amount)]].concat();

    let output = and(LimitField::OutputBytes, length);
    check_boundaries(&output, |context| encode_value(value, context));
    check_boundaries(&output, |context| value_digest(value, context));
    let input = and(LimitField::InputBytes, length);
    check_boundaries(&input, |context| decode_value(&bytes, context));
    check_boundaries(&input, |context| {
        decode_value_with_digest(&bytes, &digest, context)
    });

    let class = StoredClass::VerifiableResult;
    let stored = encode_stored(class, value, &mut default_context()).unwrap();
    let output = and(LimitField::OutputBytes, length + 1);
    check_boundaries(&output, |context| encode_stored(class, value, context));
    let input = and(LimitField::InputBytes, length + 1);
    check_boundaries(&input, |context| {
        decode_stored(&stored, &mut Verdict::new(true), context)
    });

    assert_eq!(encoded(value), bytes);
    assert_same(&decoded(&bytes), value);
}

#[test]
fn a_wide_number_needs_exactly_its_resources_and_is_cancelled_at_every_charge() {
    let value = wide_number();
    assert_eq!(value.storage(), Storage::new(1, 4000 + 2 + 3));
    check_entries(&value, Some(4000));
}

#[test]
fn binary64_negative_zero_needs_exactly_its_resources_and_is_cancelled_at_every_charge() {
    let value = negative_zero();
    assert_eq!(value.storage(), Storage::new(1, 8));
    check_entries(&value, None);
}

#[test]
fn encoding_and_decoding_charge_by_the_size_of_the_encoding() {
    // The numerator has 63 machine words and the denominator one, the
    // encoding one unit per byte; decoding adds one unit each for the
    // reduction, the term and the value.
    for (value, words) in [(wide_number(), 64), (number(1, 2), 2)] {
        let context = &mut default_context();
        let bytes = encode_value(&value, context).unwrap();
        let length = bytes.len() as u64;
        assert_eq!(context.work_used(), words + length);
        assert_eq!(context.output_used(), length);
        let context = &mut default_context();
        decode_value(&bytes, context).unwrap();
        assert_eq!(context.work_used(), length + 3);
    }
    let context = &mut default_context();
    let bytes = encode_value(&negative_zero(), context).unwrap();
    assert_eq!((context.work_used(), context.output_used()), (10, 10));
    let context = &mut default_context();
    decode_value(&bytes, context).unwrap();
    assert_eq!(context.work_used(), 12);
}

#[test]
fn output_that_was_charged_before_counts_against_an_encoding() {
    let context = &mut context_with(Limits::new().with_max_output_bytes(16));
    encode_value(&negative_zero(), context).unwrap();
    let result = encode_value(&number(1, 2), context);
    assert_eq!(exceeded_field(result), LimitField::OutputBytes);
    assert_eq!(context.output_used(), 10);
    let result = value_digest(&number(1, 2), context);
    assert_eq!(exceeded_field(result), LimitField::OutputBytes);
}

#[test]
fn a_wide_integer_without_room_for_its_least_bytes_fails_before_its_charge() {
    let value = wide_number();
    let entries: [fn(&Value, &mut Context) -> Result<()>; 3] = [
        |value, context| encode_value(value, context).map(drop),
        |value, context| encode_stored(StoredClass::Data, value, context).map(drop),
        |value, context| value_digest(value, context).map(drop),
    ];
    for entry in entries {
        let context = &mut context_with(Limits::new().with_max_output_bytes(10));
        let result = run(context, &|c: &mut Context| entry(&value, c));
        assert_eq!(exceeded_field(result), LimitField::OutputBytes);
        assert_eq!(context.work_used(), 0);
    }
}

#[test]
fn the_check_of_the_least_bytes_rejects_no_encoding_that_fits() {
    // 254 and 65,024 = 255^2 - 1 are the largest numbers of one and of two
    // digits, and fill the bits that these digits can hold.
    for numerator in [0, 1, 254, 255, 256, 65_024, 65_025, i64::MAX, i64::MIN] {
        for denominator in [1, 254, 65_024] {
            let value = number(numerator, denominator);
            let bytes = encoded(&value);
            let length = bytes.len() as u64;
            let context = &mut context_with(Limits::new().with_max_output_bytes(length));
            assert_eq!(encode_value(&value, context).unwrap(), bytes);
            let context = &mut context_with(Limits::new().with_max_output_bytes(length - 1));
            let result = encode_value(&value, context);
            assert_eq!(exceeded_field(result), LimitField::OutputBytes);
        }
    }
}

#[test]
fn representative_values_round_trip_at_depth_one_on_a_two_mebibyte_stack() {
    let check = || {
        for value in [wide_number(), negative_zero()] {
            let context = &mut context_with(Limits::new().with_max_depth(1));
            let bytes = encode_value(&value, context).unwrap();
            assert_same(&decode_value(&bytes, context).unwrap(), &value);
        }
    };
    let thread = std::thread::Builder::new().stack_size(2 * 1024 * 1024);
    thread.spawn(check).unwrap().join().unwrap();
}

/// A number with up to 5 words in each part, or a finite binary64 value.
fn random_value(random: &mut Sequence) -> Value {
    if random.next_in(0, 1) == 0 {
        let numerator = random_integer(random);
        let denominator = random_integer(random);
        if denominator.is_zero() {
            return number_value(Rational::from(numerator));
        }
        number_value(rational(numerator, denominator))
    } else {
        let bits = random_word(random);
        // Clearing one bit of the exponent makes every pattern finite.
        binary64(bits & !(1 << 52))
    }
}

pub(super) fn random_word(random: &mut Sequence) -> u64 {
    let mut word = 0_u64;
    for _ in 0..3 {
        // Each draw gives 31 random bits.
        word = (word << 22) ^ random.next_in(0, i64::from(i32::MAX)) as u64;
    }
    word
}

pub(super) fn random_integer(random: &mut Sequence) -> Integer {
    let context = &mut default_context();
    let mut value = Integer::from(random.next_in(-300, 300));
    for _ in 0..random.next_in(0, 4) {
        let word = Integer::from(random_word(random));
        value = value.shl_bits(64).add_scratch(&word, context).unwrap();
    }
    value
}

fn random_byte(random: &mut Sequence) -> u8 {
    random.next_in(0, 255) as u8
}

/// `bytes` after one of six mutations: a flipped bit, a truncation, more
/// bytes, another version or tag, a long varint, or a part of `other`.
pub(super) fn mutated(bytes: &[u8], other: &[u8], random: &mut Sequence) -> Vec<u8> {
    let mut bytes = bytes.to_vec();
    let at = random.index(bytes.len());
    match random.next_in(0, 5) {
        0 => bytes[at] ^= 1_u8 << random.next_in(0, 7),
        1 => bytes.truncate(at),
        2 => {
            for _ in 0..=random.next_in(0, 3) {
                bytes.push(random_byte(random));
            }
        }
        3 => {
            let header = random.next_in(0, 1) as usize;
            bytes[header] = random_byte(random);
        }
        4 => {
            let digits = random.next_in(1, 700) as usize;
            let digit = random.next_in(0, 254) as u8;
            bytes = [&bytes[..at], &vec![digit; digits], &bytes[at..]].concat();
        }
        _ => {
            let from = random.index(other.len());
            bytes = [&bytes[..at], &other[from..]].concat();
        }
    }
    bytes
}

/// Checks the outcome of decoding `bytes` to a value: only the canonical
/// encoding is accepted, and an error is one of the four kinds of the
/// contract.
fn check_outcome(bytes: &[u8], result: &Result<Value>) {
    match result {
        Ok(value) => assert_eq!(encoded(value), bytes),
        Err(error) => assert!(
            matches!(
                error.kind(),
                ErrorKind::ResourceLimit
                    | ErrorKind::Fault(
                        FaultKind::InvalidEncoding
                            | FaultKind::VerificationFailure
                            | FaultKind::Unsupported
                    )
            ),
            "{error}"
        ),
    }
}

/// Limits of which one or none is tight, and which leave room for [`HELD`].
pub(super) fn random_limits(random: &mut Sequence) -> Limits {
    let amount = random.next_in(0, 700) as u64;
    match random.next_in(0, 7) {
        0 => Limits::new().with_max_work(amount),
        1 => Limits::new().with_max_input_bytes(amount),
        2 => Limits::new().with_max_nodes(HELD.nodes + amount % 9),
        3 => Limits::new().with_max_storage_bytes(HELD.bytes + amount),
        4 => Limits::new().with_max_integer_bits(amount),
        5 => Limits::new().with_max_depth(amount % 6),
        6 => Limits::new().with_max_exponent(amount % 9),
        _ => Limits::new(),
    }
}

/// Decodes `bytes` under `limits` and under the default ones, and checks that
/// the outcome is the same unless a limit was exceeded.
pub(super) fn check_decoding(bytes: &[u8], limits: Limits) {
    let ample = run(&mut default_context(), &|c: &mut Context| {
        decode_value(bytes, c)
    });
    check_outcome(bytes, &ample);
    let tight = run(&mut context_with(limits), &|c: &mut Context| {
        decode_value(bytes, c)
    });
    check_outcome(bytes, &tight);
    match (&ample, &tight) {
        (Ok(left), Ok(right)) => assert_same(left, right),
        (Err(left), Err(right)) if right.kind() != ErrorKind::ResourceLimit => {
            assert_eq!(left.kind(), right.kind());
        }
        (_, Err(right)) => assert_eq!(right.kind(), ErrorKind::ResourceLimit),
        (Err(left), Ok(_)) => panic!("larger limits reject the value: {left}"),
    }
}

#[test]
fn random_values_round_trip_and_random_mutations_are_rejected_without_a_panic() {
    let mut random = Sequence::new(0x4B41_4C59_5845_4E43);
    for index in 0..256 {
        let value = random_value(&mut random);
        let other = encoded(&random_value(&mut random));
        let bytes = encoded(&value);
        let changed = mutated(&bytes, &other, &mut random);
        let limits = random_limits(&mut random);
        case(format!("{index}: {bytes:02X?} to {changed:02X?}"), || {
            let copy = decoded(&bytes);
            assert_same(&copy, &value);
            assert_eq!(copy.storage(), value.storage());
            check_decoding(&bytes, limits);
            check_decoding(&changed, limits);

            let context = &mut context_with(limits);
            let result = decode_value_with_digest(&changed, &sha256(&bytes), context);
            check_outcome(&changed, &result);
            if changed == bytes {
                assert!(!matches!(
                    result.err().map(|error| error.kind()),
                    Some(ErrorKind::Fault(_))
                ));
            } else {
                assert!(result.is_err());
            }

            let mut stored = changed.clone();
            stored.insert(stored.len().min(1), 0xD1);
            let verdict = &mut Verdict::new(index % 2 == 0);
            let result = decode_stored(&stored, verdict, context);
            check_outcome(&changed, &result.map(|(_, value)| value));
        });
    }
}
