//! Unit tests of the value encoding: the byte examples of the formal
//! specification, the strict rejection of every other spelling, the fixed
//! code tables, and digests. The limits, cancellation and random inputs are
//! tested in [`boundary_tests`](super::boundary_tests).

use super::codes::*;
use super::collection_tests::{after, choices, elements, ints, repeat, valued, zip};
use super::numeric_tests::METHODS;
use super::polynomial_tests::{field, field_value, polynomial};
use super::term_tests::{KINDS, built, term, value_of};
use super::*;
use crate::assumptions::Assumptions;
use crate::coefficient::Rationals;
use crate::command::QueryAnswer;
use crate::context::{CancelFlag, Storage};
use crate::digest::call_counter::sha256_calls;
use crate::multivariate::{MonomialOrder, MultivariateRing};
use crate::number::Integer;
use crate::numerical::Rounding;
use crate::program::function_tests::{function, program_value};
use crate::random::RandomAlgorithm;
use crate::real_roots::RealAlgebraic;
use crate::real_sets::{Endpoint, RealSet};
use crate::term::Relation;
use crate::value::{
    BaseScalarRing, EnumerationKind, IteratorValue, RESERVED_SLOTS, VALUE_KINDS, find_kind_by_tag,
};
use crate::{
    Completeness, ErrorKind, Evidence, Guarantee, LimitId, Limits, MathState, Truth, parse,
};

use std::cmp::Ordering;

/// The encoding of 1/2 in the examples of the specification.
const HALF: [u8; 7] = [0x01, 0x17, 0x00, 0x01, 0xFF, 0x02, 0xFF];

pub(super) const NEGATIVE_ZERO: u64 = 0x8000_0000_0000_0000;
const ONE_AND_A_HALF: u64 = 0x3FF8_0000_0000_0000;

pub(super) fn context_with(limits: Limits) -> Context {
    Context::new(limits, CancelFlag::new())
}

pub(super) fn default_context() -> Context {
    context_with(Limits::new())
}

/// Limits with every field set to `n`.
fn uniform(n: u64) -> Limits {
    Limits::new()
        .with_max_work(n)
        .with_max_input_bytes(n)
        .with_max_output_bytes(n)
        .with_max_depth(n)
        .with_max_nodes(n)
        .with_max_storage_bytes(n)
        .with_max_integer_bits(n)
        .with_max_exponent(n)
        .with_max_frames(n)
}

/// The limits of the examples of the specification.
fn example_limits() -> Limits {
    uniform(64)
}

fn number_kind() -> KindDescriptor {
    find_kind_by_tag(0x17).unwrap()
}

pub(super) fn rational(numerator: Integer, denominator: Integer) -> Rational {
    Rational::new(numerator, denominator, &mut default_context()).unwrap()
}

pub(super) fn number_value(value: Rational) -> Value {
    let context = &mut default_context();
    let term = Term::number(value, context).unwrap();
    Value::from_atom(number_kind(), term, context).unwrap()
}

pub(super) fn number(numerator: i64, denominator: i64) -> Value {
    number_value(rational(numerator.into(), denominator.into()))
}

pub(super) fn binary64(bits: u64) -> Value {
    let context = &mut default_context();
    let scalar = Binary64Value::from_bits(bits, context).unwrap();
    Value::from_binary64(scalar, context).unwrap()
}

/// The stream with the key `00 01 … 1F`, the counter `counter` and the labels
/// `path`.
pub(super) fn stream(counter: u64, path: &[u64]) -> Value {
    let key = std::array::from_fn(|index| index as u8);
    let fields = RandomStream::from_fields(RandomAlgorithm::ChaCha20, key, counter, path.to_vec());
    Value::from_random_stream(fields, &mut default_context()).unwrap()
}

pub(super) fn encoded(value: &Value) -> Vec<u8> {
    encode_value(value, &mut default_context()).unwrap()
}

pub(super) fn decoded(bytes: &[u8]) -> Value {
    decode_value(bytes, &mut default_context()).unwrap()
}

pub(super) fn assert_same(left: &Value, right: &Value) {
    assert!(left.stored_eq(right, &mut default_context()).unwrap());
}

pub(super) fn fault<T>(result: Result<T>) -> FaultKind {
    match result.err().map(|error| error.kind()) {
        Some(ErrorKind::Fault(kind)) => kind,
        other => panic!("expected a fault, got {other:?}"),
    }
}

pub(super) fn exceeded_field<T>(result: Result<T>) -> LimitField {
    let error = result.err().expect("a limit is exceeded");
    match error.exceeded().map(|limit| limit.id()) {
        Some(LimitId::Field(field)) => *field,
        other => panic!("expected an exceeded field, got {other:?}: {error}"),
    }
}

/// A receiver that answers `accepts` and counts the values it was asked
/// about.
pub(super) struct Verdict {
    accepts: bool,
    asked: u32,
}

impl Verdict {
    pub(super) fn new(accepts: bool) -> Self {
        Self { accepts, asked: 0 }
    }
}

impl ResultVerifier for Verdict {
    fn verify(&mut self, _value: &Value, _context: &mut Context) -> Result<bool> {
        self.asked += 1;
        Ok(self.accepts)
    }
}

/// `bytes` are rejected with `kind` under the default limits.
pub(super) fn assert_rejected(bytes: &[u8], kind: FaultKind) {
    let context = &mut default_context();
    assert_eq!(fault(decode_value(bytes, context)), kind, "{bytes:02X?}");
}

/// The version or the tag of `bytes` is rejected with `kind` whatever the
/// limits are, and before any work is charged.
fn assert_header_rejected(bytes: &[u8], kind: FaultKind) {
    for limits in [Limits::new(), uniform(0)] {
        let context = &mut context_with(limits);
        assert_eq!(fault(decode_value(bytes, context)), kind, "{bytes:02X?}");
        assert_eq!(context.work_used(), 0);
    }
}

fn number_bytes(payload: &[u8]) -> Vec<u8> {
    [&[0x01, 0x17][..], payload].concat()
}

fn binary64_bytes(bits: u64) -> Vec<u8> {
    [&[0x01, 0x4C][..], &bits.to_be_bytes()].concat()
}

/// The bytes that `write` appends to an empty encoding.
fn written(write: impl FnOnce(&mut Writer, &mut Context) -> Result<()>) -> Vec<u8> {
    let mut writer = Writer::new();
    write(&mut writer, &mut default_context()).unwrap();
    writer.into_bytes()
}

// ---------------------------------------------------------------------------
// The wire primitives

#[test]
fn varints_have_the_bytes_of_the_specification() {
    let expected: [(u64, &[u8]); 6] = [
        (0, &[0xFF]),
        (1, &[0x01, 0xFF]),
        (254, &[0xFE, 0xFF]),
        (255, &[0x00, 0x01, 0xFF]),
        (256, &[0x01, 0x01, 0xFF]),
        (255 * 255, &[0x00, 0x00, 0x01, 0xFF]),
    ];
    for (value, bytes) in expected {
        assert_eq!(
            written(|writer, context| writer.size(value, context)),
            bytes
        );
        let integer = Integer::from(value);
        assert_eq!(written(|w, context| w.natural(&integer, context)), bytes);
        let wide = context_with(Limits::new().with_max_exponent(u64::MAX));
        let mut reader = Reader::new(bytes);
        assert_eq!(reader.size(LimitField::Exponent, &wide).unwrap(), value);
        reader.finish().unwrap();
        assert_eq!(Reader::new(bytes).natural(&wide).unwrap(), integer);
    }
}

#[test]
fn a_size_leaves_the_bytes_after_it_and_stops_at_its_limit() {
    let context = context_with(Limits::new().with_max_exponent(1000));
    let mut reader = Reader::new(&[0x00, 0x01, 0xFF, 0x42]);
    assert_eq!(reader.size(LimitField::Exponent, &context).unwrap(), 255);
    assert_eq!(fault(reader.finish()), FaultKind::InvalidEncoding);
    assert_eq!(reader.byte().unwrap(), 0x42);
    reader.finish().unwrap();

    let read = |limit: u64, bytes: &[u8]| {
        let context = context_with(Limits::new().with_max_exponent(limit));
        Reader::new(bytes).size(LimitField::Exponent, &context)
    };
    let largest = written(|writer, context| writer.size(u64::MAX, context));
    assert_eq!(largest.len(), 10);
    assert_eq!(read(u64::MAX, &largest).unwrap(), u64::MAX);
    assert_eq!(read(255, &[0x00, 0x01, 0xFF]).unwrap(), 255);
    let exponent = LimitField::Exponent;
    assert_eq!(exceeded_field(read(254, &[0x00, 0x01, 0xFF])), exponent);
    assert_eq!(exceeded_field(read(256, &[0x02, 0x01, 0xFF])), exponent);
    assert_eq!(exceeded_field(read(u64::MAX - 1, &largest)), exponent);
    // Nine digits can exceed a `u64`; a tenth is never read.
    let nine = [0xFE, 0xFE, 0xFE, 0xFE, 0xFE, 0xFE, 0xFE, 0xFE, 0xFE, 0xFF];
    assert_eq!(exceeded_field(read(u64::MAX, &nine)), exponent);
    assert_eq!(exceeded_field(read(u64::MAX, &[0x00; 10])), exponent);
}

#[test]
fn a_varint_is_rejected_before_its_digits_beyond_the_limit_are_read() {
    let context = context_with(uniform(0));
    let nodes = Reader::new(&[0x01, 0xFF]).size(LimitField::Nodes, &context);
    assert_eq!(exceeded_field(nodes), LimitField::Nodes);
    // One digit holds at most 8 bits: at 7 bits a second digit is too many,
    // even with no terminator after it.
    let context = context_with(Limits::new().with_max_integer_bits(7));
    let read = |bytes: &[u8]| Reader::new(bytes).natural(&context);
    assert_eq!(read(&[0x7F, 0xFF]).unwrap(), Integer::from(127_u64));
    let bits = LimitField::IntegerBits;
    assert_eq!(exceeded_field(read(&[0x80, 0xFF])), bits);
    assert_eq!(exceeded_field(read(&[0x00, 0x01])), bits);
    assert_eq!(fault(read(&[0x01])), FaultKind::InvalidEncoding);
}

#[test]
fn varints_reject_truncation_and_a_zero_as_last_digit() {
    let context = default_context();
    let malformed: [&[u8]; 4] = [&[], &[0x05], &[0x00, 0xFF], &[0x05, 0x00, 0xFF]];
    for bytes in malformed {
        let size = Reader::new(bytes).size(LimitField::Exponent, &context);
        assert_eq!(fault(size), FaultKind::InvalidEncoding, "{bytes:02X?}");
        let natural = Reader::new(bytes).natural(&context);
        assert_eq!(fault(natural), FaultKind::InvalidEncoding, "{bytes:02X?}");
    }
}

#[test]
fn integers_have_a_sign_byte_and_one_zero() {
    let context = context_with(Limits::new().with_max_integer_bits(8));
    let expected: [(i64, &[u8]); 4] = [
        (0, &[0x00, 0xFF]),
        (-42, &[0x01, 0x2A, 0xFF]),
        (42, &[0x00, 0x2A, 0xFF]),
        (-255, &[0x01, 0x00, 0x01, 0xFF]),
    ];
    for (value, bytes) in expected {
        let value = Integer::from(value);
        assert_eq!(written(|w, context| w.integer(&value, context)), bytes);
        assert_eq!(Reader::new(bytes).integer(&context).unwrap(), value);
    }
    let malformed: [&[u8]; 4] = [&[], &[0x01, 0xFF], &[0x02, 0x01, 0xFF], &[0xFF, 0x01, 0xFF]];
    for bytes in malformed {
        let read = Reader::new(bytes).integer(&context);
        assert_eq!(fault(read), FaultKind::InvalidEncoding, "{bytes:02X?}");
    }
}

#[test]
fn fractions_are_read_only_in_lowest_terms() {
    let context = &mut context_with(Limits::new().with_max_integer_bits(8));
    let half = rational(1_i64.into(), 2_i64.into());
    let bytes = written(|w, context| w.rational(&half, context));
    assert_eq!(bytes, [0x00, 0x01, 0xFF, 0x02, 0xFF]);
    assert_eq!(Reader::new(&bytes).rational(context).unwrap(), half);
    let unreduced: [&[u8]; 4] = [
        &[0x00, 0x02, 0xFF, 0x04, 0xFF],
        &[0x01, 0x06, 0xFF, 0x04, 0xFF],
        &[0x00, 0x09, 0xFF, 0x0F, 0xFF],
        &[0x00, 0xFF, 0x05, 0xFF],
    ];
    for bytes in unreduced {
        let read = Reader::new(bytes).rational(context);
        assert_eq!(fault(read), FaultKind::InvalidEncoding, "{bytes:02X?}");
    }
}

#[test]
fn eight_bytes_are_read_most_significant_first() {
    let bytes = [0x01, 0x23, 0x45, 0x67, 0x89, 0xAB, 0xCD, 0xEF];
    let value = 0x0123_4567_89AB_CDEF;
    assert_eq!(
        written(|w, context| w.u64_big_endian(value, context)),
        bytes
    );
    assert_eq!(Reader::new(&bytes).u64_big_endian().unwrap(), value);
    let largest = Reader::new(&[0xFF; 8]).u64_big_endian();
    assert_eq!(largest.unwrap(), u64::MAX);
    let short = Reader::new(&bytes[..7]).u64_big_endian();
    assert_eq!(fault(short), FaultKind::InvalidEncoding);
}

#[test]
fn identifiers_are_a_length_and_ascii_bytes() {
    let context = context_with(Limits::new().with_max_input_bytes(16));
    let bytes = written(|w, context| w.identifier("abc", context));
    assert_eq!(bytes, [0x03, 0xFF, b'a', b'b', b'c']);
    assert_eq!(Reader::new(&bytes).identifier(&context).unwrap(), "abc");
    let malformed: [&[u8]; 6] = [
        &[0xFF],
        &[0x01, 0xFF, 0x31],
        &[0x02, 0xFF, b'a'],
        &[0x02, 0xFF, b'a', b'-'],
        &[0x02, 0xFF, 0xC3, 0xA9],
        &[0x01, 0xFF, 0xFF],
    ];
    for bytes in malformed {
        let read = Reader::new(bytes).identifier(&context);
        assert_eq!(fault(read), FaultKind::InvalidEncoding, "{bytes:02X?}");
    }
    let long = written(|w, context| w.identifier("a_name_of_17_byte", context));
    let read = Reader::new(&long).identifier(&context);
    assert_eq!(exceeded_field(read), LimitField::InputBytes);
    for name in ["", "1", "a b", "é"] {
        let write = Writer::new().identifier(name, &mut default_context());
        assert_eq!(fault(write), FaultKind::InvalidEncoding, "{name:?}");
    }
}

#[test]
fn large_varints_agree_with_positional_evaluation() {
    let context = &mut context_with(Limits::new().with_max_work(u64::MAX));
    let radix = Integer::from(255_u64);
    let mut value = Integer::from(1_u64);
    // Each factor 255 adds a zero as the least significant digit.
    for step in 0..60_u64 {
        let factor: u64 = if step % 4 == 0 { 255 } else { 3_486_784_401 };
        value = value.mul_scratch(&Integer::from(factor), context).unwrap();
        let digits = value.to_base255_digits();
        assert!(digits.last().is_some_and(|digit| *digit != 0));
        let mut evaluated = Integer::from(0_u64);
        for digit in digits.iter().rev() {
            assert!(*digit < 255);
            evaluated = evaluated.mul_scratch(&radix, context).unwrap();
            let digit = Integer::from(u64::from(*digit));
            evaluated = evaluated.add_scratch(&digit, context).unwrap();
        }
        assert_eq!(evaluated, value);
        assert_eq!(Integer::from_base255_digits(&digits), Some(value.clone()));
    }
    assert_eq!(Integer::from_base255_digits(&[0xFF]), None);
}

// ---------------------------------------------------------------------------
// Values

#[test]
fn numbers_have_the_bytes_of_the_specification() {
    let context = &mut context_with(example_limits());
    assert_eq!(encode_value(&number(1, 2), context).unwrap(), HALF);
    let expected: [((i64, i64), &[u8]); 4] = [
        ((0, 1), &[0x00, 0xFF, 0x01, 0xFF]),
        ((3, 1), &[0x00, 0x03, 0xFF, 0x01, 0xFF]),
        ((-2, 1), &[0x01, 0x02, 0xFF, 0x01, 0xFF]),
        ((-255, 256), &[0x01, 0x00, 0x01, 0xFF, 0x01, 0x01, 0xFF]),
    ];
    for ((numerator, denominator), payload) in expected {
        let value = number(numerator, denominator);
        let bytes = number_bytes(payload);
        assert_eq!(encoded(&value), bytes);
        assert_same(&decoded(&bytes), &value);
    }
}

#[test]
fn equal_numbers_have_equal_encodings_however_they_were_built() {
    for value in [number(2, 4), number(-3, -6)] {
        assert_eq!(encoded(&value), HALF);
    }
    assert_eq!(encoded(&number(0, 5)), encoded(&number(0, 1)));
}

#[test]
fn a_binary64_value_from_its_bits_and_from_a_scalar_has_one_encoding() {
    let context = &mut default_context();
    let scalar = crate::binary64::Binary64::from_bits(ONE_AND_A_HALF);
    let scalar = Binary64Value::from_scalar(scalar, context).unwrap();
    let value = Value::from_binary64(scalar, context).unwrap();
    assert_same(&value, &binary64(ONE_AND_A_HALF));
    assert_eq!(encoded(&value), encoded(&binary64(ONE_AND_A_HALF)));
}

#[test]
fn binary64_values_have_the_bytes_of_the_specification() {
    let positive_zero = [0x01, 0x4C, 0, 0, 0, 0, 0, 0, 0, 0];
    let negative_zero = [0x01, 0x4C, 0x80, 0, 0, 0, 0, 0, 0, 0];
    assert_eq!(encoded(&binary64(0)), positive_zero);
    assert_eq!(encoded(&binary64(NEGATIVE_ZERO)), negative_zero);
    let largest_finite = 0x7FEF_FFFF_FFFF_FFFF;
    for bits in [0, NEGATIVE_ZERO, ONE_AND_A_HALF, 1, largest_finite] {
        let context = &mut context_with(example_limits());
        let bytes = encode_value(&binary64(bits), context).unwrap();
        assert_eq!(bytes, binary64_bytes(bits));
        let value = decode_value(&bytes, context).unwrap();
        assert_eq!(value.as_binary64().map(Binary64Value::to_bits), Some(bits));
    }
}

#[test]
fn binary64_decodes_with_integer_operations_only_and_so_on_every_host() {
    let value = decoded(&[0x01, 0x4C, 0x3F, 0xF8, 0, 0, 0, 0, 0, 0]);
    let bits = value.as_binary64().map(Binary64Value::to_bits);
    assert_eq!(bits, Some(ONE_AND_A_HALF));
    // `Binary64Value::from_bits` belongs to the value model, which tests the
    // pattern with integer operations; the scan covers the encoding.
    let sources = [
        include_str!("../encoding.rs"),
        include_str!("algebra.rs"),
        include_str!("answers.rs"),
        include_str!("codes.rs"),
        include_str!("containers.rs"),
        include_str!("fields.rs"),
        include_str!("keys.rs"),
        include_str!("multivariate.rs"),
        include_str!("numerics.rs"),
        include_str!("payload.rs"),
        include_str!("pieces.rs"),
        include_str!("polynomials.rs"),
        include_str!("positions.rs"),
        include_str!("reader.rs"),
        include_str!("results.rs"),
        include_str!("root_lists.rs"),
        include_str!("sets.rs"),
        include_str!("stages.rs"),
        include_str!("streams.rs"),
        include_str!("terms.rs"),
        include_str!("writer.rs"),
    ];
    for source in sources {
        for token in ["f64", "f32", "to_scalar", "from_scalar", "crate::binary64"] {
            assert!(!source.contains(token), "{token}");
        }
    }
}

#[test]
fn decoded_values_cost_what_constructed_ones_do() {
    let numbers = [(0, 1), (1, 2), (-7, 3), (i64::MIN, 5)];
    for (numerator, denominator) in numbers {
        let value = number(numerator, denominator);
        let exact = rational(numerator.into(), denominator.into());
        let copy = decoded(&encoded(&value));
        assert_eq!(copy.storage(), value.storage());
        assert_eq!(copy.storage(), exact.storage());
        assert_eq!(copy.kind_id(), number_kind().id());
    }
    assert_eq!(decoded(&HALF).storage(), Storage::new(1, 6));
    let scalar = decoded(&encoded(&binary64(NEGATIVE_ZERO)));
    assert_eq!(scalar.storage(), Storage::new(1, 8));
    assert_eq!(scalar.storage(), binary64(NEGATIVE_ZERO).storage());
    let forked = decoded(&encoded(&stream(300, &[0, 7])));
    assert_eq!(forked.storage(), Storage::new(1, 64));
    assert_eq!(forked.storage(), stream(300, &[0, 7]).storage());
}

#[test]
fn every_kind_of_the_library_is_covered_and_a_registered_kind_is_unsupported() {
    assert_eq!(VALUE_KINDS.len(), 53);
    for kind in VALUE_KINDS {
        assert!(covered_kind(kind).is_ok(), "{}", kind.name());
        // The tag is known, so what is missing is the payload.
        assert_eq!(
            fault(decode_value(&[0x01, kind.tag()], &mut default_context())),
            FaultKind::InvalidEncoding
        );
    }
    let context = &mut default_context();
    let extension = KindDescriptor::extension("test-extension", 0x60, false).unwrap();
    let value = Value::from_atom(extension, Truth::True, context).unwrap();
    let result = encode_value(&value, &mut context_with(uniform(0)));
    assert_eq!(fault(result), FaultKind::Unsupported, "{value:?}");
}

/// The 48 kinds of one value, which are all but the five collections: each has
/// a payload that a [`Value`] holds and displays, and an encoding.
#[test]
fn every_kind_of_one_value_can_be_stored_and_encoded() {
    let mut values = vec![
        ("number", number(1, 2)),
        ("binary64", binary64(ONE_AND_A_HALF)),
        ("random-stream", stream(300, &[0, 7])),
    ];
    values.extend(KINDS.map(|name| (name, built(name, false))));
    let context = &mut default_context();
    let [start, end, step] = [0_i64, 5, 1].map(Integer::from);
    let range = IteratorValue::range(start, end, step, context).unwrap();
    values.push(("iterator", Value::from_iterator(range, context).unwrap()));
    values.push(("user-function", function("fn f(x) = x + 1", &[])));
    values.push(("program", program_value("{ 1 }")));

    let mut names: Vec<_> = values.iter().map(|(name, _)| *name).collect();
    names.sort_unstable();
    let collections = ["text", "list", "tuple", "record", "map"];
    let kinds = VALUE_KINDS.iter().map(|kind| kind.name());
    let mut expected: Vec<_> = kinds.filter(|name| !collections.contains(name)).collect();
    expected.sort_unstable();
    assert_eq!(names, expected);
    assert_eq!(values.len(), 48);

    for (name, value) in values {
        assert_eq!(value.descriptor().name(), name);
        assert!(!value.display(context).unwrap().is_empty());
        assert!(value.stored_eq(&value.clone(), context).unwrap(), "{name}");
        assert_same(&decoded(&encode_value(&value, context).unwrap()), &value);
    }
}

// The state of a stream is a value, which a snapshot is to keep.
#[test]
fn a_stream_that_is_read_back_continues_where_it_stood() {
    let value = stream(300, &[0, 7]);
    let copy = decoded(&encoded(&value));
    let [kept, read] = [&value, &copy].map(|value| {
        let stream = value.as_random_stream().unwrap();
        stream.next_block(&mut default_context()).unwrap()
    });
    assert_eq!(read.value, kept.value);
    assert_eq!(read.stream.counter(), 301);
    assert_eq!(read.stream.fork_path(), [0, 7]);
}

// Each state that the snapshots of release 1.0 are to keep has a row in the
// contract, which names the tests of the encoding of its values.
#[test]
fn the_states_of_a_snapshot_name_the_tests_of_their_encodings() {
    const CONTRACT: &str = include_str!("../../docs/components/encoding/contract.md");
    const SOURCES: [(&str, &str); 4] = [
        ("src/encoding/tests.rs", include_str!("tests.rs")),
        (
            "src/encoding/program_tests.rs",
            include_str!("program_tests.rs"),
        ),
        ("src/encoding/term_tests.rs", include_str!("term_tests.rs")),
        (
            "tests/encoding_commands.rs",
            include_str!("../../tests/encoding_commands.rs"),
        ),
    ];
    let states = CONTRACT
        .lines()
        .filter(|line| line.starts_with("| Saving and restoring "));
    let states: Vec<&str> = states.collect();
    assert_eq!(states.len(), 4, "{states:?}");
    for state in [
        "the random streams",
        "the bindings and the version",
        "the user functions and the programs",
        "the session-scoped assumptions",
    ] {
        assert!(states.iter().any(|row| row.contains(state)), "{state}");
    }
    for state in states {
        let tests: Vec<_> = state
            .split('`')
            .filter_map(|part| part.split_once("::"))
            .collect();
        assert!(!tests.is_empty(), "{state}");
        for (file, name) in tests {
            let source = SOURCES.iter().find(|(path, _)| *path == file);
            let (_, source) = source.unwrap_or_else(|| panic!("no test file {file}"));
            assert!(source.contains(&format!("fn {name}(")), "{file}::{name}");
        }
    }
}

#[test]
fn a_payload_of_another_kind_is_not_encoded() {
    let context = &mut default_context();
    let symbol = parse("x", context).unwrap();
    let values = [
        Value::from_atom(number_kind(), Truth::True, context).unwrap(),
        Value::from_atom(number_kind(), symbol, context).unwrap(),
        Value::from_atom(KIND_BINARY64, Truth::True, context).unwrap(),
        Value::from_atom(KIND_RANDOM_STREAM, Truth::True, context).unwrap(),
    ];
    for value in values {
        let kind = fault(encode_value(&value, context));
        assert_eq!(kind, FaultKind::InvalidEncoding, "{value:?}");
    }
    assert_eq!(context.output_used(), 0);
}

#[test]
fn the_byte_after_the_version_has_one_meaning() {
    for tag in 0..=u8::MAX {
        let expected = if RESERVED_SLOTS.iter().any(|slot| slot.tag() == tag) {
            FaultKind::Unsupported
        } else {
            // A kind without its payload is truncated; any other tag is unknown.
            FaultKind::InvalidEncoding
        };
        assert_rejected(&[0x01, tag], expected);
    }
}

// ---------------------------------------------------------------------------
// Rejected inputs

#[test]
fn empty_input_is_rejected() {
    assert_header_rejected(&[], FaultKind::InvalidEncoding);
}

#[test]
fn an_unknown_version_is_rejected() {
    let mut bytes = HALF;
    for version in [0x00, 0x02, 0xFF] {
        bytes[0] = version;
        assert_header_rejected(&bytes, FaultKind::InvalidEncoding);
    }
}

#[test]
fn an_unassigned_tag_of_the_first_releases_is_rejected() {
    assert_header_rejected(&[0x01, 0x25], FaultKind::InvalidEncoding);
}

#[test]
fn a_tag_of_a_later_release_is_rejected() {
    assert_header_rejected(&[0x01, 0x60], FaultKind::InvalidEncoding);
}

#[test]
fn an_unassigned_reserved_slot_is_rejected() {
    assert_header_rejected(&[0x01, 0xC4], FaultKind::InvalidEncoding);
}

#[test]
fn a_stored_class_byte_is_not_a_value_tag() {
    let context = &mut default_context();
    for class in [
        StoredClass::Data,
        StoredClass::VerifiableResult,
        StoredClass::ExpensiveResult,
    ] {
        let bytes = encode_stored(class, &number(1, 2), context).unwrap();
        assert_header_rejected(&bytes, FaultKind::InvalidEncoding);
    }
    assert_header_rejected(&[0x01, 0xD0], FaultKind::InvalidEncoding);
}

#[test]
fn an_unassigned_stored_class_byte_is_rejected() {
    for class in [0xD3, 0xDF, 0x17, 0xC0] {
        let bytes = [&[0x01, class][..], &HALF[1..]].concat();
        let context = &mut context_with(uniform(0));
        let result = decode_stored(&bytes, &mut Verdict::new(true), context);
        assert_eq!(fault(result), FaultKind::InvalidEncoding, "{class:#x}");
    }
}

#[test]
fn the_environment_snapshot_byte_is_rejected() {
    assert_header_rejected(&[0x01, 0xE0], FaultKind::InvalidEncoding);
}

#[test]
fn the_multibyte_escape_byte_is_rejected() {
    assert_header_rejected(&[0x01, 0xFF], FaultKind::InvalidEncoding);
}

#[test]
fn a_version_byte_alone_is_rejected() {
    assert_header_rejected(&[0x01], FaultKind::InvalidEncoding);
}

#[test]
fn a_number_without_the_end_of_its_varint_is_rejected() {
    assert_rejected(&number_bytes(&[0x00, 0x01]), FaultKind::InvalidEncoding);
    let second = number_bytes(&[0x00, 0x01, 0xFF, 0x02]);
    assert_rejected(&second, FaultKind::InvalidEncoding);
}

#[test]
fn a_binary64_payload_of_seven_bytes_is_rejected() {
    let bytes = binary64_bytes(ONE_AND_A_HALF);
    assert_rejected(&bytes[..9], FaultKind::InvalidEncoding);
}

#[test]
fn every_proper_prefix_of_an_encoding_is_rejected() {
    for value in [number(-255, 256), binary64(ONE_AND_A_HALF)] {
        let bytes = encoded(&value);
        for length in 0..bytes.len() {
            assert_rejected(&bytes[..length], FaultKind::InvalidEncoding);
        }
    }
}

#[test]
fn a_byte_after_the_value_is_rejected() {
    for value in [number(1, 2), binary64(NEGATIVE_ZERO)] {
        for byte in [0x00, 0x01, 0xFF] {
            let mut bytes = encoded(&value);
            bytes.push(byte);
            assert_rejected(&bytes, FaultKind::InvalidEncoding);
        }
    }
}

#[test]
fn a_number_with_a_zero_as_last_digit_is_rejected() {
    let numerator = number_bytes(&[0x00, 0x01, 0x00, 0xFF, 0x02, 0xFF]);
    assert_rejected(&numerator, FaultKind::InvalidEncoding);
    let denominator = number_bytes(&[0x00, 0x01, 0xFF, 0x02, 0x00, 0xFF]);
    assert_rejected(&denominator, FaultKind::InvalidEncoding);
}

#[test]
fn a_negative_zero_is_rejected() {
    let bytes = number_bytes(&[0x01, 0xFF, 0x01, 0xFF]);
    assert_rejected(&bytes, FaultKind::InvalidEncoding);
}

#[test]
fn a_fraction_with_a_common_factor_is_rejected() {
    let bytes = number_bytes(&[0x00, 0x02, 0xFF, 0x04, 0xFF]);
    assert_rejected(&bytes, FaultKind::InvalidEncoding);
}

#[test]
fn a_zero_denominator_is_rejected() {
    let bytes = number_bytes(&[0x00, 0x01, 0xFF, 0xFF]);
    assert_rejected(&bytes, FaultKind::InvalidEncoding);
}

#[test]
fn an_unassigned_truth_code_is_rejected() {
    let code = Reader::new(&[0x13]).byte().unwrap();
    assert_eq!(fault(truth_from_code(code)), FaultKind::InvalidEncoding);
}

#[test]
fn a_binary64_nan_is_rejected() {
    for bits in [0x7FF8_0000_0000_0000, 0xFFF0_0000_0000_0001] {
        assert_rejected(&binary64_bytes(bits), FaultKind::InvalidEncoding);
    }
}

#[test]
fn a_binary64_positive_infinity_is_rejected() {
    let bytes = binary64_bytes(0x7FF0_0000_0000_0000);
    assert_rejected(&bytes, FaultKind::InvalidEncoding);
}

#[test]
fn a_binary64_negative_infinity_is_rejected() {
    let bytes = binary64_bytes(0xFFF0_0000_0000_0000);
    assert_rejected(&bytes, FaultKind::InvalidEncoding);
}

#[test]
fn the_reserved_quantity_tag_is_unsupported() {
    assert_header_rejected(&[0x01, 0xC0], FaultKind::Unsupported);
}

#[test]
fn the_reserved_date_tag_is_unsupported() {
    assert_header_rejected(&[0x01, 0xC1], FaultKind::Unsupported);
    assert_header_rejected(&[0x01, 0xC1, 0x99], FaultKind::Unsupported);
}

#[test]
fn the_reserved_distribution_tag_is_unsupported() {
    assert_header_rejected(&[0x01, 0xC2], FaultKind::Unsupported);
}

#[test]
fn the_reserved_geometry_tag_is_unsupported() {
    assert_header_rejected(&[0x01, 0xC3], FaultKind::Unsupported);
}

#[test]
fn a_canonical_value_with_another_digest_fails_verification() {
    let context = &mut default_context();
    let digest = value_digest(&number(1, 2), context).unwrap();
    let value = decode_value_with_digest(&HALF, &digest, context).unwrap();
    assert_same(&value, &number(1, 2));
    let mut other = digest;
    other[31] ^= 1;
    let result = decode_value_with_digest(&HALF, &other, context);
    assert_eq!(fault(result), FaultKind::VerificationFailure);
    // Bytes that are not canonical fail as such, whatever their digest is.
    let malformed = number_bytes(&[0x00, 0x02, 0xFF, 0x04, 0xFF]);
    let result = decode_value_with_digest(&malformed, &sha256(&malformed), context);
    assert_eq!(fault(result), FaultKind::InvalidEncoding);
}

// ---------------------------------------------------------------------------
// The fixed code tables

/// Every value of `table` has the code next to it, and every other byte is
/// rejected.
fn assert_codes<T: Copy + PartialEq + std::fmt::Debug>(
    table: &[(T, u8)],
    code: impl Fn(T) -> u8,
    from_code: impl Fn(u8) -> Result<T>,
) {
    for (value, expected) in table {
        assert_eq!(code(*value), *expected, "{value:?}");
    }
    for byte in 0..=u8::MAX {
        match table.iter().find(|(_, code)| *code == byte) {
            Some((value, _)) => assert_eq!(from_code(byte).unwrap(), *value),
            None => assert_eq!(fault(from_code(byte)), FaultKind::InvalidEncoding),
        }
    }
}

#[test]
fn the_codes_of_mathematical_states_are_fixed() {
    let table = [
        (MathState::NotConverged, 0x00),
        (MathState::Unevaluated, 0x01),
        (MathState::NotApplicable, 0x02),
        (MathState::Undecided, 0x03),
        (MathState::IterationLimit, 0x04),
    ];
    assert_codes(&table, math_state_code, math_state_from_code);
}

#[test]
fn the_codes_of_truth_values_are_fixed() {
    let table = [
        (Truth::False, 0x10),
        (Truth::True, 0x11),
        (Truth::Unknown, 0x12),
    ];
    assert_codes(&table, truth_code, truth_from_code);
}

#[test]
fn the_codes_of_evidence_are_fixed() {
    let table = [
        (Evidence::Proved, 0x20),
        (Evidence::Refuted, 0x21),
        (Evidence::NumericEvidence, 0x22),
        (Evidence::Unknown, 0x23),
    ];
    assert_codes(&table, evidence_code, evidence_from_code);
}

#[test]
fn the_codes_of_completeness_are_fixed() {
    let table = [
        (Completeness::Complete, 0x30),
        (Completeness::PartialWithResidual, 0x31),
        (Completeness::Unsolved, 0x32),
    ];
    assert_codes(&table, completeness_code, completeness_from_code);
}

#[test]
fn the_codes_of_guarantees_are_fixed() {
    let table = [
        (Guarantee::Exact, 0x40),
        (Guarantee::Certified, 0x41),
        (Guarantee::Estimated, 0x42),
        (Guarantee::Heuristic, 0x43),
    ];
    assert_codes(&table, guarantee_code, guarantee_from_code);
}

#[test]
fn the_codes_of_random_generators_are_fixed() {
    let table = [(RandomAlgorithm::ChaCha20, 0x01)];
    assert_codes(&table, algorithm_code, algorithm_from_code);
}

#[test]
fn the_codes_of_the_fields_of_numerical_values_are_fixed() {
    let roundings = [
        (Rounding::NearestEven, 0x00),
        (Rounding::Up, 0x01),
        (Rounding::Down, 0x02),
        (Rounding::TowardZero, 0x03),
        (Rounding::AwayFromZero, 0x04),
    ];
    assert_codes(&roundings, rounding_code, rounding_from_code);
    let relations = [
        (Ordering::Less, 0x00),
        (Ordering::Equal, 0x01),
        (Ordering::Greater, 0x02),
    ];
    assert_codes(&relations, ordering_code, ordering_from_code);
    let methods: Vec<_> = METHODS.into_iter().zip(0..).collect();
    assert_codes(&methods, method_code, method_from_code);
}

/// The encoding of every value of `table` has the code next to it at the index
/// `at`, and there every byte that is no code of the table is rejected.
fn assert_coded(table: &[(Value, u8)], at: usize) {
    for (value, code) in table {
        let bytes = encoded(value);
        assert_eq!(bytes[at], *code, "{value:?}");
        assert_same(&decoded(&bytes), value);
        for byte in 0..=u8::MAX {
            if table.iter().all(|(_, code)| *code != byte) {
                let mut changed = bytes.clone();
                changed[at] = byte;
                let result = decode_value(&changed, &mut default_context());
                assert_eq!(fault(result), FaultKind::InvalidEncoding, "{changed:02X?}");
            }
        }
    }
}

#[test]
fn the_codes_of_terms_and_conditions_are_fixed() {
    let context = &mut default_context();
    let (x, zero) = (term("x"), term("0"));
    let constants = [("pi", 0x00), ("i", 0x01)].map(|(name, code)| {
        let constant = Term::constant(name, &mut default_context()).unwrap();
        (value_of("constant", constant), code)
    });
    assert_coded(&constants, 2);

    let derivative = Term::derivative(&term("sin(x)"), "x", &term("2"), context).unwrap();
    let substitution = Term::substitute(&x, &[("x", zero.clone())], context).unwrap();
    let heads = [(derivative, 0x00), (substitution, 0x01)];
    assert_coded(
        &heads.map(|(call, code)| (value_of("formal-call", call), code)),
        4,
    );

    let condition = |(condition, code): (Term, u8)| (value_of("condition", condition), code);
    let relations = [
        (Relation::Eq, 0x00),
        (Relation::Ne, 0x01),
        (Relation::Lt, 0x02),
        (Relation::Le, 0x03),
        (Relation::Gt, 0x04),
        (Relation::Ge, 0x05),
    ];
    let relations = relations.map(|(relation, code)| {
        let compared = Term::comparison(relation, &x, &zero, &mut default_context());
        condition((compared.unwrap(), code))
    });
    assert_coded(&relations, 5);
    let properties = [
        ("complex", 0x00),
        ("real", 0x01),
        ("integer", 0x02),
        ("positive", 0x03),
        ("negative", 0x04),
        ("nonnegative", 0x05),
        ("nonpositive", 0x06),
        ("zero", 0x07),
        ("nonzero", 0x08),
    ];
    let properties = properties.map(|(name, code)| {
        let property = Term::property(name, &x, &mut default_context());
        condition((property.unwrap(), code))
    });
    assert_coded(&properties, 5);

    let real = Term::property("real", &x, context).unwrap();
    let defined = Term::defined(&x, context).unwrap();
    let both = [real.clone(), defined.clone()];
    let forms = [
        (Term::truth(false, context).unwrap(), 0x00),
        (Term::truth(true, context).unwrap(), 0x01),
        (
            Term::comparison(Relation::Eq, &x, &zero, context).unwrap(),
            0x02,
        ),
        (real.clone(), 0x03),
        (defined, 0x04),
        (Term::not(&real, context).unwrap(), 0x05),
        (Term::and(&both, context).unwrap(), 0x06),
        (Term::or(&both, context).unwrap(), 0x07),
    ];
    assert_coded(&forms.map(condition), 4);

    // The condition is an optional field.
    let query = |condition: Option<Term>| {
        let (truth, evidence) = (Truth::Unknown, Evidence::Unknown);
        let answer = QueryAnswer::new(truth, evidence, condition, Assumptions::new());
        value_of("query", answer.unwrap())
    };
    assert_coded(&[(query(None), 0x00), (query(Some(real)), 0x01)], 6);
}

#[test]
fn the_codes_of_sets_rings_and_fields_are_fixed() {
    let zero = || {
        let number = RealAlgebraic::from_rational(&Rational::from(0_i64), &mut default_context());
        Endpoint::Finite(number.unwrap())
    };
    let set = |lower: (Endpoint, bool), upper: (Endpoint, bool)| {
        let context = &mut default_context();
        let interval = RealSet::interval(lower.0, upper.0, lower.1, upper.1, context);
        value_of("real-set", interval.unwrap())
    };
    let below = || (Endpoint::NegativeInfinity, false);
    let above = || (Endpoint::PositiveInfinity, false);
    // Only a lower endpoint has the code 0x00 and only an upper one 0x03.
    let lower = [
        (set(below(), above()), 0x00),
        (set((zero(), false), above()), 0x01),
        (set((zero(), true), above()), 0x02),
    ];
    assert_coded(&lower, 6);
    let upper = [
        (set(below(), above()), 0x03),
        (set(below(), (zero(), false)), 0x01),
        (set(below(), (zero(), true)), 0x02),
    ];
    assert_coded(&upper, 7);

    let orders = [
        (MonomialOrder::Lex, 0x00),
        (MonomialOrder::GradedLex, 0x01),
        (MonomialOrder::GradedReverseLex, 0x02),
        (MonomialOrder::block(1), 0x03),
    ];
    let orders = orders.map(|(order, code)| {
        let context = &mut default_context();
        let ring = MultivariateRing::new(Rationals, &["x", "y"], order, context);
        (value_of("multivariate-ring", ring.unwrap()), code)
    });
    assert_coded(&orders, 12);

    let rings = [
        (BaseScalarRing::Rationals, 0x00),
        (BaseScalarRing::PrimeField, 0x01),
        (BaseScalarRing::NumberField, 0x02),
        (BaseScalarRing::Integers, 0x03),
        (BaseScalarRing::ResidueRing, 0x04),
    ];
    assert_coded(
        &rings.map(|(ring, code)| (polynomial(ring, "x", &[(1, 1)]), code)),
        2,
    );
    let embeddings = [(None, 0x00), (Some(1), 0x01)];
    let embeddings = embeddings.map(|(index, code)| {
        let field = field("x", &[(2, 1), (0, -2)], index);
        (field_value(field), code)
    });
    assert_coded(&embeddings, 14);
}

#[test]
fn the_codes_of_iterator_stages_are_fixed() {
    let kinds = [
        (EnumerationKind::Product, 0x00),
        (EnumerationKind::Permutation, 0x01),
        (EnumerationKind::Combination, 0x02),
    ];
    let source = [ints(&[1, 2])];
    assert_coded(
        &kinds.map(|(kind, code)| (valued(choices(kind, &source, 1)), code)),
        5,
    );

    // The last byte of an enumeration says whether it is finished, and that of a
    // zip without a waiting value that there is none.
    let single = choices(EnumerationKind::Product, &[ints(&[1])], 1);
    let last = encoded(&valued(single.clone())).len() - 1;
    assert_coded(
        &[0, 1].map(|steps| (valued(after(steps, &single)), steps as u8)),
        last,
    );
    let pair = zip(&repeat(&number(1, 1)), &elements(&ints(&[])));
    let last = encoded(&valued(pair.clone())).len() - 1;
    assert_coded(
        &[0, 1].map(|steps| (valued(after(steps, &pair)), steps as u8)),
        last,
    );
}

#[test]
fn the_class_bytes_of_stored_values_are_fixed() {
    let table = [
        (StoredClass::Data, 0xD0),
        (StoredClass::VerifiableResult, 0xD1),
        (StoredClass::ExpensiveResult, 0xD2),
    ];
    assert_codes(&table, StoredClass::code, stored_class_from_code);
}

// ---------------------------------------------------------------------------
// Stored values and digests

#[test]
fn stored_values_have_a_class_byte_and_round_trip() {
    let classes = [
        (StoredClass::Data, 0xD0),
        (StoredClass::VerifiableResult, 0xD1),
        (StoredClass::ExpensiveResult, 0xD2),
    ];
    for value in [number(1, 2), binary64(ONE_AND_A_HALF)] {
        for (class, byte) in classes {
            let context = &mut context_with(example_limits());
            let bytes = encode_stored(class, &value, context).unwrap();
            let expected = [&[0x01, byte][..], &encoded(&value)[1..]].concat();
            assert_eq!(bytes, expected);
            let mut verdict = Verdict::new(true);
            let (read, copy) = decode_stored(&bytes, &mut verdict, context).unwrap();
            assert_eq!(read, class);
            assert_same(&copy, &value);
        }
    }
}

#[test]
fn only_a_verifiable_result_is_verified_and_its_failure_is_reported() {
    let decode = |class: StoredClass, accepts: bool| {
        let context = &mut default_context();
        let bytes = encode_stored(class, &number(1, 2), context).unwrap();
        let mut verdict = Verdict::new(accepts);
        let result = decode_stored(&bytes, &mut verdict, context);
        (result, verdict.asked)
    };
    for class in [StoredClass::Data, StoredClass::ExpensiveResult] {
        let (result, asked) = decode(class, false);
        assert_same(&result.unwrap().1, &number(1, 2));
        assert_eq!(asked, 0);
    }
    let (result, asked) = decode(StoredClass::VerifiableResult, true);
    assert_same(&result.unwrap().1, &number(1, 2));
    assert_eq!(asked, 1);
    let (result, asked) = decode(StoredClass::VerifiableResult, false);
    assert_eq!(fault(result), FaultKind::VerificationFailure);
    assert_eq!(asked, 1);
}

#[test]
fn malformed_stored_values_are_rejected_before_verification() {
    let mut verdict = Verdict::new(true);
    let mut read = |bytes: &[u8]| {
        let result = decode_stored(bytes, &mut verdict, &mut default_context());
        fault(result)
    };
    let malformed: [&[u8]; 9] = [
        &[],
        &[0x01],
        &[0x01, 0xD1],
        &[0x01, 0xD1, 0x47],
        &[0x02, 0xD1, 0x17, 0x00, 0xFF, 0x01, 0xFF],
        &[0x01, 0xD1, 0xD1, 0x17, 0x00, 0xFF, 0x01, 0xFF],
        &[0x01, 0xD1, 0x17, 0x00, 0xFF, 0x01, 0xFF, 0x00],
        &[0x01, 0xD1, 0x00],
        &HALF,
    ];
    for bytes in malformed {
        assert_eq!(read(bytes), FaultKind::InvalidEncoding, "{bytes:02X?}");
    }
    assert_eq!(read(&[0x01, 0xD0, 0xC0]), FaultKind::Unsupported);
    assert_eq!(verdict.asked, 0);
}

#[test]
fn an_error_of_the_verifier_ends_the_decoding_as_it_is() {
    struct Exhausting;
    impl ResultVerifier for Exhausting {
        fn verify(&mut self, _value: &Value, context: &mut Context) -> Result<bool> {
            context.charge(u64::MAX)?;
            Ok(true)
        }
    }
    let context = &mut default_context();
    let class = StoredClass::VerifiableResult;
    let bytes = encode_stored(class, &number(1, 2), context).unwrap();
    let result = decode_stored(&bytes, &mut Exhausting, context);
    assert_eq!(exceeded_field(result), LimitField::Work);
}

#[test]
fn value_digests_are_the_sha_256_of_the_encoding_through_the_one_wrapper() {
    let context = &mut default_context();
    let before = sha256_calls();
    let digest = value_digest(&number(2, 4), context).unwrap();
    assert_eq!(sha256_calls(), before + 1);
    assert_eq!(context.output_used(), 0);
    // SHA-256 of the seven bytes of `HALF`, computed outside the library.
    let expected = [
        0xac, 0x60, 0x25, 0xf2, 0xa9, 0x84, 0xb5, 0x05, 0x51, 0xad, 0x99, 0x1a, 0xa3, 0xc4, 0xa0,
        0x8a, 0xec, 0x1e, 0x10, 0x10, 0x06, 0xec, 0x2a, 0x48, 0xb1, 0xa6, 0x38, 0x4a, 0x44, 0x61,
        0x55, 0x67,
    ];
    assert_eq!(digest, expected);
    decode_value_with_digest(&HALF, &digest, context).unwrap();
    assert_eq!(sha256_calls(), before + 2);
    let zero = value_digest(&binary64(0), context).unwrap();
    let negative_zero = value_digest(&binary64(NEGATIVE_ZERO), context).unwrap();
    assert_ne!(zero, negative_zero);
}
