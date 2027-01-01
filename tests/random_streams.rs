//! Integration tests of the random streams through the public interface:
//! forking, sampling from several streams in turn, equality, the encoding and its
//! errors, exact limits and cancellation at every charge point. The published vectors of the generator
//! and the vectors of `vectors/random_stream.tsv` are in `src/random/tests.rs`,
//! next to the code that only the library sees.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    reason = "integration tests unwrap setup values and panic with context on failed assertions"
)]

#[allow(
    dead_code,
    reason = "the test support module also serves other integration test files"
)]
mod support;

#[path = "support/boundaries.rs"]
mod boundaries;

use boundaries::assert_boundaries;
use kalyx::context::{CancelFlag, Storage, StorageCost};
use kalyx::encoding::{decode_value, encode_value};
use kalyx::number::Integer;
use kalyx::random::RandomStream;
use kalyx::syntax::parse_literal;
use kalyx::value::{List, Value};
use kalyx::{Context, Error, ErrorKind, FaultKind, LimitField, LimitId, Limits, Truth};
use support::{Sequence, case};

/// The streams that each property is checked on.
const STREAMS: u64 = 256;

/// The key `00 01 … 1f` in hexadecimal digits.
const KEY: &str = "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f";

/// The spelling of $2^{64}$.
const BEYOND: &str = "01081c3846381c0801ff";

fn context(limits: Limits) -> Context {
    Context::new(limits, CancelFlag::new())
}

fn default_context() -> Context {
    context(Limits::new())
}

fn from_hex(text: &str) -> Vec<u8> {
    (0..text.len())
        .step_by(2)
        .map(|at| u8::from_str_radix(&text[at..at + 2], 16).unwrap())
        .collect()
}

fn assert_limit(found: &Error, field: LimitField) {
    assert_eq!(found.kind(), ErrorKind::ResourceLimit, "{found:?}");
    assert_eq!(found.exceeded().unwrap().id(), &LimitId::Field(field));
}

/// The stream of the key `00 01 … 1f` with these fields, which only a decoding
/// gives.
fn stream_of(counter: u64, path: &[u64]) -> RandomStream {
    stream_of_key(KEY, counter, path)
}

/// The stream of the key with the hexadecimal digits `key` and these fields.
fn stream_of_key(key: &str, counter: u64, path: &[u64]) -> RandomStream {
    let fields = [&[counter, path.len() as u64][..], path].concat();
    let mut bytes = from_hex(&format!("014d01{key}"));
    for mut number in fields {
        while number > 0 {
            bytes.push((number % 255) as u8);
            number /= 255;
        }
        bytes.push(0xFF);
    }
    let value = decode_value(&bytes, &mut default_context()).unwrap();
    value.as_random_stream().unwrap().clone()
}

/// A root stream of a generated seed.
fn any_root(sequence: &mut Sequence) -> RandomStream {
    let seed = Integer::from(sequence.next());
    RandomStream::from_seed(&seed, &mut default_context()).unwrap()
}

/// The stream after `count` more blocks, and these blocks.
fn blocks(stream: &RandomStream, count: u64) -> (RandomStream, Vec<[u8; 64]>) {
    let c = &mut default_context();
    let (mut stream, mut blocks) = (stream.clone(), Vec::new());
    for _ in 0..count {
        let result = stream.next_block(c).unwrap();
        assert_eq!(result.consumed, 1);
        assert_eq!(result.stream.counter(), stream.counter() + 1);
        stream = result.stream;
        blocks.push(result.value);
    }
    (stream, blocks)
}

fn fork(stream: &RandomStream, label: u64) -> RandomStream {
    stream.fork(label, &mut default_context()).unwrap()
}

// ---------------------------------------------------------------------------
// Forks

#[test]
fn a_child_does_not_depend_on_what_its_parent_gave() {
    let mut sequence = Sequence::new(0x5712_0010);
    for _ in 0..STREAMS {
        let root = any_root(&mut sequence);
        let label = sequence.next() >> sequence.index(64);
        let (used, _) = blocks(&root, 1 + sequence.index(5) as u64);
        assert_ne!(used, root);
        assert_eq!(fork(&used, label), fork(&root, label));
    }
}

#[test]
fn different_labels_give_different_children() {
    let mut sequence = Sequence::new(0x5712_0011);
    for index in 0..STREAMS {
        let root = any_root(&mut sequence);
        let first = sequence.next() >> sequence.index(64);
        // Labels that differ in one bit as well as labels that differ anywhere.
        let second = match index % 2 {
            0 => first ^ (1 << sequence.index(64)),
            _ => sequence.next(),
        };
        assert_ne!(first, second);
        let (left, right) = (fork(&root, first), fork(&root, second));
        assert_eq!(left, fork(&root, first));
        assert_eq!((left.counter(), left.fork_path()), (0, &[first][..]));
        assert_ne!(left.key(), right.key());
        let (_, own) = blocks(&root, 4);
        let ((_, left), (_, right)) = (blocks(&left, 4), blocks(&right, 4));
        for at in 0..4 {
            assert_ne!(left[at], right[at]);
            assert!(!own.contains(&left[at]) && !own.contains(&right[at]));
        }
    }
}

#[test]
fn the_order_of_the_labels_matters() {
    let mut sequence = Sequence::new(0x5712_0012);
    for _ in 0..STREAMS {
        let root = any_root(&mut sequence);
        let (a, b) = (sequence.next(), sequence.next());
        let (ab, ba) = (fork(&fork(&root, a), b), fork(&fork(&root, b), a));
        assert_ne!(ab.key(), ba.key());
        assert_eq!((ab.fork_path(), ba.fork_path()), (&[a, b][..], &[b, a][..]));
    }
}

/// The list of the integers from 0 to `length - 1`.
fn positions(length: usize) -> List {
    let numbers: Vec<String> = (0..length).map(|number| number.to_string()).collect();
    let text = format!("[{}]", numbers.join(", "));
    let value = parse_literal(&text, &mut default_context()).unwrap();
    value.as_list().unwrap().clone()
}

/// What `steps` operations of `stream` give, one after the other: integers and
/// orders in turn.
fn sampled(stream: &RandomStream, steps: usize) -> Vec<String> {
    let (mut stream, mut results) = (stream.clone(), Vec::new());
    for step in 0..steps {
        let result;
        (stream, result) = sample(&stream, step);
        results.push(result);
    }
    results
}

/// The stream after the operation number `step` of [`sampled`] on `stream`, and
/// what it gives.
fn sample(stream: &RandomStream, step: usize) -> (RandomStream, String) {
    let c = &mut default_context();
    if step.is_multiple_of(2) {
        let (low, high) = (Integer::from(-1_000_000_i64), Integer::from(1_000_000_i64));
        let result = stream.integers(&low, &high, 3, c).unwrap();
        (result.stream, format!("{:?}", result.value))
    } else {
        let result = stream.permute(&positions(12), c).unwrap();
        let order = Value::from_list(result.value, c).unwrap();
        (result.stream, order.display(c).unwrap())
    }
}

// Operations that take turns on a stream and two forks of it give what each of
// the three gives alone.
#[test]
fn streams_that_are_used_in_turn_do_not_change_each_other() {
    const STEPS: usize = 6;
    let mut sequence = Sequence::new(0x5712_0013);
    for _ in 0..STREAMS {
        let root = any_root(&mut sequence);
        let first = sequence.next();
        let roots = [root.clone(), fork(&root, first), fork(&root, !first)];
        let alone = roots.each_ref().map(|stream| sampled(stream, STEPS));
        assert!(alone[0] != alone[1] && alone[0] != alone[2] && alone[1] != alone[2]);

        let mut streams = roots;
        let mut taken = [0; 3];
        let mut together = [const { Vec::new() }; 3];
        while taken.iter().sum::<usize>() < 3 * STEPS {
            let at = sequence.index(3);
            if taken[at] < STEPS {
                let result;
                (streams[at], result) = sample(&streams[at], taken[at]);
                together[at].push(result);
                taken[at] += 1;
            }
        }
        assert_eq!(together, alone);
    }
}

// A shared state would show here: the stream, the bounds and the list are as
// they were after an operation that succeeds, one that is cut off and one that
// has no blocks left.
#[test]
fn an_operation_leaves_its_arguments_as_they_were() {
    let stream = stream_of(u64::MAX - 2, &[3]);
    let (one, six, list) = (Integer::from(1_i64), Integer::from(6_i64), positions(12));
    let shown = |list: &List| {
        let c = &mut default_context();
        let value = Value::from_list(list.clone(), c).unwrap();
        value.display(c).unwrap()
    };
    let copies = (stream.clone(), one.clone(), six.clone(), shown(&list));
    let short = || context(Limits::new().with_max_work(70));
    let c = &mut default_context();
    let first = stream.integers(&one, &six, 12, c).unwrap();
    assert_eq!((first.consumed, first.stream.counter()), (2, u64::MAX));
    for error in [
        stream.integers(&one, &six, 12, &mut short()).unwrap_err(),
        stream.permute(&list, &mut short()).unwrap_err(),
    ] {
        assert_limit(&error, LimitField::Work);
    }
    for error in [
        stream.integers(&one, &six, 17, c).unwrap_err(),
        stream.permute(&positions(18), c).unwrap_err(),
    ] {
        assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
    }
    assert!(stream.permute(&list, c).is_ok());
    let after = (stream.clone(), one.clone(), six.clone(), shown(&list));
    assert_eq!(after, copies);
    assert_eq!(stream.integers(&one, &six, 12, c).unwrap(), first);
}

#[test]
fn a_path_is_at_most_as_long_as_the_greatest_depth() {
    let limits = Limits::new().with_max_depth(2);
    let root = RandomStream::from_key_bytes([1; 32]);
    let second = fork(&fork(&root, 1), 2);
    let c = &mut context(limits);
    assert_eq!(fork(&root, 1).fork(2, c).unwrap(), second);
    let before = c.work_used();
    assert_limit(&second.fork(3, c).unwrap_err(), LimitField::Depth);
    assert_eq!(c.work_used(), before);
}

// ---------------------------------------------------------------------------
// Values

#[test]
fn streams_are_equal_when_all_their_fields_are() {
    let c = &mut default_context();
    let value =
        |stream: RandomStream| Value::from_random_stream(stream, &mut default_context()).unwrap();
    let base = stream_of(5, &[1, 2]);
    // The key with another first byte, and with another last byte.
    let (first, last) = (format!("01{}", &KEY[2..]), format!("{}1e", &KEY[..62]));
    let others = [
        stream_of_key(&first, 5, &[1, 2]),
        stream_of_key(&last, 5, &[1, 2]),
        stream_of(6, &[1, 2]),
        stream_of(5, &[1, 3]),
        stream_of(5, &[2, 1]),
        stream_of(5, &[1]),
        stream_of(5, &[1, 2, 0]),
        stream_of(5, &[]),
        fork(&fork(&RandomStream::from_key_bytes([0; 32]), 1), 2),
    ];
    let (left, copy) = (value(base.clone()), value(stream_of(5, &[1, 2])));
    assert_eq!(left.equal(&copy, c).unwrap(), Truth::True);
    assert!(left.stored_eq(&copy, c).unwrap());
    for other in others {
        assert_ne!(base, other);
        let right = value(other);
        for (left, right) in [(&left, &right), (&right, &left)] {
            assert_eq!(left.equal(right, c).unwrap(), Truth::False);
            assert!(!left.stored_eq(right, c).unwrap());
        }
    }
}

// The longest path decides the charge of a comparison, on either side.
#[test]
fn comparing_streams_charges_the_longer_path() {
    let value = |labels: &[u64]| {
        let stream = stream_of(0, labels);
        Value::from_random_stream(stream, &mut default_context()).unwrap()
    };
    let work = |left: &Value, right: &Value| {
        let c = &mut default_context();
        left.stored_eq(right, c).unwrap();
        c.work_used()
    };
    let (root, long) = (value(&[]), value(&[1, 2, 3, 4, 5]));
    // One unit for the values and one for the streams.
    assert_eq!(work(&root, &root), 2);
    assert_eq!(work(&root, &long), 2 + 5);
    assert_eq!(work(&long, &root), 2 + 5);
    assert_eq!(work(&long, &long), 2 + 5);
}

// ---------------------------------------------------------------------------
// The encoding

/// The error of decoding `01 4d` and `rest` under `limits`.
fn refused(rest: &str, limits: Limits) -> Error {
    let c = &mut context(limits);
    let error = decode_value(&from_hex(&format!("014d{rest}")), c).unwrap_err();
    assert_eq!(c.retained(), Storage::ZERO);
    error
}

#[test]
fn a_malformed_stream_is_refused_at_its_first_wrong_field() {
    let invalid = [
        ("the algorithm 0", format!("00{KEY}ffff")),
        ("the algorithm 2", format!("02{KEY}ffff")),
        ("no algorithm", String::new()),
        ("a key of 31 bytes", format!("01{}", &KEY[..62])),
        ("no counter", format!("01{KEY}")),
        ("a zero digit at the end", format!("01{KEY}0100ffff")),
        ("no number of labels", format!("01{KEY}ff")),
        ("one label of two", format!("01{KEY}ff02ff07ff")),
        ("a label with a zero digit", format!("01{KEY}ff01ff00ff")),
        ("a byte too many", format!("01{KEY}ffff00")),
    ];
    for (name, rest) in invalid {
        case(name, || {
            let error = refused(&rest, Limits::new());
            assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::InvalidEncoding));
        });
    }
    let beyond = [
        (LimitField::IntegerBits, format!("01{KEY}{BEYOND}ff")),
        (LimitField::IntegerBits, format!("01{KEY}ff01ff{BEYOND}")),
        (LimitField::Depth, format!("01{KEY}ff81ff")),
        // The algorithm and the key come before the numbers.
        (LimitField::IntegerBits, format!("01{KEY}{BEYOND}81ff")),
    ];
    for (field, rest) in beyond {
        case(&rest, || {
            assert_limit(&refused(&rest, Limits::new()), field)
        });
    }
}

// The storage of a stream is known with the number of its labels, so it is
// compared before the first label is read, alone and inside a list.
#[test]
fn the_storage_is_compared_before_the_labels_are_read() {
    let alone = format!("01{KEY}ff01ff{BEYOND}");
    let limits = |bytes| Limits::new().with_max_storage_bytes(bytes);
    assert_limit(&refused(&alone, limits(55)), LimitField::StorageBytes);
    assert_limit(&refused(&alone, limits(56)), LimitField::IntegerBits);

    let listed = from_hex(&format!("014501ff4d{alone}"));
    let mut fields = Vec::new();
    for bytes in 0..200 {
        let c = &mut context(limits(bytes));
        let error = decode_value(&listed, c).unwrap_err();
        let LimitId::Field(field) = error.exceeded().unwrap().id() else {
            panic!("{error:?}");
        };
        fields.push(*field);
    }
    let least = fields.partition_point(|field| *field == LimitField::StorageBytes);
    assert!(least > 56 && least < 200, "{least}");
    assert!(
        fields[least..]
            .iter()
            .all(|field| *field == LimitField::IntegerBits)
    );
    let readable = from_hex(&format!("014501ff4d01{KEY}ff01ff07ff"));
    assert!(decode_value(&readable, &mut context(limits(least as u64))).is_ok());
}

// The cost of 2^61 - 6 labels is 2^64 bytes, which no limit admits; that of one
// label less fits under the greatest one, and the labels are then missing.
#[test]
fn the_cost_of_a_declared_number_of_labels_is_exact() {
    let limits = Limits::new()
        .with_max_depth(u64::MAX)
        .with_max_storage_bytes(u64::MAX);
    let declared = |mut labels: u64| {
        let mut digits = String::new();
        while labels > 0 {
            digits.push_str(&format!("{:02x}", labels % 255));
            labels /= 255;
        }
        format!("4d01{KEY}ff{digits}ff")
    };
    let greatest = (1 << 61) - 7;
    for (labels, field) in [
        (greatest, None),
        (greatest + 1, Some(LimitField::StorageBytes)),
        (1 << 61, Some(LimitField::StorageBytes)),
        (u64::MAX, Some(LimitField::StorageBytes)),
    ] {
        let bytes = from_hex(&format!("01{}", declared(labels)));
        let error = decode_value(&bytes, &mut context(limits)).unwrap_err();
        match field {
            Some(field) => assert_limit(&error, field),
            None => assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::InvalidEncoding)),
        }
        // With the list around it, the cost of one label less is too large too.
        let bytes = from_hex(&format!("014501ff{}", declared(labels)));
        let error = decode_value(&bytes, &mut context(limits)).unwrap_err();
        assert_limit(&error, LimitField::StorageBytes);
    }
}

// The path counts against `max_depth` in writing as in reading, though the
// depth of the value is 0.
#[test]
fn a_path_longer_than_the_greatest_depth_has_no_encoding() {
    let value = Value::from_random_stream(stream_of(0, &[1, 2, 3]), &mut default_context());
    let value = value.unwrap();
    let with = |depth| context(Limits::new().with_max_depth(depth));
    let c = &mut with(2);
    assert_limit(&encode_value(&value, c).unwrap_err(), LimitField::Depth);
    assert_eq!((c.output_used(), c.retained()), (0, Storage::ZERO));
    let bytes = encode_value(&value, &mut with(3)).unwrap();
    assert_limit(
        &decode_value(&bytes, &mut with(2)).unwrap_err(),
        LimitField::Depth,
    );
    let copy = decode_value(&bytes, &mut with(3)).unwrap();
    assert!(copy.stored_eq(&value, &mut default_context()).unwrap());
    assert_eq!(copy.storage(), value.storage());
}

// ---------------------------------------------------------------------------
// Limits and cancellation

#[test]
fn the_operations_observe_exact_limits_and_every_cancellation() {
    let seed = Integer::from(-129_i64);
    assert_boundaries(|c| RandomStream::from_seed(&seed, c).map(drop));
    let stream = stream_of(u64::MAX - 1, &[0, 7]);
    let copy = stream.clone();
    assert_boundaries(|c| stream.fork(3, c).map(drop));
    assert_boundaries(|c| stream.next_block(c).map(drop));
    assert_boundaries(|c| {
        let child = stream.fork(3, c)?;
        let first = child.next_block(c)?;
        first.stream.next_block(c).map(drop)
    });
    let (low, high) = (Integer::from(-3_i64), Integer::from(1_i64 << 40));
    let list = positions(12);
    let sampled = stream_of(u64::MAX - 3, &[0, 7]);
    assert_boundaries(|c| sampled.integers(&low, &high, 12, c).map(drop));
    assert_boundaries(|c| sampled.permute(&list, c).map(drop));
    // No failure changed the stream.
    assert_eq!(stream, copy);
}

#[test]
fn the_encoding_observes_exact_limits_and_every_cancellation() {
    let value = Value::from_random_stream(stream_of(300, &[0, 7]), &mut default_context());
    let value = value.unwrap();
    let bytes = encode_value(&value, &mut default_context()).unwrap();
    assert_boundaries(|c| encode_value(&value, c).map(drop));
    assert_boundaries(|c| decode_value(&bytes, c).map(drop));
    let list = List::from_values(&[value.clone(), value], &mut default_context()).unwrap();
    let list = Value::from_list(list, &mut default_context()).unwrap();
    let bytes = encode_value(&list, &mut default_context()).unwrap();
    assert_boundaries(|c| encode_value(&list, c).map(drop));
    assert_boundaries(|c| decode_value(&bytes, c).map(drop));
}

// The storage is compared before anything is charged.
#[test]
fn a_stream_that_does_not_fit_charges_nothing() {
    let stream = stream_of(0, &[4]);
    let under = |bytes: u64| context(Limits::new().with_max_storage_bytes(bytes));
    let seed = Integer::from(42_i64);
    for needed in [48, 56, 64] {
        for (bytes, fits) in [(needed, true), (needed - 1, false)] {
            let c = &mut under(bytes);
            let result = match needed {
                48 => RandomStream::from_seed(&seed, c).map(drop),
                56 => stream.next_block(c).map(drop),
                _ => stream.fork(9, c).map(drop),
            };
            match result {
                Ok(()) => assert!(fits && c.work_used() > 0),
                Err(error) => {
                    assert!(!fits, "{needed}");
                    assert_limit(&error, LimitField::StorageBytes);
                    assert_eq!(c.work_used(), 0);
                }
            }
        }
    }
}

// Writing charges each byte and each number, reading each byte and the value.
#[test]
fn the_encoding_charges_what_the_contract_states() {
    let value = Value::from_random_stream(stream_of(300, &[0, 7]), &mut default_context());
    let c = &mut default_context();
    let bytes = encode_value(&value.unwrap(), c).unwrap();
    assert_eq!((bytes.len(), c.work_used()), (43, 43 + 4));
    let c = &mut default_context();
    decode_value(&bytes, c).unwrap();
    assert_eq!(c.work_used(), 43 + 1);
}

// A block is charged by its bytes, and every new stream by its labels.
#[test]
fn blocks_and_forks_charge_what_the_contract_states() {
    for labels in [&[][..], &[1], &[1, 2, 3]] {
        let stream = stream_of(0, labels);
        let count = labels.len() as u64;
        let c = &mut default_context();
        stream.next_block(c).unwrap();
        assert_eq!(c.work_used(), 64 + count);
        let c = &mut default_context();
        let child = stream.fork(9, c).unwrap();
        assert_eq!(c.work_used(), 64 + 1 + count);
        assert_eq!(child.storage(), Storage::new(1, 48 + 8 * (count + 1)));
    }
}
