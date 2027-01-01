//! Unit tests of the random streams: the published vectors of ChaCha20, the
//! vectors of `vectors/random_stream.tsv`, the spelling of a seed and the ends
//! of the counter.

use super::chacha::{chacha20_block, quarter_round, quarter_round_at};
use super::{RandomAlgorithm, RandomStream, block_nonce, fork_nonce};
use crate::context::{CancelFlag, Storage, StorageCost};
use crate::encoding::{decode_value, encode_value};
use crate::number::Integer;
use crate::test_support::Sequence;
use crate::value::Value;
use crate::{Context, ErrorKind, FaultKind, Limits};

const VECTORS: &str = include_str!("../../vectors/random_stream.tsv");

pub(super) fn context() -> Context {
    Context::new(Limits::new(), CancelFlag::new())
}

pub(super) fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

fn from_hex(text: &str) -> Vec<u8> {
    assert!(text.len().is_multiple_of(2), "{text}");
    let digits = (0..text.len()).step_by(2);
    digits
        .map(|at| u8::from_str_radix(&text[at..at + 2], 16).unwrap())
        .collect()
}

fn words<const N: usize>(text: &str) -> [u32; N] {
    let words: Vec<u32> = text
        .split(' ')
        .map(|word| u32::from_str_radix(word, 16).unwrap())
        .collect();
    words.try_into().unwrap()
}

/// The integer that `text` spells in decimal, of any size.
pub(super) fn integer(text: &str) -> Integer {
    let (negative, digits) = match text.strip_prefix('-') {
        Some(digits) => (true, digits),
        None => (false, text),
    };
    let wide = Limits::new().with_max_integer_bits(1 << 20);
    let c = &mut Context::new(wide, CancelFlag::new());
    let mut value = Integer::from(0_i64);
    for digit in digits.bytes() {
        let digit = Integer::from(u64::from(digit - b'0'));
        value = value.multiply(&Integer::from(10_i64), c).unwrap();
        value = value.add(&digit, c).unwrap();
    }
    if negative { value.negated() } else { value }
}

pub(super) fn seeded(seed: &str) -> RandomStream {
    RandomStream::from_seed(&integer(seed), &mut context()).unwrap()
}

// ---------------------------------------------------------------------------
// The published vectors

// RFC 8439, section 2.1.1: the quarter round.
#[test]
fn the_quarter_round_is_the_one_of_the_standard() {
    let given = words("11111111 01020304 9b8d6f43 01234567");
    let expected = words::<4>("ea2a92f4 cb1cf8ce 4581472e 5881c4bb");
    assert_eq!(quarter_round(given), expected);
}

// RFC 8439, section 2.2.1: a quarter round on the state.
#[test]
fn the_quarter_round_on_a_state_is_the_one_of_the_standard() {
    let mut state = words(
        "879531e0 c5ecf37d 516461b1 c9a62f8a 44c20ef3 3390af7f d9fc690b 2a5f714c \
         53372767 b00a5631 974c541a 359e9963 5c971061 3d631689 2098d9d6 91dbd320",
    );
    let expected = words(
        "879531e0 c5ecf37d bdb886dc c9a62f8a 44c20ef3 3390af7f d9fc690b cfacafd2 \
         e46bea80 b00a5631 974c541a 359e9963 5c971061 ccc07c79 2098d9d6 91dbd320",
    );
    quarter_round_at(&mut state, [2, 7, 8, 13]);
    assert_eq!(state, expected);
}

/// A vector of the block function: where RFC 8439 states it, the key, the
/// counter of the first block, the nonce, and the first bytes of the blocks.
type Published = (&'static str, &'static str, u32, &'static str, &'static str);

const ZERO_KEY: &str = "0000000000000000000000000000000000000000000000000000000000000000";

/// The vectors of RFC 8439 (June 2018) for the block function.
const PUBLISHED: [Published; 7] = [
    (
        "section 2.3.2",
        "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f",
        1,
        "000000090000004a00000000",
        "10f1e7e4d13b5915500fdd1fa32071c4c7d1f4c733c068030422aa9ac3d46c4e\
         d2826446079faa0914c2d705d98b02a2b5129cd1de164eb9cbd083e8a2503c4e",
    ),
    (
        "section 2.4.2",
        "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f",
        1,
        "000000000000004a00000000",
        "224f51f3401bd9e12fde276fb8631ded8c131f823d2c06e27e4fcaec9ef3cf78\
         8a3b0aa372600a92b57974cded2b9334794cba40c63e34cdea212c4cf07d41b7\
         69a6749f3f630f4122cafe28ec4dc47e26d4346d70b98c73f3e9c53ac40c5945\
         398b6eda1a832c89c167eacd901d7e2bf363",
    ),
    (
        "appendix A.1, test vector 1",
        ZERO_KEY,
        0,
        "000000000000000000000000",
        "76b8e0ada0f13d90405d6ae55386bd28bdd219b8a08ded1aa836efcc8b770dc7\
         da41597c5157488d7724e03fb8d84a376a43b8f41518a11cc387b669b2ee6586",
    ),
    (
        "appendix A.1, test vector 2",
        ZERO_KEY,
        1,
        "000000000000000000000000",
        "9f07e7be5551387a98ba977c732d080dcb0f29a048e3656912c6533e32ee7aed\
         29b721769ce64e43d57133b074d839d531ed1f28510afb45ace10a1f4b794d6f",
    ),
    (
        "appendix A.1, test vector 3",
        "0000000000000000000000000000000000000000000000000000000000000001",
        1,
        "000000000000000000000000",
        "3aeb5224ecf849929b9d828db1ced4dd832025e8018b8160b82284f3c949aa5a\
         8eca00bbb4a73bdad192b5c42f73f2fd4e273644c8b36125a64addeb006c13a0",
    ),
    (
        "appendix A.1, test vector 4",
        "00ff000000000000000000000000000000000000000000000000000000000000",
        2,
        "000000000000000000000000",
        "72d54dfbf12ec44b362692df94137f328fea8da73990265ec1bbbea1ae9af0ca\
         13b25aa26cb4a648cb9b9d1be65b2c0924a66c54d545ec1b7374f4872e99f096",
    ),
    (
        "appendix A.1, test vector 5",
        ZERO_KEY,
        0,
        "000000000000000000000002",
        "c2c64d378cd536374ae204b9ef933fcd1a8b2288b3dfa49672ab765b54ee27c7\
         8a970e0e955c14f3a88e741b97c286f75f8fc299e8148362fa198a39531bed6d",
    ),
];

#[test]
fn the_block_function_reproduces_the_published_vectors() {
    for (place, key, counter, nonce, expected) in PUBLISHED {
        let key: [u8; 32] = from_hex(key).try_into().unwrap();
        let nonce: [u8; 12] = from_hex(nonce).try_into().unwrap();
        let expected = from_hex(expected);
        for (index, part) in expected.chunks(64).enumerate() {
            let block = chacha20_block(&key, counter + index as u32, &nonce);
            assert_eq!(hex(&block[..part.len()]), hex(part), "{place}");
        }
    }
}

// ---------------------------------------------------------------------------
// The vectors of the streams

/// The rows of the kind `kind` of `vectors/random_stream.tsv`: the name, the
/// input and what it gives.
pub(super) fn rows(kind: &str) -> Vec<[&'static str; 3]> {
    let mut lines = VECTORS.lines();
    assert_eq!(lines.next(), Some("id\tkind\tinput\texpected"));
    let rows = lines.map(|line| {
        let columns: Vec<&str> = line.split('\t').collect();
        let [id, kind, input, expected] = columns[..] else {
            panic!("a row without four columns: {line}");
        };
        (kind, [id, input, expected])
    });
    let found: Vec<[&str; 3]> = rows
        .filter(|(row, _)| *row == kind)
        .map(|(_, row)| row)
        .collect();
    assert!(!found.is_empty(), "{kind}");
    found
}

#[test]
fn every_row_has_a_kind_that_a_test_reads() {
    assert!(VECTORS.ends_with('\n') && !VECTORS.contains('\r'));
    let kinds = [
        ("seed", 9),
        ("block", 5),
        ("fork", 6),
        ("value", 4),
        ("integers", 15),
        ("permute", 7),
        ("chain", 1),
    ];
    assert_eq!(
        kinds.map(|(kind, _)| rows(kind).len()),
        kinds.map(|(_, count)| count)
    );
    assert_eq!(VECTORS.lines().count(), 1 + 47);
}

#[test]
fn a_seed_gives_the_key_of_its_vector() {
    for [id, seed, key] in rows("seed") {
        let stream = seeded(seed);
        assert_eq!(hex(stream.key()), key, "{id}");
        assert_eq!((stream.counter(), stream.fork_path().len()), (0, 0), "{id}");
        assert_eq!(stream.algorithm(), RandomAlgorithm::ChaCha20);
        let key: [u8; 32] = from_hex(key).try_into().unwrap();
        assert_eq!(stream, RandomStream::from_key_bytes(key), "{id}");
    }
}

#[test]
fn a_stream_gives_the_blocks_of_its_vectors() {
    for [id, input, expected] in rows("block") {
        let (seed, number) = input.split_once("; ").unwrap();
        let number: u64 = number.parse().unwrap();
        let root = seeded(seed);
        let stream = RandomStream::from_fields(root.algorithm(), *root.key(), number, Vec::new());
        let result = stream.next_block(&mut context()).unwrap();
        assert_eq!(hex(&result.value), expected, "{id}");
        assert_eq!(result.algorithm, RandomAlgorithm::ChaCha20);
        assert_eq!((result.consumed, result.stream.counter()), (1, number + 1));
        assert_eq!(result.stream.key(), root.key());
    }
}

#[test]
fn a_fork_has_the_key_of_its_vector() {
    for [id, input, expected] in rows("fork") {
        let (seed, labels) = input.split_once("; ").unwrap();
        let mut stream = seeded(seed);
        let labels: Vec<u64> = labels
            .split(' ')
            .map(|label| label.parse().unwrap())
            .collect();
        for label in &labels {
            stream = stream.fork(*label, &mut context()).unwrap();
        }
        assert_eq!(hex(stream.key()), expected, "{id}");
        assert_eq!((stream.counter(), stream.fork_path()), (0, &labels[..]));
    }
}

#[test]
fn a_value_has_the_bytes_and_the_text_of_its_vector() {
    for [id, text, encoding] in rows("value") {
        let c = &mut context();
        let value = decode_value(&from_hex(encoding), c).unwrap();
        assert_eq!(value.display(c).unwrap(), text, "{id}");
        let stream = value.as_random_stream().unwrap().clone();
        let again = Value::from_random_stream(stream, c).unwrap();
        assert_eq!(hex(&encode_value(&again, c).unwrap()), encoding, "{id}");
    }
}

// ---------------------------------------------------------------------------
// The seed, the nonces and the counter

#[test]
fn a_seed_is_spelled_in_the_fewest_signed_bytes() {
    let cases = [
        ("0", "00"),
        ("-1", "ff"),
        ("1", "01"),
        ("127", "7f"),
        ("128", "8000"),
        ("-128", "80"),
        ("-129", "7fff"),
        ("255", "ff00"),
        ("-256", "00ff"),
        ("32767", "ff7f"),
        ("32768", "008000"),
        ("-32768", "0080"),
    ];
    for (text, bytes) in cases {
        let value = integer(text);
        assert_eq!(hex(&value.to_signed_bytes()), bytes, "{text}");
        assert_eq!(value.signed_length(), bytes.len() as u64 / 2, "{text}");
    }
}

// The charge of a seed is the length that is known before its bytes are.
#[test]
fn the_length_of_a_seed_is_known_from_its_bits() {
    let c = &mut Context::new(Limits::new().with_max_work(u64::MAX), CancelFlag::new());
    let (one, mut power) = (Integer::from(1_i64), Integer::from(1_i64));
    for _ in 0..300 {
        let (above, below) = (
            power.add(&one, c).unwrap(),
            power.subtract(&one, c).unwrap(),
        );
        for value in [&power, &above, &below] {
            for value in [value.clone(), value.clone().negated()] {
                let length = value.to_signed_bytes().len() as u64;
                assert_eq!(value.signed_length(), length, "{value}");
            }
        }
        power = power.shl_bits(1);
    }
}

#[test]
fn a_seed_charges_its_bytes() {
    for (seed, bytes) in [("0", 1), ("-128", 1), ("128", 2), ("-129", 2)] {
        let c = &mut context();
        RandomStream::from_seed(&integer(seed), c).unwrap();
        assert_eq!(c.work_used(), 16 + bytes, "{seed}");
    }
}

#[test]
fn blocks_and_forks_have_different_nonces() {
    assert_eq!(hex(&block_nonce(0x0403_0201)), "47454e000102030400000000");
    assert_eq!(
        hex(&fork_nonce(0x0807_0605_0403_0201)),
        "464f524b0102030405060708"
    );
}

#[test]
fn the_last_number_has_no_block() {
    let root = seeded("42");
    let at = |counter| RandomStream::from_fields(root.algorithm(), *root.key(), counter, vec![3]);
    let last = at(u64::MAX - 1).next_block(&mut context()).unwrap();
    assert_eq!(last.stream, at(u64::MAX));
    let c = &mut context();
    let error = last.stream.next_block(c).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
    assert_eq!((c.work_used(), c.retained()), (0, Storage::ZERO));
    // A used-up stream still has children.
    let child = last.stream.fork(1, &mut context()).unwrap();
    assert_eq!(child, at(0).fork(1, &mut context()).unwrap());
}

// ---------------------------------------------------------------------------
// The cost and the text

/// A stream with generated fields, some of them at the ends of their ranges.
fn generated(sequence: &mut Sequence) -> RandomStream {
    let mut word = || match sequence.next_in(0, 4) {
        0 => 0,
        1 => u64::MAX,
        2 => 10_u64.pow(sequence.next_in(0, 19) as u32),
        3 => 10_u64.pow(sequence.next_in(1, 19) as u32) - 1,
        _ => sequence.next_in(0, i64::from(u32::MAX)) as u64,
    };
    let counter = word();
    let mut path = Vec::new();
    while word().is_multiple_of(2) && path.len() < 6 {
        path.push(word());
    }
    let mut key = [0; 32];
    for byte in &mut key {
        *byte = sequence.next_in(0, 255) as u8;
    }
    RandomStream::from_fields(RandomAlgorithm::ChaCha20, key, counter, path)
}

#[test]
fn the_text_is_charged_by_its_length_before_it_is_written() {
    let mut sequence = Sequence::new(0x5712_0001);
    for _ in 0..500 {
        let stream = generated(&mut sequence);
        let c = &mut context();
        let text = stream.display(c).unwrap();
        let length = text.len() as u64;
        assert_eq!((c.output_used(), c.work_used()), (length, length));
        assert_eq!(stream.display_length(), length, "{text}");
        let short = Limits::new().with_max_output_bytes(length - 1);
        let c = &mut Context::new(short, CancelFlag::new());
        let error = stream.display(c).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::ResourceLimit);
        assert_eq!(c.output_used(), 0);
    }
}

#[test]
fn an_algorithm_is_read_from_its_keyword_alone() {
    let chacha = RandomAlgorithm::ChaCha20;
    assert_eq!(chacha.keyword().parse::<RandomAlgorithm>().unwrap(), chacha);
    for text in ["", "chacha", "ChaCha20", " chacha20", "chacha20 ", "pcg64"] {
        let error = text.parse::<RandomAlgorithm>().unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Syntax), "{text}");
        assert_eq!(error.span(), None, "{text}");
    }
}

#[test]
fn a_stream_costs_its_key_its_counter_and_its_labels() {
    let c = &mut context();
    let mut stream = seeded("42");
    for labels in 0..5 {
        assert_eq!(stream.storage(), Storage::new(1, 48 + 8 * labels));
        let value = Value::from_random_stream(stream.clone(), c).unwrap();
        assert_eq!(value.storage(), stream.storage());
        stream = stream.fork(labels, c).unwrap();
    }
}
