//! Reproducible random streams: explicit, immutable streams of random bytes
//! that a seed or a key determines and that can be forked.
//!
//! A [`RandomStream`] is a value. It holds the [`RandomAlgorithm`], a 256-bit
//! key, the counter of its next block and the labels by which it was forked, and
//! no operation changes it: an operation that takes random bytes returns them in
//! a [`SampleResult`] with the stream that goes on after them. Two runs with the
//! same stream and the same operations therefore give the same results, on every
//! platform, and an operation that fails leaves nothing to undo.
//!
//! [`RandomStream::fork`] derives an independent stream from a stream and a
//! label. The child depends on the key of its parent and on the label alone, not
//! on how much the parent was used, so the parts of a computation can each take
//! a stream of their own and stay reproducible when one of them changes how much
//! it draws.
//!
//! [`RandomStream::integers`] takes uniform integers between two bounds from a
//! stream, and [`RandomStream::permute`] gives the elements of a list in a random
//! order.
//!
//! ```
//! use kalyx::context::CancelFlag;
//! use kalyx::number::Integer;
//! use kalyx::random::RandomStream;
//! use kalyx::{Context, Limits};
//!
//! let mut context = Context::new(Limits::new(), CancelFlag::new());
//! let stream = RandomStream::from_seed(&Integer::from(42_i64), &mut context)?;
//! let first = stream.next_block(&mut context)?;
//! assert_eq!(first.value[..4], [0xdb, 0x45, 0xcf, 0xd1]);
//! assert_eq!((first.consumed, first.stream.counter()), (1, 1));
//! // The stream itself did not change, so it gives the same block again.
//! assert_eq!(stream.next_block(&mut context)?, first);
//!
//! let child = stream.fork(7, &mut context)?;
//! assert_eq!(child.fork_path(), [7]);
//! // Forking after the first block gives the same child.
//! assert_eq!(first.stream.fork(7, &mut context)?, child);
//! # Ok::<(), kalyx::Error>(())
//! ```
//!
//! A stream is for results that can be reproduced, not for secrets. Do not make
//! keys, passwords or tokens with it: the same seed gives the same bytes to
//! everyone, and the display and the encoding of a stream show its key. Nothing
//! here reads randomness from the operating system.
//!
//! The generator is the block function of ChaCha20 (RFC 8439), written in this
//! crate. The rules of this module are stated in the component contract,
//! `docs/components/random-stream/contract.md`.

mod chacha;
mod sampling;
#[cfg(test)]
mod sampling_tests;
#[cfg(test)]
mod tests;

use crate::context::{Storage, StorageCost};
use crate::digest::sha256;
use crate::number::Integer;
use crate::{Context, Error, FaultKind, LimitField, LimitScope, Result};

use chacha::{BLOCK_BYTES, KEY_BYTES, NONCE_BYTES, chacha20_block};

/// What is hashed before a seed, so that a key from a seed is the digest of
/// nothing else that the library hashes.
const SEED_TAG: [u8; 16] = *b"kalyx-m5-seed-v1";

/// The work of one block, one unit for each of its bytes.
const BLOCK_CHARGE: u64 = BLOCK_BYTES as u64;

/// The logical bytes of a stream without labels: its key, its counter and the
/// length of its path.
const ROOT_BYTES: u64 = 48;

/// The logical bytes of a label of the path.
const LABEL_BYTES: u64 = 8;

/// The generator of a stream.
///
/// The name of the algorithm stands in the display and in the encoding of every
/// stream. Whatever changes the results of a stream gets a new variant; the
/// results of a variant never change.
///
/// The enum can gain variants, so a `match` outside kalyx needs a wildcard:
///
/// ```compile_fail,E0004
/// fn bits(algorithm: kalyx::random::RandomAlgorithm) -> u32 {
///     match algorithm {
///         kalyx::random::RandomAlgorithm::ChaCha20 => 256,
///     }
/// }
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum RandomAlgorithm {
    /// The block function of ChaCha20 with 20 rounds (RFC 8439), with a 64-bit
    /// block counter and separate nonces for blocks and for forks.
    ChaCha20,
}

impl RandomAlgorithm {
    /// The name of the algorithm in lowercase ASCII, such as `chacha20`.
    #[must_use]
    pub const fn keyword(self) -> &'static str {
        match self {
            Self::ChaCha20 => "chacha20",
        }
    }
}

/// The message about a name that no algorithm has.
pub(crate) const UNKNOWN_ALGORITHM: &str =
    "expected the name of a random generator, which is chacha20";

/// Reads the [`keyword`](RandomAlgorithm::keyword) of an algorithm; any other
/// text is a syntax error without a span.
impl std::str::FromStr for RandomAlgorithm {
    type Err = Error;

    fn from_str(text: &str) -> Result<Self> {
        match text {
            "chacha20" => Ok(Self::ChaCha20),
            _ => Err(Error::new(FaultKind::Syntax, None, UNKNOWN_ALGORITHM)),
        }
    }
}

/// What an operation took from a stream, with the stream that goes on after it.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct SampleResult<T> {
    /// The generator that gave the value.
    pub algorithm: RandomAlgorithm,
    /// The stream after the operation. The stream that the operation was given
    /// is unchanged, and gives the same value again.
    pub stream: RandomStream,
    /// How many blocks of 64 bytes the operation used, by which the counter of
    /// `stream` is larger than before.
    pub consumed: u64,
    /// The value.
    pub value: T,
}

/// An immutable stream of random blocks.
///
/// Two streams are equal when their algorithm, key, counter and path are.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct RandomStream {
    algorithm: RandomAlgorithm,
    key: [u8; KEY_BYTES],
    counter: u64,
    fork_path: Vec<u64>,
}

impl RandomStream {
    /// The root stream of `seed`, any integer. Its key is the SHA-256 digest of
    /// the 16 bytes `kalyx-m5-seed-v1`, followed by the seed in two's complement
    /// with the least significant byte first, in the fewest bytes that hold it
    /// with its sign: `00` for 0, `7f` for 127, `80 00` for 128 and `80` for
    /// $-128$. Different seeds give different inputs to the digest.
    ///
    /// Charges one unit per byte of that input.
    ///
    /// # Errors
    ///
    /// `ResourceLimit` when the stream does not fit the storage limits, before
    /// the charge, or the charge the work; and `Cancelled` or `DeadlineExceeded`
    /// on interruption.
    pub fn from_seed(seed: &Integer, context: &mut Context) -> Result<Self> {
        context.check_storage(stream_cost(0), LimitScope::Value)?;
        context.charge((SEED_TAG.len() as u64).saturating_add(seed.signed_length()))?;
        let mut input = SEED_TAG.to_vec();
        input.extend_from_slice(&seed.to_signed_bytes());
        Ok(Self::from_key_bytes(sha256(&input)))
    }

    /// The root stream of ChaCha20 with these 32 bytes as its key, taken as they
    /// are.
    #[must_use]
    pub const fn from_key_bytes(key: [u8; 32]) -> Self {
        Self {
            algorithm: RandomAlgorithm::ChaCha20,
            key,
            counter: 0,
            fork_path: Vec::new(),
        }
    }

    /// The stream with these fields, which were decoded.
    pub(crate) const fn from_fields(
        algorithm: RandomAlgorithm,
        key: [u8; 32],
        counter: u64,
        fork_path: Vec<u64>,
    ) -> Self {
        Self {
            algorithm,
            key,
            counter,
            fork_path,
        }
    }

    /// The generator of the stream.
    #[must_use]
    pub const fn algorithm(&self) -> RandomAlgorithm {
        self.algorithm
    }

    /// The 256-bit key of the stream.
    #[must_use]
    pub const fn key(&self) -> &[u8; 32] {
        &self.key
    }

    /// The number of the next block: how many blocks the stream has given since
    /// its root or its fork.
    #[must_use]
    pub const fn counter(&self) -> u64 {
        self.counter
    }

    /// The labels by which the stream was forked from its root, the first one
    /// first; none for a root.
    #[must_use]
    pub fn fork_path(&self) -> &[u64] {
        &self.fork_path
    }

    /// The child of this stream with the label `label`: a stream with a key of
    /// its own, the counter 0 and the path of this stream followed by `label`.
    ///
    /// The key depends on the key of this stream and on the label alone. The same
    /// label gives the same child however many blocks this stream has given,
    /// another label another child, and the labels 1 and then 2 another stream
    /// than 2 and then 1. This stream does not change, and it can still be used:
    /// its own blocks and its children come from different inputs of the
    /// generator.
    ///
    /// Charges 64 units and one per label of the new path.
    ///
    /// # Errors
    ///
    /// `ResourceLimit` with `LimitField::Depth` when the new path is longer than
    /// `max_depth`, or when the child does not fit the storage limits, both before
    /// the charge, or the charge the work; and `Cancelled` or `DeadlineExceeded`
    /// on interruption.
    pub fn fork(&self, label: u64, context: &mut Context) -> Result<Self> {
        let labels = self.labels().saturating_add(1);
        context.check(LimitField::Depth, labels)?;
        context.check_storage(stream_cost(labels), LimitScope::Value)?;
        context.charge(BLOCK_CHARGE.saturating_add(labels))?;
        let block = match self.algorithm {
            RandomAlgorithm::ChaCha20 => chacha20_block(&self.key, 0, &fork_nonce(label)),
        };
        let mut key = [0; KEY_BYTES];
        key.copy_from_slice(&block[..KEY_BYTES]);
        let mut fork_path = Vec::with_capacity(self.fork_path.len() + 1);
        fork_path.extend_from_slice(&self.fork_path);
        fork_path.push(label);
        Ok(Self {
            algorithm: self.algorithm,
            key,
            counter: 0,
            fork_path,
        })
    }

    /// The next 64 bytes of the stream, and the stream after them.
    ///
    /// Charges 64 units for the block and one per label of the path, which the new
    /// stream has too.
    ///
    /// # Errors
    ///
    /// `Fault(OutsideDomain)` when the counter is $2^{64} - 1$, the end of the
    /// stream; `ResourceLimit` when the new stream does not fit the storage
    /// limits, both before the charge, or the charge the work; and `Cancelled` or
    /// `DeadlineExceeded` on interruption.
    pub fn next_block(&self, context: &mut Context) -> Result<SampleResult<[u8; 64]>> {
        let counter = self.after(self.counter)?;
        context.check_storage(self.storage(), LimitScope::Value)?;
        context.charge(BLOCK_CHARGE.saturating_add(self.labels()))?;
        Ok(SampleResult {
            algorithm: self.algorithm,
            stream: Self {
                counter,
                ..self.clone()
            },
            consumed: 1,
            value: self.block(self.counter),
        })
    }

    /// The number after `number`, or `Fault(OutsideDomain)` at the end of the
    /// stream, whose last block has the number $2^{64} - 2$.
    fn after(&self, number: u64) -> Result<u64> {
        number
            .checked_add(1)
            .ok_or_else(|| outside_domain("the random stream has no blocks left"))
    }

    /// The block `number` of the stream, which is below $2^{64} - 1$. The caller
    /// charged it.
    fn block(&self, number: u64) -> [u8; BLOCK_BYTES] {
        match self.algorithm {
            RandomAlgorithm::ChaCha20 => chacha20_block(
                &self.key,
                (number & 0xFFFF_FFFF) as u32,
                &block_nonce((number >> 32) as u32),
            ),
        }
    }

    /// The number of labels of the path.
    fn labels(&self) -> u64 {
        self.fork_path.len() as u64
    }

    /// Whether `self` and `other` hold the same fields, for one unit and one per
    /// label of the longer path.
    pub(crate) fn same_fields(&self, other: &Self, context: &mut Context) -> Result<bool> {
        let (own, others) = (self.labels(), other.labels());
        let longer = if own < others { others } else { own };
        context.charge(longer.saturating_add(1))?;
        Ok(self == other)
    }

    /// The display text of the stream, such as
    /// `random-stream(chacha20, key=0x…, counter=3, path=[1, 7])` with 64
    /// lowercase hexadecimal digits of the key. There is no input syntax for it.
    ///
    /// Charges the bytes of the text as output before any of it is written.
    ///
    /// # Errors
    ///
    /// `ResourceLimit` when the text does not fit the output or its charge the
    /// work; and `Cancelled` or `DeadlineExceeded` on interruption.
    pub fn display(&self, context: &mut Context) -> Result<String> {
        context.charge_output(self.display_length())?;
        let mut text = String::from("random-stream(");
        text.push_str(self.algorithm.keyword());
        text.push_str(", key=0x");
        for byte in self.key {
            text.push(hex_digit(byte >> 4));
            text.push(hex_digit(byte & 0x0F));
        }
        text.push_str(", counter=");
        text.push_str(&self.counter.to_string());
        text.push_str(", path=[");
        for (index, label) in self.fork_path.iter().enumerate() {
            if index > 0 {
                text.push_str(", ");
            }
            text.push_str(&label.to_string());
        }
        text.push_str("])");
        Ok(text)
    }

    /// The bytes of the display text.
    fn display_length(&self) -> u64 {
        let fixed = "random-stream(, key=0x, counter=, path=[])".len() + 2 * KEY_BYTES;
        let separators = 2 * self.labels().saturating_sub(1);
        let mut length = fixed as u64
            + self.algorithm.keyword().len() as u64
            + decimal_digits(self.counter)
            + separators;
        for label in &self.fork_path {
            length += decimal_digits(*label);
        }
        length
    }
}

impl StorageCost for RandomStream {
    /// One node, 32 bytes for the key, and 8 bytes each for the counter, the path
    /// and every label.
    fn storage(&self) -> Storage {
        stream_cost(self.labels())
    }
}

/// The logical bytes of a stream with `labels` labels in its path, or `None`
/// beyond `u64::MAX`, for a number of labels that only an input can declare.
pub(crate) const fn stream_bytes(labels: u64) -> Option<u64> {
    match LABEL_BYTES.checked_mul(labels) {
        Some(bytes) => bytes.checked_add(ROOT_BYTES),
        None => None,
    }
}

/// The storage cost of a stream with `labels` labels in its path.
const fn stream_cost(labels: u64) -> Storage {
    match stream_bytes(labels) {
        Some(bytes) => Storage::new(1, bytes),
        None => Storage::new(1, u64::MAX),
    }
}

/// The nonce of the blocks whose number has the upper half `high`. Its first
/// four bytes differ from those of [`fork_nonce`].
const fn block_nonce(high: u32) -> [u8; NONCE_BYTES] {
    let [b0, b1, b2, b3] = high.to_le_bytes();
    [b'G', b'E', b'N', 0, b0, b1, b2, b3, 0, 0, 0, 0]
}

/// The nonce of the block whose first half is the key of the child `label`.
const fn fork_nonce(label: u64) -> [u8; NONCE_BYTES] {
    let [l0, l1, l2, l3, l4, l5, l6, l7] = label.to_le_bytes();
    [b'F', b'O', b'R', b'K', l0, l1, l2, l3, l4, l5, l6, l7]
}

/// The fault of an argument outside the domain of an operation.
fn outside_domain(what: &'static str) -> Error {
    Error::new(FaultKind::OutsideDomain, None, what)
}

/// The lowercase hexadecimal digit of `value`, which is below 16.
const fn hex_digit(value: u8) -> char {
    if value < 10 {
        (b'0' + value) as char
    } else {
        (b'a' + (value - 10)) as char
    }
}

/// The number of decimal digits of `value`, 1 for 0.
const fn decimal_digits(value: u64) -> u64 {
    match value.checked_ilog10() {
        Some(log) => log as u64 + 1,
        None => 1,
    }
}
