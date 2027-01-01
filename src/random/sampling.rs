//! Uniform integers and random permutations from a stream.
//!
//! One operation takes the blocks of its stream in their order and reads each as
//! eight words of 64 bits. What it leaves of its last block is dropped, so the
//! stream that it returns starts at a block that nothing was taken from.

use crate::context::{Storage, StorageCost};
use crate::number::Integer;
use crate::value::List;
use crate::{Context, LimitField, LimitScope, Result};

use super::chacha::BLOCK_BYTES;
use super::{BLOCK_CHARGE, RandomStream, SampleResult, outside_domain};

/// The words of a block.
const BLOCK_WORDS: usize = BLOCK_BYTES / 8;

impl RandomStream {
    /// `count` integers that are uniform between `low` and `high`, both included,
    /// and independent of each other.
    ///
    /// The integers take their words one after the other from the same blocks, and
    /// the next operation starts at a new block. So two integers from one call are
    /// in general not the integers of two calls for one each: the second of them
    /// is the second word of a block here and the first word of the next block
    /// there.
    ///
    /// ```
    /// use kalyx::context::CancelFlag;
    /// use kalyx::number::Integer;
    /// use kalyx::random::RandomStream;
    /// use kalyx::{Context, Limits};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// let c = &mut context;
    /// let stream = RandomStream::from_seed(&Integer::from(42_i64), c)?;
    /// let (one, six) = (Integer::from(1_i64), Integer::from(6_i64));
    /// let dice = stream.integers(&one, &six, 3, c)?;
    /// assert_eq!(dice.value, [1_i64, 6, 5].map(Integer::from));
    /// assert_eq!((dice.consumed, dice.stream.counter()), (1, 1));
    /// let more = dice.stream.integers(&one, &six, 3, c)?;
    /// assert_eq!(more.value, [4_i64, 1, 5].map(Integer::from));
    /// # Ok::<(), kalyx::Error>(())
    /// ```
    ///
    /// Charges one unit for the difference of the bounds, one per label of the
    /// path, one for each integer and for each word or candidate that is rejected,
    /// and 64 for each block.
    ///
    /// # Errors
    ///
    /// `Fault(OutsideDomain)` when `low` is greater than `high`, before anything is
    /// charged, and when the stream has no blocks left; `ResourceLimit` when the
    /// integers do not fit the storage limits, of which `max_nodes` is compared
    /// with `count` before the first one, when the bound of `high - low` exceeds
    /// `max_integer_bits`, or the charge the work; and `Cancelled` or
    /// `DeadlineExceeded` on interruption.
    pub fn integers(
        &self,
        low: &Integer,
        high: &Integer,
        count: u64,
        context: &mut Context,
    ) -> Result<SampleResult<Vec<Integer>>> {
        self.integers_counted(low, high, Some(count), context)
    }

    /// [`integers`](Self::integers) for a `count` that may not fit in a `u64`:
    /// `None` stands for such a number, which exceeds `max_nodes` whatever it is.
    pub(crate) fn integers_counted(
        &self,
        low: &Integer,
        high: &Integer,
        count: Option<u64>,
        context: &mut Context,
    ) -> Result<SampleResult<Vec<Integer>>> {
        if low > high {
            return Err(outside_domain("the lower bound is above the upper bound"));
        }
        context.check_bound_at(LimitField::Nodes, count, None)?;
        let range = Range::of(high.subtract(low, context)?);
        let mut draw = Draw::start(self, context)?;
        let (mut values, mut total) = (Vec::new(), Storage::ZERO);
        // The check above let no `None` through.
        for _ in 0..count.unwrap_or(0) {
            context.charge(1)?;
            let value = low.add_unchecked(&draw.offset(&range, context)?);
            total = total.saturating_add(value.storage());
            context.check_storage(total, LimitScope::Value)?;
            values.push(value);
        }
        Ok(draw.finish(values))
    }

    /// The elements of `list` in a random order, each order with the same
    /// probability.
    ///
    /// ```
    /// use kalyx::context::CancelFlag;
    /// use kalyx::number::Integer;
    /// use kalyx::random::RandomStream;
    /// use kalyx::value::Value;
    /// use kalyx::{Context, Limits};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// let c = &mut context;
    /// let stream = RandomStream::from_seed(&Integer::from(42_i64), c)?;
    /// let list = kalyx::syntax::parse_literal("[1, 2, 3, 4, 5]", c)?;
    /// let mixed = stream.permute(list.as_list().expect("a list"), c)?;
    /// let text = Value::from_list(mixed.value, c)?.display(c)?;
    /// assert_eq!(text, "list(5, 2, 3, 4, 1)");
    /// # Ok::<(), kalyx::Error>(())
    /// ```
    ///
    /// Charges the copy of the list, one unit per label of the path, one for each
    /// element but the first and for each word that is rejected, and 64 for each
    /// block. A list of at most one element uses no block.
    ///
    /// # Errors
    ///
    /// `Fault(OutsideDomain)` when the stream has no blocks left; `ResourceLimit`
    /// when the list or the new stream does not fit the storage limits, or the
    /// charge the work; and `Cancelled` or `DeadlineExceeded` on interruption.
    pub fn permute(&self, list: &List, context: &mut Context) -> Result<SampleResult<List>> {
        let mut draw = Draw::start(self, context)?;
        let mut mixed = list.copied(context)?;
        shuffle(&mut mixed, context, |size, context| {
            draw.below(size, context)
        })?;
        Ok(draw.finish(mixed))
    }
}

/// Mixes `list` by the method of Fisher and Yates in the form of Durstenfeld:
/// for each place from the last to the second, `below(size)` picks one of the
/// `size` places up to it, whose element changes places with the one there. Each
/// order comes from exactly one sequence of picks. Charges one unit per place.
pub(super) fn shuffle(
    list: &mut List,
    context: &mut Context,
    mut below: impl FnMut(u64, &mut Context) -> Result<u64>,
) -> Result<()> {
    for last in (1..list.len()).rev() {
        context.charge(1)?;
        // `usize` is 64 bits wide on every target of the library.
        let pick = below(last as u64 + 1, context)?;
        list.swap(last, pick as usize);
    }
    Ok(())
}

/// The offsets from the lower bound of a range, by how they are drawn.
pub(super) enum Range {
    /// One offset, 0, which needs no word.
    One,
    /// `size` offsets, from $2$ to $2^{64} - 1$.
    Below(u64),
    /// $2^{64}$ offsets: each word is one.
    Words,
    /// More than $2^{64}$ offsets, up to this greatest one.
    UpTo(Integer),
}

impl Range {
    /// The range whose greatest offset is `greatest`, which is not negative.
    pub(super) fn of(greatest: Integer) -> Self {
        match greatest.magnitude_u64() {
            Some(0) => Self::One,
            Some(u64::MAX) => Self::Words,
            Some(greatest) => Self::Below(greatest + 1),
            None => Self::UpTo(greatest),
        }
    }
}

/// The offset below `size` that `word` gives, or `None` for a word that is
/// rejected. This is the method of Lemire (2019): the offset is the high half of
/// the product, and $2^{64} \bmod s$ words of the lowest low halves are rejected,
/// which leaves $\lfloor 2^{64} / s \rfloor$ words for every offset.
pub(super) const fn offset_below(size: u64, word: u64) -> Option<u64> {
    let product = (word as u128) * (size as u128);
    if (product as u64) < size.wrapping_neg() % size {
        None
    } else {
        Some((product >> 64) as u64)
    }
}

/// The offset up to `greatest` that `words` give, the lowest word first, or
/// `None` for a candidate that is rejected: one above `greatest` after the bits
/// that `greatest` does not have were dropped.
pub(super) fn offset_up_to(greatest: &Integer, words: &[u64]) -> Option<Integer> {
    let (mut bytes, mut left) = (Vec::with_capacity(8 * words.len()), greatest.bits());
    for word in words {
        let kept = match left {
            0..64 => word & ((1 << left) - 1),
            _ => *word,
        };
        bytes.extend_from_slice(&kept.to_le_bytes());
        left = left.saturating_sub(64);
    }
    let candidate = Integer::from_little_endian(&bytes);
    (candidate <= *greatest).then_some(candidate)
}

/// The words that one operation takes from a stream.
struct Draw<'a> {
    stream: &'a RandomStream,
    /// The number of the next block.
    counter: u64,
    /// The words of the last block.
    words: [u64; BLOCK_WORDS],
    /// How many of them were taken, all of them before the first block.
    taken: usize,
}

impl<'a> Draw<'a> {
    /// The words of `stream` from its counter on. Checks the storage of the stream
    /// that will be returned and charges its labels, once for the operation.
    fn start(stream: &'a RandomStream, context: &mut Context) -> Result<Self> {
        context.check_storage(stream.storage(), LimitScope::Value)?;
        context.charge(stream.labels())?;
        Ok(Self {
            stream,
            counter: stream.counter,
            words: [0; BLOCK_WORDS],
            taken: BLOCK_WORDS,
        })
    }

    /// The next word, charged with its block when it is the first one of it.
    fn word(&mut self, context: &mut Context) -> Result<u64> {
        if self.taken == BLOCK_WORDS {
            let after = self.stream.after(self.counter)?;
            context.charge(BLOCK_CHARGE)?;
            let block = self.stream.block(self.counter);
            for (word, bytes) in self.words.iter_mut().zip(block.as_chunks().0) {
                *word = u64::from_le_bytes(*bytes);
            }
            (self.counter, self.taken) = (after, 0);
        }
        let word = self.words[self.taken];
        self.taken += 1;
        Ok(word)
    }

    /// An offset below `size`, at least 2, for one unit per rejected word.
    fn below(&mut self, size: u64, context: &mut Context) -> Result<u64> {
        loop {
            if let Some(offset) = offset_below(size, self.word(context)?) {
                return Ok(offset);
            }
            context.charge(1)?;
        }
    }

    /// An offset of `range`, for one unit per rejected word or candidate.
    fn offset(&mut self, range: &Range, context: &mut Context) -> Result<Integer> {
        match range {
            Range::One => Ok(Integer::from(0_u64)),
            Range::Below(size) => Ok(Integer::from(self.below(*size, context)?)),
            Range::Words => Ok(Integer::from(self.word(context)?)),
            Range::UpTo(greatest) => loop {
                let mut words = Vec::new();
                for _ in 0..greatest.bits().div_ceil(64) {
                    words.push(self.word(context)?);
                }
                if let Some(offset) = offset_up_to(greatest, &words) {
                    return Ok(offset);
                }
                context.charge(1)?;
            },
        }
    }

    /// The result of the operation: `value` and the stream after the last block.
    fn finish<T>(self, value: T) -> SampleResult<T> {
        SampleResult {
            algorithm: self.stream.algorithm,
            stream: RandomStream {
                counter: self.counter,
                ..self.stream.clone()
            },
            consumed: self.counter - self.stream.counter,
            value,
        }
    }
}
