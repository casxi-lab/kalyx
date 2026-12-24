//! The positions of an enumeration that was read: whether the enumeration makes
//! this choice, whether it is the last one, and how many choices are left.
//!
//! A product chooses one position of every source; a permutation and a
//! combination choose `k` positions of the only source. The choices stand in the
//! lexicographic order of their positions. The number of those after a choice
//! follows from its positions alone, and is far larger than they are, so its
//! arithmetic is charged by the amount of the scratch operations of
//! [`Integer`], as that of the other counts of an iterator.

use super::reader::Reader;
use crate::number::Integer;
use crate::value::EnumerationKind;
use crate::{Context, Result};

/// The positions of one source that a permutation has taken, one bit each.
struct TakenPositions {
    words: Vec<u64>,
    length: usize,
}

impl TakenPositions {
    /// No position of a source with `length` elements, for one unit per word.
    fn new(length: usize, context: &mut Context) -> Result<Self> {
        let count = length.div_ceil(u64::BITS as usize);
        context.charge(count as u64)?;
        Ok(Self {
            words: vec![0; count],
            length,
        })
    }

    /// Takes `position`, which is below the length; whether it was free.
    fn take(&mut self, position: usize) -> bool {
        let (word, bit) = (position / 64, 1 << (position % 64));
        let was_free = self.words[word] & bit == 0;
        self.words[word] |= bit;
        was_free
    }

    /// The number of free positions above `position`, for one unit per word.
    fn free_above(&self, position: usize, context: &mut Context) -> Result<u64> {
        let first = position / 64;
        context.charge((self.words.len() - first) as u64)?;
        // The bits of the first word up to the one of `position` do not count.
        let mut taken = (self.words[first] >> (position % 64) >> 1).count_ones() as usize;
        let mut word = first + 1;
        while word < self.words.len() {
            taken += self.words[word].count_ones() as usize;
            word += 1;
        }
        Ok((self.length - 1 - position - taken) as u64)
    }
}

/// Reads the positions of an enumeration of `kind`, one for each source of a
/// product and `k` of the first source otherwise, for one unit each. How many
/// there are is not on the wire.
///
/// # Errors
///
/// `Fault(InvalidEncoding)` for a position beyond its source, and the request
/// failures of the charges.
pub(super) fn read_positions(
    kind: EnumerationKind,
    lengths: &[usize],
    k: usize,
    reader: &mut Reader<'_>,
    context: &mut Context,
) -> Result<Vec<usize>> {
    let width = match kind {
        EnumerationKind::Product => lengths.len(),
        EnumerationKind::Permutation | EnumerationKind::Combination => k,
    };
    let mut positions = Vec::new();
    while positions.len() < width {
        context.charge(1)?;
        let length = length_at(kind, lengths, positions.len());
        positions.push(reader.index(length as u64)? as usize);
    }
    Ok(positions)
}

/// The length of the source of the position at `index`.
fn length_at(kind: EnumerationKind, lengths: &[usize], index: usize) -> usize {
    match kind {
        EnumerationKind::Product => lengths[index],
        EnumerationKind::Permutation | EnumerationKind::Combination => lengths[0],
    }
}

/// Whether the enumeration makes the choice `positions`: each one is below the
/// length of its source, those of a permutation differ, and those of a
/// combination ascend. Charges one unit for each.
///
/// # Errors
///
/// The request failures of the charges.
pub(super) fn is_choice(
    kind: EnumerationKind,
    lengths: &[usize],
    positions: &[usize],
    context: &mut Context,
) -> Result<bool> {
    let mut taken = match (kind, lengths.first()) {
        (EnumerationKind::Permutation, Some(length)) => TakenPositions::new(*length, context)?,
        _ => TakenPositions::new(0, context)?,
    };
    let mut index = 0;
    while index < positions.len() {
        context.charge(1)?;
        let position = positions[index];
        let is_allowed = position < length_at(kind, lengths, index)
            && match kind {
                EnumerationKind::Product => true,
                EnumerationKind::Permutation => taken.take(position),
                EnumerationKind::Combination => index == 0 || positions[index - 1] < position,
            };
        if !is_allowed {
            return Ok(false);
        }
        index += 1;
    }
    Ok(true)
}

/// Whether no choice comes after `positions`, for one unit for each. The last
/// choice has the last position of every source of a product, the last `k`
/// positions in descending order for a permutation, and in ascending order for a
/// combination.
///
/// # Errors
///
/// The request failures of the charges.
pub(super) fn is_last_choice(
    kind: EnumerationKind,
    lengths: &[usize],
    positions: &[usize],
    context: &mut Context,
) -> Result<bool> {
    let mut index = 0;
    while index < positions.len() {
        context.charge(1)?;
        let last = length_at(kind, lengths, index) - 1;
        let expected = match kind {
            EnumerationKind::Product => last,
            EnumerationKind::Permutation => last - index,
            EnumerationKind::Combination => last - (positions.len() - 1 - index),
        };
        if positions[index] != expected {
            return Ok(false);
        }
        index += 1;
    }
    Ok(true)
}

/// The number of choices from `positions` on, which are one of them.
///
/// # Errors
///
/// The request failures of the charges.
pub(super) fn remaining_choices(
    kind: EnumerationKind,
    lengths: &[usize],
    positions: &[usize],
    context: &mut Context,
) -> Result<Integer> {
    let after = match kind {
        EnumerationKind::Product => later_tuples(lengths, positions, context)?,
        EnumerationKind::Permutation => later_arrangements(lengths[0], positions, context)?,
        EnumerationKind::Combination => later_subsets(lengths[0], positions, context)?,
    };
    Ok(after.increment())
}

/// The number of tuples after `positions`: those that agree with it up to one
/// place and have a later position there, by Horner's rule.
fn later_tuples(lengths: &[usize], positions: &[usize], context: &mut Context) -> Result<Integer> {
    let mut later = Integer::from(0_u64);
    let mut index = 0;
    while index < positions.len() {
        let length = Integer::from(lengths[index] as u64);
        let above = Integer::from((lengths[index] - 1 - positions[index]) as u64);
        later = later
            .mul_scratch(&length, context)?
            .add_scratch(&above, context)?;
        index += 1;
    }
    Ok(later)
}

/// As [`later_tuples`] for the arrangements of `length` positions: a place has as
/// many choices as positions are still free.
fn later_arrangements(
    length: usize,
    positions: &[usize],
    context: &mut Context,
) -> Result<Integer> {
    let mut taken = TakenPositions::new(length, context)?;
    let mut later = Integer::from(0_u64);
    let mut index = 0;
    while index < positions.len() {
        let free = Integer::from((length - index) as u64);
        let above = Integer::from(taken.free_above(positions[index], context)?);
        taken.take(positions[index]);
        later = later
            .mul_scratch(&free, context)?
            .add_scratch(&above, context)?;
        index += 1;
    }
    Ok(later)
}

/// The number of subsets after `positions`, which ascend: for each place the
/// subsets that agree with `positions` before it and have all other positions
/// above the one there, a binomial coefficient.
fn later_subsets(length: usize, positions: &[usize], context: &mut Context) -> Result<Integer> {
    let mut later = Integer::from(0_u64);
    let mut binomial = Binomial {
        upper: 0,
        lower: 0,
        value: Integer::from(1_u64),
    };
    let mut index = positions.len();
    while index > 0 {
        index -= 1;
        let above = (length - 1 - positions[index]) as u64;
        binomial = binomial.next(above, context)?;
        later = later.add_scratch(&binomial.value, context)?;
    }
    Ok(later)
}

/// The binomial coefficient of `upper` over `lower`.
struct Binomial {
    upper: u64,
    lower: u64,
    value: Integer,
}

impl Binomial {
    /// The coefficient of `upper`, which is above the one of `self` unless that
    /// is 0 over 0, over the next lower number: from the value of `self` or from
    /// scratch, whichever takes fewer steps.
    fn next(self, upper: u64, context: &mut Context) -> Result<Self> {
        let lower = self.lower + 1;
        let value = if upper < lower {
            Integer::from(0_u64)
        } else {
            let across = upper - lower;
            let direct = if lower < across { lower } else { across };
            // From 0 no quotient leads back to a positive number.
            if self.upper > self.lower && upper - self.upper < direct {
                self.stepped(upper, context)?
            } else {
                chosen(upper, direct, context)?
            }
        };
        Ok(Self {
            upper,
            lower,
            value,
        })
    }

    /// The coefficient of `upper` over the next lower number, one step for that
    /// number and one for each number up to `upper`. Every quotient is exact.
    fn stepped(self, upper: u64, context: &mut Context) -> Result<Integer> {
        let lower = self.lower + 1;
        let mut value = scaled(&self.value, self.upper - self.lower, lower, context)?;
        let mut reached = self.upper;
        while reached < upper {
            reached += 1;
            value = scaled(&value, reached, reached - lower, context)?;
        }
        Ok(value)
    }
}

/// The binomial coefficient of `upper` over `lower`, in `lower` steps.
fn chosen(upper: u64, lower: u64, context: &mut Context) -> Result<Integer> {
    let mut value = Integer::from(1_u64);
    let mut step = 0;
    while step < lower {
        step += 1;
        value = scaled(&value, upper - lower + step, step, context)?;
    }
    Ok(value)
}

/// `value` times `factor` divided by `divisor`, which divides the product.
fn scaled(value: &Integer, factor: u64, divisor: u64, context: &mut Context) -> Result<Integer> {
    let product = value.mul_scratch(&Integer::from(factor), context)?;
    let (quotient, _) = product.div_rem_scratch(&Integer::from(divisor), context)?;
    Ok(quotient)
}
