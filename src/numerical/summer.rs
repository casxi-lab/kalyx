//! The series summer shared by the elementary kernels.
//!
//! A series implements [`Series`], whose hooks compute the candidate term of a
//! step, the tail bound from that candidate, the accumulation of the candidate
//! and the advance to the next step; [`sum_series`] runs the steps under the
//! stop rule [`small`] and returns the partial sum held before the step that
//! stopped, with its tail bound, or stops with `MathState::IterationLimit` and
//! `Cap::ElementarySeries` after `maximum` steps. If the summation stops or
//! fails, any open frames or temporary reservations made during the summation
//! are restored via `Context::mark` and `Context::restore`.
//!
//! The summation is generic over the enclosure `B`, the bound `R` and the
//! context `C`, which it reaches only through the traits [`Series`] and
//! [`SummationContext`]. The kernels run it with [`RealBall`], [`Rational`]
//! and [`Context`], whose [`stops`](SummationContext::stops) is [`small`].

use super::*;
use crate::context::Mark;
use crate::error::{Cap, Halt, Run};

#[cfg(test)]
mod tests;

/// The partial sum of a series that met its stop rule.
pub(super) struct PartialSum<B, R> {
    /// The enclosure of the partial sum held before the step that stopped.
    pub(super) sum: B,
    /// The bound on the remainder of the series after that partial sum.
    pub(super) tail: R,
}

/// What [`sum_series`] needs of its context: a mark to return to when the
/// summation stops or fails, and the stop rule for a tail bound of type `R`.
pub(super) trait SummationContext<R> {
    /// Marks the open frames and the temporary reservations.
    fn mark(&self) -> Mark;

    /// Returns to `mark`, closing the frames opened and giving back the
    /// reservations made since.
    fn restore(&mut self, mark: Mark);

    /// The stop rule: whether the tail bound `tail` is small enough at
    /// `bits` bits to end the series.
    fn stops(&mut self, tail: &R, bits: u32) -> Run<bool>;
}

/// `mark` and `restore` call the inherent methods of the same name, which
/// method calls prefer to those of the trait.
impl SummationContext<Rational> for Context {
    fn mark(&self) -> Mark {
        self.mark()
    }

    fn restore(&mut self, mark: Mark) {
        self.restore(mark);
    }

    fn stops(&mut self, tail: &Rational, bits: u32) -> Run<bool> {
        Ok(small(tail, bits, self)?)
    }
}

/// A series that [`sum_series`] can run. Step `index` calls `term`, then
/// `tail` with the candidate; unless the stop rule holds, it then calls
/// `accumulate` with the candidate and `advance`, which receives the
/// candidate.
pub(super) trait Series<B, R, C> {
    /// The candidate term of step `index`.
    fn term(&mut self, index: usize, bits: u32, context: &mut C) -> Run<B>;

    /// The bound on the remainder after the partial sum held before step
    /// `index`, computed from the candidate `term` of the step.
    fn tail(&self, index: usize, term: &B, context: &mut C) -> Run<R>;

    /// The partial sum `sum` with the candidate `term` of step `index` added.
    fn accumulate(&self, index: usize, sum: B, term: &B, bits: u32, context: &mut C) -> Run<B>;

    /// Prepares step `index + 1` after the candidate `term` of step `index`
    /// was added.
    fn advance(&mut self, index: usize, term: B, bits: u32, context: &mut C) -> Run<()>;
}

/// Runs the steps `0, 1, ...` of `series` from the partial sum `initial`, at
/// most `maximum` of them. Step `index` computes the candidate and its tail
/// bound and stops when [`small`] holds for the bound, returning the partial
/// sum held before the step; otherwise it adds the candidate and advances. A
/// series that has not stopped after `maximum` steps, and every series with
/// `maximum = 0`, ends with `Halt::Stop(MathState::IterationLimit,
/// Cap::ElementarySeries)` before any further hook runs, restoring any frames
/// or reservations opened since entry. The stop rule charges the context in
/// every step, unless the threshold `2^(-bits-4)` needs more than
/// `max_integer_bits` bits, which ends the summation with that resource error
/// before the stop rule charges; a hook that fails ends the summation with
/// its halt.
pub(super) fn sum_series<B, R, C: SummationContext<R>, S: Series<B, R, C>>(
    series: &mut S,
    initial: B,
    bits: u32,
    maximum: usize,
    context: &mut C,
) -> Run<PartialSum<B, R>> {
    let mark = context.mark();
    match sum_series_steps(series, initial, bits, maximum, context) {
        Ok(partial) => Ok(partial),
        Err(halt) => {
            context.restore(mark);
            Err(halt)
        }
    }
}

/// The single summation loop of [`sum_series`].
fn sum_series_steps<B, R, C: SummationContext<R>, S: Series<B, R, C>>(
    series: &mut S,
    initial: B,
    bits: u32,
    maximum: usize,
    context: &mut C,
) -> Run<PartialSum<B, R>> {
    let mut sum = initial;
    let mut index = 0;
    while index < maximum {
        let term = series.term(index, bits, context)?;
        let tail = series.tail(index, &term, context)?;
        if context.stops(&tail, bits)? {
            return Ok(PartialSum { sum, tail });
        }
        sum = series.accumulate(index, sum, &term, bits, context)?;
        series.advance(index, term, bits, context)?;
        index += 1;
    }
    Err(Halt::Stop(MathState::IterationLimit, Cap::ElementarySeries))
}

/// The stop rule of a series: whether the tail bound `q` is at most
/// `2^(-bits-4)`, compared exactly. The threshold is recomputed, and charged,
/// at every call; its size is checked against `max_integer_bits` before that
/// charge.
pub(super) fn small(q: &Rational, bits: u32, context: &mut Context) -> Result<bool> {
    let threshold = power_two(-(bits as i64) - 4, context)?;
    Ok(match compare(q, &threshold, context)? {
        Ordering::Greater => false,
        Ordering::Less | Ordering::Equal => true,
    })
}
