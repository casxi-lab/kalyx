//! Tests of [`sum_series`] with `Script`, a test-only series whose candidates,
//! tail bounds and failures each test chooses. Its hooks charge nothing to the
//! context of the summation, so the work of a summation is that of its stop
//! rule alone: `power_two` charges `bits + 5` units for the threshold
//! `2^(-bits-4)` and `compare` charges one, `bits + 6` units per step.

use std::cell::RefCell;

use super::*;
use crate::context::{CancelFlag, Reserved};
use crate::number::Integer;
use crate::{ErrorKind, Limits, Span};

/// A hook call that `Script` records, with the index of its step.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Call {
    Term(usize),
    Tail(usize),
    Accumulate(usize),
    Advance(usize),
}

/// A series whose candidate of step `i` is the point `2^-(i+1)` (or zero for
/// large step indices when only step counts are exercised), and whose tail
/// bound of step `i` is `tails(i)`. It records its hook calls and the
/// candidates that `advance` receives, can make one hook call fail with a
/// chosen halt, can cancel a flag in the term hook of one step, and can
/// reserve temporary storage in a hook.
struct Script {
    tails: Box<dyn Fn(usize) -> Rational>,
    failure: Option<(Call, Halt)>,
    cancel: Option<(usize, CancelFlag)>,
    reserve_on_term: Option<Storage>,
    held: Vec<Reserved>,
    calls: RefCell<Vec<Call>>,
    advanced: Vec<RealBall>,
    max_step_for_term: usize,
}

impl Script {
    fn new(tails: impl Fn(usize) -> Rational + 'static) -> Self {
        Self {
            tails: Box::new(tails),
            failure: None,
            cancel: None,
            reserve_on_term: None,
            held: Vec::new(),
            calls: RefCell::new(Vec::new()),
            advanced: Vec::new(),
            max_step_for_term: 64,
        }
    }

    /// The series `1/2 + 1/4 + ...` with the tail bound `2^-i` of step `i`,
    /// the remainder after the partial sum `1 - 2^-i` held before it.
    fn halving() -> Self {
        Self::new(power)
    }

    /// A series whose tail bound never meets the stop rule.
    fn endless() -> Self {
        Self::new(|_| integer(1))
    }

    fn failing(mut self, call: Call, halt: Halt) -> Self {
        self.failure = Some((call, halt));
        self
    }

    fn record(&self, call: Call) -> Run<()> {
        self.calls.borrow_mut().push(call);
        match &self.failure {
            Some((failing, halt)) if *failing == call => Err(halt.clone()),
            _ => Ok(()),
        }
    }

    fn calls(&self) -> Vec<Call> {
        self.calls.borrow().clone()
    }

    /// The number of recorded calls of the hook `kind`.
    fn count(&self, kind: fn(usize) -> Call) -> usize {
        self.calls()
            .iter()
            .filter(|call| {
                matches!(
                    (kind(0), **call),
                    (Call::Term(_), Call::Term(_))
                        | (Call::Tail(_), Call::Tail(_))
                        | (Call::Accumulate(_), Call::Accumulate(_))
                        | (Call::Advance(_), Call::Advance(_))
                )
            })
            .count()
    }
}

impl Series<RealBall, Rational, Context> for Script {
    fn term(&mut self, index: usize, _bits: u32, context: &mut Context) -> Run<RealBall> {
        self.record(Call::Term(index))?;
        if let Some(cost) = self.reserve_on_term {
            let token = context.reserve(cost)?;
            self.held.push(token);
        }
        if let Some((step, flag)) = &self.cancel
            && *step == index
        {
            flag.cancel();
        }
        let value = if index < self.max_step_for_term {
            power(index + 1)
        } else {
            integer(0)
        };
        Ok(exact(&value))
    }

    fn tail(&self, index: usize, _term: &RealBall, _context: &mut Context) -> Run<Rational> {
        self.record(Call::Tail(index))?;
        Ok((self.tails)(index))
    }

    fn accumulate(
        &self,
        index: usize,
        sum: RealBall,
        term: &RealBall,
        _bits: u32,
        _context: &mut Context,
    ) -> Run<RealBall> {
        self.record(Call::Accumulate(index))?;
        Ok(sum.add(term, 64, &mut ample()).unwrap())
    }

    fn advance(
        &mut self,
        index: usize,
        term: RealBall,
        _bits: u32,
        _context: &mut Context,
    ) -> Run<()> {
        self.record(Call::Advance(index))?;
        self.advanced.push(term);
        Ok(())
    }
}

fn integer(n: i64) -> Rational {
    Rational::from(n)
}

/// `2^-n`.
fn power(n: usize) -> Rational {
    Rational::power_of_two_unchecked(false, n)
}

fn frac(n: i64, d: i64) -> Rational {
    Rational::new(Integer::from(n), Integer::from(d), &mut ample()).unwrap()
}

/// A context with ample limits, for values built outside the summation.
fn ample() -> Context {
    Context::new(Limits::new().with_max_work(1_000_000), CancelFlag::new())
}

/// The point `value`, exact at 64 bits for the dyadic values of these tests.
fn exact(value: &Rational) -> RealBall {
    RealBall::from_rational(value, 64, &mut ample()).unwrap()
}

/// The partial sum and tail bound of a summation from 0, or its halt.
fn summed(
    series: &mut Script,
    bits: u32,
    maximum: usize,
    context: &mut Context,
) -> Run<(RealBall, Rational)> {
    sum_series(series, exact(&integer(0)), bits, maximum, context)
        .map(|partial| (partial.sum, partial.tail))
}

fn assert_capped(result: &Run<(RealBall, Rational)>, label: impl fmt::Display) {
    match result {
        Err(Halt::Stop(MathState::IterationLimit, Cap::ElementarySeries)) => {}
        other => panic!("{label}: expected elementary-series iteration-limit stop, got {other:?}"),
    }
}

/// The steps a summation ran, read from the term calls of its script.
fn steps(series: &Script) -> usize {
    series.count(Call::Term)
}

/// The error of a halt that must be an error.
fn error(halt: Halt) -> Error {
    match halt {
        Halt::Error(error) => error,
        Halt::Stop(state, cap) => panic!("expected an error, got stop ({state:?}, {cap:?})"),
    }
}

#[test]
fn halving_series_stops_at_step_four() {
    let expected_sum = exact(&frac(15, 16));
    let expected_tail = power(4);
    for (maximum, should_stop) in [(10, true), (5, true), (4, false), (2, false)] {
        let mut series = Script::halving();
        let result = summed(&mut series, 0, maximum, &mut ample());
        if should_stop {
            let (sum, tail) = result.unwrap();
            assert_eq!(sum, expected_sum, "{maximum}");
            assert_eq!(tail, expected_tail, "{maximum}");
        } else {
            assert_capped(&result, maximum);
        }
        assert_eq!(steps(&series), maximum.min(5), "{maximum}");
    }
    let (sum, tail) = summed(&mut Script::halving(), 0, 10, &mut ample()).unwrap();
    let one = integer(1);
    let ctx = &mut ample();
    let upper_plus_tail = sum.upper().add(&tail, ctx).unwrap();
    assert_ne!(compare(sum.lower(), &one, ctx).unwrap(), Ordering::Greater);
    assert_ne!(
        compare(&one, &upper_plus_tail, ctx).unwrap(),
        Ordering::Greater
    );
}

#[test]
fn zero_bound_reaches_the_cap_without_a_charge() {
    let flag = CancelFlag::new();
    flag.cancel();
    for mut context in [ample(), Context::new(Limits::new(), flag)] {
        let mut series = Script::halving();
        assert_capped(&summed(&mut series, 0, 0, &mut context), "maximum=0");
        assert_eq!(series.calls(), []);
        assert_eq!(context.work_used(), 0);
    }
}

#[test]
fn first_small_tail_stops_and_returns_the_sum_before_it() {
    let tails = [integer(1), power(3), integer(1), power(5), power(6)];
    let mut series = Script::new(move |i| tails[i].clone());
    let (sum, tail) = summed(&mut series, 0, 10, &mut ample()).unwrap();
    assert_eq!(tail, power(5));
    assert_eq!(sum, exact(&frac(7, 8)));
    let mut expected = Vec::new();
    for i in 0..3 {
        expected.extend([
            Call::Term(i),
            Call::Tail(i),
            Call::Accumulate(i),
            Call::Advance(i),
        ]);
    }
    expected.extend([Call::Term(3), Call::Tail(3)]);
    assert_eq!(series.calls(), expected);
    let candidates: Vec<RealBall> = (1..=3).map(|i| exact(&power(i))).collect();
    assert_eq!(series.advanced, candidates);
}

#[test]
fn endless_series_runs_exactly_the_bound() {
    for maximum in 0..=8 {
        let mut series = Script::endless();
        assert_capped(&summed(&mut series, 8, maximum, &mut ample()), maximum);
        for kind in [Call::Term, Call::Tail, Call::Accumulate, Call::Advance] {
            assert_eq!(series.count(kind), maximum, "{maximum}");
        }
    }
}

#[test]
fn threshold_is_compared_exactly() {
    for bits in [0u32, 1, 2, 8, 53, 200] {
        let threshold = power(bits as usize + 4);
        let excess = power(bits as usize + 100);
        let ctx = &mut ample();
        let above = threshold.add(&excess, ctx).unwrap();
        let below = threshold.subtract(&excess, ctx).unwrap();
        for (tail, stops) in [(threshold, true), (above, false), (below, true)] {
            let mut series = Script::new(move |_| tail.clone());
            let result = summed(&mut series, bits, 1, &mut ample());
            assert_eq!(result.is_ok(), stops, "{bits}");
            if !stops {
                assert_capped(&result, bits);
            }
        }
    }
}

#[test]
fn hook_halts_end_the_summation_unchanged() {
    let span = Span::new(2, 5);
    let failure = Error::new(FaultKind::OutsideDomain, span, "hook failure");
    for (failing, calls) in [
        (Call::Term(2), 9),
        (Call::Tail(2), 10),
        (Call::Accumulate(2), 11),
        (Call::Advance(2), 12),
    ] {
        let mut series = Script::halving().failing(failing, Halt::Error(failure.clone()));
        let err = error(summed(&mut series, 8, 10, &mut ample()).unwrap_err());
        assert_eq!(
            (err.kind(), err.span()),
            (ErrorKind::Fault(FaultKind::OutsideDomain), span),
            "{failing:?}"
        );
        assert_eq!(series.calls().len(), calls, "{failing:?}");
        assert_eq!(series.calls().last(), Some(&failing));

        let mut series = Script::halving().failing(
            failing,
            Halt::Stop(MathState::NotConverged, Cap::ElementarySeries),
        );
        match summed(&mut series, 8, 10, &mut ample()) {
            Err(Halt::Stop(MathState::NotConverged, Cap::ElementarySeries)) => {}
            other => panic!("{failing:?}: expected NotConverged stop, got {other:?}"),
        }
        assert_eq!(series.calls().len(), calls, "{failing:?}");
        assert_eq!(series.calls().last(), Some(&failing));
    }
}

#[test]
fn failing_stop_rule_ends_the_summation() {
    let context = &mut Context::new(Limits::new().with_max_integer_bits(12), CancelFlag::new());
    let mut series = Script::halving();
    let failure = error(summed(&mut series, 8, 10, context).unwrap_err());
    assert_eq!(failure.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        failure.exceeded().unwrap().id(),
        &crate::LimitId::Field(LimitField::IntegerBits)
    );
    assert_eq!(series.calls(), [Call::Term(0), Call::Tail(0)]);
    assert_eq!(context.work_used(), 0);
}

#[test]
fn every_step_charges_through_its_stop_rule() {
    for bits in [0u32, 1, 8, 53] {
        let per_step = u64::from(bits) + 6;
        for maximum in 0..=6 {
            let context = &mut ample();
            assert_capped(
                &summed(&mut Script::endless(), bits, maximum, context),
                maximum,
            );
            assert_eq!(context.work_used(), per_step * maximum as u64);
            assert!(context.work_used() >= maximum as u64);
        }
        let context = &mut ample();
        let mut series = Script::new(move |i| power(i + bits as usize));
        summed(&mut series, bits, 10, context).unwrap();
        assert_eq!(steps(&series), 5);
        assert_eq!(context.work_used(), per_step * 5);
    }
}

#[test]
fn exhausted_budget_ends_the_summation_in_its_step() {
    let bits = 8;
    let per_step = u64::from(bits) + 6;
    for k in 0..5u64 {
        for budget in [per_step * k, per_step * (k + 1) - 1] {
            let context = &mut Context::new(Limits::new().with_max_work(budget), CancelFlag::new());
            let mut series = Script::endless();
            let failure = error(summed(&mut series, bits, 10, context).unwrap_err());
            assert_eq!(failure.kind(), ErrorKind::ResourceLimit);
            assert_eq!(
                failure.exceeded().unwrap().id(),
                &crate::LimitId::Field(LimitField::Work)
            );
            assert_eq!(steps(&series) as u64, k + 1, "{budget}");
            assert_eq!(series.calls().last(), Some(&Call::Tail(k as usize)));
            assert!(per_step * k <= context.work_used() && context.work_used() <= budget);
        }
    }
}

#[test]
fn cancellation_is_seen_in_the_step_it_happens() {
    let bits = 8;
    let flag = CancelFlag::new();
    let context = &mut Context::new(Limits::new(), flag.clone());
    let mut series = Script::endless();
    series.cancel = Some((2, flag));
    let failure = error(summed(&mut series, bits, 10, context).unwrap_err());
    assert_eq!(failure.kind(), ErrorKind::Cancelled);
    assert_eq!(series.calls().last(), Some(&Call::Tail(2)));
    assert_eq!(context.work_used(), 2 * (u64::from(bits) + 6));

    let flag = CancelFlag::new();
    flag.cancel();
    let context = &mut Context::new(Limits::new(), flag);
    let mut series = Script::halving();
    let failure = error(summed(&mut series, bits, 1, context).unwrap_err());
    assert_eq!(failure.kind(), ErrorKind::Cancelled);
    assert_eq!(series.calls(), [Call::Term(0), Call::Tail(0)]);
    assert_eq!(context.work_used(), 0);
}

#[test]
fn maximum_of_5000_runs_verbatim_without_clamping_to_4096() {
    let context = &mut Context::new(Limits::new().with_max_work(100_000), CancelFlag::new());
    let mut series = Script::new(|i| if i >= 4_500 { power(8) } else { integer(1) });
    series.max_step_for_term = 0;
    let (_, tail) = summed(&mut series, 0, 5_000, context).unwrap();
    assert_eq!(tail, power(8));
    assert_eq!(steps(&series), 4_501);

    let context = &mut Context::new(Limits::new().with_max_work(100_000), CancelFlag::new());
    let mut endless = Script::endless();
    endless.max_step_for_term = 0;
    assert_capped(&summed(&mut endless, 0, 5_000, context), 5_000);
    assert_eq!(steps(&endless), 5_000);
}

#[test]
fn stop_restores_reserved_temporaries_so_subsequent_reserve_succeeds() {
    let limits = Limits::new().with_max_nodes(10).with_max_storage_bytes(100);
    let context = &mut Context::new(limits, CancelFlag::new());
    let caller_held = context.reserve(Storage::new(2, 20)).unwrap();

    let mut series = Script::endless();
    series.reserve_on_term = Some(Storage::new(2, 15));
    let result = summed(&mut series, 0, 3, context);
    assert_capped(&result, "stop with reservations");
    // Drop the tokens issued after the restored mark without releasing them.
    drop(series);

    assert_eq!(context.retained(), Storage::new(2, 20));
    let next = context.reserve(Storage::new(8, 80)).unwrap();
    assert_eq!(context.retained(), Storage::new(10, 100));
    context.release(next);
    context.release(caller_held);
    assert_eq!(context.retained(), Storage::ZERO);
}
