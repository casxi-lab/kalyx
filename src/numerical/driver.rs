//! Single crate-wide precision-escalation driver and `approximate` entry point.
//!
//! `escalate_precision` is the sole precision-escalation loop in `kalyx`. It
//! validates `Precision` once at entry, shares the caller's `&mut Context`
//! across every attempt, charges one work unit (polling cancellation and
//! deadline) per attempt, strictly increases guard bits from
//! `initial_guard_bits` up to `max_guard_bits` (`0 -> min(16, max)`,
//! `g -> min(2 * g, max)`) bounded by `Limits::max_integer_bits`, and
//! structurally refuses to escalate on [`AttemptOutcome::Stop`].

use crate::numerical::result::{assess_complex, assess_real};
use crate::numerical::{
    ComplexBall, NumericMethod, NumericResult, NumericStatus, Precision, RealBall,
    check_precision_bits,
};
use crate::{Context, Error, FaultKind, LimitField, MathState, Result, Settled};

mod sealed {
    use crate::numerical::{ComplexBall, RealBall};

    pub trait Sealed {}

    impl Sealed for RealBall {}
    impl Sealed for ComplexBall {}
}

/// Certified enclosure types supported by [`approximate`]: [`RealBall`] and
/// [`ComplexBall`].
///
/// The trait is sealed so external crates cannot implement it:
///
/// ```compile_fail,E0603
/// use kalyx::numerical::{CertifiedEnclosure, NumericMethod, NumericResult, Precision};
/// use kalyx::{Context, Result};
///
/// struct CustomBall;
///
/// impl kalyx::numerical::driver::sealed::Sealed for CustomBall {}
/// impl CertifiedEnclosure for CustomBall {
///     fn assess(
///         self,
///         _: &Precision,
///         _: NumericMethod,
///         _: u32,
///         _: usize,
///         _: &mut Context,
///     ) -> Result<NumericResult<Self>> {
///         unreachable!()
///     }
/// }
/// ```
pub trait CertifiedEnclosure: sealed::Sealed + Sized {
    /// Assesses `self` against the tolerances of `precision` at `working_bits`
    /// after `attempts` rounds, producing either [`NumericStatus::Converged`]
    /// or [`NumericStatus::InsufficientPrecision`].
    ///
    /// # Errors
    ///
    /// Fails at zero work on invalid metadata; propagates context failures.
    fn assess(
        self,
        precision: &Precision,
        method: NumericMethod,
        working_bits: u32,
        attempts: usize,
        context: &mut Context,
    ) -> Result<NumericResult<Self>>;
}

impl CertifiedEnclosure for RealBall {
    fn assess(
        self,
        precision: &Precision,
        method: NumericMethod,
        working_bits: u32,
        attempts: usize,
        context: &mut Context,
    ) -> Result<NumericResult<Self>> {
        assess_real(self, precision, method, working_bits, attempts, context)
    }
}

impl CertifiedEnclosure for ComplexBall {
    fn assess(
        self,
        precision: &Precision,
        method: NumericMethod,
        working_bits: u32,
        attempts: usize,
        context: &mut Context,
    ) -> Result<NumericResult<Self>> {
        assess_complex(self, precision, method, working_bits, attempts, context)
    }
}

/// Result of one working-precision attempt inside the single precision driver.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum AttemptOutcome<T> {
    /// Target precision or decision was reached; stop immediately.
    Done(T),
    /// A non-escalatable mathematical state (such as `IterationLimit` or
    /// `NotApplicable`) was reached; the driver MUST stop immediately and
    /// NEVER escalate guard bits.
    Stop {
        state: MathState,
        fallback: Option<T>,
    },
    /// Evaluation assessment gave `InsufficientPrecision`, or domain/sign
    /// decision settled to `MathState::Undecided`; retry with the next
    /// strictly larger guard-bit level if budget permits, otherwise return
    /// this value as the best available outcome.
    Retry(T),
}

/// Output of [`escalate_precision`]: the final outcome together with the
/// working precision and attempt count reached.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct EscalationResult<T> {
    pub(crate) outcome: EscalationOutcome<T>,
    pub(crate) working_bits: u32,
    pub(crate) attempts: usize,
}

/// Final outcome variant returned by [`escalate_precision`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum EscalationOutcome<T> {
    Value(T),
    Stopped {
        state: MathState,
        fallback: Option<T>,
    },
}

/// Computes the next strictly larger guard-bit level in `0 -> min(16, max)`,
/// `g -> min(2 * g, max)` given `guard < max_guard`.
fn next_guard_bits(guard: u32, max_guard: u32) -> u32 {
    if guard == 0 {
        16_u32.min(max_guard)
    } else {
        guard.saturating_mul(2).min(max_guard)
    }
}

/// Checks that the bits of `precision` with its maximum guard bits are within
/// `max_integer_bits`, without charging work.
pub(crate) fn check_total_bits(precision: &Precision, context: &Context) -> Result<()> {
    let total = u64::from(precision.bits()) + u64::from(precision.max_guard_bits());
    context.check_width_at(
        LimitField::IntegerBits,
        u64::from(u32::MAX),
        Some(total),
        None,
    )
}

/// The sole precision-escalation loop in `kalyx`.
/// Validates `precision` once, charges 1 work unit per attempt on shared
/// `context` (polling cancellation/deadline), strictly increases guard bits
/// (`0 -> min(16, max)`, `g -> min(2*g, max)`) bounded by `max_integer_bits`,
/// and NEVER escalates on `AttemptOutcome::Stop`.
pub(crate) fn escalate_precision<T, F>(
    precision: &Precision,
    context: &mut Context,
    mut attempt: F,
) -> Result<EscalationResult<T>>
where
    F: FnMut(u32, usize, &mut Context) -> Result<AttemptOutcome<T>>,
{
    let requested_bits = precision.bits();
    let initial_guard = precision.initial_guard_bits();
    let max_guard = precision.max_guard_bits();
    check_precision_bits(requested_bits, context)?;
    if initial_guard > max_guard {
        return Err(Error::new(
            FaultKind::OutsideDomain,
            None,
            "initial guard precision exceeds the maximum",
        ));
    }
    check_total_bits(precision, context)?;
    precision.storage_cost(context)?;

    #[cfg(test)]
    driver_call_counter::record();

    let mark = context.mark();
    let mut guard = initial_guard;
    let mut attempts: usize = 0;

    loop {
        if let Err(err) = context.charge(1) {
            context.restore(mark);
            return Err(err);
        }
        attempts = attempts.saturating_add(1);
        let Some(working_bits) = requested_bits.checked_add(guard) else {
            context.restore(mark);
            return Err(Error::new(
                FaultKind::Internal,
                None,
                "working precision overflowed u32",
            ));
        };
        if let Err(err) = check_precision_bits(working_bits, context) {
            context.restore(mark);
            return Err(err);
        }
        match attempt(working_bits, attempts, context) {
            Ok(AttemptOutcome::Done(value)) => {
                return Ok(EscalationResult {
                    outcome: EscalationOutcome::Value(value),
                    working_bits,
                    attempts,
                });
            }
            Ok(AttemptOutcome::Stop { state, fallback }) => {
                context.restore(mark);
                return Ok(EscalationResult {
                    outcome: EscalationOutcome::Stopped { state, fallback },
                    working_bits,
                    attempts,
                });
            }
            Ok(AttemptOutcome::Retry(value)) => {
                context.restore(mark);
                if guard >= max_guard {
                    return Ok(EscalationResult {
                        outcome: EscalationOutcome::Value(value),
                        working_bits,
                        attempts,
                    });
                }
                let next_guard = next_guard_bits(guard, max_guard);
                debug_assert!(next_guard > guard);
                guard = next_guard;
            }
            Err(err) => {
                context.restore(mark);
                return Err(err);
            }
        }
    }
}

/// Maps a non-escalatable [`MathState`] stop from an evaluation attempt into
/// its corresponding [`NumericStatus`]. `MathState::NotConverged` is never
/// mapped here because [`NumericStatus::InsufficientPrecision`] may be
/// produced only by convergence assessment.
fn stop_state_to_status(state: MathState) -> Result<NumericStatus> {
    match state {
        MathState::IterationLimit => Ok(NumericStatus::IterationLimit),
        MathState::NotApplicable => Ok(NumericStatus::NoBracket),
        MathState::Undecided => Ok(NumericStatus::IndeterminateDomain),
        MathState::NotConverged | MathState::Unevaluated => Err(Error::new(
            FaultKind::Internal,
            None,
            "numerical attempt emitted an unexpected mathematical state",
        )),
    }
}

/// Runs a certified enclosure computation through the crate's single
/// precision-escalation driver [`escalate_precision`], assessing each
/// `Settled::Value` enclosure against `precision`, retrying on
/// [`NumericStatus::InsufficientPrecision`] or `MathState::Undecided`, and
/// stopping immediately without escalation on `MathState::IterationLimit` or
/// `MathState::NotApplicable`.
///
/// This function is the sole production caller of `escalate_precision` in
/// release 0.3.
///
/// # Errors
///
/// Fails at zero work on invalid precision metadata; propagates domain faults,
/// resource limits, cancellation, and deadline expiry from `evaluate` or
/// `context`.
pub fn approximate<T, F>(
    precision: &Precision,
    method: NumericMethod,
    mut evaluate: F,
    context: &mut Context,
) -> Result<NumericResult<T>>
where
    T: CertifiedEnclosure,
    F: FnMut(u32, &mut Context) -> Result<Settled<T>>,
{
    let escalated =
        escalate_precision(
            precision,
            context,
            |working_bits, attempts, ctx| match evaluate(working_bits, ctx)? {
                Settled::Value(ball) => {
                    let assessed = ball.assess(precision, method, working_bits, attempts, ctx)?;
                    if assessed.is_converged() {
                        Ok(AttemptOutcome::Done(assessed))
                    } else {
                        Ok(AttemptOutcome::Retry(assessed))
                    }
                }
                Settled::State(MathState::Undecided) => {
                    let undecided = NumericResult::from_validated_state(
                        NumericStatus::IndeterminateDomain,
                        None,
                        method,
                        precision.bits(),
                        working_bits,
                        attempts,
                    )?;
                    Ok(AttemptOutcome::Retry(undecided))
                }
                Settled::State(state) => Ok(AttemptOutcome::Stop {
                    state,
                    fallback: None,
                }),
            },
        )?;
    match escalated.outcome {
        EscalationOutcome::Value(result) => Ok(result),
        EscalationOutcome::Stopped { state, fallback } => {
            if let Some(result) = fallback {
                return Ok(result);
            }
            let status = stop_state_to_status(state)?;
            NumericResult::from_validated_state(
                status,
                None,
                method,
                precision.bits(),
                escalated.working_bits,
                escalated.attempts,
            )
        }
    }
}

#[cfg(test)]
pub(crate) fn reset_driver_call_count() {
    driver_call_counter::reset();
}

#[cfg(test)]
pub(crate) fn driver_call_count() -> u64 {
    driver_call_counter::get()
}

#[cfg(test)]
mod driver_call_counter {
    use std::cell::Cell;

    thread_local! {
        static CALLS: Cell<u64> = const { Cell::new(0) };
    }

    pub(super) fn record() {
        CALLS.with(|calls| calls.set(calls.get().saturating_add(1)));
    }

    pub(super) fn reset() {
        CALLS.with(|calls| calls.set(0));
    }

    pub(super) fn get() -> u64 {
        CALLS.with(Cell::get)
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;
    use std::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};

    use super::*;
    use crate::context::{CancelFlag, CancelProbe, Clock, Storage};
    use crate::number::{Integer, Rational};
    use crate::numerical::Rounding;
    use crate::{ErrorKind, Guarantee, Limits};

    fn ctx() -> Context {
        Context::new(Limits::new().with_max_work(5_000_000), CancelFlag::new())
    }

    fn rat(n: i64, d: i64, context: &mut Context) -> Rational {
        Rational::new(Integer::from(n), Integer::from(d), context).unwrap()
    }

    #[derive(Clone, Copy, Debug)]
    struct FixedClock(u64);

    impl Clock for FixedClock {
        fn now(&mut self) -> u64 {
            self.0
        }

        fn fork(&self) -> Box<dyn Clock> {
            Box::new(*self)
        }
    }

    #[derive(Clone, Debug)]
    struct CountingProbe {
        polls: Arc<AtomicU64>,
        cancel_after: u64,
    }

    impl CountingProbe {
        fn never() -> Self {
            Self {
                polls: Arc::new(AtomicU64::new(0)),
                cancel_after: u64::MAX,
            }
        }

        fn polls(&self) -> u64 {
            self.polls.load(AtomicOrdering::SeqCst)
        }
    }

    impl CancelProbe for CountingProbe {
        fn is_cancelled(&mut self) -> bool {
            let poll = self.polls.fetch_add(1, AtomicOrdering::SeqCst) + 1;
            poll > self.cancel_after
        }

        fn fork(&self) -> Box<dyn CancelProbe> {
            Box::new(self.clone())
        }
    }

    // Invariant 1 (including the `insufficient-precision-as-error` mutant):
    // `InsufficientPrecision` is produced ONLY by assessment and is ALWAYS
    // returned as `Ok(NumericResult)` settling to `MathState::NotConverged`,
    // never as `Err(...)`.
    #[test]
    fn insufficient_precision_is_produced_only_by_assessment_and_never_as_error() {
        let mut c = ctx();
        let precision = Precision::new(32, Rounding::NearestEven, &mut c)
            .unwrap()
            .with_guard_bits(0, 32, &mut c)
            .unwrap();
        let wide =
            RealBall::from_bounds(&Rational::from(0_i64), &Rational::from(1_i64), 64, &mut c)
                .unwrap();

        // Direct assessment returns Ok(InsufficientPrecision), never Err.
        let assessed = assess_real(
            wide.clone(),
            &precision,
            NumericMethod::ExpSeries,
            64,
            1,
            &mut c,
        )
        .expect("insufficient precision must be Ok, never Err");
        assert_eq!(assessed.status(), NumericStatus::InsufficientPrecision);
        assert_eq!(assessed.guarantee(), Guarantee::Certified);
        assert_eq!(assessed.enclosure(), Some(&wide));
        assert_eq!(
            assessed.into_settled().state(),
            Some(MathState::NotConverged)
        );

        // Exhausting guard bits inside `approximate` still returns Ok(InsufficientPrecision).
        let res = approximate(
            &precision,
            NumericMethod::ExpSeries,
            |bits, ctx| wide.enclose_exp(bits, precision.max_iterations(), ctx),
            &mut c,
        )
        .expect("exhausted precision escalation must return Ok(InsufficientPrecision), never Err");
        assert_eq!(res.status(), NumericStatus::InsufficientPrecision);
        assert_eq!(res.guarantee(), Guarantee::Certified);
        assert_eq!(res.method(), NumericMethod::ExpSeries);
        assert_eq!(res.requested_bits(), 32);
        assert_eq!(res.working_bits(), 64);
        assert_eq!(res.attempts(), 3); // guards 0, 16, 32
        assert!(res.enclosure().is_some());
        assert_eq!(res.into_settled().state(), Some(MathState::NotConverged));

        // An evaluation callback cannot fabricate InsufficientPrecision by
        // returning MathState::NotConverged outside assessment.
        let forged = approximate::<RealBall, _>(
            &precision,
            NumericMethod::Evaluation,
            |_bits, _ctx| Ok(Settled::State(MathState::NotConverged)),
            &mut c,
        )
        .unwrap_err();
        assert_eq!(forged.kind(), ErrorKind::Fault(FaultKind::Internal));
    }

    // Invariant 2: `IterationLimit` NEVER escalates precision.
    #[test]
    fn iteration_limit_never_escalates_precision() {
        let mut c = ctx();
        let precision = Precision::new(32, Rounding::NearestEven, &mut c)
            .unwrap()
            .with_guard_bits(16, 256, &mut c)
            .unwrap()
            .with_max_iterations(1, &mut c)
            .unwrap();
        let one = RealBall::from_rational(&Rational::from(1_i64), 48, &mut c).unwrap();

        // Real elementary kernel hitting IterationLimit on round 1 stops at attempt 1.
        let mut seen_bits = Vec::new();
        let res = approximate(
            &precision,
            NumericMethod::ExpSeries,
            |bits, ctx| {
                seen_bits.push(bits);
                one.enclose_exp(bits, precision.max_iterations(), ctx)
            },
            &mut c,
        )
        .unwrap();
        assert_eq!(seen_bits, vec![48]);
        assert_eq!(res.status(), NumericStatus::IterationLimit);
        assert_eq!(res.working_bits(), 48);
        assert_eq!(res.attempts(), 1);
        assert_eq!(res.into_settled().state(), Some(MathState::IterationLimit));

        // Hitting IterationLimit on round 2 (after round 1 retried) stops immediately at round 2.
        let mut round2_bits = Vec::new();
        let wide =
            RealBall::from_bounds(&Rational::from(0_i64), &Rational::from(1_i64), 48, &mut c)
                .unwrap();
        let res2 = approximate(
            &precision,
            NumericMethod::Evaluation,
            |bits, _ctx| {
                round2_bits.push(bits);
                if round2_bits.len() == 1 {
                    Ok(Settled::Value(wide.clone()))
                } else {
                    Ok(Settled::State(MathState::IterationLimit))
                }
            },
            &mut c,
        )
        .unwrap();
        assert_eq!(round2_bits, vec![48, 64]);
        assert_eq!(res2.status(), NumericStatus::IterationLimit);
        assert_eq!(res2.working_bits(), 64);
        assert_eq!(res2.attempts(), 2);

        // Direct driver Stop with fallback also stops immediately without escalating.
        let mut direct_calls = 0_usize;
        let direct = escalate_precision(&precision, &mut c, |_bits, _attempt, _ctx| {
            direct_calls += 1;
            Ok(AttemptOutcome::Stop {
                state: MathState::IterationLimit,
                fallback: Some(7_u32),
            })
        })
        .unwrap();
        assert_eq!(direct_calls, 1);
        assert_eq!(direct.attempts, 1);
        assert_eq!(direct.working_bits, 48);
        assert_eq!(
            direct.outcome,
            EscalationOutcome::Stopped {
                state: MathState::IterationLimit,
                fallback: Some(7_u32),
            }
        );
    }

    // Invariant 3: All escalation attempts share one single `Context`.
    #[test]
    fn all_escalation_attempts_share_one_single_context() {
        let probe = CountingProbe::never();
        let mut c = Context::with_observers(
            Limits::new().with_max_work(5_000_000),
            Box::new(FixedClock(100)),
            Box::new(probe.clone()),
        );
        let precision = Precision::new(32, Rounding::NearestEven, &mut c)
            .unwrap()
            .with_guard_bits(0, 64, &mut c)
            .unwrap();
        let caller_reserved = Storage::new(2, 16);
        let held = c.reserve(caller_reserved).unwrap();

        let work_before = c.work_used();
        let polls_before = probe.polls();
        let mut observed_work = Vec::new();
        let mut observed_polls = Vec::new();
        let mut observed_retained = Vec::new();

        let escalated = escalate_precision(&precision, &mut c, |bits, attempt, ctx| {
            // Each attempt charges a distinctive work amount on the shared context.
            ctx.charge(10 * attempt as u64)?;
            observed_work.push(ctx.work_used());
            observed_polls.push(probe.polls());
            observed_retained.push(ctx.retained());
            Ok(AttemptOutcome::Retry(bits))
        })
        .unwrap();

        assert_eq!(escalated.attempts, 4); // guards 0, 16, 32, 64
        assert_eq!(escalated.working_bits, 96);
        assert_eq!(escalated.outcome, EscalationOutcome::Value(96));
        // Work and observer polls strictly increase across all 4 attempts on the single Context.
        assert!(observed_work[0] > work_before);
        for pair in observed_work.windows(2) {
            assert!(pair[1] > pair[0], "shared work did not advance: {pair:?}");
        }
        assert!(observed_polls[0] > polls_before);
        for pair in observed_polls.windows(2) {
            assert!(pair[1] > pair[0], "shared probe polls did not advance");
        }
        for retained in observed_retained {
            assert_eq!(retained, caller_reserved);
        }
        assert_eq!(c.retained(), caller_reserved);
        c.release(held);
    }

    // Negative test for the `negative-tolerance-accepted` framework mutant.
    #[test]
    fn negative_tolerance_accepted_mutant_is_rejected_at_zero_work() {
        let mut setup = ctx();
        let precision = Precision::new(32, Rounding::NearestEven, &mut setup).unwrap();
        let neg = rat(-1, 100, &mut setup);
        let pos = rat(1, 100, &mut setup);
        let zero = Rational::from(0_i64);

        for (abs_tol, rel_tol) in [
            (&neg, &pos),
            (&pos, &neg),
            (&neg, &neg),
            (&zero, &zero),
            (&neg, &zero),
            (&zero, &neg),
        ] {
            let mut c0 = ctx();
            let err = precision
                .with_tolerances(abs_tol, rel_tol, &mut c0)
                .unwrap_err();
            assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
            assert_eq!(
                c0.work_used(),
                0,
                "invalid tolerance must fail at zero work"
            );
        }
    }

    // Negative test for the `guard-sequence-not-increasing` framework mutant.
    #[test]
    fn guard_sequence_is_strictly_increasing_and_terminates_at_max_guard() {
        let mut c = ctx();
        let base = Precision::new(32, Rounding::NearestEven, &mut c).unwrap();

        let schedules: [(u32, u32, &[u32]); 8] = [
            (0, 0, &[32]),
            (0, 10, &[32, 42]),
            (0, 16, &[32, 48]),
            (0, 64, &[32, 48, 64, 96]),
            (0, 256, &[32, 48, 64, 96, 160, 288]),
            (16, 256, &[48, 64, 96, 160, 288]),
            (1, 17, &[33, 34, 36, 40, 48, 49]),
            (5, 19, &[37, 42, 51]),
        ];

        for (initial, maximum, expected) in schedules {
            let p = base.with_guard_bits(initial, maximum, &mut c).unwrap();
            let mut seen = Vec::new();
            let result = escalate_precision(&p, &mut c, |bits, attempt, _ctx| {
                assert_eq!(attempt, seen.len() + 1);
                seen.push(bits);
                Ok(AttemptOutcome::Retry(bits))
            })
            .unwrap();
            assert_eq!(seen.as_slice(), expected, "schedule ({initial}, {maximum})");
            for pair in seen.windows(2) {
                assert!(
                    pair[1] > pair[0],
                    "guard sequence not strictly increasing: {seen:?}"
                );
            }
            assert_eq!(result.attempts, expected.len());
            assert_eq!(result.working_bits, *expected.last().unwrap());
        }

        // Initial guard exceeding maximum guard fails at zero work.
        let mut c0 = ctx();
        let err = base.with_guard_bits(32, 16, &mut c0).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
        assert_eq!(c0.work_used(), 0);
    }

    #[test]
    fn undecided_retries_and_resolves_at_higher_working_precision() {
        let mut c = ctx();
        let precision = Precision::new(32, Rounding::NearestEven, &mut c)
            .unwrap()
            .with_guard_bits(0, 64, &mut c)
            .unwrap();
        let mut seen = Vec::new();
        let res = approximate(
            &precision,
            NumericMethod::Evaluation,
            |bits, ctx| {
                seen.push(bits);
                if bits < 64 {
                    Ok(Settled::State(MathState::Undecided))
                } else {
                    Ok(Settled::Value(RealBall::from_rational(
                        &Rational::from(2_i64),
                        bits,
                        ctx,
                    )?))
                }
            },
            &mut c,
        )
        .unwrap();
        assert_eq!(seen, vec![32, 48, 64]);
        assert_eq!(res.status(), NumericStatus::Converged);
        assert_eq!(res.working_bits(), 64);
        assert_eq!(res.attempts(), 3);
        assert!(res.enclosure().is_some());
    }
}
