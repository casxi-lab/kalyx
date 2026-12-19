//! Request boundaries of the two explicit rational-ball conversions.

use std::fmt::Debug;

use super::{Binary64, interval::Binary64Interval};
use crate::context::CancelFlag;
use crate::number::{Integer, Rational};
use crate::numerical::RealBall;
use crate::test_support::binary64::{CountingProbe, FixedClock};
use crate::{Context, ErrorKind, Limits, Result};

fn context() -> Context {
    Context::new(Limits::new().with_max_work(u64::MAX), CancelFlag::new())
}

fn interval(lower: u64, upper: u64) -> Binary64Interval {
    Binary64Interval::new(Binary64::from_bits(lower), Binary64::from_bits(upper)).unwrap()
}

fn ball() -> RealBall {
    let mut ctx = context();
    let lo = Rational::new(Integer::from(1_i64), Integer::from(3_i64), &mut ctx).unwrap();
    let hi = Rational::new(Integer::from(7_i64), Integer::from(5_i64), &mut ctx).unwrap();
    RealBall::from_bounds(&lo, &hi, 128, &mut ctx).unwrap()
}

fn from_ball(value: &RealBall, context: &mut Context) -> Result<(u64, u64)> {
    let result = Binary64Interval::from_real_ball(value, context)?;
    Ok((result.lower().to_bits(), result.upper().to_bits()))
}

fn thresholds<T: Debug + PartialEq>(run: impl Fn(&mut Context) -> Result<T>) {
    // Earlier phases of a request have already consumed this allowance.
    const PREFIX: u64 = 17;
    let mut measured = context();
    measured.charge(PREFIX).unwrap();
    let expected = run(&mut measured).unwrap();
    let needed = measured.work_used();
    assert!(needed > PREFIX + 1);
    for budget in [PREFIX, PREFIX + 1, (needed + PREFIX) / 2, needed - 1] {
        let mut limited = Context::new(Limits::new().with_max_work(budget), CancelFlag::new());
        limited.charge(PREFIX).unwrap();
        assert_eq!(
            run(&mut limited).unwrap_err().kind(),
            ErrorKind::ResourceLimit
        );
        assert!(limited.work_used() <= budget);
    }
    for budget in [needed, needed + 1] {
        let mut enough = Context::new(Limits::new().with_max_work(budget), CancelFlag::new());
        enough.charge(PREFIX).unwrap();
        assert_eq!(run(&mut enough).unwrap(), expected);
        assert_eq!(enough.work_used(), needed);
    }
}

#[test]
fn real_ball_conversions_share_the_request_budget_and_exact_threshold() {
    let value = ball();
    thresholds(|context| from_ball(&value, context));
    // Subnormal endpoints exercise their large exact rational denominators.
    let value = interval(1, 3);
    thresholds(|context| value.to_real_ball(64, context));
}

#[test]
fn real_ball_conversions_recheck_receiving_precision_and_storage_limits() {
    let value = ball();
    for limits in [
        Limits::new().with_max_integer_bits(127),
        Limits::new().with_max_nodes(2),
        Limits::new().with_max_storage_bytes(0),
    ] {
        let mut receiving = Context::new(limits, CancelFlag::new());
        assert_eq!(
            from_ball(&value, &mut receiving).unwrap_err().kind(),
            ErrorKind::ResourceLimit
        );
    }
    let value = interval(1, 3);
    for limits in [
        Limits::new().with_max_integer_bits(1074),
        Limits::new().with_max_nodes(2),
        Limits::new().with_max_storage_bytes(0),
    ] {
        let mut receiving = Context::new(limits, CancelFlag::new());
        assert_eq!(
            value.to_real_ball(64, &mut receiving).unwrap_err().kind(),
            ErrorKind::ResourceLimit
        );
    }
}

#[test]
fn real_ball_conversions_propagate_cancellation_and_deadlines() {
    let value = ball();
    let bounded = interval(1, 3);
    for toward_binary in [false, true] {
        for expired in [false, true] {
            let mut stopped = if expired {
                Context::with_observers(
                    Limits::new(),
                    Box::new(FixedClock(100)),
                    Box::new(CancelFlag::new()),
                )
                .with_deadline(50)
            } else {
                let flag = CancelFlag::new();
                flag.cancel();
                Context::new(Limits::new(), flag)
            };
            let error = if toward_binary {
                from_ball(&value, &mut stopped).unwrap_err()
            } else {
                bounded.to_real_ball(64, &mut stopped).unwrap_err()
            };
            assert_eq!(
                error.kind(),
                if expired {
                    ErrorKind::DeadlineExceeded
                } else {
                    ErrorKind::Cancelled
                }
            );
            assert_eq!(stopped.work_used(), 0);
        }
    }
}

#[test]
fn real_ball_conversions_observe_cancellation_after_work_has_started() {
    let input = ball();
    let original = input.clone();
    let bounded = interval(1, 3);
    for toward_binary in [false, true] {
        let probe = CountingProbe::after(4);
        let mut running = Context::with_observers(
            Limits::new().with_max_work(u64::MAX),
            Box::new(FixedClock(1_000)),
            Box::new(probe.clone()),
        );
        // A fresh request has no setup work. By the fifth observation, both
        // conversions have charged work inside this single call.
        let outcome = if toward_binary {
            from_ball(&input, &mut running).map(|_| ())
        } else {
            bounded.to_real_ball(64, &mut running).map(|_| ())
        };
        assert!(
            probe.polls() >= 5,
            "conversion did not reach the selected observation"
        );
        assert_eq!(outcome.unwrap_err().kind(), ErrorKind::Cancelled);
        assert!(running.work_used() > 0);
        assert_eq!(input, original);
        assert_eq!(
            (bounded.lower().to_bits(), bounded.upper().to_bits()),
            (1, 3)
        );
    }
}
