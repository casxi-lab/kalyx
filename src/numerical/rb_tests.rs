//! Resource-boundary, per-charge-point cancellation, rollback, seeded random
//! stress, and stop-rollback tests for the numerical kernel.

use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};

use super::summer::{Series, sum_series};
use super::*;
use crate::context::{CancelFlag, CancelProbe, Clock, Reserved};
use crate::error::{Run, settle};
use crate::number::Integer;
use crate::{ErrorKind, LimitId, Limits};

/// Caller reservation held before every RB run to verify `retained()` is
/// preserved across failures, cancellations, and stops.
const CALLER_RESERVED: Storage = Storage::new(1, 8);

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
    fn after(cancel_after: u64) -> Self {
        Self {
            polls: Arc::new(AtomicU64::new(0)),
            cancel_after,
        }
    }

    fn never() -> Self {
        Self::after(u64::MAX)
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

fn ample_ctx() -> Context {
    Context::new(Limits::new().with_max_work(50_000_000), CancelFlag::new())
}

fn observed_ctx(limits: Limits, probe: &CountingProbe) -> Context {
    Context::with_observers(limits, Box::new(FixedClock(1_000)), Box::new(probe.clone()))
}

fn q(n: i64, d: i64) -> Rational {
    Rational::new(Integer::from(n), Integer::from(d), &mut ample_ctx()).unwrap()
}

fn real_ball(lo: Rational, hi: Rational, bits: u32) -> RealBall {
    RealBall::from_bounds(&lo, &hi, bits, &mut ample_ctx()).unwrap()
}

fn complex_ball(re: (Rational, Rational), im: (Rational, Rational), bits: u32) -> ComplexBall {
    let c = &mut ample_ctx();
    let r = RealBall::from_bounds(&re.0, &re.1, bits, c).unwrap();
    let i = RealBall::from_bounds(&im.0, &im.1, bits, c).unwrap();
    ComplexBall::new(&r, &i, c).unwrap()
}

fn assert_structured_field(
    error: &Error,
    expected: LimitField,
    expected_scope: Option<LimitScope>,
) {
    assert_eq!(error.kind(), ErrorKind::ResourceLimit, "{error}");
    let exceeded = error.exceeded().expect("resource limit carries exceeded");
    assert!(
        !matches!(exceeded.id(), LimitId::Parameter(_)),
        "unexpected parameter limit: {exceeded:?}"
    );
    assert_eq!(exceeded.id(), &LimitId::Field(expected), "{exceeded:?}");
    assert_eq!(exceeded.scope(), expected_scope, "{exceeded:?}");
}

/// Runs the full RB verification suite on one representative input:
/// (a) exact work and storage budget succeeds;
/// (b) budget minus 1 on work, nodes, and storage bytes each returns
///     `ResourceLimit` with the matching structured `LimitField` (never
///     `LimitId::Parameter`);
/// (c) cancelling at every charge point `1..=K` returns `Cancelled`;
/// (d) `context.retained()` is unchanged after every failure and cancellation.
fn check_rb(label: &str, op: impl Fn(&mut Context) -> Result<()>) {
    // 1. Measure work W and total charge points K under ample limits.
    let probe = CountingProbe::never();
    let mut measure = observed_ctx(Limits::new().with_max_work(50_000_000), &probe);
    let held = measure.reserve(CALLER_RESERVED).unwrap();
    op(&mut measure).unwrap_or_else(|e| panic!("{label} baseline failed: {e}"));
    let work = measure.work_used();
    let charges = probe.polls();
    assert_eq!(
        measure.retained(),
        CALLER_RESERVED,
        "{label} baseline retained"
    );
    measure.release(held);
    assert!(work > 0, "{label} charged zero work");
    assert!(charges > 0, "{label} had zero charge points");

    // 2. Find exact minimum max_nodes (including CALLER_RESERVED.nodes) by probing.
    let mut min_nodes = CALLER_RESERVED.nodes;
    loop {
        let mut ctx = Context::new(
            Limits::new()
                .with_max_work(work)
                .with_max_nodes(min_nodes)
                .with_max_storage_bytes(u64::MAX),
            CancelFlag::new(),
        );
        let held = ctx.reserve(CALLER_RESERVED).unwrap();
        match op(&mut ctx) {
            Ok(()) => {
                assert_eq!(
                    ctx.retained(),
                    CALLER_RESERVED,
                    "{label} nodes probe retained"
                );
                ctx.release(held);
                break;
            }
            Err(err) => {
                assert_structured_field(&err, LimitField::Nodes, Some(LimitScope::Value));
                assert_eq!(
                    ctx.retained(),
                    CALLER_RESERVED,
                    "{label} nodes fail retained"
                );
                let needed = err.exceeded().unwrap().amount().value();
                assert!(
                    needed > min_nodes,
                    "{label}: needed {needed} <= {min_nodes}"
                );
                ctx.release(held);
                min_nodes = needed;
            }
        }
    }

    // 3. Find exact minimum max_storage_bytes (including CALLER_RESERVED.bytes) by probing.
    let mut min_bytes = CALLER_RESERVED.bytes;
    loop {
        let mut ctx = Context::new(
            Limits::new()
                .with_max_work(work)
                .with_max_nodes(min_nodes)
                .with_max_storage_bytes(min_bytes),
            CancelFlag::new(),
        );
        let held = ctx.reserve(CALLER_RESERVED).unwrap();
        match op(&mut ctx) {
            Ok(()) => {
                assert_eq!(
                    ctx.retained(),
                    CALLER_RESERVED,
                    "{label} bytes probe retained"
                );
                ctx.release(held);
                break;
            }
            Err(err) => {
                assert_structured_field(&err, LimitField::StorageBytes, Some(LimitScope::Value));
                assert_eq!(
                    ctx.retained(),
                    CALLER_RESERVED,
                    "{label} bytes fail retained"
                );
                let needed = err.exceeded().unwrap().amount().value();
                assert!(
                    needed > min_bytes,
                    "{label}: needed {needed} <= {min_bytes}"
                );
                ctx.release(held);
                min_bytes = needed;
            }
        }
    }

    let exact_limits = Limits::new()
        .with_max_work(work)
        .with_max_nodes(min_nodes)
        .with_max_storage_bytes(min_bytes);

    // (a) Exact work and storage budget succeeds.
    {
        let mut ctx = Context::new(exact_limits, CancelFlag::new());
        let held = ctx.reserve(CALLER_RESERVED).unwrap();
        op(&mut ctx).unwrap_or_else(|e| panic!("{label} exact budget failed: {e}"));
        assert_eq!(ctx.work_used(), work, "{label} exact work");
        assert_eq!(ctx.retained(), CALLER_RESERVED, "{label} exact retained");
        ctx.release(held);
    }

    // (b) Budget minus 1 on work fails with LimitField::Work and preserves retained().
    {
        let mut ctx = Context::new(exact_limits.with_max_work(work - 1), CancelFlag::new());
        let held = ctx.reserve(CALLER_RESERVED).unwrap();
        let err = op(&mut ctx).unwrap_err();
        assert_structured_field(&err, LimitField::Work, None);
        assert_eq!(ctx.retained(), CALLER_RESERVED, "{label} work-1 retained");
        ctx.release(held);
    }

    // (b) Budget minus 1 on max_nodes fails with LimitField::Nodes (when operation checks storage).
    if min_nodes > CALLER_RESERVED.nodes {
        let mut ctx = Context::new(
            exact_limits.with_max_nodes(min_nodes - 1),
            CancelFlag::new(),
        );
        let held = ctx.reserve(CALLER_RESERVED).unwrap();
        let err = op(&mut ctx).unwrap_err();
        assert_structured_field(&err, LimitField::Nodes, Some(LimitScope::Value));
        assert_eq!(ctx.retained(), CALLER_RESERVED, "{label} nodes-1 retained");
        ctx.release(held);
    }

    // (b) Budget minus 1 on max_storage_bytes fails with LimitField::StorageBytes.
    if min_bytes > CALLER_RESERVED.bytes {
        let mut ctx = Context::new(
            exact_limits.with_max_storage_bytes(min_bytes - 1),
            CancelFlag::new(),
        );
        let held = ctx.reserve(CALLER_RESERVED).unwrap();
        let err = op(&mut ctx).unwrap_err();
        assert_structured_field(&err, LimitField::StorageBytes, Some(LimitScope::Value));
        assert_eq!(ctx.retained(), CALLER_RESERVED, "{label} bytes-1 retained");
        ctx.release(held);
    }

    // (c) & (d) Cancel at every single charge step 1..=K.
    for step in 1..=charges {
        let probe = CountingProbe::after(step - 1);
        let mut ctx = observed_ctx(exact_limits, &probe);
        let held = ctx.reserve(CALLER_RESERVED).unwrap();
        let err = op(&mut ctx).unwrap_err();
        assert_eq!(
            err.kind(),
            ErrorKind::Cancelled,
            "{label} cancel at step {step}/{charges}: {err}"
        );
        assert_eq!(
            ctx.retained(),
            CALLER_RESERVED,
            "{label} retained after cancel at step {step}/{charges}"
        );
        ctx.release(held);
    }
}

#[test]
fn rb_01_round_rational_355_over_113() {
    let value = q(355, 113);
    check_rb("round_rational(355/113, 32, NearestEven)", |ctx| {
        let rounded = round_rational(&value, 32, Rounding::NearestEven, ctx)?;
        rounded.storage_cost(ctx)?;
        Ok(())
    });
}

#[test]
fn rb_02_real_ball_divide() {
    let a = real_ball(q(1, 1), q(2, 1), 32);
    let b = real_ball(q(3, 1), q(4, 1), 32);
    check_rb("RealBall::divide([1,2], [3,4], 32)", |ctx| {
        assert!(a.divide(&b, 32, ctx)?.is_value());
        Ok(())
    });
}

#[test]
fn rb_03_complex_ball_reciprocal() {
    let z = complex_ball((q(1, 1), q(2, 1)), (q(1, 1), q(2, 1)), 32);
    check_rb("ComplexBall::reciprocal([1,2]+[1,2]i, 32)", |ctx| {
        assert!(z.reciprocal(32, ctx)?.is_value());
        Ok(())
    });
}

#[test]
fn rb_04_real_ball_pi() {
    check_rb("RealBall::pi(32, 64)", |ctx| {
        assert!(RealBall::pi(32, 64, ctx)?.is_value());
        Ok(())
    });
}

#[test]
fn rb_05_real_ball_enclose_exp() {
    let x = real_ball(q(1, 2), q(1, 2), 32);
    check_rb("RealBall::enclose_exp([1/2], 32, 64)", |ctx| {
        assert!(x.enclose_exp(32, 64, ctx)?.is_value());
        Ok(())
    });
}

#[test]
fn rb_06_real_ball_enclose_log() {
    let x = real_ball(q(3, 2), q(3, 2), 32);
    check_rb("RealBall::enclose_log([3/2], 32, 64)", |ctx| {
        assert!(x.enclose_log(32, 64, ctx)?.is_value());
        Ok(())
    });
}

#[test]
fn rb_07_real_ball_enclose_sin() {
    let x = real_ball(q(1, 1), q(1, 1), 32);
    check_rb("RealBall::enclose_sin([1], 32, 64)", |ctx| {
        assert!(x.enclose_sin(32, 64, ctx)?.is_value());
        Ok(())
    });
}

#[test]
fn rb_08_complex_ball_power() {
    let base = complex_ball((q(2, 1), q(2, 1)), (q(1, 1), q(1, 1)), 32);
    let exp = complex_ball((q(1, 2), q(1, 2)), (q(1, 3), q(1, 3)), 32);
    check_rb(
        "ComplexBall::power([2]+[1]i, [1/2]+[1/3]i, 32, 64)",
        |ctx| {
            assert!(base.power(&exp, 32, 64, ctx)?.is_value());
            Ok(())
        },
    );
}

/// Deterministic SplitMix64 generator for the 500-case fuzz/stress test.
struct SplitMix(u64);

impl SplitMix {
    fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn range(&mut self, lo: i64, hi: i64) -> i64 {
        let span = (hi - lo) as u64 + 1;
        lo + (self.next() % span) as i64
    }

    fn small_rational(&mut self) -> Rational {
        let n = self.range(-48, 48);
        let d = self.range(1, 16);
        q(n, d)
    }

    fn small_real_ball(&mut self) -> RealBall {
        let a = self.small_rational();
        let b = self.small_rational();
        let c = &mut ample_ctx();
        let (lo, hi) = match compare(&a, &b, c).unwrap() {
            Ordering::Greater => (b, a),
            Ordering::Less | Ordering::Equal => (a, b),
        };
        RealBall::from_bounds(&lo, &hi, 24, c).unwrap()
    }
}

fn assert_no_parameter_limit<T>(result: &Result<T>, case_id: usize) {
    if let Err(err) = result
        && let Some(exceeded) = err.exceeded()
    {
        assert!(
            !matches!(exceeded.id(), LimitId::Parameter(_)),
            "case {case_id}: unexpected parameter limit {exceeded:?}"
        );
    }
}

/// 500 fixed-seed deterministic random inputs exercising rounding, interval
/// arithmetic, and elementary kernels with zero panics, preserved `retained()`,
/// and zero `LimitId::Parameter` errors.
#[test]
fn rb_500_fixed_seed_random_inputs_never_panic() {
    let mut rng = SplitMix::new(0x4b41_4c59_5830_3303);
    let modes = [
        Rounding::NearestEven,
        Rounding::Down,
        Rounding::Up,
        Rounding::TowardZero,
        Rounding::AwayFromZero,
    ];
    let bits_table = [0_u32, 1, 8, 16, 24, 32];
    let work_table = [0_u64, 5, 50, 500, 50_000, 500_000];
    let max_iter_table = [0_usize, 1, 4, 16, 48];

    for case in 0..500_usize {
        let bits = bits_table[(rng.next() as usize) % bits_table.len()];
        let max_work = work_table[(rng.next() as usize) % work_table.len()];
        let max_iter = max_iter_table[(rng.next() as usize) % max_iter_table.len()];
        let max_bits = match rng.next() % 4 {
            0 => 16,
            1 => 64,
            _ => 4_096,
        };
        let limits = Limits::new()
            .with_max_work(max_work)
            .with_max_integer_bits(max_bits);
        let mut ctx = Context::new(limits, CancelFlag::new());
        let held = ctx.reserve(CALLER_RESERVED).unwrap();

        let a = rng.small_real_ball();
        let b = rng.small_real_ball();
        let za = ComplexBall::new(&a, &b, &mut ample_ctx()).unwrap();
        let zb = ComplexBall::new(&b, &a, &mut ample_ctx()).unwrap();
        let val = rng.small_rational();
        let mode = modes[(rng.next() as usize) % modes.len()];
        let exp_i64 = rng.range(-6, 6);
        let degree = (rng.next() % 5) as u32;

        let outcome: Result<()> = match case % 20 {
            0 => round_rational(&val, bits, mode, &mut ctx).map(|_| ()),
            1 => a.add(&b, bits, &mut ctx).map(|_| ()),
            2 => a.subtract(&b, bits, &mut ctx).map(|_| ()),
            3 => a.multiply(&b, bits, &mut ctx).map(|_| ()),
            4 => a.divide(&b, bits, &mut ctx).map(|_| ()),
            5 => a.pow(exp_i64, bits, &mut ctx).map(|_| ()),
            6 => a.root(degree, bits, &mut ctx).map(|_| ()),
            7 => RealBall::pi(bits, max_iter, &mut ctx).map(|_| ()),
            8 => a.enclose_exp(bits, max_iter, &mut ctx).map(|_| ()),
            9 => a.enclose_log(bits, max_iter, &mut ctx).map(|_| ()),
            10 => a.enclose_atan(bits, max_iter, &mut ctx).map(|_| ()),
            11 => a.enclose_asin(bits, max_iter, &mut ctx).map(|_| ()),
            12 => a.enclose_acos(bits, max_iter, &mut ctx).map(|_| ()),
            13 => a.enclose_sin(bits, max_iter, &mut ctx).map(|_| ()),
            14 => a.enclose_cos(bits, max_iter, &mut ctx).map(|_| ()),
            15 => a.enclose_tan(bits, max_iter, &mut ctx).map(|_| ()),
            16 => za.enclose_exp(bits, max_iter, &mut ctx).map(|_| ()),
            17 => za.enclose_log(bits, max_iter, &mut ctx).map(|_| ()),
            18 => za.enclose_sin(bits, max_iter, &mut ctx).map(|_| ()),
            _ => za.power(&zb, bits, max_iter, &mut ctx).map(|_| ()),
        };
        assert_no_parameter_limit(&outcome, case);
        assert_eq!(
            ctx.retained(),
            CALLER_RESERVED,
            "case {case} leaked retained"
        );
        ctx.release(held);
    }
}

/// A test series that reserves temporary storage during each step and never
/// meets its stop rule, exercising `Context::mark` / `Context::restore` when
/// exiting an iterative method via `settle` with `MathState::IterationLimit`.
struct ReservingSeries {
    step_cost: Storage,
    tokens: Vec<Reserved>,
}

impl Series for ReservingSeries {
    fn term(&mut self, _index: usize, bits: u32, context: &mut Context) -> Run<RealBall> {
        let token = context.reserve(self.step_cost)?;
        self.tokens.push(token);
        Ok(RealBall::from_rational(
            &Rational::from(1_i64),
            bits,
            context,
        )?)
    }

    fn tail(&self, _index: usize, _term: &RealBall, _context: &mut Context) -> Run<Rational> {
        Ok(Rational::from(1_i64))
    }

    fn accumulate(
        &self,
        _index: usize,
        sum: RealBall,
        _term: &RealBall,
        _bits: u32,
        _context: &mut Context,
    ) -> Run<RealBall> {
        Ok(sum)
    }

    fn advance(
        &mut self,
        _index: usize,
        _term: RealBall,
        _bits: u32,
        _context: &mut Context,
    ) -> Run<()> {
        Ok(())
    }
}

/// Exiting an iterative method with `Settled::State(MathState::IterationLimit)`
/// restores temporary reservations via `mark`/`restore` so a subsequent
/// `reserve` for the full remaining capacity succeeds.
#[test]
fn iteration_limit_stop_restores_reservations_for_subsequent_reserve() {
    let limits = Limits::new()
        .with_max_nodes(32)
        .with_max_storage_bytes(1_024)
        .with_max_work(100_000);
    let mut ctx = Context::new(limits, CancelFlag::new());
    let caller_held = ctx.reserve(Storage::new(4, 64)).unwrap();

    // 1. Direct elementary kernel exiting with IterationLimit preserves retained().
    let one = real_ball(q(1, 1), q(1, 1), 32);
    assert_eq!(
        one.enclose_sin(32, 1, &mut ctx).unwrap(),
        Settled::State(MathState::IterationLimit)
    );
    assert_eq!(ctx.retained(), Storage::new(4, 64));

    // 2. Iterative series that reserves temporaries and exits with IterationLimit
    //    via settle(sum_series(...)) restores all inner reservations.
    let initial = real_ball(q(0, 1), q(0, 1), 8);
    let mut series = ReservingSeries {
        step_cost: Storage::new(4, 128),
        tokens: Vec::new(),
    };
    let settled = settle(sum_series(&mut series, initial, 8, 3, &mut ctx)).unwrap();
    assert_eq!(settled.state(), Some(MathState::IterationLimit));
    assert_eq!(series.tokens.len(), 3);
    // Drop inner tokens without releasing; restore already reclaimed their cost.
    drop(series);

    assert_eq!(ctx.retained(), Storage::new(4, 64));
    // Subsequent reserve for the full remaining capacity (28 nodes, 960 bytes) succeeds.
    let full_remaining = ctx.reserve(Storage::new(28, 960)).unwrap();
    assert_eq!(ctx.retained(), Storage::new(32, 1_024));
    ctx.release(full_remaining);
    ctx.release(caller_held);
    assert_eq!(ctx.retained(), Storage::ZERO);
}
