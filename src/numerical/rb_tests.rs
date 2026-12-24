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
    let budget = check_budget(label, &op);
    check_cancellation(label, &op, &budget, 1..=budget.charges);
}

/// The budget that an operation needs, as [`check_budget`] measures it.
struct Budget {
    /// The number of charge points, `K`.
    charges: u64,
    /// The exact work, nodes and storage bytes.
    limits: Limits,
}

/// Parts (a) and (b) of [`check_rb`], with (d) for their runs.
fn check_budget(label: &str, op: &impl Fn(&mut Context) -> Result<()>) -> Budget {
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

    Budget {
        charges,
        limits: exact_limits,
    }
}

/// Parts (c) and (d) of [`check_rb`]: cancels once at each charge point of
/// `steps`.
fn check_cancellation(
    label: &str,
    op: &impl Fn(&mut Context) -> Result<()>,
    budget: &Budget,
    steps: impl Iterator<Item = u64>,
) {
    let charges = budget.charges;
    for step in steps {
        let probe = CountingProbe::after(step - 1);
        let mut ctx = observed_ctx(budget.limits, &probe);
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

/// Splits the cancellation of `ComplexBall::power` at every charge point,
/// which takes far longer than the other tests here, into tests that can run
/// at once: `$part` is the index of a test among them.
macro_rules! power_tests {
    ($($name:ident = $part:literal,)*) => {
        /// The index of every part.
        const POWER_PARTS: &[usize] = &[$($part),*];

        $(
        #[test]
        fn $name() {
            check_power($part);
        }
        )*
    };
}

power_tests! {
    rb_08_complex_ball_power_1 = 0,
    rb_08_complex_ball_power_2 = 1,
    rb_08_complex_ball_power_3 = 2,
    rb_08_complex_ball_power_4 = 3,
}

/// The charge points of `1..=charges` at which `part` cancels. The parts take
/// turns, since a run that is cancelled later takes longer.
fn power_steps(part: usize, charges: u64) -> impl Iterator<Item = u64> {
    (1..=charges).skip(part).step_by(POWER_PARTS.len())
}

/// [`check_rb`] on `ComplexBall::power`, cancelling at the charge points of
/// `part`.
fn check_power(part: usize) {
    let base = complex_ball((q(2, 1), q(2, 1)), (q(1, 1), q(1, 1)), 32);
    let exp = complex_ball((q(1, 2), q(1, 2)), (q(1, 3), q(1, 3)), 32);
    let label = "ComplexBall::power([2]+[1]i, [1/2]+[1/3]i, 32, 64)";
    let op = |ctx: &mut Context| -> Result<()> {
        assert!(base.power(&exp, 32, 64, ctx)?.is_value());
        Ok(())
    };
    let budget = check_budget(label, &op);
    // Together the parts cancel exactly once at each charge point `1..=K`.
    let steps = |&part: &usize| power_steps(part, budget.charges);
    let mut every = Vec::from_iter(POWER_PARTS.iter().flat_map(steps));
    every.sort_unstable();
    assert_eq!(every, Vec::from_iter(1..=budget.charges), "{label}");
    check_cancellation(label, &op, &budget, power_steps(part, budget.charges));
}

/// The work of two kernels, not taken from a run: it is computed from the
/// charging formulas of the contract. The order of the calls and the two
/// quantities that the formulas do not define, `shifted_bits` and `guess`,
/// are read from the source.
#[test]
fn kernel_work_equals_the_charging_formulas() {
    let c = &mut ample_ctx();
    assert!(RealBall::pi(32, 64, c).unwrap().is_value());
    assert_eq!(c.work_used(), 21_369);

    let x = real_ball(q(1, 2), q(1, 2), 32);
    let c = &mut ample_ctx();
    assert!(x.enclose_exp(32, 64, c).unwrap().is_value());
    assert_eq!(c.work_used(), 34_389);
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

impl Series<RealBall, Rational, Context> for ReservingSeries {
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

// ---------------------------------------------------------------------------
// Evaluation framework and precision-driver RB suite (6 inputs + 256 seeded
// random property tests covering ResourceLimit, fake Clock deadline, and
// rollback/state invariants).

#[derive(Clone, Debug)]
struct SteppingClock {
    current: Arc<AtomicU64>,
    step: u64,
}

impl SteppingClock {
    fn new(start: u64, step: u64) -> Self {
        Self {
            current: Arc::new(AtomicU64::new(start)),
            step,
        }
    }
}

impl Clock for SteppingClock {
    fn now(&mut self) -> u64 {
        self.current.fetch_add(self.step, AtomicOrdering::SeqCst)
    }

    fn fork(&self) -> Box<dyn Clock> {
        Box::new(self.clone())
    }
}

/// Evaluates `x^3 + 2*x^2 - 5*x + 1` generically over any [`EvalTarget`].
fn eval_cubic<T: EvalTarget>(
    target: &T,
    x: &T::Element,
    context: &mut Context,
) -> Result<T::Element> {
    let x3 = target.power_u64(x, 3, context)?;
    let x2 = target.power_u64(x, 2, context)?;
    let two = target.from_integer(&Integer::from(2_i64), context)?;
    let five = target.from_integer(&Integer::from(5_i64), context)?;
    let one = target.one(context)?;
    let two_x2 = target.multiply(&two, &x2, context)?;
    let five_x = target.multiply(&five, x, context)?;
    let s1 = target.add(&x3, &two_x2, context)?;
    let s2 = target.subtract(&s1, &five_x, context)?;
    target.add(&s2, &one, context)
}

// RB input 1: exact ring via blanket EvalTarget implementation.
#[test]
fn rb_framework_01_exact_ring_eval_target() {
    let x = q(3, 5);
    let expected = {
        let mut c = ample_ctx();
        eval_cubic(&crate::coefficient::Rationals, &x, &mut c).unwrap()
    };
    check_rb("EvalTarget::<Rationals> cubic at 3/5", |ctx| {
        let got = eval_cubic(&crate::coefficient::Rationals, &x, ctx)?;
        assert_eq!(got, expected);
        let cost = crate::coefficient::Rationals.measure(&got);
        bound(cost, ctx)?;
        Ok(())
    });
}

// RB input 2: converged ball via single-round `approximate`.
#[test]
fn rb_framework_02_converged_ball_approximate() {
    let precision = Precision::new(32, Rounding::NearestEven, &mut ample_ctx())
        .unwrap()
        .with_guard_bits(16, 64, &mut ample_ctx())
        .unwrap();
    let half = q(1, 2);
    check_rb("approximate(RealBall::enclose_exp, 1/2, 32 bits)", |ctx| {
        let res = approximate(
            &precision,
            NumericMethod::ExpSeries,
            |bits, c| {
                let arg = RealBall::from_rational(&half, bits, c)?;
                arg.enclose_exp(bits, precision.max_iterations(), c)
            },
            ctx,
        )?;
        assert_eq!(res.status(), NumericStatus::Converged);
        assert_eq!(res.attempts(), 1);
        Ok(())
    });
}

// RB input 3: multi-round escalation with per-round cancellation AND 1..=K
// per-charge-point cancellation returning `Cancelled`.
#[test]
fn rb_framework_03_multi_round_escalation_per_round_and_every_charge_cancel() {
    let precision = Precision::new(32, Rounding::NearestEven, &mut ample_ctx())
        .unwrap()
        .with_guard_bits(0, 64, &mut ample_ctx())
        .unwrap();
    let one = q(1, 1);
    let wide_hi = q(2, 1);

    // Operation that escalates across 3 rounds (32 -> 48 -> 64 bits) before
    // converging at working_bits >= 64.
    let run_multi_round = |ctx: &mut Context| -> Result<NumericResult<RealBall>> {
        approximate(
            &precision,
            NumericMethod::Evaluation,
            |bits, c| {
                if bits < 64 {
                    // Wide ball -> assessment returns InsufficientPrecision -> Retry.
                    Ok(Settled::Value(RealBall::from_bounds(
                        &one, &wide_hi, bits, c,
                    )?))
                } else {
                    // Exact point -> assessment returns Converged -> Done.
                    Ok(Settled::Value(RealBall::from_rational(&one, bits, c)?))
                }
            },
            ctx,
        )
    };

    // Full RB check: exact work/nodes/bytes, -1 on each, and 1..=K cancel.
    check_rb("approximate multi-round escalation (3 rounds)", |ctx| {
        let res = run_multi_round(ctx)?;
        assert_eq!(res.status(), NumericStatus::Converged);
        assert_eq!(res.attempts(), 3);
        assert_eq!(res.working_bits(), 64);
        Ok(())
    });

    // Explicit per-round cancellation: inject cancellation at the start of
    // round 1, round 2, and round 3, verifying each returns Cancelled and
    // preserves retained().
    for cancel_round in 1..=3_usize {
        let flag = CancelFlag::new();
        let mut ctx = Context::new(Limits::new().with_max_work(5_000_000), flag.clone());
        let held = ctx.reserve(CALLER_RESERVED).unwrap();
        let mut round_seen = 0_usize;
        let err = approximate(
            &precision,
            NumericMethod::Evaluation,
            |bits, c| {
                round_seen += 1;
                if round_seen == cancel_round {
                    flag.cancel();
                }
                // Next charge inside the round (or next round entry) must observe cancel.
                c.charge(1)?;
                if bits < 64 {
                    Ok(Settled::Value(RealBall::from_bounds(
                        &one, &wide_hi, bits, c,
                    )?))
                } else {
                    Ok(Settled::Value(RealBall::from_rational(&one, bits, c)?))
                }
            },
            &mut ctx,
        )
        .unwrap_err();
        assert_eq!(
            err.kind(),
            ErrorKind::Cancelled,
            "per-round cancel on round {cancel_round}"
        );
        assert_eq!(round_seen, cancel_round);
        assert_eq!(ctx.retained(), CALLER_RESERVED);
        ctx.release(held);
    }
}

// RB input 4: Undecided and InsufficientPrecision outcomes via `approximate`.
#[test]
fn rb_framework_04_undecided_and_insufficient_precision() {
    let precision = Precision::new(32, Rounding::NearestEven, &mut ample_ctx())
        .unwrap()
        .with_guard_bits(0, 16, &mut ample_ctx())
        .unwrap();
    let wide = real_ball(q(0, 1), q(1, 1), 32);
    let straddling = real_ball(q(-1, 1), q(1, 1), 32);

    check_rb("approximate -> InsufficientPrecision (2 rounds)", |ctx| {
        let res = approximate(
            &precision,
            NumericMethod::ExpSeries,
            |bits, c| wide.enclose_exp(bits, precision.max_iterations(), c),
            ctx,
        )?;
        assert_eq!(res.status(), NumericStatus::InsufficientPrecision);
        assert_eq!(res.attempts(), 2);
        assert_eq!(res.into_settled().state(), Some(MathState::NotConverged));
        Ok(())
    });

    check_rb(
        "approximate -> Undecided / IndeterminateDomain (2 rounds)",
        |ctx| {
            let res = approximate(
                &precision,
                NumericMethod::LogSeries,
                |bits, c| straddling.enclose_log(bits, precision.max_iterations(), c),
                ctx,
            )?;
            assert_eq!(res.status(), NumericStatus::IndeterminateDomain);
            assert_eq!(res.attempts(), 2);
            assert_eq!(res.into_settled().state(), Some(MathState::Undecided));
            Ok(())
        },
    );
}

// RB input 5: IterationLimit stops without escalating precision.
#[test]
fn rb_framework_05_iteration_limit() {
    let precision = Precision::new(32, Rounding::NearestEven, &mut ample_ctx())
        .unwrap()
        .with_guard_bits(16, 256, &mut ample_ctx())
        .unwrap()
        .with_max_iterations(1, &mut ample_ctx())
        .unwrap();
    let one = real_ball(q(1, 1), q(1, 1), 48);

    check_rb("approximate -> IterationLimit (no escalation)", |ctx| {
        let res = approximate(
            &precision,
            NumericMethod::ExpSeries,
            |bits, c| one.enclose_exp(bits, precision.max_iterations(), c),
            ctx,
        )?;
        assert_eq!(res.status(), NumericStatus::IterationLimit);
        assert_eq!(res.attempts(), 1);
        assert_eq!(res.working_bits(), 48);
        assert_eq!(res.into_settled().state(), Some(MathState::IterationLimit));
        Ok(())
    });
}

// RB input 6: deep framework evaluation and multi-round escalation on a 2 MiB stack thread.
#[test]
fn rb_framework_06_two_mib_stack_thread() {
    let handle = std::thread::Builder::new()
        .name("numerical-framework-2mib".into())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let mut c = Context::new(
                Limits::new()
                    .with_max_work(50_000_000)
                    .with_max_nodes(32_768)
                    .with_max_storage_bytes(2_097_152),
                CancelFlag::new(),
            );
            let precision = Precision::new(64, Rounding::NearestEven, &mut c)
                .unwrap()
                .with_guard_bits(0, 64, &mut c)
                .unwrap();

            // Chained EvalTarget evaluations on RealBallTarget and ComplexBallTarget.
            let rt = RealBallTarget::new(64, &mut c).unwrap();
            let mut acc = rt.from_rational(&q(1, 1), &mut c).unwrap();
            let step = rt.from_rational(&q(1, 1024), &mut c).unwrap();
            for _ in 0..256 {
                acc = rt.add(&acc, &step, &mut c).unwrap();
            }
            assert!(acc.contains(&q(5, 4), &mut c).unwrap());

            let ct = ComplexBallTarget::new(64, &mut c).unwrap();
            let mut cacc = ct.from_rational(&q(1, 2), &mut c).unwrap();
            let cstep = ct.from_rational(&q(1, 512), &mut c).unwrap();
            for _ in 0..128 {
                cacc = ct.add(&cacc, &cstep, &mut c).unwrap();
            }
            assert!(cacc.real().contains(&q(3, 4), &mut c).unwrap());

            // Multi-round approximate escalation on the same 2 MiB thread.
            let half = q(1, 2);
            let res = approximate(
                &precision,
                NumericMethod::TrigSeries,
                |bits, ctx| {
                    let arg = RealBall::from_rational(&half, bits, ctx)?;
                    arg.enclose_sin(bits, precision.max_iterations(), ctx)
                },
                &mut c,
            )
            .unwrap();
            assert_eq!(res.status(), NumericStatus::Converged);
        })
        .expect("spawn 2 MiB stack thread");
    handle.join().expect("2 MiB stack thread panicked");
}

// 256 fixed-seed randomized property tests covering ResourceLimit, fake Clock
// deadline, cancellation precedence, and rollback/state invariants.
#[test]
fn rb_framework_256_seeded_random_resource_deadline_and_rollback() {
    let mut rng = SplitMix::new(0x4b41_4c59_5830_3304);
    let mut deadline_hits = 0_usize;
    let mut limit_hits = 0_usize;
    let mut cancel_hits = 0_usize;
    let mut converged_hits = 0_usize;
    let mut state_hits = 0_usize;

    let work_table = [1_u64, 5, 25, 200, 5_000, 200_000, 2_000_000];
    let nodes_table = [2_u64, 8, 32, 256, 8_192];
    let bytes_table = [32_u64, 128, 1_024, 16_384, 262_144];
    let bits_cap_table = [16_u64, 64, 256, 4_096];

    for case in 0..256_usize {
        let req_bits = [8_u32, 16, 24, 32][(rng.next() as usize) % 4];
        let init_guard = [0_u32, 8, 16][(rng.next() as usize) % 3];
        let max_guard = init_guard + [0_u32, 16, 32][(rng.next() as usize) % 3];
        let max_iter = [0_usize, 1, 2, 16, 64][(rng.next() as usize) % 5];

        let mut setup = ample_ctx();
        let precision = Precision::new(req_bits, Rounding::NearestEven, &mut setup)
            .unwrap()
            .with_guard_bits(init_guard, max_guard, &mut setup)
            .unwrap()
            .with_max_iterations(max_iter, &mut setup)
            .unwrap();

        let limits = Limits::new()
            .with_max_work(work_table[(rng.next() as usize) % work_table.len()])
            .with_max_nodes(nodes_table[(rng.next() as usize) % nodes_table.len()])
            .with_max_storage_bytes(bytes_table[(rng.next() as usize) % bytes_table.len()])
            .with_max_integer_bits(bits_cap_table[(rng.next() as usize) % bits_cap_table.len()])
            .with_max_exponent(16);

        // Configure fake Clock deadline and/or CountingProbe cancellation deterministically.
        let mode = case % 6;
        let clock = SteppingClock::new(10, 5);
        let probe = if mode == 4 {
            CountingProbe::after(rng.next() % 8)
        } else {
            CountingProbe::never()
        };
        let mut ctx = Context::with_observers(limits, Box::new(clock), Box::new(probe));
        if mode == 2 || mode == 3 {
            // Short deadline triggered by SteppingClock during charges.
            ctx = ctx.with_deadline(15 + (rng.next() % 25));
        } else if mode == 5 {
            // Already-expired deadline.
            ctx = ctx.with_deadline(0);
        }

        let held = ctx.reserve(CALLER_RESERVED).ok();
        let expected_retained = if held.is_some() {
            CALLER_RESERVED
        } else {
            Storage::ZERO
        };

        let a = rng.small_real_ball();
        let b = rng.small_real_ball();
        let za = ComplexBall::new(&a, &b, &mut ample_ctx()).unwrap();
        let x_rat = rng.small_rational();

        let outcome: Result<Option<NumericStatus>> = match case % 8 {
            0 => {
                // Exact ring EvalTarget.
                eval_cubic(&crate::coefficient::Rationals, &x_rat, &mut ctx).map(|_| None)
            }
            1 => {
                // RealBallTarget EvalTarget.
                RealBallTarget::new(req_bits, &mut ctx)
                    .and_then(|t| eval_cubic(&t, &a, &mut ctx))
                    .map(|_| None)
            }
            2 => {
                // ComplexBallTarget EvalTarget.
                ComplexBallTarget::new(req_bits, &mut ctx)
                    .and_then(|t| eval_cubic(&t, &za, &mut ctx))
                    .map(|_| None)
            }
            3 => approximate(
                &precision,
                NumericMethod::ExpSeries,
                |bits, c| a.enclose_exp(bits, precision.max_iterations(), c),
                &mut ctx,
            )
            .map(|r| Some(r.status())),
            4 => approximate(
                &precision,
                NumericMethod::LogSeries,
                |bits, c| a.enclose_log(bits, precision.max_iterations(), c),
                &mut ctx,
            )
            .map(|r| Some(r.status())),
            5 => approximate(
                &precision,
                NumericMethod::TrigSeries,
                |bits, c| a.enclose_sin(bits, precision.max_iterations(), c),
                &mut ctx,
            )
            .map(|r| Some(r.status())),
            6 => approximate(
                &precision,
                NumericMethod::ComplexExp,
                |bits, c| za.enclose_exp(bits, precision.max_iterations(), c),
                &mut ctx,
            )
            .map(|r| Some(r.status())),
            _ => {
                // Deliberate IterationLimit stop check: must never escalate beyond 1 attempt.
                let mut calls = 0_usize;
                let res = approximate::<RealBall, _>(
                    &precision,
                    NumericMethod::Evaluation,
                    |_bits, c| {
                        calls += 1;
                        let _tmp = c.reserve(Storage::new(1, 8))?;
                        c.charge(1)?;
                        Ok(Settled::State(MathState::IterationLimit))
                    },
                    &mut ctx,
                );
                assert!(
                    calls <= 1,
                    "case {case}: IterationLimit escalated to {calls} attempts"
                );
                res.map(|r| Some(r.status()))
            }
        };

        assert_no_parameter_limit(&outcome, case);
        match &outcome {
            Ok(Some(NumericStatus::Converged)) => converged_hits += 1,
            Ok(Some(_)) => state_hits += 1,
            Ok(None) => converged_hits += 1,
            Err(err) => match err.kind() {
                ErrorKind::DeadlineExceeded => deadline_hits += 1,
                ErrorKind::ResourceLimit => limit_hits += 1,
                ErrorKind::Cancelled => cancel_hits += 1,
                ErrorKind::Fault(FaultKind::OutsideDomain | FaultKind::DivisionByZero) => {}
                other => panic!("case {case}: unexpected error kind {other:?}: {err}"),
            },
        }
        assert_eq!(
            ctx.retained(),
            expected_retained,
            "case {case} leaked retained storage"
        );
        if let Some(token) = held {
            ctx.release(token);
        }
        assert_eq!(ctx.retained(), Storage::ZERO);
    }

    assert!(deadline_hits > 0, "expected fake-clock deadline triggers");
    assert!(limit_hits > 0, "expected resource-limit triggers");
    assert!(cancel_hits > 0, "expected cancellation triggers");
    assert!(converged_hits > 0, "expected converged outcomes");
    assert!(state_hits > 0, "expected non-converged mathematical states");
}
