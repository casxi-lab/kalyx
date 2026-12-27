# Numerical kernel and evaluation framework

This contract states the extractability module list, core rules, charging
formulas, evaluation framework, result-type and precision-driver interfaces,
offline reference fixtures, and deferred scope for the `kalyx::numerical`
component: the provable-subset numerical kernel (`src/numerical.rs`,
`src/numerical/interval.rs`, `src/numerical/summer.rs`, and
`src/numerical/elementary.rs`) and the tier A1 evaluation framework, result
types, and single precision-escalation driver (`src/numerical/framework.rs`,
`src/numerical/result.rs`, and `src/numerical/driver.rs`). The
[architecture](../../architecture.md#later-foundations) places the numerical
kernel in release 0.3 at tier A2 for inclusion and the evaluation framework at
tier A1. Only the series summer and the series kernels `exp`, `log`, `atan` and
`pi` are at tier A3 (implementation proved), under
[two formal targets](#refinement-of-the-series-summer-and-the-series-kernels).
The proofs about these kernels assume the behaviour of the 40 functions that the
extraction cuts; it is stated as
[hypotheses](#hypotheses-about-the-cut-functions) and is not proved. The
[context contract](../context/contract.md) states limits, storage accounting,
and charging, the [errors contract](../errors/contract.md) states `Settled`,
`MathState`, `Cap`, `Halt`, and `Run`, and the
[shared result types contract](../shared-results/contract.md) states
`Guarantee`.

**Status.** Public module (`pub mod numerical;`) covering exact dyadic rounding
(`Rounding`, `RoundedReal`, `round_rational`), precision configuration
(`Precision`), rational-endpoint real and complex enclosures (`RealBall`,
`ComplexBall`), the shared series summer (`Series`, `SummationContext`,
`PartialSum`, `sum_series`, `small`), elementary real and complex enclosure
kernels (`RealBall::{abs, root, pi, enclose_exp, enclose_log, enclose_atan,
enclose_asin, enclose_acos, enclose_sin, enclose_cos, enclose_tan}` and
`ComplexBall::{abs, argument, root, power, enclose_exp, enclose_log,
enclose_sin, enclose_cos, enclose_tan}`), the
evaluation target trait and elementary kernel dispatch (`EvalTarget`,
`RealBallTarget`, `ComplexBallTarget`, `RealKernel`, `ComplexKernel`,
`dispatch_real`, `dispatch_real_pi`, `dispatch_complex`,
`dispatch_complex_abs`, `dispatch_complex_argument`, `dispatch_complex_power`),
and numerical result types and convergence assessment (`NumericStatus`,
`NumericMethod`, `NumericResult`, `assess_real`, `assess_complex`), the single
crate-wide precision-escalation driver (`escalate_precision`, `AttemptOutcome`,
`EscalationResult`, `EscalationOutcome`) wired through its sole release 0.3
production caller (`approximate`, `CertifiedEnclosure`), and the 360 frozen
offline reference rows (`tests/fixtures/mpmath-elementary.tsv`,
`tests/fixtures/mpmath-registry-random.tsv`, and
`tests/fixtures/dlmf-elementary.tsv`), and the command-entry numerical operations (`precision`, `ball`, `round`, and
`approx`) together with byte-charged P0 display and pure-integer field-9
decimal approximation for `precision`, `real-ball`, `complex-ball`, and
`rounded-real`.

## Core rules

- **Validation order.** Illegal precision (`bits == 0`), precision exceeding
  `max_integer_bits`, out-of-domain tolerances or guard-bit ranges, nonpositive
  root degrees, degrees or exponents exceeding `max_exponent`, point-zero
  divisors, and strict domain violations (negative real root intervals,
  nonpositive real logarithm intervals, `asin`/`acos` intervals wholly outside
  `[-1, 1]`, and complex `argument(0)` / `enclose_log(0)`) are rejected at zero
  work (`context.work_used() == 0`) before computing `pi`, `2*pi`, or a complex
  modulus. Wide trigonometric intervals (width above `8`) return `[-1, 1]`
  before computing `2*pi`, and `ComplexBall::enclose_log` validates and
  evaluates the argument before the modulus. Negative tests:
  - `illegal_bits_and_domain_arguments_fail_at_zero_work`
    (`src/numerical/interval/tests.rs`)
  - `asin_invalid_bits_and_domain_fail_at_zero_work`
    (`src/numerical/elementary/tests.rs`)
  - `acos_invalid_bits_and_domain_fail_at_zero_work`
    (`src/numerical/elementary/tests.rs`)
  - `trig_invalid_bits_fail_at_zero_work_and_wide_interval_skips_pi`
    (`src/numerical/elementary/tests.rs`)
  - `complex_kernels_invalid_bits_and_domain_fail_at_zero_work`
    (`src/numerical/elementary/tests.rs`)
- **Undecided is a state.** `RealBall::{reciprocal, divide, pow, root,
  enclose_log, enclose_asin, enclose_acos, enclose_tan}` and
  `ComplexBall::{reciprocal, divide, pow, argument, enclose_log, root,
  enclose_tan, power}` settle undecided enclosures (non-point intervals
  containing zero, straddling a real root or logarithm boundary, straddling
  `[-1, 1]` for `asin`/`acos`, uncertified complex argument quadrants, or zero
  raised to an unresolved non-integer exponent) to
  `Settled::State(MathState::Undecided)` via `Result<Settled<_>>` or
  `Run<Settled<_>>` and `crate::error::settle`, never as an error. Point-zero
  divisors return `FaultKind::DivisionByZero`, and strictly out-of-domain
  enclosures return `FaultKind::OutsideDomain`. Tests:
  `real_ball_reciprocal_divide_and_pow_separate_point_zero_from_straddling_zero`,
  `complex_ball_operations_and_zero_divisor_states`, and
  `all_six_undecided_sites_settle_to_math_state_undecided`.
- **What an enclosure says.** The evaluation of
  [`approx`](#the-evaluation-of-approx) uses 21 enclosure operations: a rational
  as a ball, two real balls as the parts of a complex one, rounding, negation,
  sum, difference, product, integer power, `pi`, a real and a complex algebraic
  number, and the kernels of `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `exp`,
  `log`, `abs` and the roots, which are `sqrt` and `rootn`. Each does the
  following at every number of working bits, from 1 on, that is not below the
  requested bits. With more bits the balls are narrower and more is decided, but
  what few bits decide is right too:
  1. The ball that it returns contains the value of the operation at all points
     of the balls of its operands.
  2. It returns a ball only when the operation has a value at all these points.
  3. It fails with `FaultKind::OutsideDomain` or `FaultKind::DivisionByZero`
     only when the operation has a value at none of them.

  These sentences are not proved: the reasons for them come from reading the
  source. The specification covers the inclusion and the domains of a part of
  the operations, as the [table of the requirements](#formal-specification-and-requirement-coverage)
  lists, and has no statement for `sin`, `cos` and `tan` beyond a Taylor bound.
  About the code only this much is proved, under hypotheses, by
  [`KernelInclusion`](#refinement-of-the-series-summer-and-the-series-kernels):
  the first sentence for `pi` and the real `exp`, `log` and `atan`, and the
  second for this `log`, which returns a ball only for a ball of positive
  numbers.
  Test: `every_enclosure_of_the_evaluator_holds_the_value_at_few_bits`
  (`src/numerical/framework.rs`).
- **Iteration caps and rollback.** `Precision::new`,
  `Precision::with_max_iterations`, `sum_series`, and all elementary series
  kernels accept the caller's iteration bound verbatim without clamping to
  `4,096`, checking against `max_nodes`, or enforcing a hidden implementation
  cap. Reaching the iteration bound stops with
  `Halt::Stop(MathState::IterationLimit, Cap::ElementarySeries)`, which
  `settle` maps to `Settled::State(MathState::IterationLimit)`. On any stop or
  error, `sum_series` restores open frames and temporary reservations via
  `Context::mark` and `Context::restore`, which it calls through
  `SummationContext`. Iteration-bound and rollback tests:
  - `precision_accepts_5000_iterations_verbatim_and_bounds_working_bits`
    (`src/numerical/interval/tests.rs`)
  - `maximum_of_5000_runs_verbatim_without_clamping_to_4096`
    (`src/numerical/summer/tests.rs`)
  - `elementary_iteration_bound_5000_accepted_verbatim`
    (`src/numerical/elementary/tests.rs`)
  - `bound_above_max_nodes_is_accepted_verbatim`
    (`src/numerical/elementary/enclosures_tests.rs`)
  - `large_iteration_bound_is_accepted_verbatim_and_bounded_by_work`
    (`src/numerical/elementary/enclosures_tests.rs`)
  - `stop_restores_reserved_temporaries_so_subsequent_reserve_succeeds`
    (`src/numerical/summer/tests.rs`)
  - `iteration_limit_stop_restores_reservations_for_subsequent_reserve`
    (`src/numerical/rb_tests.rs`)
- **Argument reduction and internal faults.** `exp_point` rejects a magnitude
  above `max_integer_bits` with a resource error, halves the magnitude of
  another nonzero argument the least number of times that makes it at most
  $1/2$, at most 65 times, and squares the result as often. Where the kernels
  divide by an enclosure that is positive by construction (`divide_positive`,
  `reciprocal_positive`), an enclosure that contains zero without being the
  point zero is `FaultKind::Internal`; the point zero is `DivisionByZero`, as
  in every division. A magnitude above `max_integer_bits` that the resource
  check does not reject is `FaultKind::Internal` too. Neither internal fault is
  reachable unless another function of the kernel is wrong.
- **Structured limits.** Every resource limit in the numerical kernel reports a
  field of `LimitField` (`IntegerBits`, `Exponent`, `Nodes`, `StorageBytes`,
  `Work`) with zero `LimitId::Parameter` checks. Machine-width bounds report
  the dominating field (`IntegerBits` or `Exponent`) with the effective allowed
  value.
- **No machine floating point.** `RealBall::from_f64` is omitted; rational
  enclosures are constructed from exact `Rational` values only. The 13 public
  enclosure methods whose names would otherwise match platform math library
  functions use the `enclose_` prefix (`enclose_exp`,
  `enclose_log`, `enclose_atan`, `enclose_asin`, `enclose_acos`, `enclose_sin`,
  `enclose_cos`, `enclose_tan` on `RealBall`; `enclose_exp`, `enclose_log`,
  `enclose_sin`, `enclose_cos`, `enclose_tan` on `ComplexBall`) so the
  fail-closed source guard (`xtask/src/scan.rs`, 25 platform math names with
  zero exceptions) continues to reject every platform math call alongside the
  115 disallowed methods in `clippy.toml` as a two-layer defense. Future
  release 0.5 enclosure methods adopt the same `enclose_` prefix.

## Charging formulas

Every operation charges work deterministically through `Context` and checks
storage via `Context::check_storage` at `LimitScope::Value`:

| Operation or step | Work charged |
| --- | --- |
| `precision_bits(bits)` | `1` unit after zero-work validation of `bits > 0` and `bits <= max_integer_bits`. |
| `canonical(q)` | `|num(q)| + |den(q)| + 1` units plus a `0`-unit poll. |
| `power_two(e)` | `|e| + 1` units after checking `|e| + 1 <= max_integer_bits`. |
| `floor_log2(q)` | `power_two(guess)` (`|guess| + 1` units) plus `compare` (`1` unit). |
| `round(q, bits, mode)` | `1` unit (sufficient for `q = 0`); for `q != 0`, plus `floor_log2(|q|)` plus `shifted_bits + 1` units plus `1` unit on completion. |
| `round_rational(q, bits, mode)` | `1` unit + `canonical(q)` + `round` + `compare` (`1` unit). |
| `storage_cost` (`RoundedReal` / `RealBall` / `ComplexBall`) | `1` unit for `precision_bits` plus `1` unit per rational endpoint validated (`1`, `2`, or `4` endpoints). |
| `RealBall` / `ComplexBall` interval arithmetic | Operand `storage_cost`, underlying `Rational` charges (`1` for add/subtract/compare, `W(x) * W(y)` for multiply/divide), and outward rounding via `from_bounds`. Before the least and the greatest of several numbers are taken (the endpoint products of a multiplication or a squaring, the magnitudes in `abs`, the endpoints in `hull`), each of these numbers is validated for `1` unit. Binary powering `pow` charges `1` unit per exponent bit plus the step multiplications and squarings. |
| `small(tail, bits)` (series stop rule) | `power_two(-(bits) - 4)` (`bits + 5` units) + `compare` (`1` unit) = `bits + 6` units per series step. |
| Series step (`sum_series`) | `term` + `tail` + `small`; then, only if `small` does not stop the series, `accumulate` + `advance`. The step that stops charges neither of these two, and its term is not added to the sum. The next four rows give the charge of each part. |
| `ExpSeries` step | `term`: `1` unit + `RealBall::multiply` + `step_plus_one` + `divide_positive`; `tail`: `Rational::multiply` by `2`; `accumulate`: `RealBall::add`; `advance`: `0`; plus `small` (`bits + 6`). |
| `LogSeries` step | `term`: `step_odd` + `divide_positive`; `tail`: `Rational::multiply` by `3`; `accumulate`: `RealBall::add`; `advance`: `RealBall::multiply`; plus `small` (`bits + 6`). |
| `AtanSeries` step | `term`: `step_odd` + `divide_positive`; `tail`: `Rational::multiply` by `2`; `accumulate`: `RealBall::add` or `RealBall::subtract`; `advance`: `RealBall::multiply`; plus `small` (`bits + 6`). |
| `TrigSeries` step | `term`: `trig_divisor` + two `RealBall::multiply` and two `divide_positive` calls (for term and Lagrange bound); `tail`: `0`; `accumulate`: `RealBall::subtract` or `RealBall::add`; `advance`: `0`; plus `small` (`bits + 6`). |
| `RealBall::root` (`root_point`) | `storage_cost` + `1` unit + per endpoint (`q > 0`): `floor_log2(q)` + `|shift| + n + 1` units (shift and integer root) + `|m| * n + 1` units (exactness test) + `0`-unit poll + `power_two(unit)` + 1 or 2 `Rational::multiply` calls + `from_bounds`. |
| `RealBall::pi` | `1` unit + `Rational::new` for `1/5` and `1/239` + two `AtanSeries` runs + two `RealBall::multiply` calls + `RealBall::subtract`. |
| `RealBall::enclose_exp` | `storage_cost` + `1` unit + per endpoint: magnitude check (`above`) + `halve` (`compare` + `Rational::divide` per halving) + `ExpSeries` + `enclose` + `square_repeatedly` (`RealBall::square` per halving) + optional `reciprocal_positive` + `from_bounds`. |
| `RealBall::enclose_log` | `storage_cost` + `1` unit + per endpoint: `floor_log2` + `power_two` + argument reduction + `LogSeries` (plus `log(2)` via `LogSeries` at `1/3` and scaling when `exponent != 0`) + `from_bounds`. |
| `RealBall::enclose_atan` | `storage_cost` + `1` unit + per endpoint: reduction comparisons (`above`) + optional `pi_run` and scaling + `AtanSeries` + optional `negate` + `from_bounds`. |
| `RealBall::enclose_asin` / `enclose_acos` | `storage_cost` (+ `pi_run / 2` for `acos`) + per endpoint: `pi_run * q / 2` at `|q| = 1` or `root(2)` + `divide` + `atan_run`, plus `from_bounds` / `subtract`. |
| `RealBall::enclose_sin` / `enclose_cos` / `enclose_tan` | `storage_cost` + `width` + wide check (`above`); otherwise `2 * pi_run` + midpoint division + `1` unit for rounding `k` + range reduction + `TrigSeries` + `enclose` + `[-1, 1]` clamp + `from_bounds` (`enclose_tan` runs `sin_run`, `cos_run`, and `RealBall::divide`). |
| `ComplexBall` elementary kernels | Operand `storage_cost` plus the exact charges of the real and complex interval and elementary sub-kernels invoked along the branch. |

A numerical value costs what its rational fields cost plus a constant: the bits,
guards, iteration cap, rounding mode, relation, guarantee and method have a fixed
width and are not charged. `Precision` costs $(1, 1)$ plus its two tolerances, and
`RoundedReal` $(1, 1)$ plus its value. The answers of the numerical commands stored
as values cost $(1, 1)$ plus their ball, as `NumericResult` does: a `real-ball`
(wire tag `0x41`) $(2, 2)$ plus two endpoints and a `complex-ball` (`0x42`) $(3, 3)$
plus four endpoints. All of these types implement `StorageCost`.

## Evaluation framework and result types

The evaluation framework (`src/numerical/framework.rs`) and numerical result
types (`src/numerical/result.rs`) are implemented at tier A1 (tested with this
contract, outside the provable Rust subset `paths` block below).

### Evaluation target trait and ball separation

- **Sealed `EvalTarget` trait.** `EvalTarget` abstracts ring arithmetic
  evaluation (`zero`, `one`, `from_integer`, `negate`, `add`, `subtract`,
  `multiply`, `power_u64`, `measure`, and `guarantee`) over both exact rings
  and certified ball targets. The trait is sealed so external crates cannot
  implement it (`compile_fail,E0603` doc test on `EvalTarget`).
- **Blanket implementation for `CoefficientRing`.** Every exact coefficient
  ring implements `EvalTarget` automatically via
  `impl<R: CoefficientRing> EvalTarget for R` with `Guarantee::Exact`.
- **Certified ball targets are not coefficient rings.** `RealBallTarget` and
  `ComplexBallTarget` (validated via `new(bits, context)`) implement
  `EvalTarget` with `Guarantee::Certified`, alongside `from_rational`,
  `divide`, and `pow` methods returning `Result<Settled<_>>` where division or
  negative powers on straddling zero enclosures settle to
  `Settled::State(MathState::Undecided)`. Neither `RealBall`, `ComplexBall`,
  `RealBallTarget`, nor `ComplexBallTarget` implements `CoefficientRing`,
  because outward-rounded enclosures have neither canonical structural equality
  nor a decidable zero test. Verified by:
  - `balls_do_not_implement_coefficient_ring_while_rings_implement_eval_target`
    (`src/numerical/framework.rs`)
  - `generic_eval_target_runs_on_exact_rings_and_certified_ball_targets`
    (`src/numerical/framework.rs`)
  - `compile_fail,E0277` documentation tests on `EvalTarget` for `RealBall`,
    `ComplexBall`, `RealBallTarget`, and `ComplexBallTarget`.

### Elementary kernel dispatch and method echo

Elementary kernels are dispatched through `dispatch_real` (`RealKernel`),
`dispatch_real_pi`, `dispatch_complex` (`ComplexKernel`),
`dispatch_complex_abs`, `dispatch_complex_argument`, and
`dispatch_complex_power`. Every dispatched call validates precision metadata at
zero work, executes the underlying kernel at `working_bits` and
`precision.max_iterations()`, runs tolerance assessment (`assess_real` or
`assess_complex`) on `Settled::Value`, maps kernel `Settled::State` stops
without escalating or turning them into errors, carries `Guarantee::Certified`,
and echoes the exact `NumericMethod` used.

| `NumericMethod` variant | Keyword (<= 16 B) | Producer / kernel |
| --- | --- | --- |
| `Ball` | `ball` | Direct rational-endpoint ball construction |
| `Interval` | `interval` | Interval arithmetic and `RealBall::abs` (`RealKernel::Abs`) |
| `Evaluation` | `evaluation` | Composite expression evaluation |
| `IntegerRoot` | `integer-root` | `RealBall::root` (`RealKernel::{Sqrt, Root}`), `ComplexBall::abs` |
| `MachinSeries` | `machin-series` | `RealBall::pi` (`dispatch_real_pi`) |
| `ExpSeries` | `exp-series` | `RealBall::enclose_exp` (`RealKernel::Exp`) |
| `LogSeries` | `log-series` | `RealBall::enclose_log` (`RealKernel::Log`) |
| `AtanSeries` | `atan-series` | `RealBall::enclose_atan` (`RealKernel::Atan`) |
| `AsinAtan` | `asin-atan` | `RealBall::enclose_asin` (`RealKernel::Asin`) |
| `AcosAtan` | `acos-atan` | `RealBall::enclose_acos` (`RealKernel::Acos`) |
| `TrigSeries` | `trig-series` | `RealBall::{enclose_sin, enclose_cos}` (`RealKernel::{Sin, Cos}`) |
| `TanQuotient` | `tan-quotient` | `RealBall::enclose_tan` (`RealKernel::Tan`) |
| `ComplexExp` | `complex-exp` | `ComplexBall::enclose_exp` (`ComplexKernel::Exp`) |
| `ComplexArg` | `complex-arg` | `ComplexBall::argument` (`dispatch_complex_argument`) |
| `ComplexLog` | `complex-log` | `ComplexBall::enclose_log` (`ComplexKernel::Log`) |
| `ComplexRoot` | `complex-root` | `ComplexBall::root` (`ComplexKernel::{Sqrt, Root}`) |
| `ComplexTrig` | `complex-trig` | `ComplexBall::{enclose_sin, enclose_cos}` (`ComplexKernel::{Sin, Cos}`) |
| `ComplexTan` | `complex-tan` | `ComplexBall::enclose_tan` (`ComplexKernel::Tan`) |
| `ComplexPower` | `complex-power` | `ComplexBall::power` (`dispatch_complex_power`) |

Method echo and 16-byte keyword compliance are verified by
`elementary_kernel_dispatch_echoes_method_and_certified_guarantee_for_all_kernels`
(`src/numerical/framework.rs`) and
`all_method_keywords_are_lowercase_ascii_within_16_bytes`
(`src/numerical/result.rs`).

### Numerical result types and `NumericStatus` to `Settled` mapping

`NumericResult<T>` holds the outcome status (`NumericStatus`), guarantee level
(`Guarantee::Certified` for certified enclosures, never `Evidence`), echoed
method (`NumericMethod`), `requested_bits`, `working_bits`, `attempts`, and
enclosure (`Some(&T)` whenever converged, and optionally `Some(&T)` when
non-converged so best-available enclosures are retained on
`InsufficientPrecision`). It does not derive `PartialEq` or `Eq`, implements
`StorageCost` when `T: StorageCost`, and rejects invalid metadata (`bits == 0`,
`working_bits < requested_bits`, `attempts == 0`, or `Converged` without an
enclosure) at zero work.

Convergence assessment (`assess_real` and two-component `assess_complex`) checks
`width <= absolute_tolerance + relative_tolerance * max(|lower|, |upper|)` in
exact `Rational` arithmetic charged to `Context`, and is the sole producer of
`NumericStatus::InsufficientPrecision`.

Every variant of `NumericStatus` maps deterministically to `Settled`:

| `NumericStatus` variant | Keyword | `Settled` mapping | Unit test (`src/numerical/result.rs`) |
| --- | --- | --- | --- |
| `NumericStatus::Converged` | `converged` | `Settled::Value(value)` | `status_converged_maps_to_settled_value` |
| `NumericStatus::InsufficientPrecision` | `insufficient_precision` | `Settled::State(MathState::NotConverged)` | `status_insufficient_precision_maps_to_not_converged` |
| `NumericStatus::IndeterminateDomain` | `indeterminate_domain` | `Settled::State(MathState::Undecided)` | `status_indeterminate_domain_maps_to_undecided` |
| `NumericStatus::IterationLimit` | `iteration_limit` | `Settled::State(MathState::IterationLimit)` | `status_iteration_limit_maps_to_iteration_limit` |
| `NumericStatus::NoBracket` | `no_bracket` | `Settled::State(MathState::NotApplicable)` | `status_no_bracket_maps_to_not_applicable` |

Allocation leak freedom (`0` bytes leaked across repeated runs for all five
`NumericStatus` variants, `EvalTarget`, elementary kernel dispatch, and
multi-round precision escalation through `approximate`) is verified by
`checks/allocation/src/main.rs` (`numeric_cases`).

## Single precision-escalation driver and offline reference fixtures

The single precision-escalation driver (`src/numerical/driver.rs`) and offline
reference fixtures (`tests/fixtures/{mpmath-elementary,mpmath-registry-random,dlmf-elementary}.tsv`)
are implemented at tier A1 (outside the provable Rust subset `paths` block
below); the numerical commands (`precision`, `ball`, `round`, `approx`) follow
in release 0.3.

### Single precision-escalation driver

The crate contains strictly one precision-escalation loop, implemented in
`src/numerical/driver.rs` and verified mechanically by
`crate_contains_exactly_one_precision_escalation_loop` (`tests/numerical.rs`):

```rust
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

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct EscalationResult<T> {
    pub(crate) outcome: EscalationOutcome<T>,
    pub(crate) working_bits: u32,
    pub(crate) attempts: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum EscalationOutcome<T> {
    Value(T),
    Stopped {
        state: MathState,
        fallback: Option<T>,
    },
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
    F: FnMut(u32, usize, &mut Context) -> Result<AttemptOutcome<T>>;
```

Outside `src/numerical.rs` and the driver only `src/encoding/numerics.rs` reads the
guard bits, to write the fields of a stored `Precision`; it contains no loop.

Driver invariants:

- **Single validation and shared context.** `escalate_precision` validates
  `precision` once before entering the loop. All attempts share the caller's
  `&mut Context`, charging `1` work unit at the start of every attempt and
  polling cancellation and deadline on every round.
- **Strictly increasing guard bits.** Guard bits start at
  `precision.initial_guard_bits()`, advance by `0 -> min(16, max_guard_bits)`
  and `g -> min(2 * g, max_guard_bits)`, stop when
  `guard == precision.max_guard_bits()`, and enforce
  `precision.bits() + guard <= Limits::max_integer_bits`.
- **Structural prohibition on escalating `IterationLimit`.** Returning
  `AttemptOutcome::Stop` (for example on `MathState::IterationLimit` or
  `MathState::NotApplicable`) terminates the loop immediately without
  escalating guard bits.
- **Separation of assessment from kernels.** `InsufficientPrecision` is
  produced only by evaluation/convergence assessment, never by the underlying
  elementary enclosure kernels.
- **Driver invariant, mutant, and RB tests.**
  - `insufficient_precision_is_produced_only_by_assessment_and_never_as_error`
    (`src/numerical/driver.rs`) and
    `insufficient_precision_is_only_constructed_in_result_assessment`
    (`tests/numerical.rs`)
  - `iteration_limit_never_escalates_precision` (`src/numerical/driver.rs`)
  - `all_escalation_attempts_share_one_single_context` (`src/numerical/driver.rs`)
  - `negative_tolerance_accepted_mutant_is_rejected_at_zero_work`
    (`src/numerical/driver.rs`)
  - `guard_sequence_is_strictly_increasing_and_terminates_at_max_guard`
    (`src/numerical/driver.rs`)
  - `only_approximate_calls_escalate_precision_in_release_0_3`
    (`tests/numerical.rs`, asserting call-site count = 1)
  - `rb_framework_01_exact_ring_eval_target` through
    `rb_framework_06_two_mib_stack_thread` and
    `rb_framework_256_seeded_random_resource_deadline_and_rollback`
    (`src/numerical/rb_tests.rs`).

### Caller usage patterns and forward obligations

1. **Release 0.3 `approximate` (sole production caller in release 0.3,
   verified mechanically by
   `only_approximate_calls_escalate_precision_in_release_0_3` to have
   call-site count = 1).** Passes shared `&mut Context` and `Precision` to
   `escalate_precision`. At each `bits` attempt, evaluates the certified
   enclosure (`Result<Settled<T>>` for `T: CertifiedEnclosure`, covering
   `RealBall` and `ComplexBall`): on `Settled::Value(ball)`, the convergence
   assessor checks tolerances and returns `AttemptOutcome::Done(result)` if
   converged or `AttemptOutcome::Retry(not_converged_result)` if precision is
   insufficient; on `Settled::State(MathState::Undecided)`, returns
   `AttemptOutcome::Retry(undecided_result)`; on
   `Settled::State(MathState::IterationLimit)` or `MathState::NotApplicable`,
   returns `AttemptOutcome::Stop { state, fallback: None }` without escalating.
2. **Release 0.6 `sign_at` (rigorous single-point sign decision).**
   Substitutes an exact rational point to form a closed expression `point` and
   calls `escalate_precision`. At `bits`, if the enclosure is real with lower
   bound `> 0`, returns `Done(Some(Ordering::Greater))`; if upper bound `< 0`,
   returns `Done(Some(Ordering::Less))`; if point zero `[0, 0]`, returns
   `Done(Some(Ordering::Equal))`; if straddling zero or `MathState::Undecided`,
   returns `Retry(None)`; if `MathState::IterationLimit`, returns
   `Stop { state: MathState::IterationLimit, fallback: None }`.
3. **Release 0.6 `numerical_root` (continuity pre-check and bisection).**
   - *Phase 1 (interval continuity and real-valued verification):* calls
     `escalate_precision` on the `RealBall` `[lower, upper]` and returns
     `Done(())` once verified, `Retry(())` on `MathState::Undecided`, or
     `Stop { state: MathState::IterationLimit, fallback: None }` on
     `MathState::IterationLimit`.
   - *Phase 2 (endpoint and midpoint bisection):* runs a bisection loop
     bounded by `precision.max_iterations()` (not a precision-escalation loop),
     delegates each point sign check to `sign_at` (which invokes
     `escalate_precision`), tracks maximum `working_bits`, and stops
     immediately on `IterationLimit` or an undecided sign to return the
     current bracket.
4. **Release 0.6 `numerical_integral` (certified Taylor-7 quadrature with
   8th-derivative remainder).** Calls `escalate_precision` directly to run
   adaptive Taylor-cell quadrature at working precision `bits`: returns
   `Done(result)` on convergence,
   `Stop { state: MathState::IterationLimit, fallback: Some(result) }` when a
   subdivision or series iteration cap is reached (structurally preventing
   guard-bit escalation on iteration caps), and `Retry(result)` on
   `InsufficientPrecision` or `MathState::Undecided`.
5. **Forward obligations.** When matrix verification, initial-value problem
   (IVP) solvers, fitting, and optimization routines are ported in later
   releases, all of their precision-escalation rules MUST reuse
   `escalate_precision` and MUST NOT introduce a separate precision-escalation
   loop.

### Guarantee and output-line integration

- **Guarantee vs. evidence.** Certified numerical enclosures carry
  `Guarantee::Certified` ([shared result types](../shared-results/contract.md));
  approximate entries return `Guarantee` rather than `Evidence`. No public
  entry produces `Evidence::NumericEvidence` in release 0.3.
- **Co-signed 9-field output lines.** `real-ball` and `complex-ball` results
  (from both `ball` and `approx`) serialize as 9-field `answer` lines with the
  authoritative rational-endpoint enclosure and metadata suffix
  `; guarantee: <guarantee_keyword>; bits: <b>; working_bits: <w>; method: <method>`
  in field 6 and the display-only, non-readable-back, pure-integer decimal
  midpoint-plus-radius summary in field 9 (`<mid> +/- <rad>` for `real-ball`,
  `(<mid_re> +/- <rad_re>, <mid_im> +/- <rad_im>)` for `complex-ball`), as
  fixed in [command entry](../command/contract.md#output-lines),
  [input syntax and semantics](../../semantics.md#output-lines), and the
  explicit exception in
  [public API convention 17](../../conventions/public-api.md#17-no-implicit-conventions).
  Unconverged mathematical states (`NotConverged`, `Undecided`,
  `IterationLimit`, `NotApplicable`) settle to `Settled::State` and emit
  standard 5-field `state` lines.

### Offline reference fixtures and license disposition

CI never installs Python and never executes offline reference-generation
scripts. Reference fixtures are generated offline once, committed under
`tests/fixtures/`, and parsed in Rust tests into exact `Rational` intervals
with zero floating-point arithmetic, checking enclosure intersection/containment
and width at `bits = 128` and `bits = 160`:

- **Pinned `mpmath==1.3.0` outward decimal brackets (10-column TSV):**
  - Generation checks `mpmath.__version__ == "1.3.0"`, computes at working
    precision `mp.dps = 80`, and exports 50-significant-digit outward-rounded
    decimal brackets `[ref_lo, ref_hi]`.
  - Files and minimum row counts:
    - `tests/fixtures/mpmath-elementary.tsv`: covers all 11 registered
      functions (`sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `exp`, `log`,
      `sqrt`, `rootn`, `abs`) plus `pi`, with at least 12 real points per
      function plus 1 row for `pi` and at least 8 complex points for each of
      the 10 complex kernels (213 per-category floor), and at least `220` data
      rows total.
    - `tests/fixtures/mpmath-registry-random.tsv`: fixed-seed points with at
      least 10 points for each of the 11 registered functions (`>= 110` data
      rows total).
  - Exact tab-separated columns (10): `id`, `function`, `domain` (`real` or
    `complex`), `arg_re`, `arg_im`, `aux_param` (positive integer root degree
    or `-`), `ref_re_lo`, `ref_re_hi`, `ref_im_lo`, `ref_im_hi` (real rows set
    `ref_im_lo = 0` and `ref_im_hi = 0`).
  - Fixed 4-line `#` metadata header recording `source`, `precision`,
    `command`, and `license`.
- **NIST DLMF table values (8-column TSV):**
  - File: `tests/fixtures/dlmf-elementary.tsv`, with at least `30` data rows
    and at least `40` significant decimal digits as outward decimal brackets
    `[ref_lo, ref_hi]`.
  - Exact tab-separated columns (8): `id`, `function`, `arg_re`, `arg_im`,
    `aux_param`, `ref_lo`, `ref_hi`, `dlmf_citation`.
  - Per-row citation format:
    `DLMF <chapter>.<section>.<item> (https://dlmf.nist.gov/<ch>.<sec>#<item>)`.
- **Public MIT repository license verification:**
  - `mpmath==1.3.0` is licensed under BSD-3-Clause (permissive and
    MIT-compatible), and committed TSV files contain only offline-computed
    numerical data (objective mathematical facts, no `mpmath` source code) with
    `mpmath==1.3.0` and BSD-3-Clause attribution in the header.
  - NIST DLMF is a U.S. Government work in the public domain (17 U.S.C.
    Section 105; mathematical constants and identities are factual data), with
    NIST attribution in the header and per-row `dlmf_citation` retained.
- **Verification tests (`tests/numerical.rs`, pure `Rational` arithmetic with
  zero floating point across all 360 rows at `bits = 128` and `bits = 160`
  covering all 19 elementary kernels plus `RealBall::abs` = 20 kernels):**
  - `mpmath_elementary_220_rows_enclosed_at_128_and_160_bits` (220 rows)
  - `mpmath_registry_random_110_rows_enclosed_at_128_and_160_bits` (110 rows)
  - `dlmf_elementary_30_rows_enclosed_at_128_and_160_bits` (30 rows).

### Specification backlog and mutant disposition

Four open items carried from the earlier numerical-evaluation specification
(`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78`) are partitioned across
releases without ambiguity:

| Earlier open item | Target release | Disposition |
| --- | --- | --- |
| Nine uncovered obligations `(1)`-`(9)` | `0.3` / `0.5` / `0.6` | `(1)` `round_rational`/comparison rounding and `DyadicAt`, `(2)` `exp`/`log`/`atan` series and alternating preconditions, `(3)` `sin`/`cos` `2*pi` reduction, `[-1, 1]` clamping, and `tan` undecidedness, `(4)` complex reciprocal and complex branch enclosures, `(5)` two-component complex assessment and `correct_rounding`, and `(8)` elementary-kernel charging and bit clamping belong to release **0.3** (A2 inclusion specification, `series-summer` and `series-kernels` A3 refinement, and A1 evaluation tests). The A3 refinement is done: its statements are proved, those about the kernels under the [hypotheses about the cut functions](#hypotheses-about-the-cut-functions). `(6)` `no_bracket` and root brackets belong to release **0.6** (`iterations`/`working_bits` echo is tested at tier A1 in 0.3). `(7)` binary-splitting budgets, `(8)` hypergeometric charging instantiations, and `(9)` hypergeometric/dispatch/shortcut clauses belong to release **0.5**. |
| Hypergeometric witness starting point (`N = 0`) and over-strong starting-point quantification | `0.5` | Deferred to the next specification revision when hypergeometric evaluation is ported; release 0.3 does not introduce hypergeometric specification modules. |
| Hypergeometric evaluator model charging and final outward rounding | `0.5` | Modeled together with zero deviations when the hypergeometric evaluator is ported in release 0.5. |
| Three framework-level mutants (`insufficient-precision-as-error`, `negative-tolerance-accepted`, `guard-sequence-not-increasing`) | `0.3` (tier A1) | Explicitly removed from the `series-summation` A3 mutant list (they belong to assessment, `Precision::with_tolerances`, and the guard-bit loop) and covered by three explicit tier A1 negative tests in the release 0.3 evaluation framework; re-attached to a proof target only if the framework is ever upgraded to tier A3. |

## Command interface

The command entry registers four numerical operations in the single dispatch
table (`src/command/dispatch.rs`, implemented in `src/command/numerical.rs`
with expression evaluation in `src/numerical/framework.rs`). None of these four
operations reads `request.variable`. Precision and rounding are explicit
operand roles only and are never stored in `Settings` or `Context`; `Settings`
remains an empty `#[non_exhaustive]` record whose non-default values fail with
`FaultKind::Unsupported`.

The operations share these rules for the texts of their operands. The error of
a text is at its own operand: the operand 0 for `input`, and for a role the
position of its entry in the operand table, counted from 1. A span counts from
the start of that operand.

- **A count** is the text of `bits`, `initial_guard_bits` and `max_guard_bits`,
  each a `u32`, and of `max_iterations`, a `usize`. It consists of decimal
  digits, with or without leading zeros, and has no sign. Any other text, and a
  number beyond the type, fails with `FaultKind::Syntax`. The count 0 is read;
  only `bits` may not be 0, which the operation checks later.
- **A rounding** is `nearest`, `down`, `up`, `zero`, or `away`, in lower case.
  Any other text fails with `FaultKind::Syntax`.
- **Whitespace.** ASCII whitespace around a count or a rounding is ignored. The
  span of the error is the text without it, or the empty span at the end of the
  text when nothing is left.
- **A rational** is an expression, read with the start symbol `input`, whose
  term is a number once the names that the session binds have their stored
  values, as
  [bound names in operands](../session/contract.md#bound-names-in-operands)
  states. The tolerances, the end points and the `input` of `round` are
  rationals, and so are, in the operands of `approx`, the numbers after `abs:`
  and `rel:` and the end points of a ball.
  - An error of the parser, such as `FaultKind::Syntax` or
    `FaultKind::DivisionByZero`, keeps its kind and its span. An empty text
    fails with `FaultKind::Syntax` and the empty span at its end.
  - An error of building the term at a part of the text that holds a name with a
    stored value has no span, with the
    [exception](../session/contract.md#bound-names-in-operands) of the session
    contract. A name bound to a value that no expression takes fails with
    `FaultKind::Unsupported`.
  - A term that is not a number fails with `FaultKind::UnknownSymbol`, without
    a span: one that holds a symbol, and also a closed one that does not reduce
    to a number, such as `pi`, `sqrt(2)` or `cos(pi/3)`.

Each operation reads its operands in the order that its entry gives, whatever
the order of the table, and the first error ends the request:

- **`precision` (arities 2, 4, 6, 7).** `input` holds the count `bits`;
  required role `rounding` holds a rounding; optional paired roles
  `abs_tolerance` and `rel_tolerance` (rationals), optional paired roles
  `initial_guard_bits` and `max_guard_bits` (counts), and optional
  `max_iterations` (a count) must appear in nested prefixes matching arities 2,
  4, 6, or 7. Returns `Answer::Precision`.
  - **Order.** `bits`, the set of the optional roles, and then the roles in the
    order above. Any other combination of optional roles fails with
    `FaultKind::Syntax`, without a location and without a span.
  - **Checks.** They follow the reading of every operand. Their errors are at
    the operand 0, not at the operand of a role, and have no span. First,
    `bits == 0` fails with `FaultKind::OutsideDomain`, and `bits` above
    `max_integer_bits` with `ResourceLimit`. The value is then built with the
    default tolerances, also when the roles give others, so a large `bits` can
    fail here with `ResourceLimit` for `max_work` or `max_storage_bytes`.
    Second, a negative tolerance or two zero tolerances fail with
    `FaultKind::OutsideDomain`. Third,
    `initial_guard_bits > max_guard_bits` fails with
    `FaultKind::OutsideDomain`. Fourth, `bits + max_guard_bits` above
    `max_integer_bits` fails with `ResourceLimit`. Whatever the limit, the sum
    is at most $2^{32} - 1$, one of the fixed bounds after
    [Table 1](../command/contract.md#table-1-outcomes-and-the-terminal-states-of-a-job).
    Every count is allowed for `max_iterations`.
  - **Defaults.** Without their roles, both tolerances are $2^{1 - b}$ for $b$
    bits, the initial and the maximum guard bits are 16 and 256, or fewer when
    the bound on `bits + max_guard_bits` leaves less, and `max_iterations` is
    4096.
- **`ball` (arities 3, 5).** `input` holds the count `bits`; required roles
  `real_lower` and `real_upper` and optional paired roles `imag_lower` and
  `imag_upper` hold rationals. Arity 3 returns `Answer::RealBall` and arity 5
  returns `Answer::ComplexBall`, each carrying `Guarantee::Certified`,
  `working_bits == bits`, and `NumericMethod::Ball`.
  - **Order.** `bits`, the set of the optional roles, and then the end points in
    the order above. Providing only one imaginary bound fails with
    `FaultKind::Syntax`, without a location and without a span.
  - **Checks.** They follow the reading of every operand. Their errors are at
    the operand 0 and have no span: first those of `bits`, as in `precision`,
    then those of the real end points, then those of the imaginary ones.
    The end points of a pair are compared first, which fails with
    `ResourceLimit` when it needs their cross products and the
    [bound](../numbers/contract.md#checks-and-charges) on the bits of these
    exceeds `max_integer_bits`. Then reversed end points (`lower > upper`)
    propagate `FaultKind::InvalidInterval` from `RealBall::from_bounds`, and
    last, end points fail with `ResourceLimit` when a bound on the bits of a
    number in their rounding to `bits` exceeds `max_integer_bits`.
- **`round` (arity 3).** `input` holds a rational; required role `bits` holds a
  count; required role `rounding` holds a rounding. Returns
  `Answer::RoundedReal` via `round_rational`.
  - **Order.** `input`, `bits`, `rounding`.
  - **Checks.** They follow the reading of every operand. Their errors, those of
    `bits` too, are at the operand 0 and have no span: first those of `bits`, as
    in `precision`; then `ResourceLimit` when a bound on the bits of a number
    in the rounding exceeds `max_integer_bits`; and last `ResourceLimit` when
    the comparison of the rounded value with `input`, which gives `relation`,
    needs their cross products and the
    [bound](../numbers/contract.md#checks-and-charges) on the bits of these
    exceeds `max_integer_bits`.
- **`approx` (arity >= 3).** `input` holds a function-value expression;
  required role `precision` holds a count of bits or the full `precision`
  display grammar
  (`bits: <b>; rounding: <r>; abs: <a>; rel: <rel>; guards: <i>..<m>; iterations: <n>`)
  or, in a session, the name of a bound precision;
  required role `scope` holds `-` (empty scope), `scope_input` or, in a session,
  the name of a bound scope; repeatable
  role `binding` (0 or more) holds `NAME = EXPR`, a real ball literal
  `NAME = [lo, hi]`, or a complex ball literal
  `NAME = ([re_lo, re_hi], [im_lo, im_hi])`. Evaluation routes through
  `crate::numerical::approximate` (single `escalate_precision` driver) and
  dispatches registered functions through `dispatch_registered` (registry
  kernel slot). Converged results return `Answer::RealBall` (when the enclosure
  is real with zero point imaginary part) or `Answer::ComplexBall`, carrying
  `Guarantee::Certified` and echoed `NumericMethod::Evaluation`; non-converged
  outcomes settle to `Settled::State`.
  - **Order.** The syntax of `input`, `precision`, `scope`, every `binding`, and
    then the value of `input` and its evaluation. So a syntax error of `input`,
    an empty one included, comes before the errors of the roles, and an error of
    its value, such as a division by zero, after them, as
    [the order of reading](../command/contract.md#the-order-of-reading) states.
    Both are at the operand 0. An error of the parser has its span, and so has
    one of building the function value, except at a part of the text that holds
    a name with a stored value. In a session that has assumptions, `scope` is
    merged with them between the two, after the last `binding` is read and
    before the value of `input` is built.
  - **Errors.** The sections below state those of the roles and those of the
    evaluation.

### The precision and the scope of `approx`

The role `precision` holds a count or a display text. A text that starts with
`bits:`, with or without ASCII whitespace before it, is read as a display text,
and any other text as a count. In a session a text that is one symbol name is
the [name of a bound precision](../session/contract.md#bound-names-in-operands)
instead. It is taken as it is once `bits + max_guard_bits` is checked against
`max_integer_bits` again. Every error is at the operand of the role.

- **A count** gives the value that `precision` gives for these bits and
  `nearest` without optional roles.
- **A display text** has the six parts of the [display](#display) of a
  precision, all of them, in that order and separated by `;`. It may differ
  from the display in three points. The four integers may have a leading `+` and
  leading zeros. Any Unicode whitespace is free beside `;` and `..`, after a
  colon and at the end of the text, but none may stand before a colon. The
  numbers of `abs` and `rel` are any rationals.
- **Errors of the form.** A text that is neither, such as one with a missing
  part, a wrong integer or a wrong rounding, fails with `FaultKind::Syntax`. The
  span is the whole text without the ASCII whitespace around it, or the empty
  span at the end of the text when nothing is left.
- **Errors of `abs` and `rel`.** The two numbers are read once the form is
  right, `abs` first, and have the errors of a rational. A missing number has
  the empty span right after its colon.
- **Checks.** Those of `precision` follow, in the same order, with the same
  kinds and without a span, but at the operand of this role. So a `precision` of
  `0` fails before `scope` is read.

The role `scope` holds `-`, with or without ASCII whitespace around it, for the
empty scope. In a session it may also hold the name of a bound scope, as
[bound names in operands](../session/contract.md#bound-names-in-operands)
states. Any other text is read with `scope_input`. An
[error of the parser](../syntax/contract.md#errors) is at the operand of the
role and has its span: `FaultKind::Syntax` for a text outside the grammar and
for an unknown property, `FaultKind::Unsupported` for a reserved name, and
`FaultKind::ContradictoryAssumptions` for facts that contradict each other. An
empty text is not the empty scope: it fails with `FaultKind::Syntax` and the
empty span at its end.

In a session that has assumptions, the scope is merged with them, that of `-`
too. When the two contradict each other, the request fails with
`FaultKind::ContradictoryAssumptions` at the operand of the role and without a
span. `approx` checks every fact that the request writes or that a stored
function value of the request brings, and of the facts of the session only those
that
[session-scoped assumptions](../session/contract.md#session-scoped-assumptions)
lists, so an assumption about a symbol that the request does not hold asks for
no `binding`. The result does not show the facts.

### The bindings of `approx`

The entries of the role `binding` are read in the order of the table, each to
its end before the next one, and every error of the reading is at the operand of
its entry. The first `=` of the text separates the name from the right side. A
text of the wrong form fails with `FaultKind::InvalidBinding`, and the first row
that applies gives the span:

| Wrong form | Span |
| --- | --- |
| no `=` | the text without the ASCII whitespace around it, or the empty span at the end when nothing is left |
| `!=`, `<=`, `>=` or `==` in place of `=` | the two bytes of the comparison |
| nothing before `=` | the empty span at `=` |
| a name that is not an identifier, or a reserved name | the name |
| nothing after `=` | the empty span at the end of the text |
| the name of an earlier entry | the name in the later entry |

Then the right side is read. Its first characters decide what it is:

- **A real ball** starts with `[` and has the form `[lo, hi]`.
- **A complex ball** starts with `(` and then `[`, with or without Unicode
  whitespace between them, and has the form `([re_lo, re_hi], [im_lo, im_hi])`.
  Its real part is read and checked before its imaginary part.
- **An expression** is any other text. It is read as a function expression, in
  which the names that the session binds have their stored values, a stored ball
  and a rounded number included. Its errors keep their kind, such as
  `FaultKind::Syntax` for `x = 1+` and `FaultKind::DivisionByZero` for
  `x = 1/0`. Those of the parser have a span, and so have those of building the
  function value, except at a part of the text that holds a name with a stored
  value.

In a ball, ASCII whitespace is free beside a bracket, a parenthesis and a comma,
and no other whitespace is: with a no-break space between `(` and `[`, the text
is a complex ball whose real part has the wrong form.

A ball of the wrong form, such as one with an empty end point, fails with
`FaultKind::InvalidBinding`. The span is the whole right side, or only the wrong
part when one part of a complex ball is wrong. A ball is split at its commas
before the end points are read, so an end point cannot hold a call with a comma,
such as `rootn(8, 3)`. The end points are rationals. Once both are read,
they are compared, which fails with `ResourceLimit` when it needs their cross
products and the [bound](../numbers/contract.md#checks-and-charges) on the bits
of these exceeds `max_integer_bits`. Then reversed end points fail with
`FaultKind::InvalidInterval`, and last, end points fail with `ResourceLimit`
when a bound on the bits of a number in their rounding to the bits of
`precision` exceeds `max_integer_bits`. None of these errors has a span.

The bindings give the symbols their values:

- **When a binding is used.** The expression of a binding is evaluated when the
  evaluation first needs its name, for `input` or for a fact of `scope`, of the
  session or of a stored function value. A symbol without a value in a binding
  that is not used is no error, and neither is a binding without a value: `x - x`
  with `x = asin(log(-2))` is 0, since the name cancels and is not needed. The
  errors of the reading, such as that of `x = 1/0`, and the facts that a stored
  function value in a binding brings do not depend on the use.
- **How often it is evaluated.** An attempt evaluates a binding at most once at
  its working bits, and the first attempt at most once more at the 8 bits of its
  [first tries](#the-evaluation-of-approx), wherever and however often the name
  stands. What the binding came to is kept, whether it has a value, has none, is
  undecided, reached the iteration cap or has no numerical rule, and a later
  place is charged only for looking that up. An evaluation that ends in another
  error, such as a limit, is not kept: at the working bits it ends the request,
  and a later try makes it again. What is kept counts toward `max_nodes` and
  `max_storage_bytes`. When it does not fit, in a try or outside one, the
  attempt drops all but the values at its working bits, makes no more tries, and
  evaluates a binding without a value again where it comes to it. The evaluation
  of a binding does all this for the names in its own expression, on its own: it
  counts only what it keeps itself, not what the evaluation that needs the
  binding keeps meanwhile.
- **Symbols in an expression.** Only a session gives them values, those of the
  names that it binds. Another `binding` of the request does not: `x = y` with
  `y = 2` fails with `FaultKind::UnknownSymbol` when `x` is used.
- **Names that the session binds.** In `input` such a name stands for its stored
  value, as
  [bound names in operands](../session/contract.md#bound-names-in-operands)
  states. A `binding` of the same name still gives the value of the name where
  `scope` or a fact of the session holds it and where a stored value holds it as
  a symbol.

### The evaluation of `approx`

An attempt at one working precision checks the facts of `scope`, merged with
those that the stored function values of the request bring and with those facts
of the session that
[the section on `scope`](#the-precision-and-the-scope-of-approx) keeps, in the
byte order of their names, then the domain condition of `input`, and then
computes the value. The errors of these steps are at the operand 0 and have no
span. They include:

- `FaultKind::UnknownSymbol` for a symbol that the attempt reaches and that has
  no value. A name that the request writes in `scope`, or that a stored function
  value brings a fact about, fails so without a `binding` even when `input` does
  not hold it, unless its only property is `complex`, which leaves no fact to
  check. A comparison evaluates its operands also when both are the same term,
  so `piecewise(x == x, 1, 2)` without a `binding` for `x` fails so.
- `FaultKind::OutsideDomain` for a fact or a domain condition that is false, for
  an argument outside the domain of a function, and for an operand of `<`, `<=`,
  `>` or `>=` that is not real.
- `FaultKind::DivisionByZero` for a divisor that is exactly 0 and that no domain
  condition excludes, as in `1/x` with `x = 0`.

A condition, that of a `piecewise` or the domain condition of `input`, is true,
false or without a value as the [architecture](../../architecture.md#conditions)
states, or it is undecided:

- **Comparisons.** The two operands are evaluated one after the other, and the
  first that gets no enclosure, since it has no value or is undecided, makes the
  comparison so. `<`, `<=`, `>` and `>=` need two real operands. When the
  enclosure of either holds no real number, the comparison has no value,
  whatever the enclosure of the other is. Otherwise, when either is not
  certified to be real, the comparison is undecided, however far apart the two
  are. So `piecewise(x > 0, 1, 2)` fails with `FaultKind::OutsideDomain` for
  `x = i` and is `Undecided` for `x = ([-2, -1], [-1, 1])`. The domain
  conditions of `asin`, `acos` and `rootn` hold such comparisons.
- **No numerical rule.** A `derivative` of order 1 or more and a `substitute`
  have none. A comparison, a predicate or a `defined` that needs the value of
  one is undecided, and this is no `FaultKind::Unsupported`:
  `piecewise(derivative(exp(x), x, 1) > 0, 1, 2)` with `x = 1` is `Undecided`.
  That is the result only after the last attempt, and the attempts can exceed
  `max_work` before it: under the default limits and a `precision` of 24,
  `piecewise(and(exp(x) > 0, derivative(exp(x), x, 1) > 0), 1, 2)` with `x = 1`
  fails with `ResourceLimit`.
- **`and` and `or`.** One false operand makes an `and` false and one true
  operand makes an `or` true, whether the others are undecided or have no value
  and wherever they stand: `piecewise(or(log(x) == 0, y > 0), 1, 2)` with
  `x = 0` and `y = 1` is 1. When no operand decides, the first of these that
  applies is the outcome:
  1. an operand that reached the iteration cap gives the whole its state
     `MathState::IterationLimit`, since more guard bits do not lift the cap;
  2. an undecided operand leaves the whole undecided, since it may still decide
     at a higher precision;
  3. the first operand without a value, in the
     [order of the terms](../terms/contract.md#kinds-and-the-total-order), gives
     its error;
  4. the `and` is true, or the `or` is false.

  So `log(1/x) + log(y)` with `x = 0` fails with `FaultKind::DivisionByZero`
  when `y` is 1, and with `FaultKind::OutsideDomain` when `y` is 0, since its
  domain condition is then false.
- **Symbols that are not bound.** An operand with one is not an operand without
  a value: the request fails with `FaultKind::UnknownSymbol` as soon as the
  evaluation reaches it. The operands are evaluated in the order of the terms,
  whatever the order in which they are written, up to the first that decides. So
  `piecewise(and(x == x, y > 0), 1, 2)` with only `y = -1` fails so, although
  `y > 0` is false. `ResourceLimit` and the other errors that say nothing about
  the point end the request in the same way.
- **The first try at 8 bits.** The first attempt, when it has more than 8
  working bits, tries each whole condition at 8 working bits before it evaluates
  it at its own: the domain condition of `input` and of a binding, and the
  condition of a `piecewise`, also of one inside another condition. The try
  counts when it ends in true, in false, in `FaultKind::OutsideDomain` or in
  `FaultKind::DivisionByZero`. What an [enclosure](#core-rules) says holds at
  every number of bits, so more bits would not change these ends. Any other end
  is dropped, such as an undecided condition, the iteration cap, a symbol that
  is not bound, or a limit other than `max_work`, and the attempt evaluates the
  condition as if there had been no try. A try that exceeds `max_work`, is
  cancelled or meets the deadline ends the request.

  So a condition that the try decides asks for less than the rules above say:
  - A symbol in it may stay unbound. The try leaves out the second operand of a
    comparison when 8 bits leave the first undecided:
    `piecewise(and(1/(x - 1/1000) < y, x > 1), 1, 2)` is 2 with only
    `x = 1/999`. With only `x = 1/2`, where 8 bits are enough for the quotient,
    it fails with `FaultKind::UnknownSymbol`.
  - It reaches the iteration cap and other limits less often.
    `piecewise(exp(1) > 2, 1, 2)` is 1 with a `precision` of 24 bits and
    `iterations: 7`, for which `exp(1)` is `MathState::IterationLimit`.

  A condition that the try leaves undecided costs the try as well, and can
  exceed the default `max_work` by itself: `piecewise(sin(1) < 84/100, 1, 2)`
  with a `precision` of 24 fails with `ResourceLimit`, and is 2 under a
  `max_work` of 1,000,000.

A fact, a whole condition or a value that cannot be decided at the working
precision ends the attempt. The next attempt has more guard bits, and after the
one with `max_guard_bits` the result is `Settled::State(MathState::Undecided)`.

### Mathematical states of approximate evaluation

Approximate evaluation (`approx`) settles non-converged mathematical outcomes
to `Settled::State` (emitting 5-field `state` lines without a trailing decimal
field) and never reports insufficient precision as an error:

- **Insufficient precision (`NumericStatus::InsufficientPrecision` ->
  `MathState::NotConverged`).** Tolerance assessment (`assess_real` or
  `assess_complex`) determined that the certified enclosure width exceeded
  `absolute_tolerance + relative_tolerance * max(|lower|, |upper|)` even after
  exhausting the configured guard-bit ceiling `precision.max_guard_bits()`. The
  working bits of every attempt are within `max_integer_bits`, because
  `bits + max_guard_bits` is checked when the precision is read. A number that
  an attempt computes may still need more bits, such as `1/2` rounded to 64 bits
  under a `max_integer_bits` of 64. That is not a state: the request fails with
  `ResourceLimit` naming `max_integer_bits`, at the operand 0 and without a
  span.
- **Indeterminate domain (`NumericStatus::IndeterminateDomain` ->
  `MathState::Undecided`).** An enclosure straddled a pole, zero divisor, or
  branch cut so membership could not be certified at the available precision. A
  condition is also undecided when an operand of an order relation is not
  certified to be real, or when a part of it has
  [no numerical rule](#the-evaluation-of-approx). The latter includes a
  `substitute` or a `derivative` that a cancelled part of `input` leaves in a
  [witness](../terms/contract.md#negative-exponents-and-witnesses):
  `0*substitute(1/t, t = x)` with `x = 2` is `Undecided`. A `piecewise` in a
  witness is evaluated, so `0*piecewise(x == 0, 1, 1/x)` with `x = 0` is 0.
- **Iteration limit (`NumericStatus::IterationLimit` ->
  `MathState::IterationLimit`).** An explicit series or method iteration cap
  (`precision.max_iterations()`) was reached; the precision-escalation driver
  stops immediately without escalating guard bits.
- **Missing bracket (`NumericStatus::NoBracket` ->
  `MathState::NotApplicable`).** A required bracketing precondition (such as a
  certified sign change across endpoints) was not established, or a bounded
  evaluation method does not apply to the input.

## Display

All four numerical value kinds format deterministically as printable ASCII
through `kalyx::command::serialize`, charging every emitted output byte via
`Context::charge_output` before writing and returning `ResourceLimit` with zero
partial output whenever `max_output_bytes`, `max_work`, or `max_integer_bits`
is exceeded.

1. **`precision` (8-field `answer` line, `Answer::Precision`).**
   Field 6 display grammar:
   `bits: <b>; rounding: <r>; abs: <a>; rel: <rel>; guards: <i>..<m>; iterations: <n>`
   where `<b>`, `<i>`, `<m>`, and `<n>` are unsigned decimal integers, `<r>` is
   one of `nearest`, `down`, `up`, `zero`, `away`, and `<a>`, `<rel>` are
   canonical rational literals checked against `max_integer_bits`.
2. **`real-ball` (9-field `answer` line, `Answer::RealBall`).**
   - Field 6 display grammar (readable back):
     `[<lo>, <hi>]; guarantee: <g>; bits: <b>; working_bits: <w>; method: <m>`
     where `<lo>` and `<hi>` are canonical rationals checked against
     `max_integer_bits`, `<g>` is a `Guarantee` keyword (`exact`, `certified`,
     `estimated`, or `heuristic`), `<b>` and `<w>` are positive decimal
     integers, and `<m>` is one of the 19 lowercase ASCII `NumericMethod`
     keywords listed in [Elementary kernel dispatch and method echo](#elementary-kernel-dispatch-and-method-echo)
     (all strictly at most 16 bytes; longest is 13 bytes, verified by
     `all_method_keywords_are_lowercase_ascii_within_16_bytes`). Direct `ball`
     results emit `guarantee: certified; bits: <b>; working_bits: <b>; method: ball`.
   - Field 9 (display-only, exempt from read-back): `<mid> +/- <rad>`.
3. **`complex-ball` (9-field `answer` line, `Answer::ComplexBall`).**
   - Field 6 display grammar (readable back):
     `([<rlo>, <rhi>], [<ilo>, <ihi>]); guarantee: <g>; bits: <b>; working_bits: <w>; method: <m>`
     Always written as a parenthesized pair of intervals (distinct from Rust
     `ComplexBall::fmt`), with the same metadata suffix and 16-byte method
     keyword list as `real-ball`. Direct `ball` results emit
     `guarantee: certified; bits: <b>; working_bits: <b>; method: ball`.
   - Field 9 (display-only, exempt from read-back):
     `(<mid_re> +/- <rad_re>, <mid_im> +/- <rad_im>)` unconditionally even when
     the imaginary interval is `[0, 0]`.
4. **`rounded-real` (8-field `answer` line, `Answer::RoundedReal`).**
   Field 6 display grammar:
   `<v>; bits: <b>; rounding: <r>; relation: <Less|Equal|Greater>`
   where `<v>` is a canonical rational checked against `max_integer_bits`,
   `<b>` is a positive decimal integer, `<r>` is a `Rounding` keyword, and
   `relation` compares the rounded value to the exact input.

### Pure-integer field-9 charging specification

Field 9 is computed in `src/command/numerical.rs` using scratch `Integer`
operations in `src/number.rs` with zero floating-point types or formatting:

- **`10^k` exponentiation.** Computed by binary exponentiation (squaring from
  the least-significant bit of `k`). `k == 0` charges `1` work unit; every
  scratch multiplication charges $W(a) \cdot W(b)$ work units.
- **Intermediate scratch fractions.** Intermediate sums (`lo + hi`), midpoint
  distances (`hi - M`, `M - lo`), and scaled ratios (`A / B`) are kept as
  unreduced exact integer pairs without intermediate GCD reduction.
- **Bit lengths, comparisons, and decimal conversion.** Each `floor_log10`
  call charges `1` work unit for its bit-length estimate; each scratch integer
  comparison charges `1` work unit; decimal string conversion of a scratch
  integer `q` charges $W(q)$ work units. Scratch integers are not checked
  against `max_integer_bits`.
- **Component and output charging order.** For `complex-ball`, the real
  component `(mid_re, rad_re)` is computed completely before the imaginary
  component `(mid_im, rad_im)`. After all integer work charges for the
  component(s) succeed, output bytes are charged in emission order via
  `Context::charge_output` (`mid`, `" +/- "`, `rad`, plus `"("`, `", "`, `")"`
  for `complex-ball`), returning no partial output on any limit, deadline, or
  cancellation error.

Display determinism, byte charging, `ResourceLimit` zero-partial-output,
display-grammar parse-back, and field-9 worked examples are verified by:

- `tests/command.rs::numerical_value_kinds_display_determinism_and_output_bounds`
- `tests/command.rs::numerical_value_kinds_display_grammar_parses_back`
- `tests/command.rs::numerical_field9_worked_examples_and_canonical_grammar`.

## Extractability

The numerical kernel follows the
[provable Rust subset](../../conventions/provable-subset.md): explicit `while`
loops over indices with at most one loop per function (`storage`, `real_power`,
`extrema`, `complex_power`, `sum_series_steps`, `halve`, `square_repeatedly`),
`TrigSeries` driven by `sum_series` with no custom loop in `trig`,
`asin_endpoint` called directly for `lower` and `upper` with no array loop,
non-recursive `atan_unit`/`atan_positive`, `match` on `Ordering`, `Option`, and
`Result` instead of `Ordering` equality or closure combinators, overflow-free
`magnitude` and `floor_div_pos` in place of `i64::unsigned_abs` and
`div_euclid`, bound checks and lossless `as` casts in place of `try_from`, and
exact `Storage` accounting without `div_ceil`. The summation loop
(`sum_series`, `sum_series_steps`) is generic over the enclosure, the bound and
the context, and reaches them only through the traits `Series` and
`SummationContext`. For the series kernels, private functions gather the
conversions of numbers (`integer`, `natural`, `whole`, `half` and `fraction` in
`src/numerical/elementary.rs`) and the construction of errors (`fault` in
`src/numerical.rs`), so that a proof target can cut its boundary at these
functions. The tier A1 evaluation framework (`src/numerical/framework.rs`),
numerical result types (`src/numerical/result.rs`), and single
precision-escalation driver (`src/numerical/driver.rs`) remain outside the
module list below.

The module list of the component checked by the `subset` step of
`cargo xtask check` holds the four numerical kernel modules:

```paths
src/numerical.rs
src/numerical/interval.rs
src/numerical/summer.rs
src/numerical/elementary.rs
```

### Formal specification and requirement coverage

The release 0.3 tier A2 inclusion specification lives under
`verification/Kalyx/{Spec,Statements,SpecTests,Proofs}/Enclosures/` (lane
`enclosures`, budget 900 s in `verification/lanes.json`), covering 14
registered `Prop` statements in `verification/statements.json` and executable
`#guard` specification tests in `Kalyx.SpecTests.Enclosures.Tests`. All
statement-side files of this specification (`Spec`, `Statements`, `SpecTests`)
are `sorry`-free and make no reference to `num-bigint`, `num-rational`, or
machine floating-point types. The statements about the extracted code are in
the [next section](#refinement-of-the-series-summer-and-the-series-kernels);
those of the series kernels name the generated type of `num_bigint::BigInt`.

| Requirement | Release 0.3 A2 coverage | Registered statement(s) / disposition |
| --- | --- | --- |
| `NUM-R01` | Full | `RealEnclosuresAndRounding`, `ArithmeticAndKernelWitnesses` (real enclosures, `InvalidInterval` on reversed bounds, `Dyadic`/`DyadicAt`, outward rounding `RoundsDown`/`RoundsUp`, dyadic grid `gridDown`/`gridUp`). |
| `NUM-R02` | Full | `IntervalArithmeticInclusion`, `ArithmeticAndKernelWitnesses` (inclusion of real interval operations, point-zero `DivisionByZero`, non-point zero straddling as `KernelState.undecided`, `LimitField.exponent` bound on `pow`). |
| `NUM-R03` | Full | `ComplexRectangleInclusion`, `ArithmeticAndKernelWitnesses` (inclusion of complex rectangle operations including `normSq`, `reciprocal`, and `div`, separating point zero from `KernelState.undecided`). |
| `NUM-R04` | Full | `MonotoneKernelsInclusion`, `ArithmeticAndKernelWitnesses` (monotone endpoint-joining inclusion for `exp`, `atan`, `log`, `sqrt`, positive-degree `root`, `asin`, and `acos = pi / 2 - asin`). |
| `NUM-R05` | Full | `SeriesRemainderAndTaylorBounds`, `SummationLoopAndProgress`, `ElementarySeriesContracts`, `SeriesAndAccountingWitnesses` (series remainders, Taylor bounds, `threshold`/`small`, verbatim `maximum` acceptance with no hidden cap, immediate `KernelState.iterationLimit` at `maximum = 0`, progress under vanishing/shrinking tails). |
| `NUM-R06` | Full | `DomainClassificationAndRoot`, `ExpAndDomainOutcomes`, `ArithmeticAndKernelWitnesses` (interval placement trichotomy for `root`, `log`, `asin`/`acos`, and complex `argument`/`log`; `rootOutcome` and lower-before-upper `expOutcome` order). |
| `NUM-R07` | Partial (kernel states only) | `IntervalArithmeticInclusion`, `ComplexRectangleInclusion`, `DomainClassificationAndRoot`, `ExpAndDomainOutcomes`, `SummationLoopAndProgress` (`KernelState.undecided` and `KernelState.iterationLimit`; evaluation-framework assessment and `no_bracket` remain tier A1 / release 0.6). |
| `NUM-R08` | Excluded (tier A1) | Single precision-escalation driver (`src/numerical/driver.rs`) is verified at tier A1 by unit, mutant, and integration tests. |
| `NUM-R09` | Excluded (release 0.5) | Binary splitting is deferred to release 0.5. |
| `NUM-R10` | Full | `KernelAccountingAndCancellation`, `PreValidationAndRollback`, `SeriesAndAccountingWitnesses` (mandatory per-step charges and cancellation polling against `Kalyx.Spec.Context`, zero-work pre-validation before computation, and `FullState.mark`/`FullState.restore` rollback on stops or errors). |
| `NUM-R11` | Full | `EvaluatorErrorBounds`, `SeriesAndAccountingWitnesses` (premise-form geometric, ratio, alternating, bracketing, continued-fraction, and backward/forward recurrence error bounds). |
| `NUM-R12`-`NUM-R17` | Excluded (release 0.5) | Hypergeometric series, start search, method regions/dispatch, and cancellation/method-echo specifications are deferred to release 0.5. |

For the tier A3 refinement of the targets `series-summer` and `series-kernels`
(`ExpSeries`, `LogSeries`, `AtanSeries`, `exp`/`log`/`atan` kernels, `small`, and
`sum_series`), `ElementarySeriesContracts` and `ValuationContract` formulate
the stop-rule equivalence, tail multipliers (`2`, `3`, `2`), remainder shapes,
argument reductions, and Machin's `pi` identity over an abstract rational
valuation without importing `num-bigint` or `num-rational` library models. The
structural `interval-arithmetic` target from the earlier implementation is not
ported.

### Refinement of the series summer and the series kernels

The tier A3 refinement of the series kernels is registered as two proof targets
in `verification/targets.json`, both formal: the 5 statements of `series-summer`
and the 15 of `series-kernels` are proved. All statements of `series-kernels`
but `KernelPremisesSatisfiable` have
[hypotheses about the cut functions](#hypotheses-about-the-cut-functions), which
are not proved. The earlier implementation had one target, `series-summation`,
for both parts.

- `series-summer` covers `sum_series` and `sum_series_steps` of
  `src/numerical/summer.rs` for every series, enclosure, bound and context that
  implement the traits `Series` and `SummationContext`. Its extraction cuts
  nothing and takes no hypothesis about cut code.
- `series-kernels` covers the hooks of `ExpSeries`, `LogSeries` and
  `AtanSeries`, the point kernels, the four functions `RealBall::{exp_run,
  log_run, atan_run, pi_run}`, and what they call in `src/numerical.rs` and
  `src/numerical/summer.rs`: `small`, `power_two`, `floor_log2`, `compare`,
  `magnitude`, `check_precision_bits`, `precision_bits` and the implementation
  of `SummationContext` for `Context`. Its extraction cuts 40 functions and the
  type `Context`, and leaves `num_bigint::BigInt` without a definition. Its start
  points also name `Integer::is_zero`, a function that is cut and not proved: the
  statements name it and the code calls it once, so without this start point an
  edit that removes the call would leave the statements without its declaration.

The two extractions are separate, so no Lean theorem joins them: `sum_series` of
`series-kernels`, at the types of the kernels, and the generic `sum_series` of
`series-summer` are two generated definitions of the same source text. What a
kernel inherits from the summer follows from statements of both targets read
together. The statements, the tests and the proofs of both are in the
directories `SeriesSummer` and `SeriesKernels` of each layer of
`verification/Kalyx/`, in the lane `series` (budget 900 s).

Every statement but two says that its functions return normally, for valid
arguments, which excludes a panic, an overflow and a loop. The one function with
an exception is `halve`, whose `u32` count overflows for an argument that needs
$2^{32}$ halvings; `exp_point` passes none that needs more than 65. The statement
about `floor_log2` is for a positive argument, which a debug assertion of the
function checks. These statements give the result as the chain of its calls:
which function is called, in which order, with which arguments and in which
context, and that an error of a call is returned unchanged with the context that
the call returned. The other two are `KernelInclusion`, which speaks only of
results that were returned and says that they contain the true value, and
`KernelPremisesSatisfiable`, which is not about the code.

| Statement | Hypotheses | Content |
| --- | --- | --- |
| `SummerLoopRefines` | The results of the hooks and the stop rule along a run; the stop rule compares values | The steps follow `summation` and `sumSeries` of `Kalyx.Spec.Enclosures`: the sum that a stop at step $n$ returns holds $n$ candidates, with the tail bound of step $n$. Every sequence of answers of the stop rule is that of some tail values |
| `SummerHaltsPassThrough` | The results of the hooks up to the failing call | A halt of `term`, `tail`, the stop rule, `accumulate` or `advance` is returned unchanged with its context, and no later hook is called |
| `SummerRollbackRefines` | `mark`, `restore` and the summation return normally | `sum_series` restores the mark of its entry after every halt and only then |
| `SummerBoundVerbatim` | none | With `maximum = 0` no hook is called; for every `maximum`, a run whose hooks succeed and that never stops takes exactly `maximum` steps and ends with `IterationLimit` |
| `SummerVectorWitnesses` | none | 14 vectors on an implementation over the rational numbers |
| `StopRuleRefines` | `NumberDelivers`, `ContextReturns`, `WidthBounded` | `small` compares the tail bound with `threshold bits` and stops at equality; `mark`, `restore` and `stops` of `Context` are its own methods and `small` |
| `PowerTwoRefines` | `NumberDelivers`, `ContextReturns`, `WidthBounded` | The size check, the check of the width of `usize`, the charge of $\lvert e \rvert + 1$, and then $2^{e}$ |
| `ExpHooksRefine` | `NumberDelivers`, `BallReturns`, `ContextReturns`, `FaultReturns` | The four hooks of `ExpSeries`, with the charge of 1 in `term`, the divisor $i + 1$, exact for every `usize`, and the tail multiplier 2 |
| `LogHooksRefine` | `NumberDelivers`, `BallReturns`, `FaultReturns` | The four hooks of `LogSeries`, with the divisor $2i + 1$, exact for every `usize`, and the tail multiplier 3 |
| `AtanHooksRefine` | `NumberDelivers`, `BallReturns`, `FaultReturns` | The four hooks of `AtanSeries`, with the divisor $2i + 1$, exact for every `usize`, the tail multiplier 2 and the alternation of signs |
| `EncloseRefines` | `NumberDelivers`, `BallReturns` | The nonnegative and the symmetric remainder, rounded outward once |
| `ReductionLoopsRefine` | `NumberDelivers`, `BallReturns` | `above`; the number of halvings of `halve`, with the overflow of its `u32` count at $2^{32}$ halvings; and the number of squarings of `square_repeatedly` |
| `ExpPointRefines` | `NumberDelivers`, `BallReturns`, `ContextReturns`, `FaultReturns` | `exp_point`: the bound on the argument, the reduction, the series, the squarings and the reciprocal for a negative argument |
| `LogKernelsRefine` | `NumberDelivers`, `BallReturns`, `ContextReturns`, `FaultReturns`, `WidthBounded` | `log_series`, `floor_log2` and `log_point`: the exponent, the reduced argument and the multiple of $\log 2$ |
| `AtanKernelsRefine` | `NumberDelivers`, `BallReturns`, `ContextReturns`, `FaultReturns` | `atan_series`, `atan_unit`, `atan_positive` and `atan_point`: the cases at 0, $1/2$ and 1 |
| `PiRunRefines` | `NumberDelivers`, `BallReturns`, `ContextReturns`, `FaultReturns` | Machin's identity, with the series at $1/5$ before that at $1/239$ |
| `KernelRunsRefine` | `NumberDelivers`, `BallReturns`, `ContextReturns`, `FaultReturns`, `WidthBounded` | `exp_run`, `log_run` and `atan_run`: the order of the precision check, the domain error, `storage_cost`, the charge and the two endpoints |
| `KernelInclusion` | `NumberDelivers`, `BallDelivers`, `WidthBounded` | A successful result of each kernel contains the true value |
| `KernelPremisesSatisfiable` | none | The five groups hold together in a model, and each excludes a wrong function |
| `KernelVectorWitnesses` | `NumberDelivers`, `BallReturns`, `ContextReturns`, `FaultReturns` | 48 vectors on the extracted code |

The statements fix each charge that the code of the target makes itself, with
its amount and its place among the calls. They do not say what a cut function
charges, nor when `Context::charge` polls for cancellation, since both happen
inside cut functions.

#### Hypotheses about the cut functions

`Kalyx.Statements.SeriesKernels.Premises` states the hypotheses in five groups
for any types of integers, rationals, enclosures and contexts, and
`codeOps` applies them to the declarations of the extraction. They are
hypotheses of the statements that name them, not axioms, and they are not
proved: the reasons below come from reading the source. The value of an integer
is given by an arbitrary function `read` from the generated `BigInt` to the
integers, and that of a rational by the values of its numerator and denominator.

- An integer *fits* when its bit length is less than $2^{64}$.
- A rational is *valid* when its denominator is positive, its numerator and
  denominator are coprime, and both fit.
- An enclosure is *valid* when its endpoints are valid and the lower one is at
  most the upper one.

| Group | Functions | Content |
| --- | --- | --- |
| `NumberDelivers` | 22 of `Integer`, `Rational` and the constructors of `src/numerical/elementary.rs` | Normal return; a success is a valid number with the exact value; comparisons and sign tests are true; a successful division shows a nonzero divisor |
| `BallDelivers` | 10 of `RealBall` | `BallReturns`: normal return, valid results, and a state from `divide` and `reciprocal` only when the divisor contains zero. `BallEncloses`: a success contains the true value |
| `ContextReturns` | 7 of `Context` | Normal return; whether the call succeeds is not said |
| `FaultReturns` | `fault` | Normal return of an error of the given kind without a span |
| `WidthBounded` | `Context::check_width_at` again | When it admits an amount for `IntegerBits`, the amount is at most the given width |

Normal return is assumed for all arguments. What a function returns is said only
for valid arguments, except that the integer functions `is_zero`,
`magnitude_u64`, `shl_bits` and `increment` and the values of `whole` and
`power_of_two_unchecked` are exact for all arguments, and that a state from
`divide` is explained for any dividend.
Three things are outside the hypotheses:

- **Exhausted memory**, which ends the process, is not modeled. This includes
  integers of more than $2^{64} - 64$ bits, which need $2^{61}$ bytes: for them
  `BigInt::bits` overflows, although a bit length below $2^{64}$ fits.
- **Injected observers.** Every function that charges returns normally only if
  the `Clock` and the `CancelProbe` of the context do. `MonotonicClock` and
  `CancelFlag` do; kalyx cannot guarantee it for another implementation.
- **The generated constants.** `KernelPremisesSatisfiable` states that some
  types and 40 functions on them meet all five groups at once, in a model that
  returns at least 1, 1/3, their sum and comparison, and their enclosures with
  the sum of these, and that each group excludes a wrong function. The
  generated `BigInt` and `Context` are types without a definition, so for the 40
  declarations over them the hypotheses remain assumptions, and Lean cannot
  prove them.

| Function | Group | Hypothesis | Why the code satisfies it |
| --- | --- | --- | --- |
| `Integer::bits` | `NumberDelivers` | The bit length, for an integer that fits | `BigInt::bits` counts the digits of a magnitude without leading zero digits |
| `Integer::is_zero` | `NumberDelivers` | Whether the value is 0 | `BigInt` keeps a separate sign for zero |
| `Integer::magnitude_u64` | `NumberDelivers` | The absolute value when it is below $2^{64}$, otherwise `None` | `BigUint::to_u64` of the magnitude |
| `Integer::shl_bits` | `NumberDelivers` | The value times $2^s$ | The shift of `BigInt`; the function checks no bound |
| `Integer::increment` | `NumberDelivers` | The value plus 1 | The addition of `BigInt` |
| `Integer::div_rem_rounded` | `NumberDelivers` | For a nonzero divisor and operands that fit, always a success: the quotient truncated toward zero and its remainder | Only a zero divisor is rejected; the division of `BigInt` truncates, and the shift path takes nonnegative operands only |
| `Rational::clone` | `NumberDelivers` | A valid number of the same value | The derived `Clone` |
| `Rational::is_zero` | `NumberDelivers` | Whether the value is 0 | The numerator decides, since the denominator is positive |
| `Rational::is_positive` | `NumberDelivers` | Whether the value is positive | As above |
| `Rational::is_negative` | `NumberDelivers` | Whether the value is negative | As above |
| `Rational::add` | `NumberDelivers` | A success is the exact sum | Every path of `src/number/arithmetic.rs` builds the canonical fraction, whose size `validated` checks |
| `Rational::subtract` | `NumberDelivers` | A success is the exact difference | As for `add` |
| `Rational::multiply` | `NumberDelivers` | A success is the exact product | As for `add` |
| `Rational::divide` | `NumberDelivers` | A success is the exact quotient, and the divisor is not 0 | A zero divisor is `DivisionByZero` before any other step; then as for `multiply` |
| `Rational::compare` | `NumberDelivers` | A success is the order of the values | Each path of the [exact comparison](../numbers/contract.md) decides the order exactly |
| `Rational::abs_unchecked` | `NumberDelivers` | A valid number, the absolute value | Only the sign of the numerator changes |
| `Rational::power_of_two_unchecked` | `NumberDelivers` | $2^{s}$ or $2^{-s}$, valid when $s + 1 \lt 2^{64}$ | One part is a shifted 1 and the other is 1 |
| `integer` | `NumberDelivers` | A valid number, the value of the `i64` | The conversion of `Rational`, with denominator 1 |
| `natural` | `NumberDelivers` | The value of the `u64` | The conversion of `Integer` |
| `whole` | `NumberDelivers` | The value of the integer, valid when it fits | The conversion of `Rational`, with denominator 1 |
| `half` | `NumberDelivers` | A valid number, $1/2$ | `Rational::dyadic_unchecked` of 1 and 1 |
| `fraction` | `NumberDelivers` | A success is the exact quotient, and the denominator is not 0 | `Rational::new` rejects a zero denominator and reduces the fraction |
| `RealBall::from_rational` | `BallDelivers` | A success contains the number | `from_bounds` at two equal endpoints |
| `RealBall::from_bounds` | `BallDelivers` | A success is a valid enclosure whose lower endpoint is at most the first argument and whose upper endpoint is at least the second | Reversed endpoints are `InvalidInterval`; the lower endpoint is rounded down and the upper one up |
| `RealBall::add` | `BallDelivers` | A success contains every sum | The endpoints are added exactly and rounded outward once |
| `RealBall::subtract` | `BallDelivers` | A success contains every difference | The lower endpoint minus the upper one and the converse, rounded outward |
| `RealBall::multiply` | `BallDelivers` | A success contains every product | The least and the greatest of the four products of endpoints, rounded outward |
| `RealBall::divide` | `BallDelivers` | A value contains every quotient, and the divisor excludes 0; a state only when the divisor contains 0 | The reciprocal of the divisor is the only source of a state, and the product follows |
| `RealBall::reciprocal` | `BallDelivers` | A value contains every reciprocal, and the operand excludes 0; a state only when it contains 0 | The point 0 is `DivisionByZero`, another interval that contains 0 is `Undecided`, and otherwise the reciprocal is monotone |
| `RealBall::square` | `BallDelivers` | A success contains every square | The squares of the endpoints, with the lower endpoint 0 when the interval contains 0 |
| `RealBall::negate` | `BallDelivers` | A success contains every negated number | The endpoints are negated and exchanged without rounding |
| `RealBall::storage_cost` | `BallDelivers` | Normal return only | Saturating sums over two endpoints |
| `Context::limits` | `ContextReturns` | Normal return only | It reads a field |
| `Context::charge` | `ContextReturns` | Normal return only | Checked additions; it calls the observers, as stated above |
| `Context::check` | `ContextReturns` | Normal return only | Comparisons with the limits |
| `Context::check_bound_at` | `ContextReturns` | Normal return only | As for `check` |
| `Context::check_width_at` | `ContextReturns`, `WidthBounded` | Normal return, and an admitted amount for `IntegerBits` is at most the width | An amount is admitted only up to the smaller of the width and the limit |
| `Context::mark` | `ContextReturns` | Normal return only | It reads three fields |
| `Context::restore` | `ContextReturns` | Normal return only | A bounded loop over the open frames, with saturating subtractions |
| `fault` | `FaultReturns` | An error of the given kind without a span; nothing on its text | `Error::new` with these arguments |
| `Context` (type) | none | No hypothesis; it occurs only in the types of the functions above | The type holds the injected observers, which the extraction cannot translate |
| `num_bigint::BigInt` (type) | none | No hypothesis; `read` is an arbitrary function on it | A type of a library that the extraction does not translate |

### Generated source mutants of the series targets

Besides the mutants that the two targets register, `cargo xtask formal mutants`
makes small edits of its own, such as another operator or another literal, in
the functions that a target lists in `proves` or `unclosed`. An edit counts as
rejected when an error of its build falls inside a theorem that the obligations
of the target list in `verification/targets.json`. The lists
`verification/mutants/series-summer.json` and
`verification/mutants/series-kernels.json` record the hosted run `51638378830`
on commit `c446a0d401afcbc112c89f07aeb8b090c027fdb4`:

| Target | Generated | Rejected | Listed as survivors | Not translated |
| --- | --- | --- | --- | --- |
| `series-summer` | 6 | 6 | 0 | 0 |
| `series-kernels` | 108 | 77 | 31 | 0 |

The lists come from an earlier version of the tool, which also edited functions
in `unclosed`. For `series-kernels`, 44 more edits were not generated: the text
that an edit replaced was taken from within one line and had to occur only once
in the file, and a line whose whole text occurs elsewhere in the file holds no
such text. The 77 rejected edits say nothing about these 44. All edits of
`precision_bits`, `atan_series`, `atan_point`, `ExpSeries::term`,
`ExpSeries::tail`, `AtanSeries::tail`, `AtanSeries::accumulate`,
`RealBall::divide` and `RealBall::square` are among the 44, so the run says
nothing about these nine functions. Registered mutants edit four of them:
`ExpSeries::term`, `ExpSeries::tail`, `AtanSeries::accumulate` and `atan_point`.

The run says nothing either about the functions whose bodies hold nothing that
the tool edits: 21 of the 45 functions in `proves` of `series-kernels`, such as
`widen`, `enclose` and `LogSeries::term`, 34 of the 46 in `unclosed`, and
`sum_series` in `series-summer`. The tool of that run did not edit the guard of
a `match` arm either, and did not count it. The functions of the two targets
have one, the test for a power of two in `Integer::div_rem_rounded`, which the
extraction cuts, so it does not matter for what the proofs say.

No edit of a function in `proves` survives; for `series-kernels` these are 71
edits in 17 of the 45 functions. The 31 survivors are all in nine functions that
the extraction of `series-kernels` cuts:

| Function | Survivors | Hypotheses |
| --- | --- | --- |
| `Integer::div_rem_rounded` | 13 | `NumberDelivers` |
| `Integer::increment` | 2 | `NumberDelivers` |
| `Integer::shl_bits` | 1 | `NumberDelivers` |
| `Rational::power_of_two_unchecked` | 3 | `NumberDelivers` |
| `Rational::abs_unchecked` | 2 | `NumberDelivers` |
| `half` | 2 | `NumberDelivers` |
| `RealBall::reciprocal` | 1 | `BallDelivers` |
| `Context::check_width_at` | 6 | `ContextReturns`, `WidthBounded` |
| `Context::restore` of `src/context.rs` | 1 | `ContextReturns` |

The generated code declares these functions without a body, so the build passes
whatever the edit. What the statements assume of them is in the
[hypotheses about the cut functions](#hypotheses-about-the-cut-functions), which
are not proved. The reason of each entry gives the hypothesis and what the edit
does to it:

- 25 edits give a function that does not meet its hypothesis.
- 3 edits, all in `Context::check_width_at`, change which amounts are admitted,
  and the function still meets its hypotheses, which only say that it returns
  normally and that an amount admitted for `IntegerBits` is at most the width.
- 3 edits do not change what the function computes.

For a function in `unclosed`, `cargo xtask formal check` accepts only the class
`no-theorem`, so all have it, the last 3 included. Its summary names the nine
functions after "survivors that no theorem covers in". That is said of
`series-kernels`, not of the repository: the formal target `context-budget-core`
proves statements about `Context::check_width_at`.

That target became formal after the commit of this run. Of the 7 methods of
`Context` that `series-kernels` cuts, it lists `charge`, `check`,
`check_bound_at`, `check_width_at` and `limits` in its `proves`
([refinement of the accounting core](../context/contract.md#refinement-of-the-accounting-core));
`mark` and `restore` of `src/context.rs` are in the `proves` of no target. The
`Context::mark` and `Context::restore` in the `proves` of `series-kernels` are
the functions of `src/numerical/summer.rs` that call them. `context-budget-core`
has its own extraction and its own hypotheses, and its statements have not been
compared with `ContextReturns` and `WidthBounded`, so these stay assumptions
here.

`sum_series_steps` is in `unclosed` of `series-kernels` as well, but it is not
cut: the statements about it are those of `series-summer`. Its six edits are
generated for both targets, and the proofs of both reject them.

A rejected edit does not always change what the code computes, since the proofs
follow the text of the extracted code. Three rejected edits do not:
`exponent > 0` and `exponent >= 1` for `exponent >= 0` in `power_two`, since the
two branches agree at the exponent 0, and another shift in the branch of
`step_odd` that is taken when twice the index fits a `u64` and one more does
not, which never happens, since twice the index is even.

## Not yet

| Capability | Planned release | Notes |
| --- | --- | --- |
| Midpoint-radius balls | 0.5 | Deferred to evaluation and admissibility review in release 0.5; release 0.3 uses rational-endpoint enclosures. |
| Binary splitting and hypergeometric series | 0.5 | Deferred to evaluator families in release 0.5. |
| Four numerical evaluator families (asymptotic expansion, recurrences and continued fractions, binary splitting, hypergeometric evaluation) | 0.5 | Deferred to special-function evaluation in release 0.5. |
| Numerical root finding and quadrature (`nroot`, `nquad`, and their 20 tests) | 0.6 | Deferred to release 0.6. |

## Current deviations

None: all numerical kernel modules (`src/numerical.rs`,
`src/numerical/interval.rs`, `src/numerical/summer.rs`, and
`src/numerical/elementary.rs`), evaluation framework, result, and driver modules
(`src/numerical/framework.rs`, `src/numerical/result.rs`, and
`src/numerical/driver.rs`), and their tests follow every rule above with zero
deviations (including method echo on all elementary kernels).
