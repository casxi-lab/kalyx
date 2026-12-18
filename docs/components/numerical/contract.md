# Numerical kernel

This contract states the extractability module list, core rules, charging
formulas, and deferred scope for the crate-internal numerical kernel
(`src/numerical.rs`, `src/numerical/interval.rs`, `src/numerical/summer.rs`,
and `src/numerical/elementary.rs`). The
[architecture](../../architecture.md#later-foundations) places the numerical
kernel in release 0.3 at tier A2 for inclusion (with a planned tier A3 upgrade
for the series summer), the [context contract](../context/contract.md) states
limits, storage accounting, and charging, and the
[errors contract](../errors/contract.md) states `Settled`, `MathState`, `Cap`,
`Halt`, and `Run`.

**Status.** Crate-internal foundation (`pub(crate) mod numerical;`) covering
exact dyadic rounding (`Rounding`, `RoundedReal`, `round_rational`), precision
configuration (`Precision`), rational-endpoint real and complex enclosures
(`RealBall`, `ComplexBall`), the shared series summer (`Series`, `PartialSum`,
`sum_series`, `small`), and elementary real and complex enclosure kernels
(`RealBall::{root, pi, enclose_exp, enclose_log, enclose_atan, enclose_asin,
enclose_acos, enclose_sin, enclose_cos, enclose_tan}` and
`ComplexBall::{abs, argument, root, power, enclose_exp, enclose_log,
enclose_sin, enclose_cos, enclose_tan}`). The public numerical evaluation
framework, single precision driver, and command entries follow in the next
change of release 0.3.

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
- **Iteration caps and rollback.** `Precision::new`,
  `Precision::with_max_iterations`, `sum_series`, and all elementary series
  kernels accept the caller's iteration bound verbatim without clamping to
  `4,096`, checking against `max_nodes`, or enforcing a hidden implementation
  cap. Reaching the iteration bound stops with
  `Halt::Stop(MathState::IterationLimit, Cap::ElementarySeries)`, which
  `settle` maps to `Settled::State(MathState::IterationLimit)`. On any stop or
  error, `sum_series` restores open frames and temporary reservations via
  `Context::mark` and `Context::restore`. Iteration-bound and rollback tests:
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
- **Structured limits.** Every resource limit in the numerical kernel reports a
  field of `LimitField` (`IntegerBits`, `Exponent`, `Nodes`, `StorageBytes`,
  `Work`) with zero `LimitId::Parameter` checks. Machine-width bounds report
  the dominating field (`IntegerBits` or `Exponent`) with the effective allowed
  value.
- **No machine floating point.** `RealBall::from_f64` is omitted; rational
  enclosures are constructed from exact `Rational` values only. The 13
  crate-internal wrapper methods whose names would otherwise match platform
  math library functions use the `enclose_` prefix (`enclose_exp`,
  `enclose_log`, `enclose_atan`, `enclose_asin`, `enclose_acos`, `enclose_sin`,
  `enclose_cos`, `enclose_tan` on `RealBall`; `enclose_exp`, `enclose_log`,
  `enclose_sin`, `enclose_cos`, `enclose_tan` on `ComplexBall`) so the source
  guard continues to reject every platform math call without exceptions.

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
| `RealBall` / `ComplexBall` interval arithmetic | Operand `storage_cost`, underlying `Rational` charges (`1` for add/subtract/compare, `W(x) * W(y)` for multiply/divide), and outward rounding via `from_bounds`. Binary powering `pow` charges `1` unit per exponent bit plus the step multiplications and squarings. |
| `small(tail, bits)` (series stop rule) | `power_two(-(bits) - 4)` (`bits + 5` units) + `compare` (`1` unit) = `bits + 6` units per series step. |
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
exact `Storage` accounting without `div_ceil`.

The module list of the component checked by the `subset` step of
`cargo xtask check` holds all numerical kernel modules:

```paths
src/numerical.rs
src/numerical
```

## Not yet

| Capability | Planned release | Notes |
| --- | --- | --- |
| Public numerical evaluation framework, single precision driver, and commands (`precision`, `ball`, `round`, `approx`) | 0.3 | Next change of release 0.3; owns `InsufficientPrecision` reporting and method echo. |
| Midpoint-radius balls | 0.5 | Deferred to evaluation and admissibility review in release 0.5; release 0.3 uses rational-endpoint enclosures. |
| Binary splitting and hypergeometric series | 0.5 | Deferred to evaluator families in release 0.5. |
| Four numerical evaluator families (asymptotic expansion, recurrences and continued fractions, binary splitting, hypergeometric evaluation) | 0.5 | Deferred to special-function evaluation in release 0.5. |
| Numerical root finding and quadrature (`nroot`, `nquad`, and their 20 tests) | 0.6 | Deferred to release 0.6. |

## Current deviations

None: all numerical kernel modules (`src/numerical.rs`,
`src/numerical/interval.rs`, `src/numerical/summer.rs`, and
`src/numerical/elementary.rs`) and their tests follow every rule above.
