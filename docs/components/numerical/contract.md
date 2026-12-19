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
framework, single precision-escalation driver, offline reference fixtures,
and numerical commands follow in release 0.3 under the planned rules below.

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

## Planned release 0.3 evaluation framework and precision driver

The evaluation framework, numerical result types, single precision-escalation
driver, offline reference fixtures, and numerical commands (`precision`,
`ball`, `round`, `approx`) are planned for release 0.3 at tier A1 (tested with
a written contract, outside the provable Rust subset `paths` block below).

### Single precision-escalation driver

The crate contains strictly one precision-escalation loop, verified
mechanically by a structural check:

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

### Caller usage patterns and forward obligation

1. **Release 0.3 `approximate` (sole production caller in release 0.3,
   verified mechanically to have call-site count = 1).** Passes shared
   `&mut Context` and `Precision` to `escalate_precision`. At each `bits`
   attempt, evaluates the expression enclosure (`Result<Settled<ComplexBall>>`):
   on `Settled::Value(ball)`, the convergence assessor checks tolerances and
   returns `AttemptOutcome::Done(result)` if converged or
   `AttemptOutcome::Retry(not_converged_result)` if precision is insufficient;
   on `Settled::State(MathState::Undecided)`, returns
   `AttemptOutcome::Retry(undecided_result)`; on
   `Settled::State(MathState::IterationLimit)`, returns
   `AttemptOutcome::Stop { state: MathState::IterationLimit, fallback: None }`
   without escalating.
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
5. **Forward obligation.** Release 0.6 numerical matrix verification,
   initial-value problems, fitting, and optimization routines MUST reuse
   `escalate_precision` whenever they escalate working precision and MUST NOT
   introduce a separate precision-escalation loop.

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

### Specification backlog and mutant disposition

Four open items carried from the earlier numerical-evaluation specification
(`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78`) are partitioned across
releases without ambiguity:

| Earlier open item | Target release | Disposition |
| --- | --- | --- |
| Nine uncovered obligations `(1)`-`(9)` | `0.3` / `0.5` / `0.6` | `(1)` `round_rational`/comparison rounding and `DyadicAt`, `(2)` `exp`/`log`/`atan` series and alternating preconditions, `(3)` `sin`/`cos` `2*pi` reduction, `[-1, 1]` clamping, and `tan` undecidedness, `(4)` complex reciprocal and complex branch enclosures, `(5)` two-component complex assessment and `correct_rounding`, and `(8)` elementary-kernel charging and bit clamping belong to release **0.3** (A2 inclusion specification, `series-summation` A3 refinement, and A1 evaluation tests). `(6)` `no_bracket` and root brackets belong to release **0.6** (`iterations`/`working_bits` echo is tested at tier A1 in 0.3). `(7)` binary-splitting budgets, `(8)` hypergeometric charging instantiations, and `(9)` hypergeometric/dispatch/shortcut clauses belong to release **0.5**. |
| Hypergeometric witness starting point (`N = 0`) and over-strong starting-point quantification | `0.5` | Deferred to the next specification revision when hypergeometric evaluation is ported; release 0.3 does not introduce hypergeometric specification modules. |
| Hypergeometric evaluator model charging and final outward rounding | `0.5` | Modeled together with zero deviations when the hypergeometric evaluator is ported in release 0.5. |
| Three framework-level mutants (`insufficient-precision-as-error`, `negative-tolerance-accepted`, `guard-sequence-not-increasing`) | `0.3` (tier A1) | Explicitly removed from the `series-summation` A3 mutant list (they belong to assessment, `Precision::with_tolerances`, and the guard-bit loop) and covered by three explicit tier A1 negative tests in the release 0.3 evaluation framework; re-attached to a proof target only if the framework is ever upgraded to tier A3. |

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
exact `Storage` accounting without `div_ceil`. The planned evaluation framework
and single precision driver (`escalate_precision`) are tier A1 and remain
outside the module list below.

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
