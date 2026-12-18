# Numerical kernel

This contract states the extractability module list and core rules for the
crate-internal numerical kernel (`src/numerical.rs`,
`src/numerical/interval.rs`, and `src/numerical/summer.rs`). The
[architecture](../../architecture.md#later-foundations) places the numerical
kernel in release 0.3 at tier A2 for inclusion (with a planned tier A3 upgrade
for the series summer), the [context contract](../context/contract.md) states
limits, storage accounting, and charging, and the
[errors contract](../errors/contract.md) states `Settled`, `MathState`, `Cap`,
`Halt`, and `Run`.

**Status.** Crate-internal foundation (`pub(crate) mod numerical;`) covering
exact dyadic rounding (`Rounding`, `RoundedReal`, `round_rational`), precision
configuration (`Precision`), rational-endpoint real and complex enclosures
(`RealBall`, `ComplexBall`), and the shared series summer (`Series`,
`PartialSum`, `sum_series`, `small`). Elementary kernels and the public
evaluation framework follow in subsequent changes of release 0.3.

## Core rules

- **Validation order.** Illegal precision (`bits == 0`), precision exceeding
  `max_integer_bits`, out-of-domain tolerances or guard-bit ranges, exponents
  exceeding `max_exponent`, and point-zero divisors are rejected before any
  work is charged.
- **Undecided is a state.** `RealBall::reciprocal`, `RealBall::divide`,
  `RealBall::pow`, `ComplexBall::reciprocal`, `ComplexBall::divide`, and
  `ComplexBall::pow` return `Result<Settled<_>>`. Dividing by a point zero
  returns `FaultKind::DivisionByZero`; dividing by a non-point enclosure that
  contains zero settles to `Settled::State(MathState::Undecided)`.
- **Iteration caps and rollback.** `Precision::new`,
  `Precision::with_max_iterations`, and `sum_series` accept the caller's
  iteration bound verbatim without clamping to 4,096 or checking it against
  `max_nodes`. Reaching the iteration bound stops with
  `Halt::Stop(MathState::IterationLimit, Cap::ElementarySeries)`. On any stop
  or error, `sum_series` restores frames and temporary reservations via
  `Context::mark` and `Context::restore`.
- **Structured limits.** All resource limits report fields of `LimitField`
  (`IntegerBits`, `Exponent`, `Nodes`, `StorageBytes`, `Work`) without
  introducing any `LimitId::Parameter` checks.

## Extractability

The numerical kernel follows the
[provable Rust subset](../../conventions/provable-subset.md): explicit `while`
loops over indices with at most one loop per function, `match` on `Ordering`,
`Option`, and `Result` instead of `Ordering` equality or closure combinators,
overflow-free `magnitude` in place of `i64::unsigned_abs`, bound checks and
lossless `as` casts in place of `try_from`, and exact `Storage` accounting
without `div_ceil`.

The module list of the component checked by the `subset` step of
`cargo xtask check` holds the numerical kernel modules:

```paths
src/numerical.rs
src/numerical
```

## Current deviations

None for the modules in place: exact dyadic rounding, interval arithmetic, and
series summation follow every rule above.
