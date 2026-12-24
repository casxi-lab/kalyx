module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
public import Kalyx.Spec.Enclosures.Kernels

/-!
# The series contract, summation loop, and elementary series kernels

A2 formal specification of:
* the series enclosure contract (`Ball.ofRadius`, `Remainder`, `Remainder.ball`,
  `Ball.enclose`, NUM-R05);
* the summation loop and stop rule (`threshold`, `small`, `summation`,
  `sumSeries`, NUM-R05), accepting every caller iteration bound `maximum : Nat`
  verbatim with no node-limit or fixed-constant clamp and settling to
  `Outcome.state KernelState.iterationLimit` when `maximum` steps do not reach
  the stop threshold;
* the elementary `Series` kernel contracts (`ExpSeries`, `LogSeries`,
  `AtanSeries`, and Machin's `pi` reduction) needed by downstream
  `series-summation` refinement without any `num-*` library dependencies.
-/

@[expose] public section

namespace Kalyx.Spec.Enclosures

/-! ## Radius intervals and remainder shapes (NUM-R05) -/

/-- Closed interval `[s - t, s + t]` of nonnegative radius `t` around `s`. -/
def Ball.ofRadius (s t : Rat) (ht : 0 <= t) : Ball :=
  Ball.mk (s - t) (s + t) (by linarith)

/-- Shape of a truncated series remainder bound `t >= 0`: `[0, t]` for a
series of nonnegative terms (`nonnegative`) or `[-t, t]` otherwise
(`symmetric`). -/
inductive Remainder where
  | nonnegative
  | symmetric
  deriving DecidableEq, Repr

/-- Lower endpoint of the remainder interval of bound `t`. -/
def Remainder.lower : Remainder -> Rat -> Rat
  | .nonnegative, _ => 0
  | .symmetric, t => -t

/-- Remainder interval `[0, t]` or `[-t, t]` for `0 <= t`. -/
def Remainder.ball (r : Remainder) (t : Rat) (ht : 0 <= t) : Ball :=
  Ball.mk (r.lower t) t (by
    cases r with
    | nonnegative => exact ht
    | symmetric => simp only [Remainder.lower]; linarith)

/-- Final unrounded series enclosure (`enclose` in `src/numerical/elementary.rs`):
adds the remainder interval `[0, t]` or `[-t, t]` to the partial-sum interval. -/
def Ball.enclose (s : Ball) (t : Rat) (ht : 0 <= t) (r : Remainder) : Ball :=
  s.add (r.ball t ht)

/-! ## The summation loop (NUM-R05) -/

/-- Stop threshold `2 ^ (-(bits) - 4)` of a series at working precision `bits`. -/
def threshold (bits : Nat) : Rat :=
  (2 : Rat) ^ (-(bits : Int) - 3)

/-- Stop rule (`small` in `src/numerical/summer.rs`): holds when the tail
bound `q` is at most `threshold bits` (inclusive `<=`, not strict `<`). -/
def small (q : Rat) (bits : Nat) : Bool :=
  decide (q <= threshold bits)

/-- Summation loop: `tail n` is the caller's bound on the remainder of the
partial sum held before step `n`. With `fuel` steps remaining from step `n`,
stops at the first step with `tail n <= t`, or settles to
`Outcome.state KernelState.iterationLimit` when `fuel` reaches `0`. -/
def summation (tail : Nat -> Rat) (t : Rat) : Nat -> Nat -> Outcome Nat
  | 0, _ => .state .iterationLimit
  | fuel + 1, n => if tail n <= t then .ok n else summation tail t fuel (n + 1)

/-- Series summation at `bits` with caller iteration bound `maximum : Nat`,
accepted verbatim with no node-limit or implementation-constant cap. A bound
of `0` settles immediately to `Outcome.state KernelState.iterationLimit`. -/
def sumSeries (tail : Nat -> Rat) (bits maximum : Nat) : Outcome Nat :=
  summation tail (threshold bits) maximum 0

/-! ## Elementary series contracts (`series-summation` boundary)

Pure mathematical models of the three `Series` implementations (`ExpSeries`,
`LogSeries`, `AtanSeries`) and the argument reductions of `exp_point`,
`log_point`, `atan_point`, and `pi_run` in `src/numerical/elementary.rs`.
Downstream refinement relates the extracted Rust hooks to these contracts via
an abstract rational valuation, keeping the refinement boundary independent of
`num-bigint` and `num-rational` library internals. -/

/-- The three elementary `Series` implementations covered by the
`series-summation` refinement target. -/
inductive ElementarySeriesKind where
  | expSeries
  | logSeries
  | atanSeries
  deriving DecidableEq, Repr

/-- Tail-bound multiplier applied to the upper endpoint of the candidate term
by each elementary `Series` implementation (`ExpSeries`: 2, `LogSeries`: 3,
`AtanSeries`: 2). -/
def tailMultiplier : ElementarySeriesKind -> Rat
  | .expSeries => 2
  | .logSeries => 3
  | .atanSeries => 2

/-- Remainder shape attached by `enclose` for each elementary series
(`ExpSeries` and `LogSeries` are nonnegative; `AtanSeries` is symmetric). -/
def seriesRemainder : ElementarySeriesKind -> Remainder
  | .expSeries => .nonnegative
  | .logSeries => .nonnegative
  | .atanSeries => .symmetric

/-- Whether step `index` subtracts the candidate term rather than adding it:
only odd steps of `AtanSeries` subtract (`index % 2 = 1`). -/
def subtractsAtStep : ElementarySeriesKind -> Nat -> Bool
  | .expSeries, _ => false
  | .logSeries, _ => false
  | .atanSeries, index => index % 2 == 1

/-- Divisor of step `index` in each elementary series: `index + 1` for
`ExpSeries`, and `2 * index + 1` for `LogSeries` and `AtanSeries`. -/
def stepDivisor : ElementarySeriesKind -> Nat -> Nat
  | .expSeries, index => index + 1
  | .logSeries, index => 2 * index + 1
  | .atanSeries, index => 2 * index + 1

/-- Exact `k`-th term of the exponential Taylor series `x ^ k / k!`. -/
noncomputable def expSeriesTerm (x : Real) (k : Nat) : Real :=
  x ^ k / (Nat.factorial k : Real)

/-- Exact `k`-th term of the logarithm series `2 * z ^ (2k + 1) / (2k + 1)`. -/
noncomputable def logSeriesTerm (z : Real) (k : Nat) : Real :=
  2 * (z ^ (2 * k + 1) / (2 * (k : Real) + 1))

/-- Exact `k`-th magnitude term of the arctangent series `x ^ (2k + 1) / (2k + 1)`. -/
noncomputable def atanSeriesTerm (x : Real) (k : Nat) : Real :=
  x ^ (2 * k + 1) / (2 * (k : Real) + 1)

/-- Reduction of `m` in `[1, 2)` to `z = (m - 1) / (m + 1)` in `[0, 1 / 3)`
used by `log_point`. -/
def logAtanhArg (m : Rat) : Rat :=
  (m - 1) / (m + 1)

/-- Argument reduction of `q` in `(1 / 2, 1]` to `(q - 1) / (q + 1)` used by
`atan_unit`. -/
def atanUnitArg (q : Rat) : Rat :=
  (q - 1) / (q + 1)

/-- Exact Machin formula `16 * atan(1 / 5) - 4 * atan(1 / 239)` used by
`RealBall::pi_run`. -/
noncomputable def machinPi : Real :=
  16 * Real.arctan (1 / 5 : Real) - 4 * Real.arctan (1 / 239 : Real)

/-- Abstract valuation contract connecting an extracted series summer over an
opaque rational type `Q` to `threshold` and `sumSeries`, without referencing
`num-bigint` or `num-rational` types. -/
structure ValuationContract (Q : Type) where
  val : Q -> Rat
  cmp : Q -> Q -> Ordering
  cmp_sound : forall a b, cmp a b = compare (val a) (val b)

/-- Stop predicate induced by a `ValuationContract` against an opaque
threshold value `t` representing `threshold bits`. -/
def ValuationContract.small {Q : Type} (vc : ValuationContract Q) (q t : Q) : Bool :=
  match vc.cmp q t with
  | .gt => false
  | .lt | .eq => true

end Kalyx.Spec.Enclosures

end
