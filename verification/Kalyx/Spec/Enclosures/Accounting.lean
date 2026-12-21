module

public import Kalyx.Spec.Context.Frames
public import Kalyx.Spec.Enclosures.Series

/-!
# Request-context accounting, pre-validation, and rollback

A2 formal specification of numerical-kernel accounting against
`Kalyx.Spec.Context` (`CoreState` and `FullState`, NUM-R10):
* sequential work charging (`chargeMany`, `charged`), mandatory per-step
  charging and cancellation polling (`StepCharges`, `seriesCharges`,
  `stepsTaken`, `sumSeriesCharged`);
* zero-work pre-validation (`checkPrecisionBits`, `preValidate`, and concrete
  kernel pre-validators for `reciprocal`, `pow`, `root`, `log`, `asin`/`acos`,
  and complex `argument`/`log`) guaranteeing that invalid inputs fail before
  any computation or work charge (`work_used == 0` from an initial context);
* `mark`/`restore` rollback (`sumSeriesWithRollback`) matching `sum_series` in
  `src/numerical/summer.rs`, closing frames and lowering temporary reservations
  opened during a stopped or failed summation while keeping charged work intact.
-/

@[expose] public section

namespace Kalyx.Spec.Enclosures

open Kalyx.Spec.Context
  (CoreState FullState Mark Failure LimitField LimitAmount Observations Storage
   fieldExceeded)

/-! ## Sequential charging and series step accounting (NUM-R10) -/

/-- Executes a list of `(amount, observations)` charges in order on `CoreState`,
stopping at the first context failure. -/
def chargeMany (s : CoreState) : List (Prod Nat Observations) -> Prod (Option Failure) CoreState
  | [] => (none, s)
  | (amount, o) :: rest =>
    match CoreState.charge s amount o with
    | (some f, s') => (some f, s')
    | (none, s') => chargeMany s' rest

/-- Runs `charges` before returning `result`: any context failure supersedes
`result` as `Error.resource f`; otherwise `result` stands. -/
def charged {A : Type} (s : CoreState) (charges : List (Prod Nat Observations))
    (result : Outcome A) : Prod (Outcome A) CoreState :=
  match chargeMany s charges with
  | (some f, s') => (.err (.resource f), s')
  | (none, s') => (result, s')

/-- Charges made by one series step: a mandatory first charge followed by any
further charges of the step. Every step therefore charges at least once and
polls cancellation on its first charge. -/
structure StepCharges where
  first : Prod Nat Observations
  rest : List (Prod Nat Observations)
  deriving DecidableEq, Repr

/-- All charges of a step in execution order. -/
def StepCharges.toList (c : StepCharges) : List (Prod Nat Observations) :=
  c.first :: c.rest

/-- Charges of the first `n` steps of a series in execution order. -/
def seriesCharges (stepCharges : Nat -> StepCharges) : Nat -> List (Prod Nat Observations)
  | 0 => []
  | n + 1 => seriesCharges stepCharges n ++ (stepCharges n).toList

/-- Number of steps executed by a summation: `n + 1` when it stopped at step
`n`, and `maximum` when it settled to `KernelState.iterationLimit`. -/
def stepsTaken (o : Outcome Nat) (maximum : Nat) : Nat :=
  match o with
  | .ok n => n + 1
  | _ => maximum

/-- A series summation under request-context accounting: runs the charges of
every executed step and returns the summation outcome unless a charge fails. -/
def sumSeriesCharged (s : CoreState) (stepCharges : Nat -> StepCharges)
    (tail : Nat -> Rat) (bits maximum : Nat) : Prod (Outcome Nat) CoreState :=
  charged s (seriesCharges stepCharges (stepsTaken (sumSeries tail bits maximum) maximum))
    (sumSeries tail bits maximum)

/-! ## Zero-work pre-validation -/

/-- Precision-bit pre-validation (`check_precision_bits` in `src/numerical.rs`):
rejects `bits = 0` with `Error.outsideDomain` and `bits > maxIntegerBits` with
`LimitField.integerBits`, without charging work or mutating `CoreState`. -/
def checkPrecisionBits (bits : Nat) (s : CoreState) : Option Error :=
  if bits = 0 then some .outsideDomain
  else if s.limits.maxIntegerBits < bits then
    some (.resource (fieldExceeded .integerBits s.limits.maxIntegerBits (.required bits)))
  else none

/-- Runs a zero-work pre-validator `check` before `body`: if `check s` returns
`some e`, fails immediately with `.err e` and returns `s` untouched (zero work
consumed). -/
def preValidate {A : Type} (check : CoreState -> Option Error) (s : CoreState)
    (body : CoreState -> Prod (Outcome A) CoreState) : Prod (Outcome A) CoreState :=
  match check s with
  | some e => (.err e, s)
  | none => body s

/-- Pre-validation of `RealBall::reciprocal` and `RealBall::divide` (on the
divisor `b`): checks `bits`, then rejects exact point zero `[0, 0]` with
`Error.divisionByZero` at zero work. Non-point intervals containing zero pass
pre-validation and later settle to `KernelState.undecided`. -/
def preValidateReciprocal (bits : Nat) (b : Ball) (s : CoreState) : Option Error :=
  match checkPrecisionBits bits s with
  | some e => some e
  | none => if b.isZeroPoint then some .divisionByZero else none

/-- Pre-validation of `RealBall::pow`: checks `bits`, then `|n| <= maxExponent`,
then rejects negative powers of exact point zero `[0, 0]` with
`Error.divisionByZero` at zero work. -/
def preValidatePow (bits : Nat) (n : Int) (b : Ball) (s : CoreState) : Option Error :=
  match checkPrecisionBits bits s with
  | some e => some e
  | none =>
    if s.limits.maxExponent < n.natAbs then
      some (.resource (fieldExceeded .exponent s.limits.maxExponent (.required n.natAbs)))
    else if n < 0 /\ b.isZeroPoint then some .divisionByZero
    else none

/-- Pre-validation of `RealBall::root`: checks `bits`, then `degree = 0`, then
`degree <= maxExponent`, then strictly negative interval `b.hi < 0`, all at
zero work before `storage_cost` or endpoint evaluation. -/
def preValidateRoot (bits degree : Nat) (b : Ball) (s : CoreState) : Option Error :=
  match checkPrecisionBits bits s with
  | some e => some e
  | none =>
    if degree = 0 then some .outsideDomain
    else if s.limits.maxExponent < degree then
      some (.resource (fieldExceeded .exponent s.limits.maxExponent (.required degree)))
    else if b.hi < 0 then some .outsideDomain
    else none

/-- Pre-validation of `RealBall::enclose_log`: checks `bits`, then nonpositive
interval `b.hi <= 0`, at zero work. -/
def preValidateLog (bits : Nat) (b : Ball) (s : CoreState) : Option Error :=
  match checkPrecisionBits bits s with
  | some e => some e
  | none => if b.hi <= 0 then some .outsideDomain else none

/-- Pre-validation of `RealBall::enclose_asin` and `enclose_acos`: checks
`bits`, then intervals wholly outside `[-1, 1]` (`b.hi < -1 \/ 1 < b.lo`), at
zero work. -/
def preValidateUnit (bits : Nat) (b : Ball) (s : CoreState) : Option Error :=
  match checkPrecisionBits bits s with
  | some e => some e
  | none => if b.hi < -1 \/ 1 < b.lo then some .outsideDomain else none

/-- Pre-validation of `ComplexBall::argument` and `ComplexBall::enclose_log`:
checks `bits`, then exact point zero `([0, 0], [0, 0])`, at zero work. -/
def preValidateComplexLog (bits : Nat) (r : Rect) (s : CoreState) : Option Error :=
  match checkPrecisionBits bits s with
  | some e => some e
  | none => if r.isZeroPoint then some .outsideDomain else none

/-! ## Rollback on stop or failure (`Context::mark` / `Context::restore`) -/

/-- Models the `Context::mark` / `Context::restore` guard of `sum_series` in
`src/numerical/summer.rs`: takes `m := FullState.mark s` before running `body`,
keeps the resulting state on `.ok`, and restores `m` on any `.state` (including
`KernelState.iterationLimit`) or `.err`, closing opened frames and lowering
temporary reservations while keeping charged work intact. -/
def sumSeriesWithRollback {A : Type} (s : FullState)
    (body : FullState -> Prod (Outcome A) FullState) : Prod (Outcome A) FullState :=
  let m := FullState.mark s
  let r := body s
  match r.1 with
  | .ok _ => r
  | .state _ => (r.1, FullState.restore r.2 m)
  | .err _ => (r.1, FullState.restore r.2 m)

end Kalyx.Spec.Enclosures

end
