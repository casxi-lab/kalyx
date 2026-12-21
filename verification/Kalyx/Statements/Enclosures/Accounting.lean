module

public import Kalyx.Spec.Enclosures.Accounting

/-!
# Statements about request-context accounting, pre-validation, and rollback

Registered A2 statements covering NUM-R10, zero-work pre-validation, and
`mark`/`restore` rollback:
* `KernelAccountingAndCancellation` (NUM-R10): per-step charging lower bound,
  cancellation polling on every executed step, context validity and work-limit
  preservation, monotonic non-refunded work, preserved limits, and priority of
  context failures over summation outcomes;
* `PreValidationAndRollback` (NUM-R10): zero-work rejection on every invalid
  precision, degree, exponent, point-zero divisor, and strict domain input
  before computation, and `FullState.mark`/`FullState.restore` rollback on
  `KernelState.iterationLimit` or errors while preserving charged work and
  `FullState.Valid`.
-/

@[expose] public section

namespace Kalyx.Statements.Enclosures

open Kalyx.Spec.Context
  (CoreState FullState Limits Failure LimitField LimitAmount Observations
   FrameEntry fieldExceeded)
open Kalyx.Spec.Enclosures

/-- NUM-R10: mandatory per-step charges, cancellation polling in every executed
step, `CoreState.Valid` and `maxWork` preservation, non-decreasing work,
unchanged limits, zero-bound zero-charge immediate `KernelState.iterationLimit`,
and context-failure precedence over summation outcomes. -/
def KernelAccountingAndCancellation : Prop :=
  (forall (stepCharges : Nat -> StepCharges) (n : Nat),
    n <= (seriesCharges stepCharges n).length) /\
  (forall (stepCharges : Nat -> StepCharges) (n i : Nat),
    i < n -> List.Mem (stepCharges i).first (seriesCharges stepCharges n)) /\
  (forall (s : CoreState) (charges : List (Prod Nat Observations))
    (c : Prod Nat Observations),
    List.Mem c charges -> c.2.cancelled = true ->
    exists f, (chargeMany s charges).1 = some f) /\
  (forall (tail : Nat -> Rat) (bits maximum : Nat),
    stepsTaken (sumSeries tail bits maximum) maximum <= maximum) /\
  (forall (A : Type) (s : CoreState) (charges : List (Prod Nat Observations))
    (result : Outcome A),
    (forall f : Failure, (chargeMany s charges).1 = some f ->
      (charged s charges result).1 = .err (.resource f)) /\
    ((chargeMany s charges).1 = none ->
      (charged s charges result).1 = result) /\
    (s.Valid -> (charged s charges result).2.Valid /\
      (charged s charges result).2.work <= s.limits.maxWork) /\
    ((charged s charges result).2.limits = s.limits)) /\
  (forall (s : CoreState) (charges : List (Prod Nat Observations)),
    s.work <= (chargeMany s charges).2.work) /\
  (forall (s : CoreState) (stepCharges : Nat -> StepCharges)
    (tail : Nat -> Rat) (bits maximum n : Nat),
    sumSeries tail bits maximum = .ok n ->
    (chargeMany s (seriesCharges stepCharges (n + 1))).1 = none ->
    (sumSeriesCharged s stepCharges tail bits maximum).1 = .ok n) /\
  (forall (s : CoreState) (stepCharges : Nat -> StepCharges)
    (tail : Nat -> Rat) (bits maximum : Nat),
    sumSeries tail bits maximum = .state .iterationLimit ->
    (chargeMany s (seriesCharges stepCharges maximum)).1 = none ->
    (sumSeriesCharged s stepCharges tail bits maximum).1 = .state .iterationLimit) /\
  (forall (s : CoreState) (stepCharges : Nat -> StepCharges)
    (tail : Nat -> Rat) (bits : Nat),
    sumSeriesCharged s stepCharges tail bits 0 = (.state .iterationLimit, s)) /\
  (forall (s : CoreState) (stepCharges : Nat -> StepCharges)
    (tail : Nat -> Rat) (bits maximum : Nat) (f : Failure),
    (chargeMany s (seriesCharges stepCharges
      (stepsTaken (sumSeries tail bits maximum) maximum))).1 = some f ->
    (sumSeriesCharged s stepCharges tail bits maximum).1 = .err (.resource f)) /\
  (forall (s : CoreState) (stepCharges : Nat -> StepCharges)
    (tail : Nat -> Rat) (bits maximum i : Nat),
    i < stepsTaken (sumSeries tail bits maximum) maximum ->
    (stepCharges i).first.2.cancelled = true ->
    exists f, (sumSeriesCharged s stepCharges tail bits maximum).1 = .err (.resource f))

/-- Zero-work pre-validation and `mark`/`restore` rollback:
1. Any pre-validation rejection returns `(.err e, s)` without touching
   `s.work` (so work remains `0` from `CoreState.initial`), covering illegal
   `bits`, excessive `bits`, invalid root degree, excessive exponents,
   point-zero divisors, and strictly out-of-domain real and complex inputs.
2. `sumSeriesWithRollback` keeps the resulting state on `.ok`, and on any
   `.state` (including `KernelState.iterationLimit`) or `.err` invokes
   `FullState.restore`, closing every frame opened since `mark`, lowering
   `temporaries` to at most the marked values, retaining charged `work`, and
   preserving `FullState.Valid`. -/
def PreValidationAndRollback : Prop :=
  (forall (A : Type) (check : CoreState -> Option Error) (s : CoreState)
    (body : CoreState -> Prod (Outcome A) CoreState) (e : Error),
    check s = some e ->
    preValidate check s body = (.err e, s) /\ (preValidate check s body).2.work = s.work) /\
  (forall (A : Type) (check : CoreState -> Option Error) (l : Limits) (hd : Bool)
    (body : CoreState -> Prod (Outcome A) CoreState) (e : Error),
    check (CoreState.initial l hd) = some e ->
    (preValidate check (CoreState.initial l hd) body).1 = .err e /\
    (preValidate check (CoreState.initial l hd) body).2.work = 0) /\
  (forall (s : CoreState) (bits : Nat),
    checkPrecisionBits 0 s = some .outsideDomain /\
    (s.limits.maxIntegerBits < bits ->
      checkPrecisionBits bits s =
        some (.resource (fieldExceeded .integerBits s.limits.maxIntegerBits (.required bits))))) /\
  (forall (s : CoreState) (bits : Nat),
    0 < bits -> bits <= s.limits.maxIntegerBits ->
    preValidateReciprocal bits (Ball.point 0) s = some .divisionByZero /\
    (forall n : Int, s.limits.maxExponent < n.natAbs -> forall b : Ball,
      preValidatePow bits n b s =
        some (.resource (fieldExceeded .exponent s.limits.maxExponent (.required n.natAbs)))) /\
    (forall n : Int, n < 0 -> n.natAbs <= s.limits.maxExponent ->
      preValidatePow bits n (Ball.point 0) s = some .divisionByZero) /\
    (forall b : Ball, preValidateRoot bits 0 b s = some .outsideDomain) /\
    (forall (degree : Nat) (b : Ball),
      0 < degree -> s.limits.maxExponent < degree ->
      preValidateRoot bits degree b s =
        some (.resource (fieldExceeded .exponent s.limits.maxExponent (.required degree)))) /\
    (forall (degree : Nat) (b : Ball),
      0 < degree -> degree <= s.limits.maxExponent -> b.hi < 0 ->
      preValidateRoot bits degree b s = some .outsideDomain) /\
    (forall b : Ball, b.hi <= 0 -> preValidateLog bits b s = some .outsideDomain) /\
    (forall b : Ball, b.hi < -1 \/ 1 < b.lo -> preValidateUnit bits b s = some .outsideDomain) /\
    preValidateComplexLog bits (Rect.point 0 0) s = some .outsideDomain) /\
  (forall (A : Type) (s : FullState) (body : FullState -> Prod (Outcome A) FullState)
    (v : A),
    (body s).1 = .ok v -> sumSeriesWithRollback s body = body s) /\
  (forall (A : Type) (s : FullState) (body : FullState -> Prod (Outcome A) FullState),
    (forall v, Ne (body s).1 (.ok v)) ->
    (sumSeriesWithRollback s body).1 = (body s).1 /\
    (sumSeriesWithRollback s body).2 = FullState.restore (body s).2 (FullState.mark s) /\
    (sumSeriesWithRollback s body).2.core.work = (body s).2.core.work /\
    ((body s).2.Valid -> FullState.MarkConsistent (body s).2 (FullState.mark s) ->
      (sumSeriesWithRollback s body).2.Valid /\
      (forall e : FrameEntry,
        List.Mem e (sumSeriesWithRollback s body).2.frames -> e.generation < s.entered) /\
      (sumSeriesWithRollback s body).2.core.temporaries.nodes <= s.core.temporaries.nodes /\
      (sumSeriesWithRollback s body).2.core.temporaries.bytes <= s.core.temporaries.bytes))

end Kalyx.Statements.Enclosures

end
