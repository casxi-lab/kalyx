module

public import Kalyx.Spec.Enclosures.Accounting

/-!
# Statements about concrete enclosure, series, and accounting witnesses

Registered A2 witness statements instantiating the real/complex enclosure,
domain, series, evaluator error-bound, verbatim iteration-bound, and
request-context accounting specifications on concrete rational and real values.
-/

@[expose] public section

namespace Kalyx.Statements.Enclosures

open Kalyx.Spec.Context
  (CoreState Limits LimitField LimitAmount Observations fieldExceeded)
open Kalyx.Spec.Enclosures

/-- Concrete witnesses for dyadic rounding, real interval arithmetic, complex
rectangle multiplication, `sqrt(2)` monotone-kernel bracketing, domain
placements, and `expOutcome` lower-before-upper ordering. -/
def ArithmeticAndKernelWitnesses : Prop :=
  DyadicAt 8 (181 / 128) /\
  gridDown 7 (1 / 3) = 21 / 64 /\
  ((Ball.mul (Ball.mk (-3 / 2) (5 / 4) (by norm_num))
      (Ball.mk (1 / 4) (5 / 2) (by norm_num))).lo = -15 / 4 /\
    (Ball.mul (Ball.mk (-3 / 2) (5 / 4) (by norm_num))
      (Ball.mk (1 / 4) (5 / 2) (by norm_num))).hi = 25 / 8) /\
  (Ball.reciprocal (Ball.mk (-3 / 2) (5 / 4) (by norm_num)) = .state .undecided /\
    Ball.reciprocal (Ball.mk (1 / 4) (5 / 2) (by norm_num)) =
      .ok (Ball.mk (2 / 5) 4 (by norm_num))) /\
  ((Ball.square (Ball.mk (-3 / 2) (5 / 4) (by norm_num))).lo = 0 /\
    (Ball.square (Ball.mk (-3 / 2) (5 / 4) (by norm_num))).hi = 9 / 4) /\
  ((Rect.mul (Rect.point 1 2) (Rect.point 3 (-1))).re.lo = 5 /\
    (Rect.mul (Rect.point 1 2) (Rect.point 3 (-1))).re.hi = 5 /\
    (Rect.mul (Rect.point 1 2) (Rect.point 3 (-1))).im.lo = 5 /\
    (Rect.mul (Rect.point 1 2) (Rect.point 3 (-1))).im.hi = 5) /\
  KernelResult Real.sqrt (Ball.point 2) (Ball.mk (181 / 128) (91 / 64) (by norm_num)) /\
  (rootPlacement (Ball.mk (-2) (-1) (by norm_num)) = .outside /\
    rootPlacement (Ball.mk (-1) 1 (by norm_num)) = .straddling /\
    logPlacement (Ball.mk (-2) (-1) (by norm_num)) = .outside /\
    logPlacement (Ball.mk (-1) 1 (by norm_num)) = .straddling /\
    asinPlacement (Ball.mk 2 3 (by norm_num)) = .outside /\
    asinPlacement (Ball.mk (1 / 2) 2 (by norm_num)) = .straddling /\
    logPlacement (Ball.mk 1 2 (by norm_num)) = .inside) /\
  (expOutcome 64 (Ball.point 100) (.ok (Ball.point 1)) (.ok (Ball.point 1)) =
      .err (.resource (fieldExceeded .integerBits 64 (.required 100))) /\
    expOutcome 64 (Ball.mk 1 65 (by norm_num)) (.state .iterationLimit) (.ok (Ball.point 1)) =
      .state .iterationLimit /\
    expOutcome 64 (Ball.mk 1 65 (by norm_num)) (.ok (Ball.point 2)) (.ok (Ball.point 1)) =
      .err (.resource (fieldExceeded .integerBits 64 (.required 65))) /\
    expOutcome 64 (Ball.mk 1 2 (by norm_num)) (.ok (Ball.point 2)) (.state .iterationLimit) =
      .state .iterationLimit /\
    expOutcome 64 (Ball.mk 0 1 (by norm_num)) (.ok (Ball.point 1))
      (.ok (Ball.mk 2 3 (by norm_num))) = .ok (Ball.mk 1 3 (by norm_num)) /\
    (forall x : Real, (Ball.mk 0 1 (by norm_num)).Mem x ->
      (Ball.mk 1 3 (by norm_num)).Mem (Real.exp x)))

/-- Helper limits with `maxWork := w` and zero for all other fields, used in
the concrete accounting witnesses. -/
def workLimits (w : Nat) : Limits :=
  { Limits.default with maxWork := w }

/-- Concrete witnesses for series remainders, `exp 1` and `log 2` Taylor
enclosures, geometric/ratio/alternating evaluator bounds, summation stopping
and verbatim `maximum` acceptance (including `5000` and `1518500250`), and
charged series work/cancellation accounting. -/
def SeriesAndAccountingWitnesses : Prop :=
  (((Ball.point (15 / 16)).add
      (Remainder.nonnegative.ball (1 / 16) (by norm_num))).Mem 1 /\
    (Remainder.symmetric.ball (1 / 16) (by norm_num)).lo = -(1 / 16)) /\
  (Ball.ofRadius (8 / 3) (5 / 96) (by norm_num)).Mem (Real.exp 1) /\
  (Ball.ofRadius (5 / 8) (1 / 4) (by norm_num)).Mem (Real.log 2) /\
  (0 <= (2 : Real) - (Finset.range 4).sum (fun k => (1 / 2 : Real) ^ k) /\
    (2 : Real) - (Finset.range 4).sum (fun k => (1 / 2 : Real) ^ k) <=
      (1 / 2 : Real) ^ 4 / (1 - 1 / 2)) /\
  (|(2 / 3 : Real) - (Finset.range 3).sum (fun k => (-1 / 2 : Real) ^ k)| <=
      (1 / 2 : Real) ^ 3 / (1 - 1 / 2) /\
    (2 / 3 : Real) - (Finset.range 3).sum (fun k => (-1 / 2 : Real) ^ k) = -(1 / 12)) /\
  (forall n : Nat,
    |(2 / 3 : Real) - (Finset.range n).sum (fun i => (-1 : Real) ^ i * (1 / 2 : Real) ^ i)| <=
      (1 / 2 : Real) ^ n) /\
  (sumSeries (fun n => 1 / (2 : Rat) ^ n) 0 10 = .ok 4 /\
    sumSeries (fun n => 1 / (2 : Rat) ^ n) 0 5 = .ok 4 /\
    sumSeries (fun n => 1 / (2 : Rat) ^ n) 0 4 = .state .iterationLimit /\
    sumSeries (fun n => 1 / (2 : Rat) ^ n) 0 2 = .state .iterationLimit /\
    sumSeries (fun n => 1 / (2 : Rat) ^ n) 0 5000 = .ok 4 /\
    sumSeries (fun n => 1 / (2 : Rat) ^ n) 0 1518500250 = .ok 4) /\
  (((Ball.point (1 - 1 / (2 : Rat) ^ 4)).add
      (Remainder.nonnegative.ball (1 / (2 : Rat) ^ 4) (by norm_num))).Mem 1 /\
    (Remainder.nonnegative.ball (1 / (2 : Rat) ^ 4) (by norm_num)).hi -
      (Remainder.nonnegative.ball (1 / (2 : Rat) ^ 4) (by norm_num)).lo <= 2 * threshold 0) /\
  (Filter.Tendsto (fun n : Nat => (1 : Rat) / (2 : Rat) ^ n) Filter.atTop (nhds 0) /\
    (forall maximum : Nat, 4 < maximum ->
      sumSeries (fun n => 1 / (2 : Rat) ^ n) 0 maximum = .ok 4)) /\
  ((charged (CoreState.initial (workLimits 10) false)
      [(4, Observations.mk false false false)] (Outcome.ok (1 : Nat))).1 = .ok 1 /\
    (charged (CoreState.initial (workLimits 10) false)
      [(4, Observations.mk false false false), (7, Observations.mk false false false)]
      (Outcome.ok (1 : Nat))).1 =
      .err (.resource (fieldExceeded .work 10 (.required 11)))) /\
  ((sumSeriesCharged (CoreState.initial (workLimits 10) false)
      (fun _ => StepCharges.mk (1, Observations.mk false false false) [])
      (fun n => 1 / (2 : Rat) ^ n) 0 10).1 = .ok 4 /\
    (sumSeriesCharged (CoreState.initial (workLimits 4) false)
      (fun _ => StepCharges.mk (1, Observations.mk false false false) [])
      (fun n => 1 / (2 : Rat) ^ n) 0 10).1 =
      .err (.resource (fieldExceeded .work 4 (.required 5))) /\
    (sumSeriesCharged (CoreState.initial (workLimits 10) false)
      (fun i => StepCharges.mk (1, Observations.mk (i == 2) false false) [])
      (fun n => 1 / (2 : Rat) ^ n) 0 10).1 = .err (.resource .cancelled)) /\
  ((sumSeriesCharged (CoreState.initial (workLimits 10) false)
      (fun _ => StepCharges.mk (1, Observations.mk false false false) [])
      (fun n => 1 / (2 : Rat) ^ n) 0 10).2.work = 5 /\
    (sumSeriesCharged (CoreState.initial (workLimits 10) false)
      (fun _ => StepCharges.mk (1, Observations.mk false false false) [])
      (fun n => 1 / (2 : Rat) ^ n) 0 4).1 = .state .iterationLimit /\
    (sumSeriesCharged (CoreState.initial (workLimits 10) false)
      (fun _ => StepCharges.mk (1, Observations.mk false false false)
        [(1, Observations.mk false false false)])
      (fun n => 1 / (2 : Rat) ^ n) 0 10).1 = .ok 4 /\
    (sumSeriesCharged (CoreState.initial (workLimits 9) false)
      (fun _ => StepCharges.mk (1, Observations.mk false false false)
        [(1, Observations.mk false false false)])
      (fun n => 1 / (2 : Rat) ^ n) 0 10).1 =
      .err (.resource (fieldExceeded .work 9 (.required 10))) /\
    (sumSeriesCharged (CoreState.initial (workLimits 10) false)
      (fun i => StepCharges.mk (1, Observations.mk false false false)
        [(0, Observations.mk (i == 2) false false)])
      (fun n => 1 / (2 : Rat) ^ n) 0 10).1 = .err (.resource .cancelled))

end Kalyx.Statements.Enclosures

end
