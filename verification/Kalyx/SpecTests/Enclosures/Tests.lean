module

public meta import Kalyx.Spec.Enclosures.Accounting
meta import Mathlib.Tactic.NormNum

/-!
# Executable specification tests for real and complex enclosures

Concrete `#guard` checks exercising `Kalyx.Spec.Enclosures`:
* real enclosures, reversed bounds (`InvalidInterval`), dyadic grid rounding,
  and real/complex interval arithmetic (NUM-R01, NUM-R02, NUM-R03);
* undecided kernel states (partial NUM-R07): indeterminate non-point enclosures
  settle to `Outcome.state KernelState.undecided` (`MathState::Undecided`)
  across `Ball.reciprocal`, `Ball.div`, `Ball.pow`, `Rect.reciprocal`,
  `Rect.div`, `rootOutcome`, `logOutcome`, `asinOutcome`, and
  `complexLogOutcome`, while point-zero divisors yield `Error.divisionByZero`
  and strictly out-of-domain inputs yield `Error.outsideDomain`;
* zero-work pre-validation (NUM-R10): pre-validation rejects invalid `bits`,
  `degree`, `exponent`, point-zero divisors, and strictly out-of-domain real
  and complex inputs before computation at `work == 0`;
* verbatim iteration bounds and rollback (NUM-R05, NUM-R10): `sumSeries`
  accepts every `maximum` verbatim (including `0`, `5000 > 4096`, and
  `1518500250 > 1518500249` with small `maxNodes`), hitting the bound yields
  `Outcome.state KernelState.iterationLimit`, and `sumSeriesWithRollback`
  restores frames and temporaries via `mark` and `restore` while keeping
  charged work intact;
* `series-summation` stop rule `small` (`<=` vs `<`), elementary series
  constants (`tailMultiplier`, `seriesRemainder`, `subtractsAtStep`,
  `stepDivisor`), `Ball.enclose`, `expOutcome` lower-before-upper ordering,
  and `sumSeriesCharged` work/cancellation accounting.
-/

namespace Kalyx.SpecTests.Enclosures

open Kalyx.Spec.Context
  (CoreState FullState Limits LimitField LimitAmount Observations Storage
   fieldExceeded)
open Kalyx.Spec.Enclosures

private meta def mkBall (lo hi : Rat) (h : lo <= hi) : Ball :=
  Ball.mk lo hi h

private meta def calm : Observations :=
  { cancelled := false, firstReading := false, secondReading := false }

private meta def smallLimits : Limits :=
  { maxWork := 20
    maxInputBytes := 64
    maxOutputBytes := 64
    maxDepth := 8
    maxNodes := 5
    maxStorageBytes := 64
    maxIntegerBits := 64
    maxExponent := 8
    maxFrames := 4 }

/-! ## Real enclosures, dyadic rounding, and interval arithmetic (NUM-R01, NUM-R02) -/

#guard u32Max == 4294967295
#guard Ball.ofBounds 1 2 == .ok (mkBall 1 2 (by decide))
#guard Ball.ofBounds 2 1 == .err .invalidInterval
#guard gridDown 7 (1 / 3) == 21 / 64
#guard gridUp 7 (1 / 3) == 43 / 128

#guard
  let a := mkBall (-3 / 2) (5 / 4) (by norm_num)
  let b := mkBall (1 / 4) (5 / 2) (by norm_num)
  let p := a.mul b
  let s := a.square
  let ab := a.abs
  p.lo == -15 / 4 && p.hi == 25 / 8 &&
  s.lo == 0 && s.hi == 9 / 4 &&
  ab.lo == 0 && ab.hi == 3 / 2

#guard
  let a := mkBall 1 2 (by decide)
  let b := mkBall (-3) (-1) (by decide)
  let h := a.hull b
  h.lo == -3 && h.hi == 2 &&
  a.npow 0 == Ball.point 1 &&
  a.npow 3 == mkBall 1 8 (by decide)

/-! ## Complex rectangles (NUM-R03) -/

#guard
  let z := Rect.point 1 2
  let w := Rect.point 3 (-1)
  let p := z.mul w
  p == Rect.point 5 5 &&
  z.conj == Rect.point 1 (-2) &&
  z.normSq == Ball.point 5

#guard
  let z := Rect.point 3 4
  z.reciprocal == .ok (Rect.point (3 / 25) (-4 / 25))

/-! ## Indeterminate enclosures yield `KernelState.undecided` (NUM-R02, NUM-R03, NUM-R06, partial NUM-R07) -/

-- Real reciprocal, division, and negative powers separate point zero from straddling zero.
#guard (Ball.point 0).reciprocal == .err .divisionByZero
#guard (mkBall (-3 / 2) (5 / 4) (by norm_num)).reciprocal == .state .undecided
#guard (mkBall 0 1 (by decide)).reciprocal == .state .undecided
#guard (mkBall (-1) 0 (by decide)).reciprocal == .state .undecided
#guard (mkBall (1 / 4) (5 / 2) (by norm_num)).reciprocal == .ok (mkBall (2 / 5) 4 (by norm_num))

#guard (Ball.point 1).div (Ball.point 0) == .err .divisionByZero
#guard (Ball.point 1).div (mkBall (-1) 1 (by decide)) == .state .undecided

#guard (Ball.point 0).pow (-2) 8 == .err .divisionByZero
#guard (mkBall (-1) 1 (by decide)).pow (-2) 8 == .state .undecided
#guard (Ball.point 2).pow 9 8 == .err (.resource (fieldExceeded .exponent 8 (.required 9)))

-- Complex reciprocal and division separate point zero from non-point zero-containing rectangles.
#guard (Rect.point 0 0).reciprocal == .err .divisionByZero
#guard (Rect.mk (mkBall (-1) 1 (by decide)) (Ball.point 0)).reciprocal == .state .undecided
#guard (Rect.mk (Ball.point 0) (mkBall (-1) 1 (by decide))).reciprocal == .state .undecided
#guard (Rect.point 1 0).div (Rect.point 0 0) == .err .divisionByZero
#guard (Rect.point 1 0).div (Rect.mk (mkBall (-1) 1 (by decide)) (Ball.point 0)) == .state .undecided

-- Real and complex domain dispatch separate outsideDomain from KernelState.undecided.
#guard rootOutcome 0 8 (Ball.point 1) (.ok (Ball.point 1)) == .err .outsideDomain
#guard rootOutcome 9 8 (Ball.point 1) (.ok (Ball.point 1)) ==
  .err (.resource (fieldExceeded .exponent 8 (.required 9)))
#guard rootOutcome 2 8 (mkBall (-2) (-1) (by decide)) (.ok (Ball.point 1)) == .err .outsideDomain
#guard rootOutcome 2 8 (mkBall (-1) 1 (by decide)) (.ok (Ball.point 1)) == .state .undecided
#guard rootOutcome 2 8 (mkBall 0 4 (by decide)) (.ok (mkBall 0 2 (by decide))) ==
  .ok (mkBall 0 2 (by decide))

#guard logOutcome (mkBall (-2) 0 (by decide)) (.ok (Ball.point 0)) == .err .outsideDomain
#guard logOutcome (mkBall (-1) 1 (by decide)) (.ok (Ball.point 0)) == .state .undecided
#guard logOutcome (mkBall 1 2 (by decide)) (.ok (mkBall 0 1 (by decide))) ==
  .ok (mkBall 0 1 (by decide))

#guard asinOutcome (mkBall 2 3 (by decide)) (.ok (Ball.point 0)) == .err .outsideDomain
#guard asinOutcome (mkBall (-3) (-2) (by decide)) (.ok (Ball.point 0)) == .err .outsideDomain
#guard asinOutcome (mkBall (1 / 2) 2 (by norm_num)) (.ok (Ball.point 0)) == .state .undecided
#guard asinOutcome (mkBall (-1) 1 (by decide)) (.ok (Ball.point 0)) == .ok (Ball.point 0)

#guard complexLogOutcome (Rect.point 0 0) (.ok (Rect.point 0 0)) == .err .outsideDomain
#guard complexLogOutcome (Rect.mk (mkBall (-1) 1 (by decide)) (Ball.point 0))
  (.ok (Rect.point 0 0)) == .state .undecided
#guard complexLogOutcome (Rect.point 1 0) (.ok (Rect.point 0 0)) == .ok (Rect.point 0 0)

/-! ## Zero-work pre-validation before computation (NUM-R10) -/

#guard
  let s0 := CoreState.initial smallLimits false
  let body : CoreState -> Prod (Outcome Ball) CoreState :=
    fun s => charged s [(5, calm)] (.ok (Ball.point 0))
  let rZeroBits := preValidate (checkPrecisionBits 0) s0 body
  let rHugeBits := preValidate (checkPrecisionBits 65) s0 body
  let rRecipZero := preValidate (preValidateReciprocal 16 (Ball.point 0)) s0 body
  let rPowExp := preValidate (preValidatePow 16 9 (Ball.point 2)) s0 body
  let rPowZero := preValidate (preValidatePow 16 (-2) (Ball.point 0)) s0 body
  let rRootZero := preValidate (preValidateRoot 16 0 (Ball.point 1)) s0 body
  let rRootExp := preValidate (preValidateRoot 16 9 (Ball.point 1)) s0 body
  let rRootNeg := preValidate (preValidateRoot 16 2 (mkBall (-2) (-1) (by decide))) s0 body
  let rLogNonpos := preValidate (preValidateLog 16 (mkBall (-2) 0 (by decide))) s0 body
  let rAsinOut := preValidate (preValidateUnit 16 (mkBall 2 3 (by decide))) s0 body
  let rCLogZero := preValidate (preValidateComplexLog 16 (Rect.point 0 0)) s0 body
  rZeroBits == (.err .outsideDomain, s0) && rZeroBits.2.work == 0 &&
  rHugeBits == (.err (.resource (fieldExceeded .integerBits 64 (.required 65))), s0) &&
  rHugeBits.2.work == 0 &&
  rRecipZero == (.err .divisionByZero, s0) && rRecipZero.2.work == 0 &&
  rPowExp == (.err (.resource (fieldExceeded .exponent 8 (.required 9))), s0) &&
  rPowExp.2.work == 0 &&
  rPowZero == (.err .divisionByZero, s0) && rPowZero.2.work == 0 &&
  rRootZero == (.err .outsideDomain, s0) && rRootZero.2.work == 0 &&
  rRootExp == (.err (.resource (fieldExceeded .exponent 8 (.required 9))), s0) &&
  rRootExp.2.work == 0 &&
  rRootNeg == (.err .outsideDomain, s0) && rRootNeg.2.work == 0 &&
  rLogNonpos == (.err .outsideDomain, s0) && rLogNonpos.2.work == 0 &&
  rAsinOut == (.err .outsideDomain, s0) && rAsinOut.2.work == 0 &&
  rCLogZero == (.err .outsideDomain, s0) && rCLogZero.2.work == 0

-- Valid inputs pass pre-validation and run body (charging work).
#guard
  let s0 := CoreState.initial smallLimits false
  let body : CoreState -> Prod (Outcome Ball) CoreState :=
    fun s => charged s [(5, calm)] (.ok (Ball.point 1))
  let rOk := preValidate (preValidateLog 16 (mkBall 1 2 (by decide))) s0 body
  rOk.1 == .ok (Ball.point 1) && rOk.2.work == 5

/-! ## Verbatim `maximum` iteration bound, `.iterationLimit`, and `mark`/`restore` rollback (NUM-R05, NUM-R10) -/

-- Stop rule `small` is inclusive (`<=`) at exact `threshold bits = 2^(-bits-4)`.
#guard threshold 0 == 1 / 16
#guard small (1 / 16) 0 == true
#guard small (1 / 15) 0 == false
#guard small (1 / 32) 0 == true

-- Verbatim `maximum`: 0 stops immediately at 0 work; 5000 (> 4096) and
-- 1518500250 (> obsolete cap and > maxNodes = 5) are accepted verbatim.
#guard
  let tail : Nat -> Rat := fun n => 1 / (2 : Rat) ^ n
  let s0 := CoreState.initial smallLimits false
  let step : Nat -> StepCharges := fun _ => StepCharges.mk (1, calm) []
  sumSeries tail 0 0 == .state .iterationLimit &&
  sumSeries tail 0 4 == .state .iterationLimit &&
  sumSeries tail 0 5 == .ok 4 &&
  sumSeries tail 0 5000 == .ok 4 &&
  sumSeries tail 0 1518500250 == .ok 4 &&
  sumSeriesCharged s0 step tail 0 0 == (.state .iterationLimit, s0) &&
  (sumSeriesCharged s0 step tail 0 5000).1 == .ok 4 &&
  (sumSeriesCharged s0 step tail 0 5000).2.work == 5 &&
  (sumSeriesCharged s0 step tail 0 1518500250).1 == .ok 4 &&
  (sumSeriesCharged s0 step tail 0 1518500250).2.work == 5

-- Hitting `maximum = 5000` on a non-shrinking tail settles to `.iterationLimit`
-- without clamping to 4096 or rejecting against `maxNodes`.
#guard
  let slowTail : Nat -> Rat := fun n => if n < 4500 then 1 else 0
  sumSeries slowTail 0 4096 == .state .iterationLimit &&
  sumSeries slowTail 0 5000 == .ok 4500

-- `sumSeriesWithRollback` restores frames and temporary reservations on
-- `.state .iterationLimit` and on `.err`, while preserving charged work and
-- keeping outer frames/temporaries intact.
#guard
  let s0 := FullState.initial smallLimits false
  let outerReserve := CoreState.reserve s0.core { nodes := 1, bytes := 4 }
  let sOuter := { s0 with core := outerReserve.2 }
  let bodyIterLimit : FullState -> Prod (Outcome Nat) FullState := fun s =>
    let (_, s1) := FullState.enterFrame s calm
    let (_, core2) := CoreState.reserve s1.core { nodes := 2, bytes := 8 }
    let (_, core3) := CoreState.charge core2 3 calm
    (.state .iterationLimit, { s1 with core := core3 })
  let bodyErr : FullState -> Prod (Outcome Nat) FullState := fun s =>
    let (_, s1) := FullState.enterFrame s calm
    let (_, core2) := CoreState.reserve s1.core { nodes := 2, bytes := 8 }
    (.err (.resource .cancelled), { s1 with core := core2 })
  let rIter := sumSeriesWithRollback sOuter bodyIterLimit
  let rErr := sumSeriesWithRollback sOuter bodyErr
  rIter.1 == .state .iterationLimit &&
  rIter.2.frames.length == 0 &&
  rIter.2.core.temporaries == { nodes := 1, bytes := 4 } &&
  rIter.2.core.work == 4 &&
  rErr.1 == .err (.resource .cancelled) &&
  rErr.2.frames.length == 0 &&
  rErr.2.core.temporaries == { nodes := 1, bytes := 4 } &&
  rErr.2.core.work == 1

/-! ## Elementary `series-summation` hook constants, rational reductions, `Ball.enclose`, and `expOutcome` order (NUM-R05, NUM-R06) -/

#guard tailMultiplier .expSeries == 2
#guard tailMultiplier .logSeries == 3
#guard tailMultiplier .atanSeries == 2
#guard seriesRemainder .expSeries == .nonnegative
#guard seriesRemainder .logSeries == .nonnegative
#guard seriesRemainder .atanSeries == .symmetric
#guard subtractsAtStep .atanSeries 0 == false && subtractsAtStep .atanSeries 1 == true
#guard subtractsAtStep .expSeries 1 == false && subtractsAtStep .logSeries 1 == false
#guard stepDivisor .expSeries 0 == 1 && stepDivisor .expSeries 3 == 4
#guard stepDivisor .logSeries 0 == 1 && stepDivisor .logSeries 3 == 7
#guard stepDivisor .atanSeries 0 == 1 && stepDivisor .atanSeries 3 == 7
#guard logAtanhArg 1 == 0 && logAtanhArg (3 / 2) == 1 / 5 && logAtanhArg 2 == 1 / 3
#guard atanUnitArg 1 == 0 && atanUnitArg (3 / 4) == -(1 / 7) && atanUnitArg (1 / 2) == -(1 / 3)

#guard
  let s := Ball.point (15 / 16)
  let eNonneg := s.enclose (1 / 16) (by norm_num) .nonnegative
  let eSym := s.enclose (1 / 16) (by norm_num) .symmetric
  eNonneg == mkBall (15 / 16) 1 (by norm_num) &&
  eSym == mkBall (7 / 8) 1 (by norm_num)

#guard
  expOutcome 64 (Ball.point 100) (.ok (Ball.point 1)) (.ok (Ball.point 1)) ==
    .err (.resource (fieldExceeded .integerBits 64 (.required 100))) &&
  expOutcome 64 (mkBall 1 65 (by decide)) (.state .iterationLimit) (.ok (Ball.point 1)) ==
    .state .iterationLimit &&
  expOutcome 64 (mkBall 1 65 (by decide)) (.ok (Ball.point 2)) (.ok (Ball.point 1)) ==
    .err (.resource (fieldExceeded .integerBits 64 (.required 65))) &&
  expOutcome 64 (mkBall 0 1 (by decide)) (.ok (Ball.point 1))
    (.ok (mkBall 2 3 (by decide))) == .ok (mkBall 1 3 (by decide))

end Kalyx.SpecTests.Enclosures
