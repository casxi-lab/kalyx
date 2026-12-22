module

public import Kalyx.Statements.Enclosures.Accounting
import Kalyx.Proofs.Context.Core
import Kalyx.Proofs.Context.Frames
import Mathlib.Util.CountHeartbeats

/-!
# Enclosures specification: proofs for accounting, pre-validation, and rollback

Proves `KernelAccountingAndCancellation` and `PreValidationAndRollback` of
`Kalyx.Statements.Enclosures.Accounting`.
-/

namespace Kalyx.Proofs.Enclosures.Accounting

open Kalyx.Spec.Context
  (CoreState FullState Limits Failure LimitField LimitAmount Observations
   Storage FrameEntry Reserved Frame fieldExceeded)
open Kalyx.Spec.Enclosures
open Kalyx.Statements.Enclosures

/-! ## Series step charging and cancellation helpers -/

private theorem seriesCharges_length (stepCharges : Nat -> StepCharges) (n : Nat) :
    n <= (seriesCharges stepCharges n).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    simp only [seriesCharges, StepCharges.toList, List.length_append, List.length_cons]
    omega

private theorem mem_seriesCharges (stepCharges : Nat -> StepCharges) (n i : Nat) (h : i < n) :
    List.Mem (stepCharges i).first (seriesCharges stepCharges n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [seriesCharges, StepCharges.toList]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    . exact List.mem_append_left _ (ih hlt)
    . exact List.mem_append_right _ (List.Mem.head _)

private theorem charge_cancelled (s : CoreState) (amount : Nat) (o : Observations)
    (h : o.cancelled = true) : CoreState.charge s amount o = (some .cancelled, s) := by
  simp [CoreState.charge, h]

private theorem poll_limits (s : CoreState) (amount : Nat) (r : Bool) :
    (CoreState.poll s amount r).limits = s.limits := by
  unfold CoreState.poll
  split_ifs <;> rfl

private theorem poll_work (s : CoreState) (amount : Nat) (r : Bool) :
    (CoreState.poll s amount r).work = s.work := by
  unfold CoreState.poll
  split_ifs <;> rfl

private theorem admitWork_limits (p : CoreState) (amount : Nat) (r : Bool) :
    (CoreState.admitWork p amount r).2.limits = p.limits := by
  unfold CoreState.admitWork
  dsimp only
  split_ifs <;> rfl

private theorem charge_limits (s : CoreState) (amount : Nat) (o : Observations) :
    (CoreState.charge s amount o).2.limits = s.limits := by
  unfold CoreState.charge
  by_cases h1 : o.cancelled = true
  . simp [h1]
  . have h1f : o.cancelled = false := Bool.eq_false_iff.mpr h1
    simp only [h1f, Bool.false_eq_true, ite_false]
    by_cases h2 : ((CoreState.poll s amount o.firstReading).hasDeadline &&
        (CoreState.poll s amount o.firstReading).expired) = true
    . simp only [h2, ite_true]; exact poll_limits s amount o.firstReading
    . simp only [h2]
      cases ha : CoreState.admitWork (CoreState.poll s amount o.firstReading) amount o.secondReading with
      | mk res p' =>
        have hlim : p'.limits = (CoreState.poll s amount o.firstReading).limits := by
          have := admitWork_limits (CoreState.poll s amount o.firstReading) amount o.secondReading
          rw [ha] at this
          exact this
        cases res with
        | error f => exact hlim.trans (poll_limits s amount o.firstReading)
        | ok nw => exact hlim.trans (poll_limits s amount o.firstReading)

private theorem charge_work_mono (s : CoreState) (amount : Nat) (o : Observations) :
    s.work <= (CoreState.charge s amount o).2.work := by
  rcases Kalyx.Proofs.Context.Core.workChargeAccounting.1 s amount o with hc | hs | hf
  . rw [hc]
  . rw [hs.2.1]; exact Nat.le_add_right _ _
  . cases hf with
    | intro f h => rw [h.2]

private theorem charge_valid (s : CoreState) (amount : Nat) (o : Observations) (h : s.Valid) :
    (CoreState.charge s amount o).2.Valid := by
  have hi := Kalyx.Proofs.Context.Core.coreInvariantsPreserved.2
    s amount o Storage.zero (Reserved.mk Storage.zero) h
  exact hi.2.2.1

private theorem chargeMany_cancelled (s : CoreState) (charges : List (Prod Nat Observations))
    (c : Prod Nat Observations) (hc : List.Mem c charges) (h : c.2.cancelled = true) :
    exists f, (chargeMany s charges).1 = some f := by
  induction charges generalizing s with
  | nil => cases hc
  | cons d rest ih =>
    cases d with
    | mk amount o =>
      simp only [chargeMany]
      rcases List.mem_cons.mp hc with rfl | hmem
      . rw [charge_cancelled s amount o h]
        exact Exists.intro .cancelled rfl
      . cases hd : CoreState.charge s amount o with
        | mk r s' =>
          cases r with
          | some f => exact Exists.intro f rfl
          | none => exact ih s' hmem

private theorem chargeMany_limits (s : CoreState) (charges : List (Prod Nat Observations)) :
    (chargeMany s charges).2.limits = s.limits := by
  induction charges generalizing s with
  | nil => rfl
  | cons d rest ih =>
    cases d with
    | mk amount o =>
      simp only [chargeMany]
      have hl := charge_limits s amount o
      cases hd : CoreState.charge s amount o with
      | mk r s' =>
        rw [hd] at hl
        cases r with
        | some f => exact hl
        | none => exact (ih s').trans hl

private theorem chargeMany_valid (s : CoreState) (charges : List (Prod Nat Observations))
    (h : s.Valid) : (chargeMany s charges).2.Valid := by
  induction charges generalizing s with
  | nil => exact h
  | cons d rest ih =>
    cases d with
    | mk amount o =>
      simp only [chargeMany]
      have hv := charge_valid s amount o h
      cases hd : CoreState.charge s amount o with
      | mk r s' =>
        rw [hd] at hv
        cases r with
        | some f => exact hv
        | none => exact ih s' hv

private theorem chargeMany_work_mono (s : CoreState) (charges : List (Prod Nat Observations)) :
    s.work <= (chargeMany s charges).2.work := by
  induction charges generalizing s with
  | nil => exact le_rfl
  | cons d rest ih =>
    cases d with
    | mk amount o =>
      simp only [chargeMany]
      have hw := charge_work_mono s amount o
      cases hd : CoreState.charge s amount o with
      | mk r s' =>
        rw [hd] at hw
        cases r with
        | some f => exact hw
        | none => exact hw.trans (ih s')

private theorem summation_ok_lt (tail : Nat -> Rat) (t : Rat) (fuel start n : Nat)
    (h : summation tail t fuel start = .ok n) : n < start + fuel := by
  induction fuel generalizing start with
  | zero => cases h
  | succ fuel ih =>
    unfold summation at h
    split_ifs at h with ht
    . cases h
      omega
    . have h1 := ih (start + 1) h
      omega

private theorem stepsTaken_le (tail : Nat -> Rat) (bits maximum : Nat) :
    stepsTaken (sumSeries tail bits maximum) maximum <= maximum := by
  cases h : sumSeries tail bits maximum with
  | ok n =>
    have hlt := summation_ok_lt tail (threshold bits) maximum 0 n h
    simp only [stepsTaken]
    omega
  | err _ => exact le_rfl
  | state _ => exact le_rfl

private theorem charged_failure {A : Type} (s : CoreState)
    (charges : List (Prod Nat Observations)) (result : Outcome A) (f : Failure)
    (h : (chargeMany s charges).1 = some f) :
    (charged s charges result).1 = .err (.resource f) := by
  unfold charged
  cases hc : chargeMany s charges with
  | mk r s' =>
    rw [hc] at h
    simp only at h
    subst h
    rfl

private theorem charged_success {A : Type} (s : CoreState)
    (charges : List (Prod Nat Observations)) (result : Outcome A)
    (h : (chargeMany s charges).1 = none) :
    (charged s charges result).1 = result := by
  unfold charged
  cases hc : chargeMany s charges with
  | mk r s' =>
    rw [hc] at h
    simp only at h
    subst h
    rfl

/-- Proves `KernelAccountingAndCancellation`. -/
public theorem kernelAccountingAndCancellation : KernelAccountingAndCancellation := by
  refine And.intro seriesCharges_length (And.intro mem_seriesCharges
    (And.intro chargeMany_cancelled (And.intro stepsTaken_le
    (And.intro ?_ (And.intro chargeMany_work_mono (And.intro ?_
    (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))))
  . intro A s charges result
    have hl := chargeMany_limits s charges
    refine And.intro (fun f hf => charged_failure s charges result f hf)
      (And.intro (fun hn => charged_success s charges result hn)
      (And.intro ?_ ?_))
    . intro hv
      have hv' := chargeMany_valid s charges hv
      unfold charged
      cases hc : chargeMany s charges with
      | mk r s' =>
        rw [hc] at hv' hl
        cases r <;> exact And.intro hv' (by rw [<- hl]; exact hv'.2.1)
    . unfold charged
      cases hc : chargeMany s charges with
      | mk r s' =>
        rw [hc] at hl
        cases r <;> exact hl
  . intro s stepCharges tail bits maximum n h hc
    unfold sumSeriesCharged
    rw [h]
    exact charged_success _ _ _ hc
  . intro s stepCharges tail bits maximum h hc
    unfold sumSeriesCharged
    rw [h]
    exact charged_success _ _ _ hc
  . intro s stepCharges tail bits
    rfl
  . intro s stepCharges tail bits maximum f hc
    exact charged_failure _ _ _ f hc
  . intro s stepCharges tail bits maximum i hi hcan
    cases chargeMany_cancelled s _ _ (mem_seriesCharges stepCharges _ i hi) hcan with
    | intro f hf =>
      exact Exists.intro f (charged_failure _ _ _ f hf)

/-! ## Zero-work pre-validation and mark/restore rollback -/

private theorem checkPrecisionBits_ok {s : CoreState} {bits : Nat}
    (h1 : 0 < bits) (h2 : bits <= s.limits.maxIntegerBits) :
    checkPrecisionBits bits s = none := by
  unfold checkPrecisionBits
  simp only [ne_of_gt h1, not_lt.mpr h2, ite_false]

/-- Proves `PreValidationAndRollback`. -/
public theorem preValidationAndRollback : PreValidationAndRollback := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  . intro A check s body e hc
    simp [preValidate, hc]
  . intro A check l hd body e hc
    rw [preValidate, hc]
    exact And.intro rfl rfl
  . intro s bits
    refine And.intro (by simp [checkPrecisionBits]) ?_
    intro hlt
    have hne : Ne bits 0 := by omega
    simp [checkPrecisionBits, hne, hlt]
  . intro s bits hpos hle
    have hok := checkPrecisionBits_ok hpos hle
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
      (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))
    . simp [preValidateReciprocal, hok, Ball.isZeroPoint, Ball.point]
    . intro n hlt b
      simp [preValidatePow, hok, hlt]
    . intro n hn hle'
      simp [preValidatePow, hok, not_lt.mpr hle', hn, Ball.isZeroPoint, Ball.point]
    . intro b
      simp [preValidateRoot, hok]
    . intro degree b hdeg hlt
      simp [preValidateRoot, hok, ne_of_gt hdeg, hlt]
    . intro degree b hdeg hle' hhi
      simp [preValidateRoot, hok, ne_of_gt hdeg, not_lt.mpr hle', hhi]
    . intro b hhi
      simp [preValidateLog, hok, hhi]
    . intro b hout
      simp [preValidateUnit, hok, hout]
    . simp [preValidateComplexLog, hok, Rect.isZeroPoint, Ball.isZeroPoint, Rect.point, Ball.point]
  . intro A s body v hv
    unfold sumSeriesWithRollback
    simp only [hv]
  . intro A s body hnotok
    have hcases :
        (sumSeriesWithRollback s body).1 = (body s).1 /\
        (sumSeriesWithRollback s body).2 = FullState.restore (body s).2 (FullState.mark s) := by
      unfold sumSeriesWithRollback
      cases hb : (body s).1 with
      | ok v => exact absurd hb (hnotok v)
      | state st => simp [hb]
      | err e => simp [hb]
    have hmr1 := Kalyx.Proofs.Context.Frames.markAndRestoreSemantics.1 (body s).2 (FullState.mark s)
    refine And.intro hcases.1 (And.intro hcases.2 (And.intro ?_ ?_))
    . rw [hcases.2]
      exact hmr1.2.1
    . intro hval hmc
      have hmr2 := Kalyx.Proofs.Context.Frames.markAndRestoreSemantics.2.1
        (body s).2 (FullState.mark s) hval hmc
      have hfinv := Kalyx.Proofs.Context.Frames.frameInvariantsPreserved.2
        (body s).2 0 (Observations.mk false false false) Storage.zero (Reserved.mk Storage.zero)
        (Frame.mk 0 0) (FullState.mark s) hval
      refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
      . rw [hcases.2]
        exact hfinv.2.2.2.2.2.2.2.2.2
      . intro e he
        rw [hcases.2] at he
        exact hmr2.2.1 e he
      . rw [hcases.2, hmr1.2.2.2.2.2.2.2.1]
        exact Nat.min_le_right _ _
      . rw [hcases.2, hmr1.2.2.2.2.2.2.2.1]
        exact Nat.min_le_right _ _

end Kalyx.Proofs.Enclosures.Accounting
