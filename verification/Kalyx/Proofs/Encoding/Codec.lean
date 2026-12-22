module

public import Kalyx.Statements.Encoding.Codec
import Kalyx.Proofs.Encoding.Primitives
import Kalyx.Proofs.Encoding.Values
import Kalyx.Proofs.Encoding.RoundTrip
import Kalyx.Proofs.Encoding.Monotonicity
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding Part 1: proofs for codec, stored values, monotonicity, and context forms

One theorem for each registered statement of `Kalyx.Statements.Encoding.Codec`,
each planned until an independent proof pull request proves it, after the helper
lemmas about stored classes and context accounting that hold already:
* `CanonicalizationAndErasedPolyCost`
* `DataValueRoundTripAndSoundness`
* `DataValueInjectivityAndDigests`
* `StrictRejectionAndReservedSlots`
* `StoredValueCodecAndVerification`
* `LimitMonotonicity`
* `ContextAccountedEntryPoints`
-/

namespace Kalyx.Proofs.Encoding.Codec

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Value (Limits storageAdd storageZero)
open Kalyx.Spec.Encoding
open Kalyx.Statements.Encoding
open Kalyx.Proofs.Encoding.Primitives
open Kalyx.Proofs.Encoding.Values
open Kalyx.Proofs.Encoding.RoundTrip
open Kalyx.Proofs.Encoding.Monotonicity

/-! ## Injectivity, stored-value, and context-accounting helpers -/

private theorem storedKind_ofByte_byte (k : StoredKind) : StoredKind.ofByte k.byte = some k := by
  cases k <;> rfl

private theorem storedKind_ofByte_sound (b : Byte) (k : StoredKind)
    (h : StoredKind.ofByte b = some k) : b = k.byte := by
  unfold StoredKind.ofByte at h
  split at h <;> simp at h <;> (rw [<- h]; rfl)

/-! ## Context accounting helpers -/

private theorem corePoll_fields_and_valid (s : Kalyx.Spec.Context.CoreState) (amt : Nat) (r : Bool) :
    (s.poll amt r).limits = s.limits /\
    (s.poll amt r).work = s.work /\
    (s.poll amt r).output = s.output /\
    (s.poll amt r).hasDeadline = s.hasDeadline /\
    (s.poll amt r).framesTotal = s.framesTotal /\
    (s.poll amt r).temporaries = s.temporaries /\
    (s.Valid -> (s.poll amt r).Valid) := by
  unfold Kalyx.Spec.Context.CoreState.poll
  split
  { refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl ?_)))))
    intro hv
    refine And.intro hv.1 (And.intro hv.2.1 (And.intro hv.2.2.1 (And.intro ?_ (And.intro hv.2.2.2.2.1 hv.2.2.2.2.2))))
    dsimp only; split <;> decide }
  { split
    { refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl ?_)))))
      intro hv
      have hcr := hv.2.2.2.1
      exact And.intro hv.1 (And.intro hv.2.1 (And.intro hv.2.2.1 (And.intro (by dsimp only; omega)
        (And.intro hv.2.2.2.2.1 hv.2.2.2.2.2)))) }
    { exact And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl id))))) } }

private theorem coreCharge_valid_and_limits (s : Kalyx.Spec.Context.CoreState)
    (amt : Nat) (obs : Kalyx.Spec.Context.Observations) (hv : s.Valid) :
    (s.charge amt obs).2.Valid /\ (s.charge amt obs).2.limits = s.limits := by
  unfold Kalyx.Spec.Context.CoreState.charge
  by_cases hc : obs.cancelled = true
  { simp [hc, hv] }
  { simp only [hc]
    have hp := corePoll_fields_and_valid s amt obs.firstReading
    have hpv := hp.2.2.2.2.2.2 hv
    by_cases hexp : ((s.poll amt obs.firstReading).hasDeadline && (s.poll amt obs.firstReading).expired) = true
    { simp only [hexp, ite_true]
      exact And.intro hpv hp.1 }
    { simp only [hexp]
      unfold Kalyx.Spec.Context.CoreState.admitWork
      by_cases hf : ((s.poll amt obs.firstReading).work + amt <= Kalyx.Spec.Context.counterMax &&
          (s.poll amt obs.firstReading).work + amt <= (s.poll amt obs.firstReading).limits.maxWork) = true
      { simp only [hf, ite_true]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
        refine And.intro ?_ hp.1
        exact And.intro hpv.1 (And.intro hf.2 (And.intro hpv.2.2.1 (And.intro hpv.2.2.2.1
          (And.intro hpv.2.2.2.2.1 hpv.2.2.2.2.2)))) }
      { simp only [hf]
        by_cases h2 : ((s.poll amt obs.firstReading).hasDeadline && obs.secondReading) = true
        { simp only [h2, ite_true]
          exact And.intro (And.intro hpv.1 (And.intro hpv.2.1 (And.intro hpv.2.2.1
            (And.intro hpv.2.2.2.1 (And.intro hpv.2.2.2.2.1 hpv.2.2.2.2.2))))) hp.1 }
        { simp only [h2]
          exact And.intro hpv hp.1 } } } }

private theorem chargeMany_valid_and_limits :
    forall (steps : List (Prod Nat Kalyx.Spec.Context.Observations))
      (s : Kalyx.Spec.Context.CoreState),
      s.Valid -> (chargeMany s steps).2.Valid /\ (chargeMany s steps).2.limits = s.limits
  | [], s, hv => And.intro hv rfl
  | (amt, obs) :: rest, s, hv => by
    unfold chargeMany
    have hc := coreCharge_valid_and_limits s amt obs hv
    cases h : s.charge amt obs with
    | mk res s' =>
      rw [h] at hc
      cases res with
      | some f => exact hc
      | none =>
        have ih := chargeMany_valid_and_limits rest s' hc.1
        exact And.intro ih.1 (ih.2.trans hc.2)

private theorem chargeMany_quiet_ok :
    forall (amounts : List Nat) (s : Kalyx.Spec.Context.CoreState),
      s.Valid -> s.hasDeadline = false -> s.work + amounts.sum <= s.limits.maxWork ->
      (chargeMany s (withObs amounts (fun _ => quietObs))).1 = none /\
      (chargeMany s (withObs amounts (fun _ => quietObs))).2.work = s.work + amounts.sum
  | [], s, _, _, _ => by simp [chargeMany, withObs]
  | a :: rest, s, hv, hd, hle => by
    simp only [List.sum_cons] at hle
    simp only [withObs, chargeMany, List.sum_cons]
    have hcm : s.work + a <= Kalyx.Spec.Context.counterMax :=
      Nat.le_trans (by omega) hv.1.1
    have hmw : s.work + a <= s.limits.maxWork := by omega
    have hpoll : s.poll a false = s := by
      simp [Kalyx.Spec.Context.CoreState.poll, Kalyx.Spec.Context.CoreState.readsClock, hd]
    have hstep : s.charge a quietObs = (none, { s with work := s.work + a }) := by
      simp [Kalyx.Spec.Context.CoreState.charge, quietObs, hpoll, hd,
        Kalyx.Spec.Context.CoreState.admitWork, hcm, hmw]
    rw [hstep]
    have hv' : ({ s with work := s.work + a } : Kalyx.Spec.Context.CoreState).Valid :=
      And.intro hv.1 (And.intro hmw (And.intro hv.2.2.1 (And.intro hv.2.2.2.1
        (And.intro hv.2.2.2.2.1 hv.2.2.2.2.2))))
    have ih := chargeMany_quiet_ok rest { s with work := s.work + a } hv' (by exact hd) (by dsimp only; omega)
    refine And.intro ih.1 ?_
    rw [ih.2]
    dsimp only
    omega

private theorem coreState_withBudget_valid (s : Kalyx.Spec.Context.CoreState) (w : Nat)
    (hv : s.Valid) (hw : w <= Kalyx.Spec.Context.counterMax) (hsw : s.work <= w) :
    (s.withBudget w).Valid := by
  exact And.intro
    (And.intro hw hv.1.2)
    (And.intro hsw (And.intro hv.2.2.1 (And.intro hv.2.2.2.1
      (And.intro hv.2.2.2.2.1 hv.2.2.2.2.2))))

private theorem decodePolyTerms_withMaxWork {C : Type} (L : Limits) (w len : Nat)
    (decC : Nat -> List Byte -> Dec (Prod C (List Byte))) (costC : C -> Storage) :
    forall (prev : Option Nat) (n : Nat) (b : Storage) (bs : List Byte),
      decodePolyTerms { L with maxWork := w } len decC costC prev n b bs =
        decodePolyTerms L len decC costC prev n b bs
  | _, 0, _, _ => rfl
  | prev, n + 1, b, bs => by
    simp only [decodePolyTerms, decodePolyTerms_withMaxWork L w len decC costC]

private theorem decodeNfTerms_withMaxWork (L : Limits) (w deg : Nat) :
    forall (prev : Option Nat) (k : Nat) (bs : List Byte),
      decodeNfTerms { L with maxWork := w } deg prev k bs = decodeNfTerms L deg prev k bs
  | _, 0, _ => rfl
  | prev, k + 1, bs => by
    simp only [decodeNfTerms, decodeNfTerms_withMaxWork L w deg]

private theorem decodeNfCoeff_withMaxWork (L : Limits) (w n deg : Nat) (bs : List Byte) :
    decodeNfCoeff { L with maxWork := w } n deg bs = decodeNfCoeff L n deg bs := by
  unfold decodeNfCoeff; simp only [decodeNfTerms_withMaxWork]

private theorem decodePolyTail_withMaxWork {C : Type} (L : Limits) (w : Nat)
    (decC : Nat -> List Byte -> Dec (Prod C (List Byte))) (costC : C -> Storage)
    (b : Storage) (bs : List Byte) :
    decodePolyTail { L with maxWork := w } decC costC b bs = decodePolyTail L decC costC b bs := by
  unfold decodePolyTail; simp only [decodePolyTerms_withMaxWork]

private theorem runIn_quiet_of_work {A : Type} (s : Kalyx.Spec.Context.CoreState)
    (amounts : List Nat) (r : Dec A) (hv : s.Valid) (hd : s.hasDeadline = false)
    (hle : s.work + amounts.sum <= s.limits.maxWork) :
    (runIn s amounts (fun _ => quietObs) r).1 = EncOutcome.ofDec r /\
    (runIn s amounts (fun _ => quietObs) r).2.work = s.work + amounts.sum := by
  have hcm := chargeMany_quiet_ok amounts s hv hd hle
  unfold runIn
  cases h : chargeMany s (withObs amounts (fun _ => quietObs)) with
  | mk res s' =>
    rw [h] at hcm
    cases res with
    | some _ => cases hcm.1
    | none => exact And.intro rfl hcm.2

/-! ## Registered theorems -/

/-- Proves `CanonicalizationAndErasedPolyCost`. -/
public theorem canonicalizationAndErasedPolyCost : CanonicalizationAndErasedPolyCost := by
  sorry

/-- Proves `DataValueRoundTripAndSoundness`. -/
public theorem dataValueRoundTripAndSoundness : DataValueRoundTripAndSoundness := by
  sorry

/-- Proves `DataValueInjectivityAndDigests`. -/
public theorem dataValueInjectivityAndDigests : DataValueInjectivityAndDigests := by
  sorry

/-- Proves `StrictRejectionAndReservedSlots`. -/
public theorem strictRejectionAndReservedSlots : StrictRejectionAndReservedSlots := by
  sorry

/-- Proves `StoredValueCodecAndVerification`. -/
public theorem storedValueCodecAndVerification : StoredValueCodecAndVerification := by
  sorry

/-- Proves `LimitMonotonicity`. -/
public theorem limitMonotonicity : LimitMonotonicity := by
  sorry

private theorem runIn_withBudget_eq {A B : Type} (sig : Schedule A)
    (op : Limits -> A -> Dec B) (hop : forall L w x, op { L with maxWork := w } x = op L x)
    (s : Kalyx.Spec.Context.CoreState) (w : Nat) (x : A)
    (hv : s.Valid) (hd : s.hasDeadline = false) (hw : w <= Kalyx.Spec.Context.counterMax)
    (hle : s.work + (sig.amounts (contextLimitsToValue s.limits) x).sum <= min s.limits.maxWork w) :
    (runIn s (sig.amounts (contextLimitsToValue s.limits) x) (fun _ => quietObs)
      (op (contextLimitsToValue s.limits) x)).1 =
    (runIn (s.withBudget w) (sig.amounts (contextLimitsToValue (s.withBudget w).limits) x) (fun _ => quietObs)
      (op (contextLimitsToValue (s.withBudget w).limits) x)).1 := by
  let L := contextLimitsToValue s.limits
  have hL' : contextLimitsToValue (s.withBudget w).limits = { L with maxWork := w } := rfl
  have hle1 : s.work + (sig.amounts L x).sum <= s.limits.maxWork := Nat.le_trans hle (Nat.min_le_left _ _)
  have hle2 : s.work + (sig.amounts L x).sum <= w := Nat.le_trans hle (Nat.min_le_right _ _)
  have hv' := coreState_withBudget_valid s w hv hw (by omega)
  have h1 := (runIn_quiet_of_work s (sig.amounts L x) (op L x) hv hd hle1).1
  have ham : sig.amounts (contextLimitsToValue (s.withBudget w).limits) x = sig.amounts L x := by
    rw [hL']; exact sig.work_independent L w x
  have h2 := (runIn_quiet_of_work (s.withBudget w) (sig.amounts L x)
    (op (contextLimitsToValue (s.withBudget w).limits) x) hv' hd hle2).1
  rw [h1, ham, h2, hL', hop L w x]

/-- Proves `ContextAccountedEntryPoints`. -/
public theorem contextAccountedEntryPoints : ContextAccountedEntryPoints := by
  sorry

end Kalyx.Proofs.Encoding.Codec
