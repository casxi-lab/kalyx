module

public import Kalyx.Statements.Encoding.Codec
import Kalyx.Proofs.Encoding.Primitives
import Kalyx.Proofs.Encoding.Values
import Kalyx.Proofs.Encoding.RoundTrip
import Kalyx.Proofs.Encoding.Monotonicity
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding Part 1: proofs for codec, stored values, monotonicity, and context forms

Proves all seven registered statements of `Kalyx.Statements.Encoding.Codec`:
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

private theorem encode_eq_iff_same (v w : Part1Value) : encode v = encode w <-> v.Same w := by
  constructor
  { intro heq
    match exists_fits v.canonicalize with
    | Exists.intro L hfits =>
      have hv : decode L (encode v) = .ok v.canonicalize := (decode_fitsOrLimit L v).1 hfits
      rw [heq] at hv
      by_cases hw : Fits L w.canonicalize
      { have hwok : decode L (encode w) = .ok w.canonicalize := (decode_fitsOrLimit L w).1 hw
        rw [hwok] at hv
        injection hv with heqc
        exact heqc.symm }
      { match (decode_fitsOrLimit L w).2 hw with
        | Exists.intro f hf =>
          rw [hf] at hv
          cases hv } }
  { intro hsame
    unfold encode
    rw [hsame] }

private theorem storedKind_ofByte_byte (k : StoredKind) : StoredKind.ofByte k.byte = some k := by
  cases k <;> rfl

private theorem storedKind_ofByte_sound (b : Byte) (k : StoredKind)
    (h : StoredKind.ofByte b = some k) : b = k.byte := by
  unfold StoredKind.ofByte at h
  split at h <;> simp at h <;> (rw [<- h]; rfl)

private theorem encodeBody_eq_of_canonical_eq {v w : Part1Value}
    (h : encodeBody v.canonicalize = encodeBody w.canonicalize) : v.Same w := by
  apply (encode_eq_iff_same v w).mp
  unfold encode
  rw [h]

private theorem decodeStored_fitsOrLimit (L : Limits) (verify : Part1Value -> Bool) (s : Stored) :
    let w := s.payload.canonicalize
    (StoredFits L (Stored.mk s.kind w) ->
      decodeStored L verify (encodeStored s) =
        if s.kind = .verifiable -> verify w = true then .ok (Stored.mk s.kind w)
        else .error .unverified) /\
    (Not (StoredFits L (Stored.mk s.kind w)) ->
      isResourceLimitDec (decodeStored L verify (encodeStored s))) := by
  let w := s.payload.canonicalize
  have hcan : w.Canonical := part1Value_canonical_canonicalize s.payload
  have hres : ReservedSlot.ofTag? w.tag = none := part1Value_tag_not_reserved w
  have hp1 : isPart1DataTag w.tag = true := (part1Value_part_and_tag w).2
  have hbody : exists bodyRest, encodeBody w = w.tag :: bodyRest := Exists.intro _ rfl
  match hbody with
  | Exists.intro bodyRest hbr =>
    have hlenEq : bodyRest.length + 3 = (encodeBody w).length + 2 := by
      rw [hbr, List.length_cons]
    have hstep : decodeStored L verify (encodeStored s) =
        (need ((encodeBody w).length + 2 <= L.maxInputBytes) (.resourceLimit .inputBytes)).bind fun _ =>
          (decodeBody L (encodeBody w)).bind fun val =>
            (need (s.kind = .verifiable -> verify val = true) .unverified).bind fun _ =>
              .ok (Stored.mk s.kind val) := by
      unfold encodeStored
      change decodeStored L verify (version :: s.kind.byte :: encodeBody w) = _
      rw [hbr]
      dsimp only [decodeStored]
      simp only [need, ite_true, Except.bind, storedKind_ofByte_byte, hres, hp1, hlenEq, <- hbr]
    rw [hstep]
    constructor
    { intro hsf
      have hlen : (encodeBody w).length + 2 <= L.maxInputBytes := hsf.2
      have hdb : decodeBody L (encodeBody w) = .ok w := (decodeBody_fitsOrLimit L w hcan).1 hsf.1
      simp only [need, hlen, ite_true, Except.bind, hdb]
      by_cases hv : s.kind = .verifiable -> verify s.payload.canonicalize = true
      { dsimp only [w]; simp only [eq_true hv, ite_true] }
      { dsimp only [w]; simp only [eq_false hv, ite_false] } }
    { intro hnsf
      by_cases hlen : (encodeBody w).length + 2 <= L.maxInputBytes
      { have hnfb : Not (w.FitsBody L) := fun hfb => hnsf (And.intro hfb hlen)
        simp only [need, hlen, ite_true, Except.bind]
        match (decodeBody_fitsOrLimit L w hcan).2 hnfb with
        | Exists.intro f hf =>
          rw [hf]; exact Exists.intro f rfl }
      { simp only [need, hlen, ite_false, Except.bind]
        exact Exists.intro .inputBytes rfl } }

private theorem decodeStored_sound (L : Limits) (verify : Part1Value -> Bool)
    (bs : List Byte) (s : Stored) (h : decodeStored L verify bs = .ok s) :
    s.payload.Canonical /\ StoredFits L s /\
      (s.kind = .verifiable -> verify s.payload = true) /\
      bs = encodeStored s := by
  cases bs with
  | nil => cases h
  | cons ver t1 =>
    cases t1 with
    | nil => cases h
    | cons kb t2 =>
      cases t2 with
      | nil => cases h
      | cons tag rest =>
        unfold decodeStored at h
        rw [bind_eq_ok_iff] at h
        match h with
        | Exists.intro _ (And.intro hver h1) =>
          rw [need_eq_ok_iff] at hver
          cases hsk : StoredKind.ofByte kb with
          | none => rw [hsk] at h1; cases h1
          | some kind =>
            rw [hsk] at h1
            cases hres : ReservedSlot.ofTag? tag with
            | some _ => rw [hres] at h1; cases h1
            | none =>
              rw [hres] at h1
              rw [bind_eq_ok_iff] at h1
              match h1 with
              | Exists.intro _ (And.intro hp1 h2) =>
                rw [bind_eq_ok_iff] at h2
                match h2 with
                | Exists.intro _ (And.intro hlen h3) =>
                  rw [need_eq_ok_iff] at hlen
                  rw [bind_eq_ok_iff] at h3
                  match h3 with
                  | Exists.intro val (And.intro hdb h4) =>
                    rw [bind_eq_ok_iff] at h4
                    match h4 with
                    | Exists.intro _ (And.intro hvf h5) =>
                      rw [need_eq_ok_iff] at hvf
                      simp only [Except.ok.injEq] at h5
                      have hdbs := decodeBody_sound L (tag :: rest) val hdb
                      have hkbs := storedKind_ofByte_sound kb kind hsk
                      rw [<- h5]
                      have hcanEq : val.canonicalize = val := part1Value_canonicalize_eq_self val hdbs.1
                      have hlen' : (encodeBody val).length + 2 <= L.maxInputBytes := by
                        rw [<- hdbs.2.2, List.length_cons]; exact hlen
                      refine And.intro hdbs.1 (And.intro (And.intro hdbs.2.1 hlen') (And.intro hvf ?_))
                      unfold encodeStored
                      rw [hver, hkbs, hcanEq, hdbs.2.2]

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

private theorem decodeAlgLower_withMaxWork (L : Limits) (w deg : Nat) :
    forall (prev : Option Nat) (k : Nat) (b : Storage) (bs : List Byte),
      decodeAlgLower { L with maxWork := w } deg prev k b bs = decodeAlgLower L deg prev k b bs
  | _, 0, _, _ => rfl
  | prev, k + 1, b, bs => by
    simp only [decodeAlgLower, decodeAlgLower_withMaxWork L w deg]

private theorem decodeAlgMinPoly_withMaxWork (L : Limits) (w : Nat) (b : Storage) (bs : List Byte) :
    decodeAlgMinPoly { L with maxWork := w } b bs = decodeAlgMinPoly L b bs := by
  unfold decodeAlgMinPoly; simp only [decodeAlgLower_withMaxWork]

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

private theorem decodeErasedPoly_withMaxWork (L : Limits) (w : Nat) (b : Storage) (bs : List Byte) :
    decodeErasedPoly { L with maxWork := w } b bs = decodeErasedPoly L b bs := by
  have hnf : forall deg, (fun remNodes => decodeNfCoeff { L with maxWork := w } remNodes deg) =
      (fun remNodes => decodeNfCoeff L remNodes deg) :=
    fun deg => funext fun n => funext fun s => decodeNfCoeff_withMaxWork L w n deg s
  unfold decodeErasedPoly
  simp only [decodePolyTail_withMaxWork, decodeAlgMinPoly_withMaxWork, hnf]

private theorem decodeScopeEntries_withMaxWork (L : Limits) (w : Nat) :
    forall (prev : Option Ident) (n : Nat) (b : Storage) (bs : List Byte),
      decodeScopeEntries { L with maxWork := w } prev n b bs = decodeScopeEntries L prev n b bs
  | _, 0, _, _ => rfl
  | prev, n + 1, b, bs => by
    simp only [decodeScopeEntries, decodeScopeEntries_withMaxWork L w]

private theorem decodeValue_withMaxWork (L : Limits) (w : Nat) (b : Storage) (bs : List Byte) :
    decodeValue { L with maxWork := w } b bs = decodeValue L b bs := by
  cases bs with
  | nil => rfl
  | cons _ _ =>
    unfold decodeValue
    simp only [decodeErasedPoly_withMaxWork, decodeScopeEntries_withMaxWork, decodeAlgMinPoly_withMaxWork]

private theorem decodeBody_withMaxWork (L : Limits) (w : Nat) (bs : List Byte) :
    decodeBody { L with maxWork := w } bs = decodeBody L bs := by
  unfold decodeBody; rw [decodeValue_withMaxWork]

private theorem decode_withMaxWork (L : Limits) (w : Nat) (bs : List Byte) :
    decode { L with maxWork := w } bs = decode L bs := by
  cases bs with | nil => rfl | cons _ t1 => cases t1 with | nil => rfl | cons _ _ => unfold decode; simp only [decodeBody_withMaxWork]

private theorem decodeStored_withMaxWork (L : Limits) (w : Nat) (verify : Part1Value -> Bool)
    (bs : List Byte) :
    decodeStored { L with maxWork := w } verify bs = decodeStored L verify bs := by
  cases bs with
  | nil => rfl
  | cons _ t1 => cases t1 with
    | nil => rfl
    | cons _ t2 => cases t2 with | nil => rfl | cons _ _ => unfold decodeStored; simp only [decodeBody_withMaxWork]

private theorem part1Value_checkClassFits_withMaxWork (L : Limits) (w : Nat) (v : Part1Value) :
    v.checkClassFits { L with maxWork := w } = v.checkClassFits L := by
  cases v with | polynomial p => cases p <;> rfl | _ => rfl

private theorem encodeChecked_withMaxWork (L : Limits) (w : Nat) (v : Part1Value) :
    encodeChecked { L with maxWork := w } v = encodeChecked L v := by
  dsimp only [encodeChecked]; rw [part1Value_checkClassFits_withMaxWork]

private theorem encodeStoredChecked_withMaxWork (L : Limits) (w : Nat) (s : Stored) :
    encodeStoredChecked { L with maxWork := w } s = encodeStoredChecked L s := by
  dsimp only [encodeStoredChecked]; rw [part1Value_checkClassFits_withMaxWork]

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
  refine And.intro ?_ (And.intro (fun _ => rfl) (And.intro (fun _ _ h => h.symm)
    (And.intro (fun _ _ _ h1 h2 => h1.trans h2)
      (And.intro part1Value_cost_pos (And.intro ?_ (And.intro ?_ ?_))))))
  { intro v
    exact And.intro (part1Value_canonical_canonicalize v)
      (And.intro (part1Value_canonicalize_idem v)
        (And.intro (part1Value_kind_canonicalize v)
          (And.intro (part1Value_tag_canonicalize v)
            (part1Value_canonicalize_eq_self v)))) }
  { intro x
    simp [ErasedPoly.cost, ringHeaderCost, polyTermsCost, nameCost, storageAdd]; omega }
  { intro x f
    simp [ErasedPoly.cost, ringHeaderCost, polyTermsCost, polyTermCost, opCost, ratCost,
      nameCost, storageAdd, storageZero, Nat.add_assoc] }
  { intro p
    have hp := erasedPoly_cost_bounds p
    exact And.intro hp.1 hp.2.1 }

/-- Proves `DataValueRoundTripAndSoundness`. -/
public theorem dataValueRoundTripAndSoundness : DataValueRoundTripAndSoundness := by
  refine And.intro encode_lt_256
    (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro decode_sound ?_))))
  { intro L v hcan hfits
    have hce : v.canonicalize = v := part1Value_canonicalize_eq_self v hcan
    have hr := (decode_fitsOrLimit L v).1 (by rw [hce]; exact hfits)
    rw [hce] at hr
    exact hr }
  { intro L v hfits
    exact (decode_fitsOrLimit L v).1 hfits }
  { intro L v hnf
    exact (decode_fitsOrLimit L v).2 hnf }
  { intro L bs v
    constructor
    { exact decode_sound L bs v }
    { intro h
      rw [h.2.2]
      have hce : v.canonicalize = v := part1Value_canonicalize_eq_self v h.1
      have hr := (decode_fitsOrLimit L v).1 (by rw [hce]; exact h.2.1)
      rw [hce] at hr
      exact hr } }

/-- Proves `DataValueInjectivityAndDigests`. -/
public theorem dataValueInjectivityAndDigests : DataValueInjectivityAndDigests := by
  refine And.intro encode_eq_iff_same (And.intro ?_ (And.intro ?_ ?_))
  { intro v w hv hw heq
    have hsame : v.Same w := (encode_eq_iff_same v w).mp heq
    unfold Part1Value.Same at hsame
    rw [part1Value_canonicalize_eq_self v hv, part1Value_canonicalize_eq_self w hw] at hsame
    exact hsame }
  { intro D hash v w hsame
    unfold digest
    rw [(encode_eq_iff_same v w).mpr hsame] }
  { intro D hash L bs v hdec
    unfold digest
    rw [(decode_sound L bs v hdec).2.2] }

/-- Proves `StrictRejectionAndReservedSlots`. -/
public theorem strictRejectionAndReservedSlots : StrictRejectionAndReservedSlots := by
  refine And.intro (fun _ => rfl) (And.intro (fun _ _ => rfl)
    (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ decode_ne_unverified))))))
  { intro L b rest hne
    cases rest with
    | nil => rfl
    | cons tag tail =>
      unfold decode
      simp [need, hne, Except.bind] }
  { intro L s rest
    cases s <;> rfl }
  { intro L t rest hres hp1
    unfold decode
    simp [need, hres, hp1, Except.bind] }
  { intro L v b rest hcan hfb hlen
    have hce : v.canonicalize = v := part1Value_canonicalize_eq_self v hcan
    have hres : ReservedSlot.ofTag? v.tag = none := part1Value_tag_not_reserved v
    have hp1 : isPart1DataTag v.tag = true := (part1Value_part_and_tag v).2
    have hbody : exists bodyRest, encodeBody v = v.tag :: bodyRest := Exists.intro _ rfl
    match hbody with
    | Exists.intro bodyRest hbr =>
      have hlen' : (bodyRest ++ b :: rest).length + 2 <= L.maxInputBytes := by
        unfold encode at hlen
        rw [hce, hbr] at hlen
        simp only [List.length_cons] at hlen
        simp only [List.length_cons, List.length_append]
        omega
      have hdv : decodeValue L (Storage.mk L.maxNodes L.maxStorageBytes) (encodeBody v ++ b :: rest) =
          .ok (v, storageSub (Storage.mk L.maxNodes L.maxStorageBytes) v.cost, b :: rest) :=
        (decodeValue_fitsOrLimit L (Storage.mk L.maxNodes L.maxStorageBytes) v hcan (b :: rest)).1
          (And.intro hfb.1 hfb.2)
      unfold encode
      rw [hce, hbr]
      simp only [List.cons_append]
      unfold decode decodeBody
      simp only [need, ite_true, Except.bind, hres, hp1, hlen']
      rw [hbr, List.cons_append] at hdv
      rw [hdv]
      simp }
  { intro L t rest hp1 hgt
    have hres : ReservedSlot.ofTag? t = none := by
      cases hr : ReservedSlot.ofTag? t with
      | none => rfl
      | some s =>
        have ht : t = s.tag := by
          unfold ReservedSlot.ofTag? at hr
          split at hr <;> simp at hr <;> (rw [<- hr]; rfl)
        rw [ht] at hp1
        cases s <;> cases hp1
    have hnotle : Not (rest.length + 2 <= L.maxInputBytes) := Nat.not_le.mpr hgt
    unfold decode
    simp [need, hres, hp1, hnotle, Except.bind] }

/-- Proves `StoredValueCodecAndVerification`. -/
public theorem storedValueCodecAndVerification : StoredValueCodecAndVerification := by
  refine And.intro storedKind_ofByte_byte (And.intro storedKind_ofByte_sound
    (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
      (And.intro decodeStored_sound (And.intro ?_ ?_)))))))))
  { intro s t
    constructor
    { intro heq
      unfold encodeStored at heq
      simp only [List.cons.injEq, true_and] at heq
      have hk : s.kind = t.kind := by
        have h1 := congrArg StoredKind.ofByte heq.1
        rw [storedKind_ofByte_byte, storedKind_ofByte_byte] at h1
        injection h1
      exact And.intro hk (encodeBody_eq_of_canonical_eq heq.2) }
    { intro hsame
      unfold encodeStored
      rw [hsame.1, hsame.2] } }
  { intro L s
    unfold encodeStored decode
    have hres : ReservedSlot.ofTag? s.kind.byte = none := by cases s.kind <;> rfl
    have hp1 : isPart1DataTag s.kind.byte = false := by cases s.kind <;> decide
    simp [need, hres, hp1, Except.bind] }
  { intro L verify v
    unfold encode
    let w := v.canonicalize
    have hbody : exists bodyRest, encodeBody w = w.tag :: bodyRest := Exists.intro _ rfl
    match hbody with
    | Exists.intro bodyRest hbr =>
      change decodeStored L verify (version :: encodeBody w) = .error .invalid
      rw [hbr]
      cases bodyRest with
      | nil => rfl
      | cons b rest =>
        unfold decodeStored
        simp [need, part1Value_tag_not_stored w, Except.bind] }
  { intro L verify s hcan hsf hv
    have hce : s.payload.canonicalize = s.payload := part1Value_canonicalize_eq_self s.payload hcan
    have h1 := (decodeStored_fitsOrLimit L verify s).1 (by rw [hce]; exact hsf)
    simp only [hce, eq_true hv, ite_true] at h1
    exact h1 }
  { intro L verify v hcan hsf hvf
    have hce : v.canonicalize = v := part1Value_canonicalize_eq_self v hcan
    have h1 := (decodeStored_fitsOrLimit L verify (Stored.mk .verifiable v)).1 (by dsimp only; rw [hce]; exact hsf)
    simp only [hce, hvf, true_implies, Bool.false_eq_true, ite_false] at h1
    exact h1 }
  { intro L verify s hnsf
    exact (decodeStored_fitsOrLimit L verify s).2 hnsf }
  { intro L v1 v2 s hne
    by_cases hsf : StoredFits L (Stored.mk s.kind s.payload.canonicalize)
    { have h1 := (decodeStored_fitsOrLimit L v1 s).1 hsf
      have h2 := (decodeStored_fitsOrLimit L v2 s).1 hsf
      have hvac : s.kind = .verifiable -> v1 s.payload.canonicalize = true := fun h => absurd h hne
      have hvac2 : s.kind = .verifiable -> v2 s.payload.canonicalize = true := fun h => absurd h hne
      rw [h1, h2]
      simp only [eq_true hvac, eq_true hvac2, ite_true] }
    { cases s with
      | mk kind payload =>
        let w := payload.canonicalize
        have hres : ReservedSlot.ofTag? w.tag = none := part1Value_tag_not_reserved w
        have hp1 : isPart1DataTag w.tag = true := (part1Value_part_and_tag w).2
        have hbody : exists bodyRest, encodeBody w = w.tag :: bodyRest := Exists.intro _ rfl
        match hbody with
        | Exists.intro bodyRest hbr =>
          unfold encodeStored
          change decodeStored L v1 (version :: kind.byte :: encodeBody w) =
            decodeStored L v2 (version :: kind.byte :: encodeBody w)
          rw [hbr]
          unfold decodeStored
          simp only [need, ite_true, Except.bind, storedKind_ofByte_byte, hres, hp1]
          by_cases hlen : bodyRest.length + 3 <= L.maxInputBytes
          { simp only [hlen, ite_true]
            cases hdb : decodeBody L (w.tag :: bodyRest) with
            | error _ => rfl
            | ok val =>
              have hv1 : kind = .verifiable -> v1 val = true := fun h => absurd h hne
              have hv2 : kind = .verifiable -> v2 val = true := fun h => absurd h hne
              simp only [eq_true hv1, eq_true hv2, ite_true] }
          { simp [hlen] } } }
  { intro L verify k r rest
    unfold decodeStored
    have hr : ReservedSlot.ofTag? r.tag = some r := by cases r <;> rfl
    simp [need, storedKind_ofByte_byte, hr, Except.bind] }

/-- Proves `LimitMonotonicity`. -/
public theorem limitMonotonicity : LimitMonotonicity := by
  intro L L' hL
  refine And.intro ?_ ?_
  { intro bs
    have hm := decode_mono hL bs
    exact And.intro hm.1 (And.intro hm.2.1 (And.intro hm.2.2.2 (decMono_resourceLimit hm))) }
  { intro verify bs
    have hm := decodeStored_mono hL verify bs
    exact And.intro hm.1 (And.intro hm.2.1 (And.intro hm.2.2.1
      (And.intro hm.2.2.2 (decMono_resourceLimit hm)))) }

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

private theorem checked_fitsBody (L : Limits) (w : Part1Value) (out bs : List Byte)
    (h : ((match w.checkClassFits L with
      | some f => .error (.resourceLimit f)
      | none =>
        if L.maxNodes < w.cost.nodes then .error (.resourceLimit .nodes)
        else if L.maxStorageBytes < w.cost.bytes then .error (.resourceLimit .storageBytes)
        else if L.maxOutputBytes < out.length then .error (.resourceLimit .outputBytes)
        else .ok out) : Dec (List Byte)) = .ok bs) :
    w.FitsBody L /\ out = bs := by
  cases hc : w.checkClassFits L with
  | some _ => rw [hc] at h; cases h
  | none =>
    rw [hc] at h
    by_cases hn : L.maxNodes < w.cost.nodes; { simp [hn] at h }
    by_cases hb : L.maxStorageBytes < w.cost.bytes; { simp [hn, hb] at h }
    by_cases ho : L.maxOutputBytes < out.length; { simp [hn, hb, ho] at h }
    simp only [hn, hb, ho, ite_false, Except.ok.injEq] at h
    exact And.intro (And.intro (by unfold Part1Value.classFits; rw [hc]; rfl) (And.intro (Nat.not_lt.mp hn) (Nat.not_lt.mp hb))) h

/-- Proves `ContextAccountedEntryPoints`. -/
public theorem contextAccountedEntryPoints : ContextAccountedEntryPoints := by
  refine And.intro (fun s steps hv => chargeMany_valid_and_limits steps s hv) <|
    And.intro (fun _ _ _ _ _ _ _ h => by unfold runIn; rw [h]) <|
    And.intro (fun _ s amounts r hv hd hle => runIn_quiet_of_work s amounts r hv hd hle) <|
    And.intro (fun sig s w v hv hd hw hle => runIn_withBudget_eq sig encodeChecked encodeChecked_withMaxWork s w v hv hd hw hle) <|
    And.intro (fun sig s w x hv hd hw hle => runIn_withBudget_eq sig encodeStoredChecked encodeStoredChecked_withMaxWork s w x hv hd hw hle) <|
    And.intro (fun sig s w bs hv hd hw hle => runIn_withBudget_eq sig decode decode_withMaxWork s w bs hv hd hw hle) <|
    And.intro (fun sig s w verify bs hv hd hw hle => runIn_withBudget_eq sig (fun L => decodeStored L verify) (fun L w' => decodeStored_withMaxWork L w' verify) s w bs hv hd hw hle) <|
    And.intro ?_ ?_
  { intro L v bs henc hlen
    have hc := checked_fitsBody L v.canonicalize (encode v) bs henc
    rw [<- hc.2] at hlen; rw [<- hc.2]
    exact (decode_fitsOrLimit L v).1 (And.intro hc.1 (by unfold encode at hlen; simpa using hlen)) }
  { intro L verify s bs henc hlen hvf
    have hc := checked_fitsBody L s.payload.canonicalize (encodeStored s) bs henc
    rw [<- hc.2] at hlen; rw [<- hc.2]
    have hsf : StoredFits L (Stored.mk s.kind s.payload.canonicalize) :=
      And.intro hc.1 (by unfold encodeStored at hlen; simp only [List.length_cons] at hlen; exact hlen)
    have h1 := (decodeStored_fitsOrLimit L verify s).1 hsf
    simp only [eq_true hvf, ite_true] at h1; exact h1 }

end Kalyx.Proofs.Encoding.Codec
