module

public import Kalyx.Statements.Encoding.Codec
import Kalyx.Proofs.Encoding.Primitives
import Kalyx.Proofs.Encoding.Values
import Kalyx.Proofs.Encoding.RoundTrip
import Kalyx.Proofs.Encoding.Fields
import Kalyx.Proofs.Encoding.Monotonicity
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding Part 1: proofs for codec, stored values, monotonicity, and context forms

Proves the seven registered statements of `Kalyx.Statements.Encoding.Codec`, after
helper lemmas about stored values, about `maxWork`, which no codec reads, and about
context accounting:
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
open Kalyx.Proofs.Encoding.Fields
open Kalyx.Proofs.Encoding.Monotonicity

/-! ## Injectivity and stored-value helpers -/

/-- Limits that fit `v` read both encodings back, so equal encodings give equal
values. Reading stops at `decodeValue`: under `decode` neither a value beyond the
fixed widths nor one that the library cannot hold reads back. -/
private theorem encodeBody_injective {v w : Part1Value} (hv : v.Canonical) (hw : w.Canonical)
    (heq : encodeBody v = encodeBody w) : v = w := by
  cases exists_wire_fits v with | intro W hW =>
  cases hW with | intro b hfit =>
  have h1 := (decodeValue_fitsOrLimit .permissive W b v hv []).1 hfit
  have h2 := decodeValue_fitsOrLimit .permissive W b w hw []
  rw [heq] at h1
  by_cases hq : w.classFits .permissive W = true /\
      w.checkRecheck .permissive W.toLimits = none /\ BudgetLe (w.cost .permissive) b
  { rw [h2.1 hq] at h1
    injection h1 with h1
    exact (congrArg Prod.fst h1).symm }
  { cases h2.2 hq with | intro f hf => rw [hf] at h1; cases h1 }

private theorem encodeBody_eq_iff_same (v w : Part1Value) :
    encodeBody v.canonicalize = encodeBody w.canonicalize <-> v.Same w :=
  Iff.intro
    (encodeBody_injective (part1Value_canonical_canonicalize v)
      (part1Value_canonical_canonicalize w))
    (congrArg encodeBody)

private theorem encode_eq_iff_same (v w : Part1Value) : encode v = encode w <-> v.Same w := by
  simp only [encode, List.cons.injEq, true_and, encodeBody_eq_iff_same]

private theorem storedKind_ofByte_byte (k : StoredKind) : StoredKind.ofByte k.byte = some k := by
  cases k <;> rfl

private theorem storedKind_ofByte_sound (b : Byte) (k : StoredKind)
    (h : StoredKind.ofByte b = some k) : b = k.byte := by
  unfold StoredKind.ofByte at h
  split at h <;> simp at h <;> (rw [<- h]; rfl)

/-- What decoding the encoding of a stored value checks: its length, its body, and
the verification of the payload. -/
private theorem decodeStored_encodeStored (M : Reval) (L : Limits) (verify : Part1Value -> Bool)
    (s : Stored) :
    decodeStored M L verify (encodeStored s) =
      (need ((encodeBody s.payload.canonicalize).length + 2 <= L.maxInputBytes)
        (.resourceLimit .inputBytes)).bind fun _ =>
          (decodeBody M L (encodeBody s.payload.canonicalize)).bind fun val =>
            (need (s.kind = .verifiable -> verify val = true) .unverified).bind fun _ =>
              .ok (Stored.mk s.kind val) := by
  unfold encodeStored encodeBody decodeStored
  simp only [need_pos, ok_bind, storedKind_ofByte_byte, part1Value_tag_not_reserved,
    (part1Value_part_and_tag _).2, List.length_cons]

private theorem decodeStored_encode_ok (M : Reval) (L : Limits) (verify : Part1Value -> Bool)
    (s : Stored) (hacc : Accepted M s.payload.canonicalize)
    (hfit : StoredFits M L (Stored.mk s.kind s.payload.canonicalize)) :
    decodeStored M L verify (encodeStored s) =
      (need (s.kind = .verifiable -> verify s.payload.canonicalize = true) .unverified).bind
        fun _ => .ok (Stored.mk s.kind s.payload.canonicalize) := by
  rw [decodeStored_encodeStored, need_pos hfit.2, ok_bind,
    decodeBody_encode_ok M L _ (part1Value_canonical_canonicalize _) hacc hfit.1, ok_bind]

private theorem decodeStored_encode_invalid (M : Reval) (L : Limits)
    (verify : Part1Value -> Bool) (s : Stored)
    (hfit : StoredFits M L (Stored.mk s.kind s.payload.canonicalize))
    (hacc : Not (Accepted M s.payload.canonicalize)) :
    decodeStored M L verify (encodeStored s) = .error .invalid := by
  rw [decodeStored_encodeStored, need_pos hfit.2, ok_bind,
    decodeBody_encode_invalid M L _ (part1Value_canonical_canonicalize _) hacc hfit.1]
  rfl

private theorem decodeStored_encode_limit (M : Reval) (L : Limits) (verify : Part1Value -> Bool)
    (s : Stored) (hfit : Not (StoredFits M L (Stored.mk s.kind s.payload.canonicalize))) :
    isResourceLimitDec (decodeStored M L verify (encodeStored s)) := by
  rw [decodeStored_encodeStored]
  by_cases hlen : (encodeBody s.payload.canonicalize).length + 2 <= L.maxInputBytes
  { rw [need_pos hlen, ok_bind]
    cases decodeBody_encode_limit M L _ (part1Value_canonical_canonicalize s.payload)
      (fun hbody => hfit (And.intro hbody hlen)) with
    | intro f hf => rw [hf]; exact Exists.intro f rfl }
  { rw [need_neg hlen]; exact Exists.intro .inputBytes rfl }

private theorem decodeStored_sound (M : Reval) (L : Limits) (verify : Part1Value -> Bool)
    (bs : List Byte) (s : Stored) (h : decodeStored M L verify bs = .ok s) :
    s.payload.Canonical /\ Accepted M s.payload /\ StoredFits M L s /\
      (s.kind = .verifiable -> verify s.payload = true) /\ bs = encodeStored s := by
  match bs with
  | [] | [_] | [_, _] => cases h
  | ver :: kb :: tag :: rest =>
    unfold decodeStored at h
    cases hk : StoredKind.ofByte kb with
    | none => simp [hk, bind_eq_ok_iff] at h
    | some kind =>
      cases hr : ReservedSlot.ofTag? tag with
      | some _ => simp [hk, hr, bind_eq_ok_iff] at h
      | none =>
        simp only [hk, hr, bind_eq_ok_iff, need_eq_ok_iff, Except.ok.injEq, exists_const] at h
        match h with
        | And.intro hver (And.intro _ (And.intro hlen (Exists.intro val
            (And.intro hdb (And.intro hvf hs))))) =>
          have hb := decodeBody_sound M L (tag :: rest) val hdb
          rw [<- hs]
          refine And.intro hb.1 (And.intro hb.2.1 (And.intro (And.intro hb.2.2.1 ?_)
            (And.intro hvf ?_)))
          { rw [<- hb.2.2.2]; exact hlen }
          { rw [hb.2.2.2, hver, storedKind_ofByte_sound kb kind hk]
            unfold encodeStored
            rw [part1Value_canonicalize_eq_self val hb.1] }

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

/-! ## Independence of `maxWork` -/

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

private theorem decodeAlgMinPoly_withMaxWork (L : Limits) (w : Nat) (field : LimitField)
    (cap : Nat) (bs : List Byte) :
    decodeAlgMinPoly { L with maxWork := w } field cap bs = decodeAlgMinPoly L field cap bs := by
  unfold decodeAlgMinPoly; simp only [decodeNfTerms_withMaxWork]

private theorem decodeScopeEntries_withMaxWork (L : Limits) (w : Nat) :
    forall (prev : Option Ident) (n : Nat) (bs : List Byte),
      decodeScopeEntries { L with maxWork := w } prev n bs = decodeScopeEntries L prev n bs
  | _, 0, _ => rfl
  | prev, n + 1, bs => by
    simp only [decodeScopeEntries, decodeScopeEntries_withMaxWork L w]

private theorem fields_withMaxWork (W : WireLimits) (w : Nat) :
    ({ W with maxWork := w } : WireLimits).fields = { W.fields with maxWork := w } := rfl

private theorem wireLimits_withMaxWork (L : Limits) (w : Nat) :
    wireLimits { L with maxWork := w } = { wireLimits L with maxWork := w } := rfl

private theorem decodeErasedPoly_withMaxWork (M : Reval) (W : WireLimits) (w : Nat)
    (b : Storage) (bs : List Byte) :
    decodeErasedPoly M { W with maxWork := w } b bs = decodeErasedPoly M W b bs := by
  have hnf : forall deg, (fun n => decodeNfCoeff { W.fields with maxWork := w } n deg) =
      (fun n => decodeNfCoeff W.fields n deg) :=
    fun deg => funext fun n => funext fun s => decodeNfCoeff_withMaxWork W.fields w n deg s
  unfold decodeErasedPoly
  simp only [fields_withMaxWork, decodePolyTail_withMaxWork, decodeAlgMinPoly_withMaxWork, hnf,
    M.recheck_work]
  rfl

private theorem readFields_withMaxWork (W : WireLimits) (w n : Nat) (tag : Byte)
    (bs : List Byte) :
    readFields { W with maxWork := w } n tag bs = readFields W n tag bs := by
  have ha : forall fl, readAlgebraic { W with maxWork := w } n fl bs = readAlgebraic W n fl bs := by
    intro fl
    unfold readAlgebraic
    simp only [fields_withMaxWork, decodeAlgMinPoly_withMaxWork]
  have hs : readScope { W with maxWork := w } n bs = readScope W n bs := by
    unfold readScope
    simp only [fields_withMaxWork, decodeScopeEntries_withMaxWork]
  unfold readFields
  simp only [ha, hs]
  rfl

private theorem checkClassFits_withMaxWork (M : Reval) (W : WireLimits) (w : Nat)
    (v : Part1Value) :
    v.checkClassFits M { W with maxWork := w } = v.checkClassFits M W := by
  unfold Part1Value.checkClassFits Part1Value.checkFields
  simp only [M.over_work]
  rfl

private theorem checkRecheck_withMaxWork (M : Reval) (L : Limits) (w : Nat) (v : Part1Value) :
    v.checkRecheck M { L with maxWork := w } = v.checkRecheck M L :=
  congrArg v.revalItem.bind (funext fun x => M.recheck_work L w x)

private theorem decodeValue_withMaxWork (M : Reval) (W : WireLimits) (w : Nat) (b : Storage)
    (bs : List Byte) :
    decodeValue M { W with maxWork := w } b bs = decodeValue M W b bs := by
  cases bs with
  | nil => rfl
  | cons _ _ =>
    simp only [decodeValue, admit, decodeErasedPoly_withMaxWork, readFields_withMaxWork,
      checkClassFits_withMaxWork, checkRecheck_withMaxWork]

private theorem decodeBody_withMaxWork (M : Reval) (L : Limits) (w : Nat) (bs : List Byte) :
    decodeBody M { L with maxWork := w } bs = decodeBody M L bs := by
  unfold decodeBody; rw [wireLimits_withMaxWork, decodeValue_withMaxWork]

private theorem decode_withMaxWork (M : Reval) (L : Limits) (w : Nat) (bs : List Byte) :
    decode M { L with maxWork := w } bs = decode M L bs := by
  match bs with
  | [] | [_] => rfl
  | _ :: _ :: _ => simp only [decode, decodeBody_withMaxWork]

private theorem decodeStored_withMaxWork (M : Reval) (L : Limits) (w : Nat)
    (verify : Part1Value -> Bool) (bs : List Byte) :
    decodeStored M { L with maxWork := w } verify bs = decodeStored M L verify bs := by
  match bs with
  | [] | [_] | [_, _] => rfl
  | _ :: _ :: _ :: _ => simp only [decodeStored, decodeBody_withMaxWork]

private theorem encodeChecked_withMaxWork (M : Reval) (held : Storage) (L : Limits) (w : Nat)
    (v : Part1Value) :
    encodeChecked M held { L with maxWork := w } v = encodeChecked M held L v := by
  unfold encodeChecked; rw [wireLimits_withMaxWork, checkClassFits_withMaxWork]

private theorem encodeStoredChecked_withMaxWork (M : Reval) (held : Storage) (L : Limits)
    (w : Nat) (s : Stored) :
    encodeStoredChecked M held { L with maxWork := w } s = encodeStoredChecked M held L s := by
  unfold encodeStoredChecked; rw [wireLimits_withMaxWork, checkClassFits_withMaxWork]

/-! ## Running an entry point on a quiet context -/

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
  refine And.intro (fun v => ?_) <| And.intro (fun _ => rfl) <| And.intro (fun _ _ h => h.symm) <|
    And.intro (fun _ _ _ h1 h2 => h1.trans h2) <| And.intro part1Value_cost_pos <|
    And.intro (fun x => ?_) <| And.intro (fun x => ?_) <| And.intro (fun p _ x => ?_) <|
    And.intro (fun m _ x => ?_) <| And.intro (fun mp emb x => ?_) <| And.intro (fun x f => ?_)
      (fun p => And.intro (erasedPoly_cost_bounds p).1 (erasedPoly_cost_bounds p).2.1)
  { exact And.intro (part1Value_canonical_canonicalize v)
      (And.intro (part1Value_canonicalize_idem v)
        (And.intro (part1Value_kind_canonicalize v)
          (And.intro (part1Value_tag_canonicalize v) (part1Value_canonicalize_eq_self v)))) }
  all_goals simp [ErasedPoly.cost, ringHeaderCost, polyTermsCost, polyTermCost, opCost, ratCost,
    nameCost, natBytes, storageAdd, storageZero]
  all_goals omega

/-- Proves `DataValueRoundTripAndSoundness`. -/
public theorem dataValueRoundTripAndSoundness : DataValueRoundTripAndSoundness := by
  have hok : forall (M : Reval) (L : Limits) (v : Part1Value),
      v.Canonical -> Accepted M v -> Fits M L v -> decode M L (encode v) = .ok v := by
    intro M L v hcan hacc hfit
    have h := decode_encode_ok M L v
    rw [part1Value_canonicalize_eq_self v hcan] at h
    exact h hacc hfit
  exact And.intro encode_lt_256 <| And.intro hok <| And.intro decode_encode_ok <|
    And.intro decode_encode_limit <|
    And.intro (fun M L v hfit hacc => decode_encode_invalid M L v hacc hfit) <|
    And.intro decode_sound (fun M L bs v => Iff.intro (decode_sound M L bs v) (fun h => by
      rw [h.2.2.2]; exact hok M L v h.1 h.2.1 h.2.2.1))

/-- Proves `DataValueInjectivityAndDigests`. -/
public theorem dataValueInjectivityAndDigests : DataValueInjectivityAndDigests := by
  refine And.intro encode_eq_iff_same <| And.intro (fun v w hv hw heq => ?_) <|
    And.intro (fun _ hash v w hsame => congrArg hash ((encode_eq_iff_same v w).mpr hsame))
      (fun _ hash M L bs v h => congrArg hash (decode_sound M L bs v h).2.2.2.symm)
  have hsame := (encode_eq_iff_same v w).mp heq
  unfold Part1Value.Same at hsame
  rwa [part1Value_canonicalize_eq_self v hv, part1Value_canonicalize_eq_self w hw] at hsame

/-- Proves `StrictRejectionAndReservedSlots`. -/
public theorem strictRejectionAndReservedSlots : StrictRejectionAndReservedSlots := by
  refine And.intro (fun _ _ => rfl) <| And.intro (fun _ _ _ => rfl) <|
    And.intro (fun M L b rest hne => ?_) <| And.intro (fun _ _ s _ => by cases s <;> rfl) <|
    And.intro (fun M L t rest hres hp1 => ?_) <|
    And.intro (fun M L v b rest hcan hfit hlen => ?_) <|
    And.intro (fun M L t rest hp1 hgt => ?_) decode_ne_unverified
  { cases rest with
    | nil => rfl
    | cons _ _ => simp [decode, need, hne, Except.bind] }
  { simp [decode, need, hres, hp1, Except.bind] }
  { have hread := (decodeValue_fitsOrLimit M (wireLimits L)
      (Storage.mk L.maxNodes L.maxStorageBytes) v hcan (b :: rest)).1
      (And.intro hfit.1 (And.intro hfit.2.1 hfit.2.2))
    unfold encode at hlen
    rw [part1Value_canonicalize_eq_self v hcan] at hlen
    unfold encode
    rw [part1Value_canonicalize_eq_self v hcan]
    unfold encodeBody at hlen hread
    unfold encodeBody
    simp only [List.length_cons, List.cons_append] at hlen hread
    simp only [List.cons_append, decode, decodeBody, need_pos, ok_bind,
      part1Value_tag_not_reserved, (part1Value_part_and_tag v).2]
    rw [need_pos (by simp only [List.length_append, List.length_cons]; omega), ok_bind, hread]
    rfl }
  { have hres : ReservedSlot.ofTag? t = none := by
      unfold ReservedSlot.ofTag?; split <;> first | rfl | (exact absurd hp1 (by decide))
    simp [decode, need, hres, hp1, Nat.not_le.mpr hgt, Except.bind] }

/-- Proves `StoredValueCodecAndVerification`. -/
public theorem storedValueCodecAndVerification : StoredValueCodecAndVerification := by
  refine And.intro storedKind_ofByte_byte <| And.intro storedKind_ofByte_sound <|
    And.intro (fun s t => ?_) <| And.intro (fun M L s => ?_) <|
    And.intro (fun M L verify v => ?_) <|
    And.intro (fun M L verify s hcan hacc hfit hvf => ?_) <|
    And.intro (fun M L verify v hcan hacc hfit hvf => ?_) <|
    And.intro decodeStored_encode_limit <| And.intro decodeStored_encode_invalid <|
    And.intro decodeStored_sound <| And.intro (fun M L v1 v2 s hne => ?_)
      (fun M L verify k r rest => ?_)
  { have hk : s.kind.byte = t.kind.byte <-> s.kind = t.kind := Iff.intro (fun h => by
      have h1 := congrArg StoredKind.ofByte h
      rw [storedKind_ofByte_byte, storedKind_ofByte_byte] at h1
      exact Option.some.inj h1) (congrArg StoredKind.byte)
    simp only [encodeStored, List.cons.injEq, true_and, hk, encodeBody_eq_iff_same]
    rfl }
  { have hres : ReservedSlot.ofTag? s.kind.byte = none := by cases s.kind <;> rfl
    have hp1 : isPart1DataTag s.kind.byte = false := by cases s.kind <;> decide
    simp [encodeStored, encodeBody, decode, need, hres, hp1, Except.bind] }
  { have hbody : forall rest,
        decodeStored M L verify (version :: v.canonicalize.tag :: rest) = .error .invalid := by
      intro rest
      cases rest with
      | nil => rfl
      | cons _ _ => simp [decodeStored, need, part1Value_tag_not_stored, Except.bind]
    exact hbody _ }
  { have hce := part1Value_canonicalize_eq_self s.payload hcan
    have h := decodeStored_encode_ok M L verify s
    rw [hce, need_pos hvf] at h
    exact h hacc hfit }
  { have hce := part1Value_canonicalize_eq_self v hcan
    have h := decodeStored_encode_ok M L verify (Stored.mk .verifiable v)
    dsimp only at h
    rw [hce, need_neg (by simp [hvf])] at h
    exact h hacc hfit }
  { have hn : forall (verify : Part1Value -> Bool) (val : Part1Value),
        need (s.kind = .verifiable -> verify val = true) .unverified = .ok () :=
      fun _ _ => need_pos (fun h => absurd h hne) _
    simp only [decodeStored_encodeStored, hn] }
  { have hr : ReservedSlot.ofTag? r.tag = some r := by cases r <;> rfl
    simp only [decodeStored, need_pos, ok_bind, storedKind_ofByte_byte, hr] }

/-- Proves `LimitMonotonicity`. -/
public theorem limitMonotonicity : LimitMonotonicity := by
  intro M L L' hL
  refine And.intro (fun bs => ?_) (fun verify bs => ?_)
  { have hm := decode_mono M hL bs
    exact And.intro hm.1 (And.intro hm.2.1 (And.intro hm.2.2.2 (decMono_resourceLimit hm))) }
  { have hm := decodeStored_mono M hL verify bs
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

/-- What a checked encoder has checked when it succeeds. -/
private theorem checked_ok {o : Option LimitField} {held : Storage} {L : Limits}
    {out bs : List Byte}
    (h : (match o with
      | some f => .error (.resourceLimit f)
      | none =>
        if L.maxNodes < held.nodes then .error (.resourceLimit .nodes)
        else if L.maxStorageBytes < held.bytes then .error (.resourceLimit .storageBytes)
        else if L.maxOutputBytes < out.length then .error (.resourceLimit .outputBytes)
        else .ok out : Dec (List Byte)) = .ok bs) :
    o = none /\ (held.nodes <= L.maxNodes /\ held.bytes <= L.maxStorageBytes) /\ out = bs := by
  cases o with
  | some _ => cases h
  | none =>
    dsimp only at h
    split at h; cases h
    split at h; cases h
    split at h; cases h
    injection h with h
    exact And.intro rfl (And.intro (And.intro (by omega) (by omega)) h)

/-- Proves `ContextAccountedEntryPoints`. -/
public theorem contextAccountedEntryPoints : ContextAccountedEntryPoints := by
  have hdata : forall (M : Reval) (held : Storage) (L : Limits) (v : Part1Value) (bs : List Byte),
      Accepted M v.canonicalize -> v.canonicalize.FitsBody M L ->
      encodeChecked M held L v = .ok bs -> bs.length <= L.maxInputBytes ->
      decode M L bs = .ok v.canonicalize := by
    intro M held L v bs hacc hfit henc hlen
    have hbs := (checked_ok henc).2.2
    rw [<- hbs] at hlen
    rw [<- hbs]
    exact decode_encode_ok M L v hacc (And.intro hfit hlen)
  have hstored : forall (M : Reval) (held : Storage) (L : Limits) (verify : Part1Value -> Bool)
      (s : Stored) (bs : List Byte),
      Accepted M s.payload.canonicalize -> s.payload.canonicalize.FitsBody M L ->
      encodeStoredChecked M held L s = .ok bs -> bs.length <= L.maxInputBytes ->
      (s.kind = .verifiable -> verify s.payload.canonicalize = true) ->
      decodeStored M L verify bs = .ok (Stored.mk s.kind s.payload.canonicalize) := by
    intro M held L verify s bs hacc hfit henc hlen hvf
    have hbs := (checked_ok henc).2.2
    rw [<- hbs] at hlen
    rw [<- hbs, decodeStored_encode_ok M L verify s hacc (And.intro hfit hlen), need_pos hvf]
    rfl
  have hfits : forall (M : Reval) (L : Limits) (c : Part1Value),
      c.checkClassFits M (wireLimits L) = none -> c.RecheckFits M L ->
      (c.cost M).nodes <= L.maxNodes /\ (c.cost M).bytes <= L.maxStorageBytes ->
      c.FitsBody M L := fun M L c hc hr hb =>
    And.intro ((classFits_eq_true_iff M (wireLimits L) c).mpr hc) (And.intro hr hb)
  exact And.intro (fun s steps hv => chargeMany_valid_and_limits steps s hv) <|
    And.intro (fun _ _ _ _ _ _ _ h => by unfold runIn; rw [h]) <|
    And.intro (fun _ s amounts r hv hd hle => runIn_quiet_of_work s amounts r hv hd hle) <|
    And.intro (fun M held sig => runIn_withBudget_eq sig (encodeChecked M held)
      (encodeChecked_withMaxWork M held)) <|
    And.intro (fun M held sig => runIn_withBudget_eq sig (encodeStoredChecked M held)
      (encodeStoredChecked_withMaxWork M held)) <|
    And.intro (fun M sig => runIn_withBudget_eq sig (decode M) (decode_withMaxWork M)) <|
    And.intro (fun M sig s w verify => runIn_withBudget_eq sig (fun L => decodeStored M L verify)
      (fun L w => decodeStored_withMaxWork M L w verify) s w) <|
    And.intro (fun M L v bs hacc hr henc => hdata M _ L v bs hacc
      (hfits M L _ (checked_ok henc).1 hr (checked_ok henc).2.1) henc) <|
    And.intro hdata <|
    And.intro (fun M L verify s bs hacc hr henc => hstored M _ L verify s bs hacc
      (hfits M L _ (checked_ok henc).1 hr (checked_ok henc).2.1) henc) hstored

end Kalyx.Proofs.Encoding.Codec
