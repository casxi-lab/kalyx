module

public import Kalyx.Statements.Encoding.CompositeEntryPoints
import Kalyx.Proofs.Encoding.Primitives
import Kalyx.Proofs.Encoding.Codec
import Kalyx.Proofs.Encoding.CompositeMonotonicity
import Kalyx.Proofs.Encoding.CompositePartOne
import Kalyx.Proofs.Encoding.CompositeRoundTrip
import Kalyx.Proofs.Encoding.KeyOrder
import Kalyx.Proofs.Encoding.Monotonicity
import Kalyx.Proofs.Encoding.RoundTrip
import Kalyx.Proofs.Encoding.SyntaxCodec
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: stored composite values and entry points, proofs

Proves the two statements of `Kalyx.Statements.Encoding.CompositeEntryPoints`:

* `StoredCompositeValues`: decoding a stored value is decoding its payload as a data value and
  then verifying it (`decode_stored`), so what holds of data values carries over;
* `CompositeContextEntryPoints`: no decoder and no checked encoder looks at `maxWork`
  (`decodeAt_withMaxWork`), and an entry point is its charges followed by one of these
  (`runIn_eq`).
-/

namespace Kalyx.Proofs.Encoding.CompositeEntryPoints

open Kalyx.Spec.Fields (Storage)
open Kalyx.Spec.Value (Limits)
open Kalyx.Spec.Context (CoreState Observations)
open Kalyx.Spec.Encoding
open Kalyx.Statements.Encoding
open Kalyx.Proofs.Encoding.Primitives
open Kalyx.Proofs.Encoding.RoundTrip
open Kalyx.Proofs.Encoding.Monotonicity
open Kalyx.Proofs.Encoding.Codec
open Kalyx.Proofs.Encoding.CompositeValues
open Kalyx.Proofs.Encoding.KeyOrder
open Kalyx.Proofs.Encoding.SyntaxCodec
open Kalyx.Proofs.Encoding.CompositeRoundTrip
open Kalyx.Proofs.Encoding.CompositeMonotonicity
open Kalyx.Proofs.Encoding.CompositePartOne

/-! ## Stored values -/

/-- A class byte is no tag of a data value. -/
private theorem ofByte_of_isDataTag {t : Byte} (h : isDataTag t = true) :
    StoredKind.ofByte t = none := by
  cases hk : StoredKind.ofByte t with
  | none => rfl
  | some k =>
    rw [storedKind_ofByte_sound t k hk] at h
    revert h; cases k <;> decide

private theorem decode_stored (M : Reval) (T : CommandTable) (L : Limits)
    (verify : DataValue -> Bool) (k : StoredKind) (t : Byte) (rest : List Byte) :
    StoredValue.decode M T L verify (version :: k.byte :: t :: rest) =
      if isDataTag t = true /\ L.maxInputBytes < rest.length + 3 then
        .error (.resourceLimit .inputBytes)
      else
        (DataValue.decode M T L (version :: t :: rest)).bind fun v =>
          (need (k = .verifiable -> verify v = true) .unverified).bind fun _ =>
            .ok (StoredValue.mk k v) := by
  simp only [StoredValue.decode, DataValue.decode, need_pos, ok_bind, storedKind_ofByte_byte]
  by_cases ht : isDataTag t = true
  · simp only [isDataTag_not_reserved ht, need_pos ht, ok_bind]
    by_cases hl : rest.length + 3 <= L.maxInputBytes
    · rw [ite_eq_right fun h => Nat.not_le.mpr h.2 hl, need_pos hl,
        need_pos (Nat.le_of_succ_le hl)]
      rfl
    · rw [ite_eq_left ⟨ht, Nat.not_le.mp hl⟩, need_neg hl]; rfl
  · rw [ite_eq_right fun h => ht h.1, need_neg ht]
    cases ReservedSlot.ofTag? t <;> rfl

/-- Any other input is `invalid`, whatever the limits and the verifier are. -/
private theorem decode_shape (bs : List Byte) :
    (exists k t rest, bs = version :: StoredKind.byte k :: t :: rest) \/
      forall (M : Reval) (T : CommandTable) (L : Limits) (verify : DataValue -> Bool),
        StoredValue.decode M T L verify bs = .error .invalid := by
  match bs with
  | [] | [_] | [_, _] => exact .inr fun _ _ _ _ => rfl
  | v :: b :: t :: rest =>
    by_cases hv : v = version
    · cases hk : StoredKind.ofByte b with
      | none =>
        exact .inr fun _ _ _ _ => by rw [StoredValue.decode, need_pos hv, hk]; rfl
      | some k => exact .inl ⟨k, t, rest, by rw [hv, storedKind_ofByte_sound b k hk]⟩
    · exact .inr fun _ _ _ _ => by rw [StoredValue.decode, need_neg hv]; rfl

/-- What decoding the encoding of a stored value checks: its length, its payload, and the
verification of it. -/
private theorem decode_encode (M : Reval) (T : CommandTable) (L : Limits)
    (verify : DataValue -> Bool) (s : StoredValue) :
    StoredValue.decode M T L verify s.encode =
      if L.maxInputBytes < s.payload.canonicalize.encodeBody.length + 2 then
        .error (.resourceLimit .inputBytes)
      else
        (DataValue.decode M T L s.payload.encode).bind fun v =>
          (need (s.kind = .verifiable -> verify v = true) .unverified).bind fun _ =>
            .ok (StoredValue.mk s.kind v) := by
  obtain ⟨bs, hb⟩ := encodeBody_eq_cons s.payload.canonicalize
  rw [StoredValue.encode, DataValue.encode, hb, decode_stored, List.length_cons]
  simp only [tag_isDataTag, true_and]

private theorem decode_fits (M : Reval) (T : CommandTable) (L : Limits)
    (verify : DataValue -> Bool) (s : StoredValue) (hw : s.payload.WellFormed)
    (hf : (StoredValue.mk s.kind s.payload.canonicalize).Fits M L) :
    StoredValue.decode M T L verify s.encode =
      (need (s.payload.canonicalize.Accepted M T) .invalid).bind fun _ =>
        (need (s.kind = .verifiable -> verify s.payload.canonicalize = true) .unverified).bind
          fun _ => .ok (StoredValue.mk s.kind s.payload.canonicalize) := by
  rw [decode_encode, ite_eq_right (Nat.not_lt.mpr hf.2), DataValue.encode,
    decode_good M T L (canonicalize_plain hw) (canonicalize_good hw)
      ⟨hf.1, Nat.le_of_succ_le hf.2⟩]
  cases need (s.payload.canonicalize.Accepted M T) .invalid <;> rfl

private theorem decodeStored_mono (M : Reval) (T : CommandTable) {L L' : Limits}
    (hL : LimitsLe L L') (verify : DataValue -> Bool) (bs : List Byte) :
    DecMono (StoredValue.decode M T L verify bs) (StoredValue.decode M T L' verify bs) := by
  match bs with
  | [] | [_] | [_, _] => exact decMono_refl _
  | _ :: k :: tag :: rest =>
    refine decMono_bind (decMono_refl _) fun _ => ?_
    cases StoredKind.ofByte k with
    | none => exact decMono_refl _
    | some _ =>
      cases ReservedSlot.ofTag? tag with
      | some _ => exact decMono_refl _
      | none =>
        exact decMono_bind (decMono_refl _) fun _ =>
          decMono_bind (need_resourceLimit_mono (Nat.le_trans . hL.inputBytes) .inputBytes)
            fun _ => decMono_bind (decodeBody_mono M T hL (tag :: rest)) fun _ => decMono_refl _

/-- For a tag that is none of the nine new ones, this is the decoder of the first part. -/
private theorem decodeStored_other (M : Reval) (T : CommandTable) (L : Limits)
    (verify : DataValue -> Bool) (bs : List Byte)
    (h : forall (k : StoredKind) (t : Byte) (rest : List Byte),
      bs = version :: k.byte :: t :: rest -> Not (t ∈ newTags)) :
    StoredValue.decode M T L verify bs =
      (decodeStored M L (fun a => verify (.atom a)) bs).map fun s =>
        StoredValue.mk s.kind (.atom s.payload) := by
  match bs, h with
  | [], _ | [_], _ | [_, _], _ => rfl
  | v :: b :: t :: rest, h =>
    simp only [StoredValue.decode, decodeStored, map_bind]
    by_cases hv : v = version
    · refine congrArg _ (funext fun _ => ?_)
      cases hk : StoredKind.ofByte b with
      | none => rfl
      | some k =>
        have ht := h k t rest (by rw [hv, storedKind_ofByte_sound b k hk])
        dsimp only
        cases hr : ReservedSlot.ofTag? t with
        | some _ => rfl
        | none =>
          simp only [map_bind, isDataTag_eq ht, decodeBody_other M T L hr ht]
          refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))
          cases decodeBody M L (t :: rest) <;> rfl
    · rw [need_neg hv]; rfl

private theorem storedKind_byte_inj {j k : StoredKind} (h : j.byte = k.byte) : j = k :=
  Option.some.inj ((storedKind_ofByte_byte j).symm.trans (h ▸ storedKind_ofByte_byte k))

private theorem encode_atom (k : StoredKind) (a : Part1Value) :
    (StoredValue.mk k (.atom a)).encode = encodeStored (Stored.mk k a) := by
  rw [StoredValue.encode, canonicalize_atom, encodeBody_atom]; rfl

/-- Proves `StoredCompositeValues`. -/
public theorem storedCompositeValues : StoredCompositeValues := by
  refine ⟨fun s t hs ht => ⟨fun h => ?_, fun h => ?_⟩, fun M T L s => ?_,
    fun M T L verify v => ?_, fun M T L verify s hc hw ha hf hv => ?_,
    fun M T L verify v hc hw ha hf hv => ?_, fun M T L verify s hw hf => ?_,
    fun M T L verify s hw hf ha => ?_, fun M T L verify bs s h => ?_,
    fun M T L v1 v2 s hk => ?_, fun M T L verify k r rest => ?_, fun M T L L' hL verify bs => ?_,
    encode_atom, decodeStored_other, decode_stored, fun s => ?_⟩
  · obtain ⟨hk, hp⟩ := List.cons.inj (List.cons.inj h).2
    exact ⟨storedKind_byte_inj hk, encodeBody_injective (canonicalize_plain hs)
      (canonicalize_good hs) (canonicalize_plain ht) hp⟩
  · rw [StoredValue.encode, StoredValue.encode, h.1, show s.payload.canonicalize = _ from h.2]
  · obtain ⟨k, v⟩ := s
    cases k <;> rfl
  · rw [DataValue.encode]
    obtain ⟨bs, hb⟩ := encodeBody_eq_cons v.canonicalize
    rw [hb]
    match bs with
    | [] => rfl
    | _ :: _ =>
      rw [StoredValue.decode, need_pos rfl, ok_bind, ofByte_of_isDataTag (tag_isDataTag _)]
  · obtain ⟨k, v⟩ := s
    have he : v.canonicalize = v := canonicalize_eq_self hc
    rw [decode_fits M T L verify _ hw (by rw [he]; exact hf), he, need_pos ha, ok_bind,
      need_pos hv]
    rfl
  · have he : v.canonicalize = v := canonicalize_eq_self hc
    rw [decode_fits M T L verify _ hw (by rw [he]; exact hf), he, need_pos ha, ok_bind,
      need_neg fun h => Bool.false_ne_true (hv.symm.trans (h rfl))]
    rfl
  · rw [decode_encode]
    by_cases hl : L.maxInputBytes < s.payload.canonicalize.encodeBody.length + 2
    · rw [ite_eq_left hl]; exact ⟨_, rfl⟩
    · rw [ite_eq_right hl]
      obtain ⟨f, he⟩ := compositeRoundTripAndSoundness.2.2.2.1 M T L s.payload hw fun h =>
        hf ⟨h.1, Nat.not_lt.mp hl⟩
      rw [he]; exact ⟨f, rfl⟩
  · rw [decode_fits M T L verify s hw hf, need_neg ha]; rfl
  · rcases decode_shape bs with ⟨k, t, rest, rfl⟩ | hi
    · rw [decode_stored] at h
      split at h
      · cases h
      · next hl =>
        obtain ⟨v, hd, h⟩ := (bind_eq_ok_iff _ _ _).mp h
        obtain ⟨_, hv, h⟩ := (bind_eq_ok_iff _ _ _).mp h
        cases h
        obtain ⟨hc, hw, ha, hf, he⟩ := (compositeRoundTripAndSoundness.2.2.2.2.2 M T L _ v).mp hd
        have hb : t :: rest = v.encodeBody :=
          (List.cons.inj (he.trans (encode_of_canonical hc))).2
        refine ⟨hc, hw, ha, ⟨hf.1, ?_⟩, (need_eq_ok_iff _ _ _).mp hv, ?_⟩
        · obtain ⟨bs, hs⟩ := encodeBody_eq_cons v
          have ht : isDataTag t = true := by
            rw [(List.cons.inj (hb.trans hs)).1]; exact tag_isDataTag v
          rw [<- hb]
          exact Nat.not_lt.mp fun h => hl ⟨ht, h⟩
        · rw [StoredValue.encode, canonicalize_eq_self hc, hb]
    · rw [hi] at h; cases h
  · rw [decode_encode, decode_encode]
    simp only [need_pos (P := s.kind = .verifiable -> _) fun h => absurd h hk]
  · have hr : ReservedSlot.ofTag? r.tag = some r := by cases r <;> rfl
    rw [StoredValue.decode, need_pos rfl, ok_bind, storedKind_ofByte_byte]
    dsimp only
    rw [hr]
  · have h := decodeStored_mono M T hL verify bs
    refine ⟨h.1, fun e he => ?_, decMono_resourceLimit h⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact h.2.1
    rcases List.mem_cons.mp he with rfl | he
    · exact h.2.2.1
    · rw [List.mem_singleton.mp he]; exact h.2.2.2
  · obtain ⟨k, v⟩ := s
    cases k <;> simp [StoredValue.verified]

/-! ## Independence of `maxWork` -/

private theorem readStages_withMaxWork (M : Reval) (W : WireLimits) (w : Nat)
    (read : Reader DataValue) (depth n : Nat) (stack : List (Stage DataValue)) (b : Storage)
    (bs : List Byte) :
    readStages M { W with maxWork := w } read depth n stack b bs =
      readStages M W read depth n stack b bs := by
  induction n generalizing stack b bs with
  | zero => rfl
  | succ n ih => simp only [readStages, ih]; rfl

private theorem readParts_withMaxWork (M : Reval) (W : WireLimits) (w : Nat)
    (read : Reader DataValue) (depth : Nat) (tag : Byte) (n : Nat) (b : Storage)
    (bs : List Byte) :
    readParts M { W with maxWork := w } read depth tag n b bs =
      readParts M W read depth tag n b bs := by
  simp only [readParts, readStages_withMaxWork]; rfl

private theorem readFunction_withMaxWork (W : WireLimits) (w : Nat) (read : Reader DataValue)
    (depth : Nat) (b : Storage) (bs : List Byte) :
    readFunction { W with maxWork := w } read depth b bs = readFunction W read depth b bs := by
  have h : readSyntax { W with maxWork := w } depth = readSyntax W depth :=
    funext fun p => readSyntax_congr (W := { W with maxWork := w }) (W' := W) rfl rfl depth p
  simp only [readFunction, h]; rfl

private theorem decodeAt_withMaxWork (M : Reval) (W : WireLimits) (w d : Nat) :
    DataValue.decodeAt M { W with maxWork := w } d = DataValue.decodeAt M W d := by
  have h (d : Nat) (p : Position) :
      readSyntax { W with maxWork := w } d p = readSyntax W d p :=
    readSyntax_congr (W := { W with maxWork := w }) (W' := W) rfl rfl d p
  induction d with
  | zero =>
    funext b bs
    rw [DataValue.decodeAt.eq_def M { W with maxWork := w }, DataValue.decodeAt.eq_def M W]
    simp only [decodeValue_withMaxWork]; rfl
  | succ d ih =>
    funext b bs
    rw [DataValue.decodeAt.eq_def M { W with maxWork := w }, DataValue.decodeAt.eq_def M W]
    simp only [decodeValue_withMaxWork, ih, h, readParts_withMaxWork, readFunction_withMaxWork]
    rfl

private theorem decodeBody_withMaxWork (M : Reval) (T : CommandTable) (L : Limits) (w : Nat)
    (bs : List Byte) :
    DataValue.decodeBody M T { L with maxWork := w } bs = DataValue.decodeBody M T L bs := by
  unfold DataValue.decodeBody; rw [wireLimits_withMaxWork, decodeAt_withMaxWork]

private theorem decode_withMaxWork (M : Reval) (T : CommandTable) (L : Limits) (w : Nat)
    (bs : List Byte) :
    DataValue.decode M T { L with maxWork := w } bs = DataValue.decode M T L bs := by
  match bs with
  | [] | [_] => rfl
  | _ :: _ :: _ => simp only [DataValue.decode, decodeBody_withMaxWork]

private theorem decodeStored_withMaxWork (M : Reval) (T : CommandTable)
    (verify : DataValue -> Bool) (L : Limits) (w : Nat) (bs : List Byte) :
    StoredValue.decode M T { L with maxWork := w } verify bs =
      StoredValue.decode M T L verify bs := by
  match bs with
  | [] | [_] | [_, _] => rfl
  | _ :: _ :: _ :: _ => simp only [StoredValue.decode, decodeBody_withMaxWork]

private theorem checkOutput_withMaxWork (M : Reval) (held : Storage) (L : Limits) (w : Nat)
    (v : DataValue) (out : List Byte) :
    v.checkOutput M held { L with maxWork := w } out = v.checkOutput M held L out := by
  have h : WireField.check M { wireLimits L with maxWork := w } =
      WireField.check M (wireLimits L) := by
    funext f
    cases f with
    | atom a =>
      unfold WireField.check Part1Value.checkFields
      simp only [M.over_work]
      rfl
    | _ => rfl
  have hc (c : DataValue) : c.checkClassFits M { wireLimits L with maxWork := w } =
      c.checkClassFits M (wireLimits L) := by
    unfold DataValue.checkClassFits DataValue.checkFields; rw [h]
  unfold DataValue.checkOutput; rw [wireLimits_withMaxWork, hc]

/-! ## Entry points -/

/-- The charges come first, and the outcome is theirs only when one of them fails. -/
private theorem runIn_eq {A : Type} (s : CoreState) (amounts : List Nat)
    (obs : Nat -> Observations) (r : Dec A) :
    runIn s amounts obs r =
      (match (chargeMany s (withObs amounts obs)).1 with
        | some f => .contextFailure f
        | none => .ofDec r, (chargeMany s (withObs amounts obs)).2) := by
  unfold runIn
  rcases chargeMany s (withObs amounts obs) with ⟨_ | _, _⟩ <;> rfl

private theorem runIn_map {A B : Type} (s : CoreState) (amounts : List Nat)
    (obs : Nat -> Observations) (g : A -> B) (r : Dec A) :
    runIn s amounts obs (r.map g) =
      ((runIn s amounts obs r).1.map g, (runIn s amounts obs r).2) := by
  unfold runIn
  rcases chargeMany s (withObs amounts obs) with ⟨_ | _, _⟩
  · rcases r with (_ | _ | _ | _) | _ <;> rfl
  · rfl

private theorem checkClassFits_atom (M : Reval) (W : WireLimits) (a : Part1Value) :
    (DataValue.atom a).checkClassFits M W = a.checkClassFits M W := by
  have h : (DataValue.atom a).checkFields M W = a.checkFields M W := by
    change firstLimitFailure (WireField.check M W) [.atom a] = _
    simp only [firstLimitFailure]
    cases h : WireField.check M W (.atom a) <;> exact h.symm
  rw [DataValue.checkClassFits, Part1Value.checkClassFits, h]; rfl

private theorem checkOutput_fits (M : Reval) (held : Storage) (L : Limits) (v : DataValue)
    (out : List Byte) :
    let fits := v.canonicalize.checkClassFits M (wireLimits L) = none /\
      held.nodes <= L.maxNodes /\ held.bytes <= L.maxStorageBytes /\
      out.length <= L.maxOutputBytes
    (fits -> v.checkOutput M held L out = .ok out) /\
      (Not fits -> isResourceLimitDec (v.checkOutput M held L out)) := by
  intro fits
  unfold DataValue.checkOutput
  by_cases h : fits
  · refine ⟨fun _ => ?_, fun hn => absurd h hn⟩
    rw [h.1]
    dsimp only
    rw [ite_eq_right (Nat.not_lt.mpr h.2.1), ite_eq_right (Nat.not_lt.mpr h.2.2.1),
      ite_eq_right (Nat.not_lt.mpr h.2.2.2)]
  · refine ⟨fun hf => absurd hf h, fun _ => ?_⟩
    split
    · exact ⟨_, rfl⟩
    · next hc =>
      split
      · exact ⟨_, rfl⟩
      split
      · exact ⟨_, rfl⟩
      split
      · exact ⟨_, rfl⟩
      · exact absurd ⟨hc, by omega, by omega, by omega⟩ h

/-- What a checked encoder returns is the encoding of a value that fits the limits. -/
private theorem checkOutput_ok {M : Reval} {held : Storage} {L : Limits} {v : DataValue}
    {out bs : List Byte}
    (hh : (held = v.canonicalize.cost M /\ v.canonicalize.checkRecheck M L = none) \/
      v.canonicalize.FitsBody M L)
    (h : v.checkOutput M held L out = .ok bs) : v.canonicalize.FitsBody M L /\ out = bs := by
  obtain ⟨hc, hb, he⟩ := checked_ok h
  refine ⟨?_, he⟩
  rcases hh with ⟨rfl, hr⟩ | hf
  · exact ⟨hc, hr, hb⟩
  · exact hf

/-- Proves `CompositeContextEntryPoints`. -/
public theorem compositeContextEntryPoints : CompositeContextEntryPoints := by
  refine ⟨fun s w hw => ⟨?_, ?_, ?_, ?_⟩, fun M T held L v bs => ?_,
    fun M T held L verify s bs => ?_, fun s => ⟨?_, ?_, ?_, ?_⟩,
    fun M held s obs a => ⟨fun sig sig1 h => ?_, fun k sig sig1 h => ?_⟩,
    fun M T sig s obs bs => ⟨fun h => ?_, fun h verify => ?_⟩,
    fun s obs => ⟨fun M held sig v => runIn_eq .., fun M held sig x => runIn_eq ..,
      fun M T sig bs => runIn_eq .., fun M T sig verify bs => runIn_eq ..⟩,
    fun M held L v => ⟨(checkOutput_fits M held L v v.encode).1,
      (checkOutput_fits M held L v v.encode).2,
      fun k => checkOutput_fits M held L v (StoredValue.mk k v).encode⟩⟩
  · exact fun M held sig v h => runIn_withBudget_eq sig (fun L v => v.encodeChecked M held L)
      (fun L w v => checkOutput_withMaxWork M held L w v _) s w v h.1 h.2.1 hw h.2.2
  · exact fun M held sig x h => runIn_withBudget_eq sig (fun L x => x.encodeChecked M held L)
      (fun L w x => checkOutput_withMaxWork M held L w x.payload _) s w x h.1 h.2.1 hw h.2.2
  · exact fun M T sig bs h => runIn_withBudget_eq sig (DataValue.decode M T)
      (decode_withMaxWork M T) s w bs h.1 h.2.1 hw h.2.2
  · exact fun M T sig verify bs h => runIn_withBudget_eq sig
      (fun L => StoredValue.decode M T L verify) (decodeStored_withMaxWork M T verify)
        s w bs h.1 h.2.1 hw h.2.2
  · intro c hv ha hh h hl
    obtain ⟨hf, rfl⟩ := checkOutput_ok hh h
    exact compositeRoundTripAndSoundness.2.2.1 M T L v hv ha ⟨hf, hl⟩
  · intro c hv ha hh h hl hy
    obtain ⟨hf, rfl⟩ := checkOutput_ok hh h
    rw [decode_fits M T L verify s hv ⟨hf, hl⟩, need_pos ha, ok_bind, need_pos hy]
    rfl
  · exact fun M held sig v h => (runIn_quiet_of_work s _ _ h.1 h.2.1 h.2.2).1
  · exact fun M held sig x h => (runIn_quiet_of_work s _ _ h.1 h.2.1 h.2.2).1
  · exact fun M T sig bs h => (runIn_quiet_of_work s _ _ h.1 h.2.1 h.2.2).1
  · exact fun M T sig verify bs h => (runIn_quiet_of_work s _ _ h.1 h.2.1 h.2.2).1
  · dsimp only [DataValue.encodeIn, encodeIn]
    rw [h, DataValue.encodeChecked, DataValue.checkOutput, canonicalize_atom, checkClassFits_atom,
      (compositeExtendsPartOne.1 a).1]
    rfl
  · dsimp only [StoredValue.encodeIn, encodeStoredIn]
    rw [h, StoredValue.encodeChecked, DataValue.checkOutput, canonicalize_atom,
      checkClassFits_atom, encode_atom]
    rfl
  · dsimp only [DataValue.decodeIn, decodeIn]
    rw [compositeExtendsPartOne.2.2 M T _ bs h, runIn_map]
  · dsimp only [StoredValue.decodeIn, decodeStoredIn]
    rw [decodeStored_other M T _ verify bs fun k t rest hb => h t (by rw [hb]; rfl), runIn_map]

end Kalyx.Proofs.Encoding.CompositeEntryPoints
