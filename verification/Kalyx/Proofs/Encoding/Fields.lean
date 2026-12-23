module

public import Kalyx.Spec.Encoding.Codec
import Kalyx.Proofs.Encoding.Primitives
public import Kalyx.Proofs.Encoding.Values
public import Kalyx.Proofs.Encoding.RoundTrip
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding Part 1: round-trip, over-limit, and soundness proofs of whole values

Continues `Kalyx.Proofs.Encoding.RoundTrip` with the readers of the kinds other
than polynomials and with `readFields`, `decodeValue`, `decodeBody` and `decode`:
* an encoding reads back within the limits, and fails with a resource limit
  otherwise;
* whatever is read has one spelling;
* a value that is not `Accepted` fails with `invalid`, once it fits;
* `decode` never reports `unverified`.
-/

namespace Kalyx.Proofs.Encoding.Fields

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Value (Limits isFiniteBinary64Bits stringLt)
open Kalyx.Spec.Encoding
open Kalyx.Proofs.Encoding.Primitives
open Kalyx.Proofs.Encoding.Values
open Kalyx.Proofs.Encoding.RoundTrip

/-! ## Conditions that the fields show by themselves -/

private theorem decFitsOrLimit_dite {A : Type} {c : Prop} [Decidable c] {f : c -> Dec A}
    {g : Not c -> Dec A} {P : Prop} {a : A} (hc : c) (h : DecFitsOrLimit (f hc) P a) :
    DecFitsOrLimit (dite c f g) P a := by
  rw [dite_eq_left hc]; exact h

private theorem dite_eq_ok_iff {A : Type} {c : Prop} [Decidable c] (f : c -> Dec A)
    (k : Rejection) (a : A) :
    (if h : c then f h else .error k) = .ok a <-> exists h : c, f h = .ok a := by
  by_cases hc : c <;> simp [hc]

/-! ## One-byte codes -/

/-- What a reader needs of a one-byte code: the byte of every item reads back, an
accepted byte is the one of its item, and no byte reports `unverified`. -/
private class ByteCode {E : Type} (dec : Byte -> Dec E) (enc : outParam (E -> Byte)) : Prop where
  back : forall e, dec (enc e) = .ok e
  sound : forall b e, dec b = .ok e -> b = enc e
  ne_unv : forall b, Ne (dec b) (.error .unverified)

/-- Proves the third law of `ByteCode` for the decoder `f` of a code table. -/
local macro "table_ne_unv" f:ident : tactic =>
  `(tactic| (intro b; unfold $f; split <;> (intro h; cases h)))

private instance : ByteCode decodeTruthByte encodeTruth where
  back e := by cases e <;> rfl
  sound := decodeTruthByte_sound
  ne_unv := by table_ne_unv decodeTruthByte

private instance : ByteCode decodeEvidenceByte encodeEvidence where
  back e := by cases e <;> rfl
  sound := decodeEvidenceByte_sound
  ne_unv := by table_ne_unv decodeEvidenceByte

private instance : ByteCode decodeCompletenessByte encodeCompleteness where
  back e := by cases e <;> rfl
  sound := decodeCompletenessByte_sound
  ne_unv := by table_ne_unv decodeCompletenessByte

private instance : ByteCode decodeGuaranteeByte encodeGuarantee where
  back e := by cases e <;> rfl
  sound := decodeGuaranteeByte_sound
  ne_unv := by table_ne_unv decodeGuaranteeByte

private instance : ByteCode NamedConstant.ofByte NamedConstant.byte where
  back e := by cases e <;> rfl
  sound := namedConstant_ofByte_sound
  ne_unv := by table_ne_unv NamedConstant.ofByte

private instance : ByteCode RoundingMode.ofByte RoundingMode.byte where
  back e := by cases e <;> rfl
  sound := roundingMode_ofByte_sound
  ne_unv := by table_ne_unv RoundingMode.ofByte

private instance : ByteCode NumericMethod.ofByte NumericMethod.byte where
  back e := by cases e <;> rfl
  sound b e h := by
    unfold NumericMethod.ofByte at h; split at h <;> simp at h <;> (rw [<- h]; rfl)
  ne_unv := by table_ne_unv NumericMethod.ofByte

private instance : ByteCode decodeRelationByte relationByte where
  back e := by cases e <;> rfl
  sound b e h := by
    unfold decodeRelationByte at h; split at h <;> simp at h <;> (rw [<- h]; rfl)
  ne_unv := by table_ne_unv decodeRelationByte

private theorem code_fitsOrLimit {E : Type} {dec : Byte -> Dec E} {enc : E -> Byte}
    [ByteCode dec enc] (e : E) (rest : List Byte) :
    DecFitsOrLimit (readEnumByte dec (enc e :: rest)) True (e, rest) := by
  simp only [readEnumByte, ByteCode.back (dec := dec) e]; exact decFitsOrLimit_ok (e, rest)

private theorem code_ok {E : Type} {dec : Byte -> Dec E} {enc : E -> Byte} [ByteCode dec enc]
    {bs : List Byte} {p : Prod E (List Byte)} (h : readEnumByte dec bs = .ok p) :
    bs = enc p.1 :: p.2 := by
  obtain ⟨b, hb, he⟩ := readEnumByte_eq_ok dec bs p.1 p.2 h
  rw [hb, ByteCode.sound b p.1 he]

private theorem code_ne_unv {E : Type} {dec : Byte -> Dec E} {enc : E -> Byte} [ByteCode dec enc]
    (bs : List Byte) : Ne (readEnumByte dec bs) (.error .unverified) :=
  readEnumByte_ne_unv dec ByteCode.ne_unv bs

/-! ## Field readers: reading an encoding back -/

/-- The read `r` of the fields of `v` gives `v` and the bytes `rest` back or fails
with a resource limit. The exact condition `P` for the former stays abstract: the
checks on the fields and enough nodes imply it. -/
private def ReadsBack (M : Reval) (W : WireLimits) (n : Nat) (v : Part1Value)
    (rest : List Byte) (r : Dec (Prod Part1Value (List Byte))) : Prop :=
  exists P : Prop,
    DecFitsOrLimit r P (v, rest) /\ (v.checkFields M W = none -> (v.cost M).nodes <= n -> P)

private theorem decodeRat_fitsOrLimit (W : WireLimits) (f : RawFraction) (hred : f.Reduced)
    (rest : List Byte) :
    DecFitsOrLimit (decodeFraction W.maxIntegerBits false (encodeFraction f ++ rest))
      (FractionFits W.maxIntegerBits f) (f, rest) :=
  decodeFraction_fitsOrLimit W.maxIntegerBits false f hred (fun h => by cases h) rest

private theorem readBits_fitsOrLimit (W : WireLimits) (n : Nat) (hn : 1 <= n)
    (rest : List Byte) :
    DecFitsOrLimit (readBits W (encodeNat n ++ rest)) (n <= W.bitCount)
      (Subtype.mk n hn, rest) :=
  decFitsOrLimit_congr (Iff.of_eq (and_true _))
    (decFitsOrLimit_bind (readSize_fitsOrLimit .integerBits W.bitCount n rest) (fun _ =>
      decFitsOrLimit_dite hn (decFitsOrLimit_ok _)))

private theorem readPrecision_readsBack (M : Reval) (W : WireLimits) (n bits : Nat)
    (hpos : 1 <= bits) (mode : RoundingMode) (atol rtol : RawFraction) (ig mg it : Nat)
    (hcan : atol.Reduced /\ rtol.Reduced) (rest : List Byte) :
    ReadsBack M W n (.precision bits hpos mode atol rtol ig mg it) rest
      (readPrecision W
        ((encodeBody (.precision bits hpos mode atol rtol ig mg it)).tail ++ rest)) := by
  simp only [encodeBody, List.tail_cons, List.append_assoc, List.cons_append, List.nil_append]
  unfold readPrecision
  refine ⟨_, decFitsOrLimit_bind (readBits_fitsOrLimit W bits hpos _) (fun _ =>
    decFitsOrLimit_bind (code_fitsOrLimit mode _) (fun _ =>
      decFitsOrLimit_bind (decodeRat_fitsOrLimit W atol hcan.1 _) (fun _ =>
        decFitsOrLimit_bind (decodeRat_fitsOrLimit W rtol hcan.2 _) (fun _ =>
          decFitsOrLimit_bind (readSize_fitsOrLimit .integerBits W.guardBits ig _) (fun _ =>
            decFitsOrLimit_bind (readSize_fitsOrLimit .integerBits (W.bitCount - bits) mg _)
              (fun _ => decFitsOrLimit_map _
                (readSize_fitsOrLimit .integerBits W.iterations it _))))))), fun hf _ => ?_⟩
  simp only [Part1Value.checkFields, firstExceeded_cons, exceeds_eq_none_iff,
    checkFracFits_eq_none_iff] at hf
  exact ⟨by omega, trivial, hf.2.1, hf.2.2.1, hf.2.2.2.1, by omega, hf.2.2.2.2.1⟩

private theorem readRealBall_readsBack (M : Reval) (W : WireLimits) (n : Nat)
    (lo hi : RawFraction) (hle : lo.toRat <= hi.toRat) (g : Guarantee) (bits wb bb : Nat)
    (hpos : 1 <= bits) (hwb : bits <= wb) (m : NumericMethod)
    (hcan : lo.Reduced /\ hi.Reduced) (rest : List Byte) :
    ReadsBack M W n (.realBall lo hi hle g bits wb bb hpos hwb m) rest
      (readRealBall W
        ((encodeBody (.realBall lo hi hle g bits wb bb hpos hwb m)).tail ++ rest)) := by
  simp only [encodeBody, List.tail_cons, List.append_assoc, List.cons_append, List.nil_append]
  unfold readRealBall
  refine ⟨_, decFitsOrLimit_bind (decodeRat_fitsOrLimit W lo hcan.1 _) (fun _ =>
    decFitsOrLimit_bind (decodeRat_fitsOrLimit W hi hcan.2 _) (fun _ =>
      decFitsOrLimit_dite hle (decFitsOrLimit_bind (code_fitsOrLimit g _) (fun _ =>
        decFitsOrLimit_bind (readBits_fitsOrLimit W bits hpos _) (fun _ =>
          decFitsOrLimit_bind (readSize_fitsOrLimit .integerBits W.bitCount wb _) (fun _ =>
            decFitsOrLimit_dite hwb
              (decFitsOrLimit_bind (readSize_fitsOrLimit .integerBits W.bitCount bb _) (fun _ =>
                decFitsOrLimit_map _ (code_fitsOrLimit m _))))))))), fun hf _ => ?_⟩
  simp only [Part1Value.checkFields, firstExceeded_cons, exceeds_eq_none_iff,
    checkFracFits_eq_none_iff] at hf
  exact ⟨hf.1, hf.2.1, trivial, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, trivial⟩

private theorem readComplexBall_readsBack (M : Reval) (W : WireLimits) (n : Nat)
    (rlo rhi ilo ihi : RawFraction) (hre : rlo.toRat <= rhi.toRat) (him : ilo.toRat <= ihi.toRat)
    (g : Guarantee) (bits wb rb ib : Nat) (hpos : 1 <= bits) (hwb : bits <= wb)
    (m : NumericMethod)
    (hcan : rlo.Reduced /\ rhi.Reduced /\ ilo.Reduced /\ ihi.Reduced) (rest : List Byte) :
    ReadsBack M W n (.complexBall rlo rhi ilo ihi hre him g bits wb rb ib hpos hwb m) rest
      (readComplexBall W
        ((encodeBody (.complexBall rlo rhi ilo ihi hre him g bits wb rb ib hpos hwb m)).tail ++
          rest)) := by
  simp only [encodeBody, List.tail_cons, List.append_assoc, List.cons_append, List.nil_append]
  unfold readComplexBall
  refine ⟨_, decFitsOrLimit_bind (decodeRat_fitsOrLimit W rlo hcan.1 _) (fun _ =>
    decFitsOrLimit_bind (decodeRat_fitsOrLimit W rhi hcan.2.1 _) (fun _ =>
      decFitsOrLimit_bind (decodeRat_fitsOrLimit W ilo hcan.2.2.1 _) (fun _ =>
        decFitsOrLimit_bind (decodeRat_fitsOrLimit W ihi hcan.2.2.2 _) (fun _ =>
          decFitsOrLimit_dite ⟨hre, him⟩ (decFitsOrLimit_bind (code_fitsOrLimit g _) (fun _ =>
            decFitsOrLimit_bind (readBits_fitsOrLimit W bits hpos _) (fun _ =>
              decFitsOrLimit_bind (readSize_fitsOrLimit .integerBits W.bitCount wb _) (fun _ =>
                decFitsOrLimit_dite hwb
                  (decFitsOrLimit_bind (readSize_fitsOrLimit .integerBits W.bitCount rb _)
                    (fun _ =>
                      decFitsOrLimit_bind (readSize_fitsOrLimit .integerBits W.bitCount ib _)
                        (fun _ => decFitsOrLimit_map _ (code_fitsOrLimit m _)))))))))))),
    fun hf _ => ?_⟩
  simp only [Part1Value.checkFields, firstExceeded_cons, exceeds_eq_none_iff,
    checkFracFits_eq_none_iff] at hf
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := hf
  exact ⟨h1, h2, h3, h4, trivial, h5, h6, h7, h8, trivial⟩

private theorem readRoundedReal_readsBack (M : Reval) (W : WireLimits) (n : Nat)
    (val : RawFraction) (mode : RoundingMode) (bits : Nat) (hpos : 1 <= bits) (r : Ordering)
    (hcan : val.Reduced) (rest : List Byte) :
    ReadsBack M W n (.roundedReal val mode bits hpos r) rest
      (readRoundedReal W ((encodeBody (.roundedReal val mode bits hpos r)).tail ++ rest)) := by
  simp only [encodeBody, List.tail_cons, List.append_assoc, List.cons_append, List.nil_append]
  unfold readRoundedReal
  refine ⟨_, decFitsOrLimit_bind (decodeRat_fitsOrLimit W val hcan _) (fun _ =>
    decFitsOrLimit_bind (code_fitsOrLimit mode _) (fun _ =>
      decFitsOrLimit_bind (readBits_fitsOrLimit W bits hpos _) (fun _ =>
        decFitsOrLimit_map _ (code_fitsOrLimit r _)))), fun hf _ => ?_⟩
  simp only [Part1Value.checkFields, firstExceeded_cons, exceeds_eq_none_iff,
    checkFracFits_eq_none_iff] at hf
  exact ⟨hf.1, trivial, hf.2.1, trivial⟩

private theorem readScope_readsBack (M : Reval) (W : WireLimits) (n : Nat)
    (es : List (Prod Ident PropertyMask))
    (hs : es.Pairwise fun a b => stringLt a.1.name b.1.name) (rest : List Byte) :
    ReadsBack M W n (.assumptionScope es hs) rest
      (readScope W n ((encodeBody (.assumptionScope es hs)).tail ++ rest)) := by
  simp only [encodeBody, encodeScopeEntries, List.tail_cons, List.append_assoc]
  unfold readScope
  refine ⟨_, decFitsOrLimit_bind (readSize_fitsOrLimit .nodes n es.length _) (fun _ =>
    decFitsOrLimit_bind (decodeScopeEntries_fitsOrLimit W.fields none es rest hs
      (fun _ h => by cases h)) (fun _ => decFitsOrLimit_dite hs (decFitsOrLimit_ok _))),
    fun hf hn => ⟨?_, ?_, trivial⟩⟩
  · have h := (scopeCost_bounds es).2.2
    have hn' : (scopeCost es).nodes <= n := hn
    omega
  · simpa only [Part1Value.checkFields, firstLimitFailure_eq_none_iff, exceeds_eq_none_iff] using hf

private theorem readAlgebraic_readsBack (M : Reval) (W : WireLimits) (n : Nat) (fl : AlgFlavor)
    (a : AlgNumber) (hcan : a.Canonical) (rest : List Byte) :
    ReadsBack M W n (.algebraic fl a) rest
      (readAlgebraic W n fl ((encodeBody (.algebraic fl a)).tail ++ rest)) := by
  obtain ⟨mp, ri, hint⟩ := a
  obtain ⟨hmp, rfl⟩ : mp.Canonical /\ hint = none := hcan
  simp only [encodeBody, List.tail_cons, List.append_assoc]
  have key (field : LimitField) (cap : Nat) :=
    decFitsOrLimit_bind
      (f := fun p => (readSize .exponent W.fields.maxExponent p.2).map fun q =>
        (Part1Value.algebraic fl (AlgNumber.mk p.1 q.1 none), q.2))
      (decodeAlgMinPoly_fitsOrLimit W.fields field cap mp hmp _)
      (fun _ => decFitsOrLimit_map _ (readSize_fitsOrLimit .exponent W.fields.maxExponent ri rest))
  have hlen := algNumber_lower_le_nodes M fl (AlgNumber.mk mp ri none)
  cases fl with
  | realAlgebraic | complexAlgebraic =>
    refine ⟨_, key .nodes n, fun hf hn => ?_⟩
    simp only [Part1Value.checkFields, firstExceeded_cons, exceeds_eq_none_iff] at hf
    exact ⟨⟨hf.1, Nat.le_trans (hlen (by simp)) hn⟩, hf.2.1⟩
  | algebraicConstant | complexAlgebraicConstant =>
    refine ⟨_, key .inputBytes W.fields.maxInputBytes, fun hf _ => ?_⟩
    simp only [Part1Value.checkFields, firstExceeded_cons, exceeds_eq_none_iff] at hf
    exact ⟨⟨hf.2.1.1, hf.1⟩, hf.2.1.2.1⟩

private theorem readFields_algebraic (W : WireLimits) (n : Nat) (fl : AlgFlavor)
    (bs : List Byte) : readFields W n fl.tag bs = readAlgebraic W n fl bs := by
  cases fl <;> rfl

private theorem readFields_structured (W : WireLimits) (n : Nat) (sk : StructuredKind)
    (bs : List Byte) :
    readFields W n sk.tag bs = (decodeByteSeq .inputBytes W.maxInputBytes bs).map fun p =>
      (Part1Value.structured sk p.1, p.2) := by
  cases sk <;> rfl

private theorem readFields_readsBack (M : Reval) (W : WireLimits) (n : Nat) (v : Part1Value)
    (hcan : v.Canonical) (hp : Ne v.tag 0x4E) (rest : List Byte) :
    ReadsBack M W n v rest (readFields W n v.tag ((encodeBody v).tail ++ rest)) := by
  have input (bs : List UInt8) := decodeByteSeq_fitsOrLimit .inputBytes W.maxInputBytes bs rest
  cases v with
  | number f =>
    exact ⟨_, decFitsOrLimit_map _ (decodeRat_fitsOrLimit W f hcan rest),
      fun hf _ => (checkFracFits_eq_none_iff W.fields f).mp hf⟩
  | polynomial p => exact absurd rfl hp
  | binary64 x =>
    have hlt : x.bits < 2 ^ 64 := by
      have hf := x.finite; unfold isFiniteBinary64Bits at hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf; exact hf.1
    exact ⟨True, decFitsOrLimit_bind_true (decodeU64BE_encode x.bits rest hlt)
      (decFitsOrLimit_dite x.finite (decFitsOrLimit_ok _)), fun _ _ => trivial⟩
  | algebraic fl a =>
    exact (readFields_algebraic W n fl _).symm ▸ readAlgebraic_readsBack M W n fl a hcan rest
  | symbol x =>
    have h := decFitsOrLimit_map
      (fun p : Prod Ident (List Byte) => (Part1Value.symbol p.1, p.2))
      (decodeIdent_fitsOrLimit .inputBytes W.maxInputBytes x rest)
    exact ⟨_, h, fun hf _ => (exceeds_eq_none_iff _ _ _).mp hf⟩
  | constant c => exact ⟨_, decFitsOrLimit_map _ (code_fitsOrLimit c rest), fun _ _ => trivial⟩
  | truth t => exact ⟨_, decFitsOrLimit_map _ (code_fitsOrLimit t rest), fun _ _ => trivial⟩
  | evidence e => exact ⟨_, decFitsOrLimit_map _ (code_fitsOrLimit e rest), fun _ _ => trivial⟩
  | query t e bs =>
    exact ⟨_, decFitsOrLimit_bind (code_fitsOrLimit t _) (fun _ =>
      decFitsOrLimit_bind (code_fitsOrLimit e _) (fun _ => decFitsOrLimit_map _ (input bs))),
      fun hf _ => ⟨trivial, trivial,
        (exceeds_eq_none_iff _ _ _).mp ((firstExceeded_cons _ _).mp hf).1⟩⟩
  | relation c bs =>
    exact ⟨_, decFitsOrLimit_bind (code_fitsOrLimit c _) (fun _ =>
      decFitsOrLimit_map _ (input bs)),
      fun hf _ => ⟨trivial, (exceeds_eq_none_iff _ _ _).mp ((firstExceeded_cons _ _).mp hf).1⟩⟩
  | precision => exact readPrecision_readsBack M W n _ _ _ _ _ _ _ _ hcan rest
  | realBall => exact readRealBall_readsBack M W n _ _ _ _ _ _ _ _ _ _ hcan rest
  | complexBall => exact readComplexBall_readsBack M W n _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcan rest
  | roundedReal => exact readRoundedReal_readsBack M W n _ _ _ _ _ hcan rest
  | assumptionScope es hs => exact readScope_readsBack M W n es hs rest
  | structured sk bs =>
    exact ⟨_, (readFields_structured W n sk _).symm ▸ decFitsOrLimit_map _ (input bs),
      fun hf _ => (exceeds_eq_none_iff _ _ _).mp ((firstExceeded_cons _ _).mp hf).1⟩

/-! ## Field readers: whatever is read has one spelling -/

/-- What was read, a value and the bytes after it, is the canonical spelling of `bs`
after `tag`. -/
private def SpelledBy (tag : Byte) (bs : List Byte) (x : Prod Part1Value (List Byte)) : Prop :=
  x.1.Canonical /\ x.1.tag = tag /\ bs = (encodeBody x.1).tail ++ x.2

private theorem readBits_ok {W : WireLimits} {bs : List Byte}
    {p : Prod (Subtype fun n : Nat => 1 <= n) (List Byte)} (h : readBits W bs = .ok p) :
    bs = encodeNat p.1.1 ++ p.2 := by
  simp only [readBits, bind_eq_ok_iff, dite_eq_ok_iff, Except.ok.injEq] at h
  obtain ⟨q, hq, _, rfl⟩ := h
  exact (readSize_sound _ _ _ _ _ hq).2

private theorem readPrecision_sound {W : WireLimits} {bs : List Byte}
    {x : Prod Part1Value (List Byte)} (h : readPrecision W bs = .ok x) : SpelledBy 0x40 bs x := by
  simp only [readPrecision, bind_eq_ok_iff, map_eq_ok_iff] at h
  obtain ⟨pb, hb, pm, hm, pa, ha, pr, hr, pig, hig, pmg, hmg, pit, hit, rfl⟩ := h
  have ha := decodeFraction_sound _ _ _ _ _ ha
  have hr := decodeFraction_sound _ _ _ _ _ hr
  refine ⟨⟨ha.1, hr.1⟩, rfl, ?_⟩
  rw [readBits_ok hb, code_ok hm, ha.2.2.2, hr.2.2.2, (readSize_sound _ _ _ _ _ hig).2,
    (readSize_sound _ _ _ _ _ hmg).2, (readSize_sound _ _ _ _ _ hit).2]
  simp [encodeBody]

private theorem readRealBall_sound {W : WireLimits} {bs : List Byte}
    {x : Prod Part1Value (List Byte)} (h : readRealBall W bs = .ok x) : SpelledBy 0x41 bs x := by
  simp only [readRealBall, bind_eq_ok_iff, map_eq_ok_iff, dite_eq_ok_iff] at h
  obtain ⟨plo, hlo, phi, hhi, _, pg, hg, pb, hb, pw, hw, _, pbb, hbb, pm, hm, rfl⟩ := h
  have hlo := decodeFraction_sound _ _ _ _ _ hlo
  have hhi := decodeFraction_sound _ _ _ _ _ hhi
  refine ⟨⟨hlo.1, hhi.1⟩, rfl, ?_⟩
  rw [hlo.2.2.2, hhi.2.2.2, code_ok hg, readBits_ok hb, (readSize_sound _ _ _ _ _ hw).2,
    (readSize_sound _ _ _ _ _ hbb).2, code_ok hm]
  simp [encodeBody]

private theorem readComplexBall_sound {W : WireLimits} {bs : List Byte}
    {x : Prod Part1Value (List Byte)} (h : readComplexBall W bs = .ok x) :
    SpelledBy 0x42 bs x := by
  simp only [readComplexBall, bind_eq_ok_iff, map_eq_ok_iff, dite_eq_ok_iff] at h
  obtain ⟨prlo, h1, prhi, h2, pilo, h3, pihi, h4, _, pg, hg, pb, hb, pw, hw, _, prb, hrb, pib, hib,
    pm, hm, rfl⟩ := h
  have h1 := decodeFraction_sound _ _ _ _ _ h1
  have h2 := decodeFraction_sound _ _ _ _ _ h2
  have h3 := decodeFraction_sound _ _ _ _ _ h3
  have h4 := decodeFraction_sound _ _ _ _ _ h4
  refine ⟨⟨h1.1, h2.1, h3.1, h4.1⟩, rfl, ?_⟩
  rw [h1.2.2.2, h2.2.2.2, h3.2.2.2, h4.2.2.2, code_ok hg, readBits_ok hb,
    (readSize_sound _ _ _ _ _ hw).2, (readSize_sound _ _ _ _ _ hrb).2,
    (readSize_sound _ _ _ _ _ hib).2, code_ok hm]
  simp [encodeBody]

private theorem readRoundedReal_sound {W : WireLimits} {bs : List Byte}
    {x : Prod Part1Value (List Byte)} (h : readRoundedReal W bs = .ok x) :
    SpelledBy 0x43 bs x := by
  simp only [readRoundedReal, bind_eq_ok_iff, map_eq_ok_iff] at h
  obtain ⟨pv, hv, pm, hm, pb, hb, pr, hr, rfl⟩ := h
  have hv := decodeFraction_sound _ _ _ _ _ hv
  refine ⟨hv.1, rfl, ?_⟩
  rw [hv.2.2.2, code_ok hm, readBits_ok hb, code_ok hr]
  simp [encodeBody]

private theorem readScope_sound {W : WireLimits} {n : Nat} {bs : List Byte}
    {x : Prod Part1Value (List Byte)} (h : readScope W n bs = .ok x) : SpelledBy 0x4F bs x := by
  simp only [readScope, bind_eq_ok_iff, dite_eq_ok_iff, Except.ok.injEq] at h
  obtain ⟨pn, hn, q, hq, _, rfl⟩ := h
  have hq := decodeScopeEntries_sound _ _ _ _ _ _ hq
  refine ⟨trivial, rfl, ?_⟩
  rw [(readSize_sound _ _ _ _ _ hn).2, hq.2, <- hq.1]
  simp [encodeBody, encodeScopeEntries]

private theorem readAlgebraic_sound {W : WireLimits} {n : Nat} {fl : AlgFlavor} {bs : List Byte}
    {x : Prod Part1Value (List Byte)} (h : readAlgebraic W n fl bs = .ok x) :
    SpelledBy fl.tag bs x := by
  cases fl <;>
  · simp only [readAlgebraic, bind_eq_ok_iff, map_eq_ok_iff] at h
    obtain ⟨pmp, hp, pri, hr, rfl⟩ := h
    have hp := decodeAlgMinPoly_sound _ _ _ _ _ _ hp
    refine ⟨⟨hp.1, rfl⟩, rfl, ?_⟩
    rw [hp.2.2, (readSize_sound _ _ _ _ _ hr).2]
    simp [encodeBody]

/-- One step of the tag dispatch of `readFields`. -/
private theorem ite_sound {c : Prop} [Decidable c] {tag : Byte} {bs : List Byte}
    {r s : Dec (Prod Part1Value (List Byte))}
    (hr : c -> forall x, r = .ok x -> SpelledBy tag bs x)
    (hs : forall x, s = .ok x -> SpelledBy tag bs x) :
    forall x, (if c then r else s) = .ok x -> SpelledBy tag bs x :=
  iteInduction (motive := fun t : Dec (Prod Part1Value (List Byte)) =>
    forall x, t = .ok x -> SpelledBy tag bs x) hr (fun _ => hs)

private theorem readFields_sound (W : WireLimits) (n : Nat) (tag : Byte) (bs : List Byte) :
    forall x, readFields W n tag bs = .ok x -> SpelledBy tag bs x := by
  unfold readFields
  dsimp only
  refine ite_sound (fun ht x h => ?_) ?_
  · obtain ⟨p, hp, rfl⟩ := (map_eq_ok_iff _ _ _).mp h
    have hp := decodeFraction_sound _ _ _ _ _ hp
    exact ⟨hp.1, ht.symm, hp.2.2.2⟩
  refine ite_sound (fun ht x h => ?_) ?_
  · simp only [bind_eq_ok_iff, dite_eq_ok_iff, Except.ok.injEq] at h
    obtain ⟨p, hp, _, rfl⟩ := h
    exact ⟨trivial, ht.symm, (decodeU64BE_sound _ _ _ hp).2⟩
  refine ite_sound (fun ht x h => ?_) ?_
  · obtain ⟨p, hp, rfl⟩ := (map_eq_ok_iff _ _ _).mp h
    exact ⟨trivial, ht.symm, (decodeIdent_sound _ _ _ _ _ hp).2⟩
  refine ite_sound (fun ht x h => ?_) ?_
  · obtain ⟨p, hp, rfl⟩ := (map_eq_ok_iff _ _ _).mp h
    exact ⟨trivial, ht.symm, code_ok hp⟩
  refine ite_sound (fun ht x h => ?_) ?_
  · obtain ⟨p, hp, rfl⟩ := (map_eq_ok_iff _ _ _).mp h
    exact ⟨trivial, ht.symm, code_ok hp⟩
  refine ite_sound (fun ht x h => ?_) ?_
  · obtain ⟨p, hp, rfl⟩ := (map_eq_ok_iff _ _ _).mp h
    exact ⟨trivial, ht.symm, code_ok hp⟩
  refine ite_sound (fun ht x h => ?_) ?_
  · simp only [bind_eq_ok_iff, map_eq_ok_iff] at h
    obtain ⟨pt, h1, pe, h2, p, hp, rfl⟩ := h
    exact ⟨trivial, ht.symm, by
      rw [code_ok h1, code_ok h2, (decodeByteSeq_sound _ _ _ _ _ hp).2]; rfl⟩
  refine ite_sound (fun ht x h => ?_) ?_
  · simp only [bind_eq_ok_iff, map_eq_ok_iff] at h
    obtain ⟨pc, h1, p, hp, rfl⟩ := h
    exact ⟨trivial, ht.symm, by rw [code_ok h1, (decodeByteSeq_sound _ _ _ _ _ hp).2]; rfl⟩
  refine ite_sound (fun ht x h => ht ▸ readPrecision_sound h) ?_
  refine ite_sound (fun ht x h => ht ▸ readRealBall_sound h) ?_
  refine ite_sound (fun ht x h => ht ▸ readComplexBall_sound h) ?_
  refine ite_sound (fun ht x h => ht ▸ readRoundedReal_sound h) ?_
  refine ite_sound (fun ht x h => ht ▸ readScope_sound h) ?_
  intro x h
  split at h
  · next fl ht => exact algFlavor_ofTag?_sound tag fl ht ▸ readAlgebraic_sound h
  split at h
  · next sk ht =>
    obtain ⟨p, hp, rfl⟩ := (map_eq_ok_iff _ _ _).mp h
    exact ⟨trivial, (structuredKind_ofTag?_sound tag sk ht).symm,
      (decodeByteSeq_sound _ _ _ _ _ hp).2⟩
  · cases h

/-! ## `decodeValue` -/

private theorem admit_fitsOrLimit (M : Reval) (W : WireLimits) (b : Storage) (v : Part1Value) :
    DecFitsOrLimit (admit M W b v)
      (v.classFits M W = true /\ v.checkRecheck M W.toLimits = none /\ BudgetLe (v.cost M) b)
      (storageSub b (v.cost M)) :=
  decFitsOrLimit_congr (and_congr (classFits_eq_true_iff M W v).symm Iff.rfl)
    (decFitsOrLimit_bind (within_fitsOrLimit _) (fun _ =>
      decFitsOrLimit_bind (within_fitsOrLimit _) (fun _ => charge_fitsOrLimit (v.cost M) b)))

private theorem admit_eq_ok_iff (M : Reval) (W : WireLimits) (b b' : Storage) (v : Part1Value) :
    admit M W b v = .ok b' <->
      v.classFits M W = true /\ v.checkRecheck M W.toLimits = none /\
        BudgetLe (v.cost M) b /\ b' = storageSub b (v.cost M) := by
  simp only [admit, bind_eq_ok_iff, within_ok_iff, charge_ok_iff, exists_const,
    classFits_eq_true_iff]

/-- The class checks of a polynomial are those on its fields: its depth is 0. -/
private theorem polynomial_classFits_iff (M : Reval) (W : WireLimits) (p : ErasedPoly) :
    (Part1Value.polynomial p).classFits M W = true <-> p.checkClassFits W = none := by
  rw [classFits_eq_true_iff, checkClassFits_eq_none_iff]
  exact and_iff_left (Nat.zero_le _)

private theorem polynomial_of_tag {v : Part1Value} (h : v.tag = 0x4E) :
    exists p, v = .polynomial p := by
  cases v with
  | polynomial p => exact ⟨p, rfl⟩
  | algebraic fl _ => cases fl <;> cases h
  | structured sk _ => cases sk <;> cases h
  | _ => cases h

private theorem decodeValue_of_tag (M : Reval) (W : WireLimits) (b : Storage) {v : Part1Value}
    (ht : Ne v.tag 0x4E) (rest : List Byte) :
    decodeValue M W b (encodeBody v ++ rest) =
      (readFields W b.nodes v.tag ((encodeBody v).tail ++ rest)).bind fun p =>
        (admit M W b p.1).map fun b1 => (p.1, b1, p.2) := by
  change decodeValue M W b (v.tag :: ((encodeBody v).tail ++ rest)) = _
  simp only [decodeValue, part1Value_tag_not_reserved v, ht, ite_false]

public theorem decodeValue_fitsOrLimit (M : Reval) (W : WireLimits) (b : Storage)
    (v : Part1Value) (hcan : v.Canonical) (rest : List Byte) :
    DecFitsOrLimit (decodeValue M W b (encodeBody v ++ rest))
      (v.classFits M W = true /\ v.checkRecheck M W.toLimits = none /\ BudgetLe (v.cost M) b)
      (v, storageSub b (v.cost M), rest) := by
  by_cases ht : v.tag = 0x4E
  · obtain ⟨p, rfl⟩ := polynomial_of_tag ht
    exact decFitsOrLimit_congr (and_congr (polynomial_classFits_iff M W p).symm Iff.rfl)
      (decFitsOrLimit_map _ (decodeErasedPoly_fitsOrLimit M W b p hcan rest))
  · obtain ⟨P, hr, hP⟩ := readFields_readsBack M W b.nodes v hcan ht rest
    rw [decodeValue_of_tag M W b ht rest]
    refine decFitsOrLimit_congr ⟨And.right, fun h => ⟨hP ?_ h.2.2.1, h⟩⟩
      (decFitsOrLimit_bind hr (fun _ => decFitsOrLimit_map _ (admit_fitsOrLimit M W b v)))
    exact ((checkClassFits_eq_none_iff M W v).mp ((classFits_eq_true_iff M W v).mp h.1)).1

/-- A value whose fields and nodes fit but whose depth does not fails with the depth. -/
public theorem decodeValue_depth (M : Reval) (W : WireLimits) (b : Storage) (v : Part1Value)
    (hcan : v.Canonical) (rest : List Byte) (hfields : v.checkFields M W = none)
    (hnodes : (v.cost M).nodes <= b.nodes) (hdepth : W.maxDepth < v.depth M) :
    decodeValue M W b (encodeBody v ++ rest) = .error (.resourceLimit .depth) := by
  have ht : Ne v.tag 0x4E := fun h => by
    obtain ⟨p, rfl⟩ := polynomial_of_tag h
    exact absurd hdepth (Nat.not_lt_zero _)
  obtain ⟨P, hr, hP⟩ := readFields_readsBack M W b.nodes v hcan ht rest
  have hclass : v.checkClassFits M W = some .depth := by
    simp [Part1Value.checkClassFits, firstExceeded, firstLimitFailure, hfields, exceeds, hdepth]
  rw [decodeValue_of_tag M W b ht rest, hr.1 (hP hfields hnodes), ok_bind]
  simp only [admit, hclass]
  rfl

public theorem decodeValue_sound (M : Reval) (W : WireLimits) (b : Storage) (bs : List Byte)
    (v : Part1Value) (b' : Storage) (rest : List Byte)
    (h : decodeValue M W b bs = .ok (v, b', rest)) :
    v.Canonical /\ v.classFits M W = true /\ v.checkRecheck M W.toLimits = none /\
      BudgetLe (v.cost M) b /\ b' = storageSub b (v.cost M) /\ bs = encodeBody v ++ rest := by
  cases bs with
  | nil => cases h
  | cons tag bs =>
    simp only [decodeValue] at h
    split at h
    · cases h
    split at h
    · next ht =>
      obtain ⟨⟨p, b1, rest1⟩, hp, heq⟩ := (map_eq_ok_iff _ _ _).mp h
      cases heq
      have hp := decodeErasedPoly_sound M W b bs p b' rest hp
      exact ⟨hp.1, (polynomial_classFits_iff M W p).mpr hp.2.1, hp.2.2.1, hp.2.2.2.1,
        hp.2.2.2.2.1, by rw [ht, hp.2.2.2.2.2]; rfl⟩
    · simp only [bind_eq_ok_iff, map_eq_ok_iff, admit_eq_ok_iff] at h
      obtain ⟨⟨w, rest1⟩, hr, b1, ha, heq⟩ := h
      cases heq
      have hr := readFields_sound _ _ _ _ _ hr
      exact ⟨hr.1, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, by rw [<- hr.2.1, hr.2.2]; rfl⟩

/-! ## `decodeBody` and `decode` -/

private theorem decodeValue_encodeBody (M : Reval) (L : Limits) (v : Part1Value)
    (hcan : v.Canonical) :
    DecFitsOrLimit
      (decodeValue M (wireLimits L) (Storage.mk L.maxNodes L.maxStorageBytes) (encodeBody v))
      (v.FitsBody M L)
      (v, storageSub (Storage.mk L.maxNodes L.maxStorageBytes) (v.cost M), []) := by
  have h := decodeValue_fitsOrLimit M (wireLimits L) (Storage.mk L.maxNodes L.maxStorageBytes)
    v hcan []
  rwa [List.append_nil] at h

public theorem decodeBody_encode_ok (M : Reval) (L : Limits) (v : Part1Value)
    (hcan : v.Canonical) (hacc : Accepted M v) (hfit : v.FitsBody M L) :
    decodeBody M L (encodeBody v) = .ok v := by
  rw [decodeBody, (decodeValue_encodeBody M L v hcan).1 hfit, ok_bind, need_pos rfl, ok_bind,
    need_pos hacc, ok_bind]

public theorem decodeBody_encode_invalid (M : Reval) (L : Limits) (v : Part1Value)
    (hcan : v.Canonical) (hacc : Not (Accepted M v)) (hfit : v.FitsBody M L) :
    decodeBody M L (encodeBody v) = .error .invalid := by
  rw [decodeBody, (decodeValue_encodeBody M L v hcan).1 hfit, ok_bind, need_pos rfl, ok_bind,
    need_neg hacc]
  rfl

public theorem decodeBody_encode_limit (M : Reval) (L : Limits) (v : Part1Value)
    (hcan : v.Canonical) (hfit : Not (v.FitsBody M L)) :
    isResourceLimitDec (decodeBody M L (encodeBody v)) := by
  obtain ⟨f, hf⟩ := (decodeValue_encodeBody M L v hcan).2 hfit
  exact ⟨f, by rw [decodeBody, hf]; rfl⟩

public theorem decodeBody_sound (M : Reval) (L : Limits) (bs : List Byte) (v : Part1Value)
    (h : decodeBody M L bs = .ok v) :
    v.Canonical /\ Accepted M v /\ v.FitsBody M L /\ bs = encodeBody v := by
  simp only [decodeBody, bind_eq_ok_iff, need_eq_ok_iff, exists_const, Except.ok.injEq] at h
  obtain ⟨⟨w, b, rest⟩, hd, hrest, hacc, rfl⟩ := h
  have hd := decodeValue_sound _ _ _ _ _ _ _ hd
  simp only at hrest
  rw [hrest, List.append_nil] at hd
  exact ⟨hd.1, hacc, ⟨hd.2.1, hd.2.2.1, hd.2.2.2.1⟩, hd.2.2.2.2.2⟩

/-- Decoding an encoding comes down to the length of the input and the body. -/
private theorem decode_encode (M : Reval) (L : Limits) (v : Part1Value) :
    decode M L (encode v) =
      (need ((encodeBody v.canonicalize).length + 1 <= L.maxInputBytes)
        (.resourceLimit .inputBytes)).bind fun _ => decodeBody M L (encodeBody v.canonicalize) := by
  change decode M L (version :: v.canonicalize.tag :: (encodeBody v.canonicalize).tail) = _
  simp only [decode, part1Value_tag_not_reserved]
  rw [need_pos trivial, ok_bind, need_pos (part1Value_part_and_tag _).2, ok_bind]
  rfl

public theorem decode_encode_ok (M : Reval) (L : Limits) (v : Part1Value)
    (hacc : Accepted M v.canonicalize) (hfit : Fits M L v.canonicalize) :
    decode M L (encode v) = .ok v.canonicalize := by
  rw [decode_encode, need_pos hfit.2, ok_bind]
  exact decodeBody_encode_ok M L _ (part1Value_canonical_canonicalize v) hacc hfit.1

public theorem decode_encode_invalid (M : Reval) (L : Limits) (v : Part1Value)
    (hacc : Not (Accepted M v.canonicalize)) (hfit : Fits M L v.canonicalize) :
    decode M L (encode v) = .error .invalid := by
  rw [decode_encode, need_pos hfit.2, ok_bind]
  exact decodeBody_encode_invalid M L _ (part1Value_canonical_canonicalize v) hacc hfit.1

public theorem decode_encode_limit (M : Reval) (L : Limits) (v : Part1Value)
    (hfit : Not (Fits M L v.canonicalize)) :
    isResourceLimitDec (decode M L (encode v)) := by
  rw [decode_encode]
  by_cases hlen : (encodeBody v.canonicalize).length + 1 <= L.maxInputBytes
  · rw [need_pos hlen, ok_bind]
    exact decodeBody_encode_limit M L _ (part1Value_canonical_canonicalize v)
      (fun h => hfit ⟨h, hlen⟩)
  · rw [need_neg hlen]; exact ⟨.inputBytes, rfl⟩

public theorem decode_sound (M : Reval) (L : Limits) (bs : List Byte) (v : Part1Value)
    (h : decode M L bs = .ok v) :
    v.Canonical /\ Accepted M v /\ Fits M L v /\ bs = encode v := by
  match bs, h with
  | ver :: tag :: rest, h =>
    simp only [decode, bind_eq_ok_iff, need_eq_ok_iff, exists_const] at h
    obtain ⟨hver, h⟩ := h
    split at h
    · cases h
    simp only [bind_eq_ok_iff, need_eq_ok_iff, exists_const] at h
    obtain ⟨_, hlen, h⟩ := h
    have hb := decodeBody_sound M L (tag :: rest) v h
    refine ⟨hb.1, hb.2.1, ⟨hb.2.2.1, by rw [<- hb.2.2.2]; exact hlen⟩, ?_⟩
    rw [encode, part1Value_canonicalize_eq_self v hb.1, <- hb.2.2.2, hver]

/-! ## No reader reports `unverified` -/

private theorem dite_ne_unv {A : Type} {c : Prop} [Decidable c] {f : c -> Dec A}
    {g : Not c -> Dec A} (hf : forall h, Ne (f h) (.error .unverified))
    (hg : forall h, Ne (g h) (.error .unverified)) : Ne (dite c f g) (.error .unverified) := by
  split <;> [exact hf _; exact hg _]

private theorem ite_ne_unv {A : Type} {c : Prop} [Decidable c] {r s : Dec A}
    (hr : Ne r (.error .unverified)) (hs : Ne s (.error .unverified)) :
    Ne (if c then r else s) (.error .unverified) := by
  split <;> [exact hr; exact hs]

/-- Reduces "does not report `unverified`" to the lemmas of the readers that occur. -/
local macro "ne_unv" : tactic => `(tactic| repeat' first
  | with_reducible first
    | exact readSize_ne_unv _ _ _
    | exact readBytes_ne_unv _ _
    | exact decodeFraction_ne_unv _ _ _
    | exact decodeByteSeq_ne_unv _ _ _
    | exact decodeIdent_ne_unv _ _ _
    | exact code_ne_unv _
    | exact decodeAlgMinPoly_ne_unv _ _ _ _
    | exact decodeErasedPoly_ne_unv _ _ _ _
    | exact decodeScopeEntries_ne_unv _ _ _ _
    | exact within_ne_unv _
    | exact charge_never_unverified _ _
    | refine need_ne_unv _ ?_
    | refine map_ne_unv _ ?_
    | refine decode_ne_unv_of_not_unv ?_ (fun _ => ?_)
    | refine ite_ne_unv ?_ ?_
    | refine dite_ne_unv (fun _ => ?_) (fun _ => ?_)
    | split
  | (intro h; cases h; done))

private theorem readFields_ne_unv (W : WireLimits) (n : Nat) (tag : Byte) (bs : List Byte) :
    Ne (readFields W n tag bs) (.error .unverified) := by
  simp only [readFields, readPrecision, readRealBall, readComplexBall, readRoundedReal, readScope,
    readAlgebraic, readBits, decodeU64BE]
  ne_unv

public theorem decode_ne_unverified (M : Reval) (L : Limits) (bs : List Byte) :
    Ne (decode M L bs) (.error .unverified) := by
  have hv (W : WireLimits) (b : Storage) (cs : List Byte) :
      Ne (decodeValue M W b cs) (.error .unverified) := by
    unfold decodeValue admit
    ne_unv
    exact readFields_ne_unv _ _ _ _
  unfold decode decodeBody
  ne_unv
  exact hv _ _ _

end Kalyx.Proofs.Encoding.Fields
