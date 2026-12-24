module

public import Kalyx.Statements.Encoding.Collections
import Kalyx.Proofs.Encoding.Primitives
import Kalyx.Proofs.Encoding.Values
import Kalyx.Proofs.Encoding.RoundTrip
import Kalyx.Proofs.Encoding.CompositeValues
import Kalyx.Proofs.Encoding.KeyOrder
import Kalyx.Proofs.Encoding.CompositeRoundTrip
import Kalyx.Proofs.Encoding.CompositePartOne
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: strict rejection of collection values

`Cut` compares how a reader ends on an input with how it ends on the same input with more
bytes behind it: a value that it reads stays the same, and so does every error but `invalid`.
It also says that the reader does not report `unverified`. It is proved, with a tactic that
goes through the steps of a reader, for the readers of the first part and for those of map
keys, positions, values in a row, entries, sources and enumerations. Those that read values
inside have it when the reader of these does.

A reserved tag is `unsupported`, and elements that have been read do not hide the error of the
next one.

What the planned proofs still need belongs here.
-/

namespace Kalyx.Proofs.Encoding.Truncation

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Value (Limits containerOverhead)
open Kalyx.Spec.Encoding
open Kalyx.Statements.Encoding
open Kalyx.Proofs.Encoding.Primitives
open Kalyx.Proofs.Encoding.Values
open Kalyx.Proofs.Encoding.RoundTrip
open Kalyx.Proofs.Encoding.CompositeValues
open Kalyx.Proofs.Encoding.KeyOrder
open Kalyx.Proofs.Encoding.CompositeRoundTrip
open Kalyx.Proofs.Encoding.CompositePartOne

/-! ## An input and the same input with more behind it -/

/-- What a reader gives, with `lost` behind the bytes that it leaves. -/
private class Longer (A : Type) where
  put : List Byte -> A -> A

private instance : Longer (List Byte) := ⟨fun lost bs => bs ++ lost⟩

private instance {A B : Type} [Longer B] : Longer (Prod A B) :=
  ⟨fun lost p => (p.1, Longer.put lost p.2)⟩

/-- The outcome `r` of a reader is not `unverified`, and `r'` is its outcome with `lost`
behind the input, unless `r` is `invalid`. -/
private def Cut {A : Type} [Longer A] (lost : List Byte) (r r' : Dec A) : Prop :=
  match r with
  | .ok a => r' = .ok (Longer.put lost a)
  | .error .invalid => True
  | .error .unverified => False
  | .error (.resourceLimit f) => r' = .error (.resourceLimit f)
  | .error .unsupported => r' = .error .unsupported

private theorem map_eq_bind {A B : Type} (r : Dec A) (g : A -> B) :
    r.map g = r.bind fun a => .ok (g a) := by
  cases r <;> rfl

variable {lost : List Byte}

section Combinators

variable {A B : Type} [Longer B]

private theorem cut_error {k : Rejection} (h : Ne k .unverified) :
    Cut (A := B) lost (.error k) (.error k) :=
  match k, h with
  | .invalid, _ => trivial
  | .unverified, h => h rfl
  | .resourceLimit _, _ | .unsupported, _ => rfl

private theorem cut_bind [Longer A] {r r' : Dec A} {k k' : A -> Dec B} (h : Cut lost r r')
    (hk : forall a, Cut lost (k a) (k' (Longer.put lost a))) :
    Cut lost (r.bind k) (r'.bind k') := by
  match r, h with
  | .ok a, h => rw [show r' = _ from h]; exact hk a
  | .error .invalid, _ => exact trivial
  | .error (.resourceLimit _), h | .error .unsupported, h => rw [show r' = _ from h]; exact rfl

/-- A reader that charges nothing, before the rest. -/
private theorem cut_bind_free {r r' : Dec (Prod A (List Byte))}
    {k k' : Prod A (List Byte) -> Dec B} (h : Cut lost r r')
    (hk : forall a bs, Cut lost (k (a, bs)) (k' (a, bs ++ lost))) :
    Cut lost (r.bind k) (r'.bind k') :=
  cut_bind h fun p => hk p.1 p.2

/-- A reader that charges, before the rest. -/
private theorem cut_bind_part {r r' : Dec (Prod A (Prod Storage (List Byte)))}
    {k k' : Prod A (Prod Storage (List Byte)) -> Dec B} (h : Cut lost r r')
    (hk : forall a b bs, Cut lost (k (a, b, bs)) (k' (a, b, bs ++ lost))) :
    Cut lost (r.bind k) (r'.bind k') :=
  cut_bind h fun p => hk p.1 p.2.1 p.2.2

/-- A step that reads nothing, before the rest. -/
private theorem cut_bind_same {r : Dec A} {k k' : A -> Dec B} (h : Ne r (.error .unverified))
    (hk : forall a, Cut lost (k a) (k' a)) : Cut lost (r.bind k) (r.bind k') := by
  cases r with
  | ok a => exact hk a
  | error e => exact cut_error fun he => h (congrArg _ he)

private theorem cut_map_free {r r' : Dec (Prod A (List Byte))} {g g' : Prod A (List Byte) -> B}
    (h : Cut lost r r') (hg : forall a bs, g' (a, bs ++ lost) = Longer.put lost (g (a, bs))) :
    Cut lost (r.map g) (r'.map g') := by
  rw [map_eq_bind, map_eq_bind]; exact cut_bind_free h fun a bs => congrArg _ (hg a bs)

private theorem cut_map_part {r r' : Dec (Prod A (Prod Storage (List Byte)))}
    {g g' : Prod A (Prod Storage (List Byte)) -> B} (h : Cut lost r r')
    (hg : forall a b bs, g' (a, b, bs ++ lost) = Longer.put lost (g (a, b, bs))) :
    Cut lost (r.map g) (r'.map g') := by
  rw [map_eq_bind, map_eq_bind]; exact cut_bind_part h fun a b bs => congrArg _ (hg a b bs)

private theorem cut_map_same {r : Dec A} {g g' : A -> B} (h : Ne r (.error .unverified))
    (hg : forall a, g' a = Longer.put lost (g a)) : Cut lost (r.map g) (r.map g') := by
  rw [map_eq_bind, map_eq_bind]; exact cut_bind_same h fun a => congrArg _ (hg a)

private theorem cut_ite {c : Prop} [Decidable c] {r r' s s' : Dec B} (hr : Cut lost r r')
    (hs : Cut lost s s') : Cut lost (if c then r else s) (if c then r' else s') := by
  split <;> assumption

private theorem cut_dite {c : Prop} [Decidable c] {r r' : c -> Dec B} {s s' : Not c -> Dec B}
    (hr : forall h, Cut lost (r h) (r' h)) (hs : forall h, Cut lost (s h) (s' h)) :
    Cut lost (dite c r s) (dite c r' s') := by
  split <;> [exact hr _; exact hs _]

private theorem cut_ne_unverified {r r' : Dec B} (h : Cut lost r r') :
    Ne r (.error .unverified) := fun he => by rw [he] at h; exact h

end Combinators

/-! ## The readers of numbers, strings and codes -/

private theorem cut_readDigits (k : Rejection) (hk : Ne k .unverified) (cap : Nat)
    (bs : List Byte) : Cut lost (readDigits k cap bs) (readDigits k cap (bs ++ lost)) := by
  induction bs generalizing cap with
  | nil => cases cap <;> exact trivial
  | cons b bs ih =>
    rw [List.cons_append]
    unfold readDigits
    refine cut_ite rfl (cut_ite ?_ trivial)
    cases cap with
    | zero => exact cut_error hk
    | succ cap => exact cut_map_free (ih cap) fun _ _ => rfl

private theorem cut_readCapped (k : Rejection) (hk : Ne k .unverified) (cap : Nat)
    (bs : List Byte) : Cut lost (readCapped k cap bs) (readCapped k cap (bs ++ lost)) :=
  cut_bind_free (cut_readDigits k hk cap bs) fun _ _ => cut_ite trivial rfl

private theorem cut_readField (limit : Nat) (bs : List Byte) :
    Cut lost (readField .invalid limit bs) (readField .invalid limit (bs ++ lost)) :=
  cut_bind_free (cut_readCapped _ (by decide) _ bs) fun _ _ =>
    cut_bind_same (need_ne_unv _ (by decide)) fun _ => rfl

private theorem cut_readSize (field : LimitField) (limit : Nat) (bs : List Byte) :
    Cut lost (readSize field limit bs) (readSize field limit (bs ++ lost)) :=
  cut_bind_free (cut_readCapped _ (fun h => by cases h) _ bs) fun _ _ =>
    cut_bind_same (need_ne_unv _ (fun h => by cases h)) fun _ => rfl

private theorem cut_readNatBits (B : Nat) (bs : List Byte) :
    Cut lost (readNatBits B bs) (readNatBits B (bs ++ lost)) :=
  cut_bind_free (cut_readCapped _ (by decide) _ bs) fun _ _ =>
    cut_bind_same (need_ne_unv _ (by decide)) fun _ => rfl

private theorem cut_readBytes (n : Nat) (bs : List Byte) :
    Cut lost (readBytes n bs) (readBytes n (bs ++ lost)) := by
  induction n generalizing bs with
  | zero => exact rfl
  | succ n ih => cases bs with
    | nil => exact trivial
    | cons b bs => exact cut_ite (cut_map_free (ih bs) fun _ _ => rfl) trivial

private theorem cut_decodeInt (B : Nat) (nz : Bool) (bs : List Byte) :
    Cut lost (decodeInt B nz bs) (decodeInt B nz (bs ++ lost)) := by
  cases bs with
  | nil => exact trivial
  | cons s bs =>
    exact cut_bind_same (need_ne_unv _ (by decide)) fun _ =>
      cut_bind_free (cut_readNatBits B bs) fun _ _ =>
        cut_bind_same (need_ne_unv _ (by decide)) fun _ =>
          cut_bind_same (need_ne_unv _ (by decide)) fun _ => rfl

private theorem cut_decodeFraction (B : Nat) (nz : Bool) (bs : List Byte) :
    Cut lost (decodeFraction B nz bs) (decodeFraction B nz (bs ++ lost)) :=
  cut_bind_free (cut_decodeInt B nz bs) fun _ bs => cut_bind_free (cut_readNatBits B bs) fun _ _ =>
    cut_dite (fun _ => cut_bind_same (need_ne_unv _ (by decide)) fun _ => rfl) fun _ => trivial

private theorem cut_decodeByteSeq (field : LimitField) (limit : Nat) (bs : List Byte) :
    Cut lost (decodeByteSeq field limit bs) (decodeByteSeq field limit (bs ++ lost)) :=
  cut_bind_free (cut_readSize field limit bs) fun n bs =>
    cut_map_free (cut_readBytes n bs) fun _ _ => rfl

private theorem cut_decodeIdent (field : LimitField) (limit : Nat) (bs : List Byte) :
    Cut lost (decodeIdent field limit bs) (decodeIdent field limit (bs ++ lost)) := by
  refine cut_bind_free (cut_readSize field limit bs) fun n bs =>
    cut_bind_same (need_ne_unv _ (by decide)) fun _ =>
      cut_bind_free (cut_readBytes n bs) fun xs bs => ?_
  dsimp only
  cases decodeUtf8 xs with
  | none => exact trivial
  | some cs => exact cut_dite (fun _ => rfl) fun _ => trivial

private theorem cut_decodeText (limit : Nat) (bs : List Byte) :
    Cut lost (decodeText limit bs) (decodeText limit (bs ++ lost)) := by
  refine cut_bind_free (cut_readSize .inputBytes limit bs) fun n bs =>
    cut_bind_free (cut_readBytes n bs) fun xs bs => ?_
  dsimp only
  cases decodeUtf8 xs with
  | none => exact trivial
  | some cs => exact rfl

private theorem cut_readEnumByte {E : Type} {dec : Byte -> Dec E}
    (h : forall b, Ne (dec b) (.error .unverified)) (bs : List Byte) :
    Cut lost (readEnumByte dec bs) (readEnumByte dec (bs ++ lost)) := by
  cases bs with
  | nil => exact trivial
  | cons b bs => exact cut_map_same (h b) fun _ => rfl

/-- Proves that a code table does not report `unverified`. -/
local macro "table_ne_unv" : tactic => `(tactic| (
  intro b
  first
    | unfold decodeTruthByte | unfold decodeEvidenceByte | unfold decodeCompletenessByte
    | unfold decodeGuaranteeByte | unfold decodeRelationByte | unfold decodeBaseRingByte
    | unfold NamedConstant.ofByte | unfold RoundingMode.ofByte | unfold NumericMethod.ofByte
    | unfold PropertyMask.ofByte | unfold EnumKind.ofByte | unfold flagOfByte
  split <;> (intro h; cases h)))

/-- Goes through the steps of a reader. What is left are the readers without a lemma here. -/
local macro "cut" : tactic => `(tactic| repeat' first
  | with_reducible first
    | exact cut_readField _ _
    | exact cut_readSize _ _ _
    | exact cut_readNatBits _ _
    | exact cut_readBytes _ _
    | exact cut_decodeInt _ _ _
    | exact cut_decodeFraction _ _ _
    | exact cut_decodeByteSeq _ _ _
    | exact cut_decodeIdent _ _ _
    | exact cut_decodeText _ _
    | exact within_ne_unv _
    | exact charge_never_unverified _ _
    | refine need_ne_unv _ ?_
    | refine cut_readEnumByte ?_ _
    | refine cut_bind_free ?_ (fun _ _ => ?_)
    | refine cut_bind_part ?_ (fun _ _ _ => ?_)
    | refine cut_bind_same ?_ (fun _ => ?_)
    | refine cut_map_free ?_ (fun _ _ => ?_)
    | refine cut_map_part ?_ (fun _ _ _ => ?_)
    | refine cut_map_same ?_ (fun _ => ?_)
    | refine cut_ite ?_ ?_
    | refine cut_dite (fun _ => ?_) (fun _ => ?_)
  | exact trivial
  | exact rfl
  | table_ne_unv
  | (intro h; cases h; done))

/-! ## The readers of the first part -/

section Polynomials

variable {C : Type} {decC : Nat -> List Byte -> Dec (Prod C (List Byte))}
  (h : forall n bs, Cut lost (decC n bs) (decC n (bs ++ lost)))

include h

private theorem cut_decodePolyTerms (L : Limits) (len : Nat) (costC : C -> Storage)
    (prev : Option Nat) (n : Nat) (b : Storage) (bs : List Byte) :
    Cut lost (decodePolyTerms L len decC costC prev n b bs)
      (decodePolyTerms L len decC costC prev n b (bs ++ lost)) := by
  induction n generalizing prev b bs with
  | zero => exact rfl
  | succ n ih =>
    unfold decodePolyTerms
    cut
    · exact h _ _
    · exact ih _ _ _

private theorem cut_decodePolyTail (L : Limits) (costC : C -> Storage) (b : Storage)
    (bs : List Byte) : Cut lost (decodePolyTail L decC costC b bs)
      (decodePolyTail L decC costC b (bs ++ lost)) := by
  unfold decodePolyTail
  cut
  · exact cut_decodePolyTerms h _ _ _ _ _ _ _
  · unfold checkSortedTerms; split <;> (intro h; cases h)

end Polynomials

private theorem cut_decodeNfTerms (L : Limits) (deg : Nat) (prev : Option Nat) (k : Nat)
    (bs : List Byte) :
    Cut lost (decodeNfTerms L deg prev k bs) (decodeNfTerms L deg prev k (bs ++ lost)) := by
  induction k generalizing prev bs with
  | zero => exact rfl
  | succ k ih => unfold decodeNfTerms; cut; exact ih _ _

private theorem cut_decodeAlgMinPoly (L : Limits) (field : LimitField) (cap : Nat)
    (bs : List Byte) :
    Cut lost (decodeAlgMinPoly L field cap bs) (decodeAlgMinPoly L field cap (bs ++ lost)) := by
  unfold decodeAlgMinPoly; cut; exact cut_decodeNfTerms _ _ _ _ _

private theorem cut_decodeNfCoeff (L : Limits) (deg n : Nat) (bs : List Byte) :
    Cut lost (decodeNfCoeff L n deg bs) (decodeNfCoeff L n deg (bs ++ lost)) := by
  unfold decodeNfCoeff; cut; exact cut_decodeNfTerms _ _ _ _ _

private theorem cut_decodeModCoeff (B m : Nat) (bs : List Byte) :
    Cut lost (decodeModCoeff B m bs) (decodeModCoeff B m (bs ++ lost)) := by
  unfold decodeModCoeff; cut

private theorem cut_decodeEmbedding (L : Limits) :
    forall bs, Cut lost (decodeEmbedding L bs) (decodeEmbedding L (bs ++ lost))
  | [] | (_ + 2) :: _ => trivial
  | 0x00 :: _ => rfl
  | 0x01 :: bs => cut_map_free (cut_readSize _ _ bs) fun _ _ => rfl

private theorem cut_decodeErasedPoly (M : Reval) (W : WireLimits) (b : Storage) (bs : List Byte) :
    Cut lost (decodeErasedPoly M W b bs) (decodeErasedPoly M W b (bs ++ lost)) := by
  refine cut_bind_free (cut_readEnumByte (by table_ne_unv) bs) fun ring bs => ?_
  cases ring <;> dsimp only <;> cut
  · exact cut_decodePolyTail (fun _ => cut_decodeFraction _ _) _ _ _ _
  · exact cut_decodePolyTail (fun _ => cut_decodeModCoeff _ _) _ _ _ _
  · exact cut_decodeAlgMinPoly _ _ _ _
  · exact cut_decodeEmbedding _ _
  · exact cut_decodePolyTail (cut_decodeNfCoeff _ _) _ _ _ _
  · exact cut_decodePolyTail (fun _ => cut_decodeInt _ _) _ _ _ _
  · exact cut_decodePolyTail (fun _ => cut_decodeModCoeff _ _) _ _ _ _

private theorem cut_decodeScopeEntries (L : Limits) (prev : Option Ident) (n : Nat)
    (bs : List Byte) :
    Cut lost (decodeScopeEntries L prev n bs) (decodeScopeEntries L prev n (bs ++ lost)) := by
  induction n generalizing prev bs with
  | zero => exact rfl
  | succ n ih => unfold decodeScopeEntries; cut; exact ih _ _

private theorem cut_readFields (W : WireLimits) (n : Nat) (tag : Byte) (bs : List Byte) :
    Cut lost (readFields W n tag bs) (readFields W n tag (bs ++ lost)) := by
  simp only [readFields, readPrecision, readRealBall, readComplexBall, readRoundedReal, readScope,
    readBits, decodeU64BE]
  cut
  · exact cut_decodeScopeEntries _ _ _ _
  · cases AlgFlavor.ofTag? tag with
    | some fl =>
      cases fl <;> dsimp only [readAlgebraic] <;> cut <;> exact cut_decodeAlgMinPoly _ _ _ _
    | none => cases StructuredKind.ofTag? tag <;> dsimp only <;> cut

private theorem cut_decodeValue (M : Reval) (W : WireLimits) (b : Storage) (bs : List Byte) :
    Cut lost (decodeValue M W b bs) (decodeValue M W b (bs ++ lost)) := by
  cases bs with
  | nil => exact trivial
  | cons tag bs =>
    dsimp only [decodeValue, List.cons_append]
    cases ReservedSlot.ofTag? tag with
    | some _ => exact rfl
    | none =>
      dsimp only
      cut
      · exact cut_decodeErasedPoly _ _ _ _
      · exact cut_readFields _ _ _ _
      · exact decode_ne_unv_of_not_unv (within_ne_unv _) fun _ =>
          decode_ne_unv_of_not_unv (within_ne_unv _) fun _ => charge_never_unverified _ _

/-! ## The readers of collection values -/

private theorem cut_decodeMapKey (W : WireLimits) :
    forall bs, Cut lost (decodeMapKey W bs) (decodeMapKey W (bs ++ lost))
  | [] | (_ + 3) :: _ => trivial
  | 0x00 :: bs => cut_map_free (cut_readEnumByte (by table_ne_unv) bs) fun _ _ => rfl
  | 0x01 :: bs => cut_map_free (cut_decodeInt _ _ bs) fun _ _ => rfl
  | 0x02 :: bs => cut_map_free (cut_decodeText _ bs) fun _ _ => rfl

private theorem cut_readMany {A : Type} {read : Reader A}
    (h : forall b bs, Cut lost (read b bs) (read b (bs ++ lost))) (n : Nat) (b : Storage)
    (bs : List Byte) : Cut lost (readMany read n b bs) (readMany read n b (bs ++ lost)) := by
  induction n generalizing b bs with
  | zero => exact rfl
  | succ n ih => exact cut_bind_part (h b bs) fun _ b bs => cut_map_part (ih b bs) fun _ _ _ => rfl

private theorem cut_readPositions (lengths : List Nat) (bs : List Byte) :
    Cut lost (readPositions lengths bs) (readPositions lengths (bs ++ lost)) := by
  induction lengths generalizing bs with
  | nil => exact rfl
  | cons n lengths ih => unfold readPositions; cut; exact ih _

section Values

variable {read : Reader DataValue}
  (h : forall b bs, Cut lost (read b bs) (read b (bs ++ lost)))

include h

private theorem cut_readEntries {K : Type} {readKey : List Byte -> Dec (Prod K (List Byte))}
    (hk : forall bs, Cut lost (readKey bs) (readKey (bs ++ lost))) (lt : K -> K -> Bool)
    (bytes : K -> Nat) (before : Option K) (n : Nat) (b : Storage) (bs : List Byte) :
    Cut lost (readEntries readKey lt bytes read before n b bs)
      (readEntries readKey lt bytes read before n b (bs ++ lost)) := by
  induction n generalizing before b bs with
  | zero => exact rfl
  | succ n ih =>
    unfold readEntries
    cut
    · exact hk _
    · exact h _ _
    · exact ih _ _ _

private theorem cut_readSource (b : Storage) (bs : List Byte) :
    Cut lost (readSource read b bs) (readSource read b (bs ++ lost)) := by
  cases bs with
  | nil => exact trivial
  | cons tag bs =>
    dsimp only [readSource, List.cons_append]
    cases ReservedSlot.ofTag? tag with
    | some _ => exact rfl
    | none =>
      refine cut_bind_same (need_ne_unv _ (by decide)) fun _ =>
        cut_bind_part (h b (tag :: bs)) fun v _ _ => ?_
      cases v <;> first | exact rfl | exact trivial

private theorem cut_readEnumeration (b : Storage) (bs : List Byte) :
    Cut lost (readEnumeration read b bs) (readEnumeration read b (bs ++ lost)) := by
  unfold readEnumeration
  cut
  · exact cut_readMany (cut_readSource h) _ _ _
  · exact cut_readPositions _ _

end Values

/-! ## Reserved tags, and errors behind what has been read -/

private theorem decodeAt_reserved (M : Reval) (W : WireLimits) (d : Nat) (b : Storage) {t : Byte}
    (h : (ReservedSlot.ofTag? t).isSome = true) (bs : List Byte) :
    DataValue.decodeAt M W d b (t :: bs) = .error .unsupported := by
  rw [DataValue.decodeAt.eq_def]
  dsimp only
  cases hr : ReservedSlot.ofTag? t with
  | none => rw [hr] at h; cases h
  | some _ => rfl

/-- Elements that have been read do not hide the error of the next one. -/
private theorem readMany_error {A : Type} {read : Reader A} {b' : Storage} {rest : List Byte}
    {e : Rejection} (he : read b' rest = .error e) (m n : Nat) (hn : m < n) (b : Storage)
    (bs : List Byte) (xs : List A) (h : readMany read m b bs = .ok (xs, b', rest)) :
    readMany read n b bs = .error e := by
  induction m generalizing n b bs xs with
  | zero =>
    obtain ⟨n, rfl⟩ : exists k, n = k + 1 := ⟨n - 1, by omega⟩
    cases (show (Except.ok ([], b, bs) : Dec _) = .ok (xs, b', rest) from h)
    rw [readMany, he]
    rfl
  | succ m ih =>
    obtain ⟨n, rfl⟩ : exists k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨p, hp, h⟩ := (bind_eq_ok_iff _ _ _).mp h
    obtain ⟨⟨ys, b1, rest1⟩, hq, h⟩ := (map_eq_ok_iff _ _ _).mp h
    cases h
    rw [readMany, hp, ok_bind, ih n (by omega) _ _ _ hq]
    rfl

end Kalyx.Proofs.Encoding.Truncation
