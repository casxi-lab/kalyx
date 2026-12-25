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

Proves `CompositeStrictRejection`. For truncated input, `Cut` compares how a reader ends on
an input with how it ends on the same input with more bytes behind it: a value that it
reads stays the same, and so does every error but `invalid`. It is proved for each reader
of the three parts, with a tactic that goes through its steps. So when a whole encoding
reads back, what is left of it after a cut can only fail with `invalid`. `Cut` also says that
no reader reports `unverified`.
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

/-! ## The readers of map keys and of syntax -/

private theorem cut_decodeMapKey (W : WireLimits) :
    forall bs, Cut lost (decodeMapKey W bs) (decodeMapKey W (bs ++ lost))
  | [] | (_ + 3) :: _ => trivial
  | 0x00 :: bs => cut_map_free (cut_readEnumByte (by table_ne_unv) bs) fun _ _ => rfl
  | 0x01 :: bs => cut_map_free (cut_decodeInt _ _ bs) fun _ _ => rfl
  | 0x02 :: bs => cut_map_free (cut_decodeText _ bs) fun _ _ => rfl

section Parts

variable {A : Type} {read : List Byte -> Dec (Prod A (List Byte))}
  (h : forall bs, Cut lost (read bs) (read (bs ++ lost)))

include h

private theorem cut_readList (n : Nat) (bs : List Byte) :
    Cut lost (readList read n bs) (readList read n (bs ++ lost)) := by
  induction n generalizing bs with
  | zero => exact rfl
  | succ n ih => exact cut_bind_free (h bs) fun _ bs => cut_map_free (ih bs) fun _ _ => rfl

private theorem cut_readDistinct [BEq A] (nodes : Nat) (before : List A) (bs : List Byte) :
    Cut lost (readDistinct nodes read before bs) (readDistinct nodes read before (bs ++ lost)) := by
  refine cut_bind_free (cut_readSize _ _ bs) fun n bs => ?_
  dsimp only
  induction n generalizing before bs with
  | zero => exact rfl
  | succ n ih =>
    exact cut_bind_free (h bs) fun _ bs => cut_bind_same (need_ne_unv _ (by decide)) fun _ =>
      cut_map_free (ih _ bs) fun _ _ => rfl

end Parts

private theorem entry_ne_unv {E : Type} (table : List E) (b : Byte) :
    Ne (entryAt table b) (.error .unverified) := by
  unfold entryAt; split <;> (intro h; cases h)

private theorem cut_readName (W : WireLimits) (bs : List Byte) :
    Cut lost (readName W bs) (readName W (bs ++ lost)) :=
  cut_decodeIdent _ _ bs

private theorem cut_readOperand (W : WireLimits) :
    forall bs, Cut lost (readOperand W bs) (readOperand W (bs ++ lost))
  | [] | (_ + 2) :: _ => trivial
  | 0x00 :: _ => rfl
  | 0x01 :: bs => cut_map_free (cut_readName W bs) fun _ _ => rfl

private theorem cut_readCommandName (W : WireLimits) (bs : List Byte) :
    Cut lost (readCommandName W bs) (readCommandName W (bs ++ lost)) :=
  cut_bind_free (cut_decodeText _ bs) fun _ _ => cut_dite (fun _ => rfl) fun _ => trivial

private theorem cut_readShape (W : WireLimits) (nodes : Nat) (code : Option Byte)
    (bs : List Byte) :
    Cut lost (readShape W nodes code bs) (readShape W nodes code (bs ++ lost)) := by
  unfold readShape readHead readOperators
  split <;> try dsimp only
  all_goals
    cut
    all_goals first
      | exact cut_readName W _
      | exact entry_ne_unv _
      | exact cut_readDistinct (cut_readName W) _ _ _
      | exact cut_readDistinct (cut_decodeMapKey W) _ _ _
      | exact cut_readList (cut_readEnumByte (entry_ne_unv _)) _ _
      | exact cut_readCommandName W _
      | exact cut_readList (cut_readOperand W) _ _

private theorem cut_readCode (p : Position) (bs : List Byte) :
    Cut lost (readCode p bs) (readCode p (bs ++ lost)) := by
  unfold readCode
  cases bs with
  | nil => exact cut_ite rfl trivial
  | cons => exact cut_ite rfl (cut_map_same (need_ne_unv _ (by decide)) fun _ => rfl)

private theorem cut_readNode (W : WireLimits) {read : Position -> Reader SyntaxTree}
    (h : forall p b bs, Cut lost (read p b bs) (read p b (bs ++ lost))) (p : Position)
    (b : Storage) (bs : List Byte) :
    Cut lost (readNode W read p b bs) (readNode W read p b (bs ++ lost)) := by
  have trees (ps : List Position) (b : Storage) (bs : List Byte) :
      Cut lost (readTrees read ps b bs) (readTrees read ps b (bs ++ lost)) := by
    induction ps generalizing b bs with
    | nil => exact rfl
    | cons p ps ih =>
      exact cut_bind_part (h p b bs) fun _ b bs => cut_map_part (ih b bs) fun _ _ _ => rfl
  exact cut_bind_free (cut_readCode p bs) fun _ bs => cut_bind_free (cut_readShape W _ _ bs)
    fun _ bs => cut_bind_same (need_ne_unv _ (by decide)) fun _ =>
      cut_bind_same (charge_never_unverified _ _) fun b => cut_map_part (trees _ b bs)
        fun _ _ _ => rfl

private theorem cut_readSyntax (W : WireLimits) (d : Nat) (p : Position) (b : Storage)
    (bs : List Byte) : Cut lost (readSyntax W d p b bs) (readSyntax W d p b (bs ++ lost)) := by
  induction d generalizing p b bs with
  | zero =>
    cases p with
    | body | block => exact rfl
    | _ => exact cut_bind_free (cut_readCode _ bs) fun _ _ => rfl
  | succ d ih =>
    cases p with
    | body => exact ih _ _ _
    | block => exact cut_readNode W (cut_readNode W ih) _ _ _
    | _ => exact cut_readNode W ih _ _ _

private theorem cut_readStream (W : WireLimits) (b : Storage) (bs : List Byte) :
    Cut lost (readStream W b bs) (readStream W b (bs ++ lost)) := by
  cases bs with
  | nil => exact trivial
  | cons a bs =>
    dsimp only [readStream, List.cons_append, readCounter]
    cut
    exact cut_readList (fun bs => cut_readSize _ _ bs) _ _

/-! ## The readers of the other values -/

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

private theorem cut_readApply (kind : ApplyKind) (before : Nat) (b : Storage) (bs : List Byte) :
    Cut lost (readApply read kind before b bs) (readApply read kind before b (bs ++ lost)) := by
  refine cut_bind_free (cut_readField _ bs) fun _ bs => cut_bind_part (h b (0x4A :: bs))
    fun v _ _ => ?_
  cases v <;> first | exact rfl | exact trivial

private theorem cut_readRow (W : WireLimits) (before : Nat) (b : Storage) (bs : List Byte) :
    Cut lost (readRow W read before b bs) (readRow W read before b (bs ++ lost)) := by
  cases bs with
  | nil => exact trivial
  | cons tag bs =>
    dsimp only [readRow, List.cons_append]
    cut
    · exact cut_readSource h _ _
    · exact h _ _
    · exact cut_readEnumeration h _ _
    · exact cut_readApply h _ _ _ _
    · exact cut_readApply h _ _ _ _
    · exact h _ _

private theorem cut_readStages (M : Reval) (W : WireLimits) (depth n : Nat)
    (stack : List (Stage DataValue)) (b : Storage) (bs : List Byte) :
    Cut lost (readStages M W read depth n stack b bs)
      (readStages M W read depth n stack b (bs ++ lost)) := by
  induction n generalizing stack b bs with
  | zero => exact rfl
  | succ n ih =>
    refine cut_bind_part (cut_readRow h W (rowsOf stack) b bs) fun row b bs => ?_
    dsimp only
    match pushRow stack row with
    | none | some [] => exact trivial
    | some (root :: below) => dsimp only; cut; exact ih _ _ _

private theorem cut_readParts (M : Reval) (W : WireLimits) (depth : Nat) (tag : Byte) (n : Nat)
    (b : Storage) (bs : List Byte) :
    Cut lost (readParts M W read depth tag n b bs)
      (readParts M W read depth tag n b (bs ++ lost)) := by
  unfold readParts
  cut
  · exact cut_readMany h _ _ _
  · exact cut_readMany h _ _ _
  · exact cut_readEntries h (cut_decodeIdent _ _) _ _ _ _ _ _
  · exact cut_readEntries h (cut_decodeMapKey W) _ _ _ _ _ _
  · exact cut_readStages h _ _ _ _ _ _ _
  · next trees _ _ => match trees with
      | [_] => exact rfl
      | [] | _ :: _ :: _ => exact trivial

private theorem cut_readFunction (W : WireLimits) (depth : Nat) (b : Storage) (bs : List Byte) :
    Cut lost (readFunction W read depth b bs) (readFunction W read depth b (bs ++ lost)) := by
  refine cut_bind_part (cut_readNode W (cut_readSyntax W depth) _ b (0x1D :: bs)) fun t b bs => ?_
  dsimp only
  split
  · exact cut_bind_free (cut_readSize _ _ bs) fun n bs =>
      cut_map_part (cut_readEntries h (cut_readName W) _ _ _ n b bs) fun _ _ _ => rfl
  · exact trivial

end Values

private theorem cut_decodeAt (M : Reval) (W : WireLimits) (d : Nat) (b : Storage)
    (bs : List Byte) :
    Cut lost (DataValue.decodeAt M W d b bs) (DataValue.decodeAt M W d b (bs ++ lost)) := by
  induction d using Nat.strongRecOn generalizing b bs with
  | ind d ih =>
    cases bs with
    | nil => rw [DataValue.decodeAt.eq_def M W d b []]; exact trivial
    | cons tag bs =>
      rw [DataValue.decodeAt.eq_def M W d b (tag :: bs),
        DataValue.decodeAt.eq_def M W d b (tag :: bs ++ lost)]
      dsimp only [List.cons_append]
      cases ReservedSlot.ofTag? tag with
      | some _ => exact rfl
      | none =>
        dsimp only
        cases d with
        | zero =>
          dsimp only
          cut
          · exact cut_readStream W b bs
          · exact cut_decodeValue _ _ _ (tag :: bs)
        | succ d =>
          have ih := ih d (Nat.lt_succ_self d)
          dsimp only
          cut
          · exact cut_readParts ih _ _ _ _ _ _ _
          · exact cut_readFunction ih _ _ _ _
          · exact cut_readSyntax W _ _ _ _
          · exact cut_readStream W b bs
          · exact cut_decodeValue _ _ _ (tag :: bs)

private theorem decode_never_unverified (M : Reval) (T : CommandTable) (L : Limits)
    (bs : List Byte) :
    Ne (DataValue.decode M T L bs) (.error .unverified) := by
  match bs with
  | [] | [_] => exact fun h => by cases h
  | _ :: tag :: rest =>
    have hk {P : Prop} [Decidable P] := need_ne_unv P (k := .invalid) (by decide)
    refine decode_ne_unv_of_not_unv hk fun _ => ?_
    cases ReservedSlot.ofTag? tag with
    | some _ => exact fun h => by cases h
    | none =>
      exact decode_ne_unv_of_not_unv hk fun _ =>
        decode_ne_unv_of_not_unv (need_ne_unv _ (by decide)) fun _ =>
          decode_ne_unv_of_not_unv (cut_ne_unverified (cut_decodeAt (lost := []) _ _ _ _ _))
            fun _ => decode_ne_unv_of_not_unv hk fun _ => decode_ne_unv_of_not_unv hk fun _ h => by
              cases h

/-! ## Whole inputs that are cut off, or go on -/

/-- The body of a value within the limits, in front of any bytes. -/
private theorem decodeAt_body {M : Reval} {L : Limits} {v : DataValue} (hc : v.Canonical)
    (hw : v.WellFormed) (hf : v.FitsBody M L) (rest : List Byte) :
    exists b, DataValue.decodeAt M (wireLimits L) L.maxDepth
      (Storage.mk L.maxNodes L.maxStorageBytes) (v.encodeBody ++ rest) = .ok (v, b, rest) := by
  obtain ⟨hp, hg⟩ := (canonical_wellFormed_iff v).mp ⟨hc, hw⟩
  obtain ⟨hk, hd, hb⟩ := (fitsBody_iff M L v).mp hf
  exact ⟨_, reads_eq_ok (decodeAt_encodeBody M (wireLimits L) v hp _ (Nat.le_refl _) _ rest) hg
    ⟨hk, hb⟩ hd⟩

private theorem decode_truncated (M : Reval) (T : CommandTable) (L : Limits) (v : DataValue)
    (kept lost : List Byte) (hc : v.Canonical) (hw : v.WellFormed) (hf : v.Fits M L)
    (he : v.encode = kept ++ lost) (hl : Ne lost []) :
    DataValue.decode M T L kept = .error .invalid := by
  obtain ⟨bs, hbs⟩ := encodeBody_eq_cons v
  rw [encode_of_canonical hc, hbs] at he
  match kept, he with
  | [], _ | [_], _ => rfl
  | _ :: _ :: kept, he =>
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have hlen := hf.2
    rw [hbs, List.length_cons, List.length_append] at hlen
    rw [decode_cons M T L (tag_isDataTag v), need_pos
      (show kept.length + 2 <= L.maxInputBytes by omega), ok_bind, DataValue.decodeBody]
    obtain ⟨b, hr⟩ := decodeAt_body hc hw hf.1 []
    rw [List.append_nil, hbs] at hr
    have h := cut_decodeAt (lost := lost) M (wireLimits L) L.maxDepth
      (Storage.mk L.maxNodes L.maxStorageBytes) (v.tag :: kept)
    rw [List.cons_append, hr] at h
    match DataValue.decodeAt M (wireLimits L) L.maxDepth (Storage.mk L.maxNodes L.maxStorageBytes)
      (v.tag :: kept), h with
    | .ok p, h =>
      have h : (Except.ok (v, b, []) : Dec _) = .ok (p.1, p.2.1, p.2.2 ++ lost) := h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      exact absurd (List.append_eq_nil_iff.mp h.2.2.symm).2 hl
    | .error .invalid, _ => rfl
    | .error (.resourceLimit _), h | .error .unsupported, h =>
      cases (show (Except.ok (v, b, []) : Dec _) = .error _ from h)

private theorem decode_trailing (M : Reval) (T : CommandTable) (L : Limits) (v : DataValue)
    (b : Byte) (rest : List Byte) (hc : v.Canonical) (hw : v.WellFormed) (hf : v.FitsBody M L)
    (hlen : v.encode.length + rest.length + 1 <= L.maxInputBytes) :
    DataValue.decode M T L (v.encode ++ b :: rest) = .error .invalid := by
  obtain ⟨bs, hbs⟩ := encodeBody_eq_cons v
  obtain ⟨b', hr⟩ := decodeAt_body hc hw hf (b :: rest)
  rw [encode_of_canonical hc, hbs] at hlen ⊢
  rw [hbs, List.cons_append] at hr
  simp only [List.length_cons] at hlen
  have hlen : (bs ++ b :: rest).length + 2 <= L.maxInputBytes := by
    rw [List.length_append, List.length_cons]; omega
  rw [List.cons_append, List.cons_append, decode_cons M T L (tag_isDataTag v), need_pos hlen,
    ok_bind, DataValue.decodeBody, hr, ok_bind, need_neg (List.cons_ne_nil b rest)]
  rfl

/-! ## Unknown and reserved tags -/

/-- A tag that belongs to no kind and is not reserved. -/
private theorem decodeAt_unknown (M : Reval) (W : WireLimits) (d : Nat) (b : Storage) {t : Byte}
    (hr : ReservedSlot.ofTag? t = none) (h : isDataTag t = false) (bs : List Byte) :
    DataValue.decodeAt M W d b (t :: bs) = .error .invalid := by
  have ne (c : Byte) (hc : isDataTag c = true) : Ne t c := fun he => by
    rw [he, hc] at h; cases h
  have hn : Not (t ∈ [0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4A, 0x4B, 0x4D]) := fun hm =>
    ne t ((by decide : forall c, c ∈ [0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4A, 0x4B, 0x4D] ->
      isDataTag c = true) t hm) rfl
  have ha : AlgFlavor.ofTag? t = none := by
    cases ha : AlgFlavor.ofTag? t with
    | none => rfl
    | some fl => exact absurd (algFlavor_ofTag?_sound t fl ha) (ne _ (by cases fl <;> decide))
  have hs : StructuredKind.ofTag? t = none := by
    cases hs : StructuredKind.ofTag? t with
    | none => rfl
    | some k => exact absurd (structuredKind_ofTag?_sound t k hs) (ne _ (by cases k <;> decide))
  rw [decodeAt_other M W d b hr hn]
  simp only [decodeValue, hr, readFields, ha, hs, ne 0x4E (by decide), ne 0x17 (by decide),
    ne 0x4C (by decide), ne 0x1B (by decide), ne 0x18 (by decide), ne 0x23 (by decide),
    ne 0x24 (by decide), ne 0x0A (by decide), ne 0x14 (by decide), ne 0x40 (by decide),
    ne 0x41 (by decide), ne 0x42 (by decide), ne 0x43 (by decide), ne 0x4F (by decide), ite_false]
  rfl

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

private theorem decode_in_list (M : Reval) (T : CommandTable) (L : Limits) (xs : List DataValue)
    (n : Nat) (t : Byte) (rest : List Byte) (e : Rejection)
    (hc : (DataValue.list xs).Canonical) (hw : (DataValue.list xs).WellFormed)
    (hf : (DataValue.list xs).FitsBody M L) (hn : xs.length < n) (hnodes : n + 1 <= L.maxNodes)
    (hlen : (version :: 0x45 :: encodeNat n ++ xs.flatMap DataValue.encodeBody ++ t :: rest).length
      <= L.maxInputBytes)
    (he : forall d b, DataValue.decodeAt M (wireLimits L) d b (t :: rest) = .error e) :
    DataValue.decode M T L (version :: 0x45 :: encodeNat n ++ xs.flatMap DataValue.encodeBody ++
      t :: rest) = .error e := by
  obtain ⟨hp, hg⟩ := (canonical_wellFormed_iff _).mp ⟨hc, hw⟩
  obtain ⟨hk, hd, hb⟩ := (fitsBody_iff M L _).mp hf
  have hp := (on_list _ xs).mp hp
  have hg := (on_list _ xs).mp hg
  have hk := (on_list _ xs).mp hk
  have hd := (depth_list M xs _).mp hd
  rw [cost_list] at hb
  have h1 := budgetLe_trans (budgetLe_add_left _ _) hb
  simp only [List.cons_append, List.append_assoc] at hlen ⊢
  have hlen : (encodeNat n ++ (xs.flatMap DataValue.encodeBody ++ t :: rest)).length + 2 <=
    L.maxInputBytes := hlen
  have h2 : n <= (storageSub (Storage.mk L.maxNodes L.maxStorageBytes)
      containerOverhead).nodes := by
    simp only [storageSub, containerOverhead]; omega
  rw [decode_cons M T L (tag := 0x45) (by decide), need_pos hlen, ok_bind, DataValue.decodeBody]
  obtain ⟨d, hd1⟩ : exists d, L.maxDepth = d + 1 := ⟨L.maxDepth - 1, by omega⟩
  have hparts (b : Storage) (bs : List Byte) : DataValue.decodeAt M (wireLimits L) (d + 1) b
      (0x45 :: bs) = (charge containerOverhead b).bind fun b0 =>
        (readSize .nodes b0.nodes bs).bind fun pn =>
          (readMany (DataValue.decodeAt M (wireLimits L) d) pn.1 b0 pn.2).map fun p =>
            (.list p.1, p.2) := by
    rw [DataValue.decodeAt.eq_def]; rfl
  rw [hd1, hparts, charge_of_le h1, ok_bind, readSize_encodeNat, ite_eq_left h2,
    ok_bind]
  have hr := reads_eq_ok (readMany_reads xs (fun v hv b rest =>
      decodeAt_encodeBody M (wireLimits L) v (hp v hv) d
        (show d <= L.maxDepth by omega) b rest)
      (storageSub (Storage.mk L.maxNodes L.maxStorageBytes) containerOverhead) (t :: rest))
    hg ⟨hk, (budgetLe_sub_iff h1).mpr hb⟩ fun v hv => by have := hd.2 v hv; omega
  dsimp only
  rw [readMany_error (he d _) _ n hn _ _ _ hr]
  rfl

/-- Proves `CompositeStrictRejection`. -/
public theorem compositeStrictRejection : CompositeStrictRejection := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun M T L b rest hb => ?_, fun M T L s rest => ?_,
    fun M T L t rest hr ht => ?_, fun M T L xs n t rest hc hw hf hn hnodes hlen =>
      ⟨fun ht => ?_, fun hr ht => ?_⟩, decode_truncated, decode_trailing,
    fun M T L t rest ht hlen => ?_, decode_never_unverified⟩
  · cases rest with
    | nil => rfl
    | cons => rw [DataValue.decode, need_neg hb]; rfl
  · cases s <;> rfl
  · rw [DataValue.decode, need_pos rfl, ok_bind, hr]
    dsimp only
    rw [need_neg (show Not (isDataTag t = true) by rw [ht]; decide)]
    rfl
  · exact decode_in_list M T L xs n t rest _ hc hw hf hn hnodes hlen fun d b =>
      decodeAt_reserved M _ d b ht rest
  · exact decode_in_list M T L xs n t rest _ hc hw hf hn hnodes hlen fun d b =>
      decodeAt_unknown M _ d b hr ht rest
  · rw [decode_cons M T L ht, need_neg (show Not (rest.length + 2 <= L.maxInputBytes) by omega)]
    rfl

end Kalyx.Proofs.Encoding.Truncation
