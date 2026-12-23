module

public import Kalyx.Statements.Encoding.Collections
import Kalyx.Proofs.Encoding.Primitives
import Kalyx.Proofs.Encoding.Values
import Kalyx.Proofs.Encoding.RoundTrip
import Kalyx.Proofs.Encoding.Fields
import Kalyx.Proofs.Encoding.CompositeValues
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: the first part inside the codec of collection values

Proves `CompositeExtendsPartOne`. `decodeAt_other` says what the decoder does with a tag
that is none of the six new ones: it is the one of the first part, followed by the depth.
-/

namespace Kalyx.Proofs.Encoding.CompositePartOne

open Kalyx.Spec.Fields (Storage)
open Kalyx.Spec.Value (Limits ValueKind)
open Kalyx.Spec.Encoding
open Kalyx.Statements.Encoding
open Kalyx.Proofs.Encoding.Primitives
open Kalyx.Proofs.Encoding.Values
open Kalyx.Proofs.Encoding.RoundTrip
open Kalyx.Proofs.Encoding.Fields
open Kalyx.Proofs.Encoding.CompositeValues

/-! ## Values of the first part -/

private theorem accepted_atom (M : Reval) (a : Part1Value) :
    (DataValue.atom a).Accepted M <-> Accepted M a :=
  (accepted_iff M _).trans (on_atom _ a)

private theorem fitsBody_atom (M : Reval) (L : Limits) (a : Part1Value) :
    (DataValue.atom a).FitsBody M L <-> a.FitsBody M L := by
  have hc : Checks M (wireLimits L) (.atom a) <->
      a.checkFields M (wireLimits L) = none /\ a.checkRecheck M L = none := on_atom _ a
  rw [fitsBody_iff, hc, Part1Value.FitsBody, classFits_eq_true_iff, checkClassFits_eq_none_iff]
  exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩,
    fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩

/-! ## Other tags than the six new ones -/

/-- An atom, or a tag that is unknown, is left to the decoder of the first part. -/
public theorem decodeAt_other (M : Reval) (W : WireLimits) (d : Nat) (b : Storage) {tag : Byte}
    (hr : ReservedSlot.ofTag? tag = none) (h4 : Ne tag 0x44) (hn : isNestingTag tag = false)
    (bs : List Byte) :
    DataValue.decodeAt M W d b (tag :: bs) = (decodeValue M W b (tag :: bs)).bind fun p =>
      (need (p.1.depth M <= d) (.resourceLimit .depth)).map fun _ => (.atom p.1, p.2) := by
  rw [DataValue.decodeAt.eq_def]
  simp only [hr, h4, hn, ite_false]
  rfl

private theorem isDataTag_eq {tag : Byte} (h : tag < 0x44 \/ 0x49 < tag) :
    isDataTag tag = isPart1DataTag tag := by
  have hk : forall k : ValueKind, k.descriptor.tag < 0x44 \/ 0x49 < k.descriptor.tag ->
      (encodingPartOf k != .part3) = (encodingPartOf k == .part1) := by
    intro k; cases k <;> decide
  unfold isDataTag isPart1DataTag
  cases ht : ValueKind.ofTag? tag with
  | none => rfl
  | some k =>
    have he := List.find?_some (p := fun k : ValueKind => k.descriptor.tag == tag) ht
    rw [<- beq_iff_eq.mp he] at h
    exact hk k h

private theorem decode_other (M : Reval) (L : Limits) (bs : List Byte)
    (h : forall t, bs[1]? = some t -> t < 0x44 \/ 0x49 < t) :
    DataValue.decode M L bs = (decode M L bs).map .atom := by
  have map_bind {A B C : Type} (r : Dec A) (f : A -> Dec B) (g : B -> C) :
      (r.bind f).map g = r.bind fun a => (f a).map g := by cases r <;> rfl
  have map_ok {A B : Type} (a : A) (g : A -> B) : (Except.ok a : Dec A).map g = .ok (g a) := rfl
  match bs, h with
  | [], _ | [_], _ => rfl
  | v :: tag :: rest, h =>
    have ht := h tag rfl
    simp only [DataValue.decode, decode, map_bind, isDataTag_eq ht]
    refine congrArg _ (funext fun _ => ?_)
    cases hr : ReservedSlot.ofTag? tag with
    | some _ => rfl
    | none =>
      simp only [map_bind]
      refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))
      have hn : isNestingTag tag = false := by
        simp only [isNestingTag, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        dsimp only [Byte] at tag ht ⊢
        omega
      rw [DataValue.decodeBody, decodeBody, decodeAt_other M _ _ _ hr (by
        rintro rfl; exact absurd ht (by decide)) hn]
      cases hv : decodeValue M (wireLimits L) (Storage.mk L.maxNodes L.maxStorageBytes)
          (tag :: rest) with
      | error e => rfl
      | ok p =>
        have hs := decodeValue_sound M _ _ _ p.1 p.2.1 p.2.2 hv
        have hd := ((checkClassFits_eq_none_iff M _ p.1).mp
          ((classFits_eq_true_iff M _ p.1).mp hs.2.1)).2
        simp only [ok_bind, need_pos (show p.1.depth M <= L.maxDepth from hd), map_bind, map_ok]
        refine congrArg _ (funext fun _ => ?_)
        by_cases ha : Accepted M p.1
        · simp only [need_pos ha]
          rw [need_pos ((accepted_atom M p.1).mpr ha)]
        · simp only [need_neg ha]
          rw [need_neg (mt (accepted_atom M p.1).mp ha)]

/-- Proves `CompositeExtendsPartOne`. -/
public theorem compositeExtendsPartOne : CompositeExtendsPartOne := by
  refine ⟨fun a => ⟨?_, canonicalize_atom a, rfl, ?_, (canonical_iff _).trans (on_atom _ a)⟩,
    fun M L a => ⟨rfl, rfl, fitsBody_atom M L a, ?_, accepted_atom M a⟩, decode_other⟩
  · rw [DataValue.encode, canonicalize_atom, encodeBody_atom]
    rfl
  · exact (wellFormed_iff _).mpr ((on_atom _ a).mpr trivial)
  · rw [DataValue.Fits, encodeBody_atom]
    exact and_congr_left' (fitsBody_atom M L a)

end Kalyx.Proofs.Encoding.CompositePartOne
