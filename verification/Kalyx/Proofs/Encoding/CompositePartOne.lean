module

public import Kalyx.Statements.Encoding.Collections
import Kalyx.Proofs.Encoding.Primitives
import Kalyx.Proofs.Encoding.Values
import Kalyx.Proofs.Encoding.RoundTrip
import Kalyx.Proofs.Encoding.Fields
import Kalyx.Proofs.Encoding.CompositeValues
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: the first part inside the codec of composite values

Proves `CompositeExtendsPartOne`. `decodeAt_other` says what the decoder does with a tag
that is none of the nine new ones: it is the one of the first part, followed by the depth.
`decodeBody_other` says the same of a whole body, for data values and for stored ones.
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

private theorem accepted_atom (M : Reval) (T : CommandTable) (a : Part1Value) :
    (DataValue.atom a).Accepted M T <-> Accepted M a :=
  (accepted_iff M T _).trans (on_atom _ a)

private theorem fitsBody_atom (M : Reval) (L : Limits) (a : Part1Value) :
    (DataValue.atom a).FitsBody M L <-> a.FitsBody M L := by
  have hc : Checks M (wireLimits L) (.atom a) <->
      a.checkFields M (wireLimits L) = none /\ a.checkRecheck M L = none := on_atom _ a
  rw [fitsBody_iff, hc, Part1Value.FitsBody, classFits_eq_true_iff, checkClassFits_eq_none_iff]
  exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩,
    fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩

/-! ## Other tags than the nine new ones -/

/-- The tags of the kinds that are new behind the first part. -/
public abbrev newTags : List Byte :=
  [0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4A, 0x4B, 0x4D]

/-- An atom, or a tag that is unknown, is left to the decoder of the first part. -/
public theorem decodeAt_other (M : Reval) (W : WireLimits) (d : Nat) (b : Storage) {tag : Byte}
    (hr : ReservedSlot.ofTag? tag = none)
    (hn : Not (tag ∈ [0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4A, 0x4B, 0x4D])) (bs : List Byte) :
    DataValue.decodeAt M W d b (tag :: bs) = (decodeValue M W b (tag :: bs)).bind fun p =>
      (need (p.1.depth M <= d) (.resourceLimit .depth)).map fun _ => (.atom p.1, p.2) := by
  have hs : isNestingTag tag = false := by
    simp only [isNestingTag, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    simp only [List.mem_cons, List.not_mem_nil, not_or] at hn
    dsimp only [Byte] at tag hn ⊢
    omega
  simp only [List.mem_cons, List.not_mem_nil, not_or] at hn
  rw [DataValue.decodeAt.eq_def]
  simp only [hr, hn, hs, ite_false]
  rfl

public theorem isDataTag_eq {tag : Byte} (h : Not (tag ∈ newTags)) :
    isDataTag tag = isPart1DataTag tag := by
  have hk : forall k : ValueKind, Not (k.descriptor.tag ∈ newTags) ->
      true = (encodingPartOf k == .part1) := by
    intro k; cases k <;> decide
  unfold isDataTag isPart1DataTag
  cases ht : ValueKind.ofTag? tag with
  | none => rfl
  | some k =>
    have he := List.find?_some (p := fun k : ValueKind => k.descriptor.tag == tag) ht
    rw [<- beq_iff_eq.mp he] at h
    exact hk k h

public theorem map_bind {A B C : Type} (r : Dec A) (f : A -> Dec B) (g : B -> C) :
    (r.bind f).map g = r.bind fun a => (f a).map g := by cases r <;> rfl

/-- A body with such a tag is one of the first part. -/
public theorem decodeBody_other (M : Reval) (T : CommandTable) (L : Limits) {tag : Byte}
    (hr : ReservedSlot.ofTag? tag = none) (ht : Not (tag ∈ newTags)) (rest : List Byte) :
    DataValue.decodeBody M T L (tag :: rest) = (decodeBody M L (tag :: rest)).map .atom := by
  have map_ok {A B : Type} (a : A) (g : A -> B) : (Except.ok a : Dec A).map g = .ok (g a) := rfl
  rw [DataValue.decodeBody, decodeBody, decodeAt_other M _ _ _ hr ht]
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
      rw [need_pos ((accepted_atom M T p.1).mpr ha)]
    · simp only [need_neg ha]
      rw [need_neg (mt (accepted_atom M T p.1).mp ha)]

private theorem decode_other (M : Reval) (T : CommandTable) (L : Limits) (bs : List Byte)
    (h : forall t, bs[1]? = some t -> Not (t ∈ newTags)) :
    DataValue.decode M T L bs = (decode M L bs).map .atom := by
  match bs, h with
  | [], _ | [_], _ => rfl
  | v :: tag :: rest, h =>
    have ht := h tag rfl
    simp only [DataValue.decode, decode, map_bind, isDataTag_eq ht]
    refine congrArg _ (funext fun _ => ?_)
    cases hr : ReservedSlot.ofTag? tag with
    | some _ => rfl
    | none =>
      simp only [map_bind, decodeBody_other M T L hr ht]

/-- Proves `CompositeExtendsPartOne`. -/
public theorem compositeExtendsPartOne : CompositeExtendsPartOne := by
  refine ⟨fun a => ⟨?_, canonicalize_atom a, rfl, ?_, (canonical_iff _).trans (on_atom _ a)⟩,
    fun M T L a => ⟨rfl, rfl, fitsBody_atom M L a, ?_, accepted_atom M T a⟩, decode_other⟩
  · rw [DataValue.encode, canonicalize_atom, encodeBody_atom]
    rfl
  · exact (wellFormed_iff _).mpr ((on_atom _ a).mpr trivial)
  · rw [DataValue.Fits, encodeBody_atom]
    exact and_congr_left' (fitsBody_atom M L a)

end Kalyx.Proofs.Encoding.CompositePartOne
