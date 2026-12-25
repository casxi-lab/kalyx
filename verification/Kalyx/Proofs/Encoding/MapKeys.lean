module

public import Kalyx.Spec.Encoding.CollectionCodec
import Kalyx.Proofs.Encoding.Primitives
import Kalyx.Proofs.Encoding.RoundTrip
import Kalyx.Proofs.Encoding.KeyOrder
import Kalyx.Proofs.Encoding.CompositeRoundTrip
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: a map entry with a bad key

A map whose first entry begins with something that is not a key fails with `invalid`,
whatever stands behind it.
-/

namespace Kalyx.Proofs.Encoding.MapKeys

open Kalyx.Spec.Fields (Storage)
open Kalyx.Spec.Value (Limits containerOverhead)
open Kalyx.Spec.Encoding
open Kalyx.Proofs.Encoding.Primitives
open Kalyx.Proofs.Encoding.RoundTrip
open Kalyx.Proofs.Encoding.KeyOrder
open Kalyx.Proofs.Encoding.CompositeRoundTrip

private theorem decode_map_entry_invalid (M : Reval) (T : CommandTable) (L : Limits) (n : Nat)
    (entry : List Byte) (hn : n + 2 <= L.maxNodes) (hb : 8 <= L.maxStorageBytes)
    (hd : 1 <= L.maxDepth)
    (hl : (version :: 0x48 :: encodeNat (n + 1) ++ entry).length <= L.maxInputBytes)
    (hk : forall W, decodeMapKey W entry = .error .invalid) :
    DataValue.decode M T L (version :: 0x48 :: encodeNat (n + 1) ++ entry) = .error .invalid := by
  have hp := decodeAt_parts M (wireLimits L) (L.maxDepth - 1)
    (Storage.mk L.maxNodes L.maxStorageBytes) (tag := 0x48) rfl (List.replicate (n + 1) []) entry
  have hc : charge containerOverhead (Storage.mk L.maxNodes L.maxStorageBytes) =
      .ok (Storage.mk (L.maxNodes - 1) (L.maxStorageBytes - 8)) := by
    simp only [charge, containerOverhead, Nat.not_lt.mpr hb,
      Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_left 1 (n + 1)) hn), ite_false]
  have hs := readSize_encodeNat .nodes (L.maxNodes - 1) (n + 1) entry
  rw [ite_eq_left (show n + 1 <= L.maxNodes - 1 from Nat.le_sub_of_add_le hn)] at hs
  simp only [encodeParts, List.length_replicate, List.flatten_replicate_nil, List.append_nil,
    List.nil_append, List.cons_append, Nat.sub_add_cancel hd, hc, ok_bind, hs] at hp
  simp only [List.cons_append, List.length_cons] at hl ⊢
  rw [decode_cons M T L rfl, need_pos hl, ok_bind, DataValue.decodeBody, hp]
  simp only [readParts, readEntries, hk]
  rfl

/-- An unknown tag of a key, and a truth key that is neither `0x00` nor `0x01`, in front of
the first entry of a map. -/
public theorem decode_map_key_invalid (M : Reval) (T : CommandTable) (L : Limits) (n : Nat)
    (b : Byte) (rest : List Byte) :
    let input (entry : List Byte) := version :: 0x48 :: encodeNat (n + 1) ++ entry
    n + 2 <= L.maxNodes -> 8 <= L.maxStorageBytes -> 1 <= L.maxDepth ->
    (0x02 < b -> (input (b :: rest)).length <= L.maxInputBytes ->
      DataValue.decode M T L (input (b :: rest)) = .error .invalid) /\
    (0x01 < b -> (input (0x00 :: b :: rest)).length <= L.maxInputBytes ->
      DataValue.decode M T L (input (0x00 :: b :: rest)) = .error .invalid) := by
  intro input hn hb hd
  exact ⟨fun h hl => decode_map_entry_invalid M T L n _ hn hb hd hl fun W =>
      decodeMapKey_tag_invalid W b rest h,
    fun h hl => decode_map_entry_invalid M T L n _ hn hb hd hl fun W =>
      decodeMapKey_bool_invalid W b rest h⟩

end Kalyx.Proofs.Encoding.MapKeys
