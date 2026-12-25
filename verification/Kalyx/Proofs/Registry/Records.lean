module

public import Kalyx.Statements.Registry.Records
import Kalyx.Proofs.Registry.Functions
import Mathlib.Util.CountHeartbeats

/-!
# Function registry: the records and the lookup

Proves `RecordsFollowKeys`, `LookupFindsNames` and `CallErrorOrder` of
`Kalyx.Statements.Registry.Records`. What speaks of the eleven records alone is
decided by evaluation. A lookup finds a record of the list whose name is the
name searched for, and finds the name of every record, so it is exact on every
list of bytes. A call is read off from its two checks, the number of arguments
and then the domain.
-/

namespace Kalyx.Proofs.Registry.Records

open Kalyx.Spec.Registry Kalyx.Statements.Registry

/-! ## Records -/

/-- The key of the record of a key. -/
private theorem key_record (key : Key) : (record key).key = key := by cases key <;> rfl

/-- Proves `RecordsFollowKeys`. -/
public theorem recordsFollowKeys : RecordsFollowKeys :=
  ⟨by decide +kernel, fun key => ⟨List.mem_map_of_mem (mem_keys key), key_record key⟩,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## Lookup -/

/-- The name of a record is found, and it is the name of no other record. -/
private theorem lookup_bytes (key : Key) : lookup (record key).bytes = some key :=
  (by decide +kernel : ∀ k ∈ Key.all, lookup (record k).bytes = some k) key (mem_keys key)

/-- The lookup gives a key exactly for the name of its record. -/
private theorem lookup_eq_some_iff (name : List UInt8) (key : Key) :
    lookup name = some key ↔ name = (record key).bytes := by
  refine ⟨fun h => ?_, fun h => h ▸ lookup_bytes key⟩
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hr)
  have hn : (record k).named name = true :=
    List.find?_some (p := fun r : Record => r.named name) hr
  simp only [Record.named, Bool.and_eq_true, beq_iff_eq] at hn
  change name = (record (record k).key).bytes
  rw [key_record, hn.2]

/-- Proves `LookupFindsNames`. -/
public theorem lookupFindsNames : LookupFindsNames := by
  refine ⟨lookup_eq_some_iff, fun name span key => ?_, fun name span h => ?_⟩
  · refine Iff.trans ?_ (lookup_eq_some_iff name key)
    unfold resolve
    cases lookup name <;> simp
  · have hl : lookup name = none := Option.eq_none_iff_forall_ne_some.2 fun key hk =>
      h key ((lookup_eq_some_iff name key).1 hk)
    exact ⟨{ cause := .fault .syntax, span := span, frames := [], message := "unknown function" },
      by simp only [resolve, hl], rfl, rfl, rfl, rfl⟩

/-! ## Calls -/

/-- A call with the right number of arguments has the outcome of the value, and
any other call is a syntax error. -/
private theorem call_eq (key : Key) (args : List ℂ) :
    call key args =
      if args.length = (record key).arity then
        (match value key args with
        | some v => .ok v
        | none => .error .outsideDomain)
      else .error .syntax := by
  unfold call arityFault
  split_ifs <;> rfl

/-- Proves `CallErrorOrder`. -/
public theorem callErrorOrder : CallErrorOrder := by
  have hd (key : Key) (args : List ℂ) : call key args = .error .outsideDomain ↔
      args.length = (record key).arity ∧ value key args = none := by
    rw [call_eq]
    split_ifs with h <;> cases value key args <;> simp [h]
  refine ⟨fun key args => ?_, hd, fun key args v => ?_, fun u d h => ?_⟩
  · rw [call_eq]
    split_ifs with h <;> cases value key args <;> simp [h]
  · rw [call_eq]
    split_ifs with h <;> cases value key args <;> simp [h]
  · refine (hd .rootn [u, d]).2 ⟨rfl, Option.not_isSome_iff_eq_none.1 fun hs => h ?_⟩
    obtain ⟨n, hn, rfl⟩ := isSome_rootn.1 hs
    exact ⟨n, by exact_mod_cast hn, (Int.cast_natCast n).symm⟩

end Kalyx.Proofs.Registry.Records
