module

public import Kalyx.Statements.RegistryLookup.Vectors
import Kalyx.Proofs.RegistryLookup.Refinement
import Mathlib.Util.CountHeartbeats

/-!
# Function registry, records and lookup: proof of the vectors

Proves `LookupVectorWitnesses` of `Kalyx.Statements.RegistryLookup.Vectors`, whose
type is exactly that statement. What `lookup` and `resolve` do on a name follows
from their refinement theorems and from the specification, which is evaluated on
the written-out name; the records are read from the table of the code itself.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

open Aeneas
open Aeneas.Std hiding Error
open Aeneas.Std.Result
open KalyxGen.RegistryLookup
open Kalyx.Spec.Registry
open Kalyx.Statements.RegistryLookup
open Kalyx.Proofs.RegistryLookup.Refinement

namespace Kalyx.Proofs.RegistryLookup.Vectors

/-- Proves `LookupVectorWitnesses`. -/
public theorem lookupVectorWitnesses : LookupVectorWitnesses := by
  -- A name for which the specification gives a key is found, whatever the span.
  have known (bytes : Slice U8) (id : registry.FunctionId)
      (h : lookup (bytesOf bytes) = some (keyOf id)) :
      registry.lookup bytes = ok (some id) ∧
        ∀ span, registry.resolve bytes span = ok (.Ok id) := by
    refine ⟨?_, fun span => ?_⟩
    · obtain ⟨found, call, same⟩ := lookupRefines bytes
      obtain ⟨i, rfl, hi⟩ := Option.map_eq_some_iff.1 (same.trans h)
      rw [call, (lookupRepresentationFaithful.1.1 i id).1 hi]
    · have entry := resolveRefines bytes span
      rw [h] at entry
      obtain ⟨i, call, hi⟩ := entry
      rw [call, (lookupRepresentationFaithful.1.1 i id).1 hi]
  -- A name for which it gives none is refused.
  have unknown (bytes : Slice U8) (h : lookup (bytesOf bytes) = none) :
      registry.lookup bytes = ok none ∧
        ∀ span, ∃ message, registry.resolve bytes span = unknownName message span := by
    refine ⟨?_, fun span => ?_⟩
    · obtain ⟨found, call, same⟩ := lookupRefines bytes
      rw [call, Option.map_eq_none_iff.1 (same.trans h)]
    · have entry := resolveRefines bytes span
      rw [h] at entry
      exact entry
  refine ⟨fun v hv => ?_, fun bytes hb => ?_, ?_, ?_, ?_⟩
  · have h : ∀ v ∈ Vectors.names, lookup (bytesOf v.1) = some (keyOf v.2.1) := by
      decide +kernel
    exact ⟨(known _ _ (h v hv)).1, (known _ _ (h v hv)).2 _⟩
  · have h : ∀ bytes ∈ Vectors.unknownNames, lookup (bytesOf bytes) = none := by decide +kernel
    exact ⟨(unknown _ (h bytes hb)).1, (unknown _ (h bytes hb)).2 _⟩
  · exact (known _ .Sin (by decide +kernel)).2 _
  · exact (unknown _ (by decide +kernel)).2 _
  · simp only [Vectors.records, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
      implies_true, and_true]
    unfold registry.record Std.Array.index_usize registry.RECORDS
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

end Kalyx.Proofs.RegistryLookup.Vectors
