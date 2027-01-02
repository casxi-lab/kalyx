module

public import Kalyx.Statements.RegistryItems.Vectors
import Mathlib.Util.CountHeartbeats

/-!
# Function registry, items and identities: proof of the vectors

Proves `ItemsVectorWitnesses` of `Kalyx.Statements.RegistryItems.Vectors`, whose
type is exactly that statement: each of the 21 calls is evaluated on its table, and
the result is the written-out one in every field. Mathlib is imported so that the
gate counts the heartbeats of each theorem.
-/

open Aeneas
open Aeneas.Std hiding Error
open KalyxGen.RegistryItems
open Kalyx.Statements.RegistryItems

namespace Kalyx.Proofs.RegistryItems.Vectors

/-- Proves `ItemsVectorWitnesses`. -/
public theorem itemsVectorWitnesses : ItemsVectorWitnesses := by
  constructor
  · simp only [Vectors.items, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    unfold registry.items Std.Array.index_usize registry.ITEMS
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl
  · simp only [Vectors.identities, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
      implies_true, and_true]
    unfold registry.identity Std.Array.index_usize registry.IDENTITIES
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

end Kalyx.Proofs.RegistryItems.Vectors
