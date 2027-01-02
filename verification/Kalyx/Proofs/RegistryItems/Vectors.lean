module

public import Kalyx.Statements.RegistryItems.Vectors
import Mathlib.Util.CountHeartbeats

/-!
# Function registry, items and identities: proof of the vectors, planned

One theorem for each registered statement of
`Kalyx.Statements.RegistryItems.Vectors`, whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.RegistryItems.Vectors

open Kalyx.Statements.RegistryItems

/-- Proves `ItemsVectorWitnesses`. -/
public theorem itemsVectorWitnesses : ItemsVectorWitnesses := by
  sorry

end Kalyx.Proofs.RegistryItems.Vectors
