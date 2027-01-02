module

public import Kalyx.Statements.RegistryLookup.Vectors
import Mathlib.Util.CountHeartbeats

/-!
# Function registry, records and lookup: proof of the vectors, planned

One theorem for each registered statement of
`Kalyx.Statements.RegistryLookup.Vectors`, whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.RegistryLookup.Vectors

open Kalyx.Statements.RegistryLookup

/-- Proves `LookupVectorWitnesses`. -/
public theorem lookupVectorWitnesses : LookupVectorWitnesses := by
  sorry

end Kalyx.Proofs.RegistryLookup.Vectors
