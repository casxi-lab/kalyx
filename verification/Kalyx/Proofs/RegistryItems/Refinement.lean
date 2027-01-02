module

public import Kalyx.Statements.RegistryItems.Refinement
import Mathlib.Util.CountHeartbeats

/-!
# Function registry, items and identities: refinement proofs, planned

One theorem for each registered statement of
`Kalyx.Statements.RegistryItems.Refinement`, whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.RegistryItems.Refinement

open Kalyx.Statements.RegistryItems

/-- Proves `ItemsRepresentationFaithful`. -/
public theorem itemsRepresentationFaithful : ItemsRepresentationFaithful := by
  sorry

/-- Proves `ItemsRefine`. -/
public theorem itemsRefine : ItemsRefine := by
  sorry

/-- Proves `IdentityRefines`. -/
public theorem identityRefines : IdentityRefines := by
  sorry

/-- Proves `CodeTableIsRegistry`. -/
public theorem codeTableIsRegistry : CodeTableIsRegistry := by
  sorry

/-- Proves `CodeFactsHold`. -/
public theorem codeFactsHold : CodeFactsHold := by
  sorry

end Kalyx.Proofs.RegistryItems.Refinement
