module

public import Kalyx.Statements.Registry.Items
import Mathlib.Util.CountHeartbeats

/-!
# Function registry: planned proofs for the inference and the exempt slots

Every theorem here is planned until an independent proof pull request proves it.
The statements are in `Kalyx.Statements.Registry.Items`.
-/

namespace Kalyx.Proofs.Registry.Slots

open Kalyx.Statements.Registry

/-- Proves `InferenceHolds`. -/
public theorem inferenceHolds : InferenceHolds := by
  sorry

/-- Proves `ExemptSlotsEmpty`. -/
public theorem exemptSlotsEmpty : ExemptSlotsEmpty := by
  sorry

end Kalyx.Proofs.Registry.Slots
