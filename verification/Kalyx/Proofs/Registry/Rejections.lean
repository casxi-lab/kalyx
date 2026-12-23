module

public import Kalyx.Statements.Registry.Items
import Mathlib.Util.CountHeartbeats

/-!
# Function registry: planned proofs for the rejected registries

The theorem here is planned until an independent proof pull request proves it.
The statement is in `Kalyx.Statements.Registry.Items`.
-/

namespace Kalyx.Proofs.Registry.Rejections

open Kalyx.Statements.Registry

/-- Proves `FalseFactsRejected`. -/
public theorem falseFactsRejected : FalseFactsRejected := by
  sorry

end Kalyx.Proofs.Registry.Rejections
