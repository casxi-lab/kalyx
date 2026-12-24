module

public import Kalyx.Statements.Registry.Items
import Mathlib.Util.CountHeartbeats

/-!
# Function registry: planned proofs for the cuts

The theorem here is planned until an independent proof pull request proves it.
The statement is in `Kalyx.Statements.Registry.Items`.
-/

namespace Kalyx.Proofs.Registry.Cuts

open Kalyx.Statements.Registry

/-- Proves `CutsExact`. -/
public theorem cutsExact : CutsExact := by
  sorry

end Kalyx.Proofs.Registry.Cuts
