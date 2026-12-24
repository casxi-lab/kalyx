module

public import Kalyx.Statements.Registry.Items
import Mathlib.Util.CountHeartbeats

/-!
# Function registry: planned proofs for the derivatives and their regions

The theorem here is planned until an independent proof pull request proves it.
The statement is in `Kalyx.Statements.Registry.Items`.
-/

namespace Kalyx.Proofs.Registry.Derivatives

open Kalyx.Statements.Registry

/-- Proves `DerivativesOnRegions`. -/
public theorem derivativesOnRegions : DerivativesOnRegions := by
  sorry

end Kalyx.Proofs.Registry.Derivatives
