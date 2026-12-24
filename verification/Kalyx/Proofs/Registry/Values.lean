module

public import Kalyx.Statements.Registry.Items
import Mathlib.Util.CountHeartbeats

/-!
# Function registry: planned proofs for the principal ranges and special values

Every theorem here is planned until an independent proof pull request proves it.
The statements are in `Kalyx.Statements.Registry.Items`.
-/

namespace Kalyx.Proofs.Registry.Values

open Kalyx.Statements.Registry

/-- Proves `PrincipalRanges`. -/
public theorem principalRanges : PrincipalRanges := by
  sorry

/-- Proves `PointValues`. -/
public theorem pointValues : PointValues := by
  sorry

end Kalyx.Proofs.Registry.Values
