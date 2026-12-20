module

public import Kalyx.Statements.Value
import Mathlib.Util.CountHeartbeats

/-!
# Value model: planned proofs for collection operations and `max_depth`

One theorem for each registered statement of `Kalyx.Statements.Value` in this
group, whose type is exactly that statement. Every theorem here is planned
until an independent proof pull request proves it.
-/

namespace Kalyx.Proofs.Value.Collections

open Kalyx.Statements.Value

/-- Proves `WellFormedCollectionOperations`. -/
public theorem wellFormedCollectionOperations : WellFormedCollectionOperations := by
  sorry

/-- Proves `MaxDepthBoundaryEnforcement`. -/
public theorem maxDepthBoundaryEnforcement : MaxDepthBoundaryEnforcement := by
  sorry

end Kalyx.Proofs.Value.Collections
