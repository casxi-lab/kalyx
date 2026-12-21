module

public import Kalyx.Statements.Binary64.Eft
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalar Part 1: planned proofs for primitives and error-free transformations

One theorem for each registered statement covering the hardware primitive
refinement boundary (`Primitives.Refines` and three-fault exclusion) and the
error-free transformations `twoSum` and `twoProduct`. Every theorem here is
planned until an independent proof pull request proves it.
-/

namespace Kalyx.Proofs.Binary64.Eft

open Kalyx.Statements.Binary64

/-- Proves `PrimitiveRefinementBoundary`. -/
public theorem primitiveRefinementBoundary : PrimitiveRefinementBoundary := by
  sorry

/-- Proves `ErrorFreeTransformations`. -/
public theorem errorFreeTransformations : ErrorFreeTransformations := by
  sorry

end Kalyx.Proofs.Binary64.Eft
