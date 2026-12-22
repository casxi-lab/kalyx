module

public import Kalyx.Statements.Binary64.Directed
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalars: planned proofs for directed rounding from rounding to nearest

One theorem for each registered statement about the directed roundings that the
sign of the error of rounding to nearest determines, and the five directed
helpers on 64-bit patterns. Every theorem here is planned until an independent
proof pull request proves it.
-/

namespace Kalyx.Proofs.Binary64.Directed

open Kalyx.Statements.Binary64

/-- Proves `DirectedRoundingFromNearest`. -/
public theorem directedRoundingFromNearest : DirectedRoundingFromNearest := by
  sorry

/-- Proves `DirectedPairs`. -/
public theorem directedPairs : DirectedPairs := by
  sorry

end Kalyx.Proofs.Binary64.Directed
