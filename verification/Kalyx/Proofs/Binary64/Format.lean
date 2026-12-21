module

public import Kalyx.Statements.Binary64.Format
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalar Part 1: planned proofs for format and real-level rounding

One theorem for each registered statement of `Kalyx.Statements.Binary64.Format`
covering the format representation, real-level directed rounding (`down`/`up`),
and rounding to nearest with ties to even (`nearest` and `RelativeBound`).
Every theorem here is planned until an independent proof pull request proves it.
-/

namespace Kalyx.Proofs.Binary64.Format

open Kalyx.Statements.Binary64

/-- Proves `FormatRepresentation`. -/
public theorem formatRepresentation : FormatRepresentation := by
  sorry

/-- Proves `DirectedRealRounding`. -/
public theorem directedRealRounding : DirectedRealRounding := by
  sorry

/-- Proves `RoundingToNearestEven`. -/
public theorem roundingToNearestEven : RoundingToNearestEven := by
  sorry

end Kalyx.Proofs.Binary64.Format
