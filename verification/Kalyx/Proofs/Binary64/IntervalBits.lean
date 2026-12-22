module

public import Kalyx.Statements.Binary64.Interval
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalars: planned proofs for stored intervals

One theorem for each registered statement about the representation, the
inclusion and the endpoints of the intervals on 64-bit patterns. Every theorem
here is planned until an independent proof pull request proves it.
-/

namespace Kalyx.Proofs.Binary64.IntervalBits

open Kalyx.Statements.Binary64

/-- Proves `IntervalRepresentation`. -/
public theorem intervalRepresentation : IntervalRepresentation := by
  sorry

/-- Proves `IntervalInclusion`. -/
public theorem intervalInclusion : IntervalInclusion := by
  sorry

/-- Proves `IntervalEndpoints`. -/
public theorem intervalEndpoints : IntervalEndpoints := by
  sorry

end Kalyx.Proofs.Binary64.IntervalBits
