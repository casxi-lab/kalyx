module

public import Kalyx.Statements.Binary64Interval.Inclusion
import Mathlib.Util.CountHeartbeats

/-!
# Extracted intervals, inclusion and exact endpoints: planned proofs

One theorem for each registered statement of
`Kalyx.Statements.Binary64Interval.Inclusion`, whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64Interval.Inclusion

open Kalyx.Statements.Binary64Interval

/-- Proves `IntervalCodeInclusion`. -/
public theorem intervalCodeInclusion : IntervalCodeInclusion := by
  sorry

/-- Proves `IntervalCodeEndpoints`. -/
public theorem intervalCodeEndpoints : IntervalCodeEndpoints := by
  sorry

end Kalyx.Proofs.Binary64Interval.Inclusion
