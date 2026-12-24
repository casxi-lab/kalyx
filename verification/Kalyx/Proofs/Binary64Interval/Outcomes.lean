module

public import Kalyx.Statements.Binary64Interval.Outcomes
import Mathlib.Util.CountHeartbeats

/-!
# Extracted intervals, reciprocals, quotients and square roots: planned proofs

One theorem for each registered statement of
`Kalyx.Statements.Binary64Interval.Outcomes`, whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64Interval.Outcomes

open Kalyx.Statements.Binary64Interval

/-- Proves `IntervalReciprocalRefines`. -/
public theorem intervalReciprocalRefines : IntervalReciprocalRefines := by
  sorry

/-- Proves `IntervalDivideRefines`. -/
public theorem intervalDivideRefines : IntervalDivideRefines := by
  sorry

/-- Proves `IntervalSqrtRefines`. -/
public theorem intervalSqrtRefines : IntervalSqrtRefines := by
  sorry

end Kalyx.Proofs.Binary64Interval.Outcomes
