module

public import Kalyx.Statements.Binary64Interval.Operations
import Mathlib.Util.CountHeartbeats

/-!
# Extracted intervals, sums, differences and products: planned proofs

One theorem for each registered statement of
`Kalyx.Statements.Binary64Interval.Operations`, whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64Interval.Operations

open Kalyx.Statements.Binary64Interval

/-- Proves `IntervalAddRefines`. -/
public theorem intervalAddRefines : IntervalAddRefines := by
  sorry

/-- Proves `IntervalSubtractRefines`. -/
public theorem intervalSubtractRefines : IntervalSubtractRefines := by
  sorry

/-- Proves `IntervalMultiplyRefines`. -/
public theorem intervalMultiplyRefines : IntervalMultiplyRefines := by
  sorry

end Kalyx.Proofs.Binary64Interval.Operations
