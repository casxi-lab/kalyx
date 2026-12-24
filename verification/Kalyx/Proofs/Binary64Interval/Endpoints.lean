module

public import Kalyx.Statements.Binary64Interval.Endpoints
import Mathlib.Util.CountHeartbeats

/-!
# Extracted intervals, endpoints, constructor and zero test: planned proofs

One theorem for each registered statement of
`Kalyx.Statements.Binary64Interval.Endpoints`, whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64Interval.Endpoints

open Kalyx.Statements.Binary64Interval

/-- Proves `PositiveZeroRefines`. -/
public theorem positiveZeroRefines : PositiveZeroRefines := by
  sorry

/-- Proves `MinimumRefines`. -/
public theorem minimumRefines : MinimumRefines := by
  sorry

/-- Proves `MaximumRefines`. -/
public theorem maximumRefines : MaximumRefines := by
  sorry

/-- Proves `ProductRefines`. -/
public theorem productRefines : ProductRefines := by
  sorry

/-- Proves `NewRefines`. -/
public theorem newRefines : NewRefines := by
  sorry

/-- Proves `EndpointsRefines`. -/
public theorem endpointsRefines : EndpointsRefines := by
  sorry

/-- Proves `LowerRefines`. -/
public theorem lowerRefines : LowerRefines := by
  sorry

/-- Proves `UpperRefines`. -/
public theorem upperRefines : UpperRefines := by
  sorry

/-- Proves `IntervalIsZeroRefines`. -/
public theorem intervalIsZeroRefines : IntervalIsZeroRefines := by
  sorry

/-- Proves `IntervalNegateRefines`. -/
public theorem intervalNegateRefines : IntervalNegateRefines := by
  sorry

end Kalyx.Proofs.Binary64Interval.Endpoints
