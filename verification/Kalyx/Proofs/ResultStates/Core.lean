module

public import Kalyx.Statements.ResultStates.Core
import Mathlib.Util.CountHeartbeats

/-!
# Errors and result states: planned proofs

One theorem for each registered statement of
`Kalyx.Statements.ResultStates.Core`. Every theorem here is planned until an
independent proof pull request proves it.
-/

namespace Kalyx.Proofs.ResultStates.Core

open Kalyx.Statements.ResultStates

/-- Proves `SameErrorHasFiveParts`. -/
public theorem sameErrorHasFiveParts : SameErrorHasFiveParts := by
  sorry

/-- Proves `BoundaryRule`. -/
public theorem boundaryRule : BoundaryRule := by
  sorry

/-- Proves `SettleOutcomes`. -/
public theorem settleOutcomes : SettleOutcomes := by
  sorry

/-- Proves `EvaluationStopOutcomes`. -/
public theorem evaluationStopOutcomes : EvaluationStopOutcomes := by
  sorry

/-- Proves `FirstHaltEndsComputation`. -/
public theorem firstHaltEndsComputation : FirstHaltEndsComputation := by
  sorry

/-- Proves `ErrorEntersUnchanged`. -/
public theorem errorEntersUnchanged : ErrorEntersUnchanged := by
  sorry

/-- Proves `CapTextAndState`. -/
public theorem capTextAndState : CapTextAndState := by
  sorry

end Kalyx.Proofs.ResultStates.Core
