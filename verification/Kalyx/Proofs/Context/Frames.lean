module

public import Kalyx.Statements.Context.Frames
import Mathlib.Util.CountHeartbeats

/-!
# Request context frame table: planned proofs

One theorem for each registered statement of `Kalyx.Statements.Context.Frames`,
whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until an independent proof
pull request proves it, and `verification/statements.json` registers it as
`planned`. Mathlib is imported so that the gate counts the heartbeats of each
theorem.
-/

namespace Kalyx.Proofs.Context.Frames

open Kalyx.Statements.Context

/-- Proves `FrameEnterAndLimits`. -/
public theorem frameEnterAndLimits : FrameEnterAndLimits := by
  sorry

/-- Proves `FrameCostAndStaleTokens`. -/
public theorem frameCostAndStaleTokens : FrameCostAndStaleTokens := by
  sorry

/-- Proves `FrameLeaveAndTruncation`. -/
public theorem frameLeaveAndTruncation : FrameLeaveAndTruncation := by
  sorry

/-- Proves `MarkAndRestoreSemantics`. -/
public theorem markAndRestoreSemantics : MarkAndRestoreSemantics := by
  sorry

/-- Proves `FrameInvariantsPreserved`. -/
public theorem frameInvariantsPreserved : FrameInvariantsPreserved := by
  sorry

end Kalyx.Proofs.Context.Frames
