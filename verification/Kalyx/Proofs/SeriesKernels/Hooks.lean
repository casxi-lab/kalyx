module

public import Kalyx.Statements.SeriesKernels.Hooks
import Mathlib.Util.CountHeartbeats

/-!
# The hooks of the summation loop: planned proofs

The theorems of the five registered statements of
`Kalyx.Statements.SeriesKernels.Hooks`, whose types are exactly those statements.

The theorems are planned: each proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.SeriesKernels.Hooks

open Kalyx.Statements.SeriesKernels

/-- Proves `PowerTwoRefines`. -/
public theorem powerTwoRefines : PowerTwoRefines := by
  sorry

/-- Proves `StopRuleRefines`. -/
public theorem stopRuleRefines : StopRuleRefines := by
  sorry

/-- Proves `ExpHooksRefine`. -/
public theorem expHooksRefine : ExpHooksRefine := by
  sorry

/-- Proves `LogHooksRefine`. -/
public theorem logHooksRefine : LogHooksRefine := by
  sorry

/-- Proves `AtanHooksRefine`. -/
public theorem atanHooksRefine : AtanHooksRefine := by
  sorry

end Kalyx.Proofs.SeriesKernels.Hooks
