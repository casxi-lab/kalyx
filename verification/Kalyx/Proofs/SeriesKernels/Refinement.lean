module

public import Kalyx.Statements.SeriesKernels.Refinement
import Mathlib.Util.CountHeartbeats

/-!
# The elementary kernels: planned proofs

The theorems of the five registered statements of
`Kalyx.Statements.SeriesKernels.Refinement`, whose types are exactly those statements.

The theorems are planned: each proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.SeriesKernels.Refinement

open Kalyx.Statements.SeriesKernels

/-- Proves `ExpPointRefines`. -/
public theorem expPointRefines : ExpPointRefines := by
  sorry

/-- Proves `LogKernelsRefine`. -/
public theorem logKernelsRefine : LogKernelsRefine := by
  sorry

/-- Proves `PiRunRefines`. -/
public theorem piRunRefines : PiRunRefines := by
  sorry

/-- Proves `AtanKernelsRefine`. -/
public theorem atanKernelsRefine : AtanKernelsRefine := by
  sorry

/-- Proves `KernelRunsRefine`. -/
public theorem kernelRunsRefine : KernelRunsRefine := by
  sorry

end Kalyx.Proofs.SeriesKernels.Refinement
