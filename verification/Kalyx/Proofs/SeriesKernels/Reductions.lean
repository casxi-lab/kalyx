module

public import Kalyx.Statements.SeriesKernels.Reductions
import Mathlib.Util.CountHeartbeats

/-!
# The remainder and the reduction loops: planned proofs

The theorems of the two registered statements of
`Kalyx.Statements.SeriesKernels.Reductions`, whose types are exactly those statements.

The theorems are planned: each proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.SeriesKernels.Reductions

open Kalyx.Statements.SeriesKernels

/-- Proves `EncloseRefines`. -/
public theorem encloseRefines : EncloseRefines := by
  sorry

/-- Proves `ReductionLoopsRefine`. -/
public theorem reductionLoopsRefine : ReductionLoopsRefine := by
  sorry

end Kalyx.Proofs.SeriesKernels.Reductions
