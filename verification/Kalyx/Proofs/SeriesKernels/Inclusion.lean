module

public import Kalyx.Statements.SeriesKernels.Inclusion
import Mathlib.Util.CountHeartbeats

/-!
# The inclusion of the elementary kernels: planned proof

The theorem of the registered statement of
`Kalyx.Statements.SeriesKernels.Inclusion`, whose type is exactly that statement.

The theorem is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.SeriesKernels.Inclusion

open Kalyx.Statements.SeriesKernels

/-- Proves `KernelInclusion`. -/
public theorem kernelInclusion : KernelInclusion := by
  sorry

end Kalyx.Proofs.SeriesKernels.Inclusion
