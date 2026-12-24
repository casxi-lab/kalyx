module

public import Kalyx.Statements.SeriesKernels.Vectors
import Mathlib.Util.CountHeartbeats

/-!
# The vectors of the elementary kernels: planned proof

The theorem of the registered statement of
`Kalyx.Statements.SeriesKernels.Vectors`, whose type is exactly that statement.

The theorem is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.SeriesKernels.Vectors

open Kalyx.Statements.SeriesKernels

/-- Proves `KernelVectorWitnesses`. -/
public theorem kernelVectorWitnesses : KernelVectorWitnesses := by
  sorry

end Kalyx.Proofs.SeriesKernels.Vectors
