module

public import Kalyx.Statements.SeriesKernels.Premises
import Mathlib.Util.CountHeartbeats

/-!
# The premises of the elementary kernels: planned proof

The theorem of the registered statement of
`Kalyx.Statements.SeriesKernels.Premises`, whose type is exactly that statement.

The theorem is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.SeriesKernels.Premises

open Kalyx.Statements.SeriesKernels

/-- Proves `KernelPremisesSatisfiable`. -/
public theorem kernelPremisesSatisfiable : KernelPremisesSatisfiable := by
  sorry

end Kalyx.Proofs.SeriesKernels.Premises
