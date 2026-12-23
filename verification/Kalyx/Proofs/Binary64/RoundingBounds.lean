module

public import Kalyx.Statements.Binary64.RoundingBounds
import Mathlib.Util.CountHeartbeats

/-!
# Error bounds of rounding to nearest: planned proof

The theorem of the registered statement of
`Kalyx.Statements.Binary64.RoundingBounds`, whose type is exactly that statement.

The theorem is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
This module depends on no generated code, and neither may its proof.
-/

namespace Kalyx.Proofs.Binary64.RoundingBounds

open Kalyx.Statements.Binary64

/-- Proves `RoundingBounds`. -/
public theorem roundingBounds : RoundingBounds := by
  sorry

end Kalyx.Proofs.Binary64.RoundingBounds
