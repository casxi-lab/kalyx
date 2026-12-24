module

public import Kalyx.Statements.Binary64Directed.Premises
import Mathlib.Util.CountHeartbeats

/-!
# The premises of directed rounding: planned proof

The theorem of the registered statement of
`Kalyx.Statements.Binary64Directed.Premises`, whose type is exactly that statement.

It is planned: its proof is `sorry` until a proof pull request proves it, and
`verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of the theorem.
-/

namespace Kalyx.Proofs.Binary64Directed.Premises

open Kalyx.Statements.Binary64Directed

/-- Proves `DirectedPremisesSatisfiable`. -/
public theorem directedPremisesSatisfiable : DirectedPremisesSatisfiable := by
  sorry

end Kalyx.Proofs.Binary64Directed.Premises
