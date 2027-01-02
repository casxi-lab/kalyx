module

public import Kalyx.Statements.Binary64DoubleDouble.Premises
import Mathlib.Util.CountHeartbeats

/-!
# The premises of double-double numbers: planned proof

The theorem of the registered statement of
`Kalyx.Statements.Binary64DoubleDouble.Premises`, whose type is exactly that
statement.

It is planned: its proof is `sorry` until a proof pull request proves it, and
`verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of the theorem.
-/

namespace Kalyx.Proofs.Binary64DoubleDouble.Premises

open Kalyx.Statements.Binary64DoubleDouble

/-- Proves `DoubleDoublePremisesSatisfiable`. -/
public theorem doubleDoublePremisesSatisfiable : DoubleDoublePremisesSatisfiable := by
  sorry

end Kalyx.Proofs.Binary64DoubleDouble.Premises
