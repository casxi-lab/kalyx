module

public import Kalyx.Statements.Binary64Interval.Premises
import Mathlib.Util.CountHeartbeats

/-!
# Extracted intervals, their premises: planned proofs

The theorem for the registered statement of
`Kalyx.Statements.Binary64Interval.Premises`, whose type is exactly that statement.

The theorem is planned: its proof is `sorry` until a proof pull request proves it,
and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of the theorem.
-/

namespace Kalyx.Proofs.Binary64Interval.Premises

open Kalyx.Statements.Binary64Interval

/-- Proves `IntervalPremisesSatisfiable`. -/
public theorem intervalPremisesSatisfiable : IntervalPremisesSatisfiable := by
  sorry

end Kalyx.Proofs.Binary64Interval.Premises
