module

public import Kalyx.Statements.ContextBudgetCore.Representation
import Mathlib.Util.CountHeartbeats

/-!
# Accounting core of the request context: planned proofs, representation and premises

One theorem for each of the statements named below, whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull request proves it, and
`verification/statements.json` registers it as `planned`. Mathlib is imported so that the
gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.ContextBudgetCore.Representation

open Kalyx.Statements.ContextBudgetCore

/-- Proves `ContextAbstractionFaithful`. -/
public theorem contextAbstractionFaithful : ContextAbstractionFaithful := by
  sorry

/-- Proves `PremisesSatisfiable`. -/
public theorem premisesSatisfiable : PremisesSatisfiable := by
  sorry

end Kalyx.Proofs.ContextBudgetCore.Representation
