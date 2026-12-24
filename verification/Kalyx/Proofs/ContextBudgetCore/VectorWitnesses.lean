module

public import Kalyx.Statements.ContextBudgetCore.VectorWitnesses
import Mathlib.Util.CountHeartbeats

/-!
# Accounting core of the request context: planned proofs, frozen vectors

The theorem of `ContextVectorWitnesses`, whose type is exactly that statement.

It is planned: its proof is `sorry` until a proof pull request proves it, and
`verification/statements.json` registers it as `planned`. Mathlib is imported so that the
gate counts the heartbeats of the theorem.
-/

namespace Kalyx.Proofs.ContextBudgetCore.VectorWitnesses

open Kalyx.Statements.ContextBudgetCore

/-- Proves `ContextVectorWitnesses`. -/
public theorem contextVectorWitnesses : ContextVectorWitnesses := by
  sorry

end Kalyx.Proofs.ContextBudgetCore.VectorWitnesses
