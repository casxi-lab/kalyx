module

public import Kalyx.Statements.ContextBudgetCore.Refinement
import Mathlib.Util.CountHeartbeats

/-!
# Accounting core of the request context: planned proofs, charge laws and invariant

One theorem for each of the statements named below, whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull request proves it, and
`verification/statements.json` registers it as `planned`. Mathlib is imported so that the
gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.ContextBudgetCore.Laws

open Kalyx.Statements.ContextBudgetCore

/-- Proves `ChargeLawsHold`. -/
public theorem chargeLawsHold : ChargeLawsHold := by
  sorry

/-- Proves `CoreInvariantHolds`. -/
public theorem coreInvariantHolds : CoreInvariantHolds := by
  sorry

end Kalyx.Proofs.ContextBudgetCore.Laws
