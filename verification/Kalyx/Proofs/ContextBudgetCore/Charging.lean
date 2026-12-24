module

public import Kalyx.Statements.ContextBudgetCore.Refinement
import Mathlib.Util.CountHeartbeats

/-!
# Accounting core of the request context: planned proofs, charges

One theorem for each of the statements named below, whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull request proves it, and
`verification/statements.json` registers it as `planned`. Mathlib is imported so that the
gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.ContextBudgetCore.Charging

open Kalyx.Statements.ContextBudgetCore

/-- Proves `PollRefines`. -/
public theorem pollRefines : PollRefines := by
  sorry

/-- Proves `WorkAdmissionRefines`. -/
public theorem workAdmissionRefines : WorkAdmissionRefines := by
  sorry

/-- Proves `ChargeRefines`. -/
public theorem chargeRefines : ChargeRefines := by
  sorry

/-- Proves `ChargeOutputRefines`. -/
public theorem chargeOutputRefines : ChargeOutputRefines := by
  sorry

end Kalyx.Proofs.ContextBudgetCore.Charging
