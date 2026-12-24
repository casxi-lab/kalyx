module

public import Kalyx.Statements.ContextBudgetCore.Refinement
import Mathlib.Util.CountHeartbeats

/-!
# Accounting core of the request context: planned proofs, checks and reservations

One theorem for each of the statements named below, whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull request proves it, and
`verification/statements.json` registers it as `planned`. Mathlib is imported so that the
gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.ContextBudgetCore.Admission

open Kalyx.Statements.ContextBudgetCore

/-- Proves `StorageAdmissionRefines`. -/
public theorem storageAdmissionRefines : StorageAdmissionRefines := by
  sorry

/-- Proves `ChecksRefine`. -/
public theorem checksRefine : ChecksRefine := by
  sorry

/-- Proves `CheckParameterRefines`. -/
public theorem checkParameterRefines : CheckParameterRefines := by
  sorry

/-- Proves `ReservationsRefine`. -/
public theorem reservationsRefine : ReservationsRefine := by
  sorry

end Kalyx.Proofs.ContextBudgetCore.Admission
