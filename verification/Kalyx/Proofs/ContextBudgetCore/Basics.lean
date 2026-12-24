module

public import Kalyx.Statements.ContextBudgetCore.Refinement
import Mathlib.Util.CountHeartbeats

/-!
# Accounting core of the request context: planned proofs, the steps below a charge

One theorem for each of the statements named below, whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull request proves it, and
`verification/statements.json` registers it as `planned`. Mathlib is imported so that the
gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.ContextBudgetCore.Basics

open Kalyx.Statements.ContextBudgetCore

/-- Proves `ReadingsRefine`. -/
public theorem readingsRefine : ReadingsRefine := by
  sorry

/-- Proves `ErrorConstructorsRefine`. -/
public theorem errorConstructorsRefine : ErrorConstructorsRefine := by
  sorry

/-- Proves `StorageArithmeticRefines`. -/
public theorem storageArithmeticRefines : StorageArithmeticRefines := by
  sorry

/-- Proves `AccessorsRefine`. -/
public theorem accessorsRefine : AccessorsRefine := by
  sorry

/-- Proves `OverrunBoundRefines`. -/
public theorem overrunBoundRefines : OverrunBoundRefines := by
  sorry

/-- Proves `DeadlineRefines`. -/
public theorem deadlineRefines : DeadlineRefines := by
  sorry

end Kalyx.Proofs.ContextBudgetCore.Basics
