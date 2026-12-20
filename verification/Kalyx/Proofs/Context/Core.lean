module

public import Kalyx.Statements.Context.Core
import Mathlib.Util.CountHeartbeats

/-!
# Request context accounting core: planned proofs

One theorem for each registered statement of `Kalyx.Statements.Context.Core`,
whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until an independent proof
pull request proves it, and `verification/statements.json` registers it as
`planned`. Mathlib is imported so that the gate counts the heartbeats of each
theorem.
-/

namespace Kalyx.Proofs.Context.Core

open Kalyx.Statements.Context

/-- Proves `WorkChargeAccounting`. -/
public theorem workChargeAccounting : WorkChargeAccounting := by
  sorry

/-- Proves `FailurePriority`. -/
public theorem failurePriority : FailurePriority := by
  sorry

/-- Proves `ClockScheduleAndOverrun`. -/
public theorem clockScheduleAndOverrun : ClockScheduleAndOverrun := by
  sorry

/-- Proves `OutputAccounting`. -/
public theorem outputAccounting : OutputAccounting := by
  sorry

/-- Proves `LimitsAndChecks`. -/
public theorem limitsAndChecks : LimitsAndChecks := by
  sorry

/-- Proves `ReservationsAndRetained`. -/
public theorem reservationsAndRetained : ReservationsAndRetained := by
  sorry

/-- Proves `CoreInvariantsPreserved`. -/
public theorem coreInvariantsPreserved : CoreInvariantsPreserved := by
  sorry

/-- Proves `ChargeLawsAccounting`. -/
public theorem chargeLawsAccounting : ChargeLawsAccounting := by
  sorry

/-- Proves `ChargeLawsExhaustedWithoutDeadline`. -/
public theorem chargeLawsExhaustedWithoutDeadline : ChargeLawsExhaustedWithoutDeadline := by
  sorry

/-- Proves `ChargeLawsBudgetMonotonicity`. -/
public theorem chargeLawsBudgetMonotonicity : ChargeLawsBudgetMonotonicity := by
  sorry

/-- Proves `ChargeLawsSequence`. -/
public theorem chargeLawsSequence : ChargeLawsSequence := by
  sorry

end Kalyx.Proofs.Context.Core
