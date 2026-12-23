module

public import Kalyx.Statements.ResultStates.Refinement
import Mathlib.Util.CountHeartbeats

/-!
# Errors and result states: planned refinement proofs

One theorem for each registered statement of
`Kalyx.Statements.ResultStates.Refinement`, whose type is exactly that
statement.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Kalyx.Proofs.ResultStates.Refinement

open Kalyx.Statements.ResultStates

/-- Proves `ErrorAbstractionFaithful`. -/
public theorem errorAbstractionFaithful : ErrorAbstractionFaithful := by
  sorry

/-- Proves `SettleRefines`. -/
public theorem settleRefines : SettleRefines := by
  sorry

/-- Proves `EvaluationStopRefines`. -/
public theorem evaluationStopRefines : EvaluationStopRefines := by
  sorry

/-- Proves `HaltFromRefines`. -/
public theorem haltFromRefines : HaltFromRefines := by
  sorry

/-- Proves `CapMessageRefines`. -/
public theorem capMessageRefines : CapMessageRefines := by
  sorry

/-- Proves `FrozenVectorWitnesses`. -/
public theorem frozenVectorWitnesses : FrozenVectorWitnesses := by
  sorry

end Kalyx.Proofs.ResultStates.Refinement
