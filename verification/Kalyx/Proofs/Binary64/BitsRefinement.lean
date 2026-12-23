module

public import Kalyx.Statements.Binary64.BitsRefinement
import Mathlib.Util.CountHeartbeats

/-!
# Integer code on patterns: planned refinement proofs

One theorem for each registered statement of
`Kalyx.Statements.Binary64.BitsRefinement`, whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64.BitsRefinement

open Kalyx.Statements.Binary64

/-- Proves `BitOperationsRefine`. -/
public theorem bitOperationsRefine : BitOperationsRefine := by
  sorry

/-- Proves `ComparisonsRefine`. -/
public theorem comparisonsRefine : ComparisonsRefine := by
  sorry

/-- Proves `NeighboursRefine`. -/
public theorem neighboursRefine : NeighboursRefine := by
  sorry

end Kalyx.Proofs.Binary64.BitsRefinement
