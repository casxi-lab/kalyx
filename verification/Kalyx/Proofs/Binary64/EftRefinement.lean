module

public import Kalyx.Statements.Binary64.EftRefinement
import Mathlib.Util.CountHeartbeats

/-!
# Error-free transformations: planned refinement proofs

One theorem for each registered statement of
`Kalyx.Statements.Binary64.EftRefinement`, whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64.EftRefinement

open Kalyx.Statements.Binary64

/-- Proves `PremisesSatisfiable`. -/
public theorem premisesSatisfiable : PremisesSatisfiable := by
  sorry

/-- Proves `TwoSumRefines`. -/
public theorem twoSumRefines : TwoSumRefines := by
  sorry

/-- Proves `TwoProductRefines`. -/
public theorem twoProductRefines : TwoProductRefines := by
  sorry

/-- Proves `TwoSumExactHolds`. -/
public theorem twoSumExactHolds : TwoSumExactHolds := by
  sorry

/-- Proves `TwoProductExactHolds`. -/
public theorem twoProductExactHolds : TwoProductExactHolds := by
  sorry

end Kalyx.Proofs.Binary64.EftRefinement
