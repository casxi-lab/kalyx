module

public import Kalyx.Statements.SeriesSummer.Refinement
import Mathlib.Util.CountHeartbeats

/-!
# The summation loop: planned proofs

The theorems of the four registered statements of
`Kalyx.Statements.SeriesSummer.Refinement`, whose types are exactly those statements.

The theorems are planned: each proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.SeriesSummer.Refinement

open Kalyx.Statements.SeriesSummer

/-- Proves `SummerLoopRefines`. -/
public theorem summerLoopRefines : SummerLoopRefines := by
  sorry

/-- Proves `SummerHaltsPassThrough`. -/
public theorem summerHaltsPassThrough : SummerHaltsPassThrough := by
  sorry

/-- Proves `SummerRollbackRefines`. -/
public theorem summerRollbackRefines : SummerRollbackRefines := by
  sorry

/-- Proves `SummerBoundVerbatim`. -/
public theorem summerBoundVerbatim : SummerBoundVerbatim := by
  sorry

end Kalyx.Proofs.SeriesSummer.Refinement
