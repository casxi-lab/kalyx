module

public import Kalyx.Statements.Binary64.NormalizeRefinement
import Mathlib.Util.CountHeartbeats

/-!
# Positive finite normalization: planned refinement proofs

One theorem for each registered statement of
`Kalyx.Statements.Binary64.NormalizeRefinement`, whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64.NormalizeRefinement

open Kalyx.Statements.Binary64

/-- Proves `NormalizePositiveRefines`. -/
public theorem normalizePositiveRefines : NormalizePositiveRefines := by
  sorry

/-- Proves `NormalizationVectorWitnesses`. -/
public theorem normalizationVectorWitnesses : NormalizationVectorWitnesses := by
  sorry

end Kalyx.Proofs.Binary64.NormalizeRefinement
