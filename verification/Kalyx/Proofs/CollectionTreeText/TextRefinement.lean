module

public import Kalyx.Statements.CollectionTreeText.TextRefinement
import Mathlib.Util.CountHeartbeats

/-!
# Collection text scans: planned proofs

One theorem for each registered statement of
`Kalyx.Statements.CollectionTreeText.TextRefinement`, whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.CollectionTreeText.TextRefinement

open Kalyx.Statements.CollectionTreeText

/-- Proves `StartsCharacterRefines`. -/
public theorem startsCharacterRefines : StartsCharacterRefines := by
  sorry

/-- Proves `CharCountRefines`. -/
public theorem charCountRefines : CharCountRefines := by
  sorry

/-- Proves `CharOffsetRefines`. -/
public theorem charOffsetRefines : CharOffsetRefines := by
  sorry

end Kalyx.Proofs.CollectionTreeText.TextRefinement
