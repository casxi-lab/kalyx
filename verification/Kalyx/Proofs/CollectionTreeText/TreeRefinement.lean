module

public import Kalyx.Statements.CollectionTreeText.TreeRefinement
import Mathlib.Util.CountHeartbeats

/-!
# Collection tree: planned proofs

One theorem for each registered statement of
`Kalyx.Statements.CollectionTreeText.TreeRefinement`, whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.CollectionTreeText.TreeRefinement

open Kalyx.Statements.CollectionTreeText

/-- Proves `SmallerRefines`. -/
public theorem smallerRefines : SmallerRefines := by
  sorry

/-- Proves `SliceBoundsRefines`. -/
public theorem sliceBoundsRefines : SliceBoundsRefines := by
  sorry

/-- Proves `FinishRefines`. -/
public theorem finishRefines : FinishRefines := by
  sorry

/-- Proves `CompareKeysRefines`. -/
public theorem compareKeysRefines : CompareKeysRefines := by
  sorry

/-- Proves `SameKeysRefines`. -/
public theorem sameKeysRefines : SameKeysRefines := by
  sorry

/-- Proves `CopyItemsRefines`. -/
public theorem copyItemsRefines : CopyItemsRefines := by
  sorry

/-- Proves `EqualWalkRefines`. -/
public theorem equalWalkRefines : EqualWalkRefines := by
  sorry

/-- Proves `EqualItemsRefines`. -/
public theorem equalItemsRefines : EqualItemsRefines := by
  sorry

end Kalyx.Proofs.CollectionTreeText.TreeRefinement
