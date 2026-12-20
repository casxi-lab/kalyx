module

public import Kalyx.Statements.Value
import Mathlib.Util.CountHeartbeats

/-!
# Value model: planned proofs for collection tree and text core

One theorem for each registered statement of `Kalyx.Statements.Value` in this
group, whose type is exactly that statement. Every theorem here is planned
until an independent proof pull request proves it.
-/

namespace Kalyx.Proofs.Value.TreeText

open Kalyx.Statements.Value

/-- Proves `TextScanAndSliceBounds`. -/
public theorem textScanAndSliceBounds : TextScanAndSliceBounds := by
  sorry

/-- Proves `TreeTraversalAndKeyCompare`. -/
public theorem treeTraversalAndKeyCompare : TreeTraversalAndKeyCompare := by
  sorry

end Kalyx.Proofs.Value.TreeText
