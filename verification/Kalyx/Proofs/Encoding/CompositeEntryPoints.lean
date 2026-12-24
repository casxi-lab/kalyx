module

public import Kalyx.Statements.Encoding.CompositeEntryPoints
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: stored composite values and entry points, planned proofs

The theorems of the registered statements of
`Kalyx.Statements.Encoding.CompositeEntryPoints`, whose types are exactly those statements.

The theorems are planned: their proofs are `sorry` until a proof pull request
proves them, and `verification/statements.json` registers them as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Encoding.CompositeEntryPoints

open Kalyx.Statements.Encoding

/-- Proves `StoredCompositeValues`. -/
public theorem storedCompositeValues : StoredCompositeValues := by
  sorry

/-- Proves `CompositeContextEntryPoints`. -/
public theorem compositeContextEntryPoints : CompositeContextEntryPoints := by
  sorry

end Kalyx.Proofs.Encoding.CompositeEntryPoints
