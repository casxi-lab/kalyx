module

public import Kalyx.Statements.Encoding.Witnesses
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding Part 1: planned proofs for concrete witnesses

One theorem for each registered statement of
`Kalyx.Statements.Encoding.Witnesses`. Every theorem here is planned until an
independent proof pull request proves it.
-/

namespace Kalyx.Proofs.Encoding.Witnesses

open Kalyx.Statements.Encoding

/-- Proves `CoreCodecAndErasedPolyCostWitnesses`. -/
public theorem coreCodecAndErasedPolyCostWitnesses : CoreCodecAndErasedPolyCostWitnesses := by
  sorry

/-- Proves `RejectionStoredAndLimitEdgeWitnesses`. -/
public theorem rejectionStoredAndLimitEdgeWitnesses : RejectionStoredAndLimitEdgeWitnesses := by
  sorry

end Kalyx.Proofs.Encoding.Witnesses
