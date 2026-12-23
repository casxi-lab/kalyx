module

public import Kalyx.Statements.Encoding.Witnesses
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding Part 1: proofs for concrete witnesses

Proves `CoreCodecAndErasedPolyCostWitnesses` and
`RejectionStoredAndLimitEdgeWitnesses` of `Kalyx.Statements.Encoding.Witnesses`.
Every witness is a closed equation between computable terms, so both sides reduce
to the same value; `Kalyx.Proofs.Encoding.Codec` proves the general laws that the
witnesses instantiate.
-/

namespace Kalyx.Proofs.Encoding.Witnesses

open Kalyx.Statements.Encoding

/-- Proves `CoreCodecAndErasedPolyCostWitnesses`. -/
public theorem coreCodecAndErasedPolyCostWitnesses : CoreCodecAndErasedPolyCostWitnesses := by
  unfold CoreCodecAndErasedPolyCostWitnesses
  repeat' apply And.intro
  all_goals rfl

/-- Proves `RejectionStoredAndLimitEdgeWitnesses`. -/
public theorem rejectionStoredAndLimitEdgeWitnesses : RejectionStoredAndLimitEdgeWitnesses := by
  unfold RejectionStoredAndLimitEdgeWitnesses
  repeat' apply And.intro
  all_goals rfl

end Kalyx.Proofs.Encoding.Witnesses
