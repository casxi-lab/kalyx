module

public import Kalyx.Statements.Binary64.Eft
public import Kalyx.Statements.Binary64.Witnesses
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalar Part 1: planned proofs for positive normalization and bit witnesses

One theorem for each registered statement covering positive finite
normalization (`normalizePositive`) and the concrete bit-decoding, comparison,
and normalization witnesses. Every theorem here is planned until an independent
proof pull request proves it.
-/

namespace Kalyx.Proofs.Binary64.Normalize

open Kalyx.Statements.Binary64

/-- Proves `PositiveNormalization`. -/
public theorem positiveNormalization : PositiveNormalization := by
  sorry

/-- Proves `BitComparisonAndNormalizeWitnesses`. -/
public theorem bitComparisonAndNormalizeWitnesses : BitComparisonAndNormalizeWitnesses := by
  sorry

end Kalyx.Proofs.Binary64.Normalize
