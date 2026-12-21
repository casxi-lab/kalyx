module

public import Kalyx.Statements.Encoding.Tags
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding Part 1: planned proofs for tags, enums, binary64, and algebraic identity

One theorem for each registered statement of
`Kalyx.Statements.Encoding.Tags`. Every theorem here is planned until an
independent proof pull request proves it.
-/

namespace Kalyx.Proofs.Encoding.Tags

open Kalyx.Statements.Encoding

/-- Proves `DisjointTagSpaceAndThreePartPartition`. -/
public theorem disjointTagSpaceAndThreePartPartition : DisjointTagSpaceAndThreePartPartition := by
  sorry

/-- Proves `SharedEnumSixteenCodeTables`. -/
public theorem sharedEnumSixteenCodeTables : SharedEnumSixteenCodeTables := by
  sorry

/-- Proves `Binary64AndAlgebraicCanonicalIdentity`. -/
public theorem binary64AndAlgebraicCanonicalIdentity : Binary64AndAlgebraicCanonicalIdentity := by
  sorry

end Kalyx.Proofs.Encoding.Tags
