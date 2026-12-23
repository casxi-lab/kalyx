module

public import Kalyx.Statements.Encoding.Collections
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: planned proofs for collection values

One theorem for each registered statement of
`Kalyx.Statements.Encoding.Collections`. Every theorem here is planned until an
independent proof pull request proves it.
-/

namespace Kalyx.Proofs.Encoding.Collections

open Kalyx.Statements.Encoding

/-- Proves `CompositeCanonicalization`. -/
public theorem compositeCanonicalization : CompositeCanonicalization := by
  sorry

/-- Proves `CompositeRoundTripAndSoundness`. -/
public theorem compositeRoundTripAndSoundness : CompositeRoundTripAndSoundness := by
  sorry

/-- Proves `CompositeInjectivityAndDigests`. -/
public theorem compositeInjectivityAndDigests : CompositeInjectivityAndDigests := by
  sorry

/-- Proves `CompositeStrictRejection`. -/
public theorem compositeStrictRejection : CompositeStrictRejection := by
  sorry

/-- Proves `MapKeyTagAndCanonicalOrder`. -/
public theorem mapKeyTagAndCanonicalOrder : MapKeyTagAndCanonicalOrder := by
  sorry

/-- Proves `CompositeLimitMonotonicity`. -/
public theorem compositeLimitMonotonicity : CompositeLimitMonotonicity := by
  sorry

/-- Proves `CompositeDepthBoundary`. -/
public theorem compositeDepthBoundary : CompositeDepthBoundary := by
  sorry

/-- Proves `CompositeExtendsPartOne`. -/
public theorem compositeExtendsPartOne : CompositeExtendsPartOne := by
  sorry

/-- Proves `CompositeCostAgreement`. -/
public theorem compositeCostAgreement : CompositeCostAgreement := by
  sorry

end Kalyx.Proofs.Encoding.Collections
