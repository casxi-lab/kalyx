module

public import Kalyx.Statements.Encoding.Collections
import Kalyx.Proofs.Encoding.KeyOrder
import Kalyx.Proofs.Encoding.CompositeRoundTrip
import Kalyx.Proofs.Encoding.Truncation
import Kalyx.Proofs.Encoding.MapKeys
import Kalyx.Proofs.Encoding.CompositeMonotonicity
import Kalyx.Proofs.Encoding.CompositePartOne
import Kalyx.Proofs.Encoding.CompositeCosts
import Kalyx.Proofs.Encoding.Stepping
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: composite values, planned proofs

One theorem for each registered statement of `Kalyx.Statements.Encoding.Collections`, to be
put together from the modules that prove it.

The theorems are planned: their proofs are `sorry` until a proof pull request proves them,
and `verification/statements.json` registers them as `planned`.
-/

namespace Kalyx.Proofs.Encoding.Collections

open Kalyx.Statements.Encoding
open Kalyx.Proofs.Encoding.KeyOrder
open Kalyx.Proofs.Encoding.CompositeRoundTrip
open Kalyx.Proofs.Encoding.MapKeys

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
