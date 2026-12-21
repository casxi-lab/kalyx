module

public import Kalyx.Statements.Encoding.Primitives
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding Part 1: planned proofs for carrier primitives

One theorem for each registered statement of
`Kalyx.Statements.Encoding.Primitives`. Every theorem here is planned until
an independent proof pull request proves it.
-/

namespace Kalyx.Proofs.Encoding.Primitives

open Kalyx.Statements.Encoding

/-- Proves `Base255VarintCodec`. -/
public theorem base255VarintCodec : Base255VarintCodec := by
  sorry

/-- Proves `SignedIntAndFractionCodec`. -/
public theorem signedIntAndFractionCodec : SignedIntAndFractionCodec := by
  sorry

/-- Proves `Binary64U64AndIdentifierCodec`. -/
public theorem binary64U64AndIdentifierCodec : Binary64U64AndIdentifierCodec := by
  sorry

end Kalyx.Proofs.Encoding.Primitives
