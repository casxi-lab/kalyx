module

public import Kalyx.Statements.Encoding.Iterators
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: planned proofs for iterators

One theorem for each registered statement of
`Kalyx.Statements.Encoding.Iterators`. Every theorem here is planned until an
independent proof pull request proves it.
-/

namespace Kalyx.Proofs.Encoding.Iterators

open Kalyx.Statements.Encoding

/-- Proves `IteratorCanonicalStages`. -/
public theorem iteratorCanonicalStages : IteratorCanonicalStages := by
  sorry

/-- Proves `IteratorResumption`. -/
public theorem iteratorResumption : IteratorResumption := by
  sorry

end Kalyx.Proofs.Encoding.Iterators
