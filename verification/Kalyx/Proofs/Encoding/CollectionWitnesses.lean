module

public import Kalyx.Statements.Encoding.CollectionWitnesses
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: planned proof of the collection and iterator witnesses

The theorem for the registered statement of
`Kalyx.Statements.Encoding.CollectionWitnesses`. It is planned until an
independent proof pull request proves it.
-/

namespace Kalyx.Proofs.Encoding.CollectionWitnesses

open Kalyx.Statements.Encoding

/-- Proves `CompositeWitnesses`. -/
public theorem compositeWitnesses : CompositeWitnesses := by
  sorry

end Kalyx.Proofs.Encoding.CollectionWitnesses
