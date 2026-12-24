module

public import Kalyx.Statements.CollectionTreeText.VectorWitnesses
import Mathlib.Util.CountHeartbeats

/-!
# Frozen vectors of the collection tree and text core: planned proof

The theorem of the registered statement of
`Kalyx.Statements.CollectionTreeText.VectorWitnesses`, whose type is exactly that statement.

The theorem is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.CollectionTreeText.VectorWitnesses

open Kalyx.Statements.CollectionTreeText

/-- Proves `CollectionVectorWitnesses`. -/
public theorem collectionVectorWitnesses : CollectionVectorWitnesses := by
  sorry

end Kalyx.Proofs.CollectionTreeText.VectorWitnesses
