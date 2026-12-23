module

public import Kalyx.Statements.Binary64.EftVectors
import Mathlib.Util.CountHeartbeats

/-!
# Concrete results of the extracted scalar code: planned proof

The theorem of the registered statement of
`Kalyx.Statements.Binary64.EftVectors`, whose type is exactly that statement.

The theorem is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64.EftVectors

open Kalyx.Statements.Binary64

/-- Proves `EftVectorWitnesses`. -/
public theorem eftVectorWitnesses : EftVectorWitnesses := by
  sorry

end Kalyx.Proofs.Binary64.EftVectors
