module

public import Kalyx.Statements.SeriesSummer.Vectors
import Mathlib.Util.CountHeartbeats

/-!
# The vectors of the summation loop: planned proof

The theorem of the registered statement of
`Kalyx.Statements.SeriesSummer.Vectors`, whose type is exactly that statement.

The theorem is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.SeriesSummer.Vectors

open Kalyx.Statements.SeriesSummer

/-- Proves `SummerVectorWitnesses`. -/
public theorem summerVectorWitnesses : SummerVectorWitnesses := by
  sorry

end Kalyx.Proofs.SeriesSummer.Vectors
