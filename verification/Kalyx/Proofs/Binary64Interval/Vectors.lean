module

public import Kalyx.Statements.Binary64Interval.Vectors
import Mathlib.Util.CountHeartbeats

/-!
# Extracted intervals, test vectors: planned proofs

The theorem for the registered statement of
`Kalyx.Statements.Binary64Interval.Vectors`, whose type is exactly that statement.

The theorem is planned: its proof is `sorry` until a proof pull request proves it,
and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of the theorem.
-/

namespace Kalyx.Proofs.Binary64Interval.Vectors

open Kalyx.Statements.Binary64Interval

/-- Proves `IntervalVectorWitnesses`. -/
public theorem intervalVectorWitnesses : IntervalVectorWitnesses := by
  sorry

end Kalyx.Proofs.Binary64Interval.Vectors
