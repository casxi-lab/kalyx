module

public import Kalyx.Statements.Binary64.IntervalWitnesses
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalars: planned proofs for concrete neighbours, directed roundings and intervals

The theorem for the registered statement about the values and counterexamples of
`Kalyx.Statements.Binary64.IntervalWitnesses`. It is planned until an
independent proof pull request proves it.
-/

namespace Kalyx.Proofs.Binary64.IntervalWitnesses

open Kalyx.Statements.Binary64

/-- Proves `IntervalWitnesses`. -/
public theorem intervalWitnesses : IntervalWitnesses := by
  sorry

end Kalyx.Proofs.Binary64.IntervalWitnesses
