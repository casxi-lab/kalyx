module

public import Kalyx.Statements.Binary64.DoubleDoubleWitnesses
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalars: planned proofs for concrete double-double numbers

The theorem for the registered statement about the values and counterexamples of
`Kalyx.Statements.Binary64.DoubleDoubleWitnesses`. It is planned until an
independent proof pull request proves it.
-/

namespace Kalyx.Proofs.Binary64.DoubleDoubleWitnesses

open Kalyx.Statements.Binary64

/-- Proves `DoubleDoubleWitnesses`. -/
public theorem doubleDoubleWitnesses : DoubleDoubleWitnesses := by
  sorry

end Kalyx.Proofs.Binary64.DoubleDoubleWitnesses
