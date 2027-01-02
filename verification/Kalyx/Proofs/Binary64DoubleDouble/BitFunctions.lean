module

public import Kalyx.Statements.Binary64DoubleDouble.BitFunctions
import Mathlib.Util.CountHeartbeats

/-!
# Double-double numbers, integer code: planned proofs

One theorem for each registered statement of
`Kalyx.Statements.Binary64DoubleDouble.BitFunctions`, whose type is exactly that
statement.

Every theorem here is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64DoubleDouble.BitFunctions

open Kalyx.Statements.Binary64DoubleDouble

/-- Proves `IsFiniteRefines`. -/
public theorem isFiniteRefines : IsFiniteRefines := by
  sorry

/-- Proves `IsZeroRefines`. -/
public theorem isZeroRefines : IsZeroRefines := by
  sorry

/-- Proves `NegateRefines`. -/
public theorem negateRefines : NegateRefines := by
  sorry

end Kalyx.Proofs.Binary64DoubleDouble.BitFunctions
