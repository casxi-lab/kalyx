module

public import Kalyx.Statements.Binary64DoubleDouble.Construction
import Mathlib.Util.CountHeartbeats

/-!
# Double-double numbers, constructors, parts and negation: planned proofs

One theorem for each registered statement of
`Kalyx.Statements.Binary64DoubleDouble.Construction`, whose type is exactly that
statement.

Every theorem here is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64DoubleDouble.Construction

open Kalyx.Statements.Binary64DoubleDouble

/-- Proves `FiniteRefines`. -/
public theorem finiteRefines : FiniteRefines := by
  sorry

/-- Proves `NormalizeRefines`. -/
public theorem normalizeRefines : NormalizeRefines := by
  sorry

/-- Proves `NonfiniteInputRefines`. -/
public theorem nonfiniteInputRefines : NonfiniteInputRefines := by
  sorry

/-- Proves `FromBinary64Refines`. -/
public theorem fromBinary64Refines : FromBinary64Refines := by
  sorry

/-- Proves `FromPartsRefines`. -/
public theorem fromPartsRefines : FromPartsRefines := by
  sorry

/-- Proves `HighRefines`. -/
public theorem highRefines : HighRefines := by
  sorry

/-- Proves `LowRefines`. -/
public theorem lowRefines : LowRefines := by
  sorry

/-- Proves `DoubleDoubleNegateRefines`. -/
public theorem doubleDoubleNegateRefines : DoubleDoubleNegateRefines := by
  sorry

end Kalyx.Proofs.Binary64DoubleDouble.Construction
