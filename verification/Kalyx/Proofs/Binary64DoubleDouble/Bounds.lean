module

public import Kalyx.Statements.Binary64DoubleDouble.Bounds
import Mathlib.Util.CountHeartbeats

/-!
# Double-double numbers, invariant and error bounds: planned proofs

One theorem for each registered statement of
`Kalyx.Statements.Binary64DoubleDouble.Bounds`, whose type is exactly that
statement.

Every theorem here is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64DoubleDouble.Bounds

open Kalyx.Statements.Binary64DoubleDouble

/-- Proves `DoubleDoubleCodeNormalized`. -/
public theorem doubleDoubleCodeNormalized : DoubleDoubleCodeNormalized := by
  sorry

/-- Proves `DoubleDoubleCodeConstruction`. -/
public theorem doubleDoubleCodeConstruction : DoubleDoubleCodeConstruction := by
  sorry

/-- Proves `DoubleDoubleCodeAddBound`. -/
public theorem doubleDoubleCodeAddBound : DoubleDoubleCodeAddBound := by
  sorry

/-- Proves `DoubleDoubleCodeSubBound`. -/
public theorem doubleDoubleCodeSubBound : DoubleDoubleCodeSubBound := by
  sorry

/-- Proves `DoubleDoubleCodeMulBound`. -/
public theorem doubleDoubleCodeMulBound : DoubleDoubleCodeMulBound := by
  sorry

end Kalyx.Proofs.Binary64DoubleDouble.Bounds
