module

public import Kalyx.Statements.Binary64DoubleDouble.Operations
import Mathlib.Util.CountHeartbeats

/-!
# Double-double numbers, sums, differences and products: planned proofs

One theorem for each registered statement of
`Kalyx.Statements.Binary64DoubleDouble.Operations`, whose type is exactly that
statement.

Every theorem here is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64DoubleDouble.Operations

open Kalyx.Statements.Binary64DoubleDouble

/-- Proves `AddRefines`. -/
public theorem addRefines : AddRefines := by
  sorry

/-- Proves `SubtractRefines`. -/
public theorem subtractRefines : SubtractRefines := by
  sorry

/-- Proves `MultiplyRefines`. -/
public theorem multiplyRefines : MultiplyRefines := by
  sorry

end Kalyx.Proofs.Binary64DoubleDouble.Operations
