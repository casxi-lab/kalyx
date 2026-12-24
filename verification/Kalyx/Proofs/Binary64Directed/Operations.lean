module

public import Kalyx.Statements.Binary64Directed.Operations
import Mathlib.Util.CountHeartbeats

/-!
# The directed helpers: planned proofs

One theorem for each registered statement of
`Kalyx.Statements.Binary64Directed.Operations`, whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64Directed.Operations

open Kalyx.Statements.Binary64Directed

/-- Proves `OverflowRefines`. -/
public theorem overflowRefines : OverflowRefines := by
  sorry

/-- Proves `ResidualsRefines`. -/
public theorem residualsRefines : ResidualsRefines := by
  sorry

/-- Proves `AddRefines`. -/
public theorem addRefines : AddRefines := by
  sorry

/-- Proves `SubRefines`. -/
public theorem subRefines : SubRefines := by
  sorry

/-- Proves `MulRefines`. -/
public theorem mulRefines : MulRefines := by
  sorry

/-- Proves `DivRefines`. -/
public theorem divRefines : DivRefines := by
  sorry

/-- Proves `SqrtRefines`. -/
public theorem sqrtRefines : SqrtRefines := by
  sorry

end Kalyx.Proofs.Binary64Directed.Operations
