module

public import Kalyx.Statements.Binary64Directed.BitFunctions
import Mathlib.Util.CountHeartbeats

/-!
# Integer code of directed rounding: planned proofs

One theorem for each registered statement of
`Kalyx.Statements.Binary64Directed.BitFunctions`, whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64Directed.BitFunctions

open Kalyx.Statements.Binary64Directed

/-- Proves `SignBitRefines`. -/
public theorem signBitRefines : SignBitRefines := by
  sorry

/-- Proves `IsNanRefines`. -/
public theorem isNanRefines : IsNanRefines := by
  sorry

/-- Proves `IsInfiniteRefines`. -/
public theorem isInfiniteRefines : IsInfiniteRefines := by
  sorry

/-- Proves `IsFiniteRefines`. -/
public theorem isFiniteRefines : IsFiniteRefines := by
  sorry

/-- Proves `IsZeroRefines`. -/
public theorem isZeroRefines : IsZeroRefines := by
  sorry

/-- Proves `NegateRefines`. -/
public theorem negateRefines : NegateRefines := by
  sorry

/-- Proves `LessRefines`. -/
public theorem lessRefines : LessRefines := by
  sorry

/-- Proves `NextUpRefines`. -/
public theorem nextUpRefines : NextUpRefines := by
  sorry

/-- Proves `NextDownRefines`. -/
public theorem nextDownRefines : NextDownRefines := by
  sorry

end Kalyx.Proofs.Binary64Directed.BitFunctions
