module

public import Kalyx.Statements.Binary64Interval.BitFunctions
import Mathlib.Util.CountHeartbeats

/-!
# Extracted intervals, integer code: planned proofs

One theorem for each registered statement of
`Kalyx.Statements.Binary64Interval.BitFunctions`, whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until a proof pull request
proves it, and `verification/statements.json` registers it as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64Interval.BitFunctions

open Kalyx.Statements.Binary64Interval

/-- Proves `SignBitRefines`. -/
public theorem signBitRefines : SignBitRefines := by
  sorry

/-- Proves `IsNanRefines`. -/
public theorem isNanRefines : IsNanRefines := by
  sorry

/-- Proves `IsInfiniteRefines`. -/
public theorem isInfiniteRefines : IsInfiniteRefines := by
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

/-- Proves `EqualRefines`. -/
public theorem equalRefines : EqualRefines := by
  sorry

end Kalyx.Proofs.Binary64Interval.BitFunctions
