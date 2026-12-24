module

public import Kalyx.Statements.Encoding.Programs
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: programs, user functions and streams, planned proofs

The theorems of the registered statements of
`Kalyx.Statements.Encoding.Programs`, whose types are exactly those statements.

The theorems are planned: their proofs are `sorry` until a proof pull request
proves them, and `verification/statements.json` registers them as `planned`.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Encoding.Programs

open Kalyx.Statements.Encoding

/-- Proves `ProgramShapeTable`. -/
public theorem programShapeTable : ProgramShapeTable := by
  sorry

/-- Proves `ProgramSyntaxCodec`. -/
public theorem programSyntaxCodec : ProgramSyntaxCodec := by
  sorry

/-- Proves `UserFunctionEncoding`. -/
public theorem userFunctionEncoding : UserFunctionEncoding := by
  sorry

/-- Proves `RandomStreamEncoding`. -/
public theorem randomStreamEncoding : RandomStreamEncoding := by
  sorry

/-- Proves `HigherOrderStages`. -/
public theorem higherOrderStages : HigherOrderStages := by
  sorry

end Kalyx.Proofs.Encoding.Programs
