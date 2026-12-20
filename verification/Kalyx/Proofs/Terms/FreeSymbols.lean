module

public import Kalyx.Statements.Terms
import Mathlib.Util.CountHeartbeats

/-!
# Terms: planned proofs for free-symbol scoping and fixed logical bytes

One theorem for each newly registered statement of `Kalyx.Statements.Terms`
covering free-symbol scoping, `eval` closed-vs-open behavior, and fixed logical
bytes of named constants and calls, whose type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until an independent proof
pull request proves it, and `verification/statements.json` registers it as
`planned`.
-/

namespace Kalyx.Proofs.Terms

open Kalyx.Statements.Terms

/-- Proves `FreeSymbolsRespectBindings`. -/
public theorem freeSymbolsRespectBindings : FreeSymbolsRespectBindings := by
  sorry

/-- Proves `EvalRespectsFreeScope`. -/
public theorem evalRespectsFreeScope : EvalRespectsFreeScope := by
  sorry

/-- Proves `LogicalBytesOfConstantsAndCalls`. -/
public theorem logicalBytesOfConstantsAndCalls : LogicalBytesOfConstantsAndCalls := by
  sorry

end Kalyx.Proofs.Terms
