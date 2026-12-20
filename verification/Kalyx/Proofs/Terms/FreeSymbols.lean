module

public import Kalyx.Statements.Terms
import Mathlib.Util.CountHeartbeats

/-!
# Terms: planned proofs for restated and new statements

One theorem for each planned statement of `Kalyx.Statements.Terms`
(`MergingAddsCoefficientsAndExponents`, `FreeSymbolsRespectBindings`,
`EvalRespectsFreeScope`, and `LogicalBytesOfConstantsAndCalls`), whose type is
exactly that statement.

Every theorem here is planned: its proof is `sorry` until an independent proof
pull request proves it, and `verification/statements.json` registers it as
`planned`.
-/

namespace Kalyx.Proofs.Terms

open Kalyx.Statements.Terms

/-- Proves `MergingAddsCoefficientsAndExponents`. -/
public theorem mergingAddsCoefficientsAndExponents : MergingAddsCoefficientsAndExponents := by
  sorry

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
