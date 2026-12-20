module

public import Kalyx.Statements.Value
import Mathlib.Util.CountHeartbeats

/-!
# Value model: planned proofs for kinds, erased polynomials, and binary64

One theorem for each registered statement of `Kalyx.Statements.Value` in this
group, whose type is exactly that statement. Every theorem here is planned
until an independent proof pull request proves it.
-/

namespace Kalyx.Proofs.Value.Kinds

open Kalyx.Statements.Value

/-- Proves `ValueKindRegistry`. -/
public theorem valueKindRegistry : ValueKindRegistry := by
  sorry

/-- Proves `ErasedPolynomialDispatch`. -/
public theorem erasedPolynomialDispatch : ErasedPolynomialDispatch := by
  sorry

/-- Proves `Binary64BitIdentity`. -/
public theorem binary64BitIdentity : Binary64BitIdentity := by
  sorry

end Kalyx.Proofs.Value.Kinds
