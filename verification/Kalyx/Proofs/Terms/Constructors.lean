module

public import Kalyx.Statements.Terms.Constructors

/-!
# Terms: planned proofs of the properties of the constructors

One theorem for each statement of `Kalyx.Statements.Terms.Constructors`, whose
type is exactly that statement.

Every theorem here is planned: its proof is `sorry` until an independent proof
pull request proves it, and `verification/statements.json` registers it as
`planned`.
-/

namespace Kalyx.Proofs.Terms.OpenPoles

open Kalyx.Statements.Terms.OpenPoles

/-- Proves `CanonicalFormsAreClosedAndIdempotent`. -/
public theorem canonicalFormsAreClosedAndIdempotent : CanonicalFormsAreClosedAndIdempotent := by
  sorry

/-- Proves `MergingAddsCoefficientsAndExponents`. -/
public theorem mergingAddsCoefficientsAndExponents : MergingAddsCoefficientsAndExponents := by
  sorry

/-- Proves `ConstructorsKeepNegativeBases`. -/
public theorem constructorsKeepNegativeBases : ConstructorsKeepNegativeBases := by
  sorry

/-- Proves `ConstructorsKeepMeanings`. -/
public theorem constructorsKeepMeanings : ConstructorsKeepMeanings := by
  sorry

end Kalyx.Proofs.Terms.OpenPoles
