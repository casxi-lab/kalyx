module

public import Kalyx.Statements.Binary64.Format
public import Kalyx.Statements.Binary64.Witnesses
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalar Part 1: planned proofs for datum rounding, operations and witnesses

One theorem for each registered statement covering `Fp`/`round`, single-rounding
primitive operations, IEEE 754 special-value rules, and the concrete Part 1
rounding and operation witnesses. Every theorem here is planned until an
independent proof pull request proves it.
-/

namespace Kalyx.Proofs.Binary64.Operations

open Kalyx.Statements.Binary64

/-- Proves `DatumAndRounding`. -/
public theorem datumAndRounding : DatumAndRounding := by
  sorry

/-- Proves `SingleRoundingOperations`. -/
public theorem singleRoundingOperations : SingleRoundingOperations := by
  sorry

/-- Proves `SpecialValueRules`. -/
public theorem specialValueRules : SpecialValueRules := by
  sorry

/-- Proves `RoundingAndOperationWitnesses`. -/
public theorem roundingAndOperationWitnesses : RoundingAndOperationWitnesses := by
  sorry

end Kalyx.Proofs.Binary64.Operations
