module

public import Kalyx.Statements.PrimeField.Operations
import Mathlib.Util.CountHeartbeats

/-!
# Prime fields: planned refinement proofs

One theorem for each registered statement of
`Kalyx.Statements.PrimeField.Operations`, whose type is exactly that
statement.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Kalyx.Proofs.PrimeField.Operations

open Kalyx.Statements.PrimeField

/-- Proves `WordModulusMulLt`. -/
public theorem wordModulusMulLt : WordModulusMulLt := by
  sorry

/-- Proves `WordOpsRefineSpec`. -/
public theorem wordOpsRefineSpec : WordOpsRefineSpec := by
  sorry

/-- Proves `PrimeFieldModulusRefines`. -/
public theorem primeFieldModulusRefines : PrimeFieldModulusRefines := by
  sorry

/-- Proves `PrimeResidueValueRefines`. -/
public theorem primeResidueValueRefines : PrimeResidueValueRefines := by
  sorry

/-- Proves `PrimeFieldAddRefines`. -/
public theorem primeFieldAddRefines : PrimeFieldAddRefines := by
  sorry

/-- Proves `PrimeFieldSubRefines`. -/
public theorem primeFieldSubRefines : PrimeFieldSubRefines := by
  sorry

/-- Proves `PrimeFieldMulRefines`. -/
public theorem primeFieldMulRefines : PrimeFieldMulRefines := by
  sorry

/-- Proves `PrimeFieldInverseRefines`. -/
public theorem primeFieldInverseRefines : PrimeFieldInverseRefines := by
  sorry

/-- Proves `FrozenVectorWitnesses`. -/
public theorem frozenVectorWitnesses : FrozenVectorWitnesses := by
  sorry

end Kalyx.Proofs.PrimeField.Operations
