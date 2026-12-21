module

public import Kalyx.Statements.Enclosures.Witnesses
import Mathlib.Util.CountHeartbeats

/-!
# Enclosures specification: planned proofs for concrete witnesses

One theorem for each registered statement of `Kalyx.Statements.Enclosures.Witnesses`.
Every theorem here is planned until an independent proof pull request proves it.
-/

namespace Kalyx.Proofs.Enclosures.Witnesses

open Kalyx.Statements.Enclosures

/-- Proves `ArithmeticAndKernelWitnesses`. -/
public theorem arithmeticAndKernelWitnesses : ArithmeticAndKernelWitnesses := by
  sorry

/-- Proves `SeriesAndAccountingWitnesses`. -/
public theorem seriesAndAccountingWitnesses : SeriesAndAccountingWitnesses := by
  sorry

end Kalyx.Proofs.Enclosures.Witnesses
