module

public import Kalyx.Statements.Enclosures.Accounting
import Mathlib.Util.CountHeartbeats

/-!
# Enclosures specification: planned proofs for accounting, pre-validation, and rollback

One theorem for each registered statement of `Kalyx.Statements.Enclosures.Accounting`.
Every theorem here is planned until an independent proof pull request proves it.
-/

namespace Kalyx.Proofs.Enclosures.Accounting

open Kalyx.Statements.Enclosures

/-- Proves `KernelAccountingAndCancellation`. -/
public theorem kernelAccountingAndCancellation : KernelAccountingAndCancellation := by
  sorry

/-- Proves `PreValidationAndRollback`. -/
public theorem preValidationAndRollback : PreValidationAndRollback := by
  sorry

end Kalyx.Proofs.Enclosures.Accounting
