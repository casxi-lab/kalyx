module

public import Kalyx.Statements.Value
import Mathlib.Util.CountHeartbeats

/-!
# Value model: planned proofs for storage cost formulas and unified limits

One theorem for each registered statement of `Kalyx.Statements.Value` in this
group, whose type is exactly that statement. Every theorem here is planned
until an independent proof pull request proves it.
-/

namespace Kalyx.Proofs.Value.Cost

open Kalyx.Statements.Value

/-- Proves `StorageCostFormulas`. -/
public theorem storageCostFormulas : StorageCostFormulas := by
  sorry

/-- Proves `UnifiedLimitsAdmission`. -/
public theorem unifiedLimitsAdmission : UnifiedLimitsAdmission := by
  sorry

end Kalyx.Proofs.Value.Cost
