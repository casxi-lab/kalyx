module

public import Kalyx.Statements.Binary64.Interval
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalars: planned proofs for intervals with exact endpoints

One theorem for each registered statement about intervals with real endpoints
and with endpoints in the extended reals. Every theorem here is planned until an
independent proof pull request proves it.
-/

namespace Kalyx.Proofs.Binary64.Interval

open Kalyx.Statements.Binary64

/-- Proves `BoundedIntervalOperations`. -/
public theorem boundedIntervalOperations : BoundedIntervalOperations := by
  sorry

/-- Proves `ExtendedIntervalOperations`. -/
public theorem extendedIntervalOperations : ExtendedIntervalOperations := by
  sorry

end Kalyx.Proofs.Binary64.Interval
