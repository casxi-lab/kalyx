module

public import Kalyx.Statements.Binary64.PublicBoundary
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalars: planned proofs for the public scalar boundary

The theorem for the registered statement about the faults and the result state
of a public scalar entry. It is planned until an independent proof pull request
proves it.
-/

namespace Kalyx.Proofs.Binary64.PublicBoundary

open Kalyx.Statements.Binary64

/-- Proves `PublicScalarBoundary`. -/
public theorem publicScalarBoundary : PublicScalarBoundary := by
  sorry

end Kalyx.Proofs.Binary64.PublicBoundary
