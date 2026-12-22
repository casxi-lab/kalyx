module

public import Kalyx.Statements.Binary64.Directed
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalars: planned proofs for neighbours

The theorem for the registered statement about the neighbours of a datum on the
reals, on the data and on 64-bit patterns. It is planned until an independent
proof pull request proves it.
-/

namespace Kalyx.Proofs.Binary64.Neighbours

open Kalyx.Statements.Binary64

/-- Proves `NeighbourSteps`. -/
public theorem neighbourSteps : NeighbourSteps := by
  sorry

end Kalyx.Proofs.Binary64.Neighbours
