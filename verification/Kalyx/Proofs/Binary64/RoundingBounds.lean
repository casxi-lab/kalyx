module

public import Kalyx.Statements.Binary64.RoundingBounds
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.HalfUlpBounds
import Mathlib.Util.CountHeartbeats

/-!
# Error bounds of rounding to nearest

Proves the registered statement of `Kalyx.Statements.Binary64.RoundingBounds`. The
half-ulp bound of `HalfUlpBounds` holds up to the overflow threshold, which lies above
`maxFinite`, and the relative bound follows from it. The proof depends on no generated
code.
-/

namespace Kalyx.Proofs.Binary64.RoundingBounds

open Kalyx.Statements.Binary64
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.HalfUlpBounds

/-- Proves `RoundingBounds`. -/
public theorem roundingBounds : RoundingBounds := by
  intro F
  have h : F.HalfUlpBound := fun _ hx => half_ulp F (hx.trans_lt (maxFinite_lt_threshold F))
  exact And.intro h (relative_of_halfUlp F h)

end Kalyx.Proofs.Binary64.RoundingBounds
