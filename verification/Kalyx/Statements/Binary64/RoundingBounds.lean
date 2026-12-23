module

public import Kalyx.Spec.Binary64.Format

/-!
# Statement about the error bounds of rounding to nearest

The two error bounds that the specification of the format defines and leaves
open (`docs/components/binary64/contract.md`, FP-R02). They speak of the reals
only, so this module imports no generated code, and other targets can use the
theorem.
-/

@[expose] public section

namespace Kalyx.Statements.Binary64

open Kalyx.Spec.Binary64

/-- In every format, rounding to nearest moves a value of the finite range by at
most half its unit in the last place, and a value of the normal range by at most
`2 ^ (-p)` times its magnitude. -/
def RoundingBounds : Prop :=
  forall F : Format, F.HalfUlpBound /\ F.RelativeBound

end Kalyx.Statements.Binary64

end
