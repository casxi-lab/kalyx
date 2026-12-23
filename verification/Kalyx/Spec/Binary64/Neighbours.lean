module

public import Kalyx.Spec.Binary64.Bits

/-!
# Binary64 scalar specification: neighbours

The successor of a datum is the least datum above it and the predecessor the
greatest one below it (`docs/components/binary64/contract.md`, FP-R03). This
module holds them three times: on the reals (`Format.succVal`,
`Format.predVal`), on the data of a format (`Fp.succ`, `Fp.pred`) and as the
integer steps on 64-bit patterns (`nextUpBits`, `nextDownBits`). The statement
`NeighbourSteps` ties the three together.

Both zeros have the neighbours `2 ^ qmin` and `-2 ^ qmin`. The successor of
`maxFinite` is `+inf`, the predecessor of `-maxFinite` is `-inf`, and each
infinity is its own neighbour in its own direction; in the other direction its
neighbour is the finite datum of largest magnitude. A step toward zero that
reaches zero gives the zero of the sign of the start, as the step on the
pattern does. A NaN has no neighbours and is returned as it is.
-/

@[expose] public section

namespace Kalyx.Spec.Binary64

/-! ## Neighbours on the reals -/

namespace Format

variable (F : Format)

/-- The least representable value above `x`. It is meant for `x < maxFinite`:
beyond that no representable value lies above `x`, and `sInf` takes the
conventional value `0`. -/
noncomputable def succVal (x : Real) : Real := sInf {f : Real | F.repr f /\ x < f}

/-- The greatest representable value below `x`, meant for `-maxFinite < x`. -/
noncomputable def predVal (x : Real) : Real := sSup {f : Real | F.repr f /\ f < x}

end Format

/-! ## Neighbours of a datum -/

namespace Fp

variable {F : Format}

/-- The successor of a datum. -/
noncomputable def succ : Fp F -> Fp F
  | zero _ => F.ofValue false ((2 : Real) ^ F.qmin)
  | finite x _ _ =>
    open Classical in
    if x < F.maxFinite then F.ofValue (decide (x < 0)) (F.succVal x) else inf false
  | inf n => if n then F.ofValue true (-F.maxFinite) else inf false
  | nan => nan

/-- The predecessor of a datum. -/
noncomputable def pred : Fp F -> Fp F
  | zero _ => F.ofValue true (-(2 : Real) ^ F.qmin)
  | finite x _ _ =>
    open Classical in
    if -F.maxFinite < x then F.ofValue (decide (x < 0)) (F.predVal x) else inf true
  | inf n => if n then inf true else F.ofValue false F.maxFinite
  | nan => nan

end Fp

/-! ## Neighbours on patterns -/

/-- `next_up`: a NaN and `+inf` are returned as they are, both zeros give the
smallest positive pattern, and every other pattern steps by one, away from zero
for a clear sign bit and toward zero for a set one. -/
def nextUpBits (w : BitVec 64) : BitVec 64 :=
  if isNanBits w || w == infBits false then w
  else if isZeroBits w then 1#64
  else if signBit w then w - 1#64
  else w + 1#64

/-- `next_down`: the negation of the successor of the negation. -/
def nextDownBits (w : BitVec 64) : BitVec 64 :=
  negateBits (nextUpBits (negateBits w))

end Kalyx.Spec.Binary64

end
