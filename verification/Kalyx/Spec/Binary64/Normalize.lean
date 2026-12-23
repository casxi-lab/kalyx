module

public import Kalyx.Spec.Binary64.Bits

/-!
# Binary64 scalar specification: positive finite normalization

Pure integer specification of `src/binary64/normalize.rs`
(`normalize_positive`), decomposing any positive finite bit pattern
`0 < w < 0x7ff0_0000_0000_0000` into a unit-interval mantissa `m` with clear
sign bit and exponent field `1023` (`1 <= m < 2`) and a signed binary exponent
`e` in `[-1074, 1023]` such that `x = m * 2 ^ e` with at most 52 left shifts on
subnormal inputs and zero shifts on normal inputs.
-/

@[expose] public section

namespace Kalyx.Spec.Binary64

/-! ## Constants and pure-integer normalization model -/

/-- Bit pattern of `+1.0` (`0x3ff0_0000_0000_0000`, exponent field `1023`). -/
def oneBits : BitVec 64 := 0x3ff0000000000000#64

/-- 52-bit fraction mask (`0x000f_ffff_ffff_ffff`). -/
def fracMask : BitVec 64 := 0x000fffffffffffff#64

/-- Whether a 64-bit pattern represents a strictly positive finite datum
(`0 < w.toNat < 0x7ff0_0000_0000_0000`, including all positive subnormals). -/
def isPositiveFiniteBits (w : BitVec 64) : Bool :=
  decide (0 < w.toNat) && decide (w.toNat < infMag)

/-- Pack a significand's low 52 fraction bits with clear sign bit and exponent
field `1023` (`ONE.bits | (sig & FRACTION)`), placing the value in `[1, 2)`. -/
def packMantissa (sig : Nat) : BitVec 64 :=
  oneBits ||| (BitVec.ofNat 64 sig &&& fracMask)

/-- Bounded subnormal normalization loop: doubles `sig` and decrements `exp`
while `sig < 2 ^ 52`, bounded by `fuel` steps (`fuel = 52` suffices for every
positive 52-bit subnormal fraction). -/
def shiftLoop : Nat -> Nat -> Int -> Prod Nat Int
  | 0, sig, exp => (sig, exp)
  | fuel + 1, sig, exp =>
    if sig < 2 ^ 52 then shiftLoop fuel (2 * sig) (exp - 1)
    else (sig, exp)

/-- Exact iteration count executed by `shiftLoop` on `(fuel, sig)`. -/
def shiftCount : Nat -> Nat -> Nat
  | 0, _ => 0
  | fuel + 1, sig =>
    if sig < 2 ^ 52 then 1 + shiftCount fuel (2 * sig)
    else 0

/-- Positive finite normalization matching `src/binary64/normalize.rs`:
normal inputs return immediately with exponent `field - 1023`; subnormal inputs
run `shiftLoop 52 fraction (-1022)` (at most 52 shifts) and pack the resulting
significand into `[1, 2)`. -/
def normalizePositive (w : BitVec 64) : Prod (BitVec 64) Int :=
  let field : Nat := w.toNat / 2 ^ 52
  let fraction : Nat := w.toNat % 2 ^ 52
  if field != 0 then
    (packMantissa fraction, (field : Int) - 1023)
  else
    let res := shiftLoop 51 fraction (-1022)
    (packMantissa res.1, res.2)

end Kalyx.Spec.Binary64

end
