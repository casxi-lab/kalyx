module

public import Kalyx.Spec.Binary64.Neighbours
public import Kalyx.Spec.Binary64.Primitives

/-!
# Binary64 scalar specification: directed rounding from rounding to nearest

The hardware rounds to nearest only, and no code changes its rounding
direction. The directed helpers (`src/binary64/directed.rs`, FP-R03) return the
pair of the roundings of an exact result toward negative and toward positive
infinity, computed from the rounding to nearest `s` and the sign of its error:
the exact result lies below `s`, above `s` or at `s`, and the endpoint on that
side moves one neighbour outward.

The error of a sum is the second result of `TwoSum`. That of a product, a
quotient by a positive divisor and a square root is read from two oppositely
oriented fused residuals, and only from their sign bits: a residual that
underflows rounds to a zero that keeps its sign, and a comparison with zero
would miss it.

The definitions here are the algorithms on 64-bit patterns, over a provider of
the six primitive operations. That their results are the directed roundings of
the exact result is the statement `DirectedPairs`.
-/

@[expose] public section

namespace Kalyx.Spec.Binary64

/-- The directed pair of an exact result whose rounding to nearest overflowed
to the infinity `s`: the other endpoint is the finite neighbour of `s`. -/
def overflowPair (s : BitVec 64) : Prod (BitVec 64) (BitVec 64) :=
  if signBit s then (s, nextUpBits s) else (nextDownBits s, s)

/-- The directed pair from the rounding to nearest `s` and the residuals
`exact - s` and `s - exact`: an endpoint moves exactly when the sign bit of its
residual is set. -/
def residualPair (s down up : BitVec 64) : Prod (BitVec 64) (BitVec 64) :=
  (if signBit down then nextDownBits s else s, if signBit up then nextUpBits s else s)

namespace Primitives

variable (P : Primitives)

/-- The one-step corner of a directed sum: the rounded sum is finite and the
error of `TwoSum` is not, because an intermediate of `TwoSum` overflowed. There
the side of the exact sum is unknown and both endpoints move. -/
def sumCorner (a b : BitVec 64) : Bool :=
  isFiniteBits (P.add a b) && !isFiniteBits (P.twoSum a b).2

/-- The directed sum. -/
def directedAdd (a b : BitVec 64) : Prod (BitVec 64) (BitVec 64) :=
  if !isFiniteBits a || !isFiniteBits b then (P.add a b, P.add a b)
  else
    let r := P.twoSum a b
    if isInfiniteBits r.1 then overflowPair r.1
    else if !isFiniteBits r.2 then (nextDownBits r.1, nextUpBits r.1)
    else
      (if signBit r.2 then nextDownBits r.1 else r.1,
        if !signBit r.2 && !isZeroBits r.2 then nextUpBits r.1 else r.1)

/-- The directed difference: the directed sum with the negated operand. -/
def directedSub (a b : BitVec 64) : Prod (BitVec 64) (BitVec 64) :=
  P.directedAdd a (negateBits b)

/-- The directed product. -/
def directedMul (a b : BitVec 64) : Prod (BitVec 64) (BitVec 64) :=
  let s := P.mul a b
  if !isFiniteBits a || !isFiniteBits b then (s, s)
  else if isInfiniteBits s then overflowPair s
  else residualPair s (P.fma a b (negateBits s)) (P.fma (negateBits a) b s)

/-- The directed quotient, formed directly and not through a reciprocal. A
negative divisor is first made positive, together with the dividend. -/
def directedDiv (a b : BitVec 64) : Prod (BitVec 64) (BitVec 64) :=
  let n := if signBit b then negateBits a else a
  let d := if signBit b then negateBits b else b
  let s := P.div n d
  if !isFiniteBits n || !isFiniteBits d then (s, s)
  else if isInfiniteBits s then overflowPair s
  else residualPair s (P.fma (negateBits s) d n) (P.fma s d (negateBits n))

/-- The directed square root of an operand whose zero is `+0`. -/
def directedSqrt (a : BitVec 64) : Prod (BitVec 64) (BitVec 64) :=
  let s := P.sqrt a
  if !isFiniteBits a then (s, s)
  else residualPair s (P.fma (negateBits s) s a) (P.fma s s (negateBits a))

end Primitives

end Kalyx.Spec.Binary64

end
