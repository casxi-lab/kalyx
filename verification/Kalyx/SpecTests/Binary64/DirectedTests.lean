module

public meta import Kalyx.Spec.Binary64.Directed
public meta import Kalyx.SpecTests.Binary64.Reference

/-!
# Executable specification tests for neighbours and directed rounding

Concrete patterns for `NeighbourSteps`, `DirectedRoundingFromNearest`,
`DirectedPairs` and the first clauses of `IntervalWitnesses`, evaluated with the
reference primitives. Each group has results that must hold and, for the faults
that the statements exclude, variants of the algorithms that fail the same
requirement: `tight` says that a pair is the greatest datum at or below an exact
value and the least one at or above it.
-/

namespace Kalyx.SpecTests.Binary64.Directed

open Kalyx.Spec.Binary64 Kalyx.SpecTests.Binary64

meta def pZero : BitVec 64 := 0x0000000000000000#64
meta def nZero : BitVec 64 := 0x8000000000000000#64
meta def tiny : BitVec 64 := 0x0000000000000001#64
meta def nTiny : BitVec 64 := 0x8000000000000001#64
meta def one : BitVec 64 := 0x3ff0000000000000#64
meta def nOne : BitVec 64 := 0xbff0000000000000#64
meta def three : BitVec 64 := 0x4008000000000000#64
meta def tenth : BitVec 64 := 0x3fb999999999999a#64
meta def fifth : BitVec 64 := 0x3fc999999999999a#64
meta def belowOne : BitVec 64 := 0x3fefffffffffffff#64
meta def most : BitVec 64 := 0x7fefffffffffffff#64
meta def nMost : BitVec 64 := 0xffefffffffffffff#64
meta def pInf : BitVec 64 := 0x7ff0000000000000#64
meta def nInf : BitVec 64 := 0xfff0000000000000#64

/-! ## Neighbours -/

#guard nextUpBits one == 0x3ff0000000000001#64 && nextDownBits one == belowOne
#guard nextUpBits nOne == 0xbfefffffffffffff#64 && nextDownBits nOne == 0xbff0000000000001#64
#guard nextUpBits pZero == tiny && nextUpBits nZero == tiny
#guard nextDownBits pZero == nTiny && nextDownBits nZero == nTiny
#guard nextUpBits nTiny == nZero && nextDownBits tiny == pZero
#guard nextUpBits 0x000fffffffffffff#64 == 0x0010000000000000#64
#guard nextUpBits most == pInf && nextUpBits pInf == pInf && nextUpBits nInf == nMost
#guard nextDownBits nMost == nInf && nextDownBits nInf == nInf && nextDownBits pInf == most
#guard [0x7ff8000000000000#64, 0x7ff0000000000001#64, 0xfff8000000000007#64, 0xffffffffffffffff#64].all
  fun w => nextUpBits w == w && nextDownBits w == w

-- Every datum but `+inf` lies below its successor, and stepping back returns to
-- it, except from `-0`, whose successor steps back to `+0`.
#guard [nInf, nMost, nOne, nTiny, nZero, pZero, tiny, tenth, one, most].all fun w =>
  lessBits w (nextUpBits w) && (nextDownBits (nextUpBits w) == if w == nZero then pZero else w)

-- A step in the wrong direction, by two, a missing final negation, a zero that
-- stays and an infinity that moves.
#guard nextUpBits nOne != 0xbff0000000000001#64
#guard nextUpBits one != 0x3ff0000000000002#64
#guard nextDownBits one != 0xbfefffffffffffff#64
#guard nextUpBits pZero != pZero
#guard nextUpBits pInf != 0x7ff0000000000001#64

/-! ## Directed pairs -/

/-- The requirement on a directed pair of the exact value `v`. -/
meta def tight (p : Prod (BitVec 64) (BitVec 64)) (v : Rat) : Bool :=
  boundsBelow p.1 v && boundsAbove p.2 v

/-- The requirement on a directed square root: the squares enclose `v` and those
of the inner neighbours do not. -/
meta def tightRoot (p : Prod (BitVec 64) (BitVec 64)) (v : Rat) : Bool :=
  let sq := fun w => exact w * exact w
  decide (sq p.1 <= v) && decide (v < sq (nextUpBits p.1)) && decide (v <= sq p.2) &&
    (isZeroBits p.2 || decide (sq (nextDownBits p.2) < v))

#guard reference.directedAdd tenth fifth == (0x3fd3333333333333#64, 0x3fd3333333333334#64)
#guard reference.directedMul tenth tenth == (0x3f847ae147ae147b#64, 0x3f847ae147ae147c#64)
#guard reference.directedDiv one three == (0x3fd5555555555555#64, 0x3fd5555555555556#64)
#guard reference.directedDiv one (negateBits three) ==
  (0xbfd5555555555556#64, 0xbfd5555555555555#64)
#guard reference.directedDiv nOne (negateBits three) == reference.directedDiv one three
#guard reference.directedSqrt 0x4000000000000000#64 ==
  (0x3ff6a09e667f3bcc#64, 0x3ff6a09e667f3bcd#64)
#guard reference.directedSub fifth tenth == (tenth, tenth)
#guard reference.directedAdd one tiny == (one, 0x3ff0000000000001#64)

-- Exact results, zeros and their signs, operands that are not finite.
#guard reference.directedAdd one one == (0x4000000000000000#64, 0x4000000000000000#64)
#guard reference.directedAdd one nOne == (pZero, pZero)
#guard reference.directedAdd nZero nZero == (nZero, nZero)
#guard reference.directedMul one nZero == (nZero, nZero)
#guard reference.directedDiv nZero three == (nZero, nZero)
#guard reference.directedSqrt pZero == (pZero, pZero)
#guard reference.directedAdd nInf one == (nInf, nInf) && reference.directedMul nInf nOne == (pInf, pInf)
#guard reference.directedDiv one nInf == (nZero, nZero) && reference.directedSqrt pInf == (pInf, pInf)
#guard (reference.directedMul pZero pInf).1 == nanBits && (reference.directedSqrt nOne).2 == nanBits
#guard isNanBits (reference.directedAdd one 0xfff8000000000001#64).1

-- Overflow gives the finite neighbour at the other end.
#guard reference.directedAdd most most == (most, pInf)
#guard reference.directedMul most (negateBits three) == (nInf, nMost)
#guard reference.directedDiv nOne tiny == (nInf, nMost)

-- A residual that underflows to a zero still moves an endpoint.
#guard reference.directedMul belowOne tiny == (pZero, tiny)
#guard reference.directedMul (negateBits belowOne) tiny == (nTiny, nZero)
#guard reference.directedDiv tiny three == (pZero, tiny)

#guard [nMost, nOne, nTiny, tiny, tenth, belowOne, one, three, most].all fun a =>
  [nMost, nOne, nTiny, tiny, tenth, belowOne, one, three, most].all fun b =>
    tight (reference.directedMul a b) (exact a * exact b) &&
    tight (reference.directedDiv a b) (exact a / exact b) &&
    (reference.sumCorner a b || tight (reference.directedAdd a b) (exact a + exact b)) &&
    (signBit a || tightRoot (reference.directedSqrt a) (exact a))

/-! ## Signs of the error terms -/

-- The error of a sum is negative exactly when the sum was rounded up, and the
-- two oriented residuals of a product, a quotient and a root have opposite signs
-- or are both `+0`.
#guard signBit (reference.twoSum tenth fifth).2 && !signBit (reference.twoSum one tiny).2
#guard (reference.twoSum one one).2 == pZero && (reference.twoSum nZero nZero).2 == pZero
#guard
  let s := reference.mul belowOne tiny
  reference.fma belowOne tiny (negateBits s) == nZero &&
    reference.fma (negateBits belowOne) tiny s == pZero
#guard
  let s := reference.div one three
  !signBit (reference.fma (negateBits s) three one) && signBit (reference.fma s three nOne)
#guard
  let s := reference.sqrt 0x4010000000000000#64
  !signBit (reference.fma (negateBits s) s 0x4010000000000000#64) &&
    !signBit (reference.fma s s 0xc010000000000000#64)
-- A test for a zero would not see the error of an underflowing product.
#guard isZeroBits (reference.fma belowOne tiny (negateBits (reference.mul belowOne tiny)))

/-! ## Faults that the requirement rejects -/

/-- Residuals compared with zero instead of read by their sign bits. -/
meta def comparedResiduals (a b : BitVec 64) : Prod (BitVec 64) (BitVec 64) :=
  let s := reference.mul a b
  (if lessBits (reference.fma a b (negateBits s)) pZero then nextDownBits s else s,
    if lessBits (reference.fma (negateBits a) b s) pZero then nextUpBits s else s)

#guard tight (comparedResiduals tenth tenth) (exact tenth * exact tenth)
#guard !tight (comparedResiduals belowOne tiny) (exact belowOne * exact tiny)

/-- A residual with two roundings instead of a fused one. -/
meta def splitResidual (a b : BitVec 64) : Prod (BitVec 64) (BitVec 64) :=
  let s := reference.mul a b
  residualPair s (reference.add (reference.mul a b) (negateBits s))
    (reference.add (reference.mul (negateBits a) b) s)

#guard !tight (splitResidual tenth tenth) (exact tenth * exact tenth)

-- The quotient with only the divisor made positive, the root with one residual
-- used twice, the sum that ignores a zero error, and the wrong end at overflow.
#guard !tight (reference.directedDiv one three) (exact one / exact (negateBits three))
#guard
  let s := reference.sqrt 0x4000000000000000#64
  let r := reference.fma s s 0xc000000000000000#64
  !tightRoot (residualPair s r r) 2
#guard !tight (one, 0x3ff0000000000001#64) 1
#guard !tight (nInf, pInf) (2 * exact nMost)

/-! ## The one-step corner of a sum -/

-- `-3 * 2^970` and `maxFinite`: the rounded sum is finite and the error is not.
#guard reference.sumCorner 0xfca8000000000000#64 most
#guard reference.twoSum 0xfca8000000000000#64 most == (0x7feffffffffffffe#64, nanBits)
#guard
  let p := reference.directedAdd 0xfca8000000000000#64 most
  let v := exact 0xfca8000000000000#64 + exact most
  p == (0x7feffffffffffffd#64, most) && decide (exact p.1 <= v) && decide (v <= exact p.2) &&
    !tight p v
-- The rounded sum alone would not enclose the exact one there.
#guard
  let s := reference.add 0xfca8000000000000#64 most
  !decide (exact s <= exact 0xfca8000000000000#64 + exact most)
#guard !reference.sumCorner most most && !reference.sumCorner tenth fifth &&
  !reference.sumCorner 0x7fc0000000000000#64 0xffc0000000000000#64

-- The operands that the helpers leave out: `-0` for the square root, a zero
-- divisor.
#guard reference.directedSqrt nZero == (nTiny, nZero)
#guard reference.directedDiv one pZero == (most, pInf)

end Kalyx.SpecTests.Binary64.Directed
