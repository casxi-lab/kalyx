module

public meta import Kalyx.Spec.Binary64.Primitives

/-!
# A reference for the six primitive operations

The specification takes the hardware operations as a provider `Primitives`. To
evaluate its algorithms on given patterns the tests need one, and this module
defines it in exact rational arithmetic, independently of the hardware and of
Lean's `Float`: `reference` decodes the operands, computes the exact result and
rounds it once to nearest, ties to even, with gradual underflow and the special
values of IEEE 754. A NaN result is the pattern `0x7ff8000000000000`.

`exact`, `boundsBelow` and `boundsAbove` let the tests state the requirement
itself: that a pattern is the greatest datum at or below an exact result, or the
least one at or above it.
-/

public meta section

namespace Kalyx.SpecTests.Binary64

open Kalyx.Spec.Binary64

/-! ## Exact values -/

/-- `2 ^ e` as a rational. -/
def pow2 (e : Int) : Rat := if 0 <= e then ((2 ^ e.toNat : Nat) : Rat) else 1 / ((2 ^ (-e).toNat : Nat) : Rat)

/-- The value of a finite pattern; `0` for the others. -/
def exact (w : BitVec 64) : Rat :=
  let m := if expField w = 0 then fracField w else 2 ^ 52 + fracField w
  let q : Int := (max (expField w) 1 : Nat) - 1075
  let v := (m : Rat) * pow2 q
  if signBit w then -v else v

/-! ## Rounding to nearest -/

/-- `floor (log2 v)` for `v > 0`. -/
def logFloor (v : Rat) : Int :=
  let e : Int := (Nat.log2 v.num.natAbs : Int) - (Nat.log2 v.den : Int)
  if v < pow2 e then e - 1 else e

/-- The pattern of the significand `m <= 2 ^ 53` at the quantum exponent `q`,
with the sign `negative`; a magnitude beyond the finite range is an infinity. -/
def pack (negative : Bool) (m : Nat) (q : Int) : BitVec 64 :=
  let magnitude := (q + 1074).toNat * 2 ^ 52 + m
  let bits := BitVec.ofNat 64 (min magnitude infMag)
  if negative then negateBits bits else bits

/-- Rounds the exact `v` once, ties to even. An exact zero has the sign
`negative`, and every other value its own. -/
def roundNearest (negative : Bool) (v : Rat) : BitVec 64 :=
  if v = 0 then zeroBits negative
  else
    let a := if v < 0 then -v else v
    let q := max (logFloor a - 52) (-1074)
    let t := a / pow2 q
    let m := t.floor.toNat
    let half := t - (m : Rat)
    let up := decide (1 / 2 < half) || (decide (half = 1 / 2) && m % 2 == 1)
    pack (decide (v < 0)) (if up then m + 1 else m) q

/-- The integer square root, by bisection on `count` bits. -/
def intSqrt (n : Nat) : Nat -> Nat -> Nat
  | 0, root => root
  | count + 1, root =>
    let next := root + 2 ^ count
    intSqrt n count (if next * next <= n then next else root)

/-- Rounds the square root of `v > 0`; the root of a datum is never subnormal
and never a tie. -/
def roundSqrt (v : Rat) : BitVec 64 :=
  let q := (logFloor v).fdiv 2 - 52
  let t := v / (pow2 q * pow2 q)
  let m := intSqrt t.floor.toNat 54 0
  pack false (if ((m : Rat) + 1 / 2) * ((m : Rat) + 1 / 2) < t then m + 1 else m) q

/-! ## The operations -/

def nanBits : BitVec 64 := 0x7ff8000000000000#64

def refAdd (a b : BitVec 64) : BitVec 64 :=
  if isNanBits a || isNanBits b then nanBits
  else if isInfiniteBits a then
    if isInfiniteBits b && signBit a != signBit b then nanBits else a
  else if isInfiniteBits b then b
  else roundNearest (signBit a && signBit b) (exact a + exact b)

def refMul (a b : BitVec 64) : BitVec 64 :=
  let s := signBit a != signBit b
  if isNanBits a || isNanBits b then nanBits
  else if isInfiniteBits a || isInfiniteBits b then
    if isZeroBits a || isZeroBits b then nanBits else infBits s
  else roundNearest s (exact a * exact b)

def refDiv (a b : BitVec 64) : BitVec 64 :=
  let s := signBit a != signBit b
  if isNanBits a || isNanBits b || (isInfiniteBits a && isInfiniteBits b) ||
      (isZeroBits a && isZeroBits b) then nanBits
  else if isInfiniteBits a || isZeroBits b then infBits s
  else if isInfiniteBits b then zeroBits s
  else roundNearest s (exact a / exact b)

def refSqrt (a : BitVec 64) : BitVec 64 :=
  if isNanBits a then nanBits
  else if isZeroBits a then a
  else if signBit a then nanBits
  else if isInfiniteBits a then a
  else roundSqrt (exact a)

def refFma (a b c : BitVec 64) : BitVec 64 :=
  let s := signBit a != signBit b
  if isNanBits a || isNanBits b || isNanBits c then nanBits
  else if isInfiniteBits a || isInfiniteBits b then
    if isZeroBits a || isZeroBits b then nanBits else refAdd (infBits s) c
  else if isInfiniteBits c then c
  else roundNearest (s && signBit c) (exact a * exact b + exact c)

/-- The reference provider. -/
def reference : Primitives :=
  Primitives.mk refAdd (fun a b => refAdd a (negateBits b)) refMul refDiv refSqrt refFma

/-! ## Directed bounds of an exact result -/

/-- Whether `w` is the greatest datum at or below the exact `v`: it is not above
`v`, and its successor is. -/
def boundsBelow (w : BitVec 64) (v : Rat) : Bool :=
  !isNanBits w && w != infBits false &&
    (w == infBits true || decide (exact w <= v)) &&
    (nextIsInfinite w || decide (v < exact (stepUp w)))
where
  stepUp (w : BitVec 64) : BitVec 64 :=
    if isZeroBits w then 1#64 else if signBit w then w - 1#64 else w + 1#64
  nextIsInfinite (w : BitVec 64) : Bool := w == 0x7fefffffffffffff#64

/-- Whether `w` is the least datum at or above the exact `v`. -/
def boundsAbove (w : BitVec 64) (v : Rat) : Bool := boundsBelow (negateBits w) (-v)

/-! ## The reference itself

The first group are results of IEEE 754 arithmetic that are known by hand: the
sum `0.1 + 0.2`, the quotients `1 / 3` and `1 / 10`, the square root of two, ties
in both directions, underflow and overflow. The second group are the special
values, and the last one the three faults that `Primitives.Refines` excludes. -/

#guard reference.add 0x3fb999999999999a#64 0x3fc999999999999a#64 == 0x3fd3333333333334#64
#guard reference.div 0x3ff0000000000000#64 0x4008000000000000#64 == 0x3fd5555555555555#64
#guard reference.div 0x3ff0000000000000#64 0x4024000000000000#64 == 0x3fb999999999999a#64
#guard reference.sqrt 0x4000000000000000#64 == 0x3ff6a09e667f3bcd#64
#guard reference.sqrt 0x0000000000000001#64 == 0x1e60000000000000#64
#guard reference.add 0x3ff0000000000000#64 0x3ca0000000000000#64 == 0x3ff0000000000000#64
#guard reference.add 0x3ff0000000000001#64 0x3ca0000000000000#64 == 0x3ff0000000000002#64
#guard reference.mul 0x3fe0000000000000#64 0x0000000000000001#64 == 0x0000000000000000#64
#guard reference.mul 0xbff8000000000000#64 0x0000000000000001#64 == 0x8000000000000002#64
#guard reference.mul 0x7fefffffffffffff#64 0x4000000000000000#64 == 0x7ff0000000000000#64
#guard reference.fma 0x3ff0000000000001#64 0x3ff0000000000001#64 0xbff0000000000002#64 ==
  0x3970000000000000#64

#guard reference.add (infBits false) (infBits true) == nanBits
#guard reference.div (zeroBits false) (zeroBits true) == nanBits
#guard reference.div 0xbff0000000000000#64 (zeroBits false) == infBits true
#guard reference.sqrt 0xbff0000000000000#64 == nanBits
#guard reference.sqrt (zeroBits true) == zeroBits true
#guard reference.fma (infBits false) 0x3ff0000000000000#64 (infBits true) == nanBits

#guard reference.add 0x4340000000000000#64 0x3ff0000000000000#64 != 0x4340000000000001#64
#guard reference.mul (infBits false) (zeroBits false) == nanBits
#guard reference.add (zeroBits false) (zeroBits true) != zeroBits true

end Kalyx.SpecTests.Binary64

end
