module

public meta import Kalyx.Spec.Binary64.IntervalBits
public meta import Kalyx.SpecTests.Binary64.Reference

/-!
# Executable specification tests for outward-rounded intervals

Concrete patterns for `BoundedIntervalOperations`, `ExtendedIntervalOperations`,
`IntervalRepresentation`, `IntervalInclusion`, `IntervalEndpoints` and the
clauses on intervals of `IntervalWitnesses`, evaluated with the reference
primitives. For each operation there are results that must hold, with bounded and
unbounded operands and in every outcome, and wrong results or variants that must
not. The inclusion and the endpoints are also tested on all pairs of a family of
intervals.
-/

namespace Kalyx.SpecTests.Binary64.Interval

open Kalyx.Spec.Binary64 Kalyx.SpecTests.Binary64
open Kalyx.Spec.Fields (ZeroTest)

meta def pInf : BitVec 64 := 0x7ff0000000000000#64
meta def nInf : BitVec 64 := 0xfff0000000000000#64
meta def nan : BitVec 64 := 0x7ff8000000000000#64
meta def tiny : BitVec 64 := 0x0000000000000001#64
meta def tenth : BitVec 64 := 0x3fb999999999999a#64
meta def most : BitVec 64 := 0x7fefffffffffffff#64

/-- The pattern of a small rational. -/
meta def n (v : Rat) : BitVec 64 := roundNearest false v

/-- The stored interval with the given endpoints. -/
meta def iv (l u : BitVec 64) : IntervalBits := IntervalBits.mk l u

/-- The stored interval of two small rationals. -/
meta def of (l u : Rat) : IntervalBits := iv (n l) (n u)

/-- Whether a stored interval encloses the exact `v`. -/
meta def encloses (I : IntervalBits) (v : Rat) : Bool :=
  !isNanBits I.lower && !isNanBits I.upper && I.lower != pInf && I.upper != nInf &&
    (I.lower == nInf || decide (exact I.lower <= v)) &&
    (I.upper == pInf || decide (v <= exact I.upper))

/-! ## The constructor and the invariant -/

#guard newInterval (n 1) (n 2) matches .ok _
#guard (newInterval (n 1) (n 2)).toOption == some (of 1 2)
#guard (newInterval (zeroBits true) (zeroBits true)).toOption == some (of 0 0)
#guard (newInterval nInf pInf).toOption == some (iv nInf pInf)
#guard (newInterval (n 2) (n 2)).toOption == some (of 2 2)
#guard newInterval nan (n 1) matches .error .outsideDomain
#guard newInterval (n 1) nan matches .error .outsideDomain
#guard newInterval (n 2) (n 1) matches .error .invalidInterval
#guard newInterval pInf (n 1) matches .error .invalidInterval
#guard newInterval pInf pInf matches .error .outsideDomain
#guard newInterval nInf nInf matches .error .outsideDomain
#guard !(newInterval (n 2) (n 1) matches .ok _)
#guard !(newInterval pInf pInf matches .error .invalidInterval)

#guard (of 1 2).isValid && (of 0 0).isValid && (iv nInf pInf).isValid && (iv (n 1) pInf).isValid
#guard !(of 2 1).isValid
#guard !(iv (zeroBits true) (n 1)).isValid && !(iv (n (-1)) (zeroBits true)).isValid
#guard !(iv nan (n 1)).isValid && !(iv pInf pInf).isValid && !(iv nInf nInf).isValid

/-! ## Zero test and negation -/

#guard intervalIsZero (of 0 0) == ZeroTest.zero
#guard intervalIsZero (of 1 2) == ZeroTest.nonzero && intervalIsZero (of (-2) (-1)) == ZeroTest.nonzero
#guard intervalIsZero (iv tiny pInf) == ZeroTest.nonzero && intervalIsZero (iv nInf (n (-1))) == ZeroTest.nonzero
#guard intervalIsZero (of 0 1) == ZeroTest.undecided () && intervalIsZero (of (-1) 0) == ZeroTest.undecided ()
#guard intervalIsZero (iv nInf pInf) == ZeroTest.undecided () && intervalIsZero (iv (n 0) pInf) == ZeroTest.undecided ()
#guard intervalIsZero (of (-1) 1) != ZeroTest.nonzero

#guard intervalNegate (of 1 2) == of (-2) (-1)
#guard intervalNegate (of 0 1) == of (-1) 0 && (intervalNegate (of 0 1)).isValid
#guard intervalNegate (iv (n 1) pInf) == iv nInf (n (-1))
#guard intervalNegate (of 1 2) != of (-1) (-2)

/-! ## Sums and differences -/

#guard reference.intervalAdd (of 1 2) (of 3 4) == of 4 6
#guard reference.intervalAdd (iv tenth tenth) (iv tenth (n (1 / 5))) ==
  iv 0x3fc999999999999a#64 0x3fd3333333333334#64
#guard reference.intervalAdd (of 1 1) (of (1 / 2 ^ 53) (1 / 2 ^ 53)) == iv (n 1) 0x3ff0000000000001#64
#guard reference.intervalAdd (iv most most) (iv most most) == iv most pInf
#guard reference.intervalAdd (iv nInf (n 1)) (of 1 1) == iv nInf (n 2)
#guard reference.intervalAdd (iv nInf (n 1)) (iv (n 1) pInf) == iv nInf pInf
#guard reference.intervalAdd (of 1 1) (of (-1) (-1)) == of 0 0
#guard reference.intervalSub (of 5 7) (of 1 2) == of 3 6
#guard reference.intervalSub (iv (n 0) pInf) (iv (n 0) pInf) == iv nInf pInf
#guard reference.intervalSub (of 1 1) (of (1 / 2 ^ 54) (1 / 2 ^ 54)) == iv 0x3fefffffffffffff#64 (n 1)
-- An upper endpoint rounded down, and the wrong pair of endpoints.
#guard !encloses (iv (n 1) (n 1)) (1 + 1 / 2 ^ 53)
#guard reference.intervalSub (of 5 7) (of 1 2) != of 4 6
-- In the one-step corner the enclosure holds with one step more.
#guard reference.intervalAdd (iv 0xfca8000000000000#64 0xfca8000000000000#64) (iv most most) ==
  iv 0x7feffffffffffffd#64 most
#guard encloses (reference.intervalAdd (iv 0xfca8000000000000#64 0xfca8000000000000#64) (iv most most))
  (exact 0xfca8000000000000#64 + exact most)

/-! ## Products: the nine sign cases, zeros and unbounded sides -/

#guard reference.intervalMul (of 2 3) (of 5 7) == of 10 21
#guard reference.intervalMul (of 2 3) (of (-7) (-5)) == of (-21) (-10)
#guard reference.intervalMul (of 2 3) (of (-5) 7) == of (-15) 21
#guard reference.intervalMul (of (-3) (-2)) (of 5 7) == of (-21) (-10)
#guard reference.intervalMul (of (-3) (-2)) (of (-7) (-5)) == of 10 21
#guard reference.intervalMul (of (-3) (-2)) (of (-5) 7) == of (-21) 15
#guard reference.intervalMul (of (-2) 3) (of 5 7) == of (-14) 21
#guard reference.intervalMul (of (-2) 3) (of (-7) (-5)) == of (-21) 14
#guard reference.intervalMul (of (-2) 3) (of (-5) 7) == of (-15) 21
#guard reference.intervalMul (of (-4) 1) (of (-5) 2) == of (-8) 20
#guard reference.intervalMul (iv tenth tenth) (iv tenth tenth) == iv 0x3f847ae147ae147b#64 0x3f847ae147ae147c#64
#guard reference.intervalMul (of 0 0) (iv nInf pInf) == of 0 0
#guard reference.intervalMul (of 0 1) (iv (n 1) pInf) == iv (n 0) pInf
#guard reference.intervalMul (iv nInf (n (-1))) (of 0 2) == iv nInf (n 0)
#guard reference.intervalMul (iv nInf (n 1)) (iv nInf (n 1)) == iv nInf pInf
#guard reference.intervalMul (iv most most) (of (-2) 2) == iv nInf pInf
-- `0 * inf` through the primitive, the greater of the two lower candidates, and
-- the wrong pair for positive operands.
#guard isNanBits (reference.directedMul (n 0) pInf).1
#guard reference.intervalMul (of (-4) 1) (of (-5) 2) != of (-5) 20
#guard reference.intervalMul (of 2 3) (of 5 7) != of 14 21

/-! ## Reciprocals and quotients -/

#guard reference.intervalRecip (of 2 4) == .value (of (1 / 4) (1 / 2))
#guard reference.intervalRecip (of (-4) (-2)) == .value (of (-1 / 2) (-1 / 4))
#guard reference.intervalRecip (of 3 3) == .value (iv 0x3fd5555555555555#64 0x3fd5555555555556#64)
#guard reference.intervalRecip (iv (n 1) pInf) == .value (of 0 1)
#guard reference.intervalRecip (iv nInf (n (-2))) == .value (of (-1 / 2) 0)
#guard reference.intervalRecip (iv tiny (n 1)) == .value (iv (n 1) pInf)
#guard reference.intervalRecip (of 0 0) == .fault .divisionByZero
#guard reference.intervalRecip (of (-1) 1) == .undecided && reference.intervalRecip (of 0 1) == .undecided
#guard reference.intervalRecip (iv (n 0) pInf) == .undecided && reference.intervalRecip (iv nInf pInf) == .undecided
#guard reference.intervalRecip (of 0 0) != .undecided && reference.intervalRecip (of 0 0) != .fault .outsideDomain
#guard !(reference.intervalRecip (of (-1) 1) matches .value _)

#guard reference.intervalDiv (of 3 3) (of 3 3) == .value (of 1 1)
#guard reference.intervalDiv (of 6 12) (of 2 3) == .value (of 2 6)
#guard reference.intervalDiv (of (-6) 12) (of 2 3) == .value (of (-3) 6)
#guard reference.intervalDiv (of (-12) (-6)) (of 2 3) == .value (of (-6) (-2))
#guard reference.intervalDiv (of 6 12) (of (-3) (-2)) == .value (of (-6) (-2))
#guard reference.intervalDiv (of (-6) 12) (of (-3) (-2)) == .value (of (-6) 3)
#guard reference.intervalDiv (iv (n 1) pInf) (iv (n 1) pInf) == .value (iv (n 0) pInf)
#guard reference.intervalDiv (iv nInf (n (-1))) (iv (n 1) pInf) == .value (iv nInf (n 0))
#guard reference.intervalDiv (of 1 1) (iv tiny tiny) == .value (iv most pInf)
#guard reference.intervalDiv (of 1 2) (of 0 0) == .fault .divisionByZero
#guard reference.intervalDiv (of 0 0) (of 0 0) == .fault .divisionByZero
#guard reference.intervalDiv (of 1 2) (of (-1) 1) == .undecided
#guard reference.intervalDiv (of 1 2) (iv nInf pInf) == .undecided
#guard !(reference.intervalDiv (of 1 2) (of (-1) 1) matches .fault _)
-- The product with the rounded reciprocal is wider than one rounding.
#guard
  match reference.intervalRecip (of 3 3) with
  | .value K => reference.intervalMul (of 3 3) K != of 1 1 && encloses (reference.intervalMul (of 3 3) K) 1
  | _ => false

/-! ## Square roots -/

#guard reference.intervalSqrt (of 4 9) == .value (of 2 3)
#guard reference.intervalSqrt (of 2 2) == .value (iv 0x3ff6a09e667f3bcc#64 0x3ff6a09e667f3bcd#64)
#guard reference.intervalSqrt (of 0 0) == .value (of 0 0)
#guard reference.intervalSqrt (iv (n 4) pInf) == .value (iv (n 2) pInf)
#guard reference.intervalSqrt (iv (n 0) pInf) == .value (iv (n 0) pInf)
#guard reference.intervalSqrt (of (-1) 1) == .undecided && reference.intervalSqrt (of (-1) 0) == .undecided
#guard reference.intervalSqrt (iv nInf pInf) == .undecided
#guard reference.intervalSqrt (of (-2) (-1)) == .fault .outsideDomain
#guard reference.intervalSqrt (iv nInf (n (-1))) == .fault .outsideDomain
#guard reference.intervalSqrt (of (-2) (-1)) != .undecided
#guard !(reference.intervalSqrt (of (-1) 1) matches .value _)
#guard reference.intervalSqrt (of 2 2) != .value (iv 0x3ff6a09e667f3bcc#64 0x3ff6a09e667f3bcc#64)

/-! ## Inclusion and the invariant over a family of operands -/

meta def ends : List Rat := [-7, -2, -1 / 3, 0, 1 / 10, 1, 5]

/-- The intervals with these ends whose endpoints are data, some with an
unbounded side and two that reach the ends of the finite range. -/
meta def family : List IntervalBits :=
  (ends.flatMap fun l => (ends.filter (fun u => decide (l <= u))).map fun u => of l u) ++
    [iv nInf (n (-2)), iv nInf (n 1), iv (n 0) pInf, iv (n (1 / 10)) pInf, iv nInf pInf,
      iv tiny (n 1), iv (n (-1)) most]

/-- Three enclosed values of a member of the family. -/
meta def members (I : IntervalBits) : List Rat :=
  let l := if I.lower == nInf then (if I.upper == pInf then -9 else exact I.upper - 9) else exact I.lower
  let u := if I.upper == pInf then (if I.lower == nInf then 9 else exact I.lower + 9) else exact I.upper
  [l, (l + 2 * u) / 3, u]

#guard family.all fun I => I.isValid && (members I).all (encloses I)
#guard family.all fun I => family.all fun J =>
  let sum := reference.intervalAdd I J
  let difference := reference.intervalSub I J
  let product := reference.intervalMul I J
  sum.isValid && difference.isValid && product.isValid &&
    (members I).all fun x => (members J).all fun y =>
      encloses sum (x + y) && encloses difference (x - y) && encloses product (x * y) &&
        match reference.intervalDiv I J with
        | .value K => K.isValid && y != 0 && encloses K (x / y)
        | .undecided => encloses J 0
        | .fault k => k == .divisionByZero && y == 0

/-! ## Endpoints: the directed roundings of the exact extremes

An unbounded side is evaluated as a rational far beyond the finite range, whose
directed roundings are the infinity and the largest finite datum, and its inverse
is `0`. -/

/-- The exact value of an endpoint. -/
meta def side (w : BitVec 64) : Rat :=
  if w == pInf then pow2 3000 else if w == nInf then -pow2 3000 else exact w

/-- The inverse of an endpoint that is not zero. -/
meta def inverse (w : BitVec 64) : Rat := if w == pInf || w == nInf then 0 else 1 / exact w

/-- Whether `K` is the outward rounding of the interval from `l` to `u`. -/
meta def tight (K : IntervalBits) (l u : Rat) : Bool :=
  boundsBelow K.lower l && boundsAbove K.upper u

/-- Whether `K` is the outward rounding of the least and the greatest product of
an entry of `a` and one of `b`. -/
meta def tightRange (K : IntervalBits) (a b : List Rat) : Bool :=
  let c := a.flatMap fun x => b.map fun y => x * y
  tight K (c.foldl min (c.headD 0)) (c.foldl max (c.headD 0))

#guard family.all fun I => family.all fun J =>
  tight (reference.intervalAdd I J) (side I.lower + side J.lower) (side I.upper + side J.upper) &&
    tight (reference.intervalSub I J) (side I.lower - side J.upper) (side I.upper - side J.lower) &&
    tightRange (reference.intervalMul I J) [side I.lower, side I.upper] [side J.lower, side J.upper] &&
    (match reference.intervalDiv I J with
      | .value K => tightRange K [side I.lower, side I.upper] [inverse J.lower, inverse J.upper]
      | _ => encloses J 0) &&
    (match reference.intervalRecip J with
      | .value K => tightRange K [1] [inverse J.lower, inverse J.upper]
      | _ => encloses J 0)

-- An upper endpoint rounded down, the greater of two lower candidates, the
-- quotient through a rounded reciprocal, and an unbounded side that is kept
-- finite are not the outward rounding.
#guard !tight (iv (n 1) (n 1)) (1 + 1 / 2 ^ 53) (1 + 1 / 2 ^ 53)
#guard tightRange (of (-8) 20) [-4, 1] [-5, 2] && !tightRange (of (-5) 20) [-4, 1] [-5, 2]
#guard
  match reference.intervalRecip (of 3 3) with
  | .value K => !tightRange (reference.intervalMul (of 3 3) K) [3] [1 / 3]
  | _ => false
#guard !tight (iv (n 1) most) 1 (side pInf) && !tight (iv (n 1) pInf) 1 (exact most)

/-- Whether `K` is the outward rounding of the square roots of the endpoints of
`I`: the squares of its endpoints enclose those of `I`, and the squares of the
inner neighbours do not. -/
meta def tightRoots (K I : IntervalBits) : Bool :=
  let square := fun w => exact w * exact w
  decide (square K.lower <= exact I.lower) && decide (exact I.lower < square (nextUpBits K.lower)) &&
    (if I.upper == pInf then K.upper == pInf
      else decide (exact I.upper <= square K.upper) &&
        (isZeroBits K.upper || decide (square (nextDownBits K.upper) < exact I.upper)))

#guard family.all fun I =>
  match reference.intervalSqrt I with
  | .value K => K.isValid && !signBit K.lower && (members I).all (fun x => decide (0 <= x)) &&
      tightRoots K I
  | .undecided => encloses I 0 && lessBits I.lower (n 0)
  | .fault k => k == .outsideDomain && (members I).all fun x => decide (x < 0)
#guard tightRoots (of 2 3) (of 4 9) && !tightRoots (of 1 3) (of 4 9) && !tightRoots (of 2 3) (of 4 10)

end Kalyx.SpecTests.Binary64.Interval
