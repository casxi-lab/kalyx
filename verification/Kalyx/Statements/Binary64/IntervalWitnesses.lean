module

public import Kalyx.Spec.Binary64.IntervalBits

/-!
# Statements about concrete neighbours, directed roundings and intervals

The registered statement `IntervalWitnesses`: values of the notions of
`Kalyx.Spec.Binary64.{Neighbours, Directed, Interval, PublicBoundary}` at given
data. They show that the general statements are not empty, and that the operands
which `DirectedPairs` and `BoundedIntervalOperations` leave out have to be left
out.
-/

@[expose] public section

namespace Kalyx.Statements.Binary64

open Kalyx.Spec.Binary64

/-- Concrete values:
1. `1 + 2^-53` rounds down to `1` and up to `1 + 2^-52`; `2^1024` rounds up to
   `+inf`, where the real-level `up` has the conventional value `0`; one ulp
   above `maxFinite` is not representable, one ulp above `1` is;
2. neighbours: the pattern after `1`, the step from the largest negative value to
   `-0`, and the step from `maxFinite` to `+inf`;
3. a product residual that underflows to `-0` still moves the lower endpoint:
   for `a = 1 - 2^-53` and `b = 2^-1074` the product rounds up to `2^-1074`, and
   its directed pair is `(+0, 2^-1074)`;
4. the operands that `DirectedPairs` leaves out: the square root of `-0` would
   move below the exact root, and the pair of `1 / 0` is not that of `+inf`;
5. the one-step corner of a sum exists: for `-3 * 2^970` and `maxFinite` the
   upper result is one neighbour above the directed rounding;
6. bounded intervals: `[1, 2] + [3, 4] = [4, 6]`, a sum whose endpoints round
   apart, `[3, 3] / [3, 3] = [1, 1]`, which the product with the rounded
   reciprocal misses, and the bounded quotient that overflow turns into a
   reversed pair;
7. outward rounding alone does not make an enclosure tight: a pair that always
   answers with the ends of the finite range is outward;
8. unbounded intervals: overflow of a sum and of a quotient, `0 * inf`, and the
   reciprocal and the square root of an unbounded operand in each outcome;
9. the public boundary: a NaN operand is a fault, an overflow is a state, and a
   finite result is a value. -/
def IntervalWitnesses : Prop :=
  ((binary64.round .down (1 + (2 : Real) ^ (-53 : Int))).toReal = some 1 /\
    (binary64.round .up (1 + (2 : Real) ^ (-53 : Int))).toReal =
      some (1 + (2 : Real) ^ (-52 : Int)) /\
    binary64.round .up ((2 : Real) ^ (1024 : Int)) = .inf false /\
    binary64.up ((2 : Real) ^ (1024 : Int)) = 0 /\
    Not (binary64.repr (binary64.maxFinite + binary64.ulp binary64.maxFinite)) /\
    binary64.repr (1 + binary64.ulp 1)) /\
  ((ofBits 0x3ff0000000000000#64).succ = ofBits 0x3ff0000000000001#64 /\
    (ofBits 0x3ff0000000000001#64).toReal = some (1 + (2 : Real) ^ (-52 : Int)) /\
    (ofBits 0x8000000000000001#64).succ = .zero true /\
    (ofBits 0x7fefffffffffffff#64).succ = .inf false) /\
  (forall P : Primitives, P.Refines ->
    (P.mul 0x3fefffffffffffff#64 0x0000000000000001#64 = 0x0000000000000001#64 /\
      P.fma 0x3fefffffffffffff#64 0x0000000000000001#64 0x8000000000000001#64 = zeroBits true /\
      P.directedMul 0x3fefffffffffffff#64 0x0000000000000001#64 =
        (zeroBits false, 0x0000000000000001#64)) /\
    (P.directedSqrt (zeroBits true) = (0x8000000000000001#64, zeroBits true) /\
      P.directedDiv 0x3ff0000000000000#64 (zeroBits false) =
        (0x7fefffffffffffff#64, infBits false) /\
      binary64.div .down (ofBits 0x3ff0000000000000#64) (.zero false) = .inf false) /\
    (P.sumCorner 0xfca8000000000000#64 0x7fefffffffffffff#64 = true /\
      P.directedAdd 0xfca8000000000000#64 0x7fefffffffffffff#64 =
        (0x7feffffffffffffd#64, 0x7fefffffffffffff#64) /\
      binary64.add .down (ofBits 0xfca8000000000000#64) (ofBits 0x7fefffffffffffff#64) =
        ofBits 0x7feffffffffffffd#64 /\
      binary64.add .up (ofBits 0xfca8000000000000#64) (ofBits 0x7fefffffffffffff#64) =
        ofBits 0x7feffffffffffffe#64)) /\
  (Interval.add binary64.directed (Interval.mk 1 2) (Interval.mk 3 4) = Interval.mk 4 6 /\
    Interval.add binary64.directed (Interval.mk 1 1)
        (Interval.mk ((2 : Real) ^ (-53 : Int)) ((2 : Real) ^ (-53 : Int))) =
      Interval.mk 1 (1 + (2 : Real) ^ (-52 : Int)) /\
    Interval.div binary64.directed (Interval.mk 3 3) (Interval.mk 3 3) =
      .value (Interval.mk 1 1) /\
    (forall K : Interval, Interval.recip binary64.directed (Interval.mk 3 3) = .value K ->
      (Interval.mul binary64.directed (Interval.mk 3 3) K).lo < 1) /\
    Interval.div binary64.directed (Interval.mk 1 1)
        (Interval.mk ((2 : Real) ^ (-1074 : Int)) ((2 : Real) ^ (-1074 : Int))) =
      .value (Interval.mk binary64.maxFinite 0)) /\
  (exists R : RoundingPair, R.Outward binary64 /\
    Interval.add R (Interval.mk 1 2) (Interval.mk 3 4) =
      Interval.mk (-binary64.maxFinite) binary64.maxFinite) /\
  (let top : EReal := Top.top
   let bot : EReal := Bot.bot
   let most : EReal := (binary64.maxFinite : EReal)
   let least : EReal := (((2 : Real) ^ (-1074 : Int) : Real) : EReal)
   let R : RoundingPair := binary64.directed
   XInterval.add binary64 R (XInterval.mk most most) (XInterval.mk most most) =
      XInterval.mk most top /\
    XInterval.mul binary64 R (XInterval.mk 0 0) (XInterval.mk 1 top) = XInterval.mk 0 0 /\
    XInterval.div binary64 R (XInterval.mk 1 1) (XInterval.mk least least) =
      .value (XInterval.mk most top) /\
    XInterval.recip binary64 R (XInterval.mk least 1) = .value (XInterval.mk 1 top) /\
    XInterval.recip binary64 R (XInterval.mk 1 top) = .value (XInterval.mk 0 1) /\
    XInterval.recip binary64 R (XInterval.mk 0 top) = .undecided /\
    XInterval.recip binary64 R (XInterval.mk bot top) = .undecided /\
    XInterval.recip binary64 R (XInterval.mk 0 0) = .fault .divisionByZero /\
    XInterval.sqrt binary64 R (XInterval.mk 4 top) = .value (XInterval.mk 2 top) /\
    XInterval.sqrt binary64 R (XInterval.mk bot top) = .undecided /\
    XInterval.sqrt binary64 R (XInterval.mk bot (-1)) = .fault .outsideDomain) /\
  (binary64.publicApply (binary64.add .nearestEven) .nan (binary64.ofValue false 1) =
      .error .outsideDomain /\
    binary64.publicApply (binary64.add .nearestEven)
        (binary64.ofValue false binary64.maxFinite) (binary64.ofValue false binary64.maxFinite) =
      .ok .nonFinite /\
    binary64.publicApply (binary64.add .nearestEven) (binary64.ofValue false 1)
      (binary64.ofValue false 1) = .ok (.value 2))

end Kalyx.Statements.Binary64

end
