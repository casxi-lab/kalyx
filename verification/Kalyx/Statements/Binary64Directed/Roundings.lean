module

public import Kalyx.Statements.Binary64Directed.Code

/-!
# Which roundings the directed helpers return

The refinement statements of `Kalyx.Statements.Binary64Directed.Operations` say that
the five helpers of `src/binary64/directed.rs` follow the algorithms of the
specification, and `Kalyx.Statements.Binary64.DirectedPairs` says of the algorithms
which roundings of the exact result they give. The statement here says the second
of the code itself (`docs/components/binary64/contract.md`, FP-R03).
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64Directed
open Kalyx.Spec.Binary64

namespace Kalyx.Statements.Binary64Directed

/-- The pairs that the five helpers return, under `Primitives.Refines` and the
premises on all six cut functions:

1. `mul`, for every two operands: the product rounded toward negative and toward
   positive infinity;
2. `div`, for every two operands of which the divisor is not a zero: the quotient
   rounded in the same two ways;
3. `sqrt`, for every operand but `-0`: the square root rounded in the same two ways,
   which is NaN for a negative operand;
4. `add`, for finite operands with the values `x` and `y`. Outside the one-step
   corner, `Primitives.sumCorner`, the results are the sum rounded in the two ways
   when `x + y` is not zero, and both are the zero of rounding to nearest when it
   is. In every case, the corner included, `x + y` lies between the results; nothing
   more is stated here in the corner;
5. `sub`, for the same operands: the same of `x - y`, with the corner of the sum of
   the first operand and the negated second one;
6. the corner of the sum does not occur when the magnitudes of `x` and `y` total at
   most `2 ^ 1022`. Since `b` is arbitrary, this covers the corner of `sub` too.

A pair is equal to the two data, so its zeros have the right signs. Sums and
differences with an operand that is not finite are not stated again: `AddRefines` and
`SubRefines` say what they return. That TwoSum is exact is not a premise:
`Kalyx.Statements.Binary64.TwoSumExactHolds` states it for every format. Nothing is
said about the bits of a NaN result. -/
def DirectedCodeRoundings : Prop :=
  forall P : Primitives, P.Refines -> DeliversAdd P -> DeliversMul P -> DeliversDiv P ->
    DeliversSqrt P -> DeliversFma P -> DeliversTwoSum ->
    (forall a b : Datum,
      spec (binary64.directed.mul a b) fun r =>
        PairIs r (binary64.mul .down (datumOf a) (datumOf b))
          (binary64.mul .up (datumOf a) (datumOf b))) /\
    (forall a b : Datum, isZeroBits (bitsOf b) = false ->
      spec (binary64.directed.div a b) fun r =>
        PairIs r (binary64.div .down (datumOf a) (datumOf b))
          (binary64.div .up (datumOf a) (datumOf b))) /\
    (forall a : Datum, Ne (bitsOf a) (zeroBits true) ->
      spec (binary64.directed.sqrt a) fun r =>
        PairIs r (binary64.sqrt .down (datumOf a)) (binary64.sqrt .up (datumOf a))) /\
    (forall (a b : Datum) (x y : Real),
      (datumOf a).toReal = some x -> (datumOf b).toReal = some y ->
      spec (binary64.directed.add a b) (fun r =>
        (P.sumCorner (bitsOf a) (bitsOf b) = false -> Ne (x + y) 0 ->
          PairIs r (binary64.add .down (datumOf a) (datumOf b))
            (binary64.add .up (datumOf a) (datumOf b))) /\
        (P.sumCorner (bitsOf a) (bitsOf b) = false -> x + y = 0 ->
          PairIs r (binary64.add .nearestEven (datumOf a) (datumOf b))
            (binary64.add .nearestEven (datumOf a) (datumOf b))) /\
        Encloses r (x + y)) /\
      spec (binary64.directed.sub a b) (fun r =>
        (P.sumCorner (bitsOf a) (negateBits (bitsOf b)) = false -> Ne (x - y) 0 ->
          PairIs r (binary64.sub .down (datumOf a) (datumOf b))
            (binary64.sub .up (datumOf a) (datumOf b))) /\
        (P.sumCorner (bitsOf a) (negateBits (bitsOf b)) = false -> x - y = 0 ->
          PairIs r (binary64.sub .nearestEven (datumOf a) (datumOf b))
            (binary64.sub .nearestEven (datumOf a) (datumOf b))) /\
        Encloses r (x - y)) /\
      (|x| + |y| <= (2 : Real) ^ (1022 : Int) -> P.sumCorner (bitsOf a) (bitsOf b) = false))

end Kalyx.Statements.Binary64Directed

end
