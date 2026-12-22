module

public import Kalyx.Spec.Binary64.Directed

/-!
# Statements about neighbours and directed rounding

Registered statements about the neighbours of a datum and the roundings toward
negative and positive infinity that the scalar path computes from rounding to
nearest (`docs/components/binary64/contract.md`, FP-R03):

* `NeighbourSteps`: the neighbours on the reals, on the data and on patterns;
* `DirectedRoundingFromNearest`: why the sign of the error of a rounding to
  nearest determines the directed roundings, for every format;
* `DirectedPairs`: the five directed helpers on patterns return exactly the
  directed roundings of the exact result, under the primitive agreement
  `Primitives.Refines`.

They cover every pattern. Each clause that leaves operands out names them: the
helpers leave out a zero divisor and the square root of `-0`, which the interval
operations never pass, and a sum in the one-step corner of `TwoSum`, for which
only enclosure is stated.
-/

@[expose] public section

namespace Kalyx.Statements.Binary64

open Kalyx.Spec.Binary64

/-- Neighbours (`FP-R03`):
1. on the reals, `succVal x` is the least representable value above `x` and
   `predVal x` the greatest one below it, mirror images of each other, inverse
   to each other on representable values, and `2 ^ qmin` and `-2 ^ qmin` at zero;
2. one ulp above a representable value other than `maxFinite` is representable;
3. on data, `succ` is the least datum above and `pred` the greatest one below,
   in the IEEE order, for every datum but NaN and the infinity on that side;
4. the values of `succ` and `pred` at finite data, zeros, both ends of the
   finite range, the infinities and NaN, and the sign of a zero that a step
   toward zero reaches;
5. `pred` undoes `succ` except at `-0` and `+inf`, `succ` undoes `pred` except at
   `+0` and `-inf`, and negation exchanges them;
6. on patterns, `nextUpBits` and `nextDownBits` decode to `succ` and `pred` for
   every pattern; a NaN pattern is returned as it is, both zeros step to the
   smallest subnormal patterns, and every other finite pattern steps by one,
   away from zero in the direction of its sign and toward zero otherwise. -/
def NeighbourSteps : Prop :=
  (forall (F : Format) (x : Real),
    (x < F.maxFinite ->
      F.repr (F.succVal x) /\ x < F.succVal x /\
      forall f : Real, F.repr f -> x < f -> F.succVal x <= f) /\
    (-F.maxFinite < x ->
      F.repr (F.predVal x) /\ F.predVal x < x /\
      forall f : Real, F.repr f -> f < x -> f <= F.predVal x) /\
    (-F.maxFinite < x -> F.succVal (-x) = -F.predVal x) /\
    (F.repr x -> x < F.maxFinite -> F.predVal (F.succVal x) = x) /\
    (F.repr x -> -F.maxFinite < x -> F.succVal (F.predVal x) = x)) /\
  (forall F : Format,
    F.succVal 0 = (2 : Real) ^ F.qmin /\ F.predVal 0 = -(2 : Real) ^ F.qmin) /\
  (forall (F : Format) (f : Real), F.repr f ->
    (Ne f F.maxFinite -> F.repr (f + F.ulp f)) /\
    (Ne f (-F.maxFinite) -> F.repr (f - F.ulp f)) /\
    F.ulp F.maxFinite = (2 : Real) ^ F.qmax) /\
  (forall (F : Format) (a : Fp F), Ne a .nan ->
    (Ne a (.inf false) -> a.lt a.succ) /\ (Ne a (.inf true) -> a.pred.lt a)) /\
  (forall (F : Format) (a b : Fp F), a.lt b -> a.succ.le b /\ a.le b.pred) /\
  (forall (F : Format) (a : Fp F) (x : Real), a.toReal = some x ->
    (x < F.maxFinite -> a.succ.toReal = some (F.succVal x)) /\
    (F.maxFinite <= x -> a.succ = .inf false) /\
    (-F.maxFinite < x -> a.pred.toReal = some (F.predVal x)) /\
    (x <= -F.maxFinite -> a.pred = .inf true) /\
    (x < 0 -> F.succVal x = 0 -> a.succ = .zero true) /\
    (0 < x -> F.predVal x = 0 -> a.pred = .zero false)) /\
  (forall F : Format,
    (Fp.inf false : Fp F).succ = .inf false /\ (Fp.inf true : Fp F).pred = .inf true /\
    (Fp.inf true : Fp F).succ.toReal = some (-F.maxFinite) /\
    (Fp.inf false : Fp F).pred.toReal = some F.maxFinite /\
    (Fp.nan : Fp F).succ = .nan /\ (Fp.nan : Fp F).pred = .nan) /\
  (forall (F : Format) (a : Fp F),
    (Ne a (.zero true) -> Ne a (.inf false) -> a.succ.pred = a) /\
    (Ne a (.zero false) -> Ne a (.inf true) -> a.pred.succ = a) /\
    a.neg.neg = a /\ a.neg.succ = a.pred.neg /\ a.neg.pred = a.succ.neg) /\
  (forall w : BitVec 64,
    ofBits (nextUpBits w) = (ofBits w).succ /\
    ofBits (nextDownBits w) = (ofBits w).pred /\
    (isNanBits w = true -> nextUpBits w = w /\ nextDownBits w = w) /\
    (isZeroBits w = true ->
      nextUpBits w = 0x0000000000000001#64 /\ nextDownBits w = 0x8000000000000001#64) /\
    (isFiniteBits w = true -> isZeroBits w = false ->
      nextUpBits w = (if signBit w then w - 1#64 else w + 1#64) /\
      nextDownBits w = (if signBit w then w + 1#64 else w - 1#64)))

/-- Directed rounding from rounding to nearest (`FP-R03`), for every format:
1. a rounding to nearest has the sign of the rounded real, also where it
   underflows to a zero;
2. where the rounding to nearest `s` of a nonzero real `x` is finite, the
   rounding toward negative infinity is the predecessor of `s` when `x < s` and
   `s` otherwise, and the rounding toward positive infinity is the successor of
   `s` when `s < x` and `s` otherwise;
3. where it overflows, the rounding toward the other side is the finite datum of
   largest magnitude;
4. a step from `s` without a test still encloses `x`, which is what the
   one-step corner of a sum relies on;
5. between zero and `2 ^ qmin` the directed roundings are `0` and `2 ^ qmin`, and
   the rounding to nearest is decided at the midpoint;
6. the sign bits of the two oriented fused residuals of a product, of a quotient
   by a positive divisor and of the square root of a datum with a clear sign bit
   tell on which side of `s` the exact result lies, also where a residual
   underflows to a zero;
7. so does the sign of the error of `TwoSum`, where that is exact;
8. with an infinite operand every rounding direction delivers the same datum. -/
def DirectedRoundingFromNearest : Prop :=
  (forall (F : Format) (x : Real),
    (F.round .nearestEven x).negative = (open Classical in decide (x < 0))) /\
  (forall (F : Format) (x s : Real), Ne x 0 -> (F.round .nearestEven x).toReal = some s ->
    open Classical in
    F.round .down x =
      (if x < s then (F.round .nearestEven x).pred else F.round .nearestEven x) /\
    F.round .up x =
      (if s < x then (F.round .nearestEven x).succ else F.round .nearestEven x)) /\
  (forall (F : Format) (x : Real),
    (F.round .nearestEven x = .inf false ->
      (F.round .down x).toReal = some F.maxFinite /\ F.round .up x = .inf false) /\
    (F.round .nearestEven x = .inf true ->
      F.round .down x = .inf true /\ (F.round .up x).toReal = some (-F.maxFinite))) /\
  (forall (F : Format) (x s : Real), (F.round .nearestEven x).toReal = some s ->
    (exists u : EReal, (F.round .nearestEven x).pred.toEReal = some u /\ u <= (x : EReal)) /\
    (exists u : EReal, (F.round .nearestEven x).succ.toEReal = some u /\ (x : EReal) <= u)) /\
  (forall (F : Format) (x : Real),
    (0 <= x -> x < (2 : Real) ^ F.qmin -> F.down x = 0) /\
    (0 < x -> x <= (2 : Real) ^ F.qmin ->
      F.up x = (2 : Real) ^ F.qmin /\
      (x < (2 : Real) ^ F.qmin / 2 -> F.nearest x = 0) /\
      ((2 : Real) ^ F.qmin / 2 < x -> F.nearest x = (2 : Real) ^ F.qmin))) /\
  (forall (F : Format) (a b : Fp F) (x y s : Real),
    a.toReal = some x -> b.toReal = some y ->
    (F.mul .nearestEven a b).toReal = some s ->
    ((F.fma .nearestEven a b (F.mul .nearestEven a b).neg).negative = true <-> x * y < s) /\
    ((F.fma .nearestEven a.neg b (F.mul .nearestEven a b)).negative = true <-> s < x * y)) /\
  (forall (F : Format) (a b : Fp F) (x y s : Real),
    a.toReal = some x -> b.toReal = some y -> 0 < y ->
    (F.div .nearestEven a b).toReal = some s ->
    ((F.fma .nearestEven (F.div .nearestEven a b).neg b a).negative = true <-> x / y < s) /\
    ((F.fma .nearestEven (F.div .nearestEven a b) b a.neg).negative = true <-> s < x / y)) /\
  (forall (F : Format) (a : Fp F) (x s : Real),
    a.toReal = some x -> a.negative = false ->
    (F.sqrt .nearestEven a).toReal = some s ->
    ((F.fma .nearestEven (F.sqrt .nearestEven a).neg (F.sqrt .nearestEven a) a).negative = true <->
      Real.sqrt x < s) /\
    ((F.fma .nearestEven (F.sqrt .nearestEven a) (F.sqrt .nearestEven a) a.neg).negative = true <->
      s < Real.sqrt x)) /\
  (forall (F : Format) (_ : F.TwoSumExact) (a b : Fp F) (x y s t : Real),
    a.toReal = some x -> b.toReal = some y ->
    (F.twoSum a b).1.toReal = some s -> (F.twoSum a b).2.toReal = some t ->
    (t < 0 <-> x + y < s) /\ (0 < t <-> s < x + y)) /\
  (forall (F : Format) (m m' : Mode) (n : Bool) (b : Fp F),
    F.add m (.inf n) b = F.add m' (.inf n) b /\ F.add m b (.inf n) = F.add m' b (.inf n) /\
    F.mul m (.inf n) b = F.mul m' (.inf n) b /\ F.mul m b (.inf n) = F.mul m' b (.inf n) /\
    F.div m (.inf n) b = F.div m' (.inf n) b /\ F.div m b (.inf n) = F.div m' b (.inf n) /\
    F.sqrt m (.inf n) = F.sqrt m' (.inf n))

/-- The directed helpers on patterns (`FP-R03`), for every provider that agrees
with the primitives. A pair is equal to the data `RD` and `RU` of the exact
result, so its zeros have the right signs, a NaN operand gives NaN and an
infinite operand its exact result:
1. products, for every pair of patterns, `0 * inf` included, which gives NaN;
2. quotients, for every divisor but a zero;
3. square roots, for every operand but `-0`; a negative one gives NaN;
4. sums and differences outside the one-step corner, given that `TwoSum` is
   exact, whenever the exact result is not zero; where it is zero both ends are
   the zero of the rounding to nearest, whatever sign `RD` gives it;
5. every finite sum and difference, in the corner as well, lies between the two
   results. Nothing more is stated in the corner, where each end may be one
   neighbour wider than the directed rounding;
6. the corner needs large operands: it does not occur when their magnitudes
   total at most `2 ^ 1022`. -/
def DirectedPairs : Prop :=
  forall P : Primitives, P.Refines ->
    (forall a b : BitVec 64,
      ofBits (P.directedMul a b).1 = binary64.mul .down (ofBits a) (ofBits b) /\
      ofBits (P.directedMul a b).2 = binary64.mul .up (ofBits a) (ofBits b)) /\
    (forall a b : BitVec 64, isZeroBits b = false ->
      ofBits (P.directedDiv a b).1 = binary64.div .down (ofBits a) (ofBits b) /\
      ofBits (P.directedDiv a b).2 = binary64.div .up (ofBits a) (ofBits b)) /\
    (forall a : BitVec 64, Ne a (zeroBits true) ->
      ofBits (P.directedSqrt a).1 = binary64.sqrt .down (ofBits a) /\
      ofBits (P.directedSqrt a).2 = binary64.sqrt .up (ofBits a)) /\
    (binary64.TwoSumExact -> forall a b : BitVec 64, P.sumCorner a b = false ->
      ((forall x y : Real, (ofBits a).toReal = some x -> (ofBits b).toReal = some y ->
          Ne (x + y) 0) ->
        ofBits (P.directedAdd a b).1 = binary64.add .down (ofBits a) (ofBits b) /\
        ofBits (P.directedAdd a b).2 = binary64.add .up (ofBits a) (ofBits b)) /\
      (forall x y : Real, (ofBits a).toReal = some x -> (ofBits b).toReal = some y ->
        x + y = 0 ->
        ofBits (P.directedAdd a b).1 = binary64.add .nearestEven (ofBits a) (ofBits b) /\
        ofBits (P.directedAdd a b).2 = binary64.add .nearestEven (ofBits a) (ofBits b))) /\
    (binary64.TwoSumExact -> forall a b : BitVec 64, P.sumCorner a (negateBits b) = false ->
      ((forall x y : Real, (ofBits a).toReal = some x -> (ofBits b).toReal = some y ->
          Ne (x - y) 0) ->
        ofBits (P.directedSub a b).1 = binary64.sub .down (ofBits a) (ofBits b) /\
        ofBits (P.directedSub a b).2 = binary64.sub .up (ofBits a) (ofBits b)) /\
      (forall x y : Real, (ofBits a).toReal = some x -> (ofBits b).toReal = some y ->
        x - y = 0 ->
        ofBits (P.directedSub a b).1 = binary64.sub .nearestEven (ofBits a) (ofBits b) /\
        ofBits (P.directedSub a b).2 = binary64.sub .nearestEven (ofBits a) (ofBits b))) /\
    (binary64.TwoSumExact -> forall (a b : BitVec 64) (x y : Real),
      (ofBits a).toReal = some x -> (ofBits b).toReal = some y ->
      (exists u v : EReal,
        (ofBits (P.directedAdd a b).1).toEReal = some u /\
        (ofBits (P.directedAdd a b).2).toEReal = some v /\
        u <= ((x + y : Real) : EReal) /\ ((x + y : Real) : EReal) <= v) /\
      (exists u v : EReal,
        (ofBits (P.directedSub a b).1).toEReal = some u /\
        (ofBits (P.directedSub a b).2).toEReal = some v /\
        u <= ((x - y : Real) : EReal) /\ ((x - y : Real) : EReal) <= v)) /\
    (forall (a b : BitVec 64) (x y : Real),
      (ofBits a).toReal = some x -> (ofBits b).toReal = some y ->
      |x| + |y| <= (2 : Real) ^ (1022 : Int) -> P.sumCorner a b = false)

end Kalyx.Statements.Binary64

end
