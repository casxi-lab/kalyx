module

public import Kalyx.Spec.Binary64.IntervalBits

/-!
# Statements about outward-rounded intervals

Registered statements about the enclosures of the binary64 scalar path
(`docs/components/binary64/contract.md`, FP-R08):

* `BoundedIntervalOperations`: intervals with real endpoints, where no endpoint
  leaves the finite range;
* `ExtendedIntervalOperations`: intervals with unbounded sides and overflow, the
  outcomes of the partial operations and the selection of candidates by sign;
* `IntervalRepresentation`: the representation invariant, the constructor and
  the preservation of the invariant by every operation;
* `IntervalInclusion`: the true result lies in the computed interval, for every
  operation on stored intervals;
* `IntervalEndpoints`: the computed endpoints are the directed roundings of the
  exact endpoints, which `ExtendedIntervalOperations` shows to be the infimum and
  the supremum of the exact results. So no interval of the format that encloses
  these results is narrower.

The last two speak of the operations on patterns under the primitive agreement
`Primitives.Refines`. Operands are stored intervals, which satisfy the
representation invariant; a NaN endpoint, an infinity that points inward and a
reversed pair are excluded where an interval is constructed.
-/

@[expose] public section

namespace Kalyx.Statements.Binary64

open Kalyx.Spec.Binary64

/-- Intervals with real endpoints (`FP-R08`), for every rounding pair that is
outward in the finite range:
1. the format's own directed roundings are such a pair;
2. inclusion for addition, subtraction and multiplication, where the exact
   endpoints lie in the finite range;
3. for proper operands the least and the greatest endpoint product are attained,
   so they are the exact range, and selecting before rounding is the same as
   rounding before selecting;
4. the reciprocal is a value exactly for a proper interval that excludes zero,
   `DivisionByZero` exactly for `[0, 0]`, undecided exactly for every other
   interval around zero, `InvalidInterval` exactly for a reversed pair, and
   nothing else; division has the same outcomes in the divisor;
5. inclusion for the reciprocal and for division, and the extreme endpoint
   quotients are attained;
6. the square root is a value exactly for a proper interval of nonnegative
   reals, `OutsideDomain` exactly for a proper interval of negative ones,
   undecided exactly where the interval straddles zero, `InvalidInterval`
   exactly for a reversed pair; and it includes the exact root;
7. the zero test answers `nonzero` exactly when zero is excluded and `zero`
   exactly for `[0, 0]`, and it is sound for every enclosed real. -/
def BoundedIntervalOperations : Prop :=
  (forall F : Format, F.directed.Outward F) /\
  (forall (F : Format) (R : RoundingPair), R.Outward F -> forall (I J : Interval) (x y : Real),
    I.Contains x -> J.Contains y ->
    (-F.maxFinite <= I.lo + J.lo -> I.hi + J.hi <= F.maxFinite ->
      (Interval.add R I J).Contains (x + y)) /\
    (-F.maxFinite <= I.lo - J.hi -> I.hi - J.lo <= F.maxFinite ->
      (Interval.sub R I J).Contains (x - y)) /\
    (-F.maxFinite <= Interval.mulLo I J -> Interval.mulHi I J <= F.maxFinite ->
      (Interval.mul R I J).Contains (x * y)) /\
    (forall K : Interval, Interval.recip R J = .value K ->
      -F.maxFinite <= 1 / J.hi -> 1 / J.lo <= F.maxFinite -> K.Contains (1 / y)) /\
    (forall K : Interval, Interval.div R I J = .value K ->
      -F.maxFinite <= Interval.divLo I J -> Interval.divHi I J <= F.maxFinite ->
      K.Contains (x / y)) /\
    (forall K : Interval, Interval.sqrt R I = .value K ->
      Real.sqrt I.hi <= F.maxFinite -> K.Contains (Real.sqrt x))) /\
  (forall I J : Interval, I.lo <= I.hi -> J.lo <= J.hi ->
    (forall x y : Real, I.Contains x -> J.Contains y ->
      Interval.mulLo I J <= x * y /\ x * y <= Interval.mulHi I J) /\
    (exists x y : Real, I.Contains x /\ J.Contains y /\ x * y = Interval.mulLo I J) /\
    (exists x y : Real, I.Contains x /\ J.Contains y /\ x * y = Interval.mulHi I J) /\
    (0 < J.lo \/ J.hi < 0 ->
      (forall x y : Real, I.Contains x -> J.Contains y ->
        Ne y 0 /\ Interval.divLo I J <= x / y /\ x / y <= Interval.divHi I J) /\
      (exists x y : Real, I.Contains x /\ J.Contains y /\ x / y = Interval.divLo I J) /\
      (exists x y : Real, I.Contains x /\ J.Contains y /\ x / y = Interval.divHi I J))) /\
  (forall (F : Format) (I J : Interval),
    (forall c : Real, c = I.lo * J.lo \/ c = I.lo * J.hi \/ c = I.hi * J.lo \/ c = I.hi * J.hi ->
      -F.maxFinite <= c /\ c <= F.maxFinite) ->
    Interval.mul F.directed I J =
      Interval.mk
        (min (min (F.down (I.lo * J.lo)) (F.down (I.lo * J.hi)))
          (min (F.down (I.hi * J.lo)) (F.down (I.hi * J.hi))))
        (max (max (F.up (I.lo * J.lo)) (F.up (I.lo * J.hi)))
          (max (F.up (I.hi * J.lo)) (F.up (I.hi * J.hi))))) /\
  (forall (R : RoundingPair) (I J K : Interval),
    (Interval.recip R J = .value K <->
      J.lo <= J.hi /\ (0 < J.lo \/ J.hi < 0) /\
      K = Interval.mk (R.rd (1 / J.hi)) (R.ru (1 / J.lo))) /\
    (Interval.recip R J = .fault .divisionByZero <-> J.lo = 0 /\ J.hi = 0) /\
    (Interval.recip R J = .undecided <-> J.lo <= 0 /\ 0 <= J.hi /\ Not (J.lo = 0 /\ J.hi = 0)) /\
    (Interval.recip R J = .fault .invalidInterval <-> J.hi < J.lo) /\
    Ne (Interval.recip R J) (.fault .outsideDomain) /\
    (Interval.div R I J = .value K <->
      J.lo <= J.hi /\ (0 < J.lo \/ J.hi < 0) /\
      K = Interval.mk (R.rd (Interval.divLo I J)) (R.ru (Interval.divHi I J))) /\
    (forall k : ScalarFault,
      Interval.div R I J = .fault k <-> Interval.recip R J = .fault k) /\
    (Interval.div R I J = .undecided <-> Interval.recip R J = .undecided)) /\
  (forall (R : RoundingPair) (I K : Interval),
    (Interval.sqrt R I = .value K <->
      I.lo <= I.hi /\ 0 <= I.lo /\
      K = Interval.mk (R.rd (Real.sqrt I.lo)) (R.ru (Real.sqrt I.hi))) /\
    (Interval.sqrt R I = .fault .outsideDomain <-> I.lo <= I.hi /\ I.hi < 0) /\
    (Interval.sqrt R I = .undecided <-> I.lo < 0 /\ 0 <= I.hi) /\
    (Interval.sqrt R I = .fault .invalidInterval <-> I.hi < I.lo) /\
    Ne (Interval.sqrt R I) (.fault .divisionByZero)) /\
  (forall I : Interval,
    (I.isZero = .nonzero <-> 0 < I.lo \/ I.hi < 0) /\
    (I.isZero = .zero <-> I.lo = 0 /\ I.hi = 0) /\
    (forall x : Real, I.Contains x -> I.isZero.Sound (x = 0)))

/-- Intervals with extended endpoints (`FP-R08`):
1. the valid intervals are exactly those that enclose a real;
2. rounding an exact endpoint outward never moves it inward, and with the
   format's roundings it is the datum `Format.round .down` or `.up`, overflow to
   an unbounded side included;
3. negation is exact, an involution and keeps validity;
4. the zero test of a valid interval, unbounded or not, answers `nonzero`
   exactly when zero is not enclosed, `zero` exactly when nothing but zero is,
   and is undecided exactly when zero and another real are enclosed;
5. inclusion for every operation, without a hypothesis on the range;
6. for valid operands the exact endpoints that an operation rounds are the
   infimum and the supremum of its exact results over the enclosed reals: the
   sums and the differences of endpoints, the least and the greatest endpoint
   product with `0 * inf = 0`, the least and the greatest endpoint quotient for a
   divisor that excludes zero, and the square roots of the endpoints for an
   operand without negative reals;
7. the products and quotients that the signs of the operands select are these
   extreme candidates;
8. the reciprocal and division of a valid divisor, also of an unbounded one, are
   a value, `DivisionByZero` or undecided exactly as the zero test answers, and
   the reciprocal is the quotient of `[1, 1]`;
9. the square root of a valid interval, also of an unbounded one, is a value
   exactly when no enclosed real is negative, `OutsideDomain` exactly when all
   are, and undecided exactly when some are and some are not;
10. where no exact endpoint leaves the finite range, the operations are those on
    real endpoints. -/
def ExtendedIntervalOperations : Prop :=
  (forall X : XInterval, X.Valid <-> exists x : Real, X.Contains x) /\
  (forall (F : Format) (R : RoundingPair), R.Outward F -> forall u : EReal,
    XInterval.rd F R u <= u /\ u <= XInterval.ru F R u) /\
  (forall (F : Format) (x : Real),
    (F.round .down x).toEReal = some (XInterval.rd F F.directed (x : EReal)) /\
    (F.round .up x).toEReal = some (XInterval.ru F F.directed (x : EReal))) /\
  (forall X : XInterval,
    (forall x : Real, X.neg.Contains (-x) <-> X.Contains x) /\
    X.neg.neg = X /\ (X.neg.Valid <-> X.Valid)) /\
  (forall X : XInterval, X.Valid ->
    (X.isZero = .nonzero <-> Not (X.Contains 0)) /\
    (X.isZero = .zero <-> forall x : Real, X.Contains x <-> x = 0) /\
    (X.isZero = .undecided () <->
      X.Contains 0 /\ exists x : Real, X.Contains x /\ Ne x 0)) /\
  (forall (F : Format) (R : RoundingPair), R.Outward F -> forall (X Y : XInterval) (x y : Real),
    X.Contains x -> Y.Contains y ->
    (XInterval.add F R X Y).Contains (x + y) /\
    (XInterval.sub F R X Y).Contains (x - y) /\
    (XInterval.mul F R X Y).Contains (x * y) /\
    (forall K : XInterval, XInterval.recip F R Y = .value K -> Ne y 0 /\ K.Contains (1 / y)) /\
    (forall K : XInterval, XInterval.div F R X Y = .value K -> Ne y 0 /\ K.Contains (x / y)) /\
    (forall K : XInterval, XInterval.sqrt F R X = .value K ->
      0 <= x /\ K.Contains (Real.sqrt x))) /\
  (forall X Y : XInterval, X.Valid -> Y.Valid ->
    (XInterval.mk (X.lo + Y.lo) (X.hi + Y.hi)).IsHull
      (fun z => exists x y : Real, X.Contains x /\ Y.Contains y /\ z = x + y) /\
    (XInterval.mk (X.lo - Y.hi) (X.hi - Y.lo)).IsHull
      (fun z => exists x y : Real, X.Contains x /\ Y.Contains y /\ z = x - y) /\
    (XInterval.mulRange X Y).IsHull
      (fun z => exists x y : Real, X.Contains x /\ Y.Contains y /\ z = x * y) /\
    XInterval.mulSelected X Y = XInterval.mulRange X Y /\
    (Not (Y.Contains 0) ->
      (XInterval.divRange X Y).IsHull
        (fun z => exists x y : Real, X.Contains x /\ Y.Contains y /\ z = x / y) /\
      XInterval.divSelected X Y = XInterval.divRange X Y) /\
    ((forall x : Real, X.Contains x -> 0 <= x) ->
      (XInterval.mk (XInterval.sqrtEndpoint X.lo) (XInterval.sqrtEndpoint X.hi)).IsHull
        (fun z => exists x : Real, X.Contains x /\ z = Real.sqrt x))) /\
  (forall (F : Format) (R : RoundingPair) (X Y : XInterval), Y.Valid ->
    (XInterval.div F R X Y = .fault .divisionByZero <-> Y.isZero = .zero) /\
    (XInterval.div F R X Y = .undecided <-> Y.isZero = .undecided ()) /\
    (Y.isZero = .nonzero ->
      XInterval.div F R X Y = .value (XInterval.outward F R (XInterval.divRange X Y))) /\
    XInterval.recip F R Y = XInterval.div F R XInterval.one Y) /\
  (forall (F : Format) (R : RoundingPair) (X : XInterval), X.Valid ->
    (XInterval.sqrt F R X = .fault .outsideDomain <-> forall x : Real, X.Contains x -> x < 0) /\
    (XInterval.sqrt F R X = .undecided <->
      (exists x : Real, X.Contains x /\ x < 0) /\ exists x : Real, X.Contains x /\ 0 <= x) /\
    ((forall x : Real, X.Contains x -> 0 <= x) ->
      XInterval.sqrt F R X = .value (XInterval.outward F R
        (XInterval.mk (XInterval.sqrtEndpoint X.lo) (XInterval.sqrtEndpoint X.hi))))) /\
  (forall (F : Format) (R : RoundingPair) (I J : Interval),
    (forall x : Real, (XInterval.ofInterval I).Contains x <-> I.Contains x) /\
    ((XInterval.ofInterval I).Valid <-> I.lo <= I.hi) /\
    (XInterval.ofInterval I).isZero = I.isZero /\
    (-F.maxFinite <= I.lo + J.lo -> I.hi + J.hi <= F.maxFinite ->
      XInterval.add F R (XInterval.ofInterval I) (XInterval.ofInterval J) =
        XInterval.ofInterval (Interval.add R I J)) /\
    (-F.maxFinite <= I.lo - J.hi -> I.hi - J.lo <= F.maxFinite ->
      XInterval.sub F R (XInterval.ofInterval I) (XInterval.ofInterval J) =
        XInterval.ofInterval (Interval.sub R I J)) /\
    (-F.maxFinite <= Interval.mulLo I J -> Interval.mulHi I J <= F.maxFinite ->
      XInterval.mul F R (XInterval.ofInterval I) (XInterval.ofInterval J) =
        XInterval.ofInterval (Interval.mul R I J)) /\
    (forall K : Interval, Interval.div R I J = .value K ->
      -F.maxFinite <= Interval.divLo I J -> Interval.divHi I J <= F.maxFinite ->
      XInterval.div F R (XInterval.ofInterval I) (XInterval.ofInterval J) =
        .value (XInterval.ofInterval K)) /\
    (forall K : Interval, Interval.recip R J = .value K ->
      -F.maxFinite <= 1 / J.hi -> 1 / J.lo <= F.maxFinite ->
      XInterval.recip F R (XInterval.ofInterval J) = .value (XInterval.ofInterval K)) /\
    (forall K : Interval, Interval.sqrt R I = .value K -> Real.sqrt I.hi <= F.maxFinite ->
      XInterval.sqrt F R (XInterval.ofInterval I) = .value (XInterval.ofInterval K)))

/-- The representation of stored intervals (`FP-R08`):
1. the invariant says exactly that the endpoints read as a valid interval and
   that neither is `-0`; so a stored interval always encloses a real;
2. the constructor reports `OutsideDomain` exactly for a NaN endpoint, or for
   ordered endpoints with an infinity that points inward; `InvalidInterval`
   exactly when the upper endpoint is below the lower one; never
   `DivisionByZero`; and succeeds for every other pair;
3. a constructed interval satisfies the invariant and encloses exactly the reals
   between the two given endpoints, so storing a zero as `+0` loses nothing; and
   every stored interval is constructed from its own endpoints;
4. negation, and under the primitive agreement every other operation, returns an
   interval that satisfies the invariant; sums and differences use that `TwoSum`
   is exact. So no operation can meet a reversed pair. -/
def IntervalRepresentation : Prop :=
  (forall I : IntervalBits,
    (I.isValid = true <->
      (exists X : XInterval, I.Denotes X /\ X.Valid) /\
      Ne I.lower (zeroBits true) /\ Ne I.upper (zeroBits true)) /\
    (I.isValid = true -> exists x : Real, I.Contains x)) /\
  (forall l u : BitVec 64,
    (newInterval l u = .error .outsideDomain <->
      ofBits l = .nan \/ ofBits u = .nan \/
      ((ofBits l).le (ofBits u) /\ (ofBits l = .inf false \/ ofBits u = .inf true))) /\
    (newInterval l u = .error .invalidInterval <-> (ofBits u).lt (ofBits l)) /\
    Ne (newInterval l u) (.error .divisionByZero) /\
    ((ofBits l).le (ofBits u) -> Ne (ofBits l) (.inf false) -> Ne (ofBits u) (.inf true) ->
      newInterval l u = .ok (intervalEndpoints l u))) /\
  (forall (l u : BitVec 64) (I : IntervalBits), newInterval l u = .ok I ->
    I.isValid = true /\
    (forall x : Real, I.Contains x <-> (IntervalBits.mk l u).Contains x)) /\
  (forall I : IntervalBits, I.isValid = true -> newInterval I.lower I.upper = .ok I) /\
  (forall I : IntervalBits, I.isValid = true -> (intervalNegate I).isValid = true) /\
  (forall P : Primitives, P.Refines ->
    forall I J : IntervalBits, I.isValid = true -> J.isValid = true ->
      (binary64.TwoSumExact ->
        (P.intervalAdd I J).isValid = true /\ (P.intervalSub I J).isValid = true) /\
      (P.intervalMul I J).isValid = true /\
      (forall K : IntervalBits, P.intervalRecip J = .value K -> K.isValid = true) /\
      (forall K : IntervalBits, P.intervalDiv I J = .value K -> K.isValid = true) /\
      (forall K : IntervalBits, P.intervalSqrt I = .value K -> K.isValid = true))

/-- Inclusion (`FP-R08`), the property that an enclosure is for. For stored
operands and all reals that they enclose, bounded or unbounded, with overflow
and with a sum in the one-step corner of `TwoSum`, the exact result lies in the
computed interval. A partial operation that returns a value is defined at every
enclosed real, and one that returns a fault is defined at none. Sums and
differences use that `TwoSum` is exact, the other operations do not. -/
def IntervalInclusion : Prop :=
  (forall (I : IntervalBits) (x : Real), I.isValid = true -> I.Contains x ->
    (intervalNegate I).Contains (-x) /\ (intervalIsZero I).Sound (x = 0)) /\
  (forall P : Primitives, P.Refines ->
    forall (I J : IntervalBits) (x y : Real), I.isValid = true -> J.isValid = true ->
      I.Contains x -> J.Contains y ->
      (binary64.TwoSumExact ->
        (P.intervalAdd I J).Contains (x + y) /\ (P.intervalSub I J).Contains (x - y)) /\
      (P.intervalMul I J).Contains (x * y) /\
      (forall K : IntervalBits, P.intervalRecip J = .value K ->
        Ne y 0 /\ K.Contains (1 / y)) /\
      (forall K : IntervalBits, P.intervalDiv I J = .value K ->
        Ne y 0 /\ K.Contains (x / y)) /\
      (forall K : IntervalBits, P.intervalSqrt I = .value K ->
        0 <= x /\ K.Contains (Real.sqrt x)) /\
      (forall k : ScalarFault, P.intervalRecip J = .fault k \/ P.intervalDiv I J = .fault k ->
        k = .divisionByZero /\ y = 0) /\
      (forall k : ScalarFault, P.intervalSqrt I = .fault k -> k = .outsideDomain /\ x < 0))

/-- The computed endpoints (`FP-R08`). Reading the stored operands as `X` and
`Y`, an operation on patterns returns the interval of the exact operation with
the directed roundings of binary64, and a partial operation has its outcome:
1. negation and the zero test are exact;
2. products, reciprocals, quotients and square roots, for all stored operands;
3. each endpoint of a sum or a difference whose own directed sum is outside the
   one-step corner. In the corner only `IntervalInclusion` is stated. -/
def IntervalEndpoints : Prop :=
  (forall (I : IntervalBits) (X : XInterval), I.isValid = true -> I.Denotes X ->
    (intervalNegate I).Denotes X.neg /\ intervalIsZero I = X.isZero) /\
  (forall P : Primitives, P.Refines ->
    forall (I J : IntervalBits) (X Y : XInterval), I.isValid = true -> J.isValid = true ->
      I.Denotes X -> J.Denotes Y ->
      (P.intervalMul I J).Denotes (XInterval.mul binary64 binary64.directed X Y) /\
      (P.intervalRecip J).Agrees IntervalBits.Denotes
        (XInterval.recip binary64 binary64.directed Y) /\
      (P.intervalDiv I J).Agrees IntervalBits.Denotes
        (XInterval.div binary64 binary64.directed X Y) /\
      (P.intervalSqrt I).Agrees IntervalBits.Denotes
        (XInterval.sqrt binary64 binary64.directed X) /\
      (binary64.TwoSumExact ->
        (P.sumCorner I.lower J.lower = false ->
          (ofBits (P.intervalAdd I J).lower).toEReal =
            some (XInterval.add binary64 binary64.directed X Y).lo) /\
        (P.sumCorner I.upper J.upper = false ->
          (ofBits (P.intervalAdd I J).upper).toEReal =
            some (XInterval.add binary64 binary64.directed X Y).hi) /\
        (P.sumCorner I.lower (negateBits J.upper) = false ->
          (ofBits (P.intervalSub I J).lower).toEReal =
            some (XInterval.sub binary64 binary64.directed X Y).lo) /\
        (P.sumCorner I.upper (negateBits J.lower) = false ->
          (ofBits (P.intervalSub I J).upper).toEReal =
            some (XInterval.sub binary64 binary64.directed X Y).hi)))

end Kalyx.Statements.Binary64

end
