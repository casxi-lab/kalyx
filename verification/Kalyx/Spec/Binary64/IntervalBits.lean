module

public import Kalyx.Spec.Binary64.Directed
public import Kalyx.Spec.Binary64.Interval

/-!
# Binary64 scalar specification: intervals on patterns

The outward-rounded intervals as the library stores and computes them
(`src/binary64/interval.rs`, FP-R08): two 64-bit patterns, the constructor with
its checks, and the operations over a provider of the six primitive operations.

`IntervalBits.isValid` is the representation invariant: no endpoint is NaN, the
endpoints are ordered, no infinity points into the interval, and a zero
endpoint is `+0`. A reversed pair is excluded where an interval is constructed
and every operation preserves the invariant, so no operation meets one.

What the stored endpoints mean is given by `IntervalBits.Denotes`, which reads
them as an interval with extended endpoints, and by `IntervalBits.Contains`,
the enclosed reals. The statements relate every operation here to the exact one
of `Kalyx.Spec.Binary64.XInterval`.
-/

@[expose] public section

namespace Kalyx.Spec.Binary64

open Kalyx.Spec.Fields (ZeroTest)

/-! ## Representation -/

/-- `Binary64Interval`: the patterns of the two endpoints. -/
structure IntervalBits where
  lower : BitVec 64
  upper : BitVec 64
  deriving DecidableEq, Repr

namespace IntervalBits

/-- The representation invariant. -/
def isValid (I : IntervalBits) : Bool :=
  !isNanBits I.lower && !isNanBits I.upper && !lessBits I.upper I.lower &&
    I.lower != infBits false && I.upper != infBits true &&
    I.lower != zeroBits true && I.upper != zeroBits true

/-- The endpoints read as extended reals; a NaN has no reading. -/
def Denotes (I : IntervalBits) (X : XInterval) : Prop :=
  (ofBits I.lower).toEReal = some X.lo /\ (ofBits I.upper).toEReal = some X.hi

/-- The reals that a stored interval encloses. -/
def Contains (I : IntervalBits) (x : Real) : Prop :=
  exists X : XInterval, I.Denotes X /\ X.Contains x

end IntervalBits

/-- `positive_zero`: a zero endpoint is stored as `+0`. -/
def positiveZeroBits (w : BitVec 64) : BitVec 64 :=
  if isZeroBits w then zeroBits false else w

/-- `Binary64Interval::endpoints`: the pair with its zeros normalized. -/
def intervalEndpoints (lower upper : BitVec 64) : IntervalBits :=
  IntervalBits.mk (positiveZeroBits lower) (positiveZeroBits upper)

/-- `Binary64Interval::new`: a NaN is reported first, a reversed pair second,
and an infinity that points into the interval last. -/
def newInterval (lower upper : BitVec 64) : Except ScalarFault IntervalBits :=
  if isNanBits lower || isNanBits upper then .error .outsideDomain
  else if lessBits upper lower then .error .invalidInterval
  else if (isInfiniteBits lower && !signBit lower) || (isInfiniteBits upper && signBit upper) then
    .error .outsideDomain
  else .ok (intervalEndpoints lower upper)

/-! ## Operations -/

/-- `minimum`, for endpoints that are not NaN. -/
def minimumBits (a b : BitVec 64) : BitVec 64 := if lessBits a b then a else b

/-- `maximum`, for endpoints that are not NaN. -/
def maximumBits (a b : BitVec 64) : BitVec 64 := if lessBits a b then b else a

/-- `is_zero`. -/
def intervalIsZero (I : IntervalBits) : ZeroTest Unit :=
  if lessBits (zeroBits false) I.lower || lessBits I.upper (zeroBits false) then .nonzero
  else if equalBits I.lower (zeroBits false) && equalBits I.upper (zeroBits false) then .zero
  else .undecided ()

/-- `negate`. -/
def intervalNegate (I : IntervalBits) : IntervalBits :=
  intervalEndpoints (negateBits I.upper) (negateBits I.lower)

namespace Primitives

variable (P : Primitives)

/-- `product`: the directed product of two endpoints, where a zero endpoint and
an unbounded side contribute zero and never reach the primitive. -/
def endpointProduct (a b : BitVec 64) : Prod (BitVec 64) (BitVec 64) :=
  if (isZeroBits a && isInfiniteBits b) || (isInfiniteBits a && isZeroBits b) then
    (zeroBits false, zeroBits false)
  else P.directedMul a b

/-- `add`. -/
def intervalAdd (I J : IntervalBits) : IntervalBits :=
  intervalEndpoints (P.directedAdd I.lower J.lower).1 (P.directedAdd I.upper J.upper).2

/-- `subtract`. -/
def intervalSub (I J : IntervalBits) : IntervalBits :=
  intervalEndpoints (P.directedSub I.lower J.upper).1 (P.directedSub I.upper J.lower).2

/-- `multiply`: the candidates are selected by the signs of the operands. -/
def intervalMul (I J : IntervalBits) : IntervalBits :=
  let zero := zeroBits false
  let a := I.lower
  let b := I.upper
  let c := J.lower
  let d := J.upper
  if !lessBits a zero then
    if !lessBits c zero then
      intervalEndpoints (P.endpointProduct a c).1 (P.endpointProduct b d).2
    else if !lessBits zero d then
      intervalEndpoints (P.endpointProduct b c).1 (P.endpointProduct a d).2
    else intervalEndpoints (P.endpointProduct b c).1 (P.endpointProduct b d).2
  else if !lessBits zero b then
    if !lessBits c zero then
      intervalEndpoints (P.endpointProduct a d).1 (P.endpointProduct b c).2
    else if !lessBits zero d then
      intervalEndpoints (P.endpointProduct b d).1 (P.endpointProduct a c).2
    else intervalEndpoints (P.endpointProduct a d).1 (P.endpointProduct a c).2
  else if !lessBits c zero then
    intervalEndpoints (P.endpointProduct a d).1 (P.endpointProduct b d).2
  else if !lessBits zero d then
    intervalEndpoints (P.endpointProduct b c).1 (P.endpointProduct a c).2
  else
    intervalEndpoints
      (minimumBits (P.endpointProduct a d).1 (P.endpointProduct b c).1)
      (maximumBits (P.endpointProduct a c).2 (P.endpointProduct b d).2)

/-- `reciprocal`, with `one` the pattern of `1`. -/
def intervalRecip (J : IntervalBits) : IntervalOutcome IntervalBits :=
  let one := 0x3ff0000000000000#64
  match intervalIsZero J with
  | .zero => .fault .divisionByZero
  | .undecided _ => .undecided
  | .nonzero =>
    .value (intervalEndpoints (P.directedDiv one J.upper).1 (P.directedDiv one J.lower).2)

/-- `divide`: a divisor below zero is made positive together with the dividend,
and the signs of the dividend select the divisor of each endpoint. -/
def intervalDiv (I J : IntervalBits) : IntervalOutcome IntervalBits :=
  let zero := zeroBits false
  match intervalIsZero J with
  | .zero => .fault .divisionByZero
  | .undecided _ => .undecided
  | .nonzero =>
    let a := if lessBits J.upper zero then intervalNegate I else I
    let b := if lessBits J.upper zero then intervalNegate J else J
    .value (intervalEndpoints
      (if !lessBits a.lower zero then (P.directedDiv a.lower b.upper).1
        else (P.directedDiv a.lower b.lower).1)
      (if !lessBits zero a.upper then (P.directedDiv a.upper b.upper).2
        else (P.directedDiv a.upper b.lower).2))

/-- `sqrt`. -/
def intervalSqrt (I : IntervalBits) : IntervalOutcome IntervalBits :=
  let zero := zeroBits false
  if lessBits I.upper zero then .fault .outsideDomain
  else if lessBits I.lower zero then .undecided
  else .value (intervalEndpoints (P.directedSqrt I.lower).1 (P.directedSqrt I.upper).2)

end Primitives

end Kalyx.Spec.Binary64

end
