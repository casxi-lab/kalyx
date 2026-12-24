module

public import Kalyx.Statements.Binary64Interval.Code

/-!
# Concrete results of the extracted intervals

Vectors for the functions of `src/binary64/interval.rs`: endpoints as 64-bit
patterns, with the endpoints, the answer, the outcome or the kind of fault that the
contract (`docs/components/binary64/contract.md`, FP-R08) prescribes.
`IntervalVectorWitnesses` states that the extracted functions give these results,
the endpoints down to the bits. The 23 vectors of the functions that reach no cut
function have no premise, and `Kalyx.SpecTests.Binary64Interval.VectorTests`
evaluates the same lists. The other functions call one without a body, so their 34
vectors cannot be evaluated; they are stated under premises of
`Kalyx.Statements.Binary64Interval.Code`: the 11 of `new` under the one on `text`
alone, the other 23 for every provider that meets `Primitives.Refines`, under those
on the cut functions that they reach. The same tests compare the expected results
with the specification, over exact rational arithmetic where it computes with the
endpoints.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64Interval
open Kalyx.Spec.Binary64
open Kalyx.Spec.Fields (ZeroTest)
open Kalyx.Statements.Binary64Directed.Delivery

namespace Kalyx.Statements.Binary64Interval

namespace Vectors

/-- Two endpoints and the one that a function selects. -/
abbrev Selections := List (Prod (Prod (BitVec 64) (BitVec 64)) (BitVec 64))

/-- Two intervals and the interval of an operation on them. -/
abbrev Combinations := List (Prod (Prod IntervalBits IntervalBits) IntervalBits)

/-! ## Endpoints -/

/-- `positive_zero`: `-0` becomes `+0`, and `+0` and `-1` are kept. -/
def positiveZeros : List (Prod (BitVec 64) (BitVec 64)) :=
  [(0x8000000000000000, 0x0000000000000000), (0x0000000000000000, 0x0000000000000000),
    (0xbff0000000000000, 0xbff0000000000000)]

/-- `minimum`: `1` and `2` in both orders, and `+0` and `-0`, of which neither is
less than the other, so that the second is taken. -/
def minima : Selections :=
  [((0x3ff0000000000000, 0x4000000000000000), 0x3ff0000000000000),
    ((0x4000000000000000, 0x3ff0000000000000), 0x3ff0000000000000),
    ((0x0000000000000000, 0x8000000000000000), 0x8000000000000000)]

/-- `maximum`: `1` and `2` in both orders, and `+0` and `-0`, of which the first is
taken. -/
def maxima : Selections :=
  [((0x3ff0000000000000, 0x4000000000000000), 0x4000000000000000),
    ((0x4000000000000000, 0x3ff0000000000000), 0x4000000000000000),
    ((0x0000000000000000, 0x8000000000000000), 0x0000000000000000)]

/-- `endpoints`: two negative zeros, which are stored as `+0`, and `1` and `2`, which
keep their order. -/
def endpoints : List (Prod (Prod (BitVec 64) (BitVec 64)) IntervalBits) :=
  [((0x8000000000000000, 0x8000000000000000), .mk 0x0000000000000000 0x0000000000000000),
    ((0x3ff0000000000000, 0x4000000000000000), .mk 0x3ff0000000000000 0x4000000000000000)]

/-- `lower` of the interval from `1` to `2`. -/
def lowers : List (Prod IntervalBits (BitVec 64)) :=
  [(.mk 0x3ff0000000000000 0x4000000000000000, 0x3ff0000000000000)]

/-- `upper` of the interval from `1` to `2`. -/
def uppers : List (Prod IntervalBits (BitVec 64)) :=
  [(.mk 0x3ff0000000000000 0x4000000000000000, 0x4000000000000000)]

/-! ## Zero test and negation -/

/-- `is_zero`: the point zero; an interval above and one below zero; zero as either
endpoint of a wider interval; an unbounded interval that starts just above zero;
and the whole line. -/
def zeroTests : List (Prod IntervalBits (ZeroTest Unit)) :=
  [(.mk 0x0000000000000000 0x0000000000000000, .zero),
    (.mk 0x3ff0000000000000 0x4000000000000000, .nonzero),
    (.mk 0xc000000000000000 0xbff0000000000000, .nonzero),
    (.mk 0x0000000000000000 0x3ff0000000000000, .undecided ()),
    (.mk 0xbff0000000000000 0x0000000000000000, .undecided ()),
    (.mk 0x0000000000000001 0x7ff0000000000000, .nonzero),
    (.mk 0xfff0000000000000 0x7ff0000000000000, .undecided ())]

/-- `negate`: the endpoints change places; the negated `+0` is stored as `+0`; and an
unbounded side changes its sign. -/
def negations : List (Prod IntervalBits IntervalBits) :=
  [(.mk 0x3ff0000000000000 0x4000000000000000, .mk 0xc000000000000000 0xbff0000000000000),
    (.mk 0x0000000000000000 0x3ff0000000000000, .mk 0xbff0000000000000 0x0000000000000000),
    (.mk 0x3ff0000000000000 0x7ff0000000000000, .mk 0xfff0000000000000 0xbff0000000000000)]

/-! ## The constructor -/

/-- `new`: an interval, two negative zeros, the whole line and a point; NaN as either
endpoint; reversed endpoints, also where an infinity points inward, which is
reported second; and both infinities taken twice, which are in order and point
inward. -/
def constructions :
    List (Prod (Prod (BitVec 64) (BitVec 64)) (Except ScalarFault IntervalBits)) :=
  [((0x3ff0000000000000, 0x4000000000000000), .ok (.mk 0x3ff0000000000000 0x4000000000000000)),
    ((0x8000000000000000, 0x8000000000000000), .ok (.mk 0x0000000000000000 0x0000000000000000)),
    ((0xfff0000000000000, 0x7ff0000000000000), .ok (.mk 0xfff0000000000000 0x7ff0000000000000)),
    ((0x3ff0000000000000, 0x3ff0000000000000), .ok (.mk 0x3ff0000000000000 0x3ff0000000000000)),
    ((0x7ff8000000000000, 0x3ff0000000000000), .error .outsideDomain),
    ((0x3ff0000000000000, 0x7ff8000000000000), .error .outsideDomain),
    ((0x4000000000000000, 0x3ff0000000000000), .error .invalidInterval),
    ((0x7ff0000000000000, 0x3ff0000000000000), .error .invalidInterval),
    ((0x3ff0000000000000, 0xfff0000000000000), .error .invalidInterval),
    ((0x7ff0000000000000, 0x7ff0000000000000), .error .outsideDomain),
    ((0xfff0000000000000, 0xfff0000000000000), .error .outsideDomain)]

/-! ## The operations -/

/-- `product`: `0 * inf` and `(-inf) * (-0)`, which contribute `+0` on both sides,
and `2 * inf`, which is unbounded. -/
def endpointProducts : List (Prod (Prod (BitVec 64) (BitVec 64)) (Prod (BitVec 64) (BitVec 64))) :=
  [((0x0000000000000000, 0x7ff0000000000000), (0x0000000000000000, 0x0000000000000000)),
    ((0xfff0000000000000, 0x8000000000000000), (0x0000000000000000, 0x0000000000000000)),
    ((0x4000000000000000, 0x7ff0000000000000), (0x7ff0000000000000, 0x7ff0000000000000))]

/-- `add`: the points `1` and `2 ^ (-53)`, whose sum lies between two data; unbounded
sides on opposite ends; and the points `-1.5 * 2 ^ 971` and the largest finite
datum, where the error of TwoSum is not finite and both endpoints are neighbours of
the rounded sum. -/
def sums : Combinations :=
  [((.mk 0x3ff0000000000000 0x3ff0000000000000, .mk 0x3ca0000000000000 0x3ca0000000000000),
      .mk 0x3ff0000000000000 0x3ff0000000000001),
    ((.mk 0xfff0000000000000 0x3ff0000000000000, .mk 0x3ff0000000000000 0x7ff0000000000000),
      .mk 0xfff0000000000000 0x7ff0000000000000),
    ((.mk 0xfca8000000000000 0xfca8000000000000, .mk 0x7fefffffffffffff 0x7fefffffffffffff),
      .mk 0x7feffffffffffffd 0x7fefffffffffffff)]

/-- `subtract`: the nonnegative half-line less itself, which is the whole line. -/
def differences : Combinations :=
  [((.mk 0x0000000000000000 0x7ff0000000000000, .mk 0x0000000000000000 0x7ff0000000000000),
      .mk 0xfff0000000000000 0x7ff0000000000000)]

/-- `multiply`: the point zero and the whole line, whose product is the point zero;
and the interval from `0` to `1` with the unbounded one from `1`, where no candidate
is `0 * inf`. -/
def products : Combinations :=
  [((.mk 0x0000000000000000 0x0000000000000000, .mk 0xfff0000000000000 0x7ff0000000000000),
      .mk 0x0000000000000000 0x0000000000000000),
    ((.mk 0x0000000000000000 0x3ff0000000000000, .mk 0x3ff0000000000000 0x7ff0000000000000),
      .mk 0x0000000000000000 0x7ff0000000000000)]

/-- `reciprocal`: an unbounded side becomes `+0`; the point zero is a fault; and an
interval around zero and one that starts at zero are undecided. -/
def reciprocals : List (Prod IntervalBits (IntervalOutcome IntervalBits)) :=
  [(.mk 0x3ff0000000000000 0x7ff0000000000000, .value (.mk 0x0000000000000000 0x3ff0000000000000)),
    (.mk 0x0000000000000000 0x0000000000000000, .fault .divisionByZero),
    (.mk 0xbff0000000000000 0x3ff0000000000000, .undecided),
    (.mk 0x0000000000000000 0x7ff0000000000000, .undecided)]

/-- `divide`: two unbounded intervals, whose endpoints never meet as `inf / inf`; zero
by zero, which is a fault; and a bounded and an unbounded divisor that contain
zero. -/
def quotients :
    List (Prod (Prod IntervalBits IntervalBits) (IntervalOutcome IntervalBits)) :=
  [((.mk 0x3ff0000000000000 0x7ff0000000000000, .mk 0x3ff0000000000000 0x7ff0000000000000),
      .value (.mk 0x0000000000000000 0x7ff0000000000000)),
    ((.mk 0x0000000000000000 0x0000000000000000, .mk 0x0000000000000000 0x0000000000000000),
      .fault .divisionByZero),
    ((.mk 0x3ff0000000000000 0x4000000000000000, .mk 0xbff0000000000000 0x3ff0000000000000),
      .undecided),
    ((.mk 0x3ff0000000000000 0x4000000000000000, .mk 0xfff0000000000000 0x7ff0000000000000),
      .undecided)]

/-- `sqrt`: the point zero and the nonnegative half-line; an interval with a negative
lower endpoint, also where the upper one is zero; and two intervals below zero, one
of them unbounded. -/
def roots : List (Prod IntervalBits (IntervalOutcome IntervalBits)) :=
  [(.mk 0x0000000000000000 0x0000000000000000, .value (.mk 0x0000000000000000 0x0000000000000000)),
    (.mk 0x0000000000000000 0x7ff0000000000000, .value (.mk 0x0000000000000000 0x7ff0000000000000)),
    (.mk 0xbff0000000000000 0x3ff0000000000000, .undecided),
    (.mk 0xbff0000000000000 0x0000000000000000, .undecided),
    (.mk 0xc000000000000000 0xbff0000000000000, .fault .outsideDomain),
    (.mk 0xfff0000000000000 0xbff0000000000000, .fault .outsideDomain)]

end Vectors

/-- The extracted functions give the results of the 57 vectors above. Those of
`positive_zero`, `minimum`, `maximum`, `endpoints`, `lower`, `upper`, `is_zero` and
`negate` have no premise, and `new` has the one on `text`. The other functions are
taken under `Primitives.Refines` for a provider and the premises on the cut
functions that they reach; none of their endpoints is NaN, so they are determined to
the bit. A fault has the expected kind, no span and no cause frame; its message is
not said. -/
def IntervalVectorWitnesses : Prop :=
  Hold (fun w => binary64.interval.positive_zero (patternOf w)) (fun r e => bitsOf r = e)
    Vectors.positiveZeros /\
  Hold (fun w => binary64.interval.minimum (patternOf w.1) (patternOf w.2))
    (fun r e => bitsOf r = e) Vectors.minima /\
  Hold (fun w => binary64.interval.maximum (patternOf w.1) (patternOf w.2))
    (fun r e => bitsOf r = e) Vectors.maxima /\
  Hold (fun w => binary64.interval.Binary64Interval.endpoints (patternOf w.1) (patternOf w.2))
    (fun K e => intervalOf K = e) Vectors.endpoints /\
  Hold (fun w => binary64.interval.Binary64Interval.impl.lower (storedOf w))
    (fun r e => bitsOf r = e) Vectors.lowers /\
  Hold (fun w => binary64.interval.Binary64Interval.impl.upper (storedOf w))
    (fun r e => bitsOf r = e) Vectors.uppers /\
  Hold (fun w => binary64.interval.Binary64Interval.is_zero (storedOf w))
    (fun r e => answerOf r = e) Vectors.zeroTests /\
  Hold (fun w => binary64.interval.Binary64Interval.negate (storedOf w))
    (fun K e => intervalOf K = e) Vectors.negations /\
  (TextReturns ->
    Hold (fun w => binary64.interval.Binary64Interval.new (patternOf w.1) (patternOf w.2))
      Constructs Vectors.constructions) /\
  (forall P : Primitives, P.Refines -> DeliversMul P ->
    Hold (fun w => binary64.interval.product (patternOf w.1) (patternOf w.2))
      (fun r e => (bitsOf r.1, bitsOf r.2) = e) Vectors.endpointProducts) /\
  (forall P : Primitives, P.Refines -> DeliversAdd P ->
    Hold (fun w => binary64.interval.Binary64Interval.add (storedOf w.1) (storedOf w.2))
      (fun K e => intervalOf K = e) Vectors.sums) /\
  (forall P : Primitives, P.Refines -> DeliversSub P ->
    Hold (fun w => binary64.interval.Binary64Interval.subtract (storedOf w.1) (storedOf w.2))
      (fun K e => intervalOf K = e) Vectors.differences) /\
  (forall P : Primitives, P.Refines -> DeliversMul P ->
    Hold (fun w => binary64.interval.Binary64Interval.multiply (storedOf w.1) (storedOf w.2))
      (fun K e => intervalOf K = e) Vectors.products) /\
  (forall P : Primitives, P.Refines -> DeliversDiv P -> TextReturns ->
    Hold (fun w => binary64.interval.Binary64Interval.reciprocal (storedOf w))
      (Settles fun K L => intervalOf K = L) Vectors.reciprocals) /\
  (forall P : Primitives, P.Refines -> DeliversDiv P -> TextReturns ->
    Hold (fun w => binary64.interval.Binary64Interval.divide (storedOf w.1) (storedOf w.2))
      (Settles fun K L => intervalOf K = L) Vectors.quotients) /\
  (forall P : Primitives, P.Refines -> DeliversSqrt P -> TextReturns ->
    Hold (fun w => binary64.interval.Binary64Interval.sqrt (storedOf w))
      (Settles fun K L => intervalOf K = L) Vectors.roots)

end Kalyx.Statements.Binary64Interval

end
