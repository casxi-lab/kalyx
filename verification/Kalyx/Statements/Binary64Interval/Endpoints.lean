module

public import Kalyx.Statements.Binary64Interval.Code

/-!
# Refinement statements about endpoints, the constructor and the zero test

The functions of `src/binary64/interval.rs` that select, normalize and multiply
endpoints, the constructor `new`, the two accessors, the zero test and the
negation (`docs/components/binary64/contract.md`, FP-R08). Each statement speaks
of every pattern or of every stored pair of endpoints, also of a pair that the
constructor rejects.

All of them but `ProductRefines` compare all bits of the results. `product` takes
its results from the directed product, of whose NaN results the bits are not known.
Two of the statements have a premise: `ProductRefines` takes `DeliversMul`, for
the same provider `P` as its conclusion, and `NewRefines` takes `TextReturns`.

`spec m p` says that `m` returns a value and that `p` holds of it, so each
statement excludes a panic.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64Interval
open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64Directed.Delivery

namespace Kalyx.Statements.Binary64Interval

/-! ## Endpoints -/

/-- `positive_zero` returns `positiveZeroBits` of the pattern, to the bit, for every
pattern: `+0` for the zeros of both signs, and every other pattern unchanged. -/
def PositiveZeroRefines : Prop :=
  forall a : Datum, spec (binary64.interval.positive_zero a) fun r =>
    bitsOf r = positiveZeroBits (bitsOf a)

/-- `minimum` returns `minimumBits` of the two patterns, to the bit, for every two:
the first where it is less than the second, and otherwise the second, also where
one of them is NaN. -/
def MinimumRefines : Prop :=
  forall a b : Datum, spec (binary64.interval.minimum a b) fun r =>
    bitsOf r = minimumBits (bitsOf a) (bitsOf b)

/-- `maximum` returns `maximumBits` of the two patterns, to the bit, for every two:
the second where the first is less than it, and otherwise the first, also where
one of them is NaN. -/
def MaximumRefines : Prop :=
  forall a b : Datum, spec (binary64.interval.maximum a b) fun r =>
    bitsOf r = maximumBits (bitsOf a) (bitsOf b)

/-- `product` returns for every two patterns, and its two results encode the data of
`P.endpointProduct`: `+0` twice for a zero and an infinity in either order, and
the directed product of `P` for every other two. The premise is that
`directed::mul` delivers `P.directedMul`; that `P` meets `Primitives.Refines` is
not needed. Of a NaN result only that it is NaN is said. -/
def ProductRefines : Prop :=
  forall P : Primitives, DeliversMul P ->
    DeliversPair2 bitsOf binary64.interval.product P.endpointProduct

/-! ## Construction and access -/

/-- `new` returns for every two patterns what `newInterval` gives on them: the same
interval to the bit, or a fault of the same kind without a span and without a
cause frame. A pair with a NaN is `OutsideDomain`; a reversed pair is
`InvalidInterval`, also when one of its infinities points inward; an ordered pair
with such an infinity is `OutsideDomain`. The premise is that `text` returns; the
message of the fault is not said. -/
def NewRefines : Prop :=
  TextReturns -> forall lower upper : Datum,
    spec (binary64.interval.Binary64Interval.new lower upper) fun r =>
      Constructs r (newInterval (bitsOf lower) (bitsOf upper))

/-- `endpoints` returns `intervalEndpoints` of the two patterns, to the bit, for
every two: the first is the lower endpoint, the second the upper one, and a zero
is stored as `+0`. It checks nothing. -/
def EndpointsRefines : Prop :=
  forall lower upper : Datum,
    spec (binary64.interval.Binary64Interval.endpoints lower upper) fun K =>
      intervalOf K = intervalEndpoints (bitsOf lower) (bitsOf upper)

/-- The method `lower` returns the lower endpoint, to the bit, for all fields. The
method is `impl.lower` in the generated code, where `lower` alone is the field. -/
def LowerRefines : Prop :=
  forall I : Stored, spec (binary64.interval.Binary64Interval.impl.lower I) fun r =>
    bitsOf r = (intervalOf I).lower

/-- The method `upper` returns the upper endpoint, to the bit, for all fields. The
method is `impl.upper` in the generated code, where `upper` alone is the field. -/
def UpperRefines : Prop :=
  forall I : Stored, spec (binary64.interval.Binary64Interval.impl.upper I) fun r =>
    bitsOf r = (intervalOf I).upper

/-! ## Zero test and negation -/

/-- `is_zero` returns the answer of `intervalIsZero`, for all fields: nonzero when
the lower endpoint is above zero or the upper one below it, zero when both are
zeros, and undecided otherwise, also where an endpoint is NaN and the other one
does not decide. -/
def IntervalIsZeroRefines : Prop :=
  forall I : Stored, spec (binary64.interval.Binary64Interval.is_zero I) fun r =>
    answerOf r = intervalIsZero (intervalOf I)

/-- `negate` returns `intervalNegate`, to the bit, for all fields: the negated
endpoints change places, and a zero is stored as `+0`. -/
def IntervalNegateRefines : Prop :=
  forall I : Stored, spec (binary64.interval.Binary64Interval.negate I) fun K =>
    intervalOf K = intervalNegate (intervalOf I)

end Kalyx.Statements.Binary64Interval

end
