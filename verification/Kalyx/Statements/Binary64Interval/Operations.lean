module

public import Kalyx.Statements.Binary64Interval.Code

/-!
# Refinement statements about sums, differences and products of intervals

`add`, `subtract` and `multiply` of `src/binary64/interval.rs` return for every two
stored pairs of endpoints, valid or not, and the endpoints of the result encode the
data of the operation on patterns of `Kalyx.Spec.Binary64`
(`docs/components/binary64/contract.md`, FP-R08). Each statement is made for every
provider `P` of the primitives whose directed operation the cut function delivers.
`Primitives.Refines` is not needed: the code and the specification pass the same
patterns to the directed operation, and what they do with a result does not depend
on the bits of a NaN.

What the endpoints mean, that they enclose the exact result and which roundings
they are, is said of the code in `Kalyx.Statements.Binary64Interval.Inclusion`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64Interval
open Kalyx.Spec.Binary64

namespace Kalyx.Statements.Binary64Interval

/-- `add` returns for all fields, and its endpoints encode the data of
`P.intervalAdd`: the lower result of the sum of the lower endpoints and the upper
result of the sum of the upper ones, also where the error of TwoSum is not finite.
The premise is on `directed::add`. Of a NaN endpoint only that it is NaN is
said. -/
def IntervalAddRefines : Prop :=
  forall P : Primitives, DeliversAdd P -> forall I J : Stored,
    spec (binary64.interval.Binary64Interval.add I J) fun K =>
      SameData K (P.intervalAdd (intervalOf I) (intervalOf J))

/-- `subtract` returns for all fields, and its endpoints encode the data of
`P.intervalSub`: each endpoint of the first operand minus the opposite endpoint of
the second, also where the error of TwoSum is not finite. The premise is on
`directed::sub`. Of a NaN endpoint only that it is NaN is said. -/
def IntervalSubtractRefines : Prop :=
  forall P : Primitives, DeliversSub P -> forall I J : Stored,
    spec (binary64.interval.Binary64Interval.subtract I J) fun K =>
      SameData K (P.intervalSub (intervalOf I) (intervalOf J))

/-- `multiply` returns for all fields, and its endpoints encode the data of
`P.intervalMul`: the products that the signs of the endpoints select, in each of
the nine cases, and the least and the greatest of two candidates where both
operands have zero in their interior. The premise is on `directed::mul`, through
`product`. Of a NaN endpoint only that it is NaN is said. -/
def IntervalMultiplyRefines : Prop :=
  forall P : Primitives, DeliversMul P -> forall I J : Stored,
    spec (binary64.interval.Binary64Interval.multiply I J) fun K =>
      SameData K (P.intervalMul (intervalOf I) (intervalOf J))

end Kalyx.Statements.Binary64Interval

end
