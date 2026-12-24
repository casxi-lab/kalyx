module

public import Kalyx.Statements.Binary64Interval.Code

/-!
# Refinement statements about reciprocals, quotients and square roots of intervals

`reciprocal`, `divide` and `sqrt` of `src/binary64/interval.rs` return for all
fields, valid or not, and have the outcome of the operation on patterns of
`Kalyx.Spec.Binary64` (`docs/components/binary64/contract.md`, FP-R08): a value,
no decision, or a fault. `Settles SameData` compares the two outcomes: it is false
for outcomes of different forms, the endpoints of a value encode the same data, and
a fault has the kind of the specification, no span and no cause frame.

Each statement is made for every provider `P` of the primitives whose directed
operation the cut function delivers; `Primitives.Refines` is not needed. The
premise `TextReturns` is that the function which builds the message of a fault
returns. The message is not said.

What the outcomes mean for the enclosed reals is said of the code in
`Kalyx.Statements.Binary64Interval.Inclusion`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64Interval
open Kalyx.Spec.Binary64

namespace Kalyx.Statements.Binary64Interval

/-- `reciprocal` returns for all fields with the outcome of `P.intervalRecip`: the
fault `DivisionByZero` where both endpoints are zeros, no decision where the zero
test is undecided, and otherwise the directed quotients of `1` by the upper and by
the lower endpoint. The premises are on `directed::div` and on `text`. Of a NaN
endpoint only that it is NaN is said. -/
def IntervalReciprocalRefines : Prop :=
  forall P : Primitives, DeliversDiv P -> TextReturns -> forall J : Stored,
    spec (binary64.interval.Binary64Interval.reciprocal J) fun r =>
      Settles SameData r (P.intervalRecip (intervalOf J))

/-- `divide` returns for all fields with the outcome of `P.intervalDiv`: the fault
`DivisionByZero` where both endpoints of the divisor are zeros, no decision where
its zero test is undecided, and otherwise one directed quotient for each endpoint,
selected by the signs of the endpoints, after both operands were negated for a
divisor below zero. The premises are on `directed::div` and on `text`. Of a NaN
endpoint only that it is NaN is said. -/
def IntervalDivideRefines : Prop :=
  forall P : Primitives, DeliversDiv P -> TextReturns -> forall I J : Stored,
    spec (binary64.interval.Binary64Interval.divide I J) fun r =>
      Settles SameData r (P.intervalDiv (intervalOf I) (intervalOf J))

/-- `sqrt` returns for all fields with the outcome of `P.intervalSqrt`: the fault
`OutsideDomain` where the upper endpoint is below zero, no decision where only the
lower one is, and otherwise the directed square roots of the two endpoints. The
premises are on `directed::sqrt` and on `text`. Of a NaN endpoint only that it is
NaN is said. -/
def IntervalSqrtRefines : Prop :=
  forall P : Primitives, DeliversSqrt P -> TextReturns -> forall I : Stored,
    spec (binary64.interval.Binary64Interval.sqrt I) fun r =>
      Settles SameData r (P.intervalSqrt (intervalOf I))

end Kalyx.Statements.Binary64Interval

end
