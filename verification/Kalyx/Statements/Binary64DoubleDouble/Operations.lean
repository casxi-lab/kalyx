module

public import Kalyx.Statements.Binary64DoubleDouble.Code

/-!
# Refinement statements about sums, differences and products of double-double numbers

`add`, `subtract` and `multiply` of `src/binary64/double_double.rs` return for every
two stored pairs, valid or not, what the algorithms on patterns of
`Kalyx.Spec.Binary64` give, to the bit
(`docs/components/binary64/contract.md`, Double-double arithmetic). Those algorithms
fix every operation, its operands and their order, and check every result that they
go on with: the two results of each TwoSum and TwoProduct and each single rounded
result. The statements therefore say that the code answers `None` exactly when one of
these is not finite, and they do not hold of a method with other results, not even of
one within the same error bound.

Each statement takes a provider `P` that meets `Primitives.Refines` and, of the
premises of `Kalyx.Statements.Binary64DoubleDouble.Code`, those on the functions that
the operation reaches. `Primitives.Refines` joins the premises on `sum_and_error` and
`product_and_error`, which speak of the format `binary64`, to `P`. The premises leave
the bits of a NaN open, but no NaN passes a check, so the results are known to the
bit.

What the results are good for, their invariant and their error bounds, is said of the
code in `Kalyx.Statements.Binary64DoubleDouble.Bounds`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64DoubleDouble
open Kalyx.Spec.Binary64

namespace Kalyx.Statements.Binary64DoubleDouble

/-- `add` computes `P.ddAdd`, the accurate double-word addition, for every two stored
pairs, to the bit, `None` included. The premises are `Primitives.Refines` and those on
`nearest_add` and `sum_and_error`. How close the result is to the exact sum is not
said here. -/
def AddRefines : Prop :=
  forall P : Primitives, P.Refines -> DeliversAdd P -> DeliversTwoSum ->
    Computes binary64.double_double.DoubleDouble.add P.ddAdd

/-- `subtract` computes `P.ddSub`, the addition of the negated second operand, for
every two stored pairs, to the bit, `None` included. The premises are those of the
addition: `Primitives.Refines` and those on `nearest_add` and `sum_and_error`. How
close the result is to the exact difference is not said here. -/
def SubtractRefines : Prop :=
  forall P : Primitives, P.Refines -> DeliversAdd P -> DeliversTwoSum ->
    Computes binary64.double_double.DoubleDouble.subtract P.ddSub

/-- `multiply` computes `P.ddMul`, the double-word multiplication with two fused
multiply-adds, for every two stored pairs, to the bit, `None` included. The premises
are `Primitives.Refines` and those on the five cut functions that compute with
binary64: `nearest_add`, `nearest_mul`, `nearest_fma`, `sum_and_error` and
`product_and_error`. How close the result is to the exact product is not said
here. -/
def MultiplyRefines : Prop :=
  forall P : Primitives, P.Refines -> DeliversAdd P -> DeliversMul P -> DeliversFma P ->
    DeliversTwoSum -> DeliversTwoProduct ->
      Computes binary64.double_double.DoubleDouble.multiply P.ddMul

end Kalyx.Statements.Binary64DoubleDouble

end
