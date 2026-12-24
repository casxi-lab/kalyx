module

public import Kalyx.Statements.Binary64Directed.Code

/-!
# Refinement statements about the directed helpers

The two steps `overflow` and `residuals` and the five operations `add`, `sub`,
`mul`, `div` and `sqrt` of `src/binary64/directed.rs` compute the functions on
patterns of `Kalyx.Spec.Binary64.Directed` (`docs/components/binary64/contract.md`,
FP-R03). `DirectedCodeRoundings` says which roundings of the exact result the five
pairs are; the statements here say that the code follows the algorithm of the
specification for all operands, those included for which the pair is not that of
the directed roundings.

The two steps are integer code: their statements have no premise and speak of all
bits. The five operations call the functions that the extraction cuts. Each of
their statements takes a provider `P` that meets `Primitives.Refines` and, of the
premises of `Kalyx.Statements.Binary64Directed.Code`, those on the functions that
the operation reaches. `Primitives.Refines` is needed because the code moves an
endpoint by the sign bit of a rounded error, and the other premises determine the
sign bit of a result only where that is not NaN: under `Primitives.Refines` the code
reads the sign bit of a NaN only where both results are NaN for either value of the
bit. It also joins `DeliversTwoSum`, which speaks of the format `binary64`, to `P`.

The conclusion `DeliversPair1` or `DeliversPair2` says that the function returns
for all operands and that its two results decode to the data that the operation of
`P` gives. It says whether a result is NaN, but not which NaN.
`Kalyx.Statements.Binary64Interval` takes the same five conclusions as premises on
the same five functions, which the target of the intervals cuts.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64Directed
open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64Directed.Delivery

namespace Kalyx.Statements.Binary64Directed

/-! ## The two steps -/

/-- `overflow` returns `overflowPair` of the pattern, to the bit and without a
premise, for every pattern and not only for the infinities with which the code
calls it: the neighbour below and the value for a clear sign bit, the value and the
neighbour above for a set one. -/
def OverflowRefines : Prop :=
  forall value : Datum, spec (binary64.directed.overflow value) fun r =>
    (bitsOf r.1, bitsOf r.2) = overflowPair (bitsOf value)

/-- `residuals` returns `residualPair` of the three patterns, to the bit and without
a premise, for every three patterns. An endpoint moves exactly when the sign bit of
its residual is set, so it moves for the residual `-0` too, which a comparison with
zero would miss. -/
def ResidualsRefines : Prop :=
  forall value down up : Datum, spec (binary64.directed.residuals value down up) fun r =>
    (bitsOf r.1, bitsOf r.2) = residualPair (bitsOf value) (bitsOf down) (bitsOf up)

/-! ## The five operations -/

/-- `add` returns for every two operands, and its results decode to the two
components of `Primitives.directedAdd`, under `Primitives.Refines`, `DeliversAdd`
and `DeliversTwoSum`. The corner is included where the rounded sum is finite and
the error of TwoSum is not: there the results are the two neighbours of the rounded
sum. With an operand that is not finite both are the rounded sum. Of a NaN result
only that it is NaN is stated, not its bits. -/
def AddRefines : Prop :=
  forall P : Primitives, P.Refines -> DeliversAdd P -> DeliversTwoSum ->
    DeliversPair2 bitsOf binary64.directed.add P.directedAdd

/-- `sub` returns for every two operands, and its results decode to the two
components of `Primitives.directedSub`, the directed sum with the negated second
operand, under the premises of `AddRefines`. The corner of that sum is included, and
of a NaN result only that it is NaN is stated. -/
def SubRefines : Prop :=
  forall P : Primitives, P.Refines -> DeliversAdd P -> DeliversTwoSum ->
    DeliversPair2 bitsOf binary64.directed.sub P.directedSub

/-- `mul` returns for every two operands, and its results decode to the two
components of `Primitives.directedMul`, under `Primitives.Refines`, `DeliversMul`
and `DeliversFma`. A zero times an infinity is included, for which both results are
NaN; which NaN is not stated. -/
def MulRefines : Prop :=
  forall P : Primitives, P.Refines -> DeliversMul P -> DeliversFma P ->
    DeliversPair2 bitsOf binary64.directed.mul P.directedMul

/-- `div` returns for every two operands, and its results decode to the two
components of `Primitives.directedDiv`, under `Primitives.Refines`, `DeliversDiv`
and `DeliversFma`. A zero divisor is included, although `DirectedCodeRoundings`
leaves it out. Of a NaN result only that it is NaN is stated, not its bits. -/
def DivRefines : Prop :=
  forall P : Primitives, P.Refines -> DeliversDiv P -> DeliversFma P ->
    DeliversPair2 bitsOf binary64.directed.div P.directedDiv

/-- `sqrt` returns for every operand, and its results decode to the two components
of `Primitives.directedSqrt`, under `Primitives.Refines`, `DeliversSqrt` and
`DeliversFma`. The operand `-0` is included, although `DirectedCodeRoundings` leaves
it out, and so are the negative ones, for which both results are NaN; which NaN is
not stated. -/
def SqrtRefines : Prop :=
  forall P : Primitives, P.Refines -> DeliversSqrt P -> DeliversFma P ->
    DeliversPair1 bitsOf binary64.directed.sqrt P.directedSqrt

end Kalyx.Statements.Binary64Directed

end
