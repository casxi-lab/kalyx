module

public import Kalyx.Statements.Binary64DoubleDouble.Code

/-!
# The invariant and the error bounds of the extracted double-double arithmetic

What the functions of `src/binary64/double_double.rs` are good for, said of the code
and not only of the algorithms on patterns
(`docs/components/binary64/contract.md`, Double-double arithmetic).
`DoubleDoubleCodeNormalized` is the obligation `dd-normalized`: every number that the
code gives satisfies the invariant. `DoubleDoubleCodeConstruction` says that the
constructors lose nothing. The other three say that the code meets the obligations
`DDAddBound`, `DDSubBound` and `DDMulBound` of the specification at the published
constants, which bound the relative error and, with the threshold `2 ^ 1022`, say
where there is a result.

Each statement takes premises of `Kalyx.Statements.Binary64DoubleDouble.Code` on the
cut functions and, where one of them names a provider `P`, that `P` meets
`Primitives.Refines`; the docstrings say which. That TwoSum is exact, and TwoProduct
where the exact product has a magnitude of at least `2 ^ (-969)`, is no premise:
`TwoSumExactHolds` and `TwoProductExactHolds` of `Kalyx.Statements.Binary64` say it of
every format and are proved.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64DoubleDouble
open Kalyx.Spec.Binary64

namespace Kalyx.Statements.Binary64DoubleDouble

/-- The stored pair satisfies the invariant: both parts are finite, the high part is
the rounding to nearest of their exact sum, which stays below the overflow threshold,
and a zero low part is `+0`. -/
def IsStandard (d : Stored) : Prop := exists z : DD, (patternsOf d).Standard z

/-- Every number that the code gives satisfies the invariant (`dd-normalized`).

- Both constructors, for every pattern, and `add`, `subtract` and `multiply`, for
  every two stored pairs, also for pairs that violate the invariant, return, and a
  number that they give satisfies it. Of a fault and of `None` nothing is said here.
- The negation of a pair that satisfies the invariant satisfies it again, with both
  exact parts negated.

The premises are `Primitives.Refines` and those on all six cut functions:
`nearest_add`, `nearest_mul`, `nearest_fma`, `sum_and_error`, `product_and_error` and
`text`. They stand before the six clauses together; no clause needs all of them, and
the negation reaches no cut function. -/
def DoubleDoubleCodeNormalized : Prop :=
  forall P : Primitives, P.Refines -> DeliversAdd P -> DeliversMul P -> DeliversFma P ->
    DeliversTwoSum -> DeliversTwoProduct -> TextReturns ->
      (forall a : Datum,
        spec (binary64.double_double.DoubleDouble.from_binary64 a) fun r =>
          forall d : Stored, r = .Ok d -> IsStandard d) /\
      (forall h l : Datum,
        spec (binary64.double_double.DoubleDouble.from_parts h l) fun r =>
          forall d : Stored, r = .Ok (some d) -> IsStandard d) /\
      (forall a b : Stored,
        spec (binary64.double_double.DoubleDouble.add a b) fun r =>
          forall d : Stored, r = some d -> IsStandard d) /\
      (forall a b : Stored,
        spec (binary64.double_double.DoubleDouble.subtract a b) fun r =>
          forall d : Stored, r = some d -> IsStandard d) /\
      (forall a b : Stored,
        spec (binary64.double_double.DoubleDouble.multiply a b) fun r =>
          forall d : Stored, r = some d -> IsStandard d) /\
      (forall (a : Stored) (z : DD), (patternsOf a).Standard z ->
        spec (binary64.double_double.DoubleDouble.negate a) fun d =>
          (patternsOf d).Standard z.neg)

/-- The constructors lose nothing. Both clauses are about finite operands; the faults
for others are in `FromBinary64Refines` and `FromPartsRefines`.

1. `from_binary64` of a finite datum gives a number with exactly its value that
   satisfies the invariant: the datum itself, the sign of a zero included, and the
   low part `+0`.
2. `from_parts` of two finite parts is no fault. It gives a number of exactly their
   sum that satisfies the invariant, or `None`: `None` exactly when the rounded sum
   or the error of TwoSum is not finite, and never when the magnitudes of the parts
   total at most `2 ^ 1022`.

The only premise is the one on `sum_and_error`, and only the second clause takes it.
No premise on `text` is needed, since finite operands build no fault. -/
def DoubleDoubleCodeConstruction : Prop :=
  (forall (a : Datum) (x : Real), (datumOf a).toReal = some x ->
    spec (binary64.double_double.DoubleDouble.from_binary64 a) fun r =>
      exists (d : Stored) (z : DD), r = .Ok d /\ (patternsOf d).Standard z /\
        z.value = x /\ patternsOf d = DoubleDoubleBits.mk (bitsOf a) (zeroBits false)) /\
  (DeliversTwoSum -> forall (h l : Datum) (x y : Real),
    (datumOf h).toReal = some x -> (datumOf l).toReal = some y ->
    spec (binary64.double_double.DoubleDouble.from_parts h l) fun r =>
      exists o : Option Stored, r = .Ok o /\
        (o = none <->
          (binary64.twoSum (datumOf h) (datumOf l)).1.toReal = none \/
            (binary64.twoSum (datumOf h) (datumOf l)).2.toReal = none) /\
        (forall d : Stored, o = some d ->
          exists z : DD, (patternsOf d).Standard z /\ z.value = x + y) /\
        (|x| + |y| <= (2 : Real) ^ (1022 : Int) -> o.isSome = true))

/-- `add` computes a method that meets `DDAddBound` with the relative error
`3 u^2 + 13 u^3`, where `u = 2 ^ (-53)`. On operands that satisfy the invariant every
result satisfies it and lies within that error of the exact sum, and there is a result
whenever the magnitudes of the exact operands total at most `2 ^ 1022`. Of operands
that violate the invariant no error is said. The code determines the method, since
every pair of patterns is a stored pair. The premises are `Primitives.Refines` and
those on `nearest_add` and `sum_and_error`. -/
def DoubleDoubleCodeAddBound : Prop :=
  forall P : Primitives, P.Refines -> DeliversAdd P -> DeliversTwoSum ->
    exists f : DoubleDoubleBits -> DoubleDoubleBits -> Option DoubleDoubleBits,
      Computes binary64.double_double.DoubleDouble.add f /\ DDAddBound f ddAddError

/-- `subtract` computes a method that meets `DDSubBound` with the constant and on the
domain of the addition. On operands that satisfy the invariant every result satisfies
it and lies within the relative error `3 u^2 + 13 u^3` of the exact difference, where
`u = 2 ^ (-53)`, and there is a result whenever the magnitudes of the exact operands
total at most `2 ^ 1022`. Of operands that violate the invariant no error is said. The
premises are `Primitives.Refines` and those on `nearest_add` and `sum_and_error`. -/
def DoubleDoubleCodeSubBound : Prop :=
  forall P : Primitives, P.Refines -> DeliversAdd P -> DeliversTwoSum ->
    exists f : DoubleDoubleBits -> DoubleDoubleBits -> Option DoubleDoubleBits,
      Computes binary64.double_double.DoubleDouble.subtract f /\ DDSubBound f ddAddError

/-- `multiply` computes a method that meets `DDMulBound` with the relative error
`4 u^2`, where `u = 2 ^ (-53)`. On operands that satisfy the invariant every result
satisfies it; it lies within that error of the exact product when that is zero or has
a magnitude of at least `2 ^ (-916)`; and there is a result whenever the exact product
has a magnitude of at most `2 ^ 1022`. No relative error is said for a nonzero product
of a smaller magnitude than `2 ^ (-916)`, where the invariant and the result remain,
nor for operands that violate the invariant. The premises are `Primitives.Refines` and
those on the five cut functions that compute with binary64: `nearest_add`,
`nearest_mul`, `nearest_fma`, `sum_and_error` and `product_and_error`. -/
def DoubleDoubleCodeMulBound : Prop :=
  forall P : Primitives, P.Refines -> DeliversAdd P -> DeliversMul P -> DeliversFma P ->
    DeliversTwoSum -> DeliversTwoProduct ->
      exists f : DoubleDoubleBits -> DoubleDoubleBits -> Option DoubleDoubleBits,
        Computes binary64.double_double.DoubleDouble.multiply f /\ DDMulBound f ddMulError

end Kalyx.Statements.Binary64DoubleDouble

end
