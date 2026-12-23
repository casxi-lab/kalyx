module

public import Kalyx.Statements.Binary64.EftCode

/-!
# Refinement statements about the error-free transformations

`two_sum` and `two_product` of `src/binary64/error_free.rs` compute the
transformations `Format.twoSum` and `Format.twoProduct` of the specification
(`docs/components/binary64/contract.md`, FP-R07) and are therefore exact, under
the premises of `Kalyx.Statements.Binary64.EftCode` on the operations that each
of them calls.

`spec m p` says that `m` returns a value and that `p` holds of it: a statement
below excludes a panic and an endless computation, not only a wrong result. In
the names, `binary64.error_free.two_sum` is the generated function and
`binary64.twoSum` the transformation of the format `binary64`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64Eft
open Kalyx.Spec.Binary64

namespace Kalyx.Statements.Binary64

open EftCode

/-- The premises can be met, and they are not empty.

1. A provider that meets `Primitives.Refines` exists together with four
   functions of the code's types that deliver its operations.
2. Of no such provider does a function that returns its first operand deliver
   the addition (`1 + 1`), the subtraction (`1 - 1`), the multiplication
   (`2 * 2`) or the fused multiply-add (`1 * 1 + 1`).
3. A product followed by a sum, each rounded to nearest as the premises on `mul`
   and `add` say, does not deliver the fused multiply-add: at
   `a = b = 1 + 2 ^ (-52)` and `c = -(1 + 2 ^ (-51))` two roundings give `0`
   and one gives `2 ^ (-104)`. -/
def PremisesSatisfiable : Prop :=
  (exists (P : Primitives) (add sub mul : Datum -> Datum -> Result Datum)
      (fma : Datum -> Datum -> Datum -> Result Datum),
    P.Refines /\ Delivers2 add P.add /\ Delivers2 sub P.sub /\ Delivers2 mul P.mul /\
      Delivers3 fma P.fma) /\
  (forall P : Primitives, P.Refines ->
    Not (Delivers2 (fun a _ => ok a) P.add) /\
    Not (Delivers2 (fun a _ => ok a) P.sub) /\
    Not (Delivers2 (fun a _ => ok a) P.mul) /\
    Not (Delivers3 (fun a _ _ => ok a) P.fma) /\
    (forall add mul : Datum -> Datum -> Result Datum,
      Delivers2 add P.add -> Delivers2 mul P.mul ->
        Not (Delivers3 (fun a b c => do let p <- mul a b; add p c) P.fma)))

/-- `two_sum` returns for every two operands, and its results encode the two
components of `twoSum` of the operands' data: the six roundings to nearest in the
order of the contract, NaN and the infinities included. -/
def TwoSumRefines : Prop :=
  forall P : Primitives, P.Refines -> DeliversAdd P -> DeliversSub P ->
    forall a b : Datum,
      spec (binary64.error_free.two_sum a b) fun r =>
        (datumOf r.1, datumOf r.2) = binary64.twoSum (datumOf a) (datumOf b)

/-- `two_product` returns for every two operands, and its results encode the two
components of `twoProduct` of the operands' data: the rounded product, and the
fused multiply-add of the operands and the negated product, rounded once. -/
def TwoProductRefines : Prop :=
  forall P : Primitives, P.Refines -> DeliversMul P -> DeliversFma P ->
    forall a b : Datum,
      spec (binary64.error_free.two_product a b) fun r =>
        (datumOf r.1, datumOf r.2) = binary64.twoProduct (datumOf a) (datumOf b)

/-- TwoSum is exact. In every format, without a premise, the obligation
`TwoSumExact` of the specification holds. The results of `two_sum` on operands
with the values `x` and `y` therefore satisfy `s + e = x + y` whenever both are
finite. -/
def TwoSumExactHolds : Prop :=
  (forall F : Format, F.TwoSumExact) /\
  (forall P : Primitives, P.Refines -> DeliversAdd P -> DeliversSub P ->
    forall (a b : Datum) (x y : Real),
      (datumOf a).toReal = some x -> (datumOf b).toReal = some y ->
      spec (binary64.error_free.two_sum a b) fun r =>
        forall s e : Real,
          (datumOf r.1).toReal = some s -> (datumOf r.2).toReal = some e -> s + e = x + y)

/-- TwoProduct is exact where the error is representable. In every format,
without a premise, the obligation `TwoProductExact` of the specification holds.
The results of `two_product` on operands with the values `x` and `y` therefore
satisfy `s + e = x * y` whenever both are finite and `|x * y|` is at least
`2 ^ (-969)`. -/
def TwoProductExactHolds : Prop :=
  (forall F : Format, F.TwoProductExact) /\
  (forall P : Primitives, P.Refines -> DeliversMul P -> DeliversFma P ->
    forall (a b : Datum) (x y : Real),
      (datumOf a).toReal = some x -> (datumOf b).toReal = some y ->
      (2 : Real) ^ (-969 : Int) <= |x * y| ->
      spec (binary64.error_free.two_product a b) fun r =>
        forall s e : Real,
          (datumOf r.1).toReal = some s -> (datumOf r.2).toReal = some e -> s + e = x * y)

end Kalyx.Statements.Binary64

end
