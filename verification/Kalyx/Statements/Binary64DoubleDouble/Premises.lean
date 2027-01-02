module

public import Kalyx.Statements.Binary64DoubleDouble.Code

/-!
# Double-double numbers: the premises can be met together

The statements about the extracted double-double arithmetic assume what
`Kalyx.Statements.Binary64DoubleDouble.Code` states of the six functions that the
extraction cuts. A premise that no function could meet would make them true of any
code, and one that every function meets would say nothing. The statement here says
that neither is the case, with functions of the code's types. It does not say that
the functions of Rust meet the premises.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64DoubleDouble
open Kalyx.Spec.Binary64

namespace Kalyx.Statements.Binary64DoubleDouble

/-- The premises can be met together, and they are not empty: for each of the six a
function of the same type is named that does not meet it. The statement has no
premise, and it speaks of functions of the code's types, not of those of Rust.

1. A provider that meets `Primitives.Refines` exists together with six functions, of
   which three deliver its addition, multiplication and fused multiply-add, two
   compute TwoSum and TwoProduct, and one returns for every message.
2. Of no such provider does a function that returns its first operand deliver the
   addition (`1 + 1`), the multiplication (`2 * 2`) or the fused multiply-add
   (`1 * 1 + 1`).
3. A product followed by a sum, each rounded to nearest as the premises on
   `nearest_mul` and `nearest_add` say, does not deliver the fused multiply-add:
   at `a = b = 1 + 2 ^ (-52)` and `c = -(1 + 2 ^ (-51))` two roundings give `0`
   and one gives `2 ^ (-104)`.
4. The rounded sum with the error `+0` for all operands is not TwoSum: at `1` and
   `2 ^ (-53)` the sum rounds to `1` and the error is `2 ^ (-53)`. Neither is the
   rounded product with the error `+0` TwoProduct: the square of `1 + 2 ^ (-52)`
   rounds to `1 + 2 ^ (-51)` and the error is `2 ^ (-104)`.
5. A function that panics for every message does not meet the premise on `text`. -/
def DoubleDoublePremisesSatisfiable : Prop :=
  (exists (P : Primitives) (add mul : Datum -> Datum -> Result Datum)
      (fma : Datum -> Datum -> Datum -> Result Datum)
      (twoSum twoProduct : Datum -> Datum -> Result (Prod Datum Datum))
      (text : Str -> Result String),
    P.Refines /\ Delivers2 add P.add /\ Delivers2 mul P.mul /\ Delivers3 fma P.fma /\
      ComputesTwoSum twoSum /\ ComputesTwoProduct twoProduct /\ Returns text) /\
  (forall P : Primitives, P.Refines ->
    Not (Delivers2 (fun a _ => ok a) P.add) /\
    Not (Delivers2 (fun a _ => ok a) P.mul) /\
    Not (Delivers3 (fun a _ _ => ok a) P.fma) /\
    (forall add mul : Datum -> Datum -> Result Datum,
      Delivers2 add P.add -> Delivers2 mul P.mul ->
        Not (Delivers3 (fun a b c => mul a b >>= fun p => add p c) P.fma)) /\
    Not (ComputesTwoSum fun a b =>
      ok (patternOf (P.add (bitsOf a) (bitsOf b)), patternOf (zeroBits false))) /\
    Not (ComputesTwoProduct fun a b =>
      ok (patternOf (P.mul (bitsOf a) (bitsOf b)), patternOf (zeroBits false)))) /\
  Not (Returns fun _ => fail .panic)

end Kalyx.Statements.Binary64DoubleDouble

end
