module

public import Kalyx.Statements.Binary64Directed.Code

/-!
# The premises of the refinement statements about directed rounding

The statements about `add`, `sub`, `mul`, `div` and `sqrt` of
`src/binary64/directed.rs` take the premises of
`Kalyx.Statements.Binary64Directed.Code` on the six functions that the extraction
cuts. A premise that no function could meet would make them true of any code, and
one that every function meets would say nothing. The statement here says that
neither is the case, with functions of the code's types. It does not say that the
functions of Rust meet the premises.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64Directed
open Kalyx.Spec.Binary64

namespace Kalyx.Statements.Binary64Directed

/-- The premises can be met together, and they are not empty.

1. A provider that meets `Primitives.Refines` exists together with six functions
   of the code's types, of which five deliver its operations and one computes
   TwoSum.
2. Of no such provider does a function that returns its first operand deliver the
   addition (`1 + 1`), the multiplication (`2 * 2`), the division (`4 / 2`), the
   square root (`sqrt 4`) or the fused multiply-add (`1 * 1 + 1`).
3. A product followed by a sum, each rounded to nearest as the premises on
   `nearest_mul` and `nearest_add` say, does not deliver the fused multiply-add:
   at `a = b = 1 + 2 ^ (-52)` and `c = -(1 + 2 ^ (-51))` two roundings give `0`
   and one gives `2 ^ (-104)`.
4. The rounded sum with the error `+0` for all operands is not TwoSum: at `1` and
   `2 ^ (-53)` the sum rounds to `1` and the error is `2 ^ (-53)`. -/
def DirectedPremisesSatisfiable : Prop :=
  (exists (P : Primitives) (add mul div : Datum -> Datum -> Result Datum)
      (sqrt : Datum -> Result Datum) (fma : Datum -> Datum -> Datum -> Result Datum)
      (twoSum : Datum -> Datum -> Result (Prod Datum Datum)),
    P.Refines /\ Delivers2 add P.add /\ Delivers2 mul P.mul /\ Delivers2 div P.div /\
      Delivers1 sqrt P.sqrt /\ Delivers3 fma P.fma /\ ComputesTwoSum twoSum) /\
  (forall P : Primitives, P.Refines ->
    Not (Delivers2 (fun a _ => ok a) P.add) /\
    Not (Delivers2 (fun a _ => ok a) P.mul) /\
    Not (Delivers2 (fun a _ => ok a) P.div) /\
    Not (Delivers1 (fun a => ok a) P.sqrt) /\
    Not (Delivers3 (fun a _ _ => ok a) P.fma) /\
    (forall add mul : Datum -> Datum -> Result Datum,
      Delivers2 add P.add -> Delivers2 mul P.mul ->
        Not (Delivers3 (fun a b c => mul a b >>= fun p => add p c) P.fma)) /\
    Not (ComputesTwoSum fun a b =>
      ok (patternOf (P.add (bitsOf a) (bitsOf b)), patternOf (zeroBits false))))

end Kalyx.Statements.Binary64Directed

end
