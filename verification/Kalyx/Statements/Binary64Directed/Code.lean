module

public import KalyxGen.Binary64Directed.Funs
public import Kalyx.Statements.Binary64Directed.Delivery

/-!
# The extracted code of directed rounding: its values and its premises

How the values of `src/binary64.rs` and `src/binary64/directed.rs`, as Aeneas
translates them into `KalyxGen.Binary64Directed`, stand for the patterns and data
of `Kalyx.Spec.Binary64`, and what the refinement statements assume of the six
functions that the extraction cuts.

`bitsOf` reads all 64 bits of a value of the code and `patternOf` is its inverse,
so no difference between two values is lost. `datumOf` decodes the pattern, which
identifies the NaN patterns and nothing else: the contract
(`docs/components/binary64/contract.md`) lets a returned NaN have any payload.

## The premises

`src/binary64/directed.rs` reaches the hardware operations and `two_sum` through
six private functions, each of which makes one call: `nearest_add`, `nearest_mul`,
`nearest_div`, `nearest_sqrt`, `nearest_fma` and `sum_and_error`. The extraction
cuts them, so they are declarations without a body in the generated code, and
nothing is known about them there. A statement about a function that calls them
takes what the contract states as hypotheses: a provider `P` of operations on
patterns meets `Primitives.Refines`, and each called function but `sum_and_error`,
whose premise does not name `P`, delivers that of `P`.

- `DeliversAdd` and its four siblings say that the function returns for all
  operands, NaN, infinities and subnormal values included, and that its result
  decodes to the same datum as the result of `P` on the patterns of the operands.
  Together with `P.Refines` it is the exact result rounded once to nearest, ties
  to even, with the special values of IEEE 754.
- `DeliversTwoSum` says that `sum_and_error` returns for all operands and that its
  results decode to `Format.twoSum` of the operands' data. This is the conclusion
  of `Kalyx.Statements.Binary64.TwoSumRefines`, which speaks of `two_sum` in the
  translation of another target. It does not say that TwoSum is exact.

They say nothing about the bits of a NaN result. That a function gives the same
bits for the same operands, which Rust does not promise for a NaN result, is no
premise but the form of the generated declarations, which are functions; no
statement speaks of the bits of a NaN that one of them returned. `P` is universally
quantified in the statements, and none of this is an axiom.

`Kalyx.Statements.Binary64Interval` has premises of the same names on other
functions: there `DeliversAdd` is about the directed sum, here about the sum
rounded to nearest.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64Directed
open Kalyx.Spec.Binary64

namespace Kalyx.Statements.Binary64Directed

/-! ## Values -/

/-- The struct `Binary64` of `src/binary64.rs`, which holds a `u64`. -/
abbrev Datum := KalyxGen.Binary64Directed.binary64.Binary64

/-- The 64-bit pattern of a value of the code. -/
def bitsOf (a : Datum) : BitVec 64 := a.bits.bv

/-- The value of the code with the pattern `w`, the inverse of `bitsOf`. -/
def patternOf (w : BitVec 64) : Datum := { bits := UScalar.mk w }

/-- The datum that a value of the code encodes. -/
noncomputable def datumOf (a : Datum) : Fp binary64 := ofBits (bitsOf a)

/-- The two results of a directed helper encode the data `u` and `v`. -/
def PairIs (r : Prod Datum Datum) (u v : Fp binary64) : Prop :=
  datumOf r.1 = u /\ datumOf r.2 = v

/-- The two results of a directed helper are numbers or infinities, and `x` lies
between them. -/
def Encloses (r : Prod Datum Datum) (x : Real) : Prop :=
  exists u v : EReal, (datumOf r.1).toEReal = some u /\ (datumOf r.2).toEReal = some v /\
    u <= (x : EReal) /\ (x : EReal) <= v

/-! ## Agreement with an operation on patterns -/

/-- `Delivers2` for one operand. -/
def Delivers1 (f : Datum -> Result Datum) (g : BitVec 64 -> BitVec 64) : Prop :=
  forall a : Datum, spec (f a) fun r => datumOf r = ofBits (g (bitsOf a))

/-- The function `f` of the code delivers the operation `g` on patterns: it
returns for all operands, and its result encodes the datum that `g` gives on
their patterns. -/
def Delivers2 (f : Datum -> Datum -> Result Datum)
    (g : BitVec 64 -> BitVec 64 -> BitVec 64) : Prop :=
  forall a b : Datum, spec (f a b) fun r => datumOf r = ofBits (g (bitsOf a) (bitsOf b))

/-- `Delivers2` for three operands. -/
def Delivers3 (f : Datum -> Datum -> Datum -> Result Datum)
    (g : BitVec 64 -> BitVec 64 -> BitVec 64 -> BitVec 64) : Prop :=
  forall a b c : Datum,
    spec (f a b c) fun r => datumOf r = ofBits (g (bitsOf a) (bitsOf b) (bitsOf c))

/-- `f` returns for all operands, and its two results encode the TwoSum of the
format `binary64` on their data, NaN and the infinities included. -/
def ComputesTwoSum (f : Datum -> Datum -> Result (Prod Datum Datum)) : Prop :=
  forall a b : Datum,
    spec (f a b) fun r =>
      (datumOf r.1, datumOf r.2) = binary64.twoSum (datumOf a) (datumOf b)

/-! ## Premises on the cut functions -/

/-- The premise on `nearest_add`. -/
def DeliversAdd (P : Primitives) : Prop := Delivers2 binary64.directed.nearest_add P.add

/-- The premise on `nearest_mul`. -/
def DeliversMul (P : Primitives) : Prop := Delivers2 binary64.directed.nearest_mul P.mul

/-- The premise on `nearest_div`. -/
def DeliversDiv (P : Primitives) : Prop := Delivers2 binary64.directed.nearest_div P.div

/-- The premise on `nearest_sqrt`. -/
def DeliversSqrt (P : Primitives) : Prop := Delivers1 binary64.directed.nearest_sqrt P.sqrt

/-- The premise on `nearest_fma`, whose operands are the two factors and the
summand. -/
def DeliversFma (P : Primitives) : Prop := Delivers3 binary64.directed.nearest_fma P.fma

/-- The premise on `sum_and_error`, whose results are the rounded sum and its
error. -/
def DeliversTwoSum : Prop := ComputesTwoSum binary64.directed.sum_and_error

end Kalyx.Statements.Binary64Directed

end
