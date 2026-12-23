module

public import KalyxGen.Binary64Eft.Funs
public import Kalyx.Spec.Binary64.Primitives

/-!
# The extracted scalar code: its values and the premises on its primitives

How the values of `src/binary64.rs` and `src/binary64/error_free.rs`, as Aeneas
translates them into `KalyxGen.Binary64Eft`, stand for the patterns, classes and
data of `Kalyx.Spec.Binary64`, and what the refinement statements assume of the
four operations that the extraction cuts.

`bitsOf` reads all 64 bits of a value of the code and `patternOf` is its
inverse, so no difference between two values is lost; `classOf` maps the five
classes one to one. `datumOf` decodes the pattern, which identifies the NaN
patterns and nothing else: the contract
(`docs/components/binary64/contract.md`) lets a returned NaN have any payload.

## The premises

`src/binary64/primitive.rs` computes with `f64`, which the tools do not
translate, so `add`, `sub`, `mul` and `fma` are declarations without a body in
the generated code, and nothing is known about them there. A statement about a
function that calls them takes what the contract states as hypotheses: a
provider `P` of operations on patterns meets `Primitives.Refines`, and each
called operation delivers that of `P`. `DeliversAdd` and its siblings say this:

- the operation returns for all operands, NaN, infinities and subnormal values
  included, since it neither panics nor loops;
- its result decodes to the same datum as the result of `P` on the patterns of
  the operands, so together with `P.Refines` it is the exact result rounded once
  to nearest, ties to even, with the special values of IEEE 754.

They say nothing about the bits of a NaN result, nor about the two primitives
`div` and `sqrt`, which this code does not reach. That an operation gives the same
bits for the same operands, which Rust does not promise for a NaN result, is no
premise but the form of the generated declarations, which are functions; no
statement speaks of the bits of a NaN that an operation returned. `P` is
universally quantified in the statements, and none of this is an axiom.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64Eft
open Kalyx.Spec.Binary64

namespace Kalyx.Statements.Binary64.EftCode

/-! ## Values -/

/-- The struct `Binary64` of `src/binary64.rs`, which holds a `u64`. -/
abbrev Datum := KalyxGen.Binary64Eft.binary64.Binary64

/-- The 64-bit pattern of a value of the code. -/
def bitsOf (a : Datum) : BitVec 64 := a.bits.bv

/-- The value of the code with the pattern `w`, the inverse of `bitsOf`. -/
def patternOf (w : BitVec 64) : Datum := { bits := UScalar.mk w }

/-- The datum that a value of the code encodes. -/
noncomputable def datumOf (a : Datum) : Fp binary64 := ofBits (bitsOf a)

/-- The class that a value of the enum `Binary64Class` names. -/
def classOf : KalyxGen.Binary64Eft.binary64.Binary64Class -> Binary64Class
  | .Zero => .zero
  | .Subnormal => .subnormal
  | .Normal => .normal
  | .Infinite => .infinite
  | .Nan => .nan

/-! ## Premises on the cut operations -/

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

/-- The premise on `primitive::add`. -/
def DeliversAdd (P : Primitives) : Prop := Delivers2 binary64.primitive.add P.add

/-- The premise on `primitive::sub`. -/
def DeliversSub (P : Primitives) : Prop := Delivers2 binary64.primitive.sub P.sub

/-- The premise on `primitive::mul`. -/
def DeliversMul (P : Primitives) : Prop := Delivers2 binary64.primitive.mul P.mul

/-- The premise on `primitive::fma`. -/
def DeliversFma (P : Primitives) : Prop := Delivers3 binary64.primitive.fma P.fma

end Kalyx.Statements.Binary64.EftCode

end
