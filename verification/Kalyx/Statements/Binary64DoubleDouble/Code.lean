module

public import KalyxGen.Binary64DoubleDouble.Funs
public import Kalyx.Spec.Binary64.DoubleDouble

/-!
# The extracted code of double-double numbers: its values, answers and premises

How the values of `src/binary64/double_double.rs` and of what it uses, as Aeneas
translates them into `KalyxGen.Binary64DoubleDouble`, stand for the patterns and
stored numbers of `Kalyx.Spec.Binary64`, and what the refinement statements assume
of the six functions that the extraction cuts.

`bitsOf` reads all 64 bits of a value of the code and `patternsOf` the 128 bits of a
stored number; `patternOf` and `storedOf` are their inverses. Every pair of patterns
is a stored number here, so the statements about single functions also cover fields
that no constructor gives.

A fault of the code is read by its kind, its span and its cause frames, which
follow from the translated `Error::new`. Its message is part of no statement.

## The premises

The code calls the primitives, `two_sum` and `two_product` only through the five
private functions `nearest_add`, `nearest_mul`, `nearest_fma`, `sum_and_error` and
`product_and_error`, each of which makes one call, and it builds the message of a
fault in the private function `text`. The extraction cuts these six, so they are
declarations without a body in the generated code, and nothing is known about them
there. A statement takes as hypotheses what the contract
(`docs/components/binary64/contract.md`) states of those that the code reaches on the
operands of which the statement speaks.

- `DeliversAdd P`, `DeliversMul P` and `DeliversFma P` say that the function returns
  for all operands, NaN, infinities and subnormal values included, and that its
  result decodes to the same datum as the result of the provider `P` on the patterns
  of the operands. Together with `P.Refines` it is the exact result rounded once to
  nearest, ties to even, with the special values of IEEE 754.
- `DeliversTwoSum` and `DeliversTwoProduct` say that the function returns for all
  operands and that its two results decode to `Format.twoSum` and
  `Format.twoProduct` of the operands' data, NaN and the infinities included. These
  are the conclusions of `TwoSumRefines` and `TwoProductRefines` of
  `Kalyx.Statements.Binary64`, which speak of `two_sum` and `two_product` in the
  translation of another target and have premises on the primitives: the first on
  the addition and the subtraction, the second on the multiplication and the fused
  multiply-add. So `DeliversTwoSum` also rests on the hardware subtraction. Neither
  premise says that the two results sum to the exact sum or product;
  `TwoSumExactHolds` and `TwoProductExactHolds` of `Kalyx.Statements.Binary64` state
  for every format when they do.
- `TextReturns` says that `text` returns for every message, and not what it returns.

That each of the private functions makes only its one call, and that the texts of
the two translations agree, is established by review.

The premises say nothing about the bits of a NaN result. That a function gives the
same bits for the same operands, which Rust does not promise for a NaN result, is no
premise but the form of the generated declarations, which are functions; no statement
speaks of the bits of a NaN that one of them returned. `P` is universally quantified
in the statements, and none of this is an axiom.

Other modules use some of these names. In `Kalyx.Statements.Binary64Directed` they
say the same of the private functions of `src/binary64/directed.rs`; in
`Kalyx.Statements.Binary64Interval`, `DeliversAdd` and `DeliversMul` are about the
directed sum and the directed product.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64DoubleDouble
open Kalyx.Spec.Binary64

namespace Kalyx.Statements.Binary64DoubleDouble

/-! ## Values -/

/-- The struct `Binary64` of `src/binary64.rs`, which holds a `u64`. -/
abbrev Datum := KalyxGen.Binary64DoubleDouble.binary64.Binary64

/-- The 64-bit pattern of a value of the code. -/
def bitsOf (a : Datum) : BitVec 64 := a.bits.bv

/-- The value of the code with the pattern `w`, the inverse of `bitsOf`. -/
def patternOf (w : BitVec 64) : Datum := { bits := UScalar.mk w }

/-- The datum that a value of the code encodes. -/
noncomputable def datumOf (a : Datum) : Fp binary64 := ofBits (bitsOf a)

/-- The struct `DoubleDouble`: the two parts, which need not satisfy the
invariant. -/
abbrev Stored := KalyxGen.Binary64DoubleDouble.binary64.double_double.DoubleDouble

/-- The two patterns of a stored number. -/
def patternsOf (d : Stored) : DoubleDoubleBits := DoubleDoubleBits.mk (bitsOf d.hi) (bitsOf d.lo)

/-- The stored number with the two patterns, the inverse of `patternsOf`. -/
def storedOf (d : DoubleDoubleBits) : Stored := { hi := patternOf d.hi, lo := patternOf d.lo }

/-! ## Answers and faults -/

/-- The struct `Error` of `src/error.rs`. -/
abbrev Failure := KalyxGen.Binary64DoubleDouble.error.Error

/-- The kind of the code for a fault of the specification. -/
def kindOf : ScalarFault -> error.FaultKind
  | .invalidInterval => .InvalidInterval
  | .divisionByZero => .DivisionByZero
  | .outsideDomain => .OutsideDomain

/-- The error `e` is the fault `k`, without a span and without a cause frame. Its
message is not said. -/
def Reports (k : ScalarFault) (e : Failure) : Prop :=
  e.cause = .Fault (kindOf k) /\ e.span = none /\ e.frames.val = []

/-- A constructor of the code answers as that of the specification: a value that
`read` takes to the same patterns, or a fault of the same kind, without a span and
without a cause frame. -/
def Answers {A B : Type} (read : A -> B) :
    core.result.Result A Failure -> Except ScalarFault B -> Prop
  | .Ok r, .ok s => read r = s
  | .Err e, .error k => Reports k e
  | _, _ => False

/-- The function `f` of the code computes the operation `g` on stored numbers: it
returns for every two of them, valid or not, and its result is that of `g` on their
patterns, to the bit, `None` included. -/
def Computes (f : Stored -> Stored -> Result (Option Stored))
    (g : DoubleDoubleBits -> DoubleDoubleBits -> Option DoubleDoubleBits) : Prop :=
  forall a b : Stored,
    spec (f a b) fun r => r.map patternsOf = g (patternsOf a) (patternsOf b)

/-! ## Agreement with an operation on patterns -/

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

/-- `f` returns for all operands, and its two results encode the TwoProduct of the
format `binary64` on their data, NaN and the infinities included. -/
def ComputesTwoProduct (f : Datum -> Datum -> Result (Prod Datum Datum)) : Prop :=
  forall a b : Datum,
    spec (f a b) fun r =>
      (datumOf r.1, datumOf r.2) = binary64.twoProduct (datumOf a) (datumOf b)

/-- `text` returns for every message; what it returns is not said. -/
def Returns (text : Str -> Result String) : Prop :=
  forall message : Str, spec (text message) fun _ => True

/-! ## Premises on the cut functions -/

/-- The premise on `nearest_add`. -/
def DeliversAdd (P : Primitives) : Prop := Delivers2 binary64.double_double.nearest_add P.add

/-- The premise on `nearest_mul`. -/
def DeliversMul (P : Primitives) : Prop := Delivers2 binary64.double_double.nearest_mul P.mul

/-- The premise on `nearest_fma`, whose operands are the two factors and the
summand. -/
def DeliversFma (P : Primitives) : Prop := Delivers3 binary64.double_double.nearest_fma P.fma

/-- The premise on `sum_and_error`, whose results are the rounded sum and its
error. -/
def DeliversTwoSum : Prop := ComputesTwoSum binary64.double_double.sum_and_error

/-- The premise on `product_and_error`, whose results are the rounded product and
the fused multiply-add of the operands and the negated product. That the second is
the error of the first, which needs a product that is not too small, is not said. -/
def DeliversTwoProduct : Prop := ComputesTwoProduct binary64.double_double.product_and_error

/-- The premise on `text` of `src/binary64/double_double.rs`. -/
def TextReturns : Prop := Returns binary64.double_double.text

end Kalyx.Statements.Binary64DoubleDouble

end
