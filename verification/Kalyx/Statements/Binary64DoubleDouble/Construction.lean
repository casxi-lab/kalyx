module

public import Kalyx.Statements.Binary64DoubleDouble.Code

/-!
# Refinement statements about the constructors, the parts and the negation

The functions of `src/binary64/double_double.rs` that check, normalize, build, read
and negate a stored number (`docs/components/binary64/contract.md`, Double-double
arithmetic). Each statement but that about `nonfinite_input`, which has no operand,
speaks of every pattern or of every stored pair of parts, also of a pair that no
constructor gives, and compares all bits of the numbers. For the results of the cut
`sum_and_error`, of which only the data are known, this is possible because only
finite parts are stored, and two finite patterns of one datum are equal.

Four of the eight statements have a premise. `NormalizeRefines` and
`FromPartsRefines` take the one on `sum_and_error`, and `Primitives.Refines` for the
provider with which the specification computes; `NonfiniteInputRefines`,
`FromBinary64Refines` and `FromPartsRefines`, whose functions can build a fault,
take the one on `text`. A fault is known by its kind, its missing span and its empty
list of cause frames; its message is not said.

That the constructors lose nothing of the value of their operands is said of the
code in `DoubleDoubleCodeConstruction`.

`spec m p` says that `m` returns a value and that `p` holds of it, so each
statement excludes a panic.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64DoubleDouble
open Kalyx.Spec.Binary64

namespace Kalyx.Statements.Binary64DoubleDouble

/-! ## Checks and normalization -/

/-- `finite` returns `finiteBits` of the pattern, for every pattern and without a
premise: the same pattern when it is finite, with the sign of a zero, and `None`
for an infinity or a NaN. -/
def FiniteRefines : Prop :=
  forall a : Datum,
    spec (binary64.double_double.finite a) fun r => r.map bitsOf = finiteBits (bitsOf a)

/-- `normalize` returns for every two patterns, finite or not, what `P.ddNormalize`
gives on them, to the bit: the two results of TwoSum with a zero low part stored as
`+0`, or `None` exactly when one of the two is not finite. This includes the corner in
which the rounded sum is finite and its error is not, and the order of the two parts,
on which the corner depends. The premises are `Primitives.Refines` and the one on
`sum_and_error`. That the result has the sum of the parts is not said here. -/
def NormalizeRefines : Prop :=
  forall P : Primitives, P.Refines -> DeliversTwoSum -> forall h l : Datum,
    spec (binary64.double_double.normalize h l) fun r =>
      r.map patternsOf = P.ddNormalize (bitsOf h) (bitsOf l)

/-! ## Construction -/

/-- `nonfinite_input`, which has no operand, returns the fault `OutsideDomain`
without a span and without a cause frame. The premise is that `text` returns; the
message of the fault is not said. -/
def NonfiniteInputRefines : Prop :=
  TextReturns -> spec binary64.double_double.nonfinite_input (Reports .outsideDomain)

/-- `from_binary64` returns for every pattern what `ddFromBinary64` gives on it: a
finite pattern itself, the sign of a zero included, with the low part `+0`, to the
bit, and for an infinity or a NaN the fault `OutsideDomain` without a span and
without a cause frame. The premise is that `text` returns; the message of the fault
is not said. -/
def FromBinary64Refines : Prop :=
  TextReturns -> forall a : Datum,
    spec (binary64.double_double.DoubleDouble.from_binary64 a) fun r =>
      Answers patternsOf r (ddFromBinary64 (bitsOf a))

/-- `from_parts` returns for every two patterns what `P.ddFromParts` gives on them:
the fault `OutsideDomain`, without a span and without a cause frame, when one of them
is not finite, and otherwise the normalized pair of `P.ddNormalize`, to the bit, or its
`None`, which is a result and no fault. The premises are `Primitives.Refines` and those
on `sum_and_error` and `text`; the message of the fault is not said. -/
def FromPartsRefines : Prop :=
  forall P : Primitives, P.Refines -> DeliversTwoSum -> TextReturns -> forall h l : Datum,
    spec (binary64.double_double.DoubleDouble.from_parts h l) fun r =>
      Answers (Option.map patternsOf) r (P.ddFromParts (bitsOf h) (bitsOf l))

/-! ## Access and negation -/

/-- `high` returns the high part of every stored pair, to the bit and without a
premise. -/
def HighRefines : Prop :=
  forall d : Stored,
    spec (binary64.double_double.DoubleDouble.high d) fun r => bitsOf r = (patternsOf d).hi

/-- `low` returns the low part of every stored pair, to the bit and without a
premise. -/
def LowRefines : Prop :=
  forall d : Stored,
    spec (binary64.double_double.DoubleDouble.low d) fun r => bitsOf r = (patternsOf d).lo

/-- `DoubleDouble::negate` returns `ddNegate` of every stored pair, to the bit and
without a premise: the sign bit of both parts is flipped, but a low part that is a
zero, of either sign, gives `+0`. -/
def DoubleDoubleNegateRefines : Prop :=
  forall d : Stored,
    spec (binary64.double_double.DoubleDouble.negate d) fun r =>
      patternsOf r = ddNegate (patternsOf d)

end Kalyx.Statements.Binary64DoubleDouble

end
