module

public import Kalyx.Statements.Binary64DoubleDouble.Code

/-!
# Refinement statements about the integer code that double-double numbers use

Three functions of `src/binary64.rs`, in the translation of the target of
double-double numbers: each returns for every pattern, and its result is that of the
function on patterns of `Kalyx.Spec.Binary64` with the same meaning
(`docs/components/binary64/contract.md`, FP-R01), to the bit, a NaN operand
included. What these functions mean for the encoded data is stated of the
specification, in `BitPatternDecoding` of `Kalyx.Statements.Binary64`. No statement
here has a premise: the code is integer code and calls no function that the
extraction cuts.

`Kalyx.Statements.Binary64Directed.BitFunctions` states the same of these functions
in the translation of another target. The tools translate the code once for each
target, so neither module speaks of the functions of the other.

`spec m p` says that `m` returns a value and that `p` holds of it, so each
statement excludes a panic.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64DoubleDouble
open Kalyx.Spec.Binary64

namespace Kalyx.Statements.Binary64DoubleDouble

/-- `is_finite` returns `isFiniteBits` of the pattern, for every pattern: false for
the infinities and every NaN pattern, and true otherwise. -/
def IsFiniteRefines : Prop :=
  forall a : Datum, spec (binary64.is_finite a) fun r => r = isFiniteBits (bitsOf a)

/-- `is_zero` returns `isZeroBits` of the pattern, for every pattern: true for `+0`
and `-0` only. -/
def IsZeroRefines : Prop :=
  forall a : Datum, spec (binary64.is_zero a) fun r => r = isZeroBits (bitsOf a)

/-- `negate` of `src/binary64.rs` returns `negateBits` of the pattern, for every
pattern: bit 63 is flipped and the other bits stay, for a NaN too. The negation of a
stored number is another function, of which `DoubleDoubleNegateRefines` speaks. -/
def NegateRefines : Prop :=
  forall a : Datum, spec (binary64.negate a) fun r => bitsOf r = negateBits (bitsOf a)

end Kalyx.Statements.Binary64DoubleDouble

end
