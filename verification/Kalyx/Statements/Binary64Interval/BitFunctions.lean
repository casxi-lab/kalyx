module

public import Kalyx.Statements.Binary64Interval.Code

/-!
# Refinement statements about the integer code that the intervals use

Seven functions of `src/binary64.rs`, in the translation of the target of the
intervals: each returns for every pattern, and its result is that of the function
on patterns of `Kalyx.Spec.Binary64` with the same meaning
(`docs/components/binary64/contract.md`, FP-R01), to the bit, a NaN operand
included. What these functions mean for the encoded data is stated of the
specification: `BitPatternDecoding` for the tests and the negation and
`ComparisonsAndOrder` for `less` and `equal`, both in `Kalyx.Statements.Binary64`.
No statement here has a premise.

`Kalyx.Statements.Binary64Directed.BitFunctions` states the same of six of them in
the translation of another target. The tools translate the code once for each
target, so neither module speaks of the functions of the other.

`spec m p` says that `m` returns a value and that `p` holds of it, so each
statement excludes a panic.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64Interval
open Kalyx.Spec.Binary64

namespace Kalyx.Statements.Binary64Interval

/-- `sign_bit` returns `signBit` of the pattern, for every pattern: whether bit 63
is set, for a NaN and a zero too. -/
def SignBitRefines : Prop :=
  forall a : Datum, spec (binary64.sign_bit a) fun r => r = signBit (bitsOf a)

/-- `is_nan` returns `isNanBits` of the pattern, for every pattern: true for every
NaN pattern of either sign, and false for the infinities. -/
def IsNanRefines : Prop :=
  forall a : Datum, spec (binary64.is_nan a) fun r => r = isNanBits (bitsOf a)

/-- `is_infinite` returns `isInfiniteBits` of the pattern, for every pattern: true
for the two infinities only, and false for a NaN. -/
def IsInfiniteRefines : Prop :=
  forall a : Datum, spec (binary64.is_infinite a) fun r => r = isInfiniteBits (bitsOf a)

/-- `is_zero` returns `isZeroBits` of the pattern, for every pattern: true for `+0`
and `-0` only. -/
def IsZeroRefines : Prop :=
  forall a : Datum, spec (binary64.is_zero a) fun r => r = isZeroBits (bitsOf a)

/-- `negate` returns `negateBits` of the pattern, for every pattern: bit 63 is
flipped and the other bits stay, for a NaN too. -/
def NegateRefines : Prop :=
  forall a : Datum, spec (binary64.negate a) fun r => bitsOf r = negateBits (bitsOf a)

/-- `less` returns `lessBits` of the patterns, for every two patterns: the numerical
comparison, false when either operand is NaN, with `-0 = +0`. -/
def LessRefines : Prop :=
  forall a b : Datum, spec (binary64.less a b) fun r => r = lessBits (bitsOf a) (bitsOf b)

/-- `equal` returns `equalBits` of the patterns, for every two patterns: the numerical
equality, false when either operand is NaN, with `-0 = +0`. -/
def EqualRefines : Prop :=
  forall a b : Datum, spec (binary64.equal a b) fun r => r = equalBits (bitsOf a) (bitsOf b)

end Kalyx.Statements.Binary64Interval

end
