module

public import Kalyx.Statements.Binary64Directed.Code

/-!
# Refinement statements about the integer code that directed rounding uses

Nine functions of `src/binary64.rs`, in the translation of the target of directed
rounding: each returns for every pattern, and its result is that of the function
on patterns of `Kalyx.Spec.Binary64` with the same meaning
(`docs/components/binary64/contract.md`, FP-R01 and FP-R03), to the bit, a NaN
operand included. What these functions mean for the encoded data is stated of the
specification: `BitPatternDecoding` for the tests and the negation,
`ComparisonsAndOrder` for `less` and `NeighbourSteps` for the neighbours, all in
`Kalyx.Statements.Binary64`. No statement here has a premise: the code is integer
code and calls no function that the extraction cuts.

`Kalyx.Statements.Binary64.BitsRefinement` states the same of the translation of
another target. The tools translate the code once for each target, so neither
module speaks of the functions of the other.

`spec m p` says that `m` returns a value and that `p` holds of it, so the
statements exclude the overflow panic of the steps `bits + 1` and `bits - 1`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64Directed
open Kalyx.Spec.Binary64

namespace Kalyx.Statements.Binary64Directed

/-! ## Tests, the negation and the comparison -/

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

/-- `is_finite` returns `isFiniteBits` of the pattern, for every pattern: false for
the infinities and every NaN pattern, and true otherwise. -/
def IsFiniteRefines : Prop :=
  forall a : Datum, spec (binary64.is_finite a) fun r => r = isFiniteBits (bitsOf a)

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

/-! ## Neighbours -/

/-- `next_up` returns `nextUpBits` of the pattern, for every pattern: a NaN and `+inf`
are returned as they are, both zeros step to the smallest positive pattern, and every
other pattern steps by one toward `+inf`, which the largest finite one reaches. -/
def NextUpRefines : Prop :=
  forall a : Datum, spec (binary64.next_up a) fun r => bitsOf r = nextUpBits (bitsOf a)

/-- `next_down` returns `nextDownBits` of the pattern, for every pattern: the mirror
image of `next_up`, so it returns a NaN and `-inf` as they are. -/
def NextDownRefines : Prop :=
  forall a : Datum, spec (binary64.next_down a) fun r => bitsOf r = nextDownBits (bitsOf a)

end Kalyx.Statements.Binary64Directed

end
