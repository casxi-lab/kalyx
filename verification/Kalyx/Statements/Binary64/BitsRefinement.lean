module

public import Kalyx.Statements.Binary64.EftCode
public import Kalyx.Spec.Binary64.Neighbours

/-!
# Refinement statements about the integer code on patterns

Each function of `src/binary64.rs` returns for every pattern, and its result is
that of the function on patterns of `Kalyx.Spec.Binary64` with the same meaning
(`docs/components/binary64/contract.md`, FP-R01 and FP-R03). What these functions
mean for the encoded data is proved of the specification: `BitPatternDecoding`
for the operations and `ComparisonsAndOrder` for the comparisons, `NeighbourSteps`
for the neighbours. No statement here has a premise: the code is integer code and
calls no primitive operation.

`spec m p` says that `m` returns a value and that `p` holds of it, so the
statements exclude the overflow panic of the steps `bits + 1` and `bits - 1`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64Eft
open Kalyx.Spec.Binary64

namespace Kalyx.Statements.Binary64

open EftCode

/-- `from_bits` and `to_bits` keep all 64 bits, and `classify`, `sign_bit`,
`is_nan`, `is_infinite`, `is_finite`, `is_zero`, `negate`, `abs` and `identical`
are the functions of the specification on every pattern. `negate` and `abs` are
exact to the bit on NaN too; `identical` alone identifies the NaN patterns. -/
def BitOperationsRefine : Prop :=
  (forall w : U64, spec (binary64.Binary64.from_bits w) fun r => bitsOf r = w.bv) /\
  (forall a : Datum,
    spec (binary64.Binary64.to_bits a) (fun w => w.bv = bitsOf a) /\
    spec (binary64.classify a) (fun c => classOf c = classifyBits (bitsOf a)) /\
    spec (binary64.sign_bit a) (fun r => r = signBit (bitsOf a)) /\
    spec (binary64.is_nan a) (fun r => r = isNanBits (bitsOf a)) /\
    spec (binary64.is_infinite a) (fun r => r = isInfiniteBits (bitsOf a)) /\
    spec (binary64.is_finite a) (fun r => r = isFiniteBits (bitsOf a)) /\
    spec (binary64.is_zero a) (fun r => r = isZeroBits (bitsOf a)) /\
    spec (binary64.negate a) (fun r => bitsOf r = negateBits (bitsOf a)) /\
    spec (binary64.abs a) (fun r => bitsOf r = absBits (bitsOf a))) /\
  (forall a b : Datum,
    spec (binary64.identical a b) fun r => r = identicalBits (bitsOf a) (bitsOf b))

/-- `less`, `less_or_equal` and `equal` are the numerical comparisons of the
specification on every two patterns: false when either is NaN, with `-0 = +0`. -/
def ComparisonsRefine : Prop :=
  forall a b : Datum,
    spec (binary64.less a b) (fun r => r = lessBits (bitsOf a) (bitsOf b)) /\
    spec (binary64.less_or_equal a b) (fun r => r = lessOrEqualBits (bitsOf a) (bitsOf b)) /\
    spec (binary64.equal a b) (fun r => r = equalBits (bitsOf a) (bitsOf b))

/-- `next_up` and `next_down` are the steps of the specification on every
pattern: a NaN is returned unchanged, both zeros step to the smallest magnitude,
the largest finite magnitudes step to the infinities, and an infinity is its own
neighbour in its own direction. -/
def NeighboursRefine : Prop :=
  forall a : Datum,
    spec (binary64.next_up a) (fun r => bitsOf r = nextUpBits (bitsOf a)) /\
    spec (binary64.next_down a) (fun r => bitsOf r = nextDownBits (bitsOf a))

end Kalyx.Statements.Binary64

end
