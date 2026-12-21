module

public import Kalyx.Spec.Binary64.Normalize
public import Kalyx.Spec.Binary64.Primitives

/-!
# Statements about Part 1 binary64 concrete witnesses

Registered Part 1 witness statements instantiating `binary64` on concrete real
values and 64-bit patterns:
* `RoundingAndOperationWitnesses`: neighbours and ties-to-even rounding of
  `1 + 2^-53` and `2^53 + 1`, exact nearest representation and non-representability
  of `1/10`, overflow at `+2^1024` and `-2^1024`, `1 + 1 = 2`,
  `TwoSum (-0) (-0) = (-0, +0)`, and `(+1)/(-inf) = -0`, `(-1)/(-inf) = +0`.
* `BitComparisonAndNormalizeWitnesses`: `ofBits` decoding of `1`, `2^-1074`,
  `+inf`, `-0`, and two distinct NaN patterns; IEEE comparisons on `-1`, `1`,
  `-0`, `+0`, and `-2`; and `normalizePositive` boundary witnesses.
-/

@[expose] public section

namespace Kalyx.Statements.Binary64

open Kalyx.Spec.Binary64

/-- Concrete `binary64` rounding, tie-breaking, overflow, operation, and EFT
witnesses (Part 1). -/
def RoundingAndOperationWitnesses : Prop :=
  (binary64.down (1 + (2 : Real) ^ (-53 : Int)) = 1 /\
    binary64.up (1 + (2 : Real) ^ (-53 : Int)) = 1 + (2 : Real) ^ (-52 : Int) /\
    binary64.nearest (1 + (2 : Real) ^ (-53 : Int)) =
      binary64.choose (1 + (2 : Real) ^ (-53 : Int)) 1 (1 + (2 : Real) ^ (-52 : Int))) /\
  binary64.nearest (1 + (2 : Real) ^ (-53 : Int)) = 1 /\
  binary64.nearest ((2 : Real) ^ 53 + 1) = (2 : Real) ^ 53 /\
  binary64.nearest (1 / 10) = 3602879701896397 / 36028797018963968 /\
  Not (binary64.repr (1 / 10 : Real)) /\
  (binary64.round .nearestEven ((2 : Real) ^ (1024 : Int)) = .inf false /\
    binary64.round .nearestEven (-((2 : Real) ^ (1024 : Int))) = .inf true) /\
  ((binary64.add .nearestEven (binary64.ofValue false 1) (binary64.ofValue false 1)).toReal = some 2 /\
    binary64.round .nearestEven 1 = binary64.ofValue false 1) /\
  binary64.twoSum (.zero true) (.zero true) = (.zero true, .zero false) /\
  (binary64.div .nearestEven (binary64.ofValue false 1) (.inf true) = .zero true /\
    binary64.div .nearestEven (binary64.ofValue true (-1)) (.inf true) = .zero false)

/-- Concrete `binary64` bit-decoding, comparison, and positive-normalization
witnesses (Part 1). -/
def BitComparisonAndNormalizeWitnesses : Prop :=
  ((ofBits 0x3ff0000000000000#64).toReal = some 1 /\
    (ofBits 0x0000000000000001#64).toReal = some ((2 : Real) ^ (-1074 : Int)) /\
    ofBits 0x7ff0000000000000#64 = .inf false /\
    ofBits 0x8000000000000000#64 = .zero true /\
    ofBits 0x7ff8000000000000#64 = .nan /\
    ofBits 0xfff8000000000000#64 = .nan) /\
  ((ofBits 0xbff0000000000000#64).lt (ofBits 0x3ff0000000000000#64) /\
    Not ((ofBits 0x8000000000000000#64).lt (ofBits 0x0000000000000000#64)) /\
    (ofBits 0xc000000000000000#64).lt (ofBits 0xbff0000000000000#64)) /\
  (normalizePositive 0x0000000000000001#64 = (oneBits, -1074) /\
    normalizePositive 0x000fffffffffffff#64 = (0x3ffffffffffffffe#64, -1023) /\
    normalizePositive 0x0010000000000000#64 = (oneBits, -1022) /\
    normalizePositive 0x7fefffffffffffff#64 = (0x3fffffffffffffff#64, 1023) /\
    normalizePositive 0x3fb999999999999a#64 = (0x3ff999999999999a#64, -4))

end Kalyx.Statements.Binary64

end
