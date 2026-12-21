module

public meta import Kalyx.Spec.Binary64.Normalize
public meta import Kalyx.Spec.Binary64.Primitives

/-!
# Executable specification tests for binary64 scalar Part 1

Concrete `#guard` checks exercising:
* `binary64` format constants (`p`, `emin`, `emax`, `qmin`, `qmax`);
* 64-bit field extraction (`signBit`, `expField`, `fracField`, `magField`) and
  classification (`classifyBits`, `isNanBits`, `isInfiniteBits`, `isFiniteBits`,
  `isZeroBits`);
* pure-integer negation, absolute value, IEEE comparisons (`lessBits`,
  `lessOrEqualBits`, `equalBits`), and value identity (`identicalBits`),
  including signed zeros and distinct NaN patterns;
* exact-zero addition sign rules (`Exact.zeroSign`, verifying `(+0) + (-0) = +0`
  in `nearestEven` and `-0` in `down`);
* positive finite normalization (`normalizePositive`, `shiftCount`,
  `packMantissa`) across normal, subnormal, boundary, and power-of-two inputs
  matching `src/binary64/normalize.rs`.
-/

namespace Kalyx.SpecTests.Binary64

open Kalyx.Spec.Binary64

/-! ## Format parameters -/

#guard binary64.p == 53
#guard binary64.emin == -1022
#guard binary64.emax == 1023
#guard binary64.qmin == -1074
#guard binary64.qmax == 971

/-! ## Reference bit patterns -/

meta def posZero : BitVec 64 := 0x0000000000000000#64
meta def negZero : BitVec 64 := 0x8000000000000000#64
meta def minSubnormal : BitVec 64 := 0x0000000000000001#64
meta def maxSubnormal : BitVec 64 := 0x000fffffffffffff#64
meta def minNormal : BitVec 64 := 0x0010000000000000#64
meta def tenthBits : BitVec 64 := 0x3fb999999999999a#64
meta def posOne : BitVec 64 := 0x3ff0000000000000#64
meta def oneAddUlp : BitVec 64 := 0x3ff0000000000001#64
meta def onePointFive : BitVec 64 := 0x3ff8000000000000#64
meta def posThree : BitVec 64 := 0x4008000000000000#64
meta def twoPow53Add2 : BitVec 64 := 0x4340000000000001#64
meta def negOne : BitVec 64 := 0xbff0000000000000#64
meta def negTwo : BitVec 64 := 0xc000000000000000#64
meta def maxFiniteBits : BitVec 64 := 0x7fefffffffffffff#64
meta def posInf : BitVec 64 := 0x7ff0000000000000#64
meta def negInf : BitVec 64 := 0xfff0000000000000#64
meta def quietNan : BitVec 64 := 0x7ff8000000000000#64
meta def negNan : BitVec 64 := 0xfff8000000000000#64
meta def sigNan : BitVec 64 := 0x7ff0000000000001#64

/-! ## Field extraction and classification -/

#guard signBit posZero == false && expField posZero == 0 && fracField posZero == 0
#guard signBit negZero == true && expField negZero == 0 && fracField negZero == 0
#guard signBit posOne == false && expField posOne == 1023 && fracField posOne == 0
#guard signBit negOne == true && expField negOne == 1023 && fracField negOne == 0
#guard signBit minSubnormal == false && expField minSubnormal == 0 && fracField minSubnormal == 1
#guard signBit posInf == false && expField posInf == 2047 && fracField posInf == 0
#guard signBit negInf == true && expField negInf == 2047 && fracField negInf == 0
#guard expField quietNan == 2047 && fracField quietNan != 0
#guard expField negNan == 2047 && fracField negNan != 0

#guard classifyBits posZero == .zero && isZeroBits posZero && isFiniteBits posZero
#guard classifyBits negZero == .zero && isZeroBits negZero && isFiniteBits negZero
#guard classifyBits minSubnormal == .subnormal && isFiniteBits minSubnormal
#guard classifyBits maxSubnormal == .subnormal && isFiniteBits maxSubnormal
#guard classifyBits minNormal == .normal && isFiniteBits minNormal
#guard classifyBits maxFiniteBits == .normal && isFiniteBits maxFiniteBits
#guard classifyBits posInf == .infinite && isInfiniteBits posInf && !isFiniteBits posInf
#guard classifyBits negInf == .infinite && isInfiniteBits negInf && !isFiniteBits negInf
#guard classifyBits quietNan == .nan && isNanBits quietNan && !isFiniteBits quietNan
#guard classifyBits negNan == .nan && isNanBits negNan && !isInfiniteBits negNan
#guard classifyBits sigNan == .nan && isNanBits sigNan

/-! ## Negation, absolute value, comparisons, and identity -/

#guard negateBits posZero == negZero && negateBits negZero == posZero
#guard negateBits posOne == negOne && negateBits negOne == posOne
#guard negateBits posInf == negInf && negateBits quietNan == negNan
#guard absBits negZero == posZero && absBits negOne == posOne
#guard absBits negInf == posInf && absBits negNan == quietNan

#guard lessBits negOne posOne == true
#guard lessBits negTwo negOne == true
#guard lessBits posOne oneAddUlp == true
#guard lessBits minSubnormal minNormal == true
#guard lessBits maxFiniteBits posInf == true
#guard lessBits negInf negTwo == true
#guard lessBits posOne negOne == false
#guard lessBits negZero posZero == false
#guard lessBits posZero negZero == false

#guard lessOrEqualBits negZero posZero == true
#guard lessOrEqualBits posZero negZero == true
#guard lessOrEqualBits negOne negOne == true
#guard lessOrEqualBits posInf posInf == true
#guard lessOrEqualBits negInf posInf == true
#guard lessOrEqualBits posInf negInf == false

#guard equalBits negZero posZero == true
#guard equalBits posZero negZero == true
#guard equalBits posOne posOne == true
#guard equalBits posInf posInf == true
#guard equalBits quietNan quietNan == false
#guard equalBits quietNan negNan == false
#guard lessBits quietNan posOne == false && lessBits posOne quietNan == false
#guard lessOrEqualBits quietNan posOne == false && lessOrEqualBits posOne quietNan == false

#guard identicalBits posZero posZero == true
#guard identicalBits posZero negZero == false
#guard identicalBits quietNan negNan == true
#guard identicalBits quietNan sigNan == true
#guard identicalBits posInf negInf == false

/-! ## Signed-zero sum sign rules (`Exact.zeroSign`) -/

#guard Exact.zeroSign .nearestEven false true == false
#guard Exact.zeroSign .nearestEven true false == false
#guard Exact.zeroSign .nearestEven true true == true
#guard Exact.zeroSign .nearestEven false false == false
#guard Exact.zeroSign .down false true == true
#guard Exact.zeroSign .down true false == true
#guard Exact.zeroSign .down true true == true
#guard Exact.zeroSign .down false false == false
#guard Exact.zeroSign .up false true == false
#guard Exact.zeroSign .up true true == true

/-! ## Positive finite normalization (`normalizePositive`) -/

#guard isPositiveFiniteBits posZero == false
#guard isPositiveFiniteBits negZero == false
#guard isPositiveFiniteBits negOne == false
#guard isPositiveFiniteBits posInf == false
#guard isPositiveFiniteBits quietNan == false
#guard isPositiveFiniteBits minSubnormal == true
#guard isPositiveFiniteBits maxSubnormal == true
#guard isPositiveFiniteBits minNormal == true
#guard isPositiveFiniteBits maxFiniteBits == true

-- Normal cases matching `src/binary64/normalize.rs` unit tests
#guard normalizePositive posOne == (oneBits, 0)
#guard normalizePositive onePointFive == (onePointFive, 0)
#guard normalizePositive tenthBits == (0x3ff999999999999a#64, -4)
#guard normalizePositive posThree == (onePointFive, 1)
#guard normalizePositive twoPow53Add2 == (0x3ff0000000000001#64, 53)

-- Subnormal cases matching `src/binary64/normalize.rs` unit tests (<= 52 shifts)
#guard normalizePositive minSubnormal == (oneBits, -1074) && shiftCount 52 1 == 52
#guard normalizePositive 0x0000000000000002#64 == (oneBits, -1073) && shiftCount 52 2 == 51
#guard normalizePositive 0x0000000000000003#64 == (onePointFive, -1073) && shiftCount 52 3 == 51
#guard normalizePositive 0x0008000000000000#64 == (oneBits, -1023) && shiftCount 52 0x0008000000000000 == 1
#guard normalizePositive maxSubnormal == (0x3ffffffffffffffe#64, -1023) && shiftCount 52 0x000fffffffffffff == 1

-- Boundary cases
#guard normalizePositive minNormal == (oneBits, -1022)
#guard normalizePositive maxFiniteBits == (0x3fffffffffffffff#64, 1023)

-- Representative positive powers of two across subnormal and normal ranges
#guard
  let exps : List Int := [-1074, -1073, -1050, -1023, -1022, -1021, -53, -1, 0, 1, 52, 53, 1022, 1023]
  exps.all fun e =>
    let bits : BitVec 64 :=
      if -1022 <= e then BitVec.ofNat 64 (((e + 1023).toNat) * 2 ^ 52)
      else BitVec.ofNat 64 (2 ^ (e + 1074).toNat)
    isPositiveFiniteBits bits && normalizePositive bits == (oneBits, e)

end Kalyx.SpecTests.Binary64
