module

public meta import Kalyx.Spec.Binary64.DoubleDouble
public meta import Kalyx.SpecTests.Binary64.Reference

/-!
# Executable specification tests for double-double numbers and public entries

Concrete patterns for `DoubleDoubleNormalization`, `DoubleDoubleErrorDomains`,
`DoubleDoubleWitnesses` and `PublicScalarBoundary`, evaluated with the reference
primitives: the constructors and their faults, the canonical low zero, results
with nonzero low parts, the ends of the magnitude domains, and results that the
obligations reject.
-/

namespace Kalyx.SpecTests.Binary64.DoubleDouble

open Kalyx.Spec.Binary64 Kalyx.SpecTests.Binary64

meta def pZero : BitVec 64 := 0x0000000000000000#64
meta def nZero : BitVec 64 := 0x8000000000000000#64
meta def one : BitVec 64 := 0x3ff0000000000000#64
meta def two : BitVec 64 := 0x4000000000000000#64
meta def small : BitVec 64 := 0x3c30000000000000#64
meta def most : BitVec 64 := 0x7fefffffffffffff#64
meta def pInf : BitVec 64 := 0x7ff0000000000000#64

meta def dd (h l : BitVec 64) : DoubleDoubleBits := DoubleDoubleBits.mk h l

meta def value (d : DoubleDoubleBits) : Rat := exact d.hi + exact d.lo

/-- The invariant of a stored number, evaluated: finite parts, a high part that
is the rounding of the value, and `+0` for a zero low part. -/
meta def standard (d : DoubleDoubleBits) : Bool :=
  isFiniteBits d.hi && isFiniteBits d.lo &&
    equalBits (roundNearest false (value d)) d.hi && (!isZeroBits d.lo || d.lo == pZero)

/-- Whether a value lies within the relative error `eps` of the exact `v`. -/
meta def within (r v eps : Rat) : Bool :=
  let abs := fun q : Rat => if q < 0 then -q else q
  decide (abs (r - v) <= eps * abs v)

meta def u : Rat := pow2 (-53)
meta def addError : Rat := 3 * u * u + 13 * u * u * u
meta def mulError : Rat := 4 * u * u

/-- The addition without its last normalization. -/
meta def unfinishedAdd (a b : DoubleDoubleBits) : Option DoubleDoubleBits := do
  let s <- reference.ddNormalize a.hi b.hi
  let t <- reference.ddNormalize a.lo b.lo
  let v <- reference.ddNormalize s.hi (reference.add s.lo t.hi)
  some (dd v.hi (reference.add t.lo v.lo))

/-- The multiplication without its last normalization. -/
meta def unfinishedMul (a b : DoubleDoubleBits) : Option DoubleDoubleBits :=
  let r := reference.twoProduct a.hi b.hi
  let t := reference.fma a.hi b.lo (reference.mul a.lo b.lo)
  some (dd r.1 (reference.add r.2 (reference.fma a.lo b.hi t)))

/-! ## The public boundary -/

#guard binary64.publicInput .nan matches .error .outsideDomain
#guard binary64.publicInput (.inf true) matches .error .outsideDomain
#guard binary64.publicInput (.zero true) matches .ok _
#guard binary64.publicResult .nan matches .nonFinite
#guard binary64.publicResult (.zero false) matches .value _
#guard binary64.publicApply (fun _ _ => .inf false) (.zero false) (.zero true) matches .ok .nonFinite
#guard binary64.publicApply (fun a _ => a) (.zero false) (.zero true) matches .ok (.value _)
#guard binary64.publicApply (fun a _ => a) (.zero false) (.inf false) matches .error .outsideDomain
-- A NaN operand is a fault also where the operation would ignore it, and never a
-- state; an infinite result is never a value.
#guard !(binary64.publicApply (fun _ b => b) .nan (.zero false) matches .ok _)
#guard !(binary64.publicApply (fun _ _ => .inf true) (.zero false) (.zero false) matches .ok (.value _))

/-! ## Constructors and negation -/

#guard (ddFromBinary64 one).toOption == some (dd one pZero)
#guard (ddFromBinary64 nZero).toOption == some (dd nZero pZero)
#guard ddFromBinary64 pInf matches .error .outsideDomain
#guard ddFromBinary64 nanBits matches .error .outsideDomain
#guard ddFromBinary64 most matches .ok _

#guard (reference.ddFromParts one small).toOption == some (some (dd one small))
#guard (reference.ddFromParts small one).toOption == some (some (dd one small))
#guard (reference.ddFromParts one one).toOption == some (some (dd two pZero))
#guard (reference.ddFromParts nZero nZero).toOption == some (some (dd nZero pZero))
#guard (reference.ddFromParts most most).toOption == some none
#guard (reference.ddFromParts 0xfca8000000000000#64 most).toOption == some none
#guard reference.ddFromParts one pInf matches .error .outsideDomain
#guard reference.ddFromParts nanBits one matches .error .outsideDomain
-- An overflow of finite parts is a state and not a fault.
#guard !(reference.ddFromParts most most matches .error _)

#guard ddNegate (dd one small) == dd 0xbff0000000000000#64 0xbc30000000000000#64
#guard ddNegate (dd one pZero) == dd 0xbff0000000000000#64 pZero
#guard ddNegate (dd one pZero) != dd 0xbff0000000000000#64 nZero
#guard standard (ddNegate (dd one pZero)) && !standard (dd one nZero)

/-! ## The normal form -/

#guard standard (dd one small) && standard (dd one 0x3ca0000000000000#64)
-- Unnormalized parts, half an ulp on the wrong side of a power of two, and a
-- low part above the high one.
#guard !standard (dd one one)
#guard !standard (dd two 0xbcb0000000000000#64)
#guard !standard (dd small one)

/-! ## Addition, subtraction and multiplication -/

#guard reference.ddAdd (dd one small) (dd one small) == some (dd two 0x3c40000000000000#64)
#guard reference.ddSub (dd one small) (dd one small) == some (dd pZero pZero)
#guard reference.ddSub (dd two pZero) (dd one small) == some (dd one 0xbc30000000000000#64)
#guard reference.ddAdd (dd one small) (dd pZero pZero) == some (dd one small)
#guard reference.ddMul (dd one small) (dd two pZero) == some (dd two 0x3c40000000000000#64)
#guard reference.ddMul (dd 0x3ff0000000000001#64 pZero) (dd 0x3ff0000000000001#64 pZero) ==
  some (dd 0x3ff0000000000002#64 0x3970000000000000#64)
#guard reference.ddMul (dd one small) (dd pZero pZero) == some (dd pZero pZero)

/-- Stored numbers of several magnitudes, with low parts of both signs. -/
meta def family : List DoubleDoubleBits :=
  ([(0x3fd5555555555555#64, 0x3c75555555555555#64), (0x3fb999999999999a#64, 0xbc5999999999999a#64),
    (0x400921fb54442d18#64, 0x3ca1a62633145c07#64), (one, 0x3ca0000000000000#64),
    (one, 0x0000000000000001#64), (0xc005bf0a8b145769#64, 0xbca4d57ee2b1013a#64),
    (0x3cb0000000000001#64, pZero), (nZero, pZero)] : List (Prod (BitVec 64) (BitVec 64))).map
    fun p => dd p.1 p.2

#guard family.all standard
#guard family.all fun a => family.all fun b =>
  (match reference.ddAdd a b with
    | some r => standard r && within (value r) (value a + value b) addError
    | none => false) &&
  (match reference.ddSub a b with
    | some r => standard r && within (value r) (value a - value b) addError
    | none => false) &&
  (match reference.ddMul a b with
    | some r => standard r && within (value r) (value a * value b) mulError
    | none => false)

/-! ## The ends of the domains -/

-- `2^1021 + 2^1021`, `2^511 * 2^511` and `2^-458 * 2^-458` lie on the ends of the
-- domains and have results within the bounds.
#guard reference.ddAdd (dd 0x7fc0000000000000#64 pZero) (dd 0x7fc0000000000000#64 pZero) ==
  some (dd 0x7fd0000000000000#64 pZero)
#guard reference.ddMul (dd 0x5fe0000000000000#64 pZero) (dd 0x5fe0000000000000#64 pZero) ==
  some (dd 0x7fd0000000000000#64 pZero)
#guard reference.ddMul (dd 0x2350000000000000#64 pZero) (dd 0x2350000000000000#64 pZero) ==
  some (dd 0x06b0000000000000#64 pZero)
-- They are the ends, where an answer of one is not within the relative error one
-- of `2^-916`, and the next stored numbers lie beyond them.
#guard value (dd 0x7fc0000000000000#64 pZero) + value (dd 0x7fc0000000000000#64 pZero) ==
  pow2 1022
#guard value (dd 0x5fe0000000000000#64 pZero) * value (dd 0x5fe0000000000000#64 pZero) ==
  pow2 1022
#guard value (dd 0x2350000000000000#64 pZero) * value (dd 0x2350000000000000#64 pZero) ==
  pow2 (-916)
#guard !within (value (dd one pZero)) (pow2 (-916)) 1
#guard [dd 0x7fc0000000000000#64 1#64, dd 0x5fe0000000000000#64 1#64,
  dd 0x2350000000000000#64 0x8000000000000001#64].all standard
#guard pow2 1022 < value (dd 0x7fc0000000000000#64 pZero) + value (dd 0x7fc0000000000000#64 1#64)
#guard pow2 1022 < value (dd 0x5fe0000000000000#64 pZero) * value (dd 0x5fe0000000000000#64 1#64)
#guard value (dd 0x2350000000000000#64 pZero) *
  value (dd 0x2350000000000000#64 0x8000000000000001#64) < pow2 (-916)
-- Beyond them there may be no result although the exact sum is finite, and the
-- relative error of a product may be missed.
#guard reference.ddAdd (dd 0x7feffffffffffffe#64 0xfc90000000000000#64) (dd 0x7ca8000000000000#64 pZero) == none
#guard reference.ddMul (dd most pZero) (dd two pZero) == none
#guard
  match reference.ddMul (dd 0x2000000000000000#64 0x1b00000000000000#64) (dd 0x2000000000000000#64 pZero) with
  | some r => standard r &&
      !within (value r) (exact 0x2000000000000000#64 * (exact 0x2000000000000000#64 + exact 0x1b00000000000000#64))
        (pow2 (-90))
  | none => false

/-! ## Results that the obligations reject -/

-- The rounded sum of the high parts, the constant zero, and two pairs of the exact
-- value that are not stored numbers, one unnormalized and one with the low part
-- `-0`; the constant zero passes with the constant one.
#guard !within (exact (reference.add one pZero)) (value (dd one small)) addError
#guard !within 0 1 addError && !within 0 1 mulError && within 0 1 1
#guard within (value (dd two two)) 4 0 && !standard (dd two two) &&
  within (value (dd one nZero)) 1 0 && !standard (dd one nZero)
-- Without its last normalization the addition and the multiplication return pairs
-- of the same values that are not standard: the high part is not the rounding of
-- the sum.
#guard
  let a := dd 0x4003ffffffffffff#64 0x3caa9c5a96a93cd8#64
  let b := dd 0xc004000000000000#64 0x3ca109fc3a5f389b#64
  let r := dd 0xbca459a92ef78a8c#64 0xb960000000000000#64
  let full := dd 0xbca459a92ef78a8d#64 pZero
  standard a && standard b && unfinishedAdd a b == some r && !standard r &&
    reference.ddAdd a b == some full && standard full && value r == value full
#guard
  let a := dd 0x3ff6000000000000#64 0x3c97e62a1df9fd78#64
  let b := dd 0x3ff2000000000000#64 0x3c97f1b1df1582b0#64
  let r := dd 0x3ff8c00000000000#64 0x3cade7a1fa3b686c#64
  let full := dd 0x3ff8c00000000001#64 0xbc70c2f02e24bca0#64
  standard a && standard b && unfinishedMul a b == some r && !standard r &&
    reference.ddMul a b == some full && standard full && value r == value full

end Kalyx.SpecTests.Binary64.DoubleDouble
