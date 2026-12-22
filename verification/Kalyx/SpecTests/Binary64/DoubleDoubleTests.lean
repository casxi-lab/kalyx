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

-- The rounded sum of the high parts, the constant zero, and an exact but
-- unnormalized pair; the constant zero passes with the constant one.
#guard !within (exact (reference.add one pZero)) (value (dd one small)) addError
#guard !within 0 1 addError && !within 0 1 mulError && within 0 1 1
#guard within (value (dd one one)) 2 0 && !standard (dd one one)
-- The addition without its last normalization returns an unnormalized pair.
#guard
  let a := dd one 0x3ca0000000000000#64
  match reference.ddNormalize a.hi a.hi, reference.ddNormalize a.lo a.lo with
  | some s, some t =>
    match reference.ddNormalize s.hi (reference.add s.lo t.hi) with
    | some v => reference.ddAdd a a == some (dd v.hi (reference.add t.lo v.lo))
    | none => false
  | _, _ => false

end Kalyx.SpecTests.Binary64.DoubleDouble
