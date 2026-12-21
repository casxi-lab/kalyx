module

public import Kalyx.Spec.Binary64.Data

/-!
# Binary64 scalar specification: IEEE 754 bit patterns and bit-level operations

64-bit IEEE 754 bit-pattern field extraction (`signBit`, `expField`,
`fracField`, `magField`), pure integer classification, sign/magnitude
operations, numerical comparisons, and value identity matching
`src/binary64.rs`, together with the mathematical decoding `ofBits` into
`Fp binary64`.
-/

@[expose] public section

namespace Kalyx.Spec.Binary64

/-! ## Bit-pattern constants and field extraction -/

/-- Bit 63, the sign bit mask (`0x8000_0000_0000_0000`). -/
def signMask : BitVec 64 := 0x8000000000000000#64

/-- Low 63 bits, the magnitude mask (`0x7fff_ffff_ffff_ffff`). -/
def magMask : BitVec 64 := 0x7fffffffffffffff#64

/-- Magnitude of `+inf` and `-inf` (`0x7ff0_0000_0000_0000`). -/
def infMag : Nat := 0x7ff0000000000000

/-- Magnitude of the smallest positive normal value `2 ^ (-1022)`. -/
def minNormalMag : Nat := 0x0010000000000000

/-- Canonical bit pattern of signed zero (`+0` when `false`, `-0` when `true`). -/
def zeroBits (negative : Bool) : BitVec 64 :=
  if negative then 0x8000000000000000#64 else 0x0000000000000000#64

/-- Canonical bit pattern of signed infinity (`+inf` when `false`, `-inf` when `true`). -/
def infBits (negative : Bool) : BitVec 64 :=
  if negative then 0xfff0000000000000#64 else 0x7ff0000000000000#64

/-- The sign bit of a 64-bit pattern (bit 63). -/
def signBit (w : BitVec 64) : Bool := w.toNat.testBit 63

/-- The 11-bit exponent field of a 64-bit pattern (bits 52 to 62). -/
def expField (w : BitVec 64) : Nat := w.toNat / 2 ^ 52 % 2 ^ 11

/-- The 52-bit fraction field of a 64-bit pattern (bits 0 to 51). -/
def fracField (w : BitVec 64) : Nat := w.toNat % 2 ^ 52

/-- The 63-bit magnitude field of a 64-bit pattern (bits 0 to 62). -/
def magField (w : BitVec 64) : Nat := w.toNat % 2 ^ 63

/-! ## Pure integer bit-pattern operations (`src/binary64.rs`) -/

/-- Classification of a binary64 datum, matching `Binary64Class`. -/
inductive Binary64Class where
  | zero
  | subnormal
  | normal
  | infinite
  | nan
  deriving DecidableEq, Repr

/-- Classify a 64-bit pattern solely from its 63-bit magnitude. -/
def classifyBits (w : BitVec 64) : Binary64Class :=
  let m := magField w
  if m == 0 then .zero
  else if m < minNormalMag then .subnormal
  else if m < infMag then .normal
  else if m == infMag then .infinite
  else .nan

/-- Whether a 64-bit pattern encodes NaN (`magField > infMag`). -/
def isNanBits (w : BitVec 64) : Bool :=
  decide (infMag < magField w)

/-- Whether a 64-bit pattern encodes `+inf` or `-inf`. -/
def isInfiniteBits (w : BitVec 64) : Bool :=
  magField w == infMag

/-- Whether a 64-bit pattern encodes a finite datum (zero, subnormal, or normal). -/
def isFiniteBits (w : BitVec 64) : Bool :=
  decide (magField w < infMag)

/-- Whether a 64-bit pattern encodes `+0` or `-0`. -/
def isZeroBits (w : BitVec 64) : Bool :=
  magField w == 0

/-- Bitwise negation: flip bit 63, NaN included. -/
def negateBits (w : BitVec 64) : BitVec 64 := w ^^^ signMask

/-- Bitwise absolute value: clear bit 63, NaN included. -/
def absBits (w : BitVec 64) : BitVec 64 := w &&& magMask

/-- Pure-integer IEEE 754 numerical strict comparison `a < b`. -/
def lessBits (a b : BitVec 64) : Bool :=
  if isNanBits a || isNanBits b then false
  else
    let na := signBit a
    let nb := signBit b
    let ma := magField a
    let mb := magField b
    if !na && !nb then decide (ma < mb)
    else if na && nb then decide (mb < ma)
    else if na then !(ma == 0 && mb == 0)
    else false

/-- Pure-integer IEEE 754 numerical order `a <= b`. -/
def lessOrEqualBits (a b : BitVec 64) : Bool :=
  if isNanBits a || isNanBits b then false
  else
    let na := signBit a
    let nb := signBit b
    let ma := magField a
    let mb := magField b
    if !na && !nb then decide (ma <= mb)
    else if na && nb then decide (mb <= ma)
    else if na then true
    else ma == 0 && mb == 0

/-- Pure-integer IEEE 754 numerical equality `a = b` (`-0 = +0`, NaN unequal). -/
def equalBits (a b : BitVec 64) : Bool :=
  if isNanBits a || isNanBits b then false
  else (magField a == 0 && magField b == 0) || a == b

/-- Value identity: equal patterns, with all NaNs identical and `+0 != -0`. -/
def identicalBits (a b : BitVec 64) : Bool :=
  (isNanBits a && isNanBits b) || a == b

/-! ## Mathematical decoding of 64-bit patterns -/

/-- Magnitude encoded by exponent field `e < 2047` and fraction field `f`. -/
noncomputable def fieldValue (e f : Nat) : Real :=
  if e = 0 then (f : Real) * (2 : Real) ^ (-1074 : Int)
  else ((2 ^ 52 + f : Nat) : Real) * (2 : Real) ^ ((e : Int) - 1075)

/-- Datum encoded by sign `s`, exponent field `e`, and fraction field `f`. -/
noncomputable def ofFields (s : Bool) (e f : Nat) : Fp binary64 :=
  if e = 2047 then
    if f = 0 then .inf s else .nan
  else if h0 : e = 0 /\ f = 0 then
    .zero s
  else if h : e < 2047 /\ f < 2 ^ 52 then
    .finite
      (if s then -fieldValue e f else fieldValue e f)
      (by
        have hpos : binary64.repr (fieldValue e f) := by
          have hp : binary64.p = 53 := rfl
          have hqmin : binary64.qmin = -1074 := rfl
          have hqmax : binary64.qmax = 971 := rfl
          rw [Format.repr, hp, hqmin, hqmax]
          by_cases he0 : e = 0
          { subst he0
            refine Exists.intro ((f : Int), (-1074 : Int))
              (And.intro (And.intro (And.intro (by omega) (by omega)) (And.intro (by omega) (by omega))) ?_)
            simp [fieldValue] }
          { refine Exists.intro (((2 ^ 52 + f : Nat) : Int), (e : Int) - 1075)
              (And.intro (And.intro (And.intro (by omega) (by omega)) (And.intro (by omega) (by omega))) ?_)
            simp [fieldValue, he0] }
        cases s with
        | false => exact hpos
        | true =>
          match hpos with
          | Exists.intro mq (And.intro (And.intro (And.intro hm1 hm2) (And.intro hq1 hq2)) heq) =>
            refine Exists.intro (-mq.1, mq.2)
              (And.intro (And.intro (And.intro (by omega) (by omega)) (And.intro hq1 hq2)) ?_)
            simp only [ite_true]
            dsimp only at heq
            push_cast
            rw [<- heq]
            ring)
      (by
        have hfv : 0 < fieldValue e f := by
          unfold fieldValue
          split_ifs with he0
          { have hfne : Ne f 0 := fun hf => h0 (And.intro he0 hf)
            have hfpos : (0 : Real) < f := by exact_mod_cast Nat.pos_of_ne_zero hfne
            exact mul_pos hfpos (zpow_pos (by norm_num) _) }
          { have hmpos : (0 : Real) < ((2 ^ 52 + f : Nat) : Real) := by
              exact_mod_cast (show 0 < 2 ^ 52 + f by omega)
            exact mul_pos hmpos (zpow_pos (by norm_num) _) }
        cases s <;> simp <;> linarith)
  else .nan

/-- Mathematical datum decoded from a 64-bit IEEE 754 bit pattern. -/
noncomputable def ofBits (w : BitVec 64) : Fp binary64 :=
  ofFields (signBit w) (expField w) (fracField w)

end Kalyx.Spec.Binary64

end
