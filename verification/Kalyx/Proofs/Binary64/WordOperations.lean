module

public import Aeneas.Std.Scalar.Bitwise
public import Aeneas.Std.Scalar.Casts
public import Aeneas.Std.Scalar.Notations
public import Aeneas.Std.Scalar.Ops.Add
public import Aeneas.Std.Scalar.Ops.Sub
import Mathlib.Util.CountHeartbeats

/-!
# Words of 32 and 64 bits: masks, tests, shifts and checked steps

Helper module of the refinement proofs about the binary64 code; it registers
nothing and imports no generated code. It holds what these proofs need of the
types `U64` and `I32` of the Aeneas library: a mask as a remainder or a bit, a
test as a Boolean on values or patterns, and the result of each checked operation
of the code within its bounds. A masked constant enters by its value, so the
lemmas apply to a named constant of the code after its value has been read off.
-/

namespace Kalyx.Proofs.Binary64.WordOperations

open Aeneas Aeneas.Std Aeneas.Std.WP Result

/-! ## Values and masks -/

/-- A word is determined by its value: the pattern of the value is that of the
word. -/
public theorem ofNat_val (x : U64) : BitVec.ofNat 64 x.val = x.bv := by
  simp only [UScalar.val, BitVec.ofNat_toNat, UScalarTy.numBits, BitVec.setWidth_eq]

/-- A mask of the low `k` bits takes the remainder modulo `2 ^ k`. -/
public theorem and_low_val (x y : U64) {k : Nat} (h : y.val = 2 ^ k - 1) :
    (x &&& y).val = x.val % 2 ^ k := by
  rw [UScalar.val_and, h, Nat.and_two_pow_sub_one_eq_mod]

/-- A mask of bit 63 is nonzero exactly when this bit is set. -/
public theorem and_top_ne_zero (x y : U64) (h : y.val = 2 ^ 63) :
    ((x &&& y) != 0#u64) = x.val.testBit 63 := by
  rw [Bool.eq_iff_iff, bne_iff_ne, Ne, UScalar.eq_equiv, UScalar.val_and, h]
  change Not (x.val &&& 2 ^ 63 = 0) <-> _
  constructor
  . intro h0
    by_contra hb
    refine h0 (Nat.eq_of_testBit_eq fun i => ?_)
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : 63 = i
    . rw [<- hi, Bool.eq_false_of_not_eq_true hb, Bool.false_and]
    . rw [decide_eq_false hi, Bool.and_false]
  . intro hb h0
    have ht := congrArg (fun n => Nat.testBit n 63) h0
    simp only [Nat.testBit_and, hb, Nat.testBit_two_pow_self, Nat.zero_testBit, Bool.and_true,
      Bool.true_eq_false] at ht

/-- The mask of the low 52 bits does not see the bits that the remainder modulo
`2 ^ 52` has already cleared. -/
public theorem ofNat_mod_and_mask (w : BitVec 64) :
    BitVec.ofNat 64 (w.toNat % 2 ^ 52) &&& 0x000fffffffffffff#64 =
      w &&& 0x000fffffffffffff#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_ofNat]
  change (w.toNat % 2 ^ 52 % 2 ^ 64) &&& (2 ^ 52 - 1) = w.toNat &&& (2 ^ 52 - 1)
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-! ## Tests as Booleans -/

/-- Equality of words as the test of their values. -/
public theorem decide_eq_val (x y : U64) : decide (x = y) = (x.val == y.val) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, UScalar.eq_equiv]

/-- Equality of words as the test of their patterns. -/
public theorem decide_eq_bv (x y : U64) : decide (x = y) = (x.bv == y.bv) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, UScalar.eq_equiv_bv_eq]

/-- The test for a nonzero word on its value. -/
public theorem ne_zero_eq_val (x : U64) : (x != 0#u64) = (x.val != 0) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, Ne, Ne, UScalar.eq_equiv]
  rfl

/-! ## Checked operations within their bounds -/

/-- The step to the next word returns unless the word is the last one. -/
public theorem add_one_spec (x : U64) (h : x.val + 1 < 2 ^ 64) :
    spec (x + 1#u64) fun r => r.bv = x.bv + 1#64 := by
  refine spec_mono (UScalar.add_bv_spec ?_) fun _ hr => hr.2
  rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq]
  change x.val + 1 <= _
  omega

/-- The step to the previous word returns unless the word is zero. -/
public theorem sub_one_spec (x : U64) (h : 1 <= x.val) :
    spec (x - 1#u64) fun r => r.bv = x.bv - 1#64 :=
  spec_mono (UScalar.sub_bv_spec h) fun _ hr => hr.2.2

/-- The shift to the right by 52 bits returns the quotient by `2 ^ 52`. -/
public theorem shiftRight_52_spec (x : U64) :
    spec (x >>> 52#i32) fun r => r.val = x.val / 2 ^ 52 := by
  refine spec_mono (UScalar.ShiftRight_IScalar_spec x 52#i32 (by decide) (by decide))
    fun r hr => ?_
  rw [hr.1, Nat.shiftRight_eq_div_pow]
  rfl

/-- The shifted constant of the code is `2 ^ 52`. -/
public theorem one_shiftLeft_52_spec :
    spec (1#u64 <<< 52#i32) fun r => r.val = 2 ^ 52 := by
  refine spec_mono (UScalar.ShiftLeft_IScalar_spec 1#u64 52#i32 _ (by decide) (by decide) rfl)
    fun r hr => ?_
  rw [hr.1, Nat.shiftLeft_eq, UScalar.size]
  rfl

/-- The shift to the left by one bit doubles a word with a clear top bit. -/
public theorem shiftLeft_1_spec (x : U64) (h : x.val < 2 ^ 63) :
    spec (x <<< 1#i32) fun r => r.val = 2 * x.val := by
  refine spec_mono (UScalar.ShiftLeft_IScalar_spec x 1#i32 _ (by decide) (by decide) rfl)
    fun r hr => ?_
  rw [hr.1, Nat.shiftLeft_eq, UScalar.size]
  change x.val * 2 ^ 1 % 2 ^ 64 = 2 * x.val
  omega

/-- The cast to a signed 32-bit word keeps the values below `2 ^ 31`. -/
public theorem hcast_i32_val (x : U64) (h : x.val < 2 ^ 31) :
    (UScalar.hcast .I32 x).val = (x.val : Int) := by
  have hs := UScalar.hcast_inBounds_spec .I32 x (by
    rw [IScalar.max_IScalarTy_I32_eq, I32.max_eq]
    omega)
  simpa only [lift, spec_ok] using hs

/-- The difference of signed 32-bit words returns when it lies in their range. -/
public theorem i32_sub_spec (x y : I32) (h1 : -2147483648 <= x.val - y.val)
    (h2 : x.val - y.val <= 2147483647) :
    spec (x - y) fun r => r.val = x.val - y.val :=
  IScalar.sub_spec (by rw [IScalar.min_IScalarTy_I32_eq, I32.min_eq]; exact h1)
    (by rw [IScalar.max_IScalarTy_I32_eq, I32.max_eq]; exact h2)

end Kalyx.Proofs.Binary64.WordOperations
