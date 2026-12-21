module

public import Kalyx.Statements.Binary64.Eft
public import Kalyx.Statements.Binary64.Witnesses
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.Bits
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalar Part 1: proofs for positive normalization and bit witnesses

Proves `PositiveNormalization` and `BitComparisonAndNormalizeWitnesses`.
-/

namespace Kalyx.Proofs.Binary64.Normalize

open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.Bits

/-! ## Mantissa packing and dyadic reconstruction -/

private theorem packMantissa_toNat (sig : Nat) :
    (packMantissa sig).toNat = 1023 * 2 ^ 52 + sig % 2 ^ 52 := by
  unfold packMantissa oneBits fracMask
  rw [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_ofNat]
  have hmask : (sig % 2 ^ 64) &&& (2 ^ 52 - 1) = sig % 2 ^ 52 := by
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  change (2 ^ 52 * 1023) ||| ((sig % 2 ^ 64) &&& (2 ^ 52 - 1)) = 1023 * 2 ^ 52 + sig % 2 ^ 52
  rw [hmask]
  rw [<- Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by norm_num)) 1023]
  omega

private theorem packMantissa_fields (sig : Nat) :
    signBit (packMantissa sig) = false /\
      expField (packMantissa sig) = 1023 /\
      fracField (packMantissa sig) = sig % 2 ^ 52 := by
  have hval := packMantissa_toNat sig
  have hrem : sig % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  have hlt : (packMantissa sig).toNat < 2 ^ 63 := by omega
  refine And.intro ?_ (And.intro ?_ ?_)
  . unfold signBit
    exact Nat.testBit_lt_two_pow hlt
  . unfold expField
    omega
  . unfold fracField
    omega

private theorem packMantissa_toReal (sig : Nat) :
    (ofBits (packMantissa sig)).toReal =
      some (((2 ^ 52 + sig % 2 ^ 52 : Nat) : Real) * (2 : Real) ^ (-52 : Int)) := by
  have hf := packMantissa_fields sig
  rw [ofBits_toReal _ (by rw [hf.2.1]; norm_num), hf.1, hf.2.1, hf.2.2]
  simp only [Bool.false_eq_true, ite_false, fieldValue, show Not ((1023 : Nat) = 0) by decide]
  rw [show ((1023 : Nat) : Int) - 1075 = -52 by decide]

private theorem packMantissa_normalized (sig : Nat) (hlo : 2 ^ 52 <= sig) (hhi : sig < 2 ^ 53) :
    (ofBits (packMantissa sig)).toReal = some ((sig : Real) * (2 : Real) ^ (-52 : Int)) /\
      1 <= (sig : Real) * (2 : Real) ^ (-52 : Int) /\
      (sig : Real) * (2 : Real) ^ (-52 : Int) < 2 := by
  have hres : 2 ^ 52 + sig % 2 ^ 52 = sig := by omega
  have hlow : (2 : Real) ^ 52 <= (sig : Real) := by exact_mod_cast hlo
  have hup : (sig : Real) < (2 : Real) ^ 53 := by exact_mod_cast hhi
  refine And.intro ?_ (And.intro ?_ ?_)
  . rw [packMantissa_toReal, hres]
  . calc (1 : Real) = (2 : Real) ^ 52 * (2 : Real) ^ (-52 : Int) := by norm_num
      _ <= (sig : Real) * (2 : Real) ^ (-52 : Int) := mul_le_mul_of_nonneg_right hlow (by positivity)
  . calc (sig : Real) * (2 : Real) ^ (-52 : Int) < (2 : Real) ^ 53 * (2 : Real) ^ (-52 : Int) :=
        mul_lt_mul_of_pos_right hup (by positivity)
      _ = 2 := by norm_num

private theorem double_reconstruct (s : Nat) (e : Int) :
    ((2 * s : Nat) : Real) * (2 : Real) ^ (e - 1) = (s : Real) * (2 : Real) ^ e := by
  have hstep : (2 : Real) ^ e = (2 : Real) ^ (e - 1) * 2 := by
    have heq : e = (e - 1) + 1 := by omega
    conv_lhs => rw [heq]
    rw [two_zpow_add, zpow_one]
  rw [hstep]
  push_cast
  ring

private theorem normal_reconstruct (field fraction : Nat) (hnormal : Ne field 0) :
    ((2 ^ 52 + fraction : Nat) : Real) * (2 : Real) ^ (-52 : Int) *
      (2 : Real) ^ ((field : Int) - 1023) = fieldValue field fraction := by
  rw [fieldValue, ite_eq_right hnormal, mul_assoc, <- two_zpow_add]
  congr 2
  ring

private theorem subnormal_reconstruct (fraction count : Nat) :
    ((fraction * 2 ^ count : Nat) : Real) * (2 : Real) ^ (-52 : Int) *
      (2 : Real) ^ (-1022 - (count : Int)) = fieldValue 0 fraction := by
  simp only [fieldValue, ite_true]
  push_cast
  rw [<- zpow_natCast, mul_assoc, <- two_zpow_add, mul_assoc, <- two_zpow_add]
  congr 2
  ring

/-! ## Bounded subnormal shift loop invariants -/

private theorem shiftLoop_eq (fuel sig : Nat) (exp : Int) :
    shiftLoop fuel sig exp = (sig * 2 ^ shiftCount fuel sig, exp - (shiftCount fuel sig : Int)) := by
  induction fuel generalizing sig exp with
  | zero =>
    simp [shiftLoop, shiftCount]
  | succ fuel ih =>
    simp only [shiftLoop, shiftCount]
    by_cases h : sig < 2 ^ 52
    . rw [ite_eq_left h, ite_eq_left h, ih (2 * sig) (exp - 1)]
      refine Prod.ext ?_ ?_
      . rw [Nat.pow_add, Nat.pow_one]
        ring
      . push_cast
        omega
    . rw [ite_eq_right h, ite_eq_right h]
      simp

private theorem shiftCount_le (fuel sig : Nat) : shiftCount fuel sig <= fuel := by
  induction fuel generalizing sig with
  | zero => simp [shiftCount]
  | succ fuel ih =>
    simp only [shiftCount]
    split_ifs
    . have := ih (2 * sig)
      omega
    . omega

private theorem shiftLoop_bounds (fuel sig : Nat) (exp : Int)
    (hlt : sig < 2 ^ 53) (hreach : 2 ^ 52 <= sig * 2 ^ fuel) :
    2 ^ 52 <= (shiftLoop fuel sig exp).1 /\ (shiftLoop fuel sig exp).1 < 2 ^ 53 := by
  induction fuel generalizing sig exp with
  | zero =>
    simp only [shiftLoop]
    simp only [Nat.pow_zero, Nat.mul_one] at hreach
    exact And.intro hreach hlt
  | succ fuel ih =>
    simp only [shiftLoop]
    by_cases h : sig < 2 ^ 52
    . rw [ite_eq_left h]
      apply ih (2 * sig) (exp - 1) (by omega)
      have hpow : 2 * sig * 2 ^ fuel = sig * 2 ^ (fuel + 1) := by
        rw [Nat.pow_succ]
        ring
      omega
    . rw [ite_eq_right h]
      exact And.intro (not_lt.1 h) hlt

private theorem positive_finite_toReal (w : BitVec 64) (hw : isPositiveFiniteBits w = true) :
    signBit w = false /\ expField w = w.toNat / 2 ^ 52 /\ expField w < 2047 /\
      (ofBits w).toReal = some (fieldValue (expField w) (fracField w)) := by
  unfold isPositiveFiniteBits infMag at hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  have hs : signBit w = false := by
    unfold signBit
    exact Nat.testBit_lt_two_pow (by omega)
  have he_lt : w.toNat / 2 ^ 52 < 2047 := by omega
  have he_eq : expField w = w.toNat / 2 ^ 52 := by
    unfold expField
    exact Nat.mod_eq_of_lt (by omega)
  refine And.intro hs (And.intro he_eq (And.intro (by omega) ?_))
  rw [ofBits_toReal w (by omega), hs]
  simp

/-- Proves `PositiveNormalization`. -/
public theorem positiveNormalization : PositiveNormalization := by
  refine And.intro (fun sig =>
      And.intro (packMantissa_fields sig).1
      (And.intro (packMantissa_fields sig).2.1
      (And.intro (packMantissa_fields sig).2.2 (packMantissa_toReal sig))))
    (And.intro packMantissa_normalized
    (And.intro double_reconstruct
    (And.intro normal_reconstruct
    (And.intro subnormal_reconstruct ?_))))
  intro w hw
  have hpf := positive_finite_toReal w hw
  have hpos_lt : 0 < w.toNat /\ w.toNat < infMag := by
    unfold isPositiveFiniteBits at hw
    simpa [Bool.and_eq_true, decide_eq_true_eq] using hw
  have hdiv : w.toNat / 2 ^ 52 = expField w := hpf.2.1.symm
  have hmod : w.toNat % 2 ^ 52 = fracField w := rfl
  have hhe : expField w < 2047 := hpf.2.2.1
  have hhf : fracField w < 2 ^ 52 := fracField_lt w
  by_cases hne : expField w = 0
  . have hnorm_eq : normalizePositive w =
        (packMantissa (shiftLoop 52 (fracField w) (-1022)).1,
          (shiftLoop 52 (fracField w) (-1022)).2) := by
      unfold normalizePositive
      rw [hdiv, hmod, hne]
      simp
    have hfrac_pos : 0 < fracField w := by
      have hdivmod := Nat.div_add_mod w.toNat (2 ^ 52)
      have : w.toNat / 2 ^ 52 = 0 := by omega
      unfold fracField
      omega
    have hreach : 2 ^ 52 <= fracField w * 2 ^ 52 := by
      have : 1 <= fracField w := by omega
      nlinarith
    have hbounds := shiftLoop_bounds 52 (fracField w) (-1022) (by omega) hreach
    have hloop := shiftLoop_eq 52 (fracField w) (-1022)
    have hcnt_le : shiftCount 52 (fracField w) <= 52 := shiftCount_le 52 (fracField w)
    have hcnt_ge : 1 <= shiftCount 52 (fracField w) := by
      change 1 <= shiftCount (51 + 1) (fracField w)
      simp only [shiftCount, ite_eq_left hhf]
      omega
    have hsig_eq : (shiftLoop 52 (fracField w) (-1022)).1 =
        fracField w * 2 ^ shiftCount 52 (fracField w) := by
      rw [hloop]
    have hexp_eq : (shiftLoop 52 (fracField w) (-1022)).2 =
        -1022 - (shiftCount 52 (fracField w) : Int) := by
      rw [hloop]
    have hpack := packMantissa_fields (shiftLoop 52 (fracField w) (-1022)).1
    have hnorm := packMantissa_normalized (shiftLoop 52 (fracField w) (-1022)).1 hbounds.1 hbounds.2
    rw [hnorm_eq]
    refine And.intro hpack.1 (And.intro hpack.2.1
      (And.intro (by omega) (And.intro (by omega)
      (And.intro ?_ (And.intro (fun hc => absurd hne hc) ?_)))))
    . refine Exists.intro (((shiftLoop 52 (fracField w) (-1022)).1 : Real) * (2 : Real) ^ (-52 : Int))
        (Exists.intro (fieldValue (expField w) (fracField w))
          (And.intro hnorm.1 (And.intro hpf.2.2.2 (And.intro hnorm.2.1 (And.intro hnorm.2.2 ?_)))))
      rw [hne, hsig_eq, hexp_eq]
      exact (subnormal_reconstruct (fracField w) (shiftCount 52 (fracField w))).symm
    . intro _
      exact And.intro hcnt_ge (And.intro hcnt_le
        (And.intro hbounds.1 (And.intro hbounds.2 (And.intro (by omega) (by omega)))))
  . have hnorm_eq : normalizePositive w =
        (packMantissa (fracField w), (expField w : Int) - 1023) := by
      unfold normalizePositive
      rw [hdiv, hmod]
      simp [hne]
    have hpack := packMantissa_fields (fracField w)
    have hsig_lo : 2 ^ 52 <= 2 ^ 52 + fracField w := by omega
    have hsig_hi : 2 ^ 52 + fracField w < 2 ^ 53 := by omega
    have hnorm := packMantissa_normalized (2 ^ 52 + fracField w) hsig_lo hsig_hi
    have hxm_eq : (ofBits (packMantissa (fracField w))).toReal =
        some (((2 ^ 52 + fracField w : Nat) : Real) * (2 : Real) ^ (-52 : Int)) := by
      rw [packMantissa_toReal, Nat.mod_eq_of_lt hhf]
    rw [hnorm_eq]
    refine And.intro hpack.1 (And.intro hpack.2.1
      (And.intro (by omega) (And.intro (by omega)
      (And.intro ?_ (And.intro (fun _ => And.intro rfl (And.intro rfl (by omega)))
        (fun hc => absurd hc hne))))))
    refine Exists.intro (((2 ^ 52 + fracField w : Nat) : Real) * (2 : Real) ^ (-52 : Int))
      (Exists.intro (fieldValue (expField w) (fracField w))
        (And.intro hxm_eq (And.intro hpf.2.2.2 (And.intro hnorm.2.1 (And.intro hnorm.2.2 ?_)))))
    exact (normal_reconstruct (expField w) (fracField w) hne).symm

/-! ## Concrete bit-decoding, comparison, and normalization witnesses -/

/-- Proves `BitComparisonAndNormalizeWitnesses`. -/
public theorem bitComparisonAndNormalizeWitnesses : BitComparisonAndNormalizeWitnesses := by
  have hbits :
      (ofBits 0x3ff0000000000000#64).toReal = some 1 /\
        (ofBits 0x0000000000000001#64).toReal = some ((2 : Real) ^ (-1074 : Int)) /\
        ofBits 0x7ff0000000000000#64 = .inf false /\
        ofBits 0x8000000000000000#64 = .zero true /\
        ofBits 0x7ff8000000000000#64 = .nan /\
        ofBits 0xfff8000000000000#64 = .nan := by
    refine And.intro ?_ (And.intro ?_
      (And.intro ((ofBits_inf_iff _ _).2 (by decide))
      (And.intro ((ofBits_zero_iff _ _).2 (by decide))
      (And.intro ((ofBits_nan_iff _).2 (by decide))
        ((ofBits_nan_iff _).2 (by decide))))))
    . rw [ofBits_toReal _ (by decide)]
      have e1 : expField 0x3ff0000000000000#64 = 1023 := by decide
      have e2 : fracField 0x3ff0000000000000#64 = 0 := by decide
      have e3 : signBit 0x3ff0000000000000#64 = false := by decide
      rw [e1, e2, e3]
      norm_num [fieldValue]
    . rw [ofBits_toReal _ (by decide)]
      have e1 : expField 0x0000000000000001#64 = 0 := by decide
      have e2 : fracField 0x0000000000000001#64 = 1 := by decide
      have e3 : signBit 0x0000000000000001#64 = false := by decide
      rw [e1, e2, e3]
      norm_num [fieldValue]
  have hcmp :
      (ofBits 0xbff0000000000000#64).lt (ofBits 0x3ff0000000000000#64) /\
        Not ((ofBits 0x8000000000000000#64).lt (ofBits 0x0000000000000000#64)) /\
        (ofBits 0xc000000000000000#64).lt (ofBits 0xbff0000000000000#64) := by
    refine And.intro ?_ (And.intro ?_ ?_)
    . rw [ofBits_lt_iff (by rw [Ne, ofBits_nan_iff]; decide) (by rw [Ne, ofBits_nan_iff]; decide)]
      decide
    . rw [ofBits_lt_iff (by rw [Ne, ofBits_nan_iff]; decide) (by rw [Ne, ofBits_nan_iff]; decide)]
      decide
    . rw [ofBits_lt_iff (by rw [Ne, ofBits_nan_iff]; decide) (by rw [Ne, ofBits_nan_iff]; decide)]
      decide
  have hnorm :
      normalizePositive 0x0000000000000001#64 = (oneBits, -1074) /\
        normalizePositive 0x000fffffffffffff#64 = (0x3ffffffffffffffe#64, -1023) /\
        normalizePositive 0x0010000000000000#64 = (oneBits, -1022) /\
        normalizePositive 0x7fefffffffffffff#64 = (0x3fffffffffffffff#64, 1023) /\
        normalizePositive 0x3fb999999999999a#64 = (0x3ff999999999999a#64, -4) := by
    decide
  exact And.intro hbits (And.intro hcmp hnorm)

end Kalyx.Proofs.Binary64.Normalize
