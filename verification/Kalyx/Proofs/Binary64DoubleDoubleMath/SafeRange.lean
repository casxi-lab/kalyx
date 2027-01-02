module

public import Kalyx.Spec.Binary64.DoubleDouble
public import Kalyx.Proofs.Binary64DoubleDoubleMath.Rounding
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.Eft
import Kalyx.Proofs.Binary64.PatternReadings
import Kalyx.Proofs.Binary64.HalfUlpBounds
import Kalyx.Proofs.Binary64.TwoSumExact
import Kalyx.Proofs.Binary64.Directed
import Kalyx.Proofs.Binary64.DoubleDouble
import Kalyx.Proofs.Binary64.DoubleDoubleParts
import Kalyx.Proofs.Binary64DoubleDoubleMath.Operands
import Mathlib.Util.CountHeartbeats

/-!
# Double-double error bounds: the completion domains

Helper module of the proofs that the double-double algorithms meet their error
bounds; it registers nothing and imports no generated code. `ddAdd_isSome` and
`ddMul_isSome` are the completion clauses of `DDAddBound` and `DDMulBound`: on operands
within the domain no intermediate result overflows. All magnitudes are counted in
`safeUnit`, so that the linear arithmetic never evaluates `2 ^ 1022`. The high parts can
exceed the domain of the values, so the normalizations are shown to be safe up to
`1280 * safeUnit`, which is `5 / 4` of `2 ^ 1022`.
-/

namespace Kalyx.Proofs.Binary64DoubleDoubleMath.SafeRange

open Kalyx.Spec.Binary64
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.Eft
open Kalyx.Proofs.Binary64.PatternReadings
open Kalyx.Proofs.Binary64.HalfUlpBounds
open Kalyx.Proofs.Binary64.TwoSumExact
open Kalyx.Proofs.Binary64.Directed
open Kalyx.Proofs.Binary64.DoubleDouble
open Kalyx.Proofs.Binary64.DoubleDoubleParts
open Kalyx.Proofs.Binary64DoubleDoubleMath.Rounding
open Kalyx.Proofs.Binary64DoubleDoubleMath.Operands

/-! ## The unit of the magnitudes -/

/-- The magnitude `2 ^ 1012`, which bounds the error of each intermediate rounding. -/
public noncomputable def safeUnit : Real := (2 : Real) ^ (1012 : Int)

private theorem safeUnit_pos : 0 < safeUnit := two_zpow_pos _

/-- The end `2 ^ 1022` of the completion domains. -/
public theorem domain_eq : (2 : Real) ^ (1022 : Int) = 1024 * safeUnit := by
  rw [show (1022 : Int) = 10 + 1012 by norm_num, two_zpow_add, safeUnit]
  congr 1
  norm_num

/-- Twice the end of the completion domains is below the overflow threshold. -/
private theorem safe_lt_threshold : 2048 * safeUnit < binary64.threshold := by
  have h : 2048 * safeUnit = (2 : Real) ^ (1023 : Int) := by
    rw [show (1023 : Int) = 11 + 1012 by norm_num, two_zpow_add, safeUnit]
    congr 1
    norm_num
  rw [h]
  exact (le_maxFinite binary64 (two_zpow_mem binary64 (by decide) (by decide))).trans_lt
    (maxFinite_lt_threshold binary64)

private theorem multiple_mem (k : Int) (hk : |k| <= 3) :
    binary64.repr ((k : Real) * (1280 * safeUnit)) := by
  refine (mem_repr_iff binary64).2
    ⟨k * (1280 * 2199023255552), 971, ?_, by decide, by decide, ?_⟩
  . have hb := abs_le.1 hk
    rw [show binary64.p = 53 from rfl, abs_le]
    constructor <;> omega
  . rw [safeUnit, show (1012 : Int) = 41 + 971 by norm_num, two_zpow_add,
      show (2 : Real) ^ (41 : Int) = 2199023255552 by norm_num]
    push_cast
    ring

/-! ## One step within the safe range -/

private theorem nearest_error_safe {x : Real} (hx : |x| <= 2048 * safeUnit) :
    |binary64.nearest x - x| <= safeUnit := by
  have ht := hx.trans_lt safe_lt_threshold
  have h := rounding_error_quantum binary64 (q := 1013) (by decide)
    ((ht.trans (threshold_lt binary64)).trans_le (two_zpow_le_two_zpow (by decide))) ht
  rwa [show (1013 : Int) - 1 = 1012 by norm_num] at h

/-- A rounded operation whose exact result has a magnitude of at most `B` in the safe range
passes the check `finite`, and moves the result by at most one unit. -/
public theorem rounds_safe {w : BitVec 64} {z B : Real} (h : Rounds w z) (hz : |z| <= B)
    (hB : B <= 2048 * safeUnit) :
    finiteBits w = some w /\ (ofBits w).toReal = some (binary64.nearest z) /\
      |binary64.nearest z - z| <= safeUnit /\ |binary64.nearest z| <= B + safeUnit := by
  have he := nearest_error_safe (hz.trans hB)
  have hf := h.2 ((hz.trans hB).trans_lt safe_lt_threshold)
  have ha := abs_add_le (binary64.nearest z - z) z
  rw [sub_add_cancel] at ha
  exact ⟨hf.1, hf.2, he, by linarith⟩

/-- The normalization of two finite parts stores a number of exactly their sum. -/
public theorem ddNormalize_standard {P : Primitives} (hP : P.Refines) {v w : BitVec 64}
    {x y : Real} (hv : (ofBits v).toReal = some x) (hw : (ofBits w).toReal = some y)
    {d : DoubleDoubleBits} (h : P.ddNormalize v w = some d) :
    exists z : DD, d.Standard z /\ z.value = x + y := by
  refine ((doubleDoubleNormalization.2.2.2.2.2.2 P hP (twoSum_exact binary64)).1
    v w x y hv hw).1 d ?_
  rw [Primitives.ddFromParts, finite_of_reading hv, finite_of_reading hw, h]
  rfl

/-- The normalization of parts whose magnitudes total at most `B <= 1280 * safeUnit` has a
result; its low part is at most one unit, and its high part at most one unit above `B`. -/
public theorem ddNormalize_safe {P : Primitives} (hP : P.Refines) {v w : BitVec 64}
    {x y B : Real} (hv : (ofBits v).toReal = some x) (hw : (ofBits w).toReal = some y)
    (h : |x| + |y| <= B) (hB : B <= 1280 * safeUnit) :
    exists (d : DoubleDoubleBits) (z : DD), P.ddNormalize v w = some d /\ d.Standard z /\
      |z.hi| <= B + safeUnit /\ |z.lo| <= safeUnit := by
  have hQ := safeUnit_pos
  have hs := rounds_safe (add_rounds hP hv hw) ((abs_add_le x y).trans h) (by linarith)
  obtain ⟨t, ht⟩ := twoSum_error_finite (by linarith) multiple_mem hv hw (h.trans hB)
  rw [<- ((primitiveRefinementBoundary.2.2 P hP).2.2.2.2.2.2.2 v w).2.1] at ht
  have hd := ddNormalize_eq_some.2 ⟨(finiteBits_eq_some.1 hs.1).1, finite_of_reading ht, rfl⟩
  obtain ⟨z, hz, he⟩ := ddNormalize_standard hP hv hw hd
  have hn := hz.2.1.2.2.2
  rw [he] at hn
  refine ⟨_, z, hd, hz, by rw [<- hn]; exact hs.2.2.2, ?_⟩
  rw [show z.lo = x + y - binary64.nearest (x + y) by rw [hn, <- he, DD.value]; ring,
    abs_sub_comm]
  exact hs.2.2.1

/-! ## Addition -/

/-- The high and the low parts of two operands within the domain of an addition. -/
private theorem parts_safe {x y : DD} (hx : x.Normalized binary64) (hy : y.Normalized binary64)
    (h : |x.value| + |y.value| <= (2 : Real) ^ (1022 : Int)) :
    |x.hi| + |y.hi| <= 1152 * safeUnit /\ |x.lo| + |y.lo| <= safeUnit := by
  rw [domain_eq] at h
  have hQ := safeUnit_pos
  have hu := unitRoundoff_small
  have h1 := high_le hx
  have h2 := high_le hy
  have h3 := low_relative hx
  have h4 := low_relative hy
  have h5 := mul_le_mul_of_nonneg_right hu (add_nonneg (abs_nonneg x.hi) (abs_nonneg y.hi))
  constructor <;> linarith

/-- The completion clause of `DDAddBound` for the accurate addition. -/
public theorem ddAdd_isSome {P : Primitives} (hP : P.Refines) {a b : DoubleDoubleBits}
    {x y : DD} (ha : a.Standard x) (hb : b.Standard y)
    (h : |x.value| + |y.value| <= (2 : Real) ^ (1022 : Int)) :
    (P.ddAdd a b).isSome = true := by
  have hQ := safeUnit_pos
  obtain ⟨hh, hl⟩ := parts_safe ha.2.1 hb.2.1 h
  obtain ⟨s, zs, hs, hzs, hs1, hs2⟩ :=
    ddNormalize_safe hP ha.1.1 hb.1.1 hh (by linarith)
  obtain ⟨t, zt, ht, hzt, ht1, ht2⟩ :=
    ddNormalize_safe hP ha.1.2 hb.1.2 hl (by linarith)
  obtain ⟨hc, hcr, -, hc1⟩ := rounds_safe (B := 3 * safeUnit) (add_rounds hP hzs.1.2 hzt.1.1)
    ((abs_add_le _ _).trans (by linarith)) (by linarith)
  obtain ⟨v, zv, hv, hzv, hv1, hv2⟩ :=
    ddNormalize_safe (B := 1157 * safeUnit) hP hzs.1.1 hcr (by linarith) (by linarith)
  obtain ⟨hw, hwr, -, hw1⟩ := rounds_safe (B := 2 * safeUnit) (add_rounds hP hzt.1.2 hzv.1.2)
    ((abs_add_le _ _).trans (by linarith)) (by linarith)
  obtain ⟨r, -, hr, -⟩ :=
    ddNormalize_safe (B := 1161 * safeUnit) hP hzv.1.1 hwr (by linarith) (by linarith)
  simp only [Primitives.ddAdd, hs, ht, hc, hv, hw, hr, Option.bind_eq_bind, Option.bind_some,
    Option.isSome_some]

/-! ## Multiplication -/

/-- The four products of parts on the completion domain of a multiplication. -/
private theorem products_safe {x y : DD} (hx : x.Normalized binary64)
    (hy : y.Normalized binary64) (h : |x.value * y.value| <= (2 : Real) ^ (1022 : Int)) :
    |x.hi * y.hi| <= 1152 * safeUnit /\ |x.hi * y.lo| <= safeUnit /\
      |x.lo * y.hi| <= safeUnit /\ |x.lo * y.lo| <= safeUnit := by
  rw [domain_eq] at h
  have hQ := safeUnit_pos
  have hu := unitRoundoff_pos
  have hs := unitRoundoff_small
  have h1 := high_product_le hx hy
  have h2 := low_relative hx
  have h3 := low_relative hy
  rw [abs_mul x.hi y.hi] at h1
  rw [abs_mul, abs_mul, abs_mul, abs_mul]
  have hH := mul_nonneg (abs_nonneg x.hi) (abs_nonneg y.hi)
  have h4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg x.hi)
  have h5 := mul_le_mul_of_nonneg_right h2 (abs_nonneg y.hi)
  have h6 := mul_le_mul_of_nonneg_left h3 (abs_nonneg x.lo)
  have hc : 8 / 9 <= (1 - unitRoundoff) ^ 2 := by nlinarith [sq_nonneg unitRoundoff]
  have h7 : |x.hi| * |y.hi| <= 1152 * safeUnit := by
    linarith [mul_le_mul_of_nonneg_right hc hH]
  have h8 : unitRoundoff * (|x.hi| * |y.hi|) <= safeUnit := by
    linarith [mul_le_mul_of_nonneg_left h7 hu.le, mul_le_mul_of_nonneg_right hs hQ.le]
  have h9 := mul_le_mul_of_nonneg_left (h5.trans (by linarith : _ <= safeUnit)) hu.le
  refine ⟨h7, by linarith, by linarith, ?_⟩
  linarith [mul_le_mul_of_nonneg_right hs hQ.le]

/-- The completion clause of `DDMulBound` for the multiplication with a fused
multiply-add. -/
public theorem ddMul_isSome {P : Primitives} (hP : P.Refines) {a b : DoubleDoubleBits}
    {x y : DD} (ha : a.Standard x) (hb : b.Standard y)
    (h : |x.value * y.value| <= (2 : Real) ^ (1022 : Int)) :
    (P.ddMul a b).isSome = true := by
  have hQ := safeUnit_pos
  obtain ⟨hh, hhl, hlh, hll⟩ := products_safe ha.2.1 hb.2.1 h
  obtain ⟨hp, hpr, hpe, hp1⟩ := rounds_safe (mul_rounds hP ha.1.1 hb.1.1) hh (by linarith)
  obtain ⟨hc1, hcr1, -, hc11⟩ := rounds_safe (B := safeUnit)
    (fma_rounds hP ha.1.1 hb.1.1 (neg_reading hpr rfl))
    (by rwa [<- sub_eq_add_neg, abs_sub_comm]) (by linarith)
  obtain ⟨ht0, htr0, -, ht01⟩ := rounds_safe (mul_rounds hP ha.1.2 hb.1.2) hll (by linarith)
  obtain ⟨ht1, htr1, -, ht11⟩ := rounds_safe (B := 3 * safeUnit)
    (fma_rounds hP ha.1.1 hb.1.2 htr0) ((abs_add_le _ _).trans (by linarith)) (by linarith)
  obtain ⟨hc2, hcr2, -, hc21⟩ := rounds_safe (B := 5 * safeUnit)
    (fma_rounds hP ha.1.2 hb.1.1 htr1) ((abs_add_le _ _).trans (by linarith)) (by linarith)
  obtain ⟨hc3, hcr3, -, hc31⟩ := rounds_safe (B := 8 * safeUnit)
    (add_rounds hP hcr1 hcr2) ((abs_add_le _ _).trans (by linarith)) (by linarith)
  obtain ⟨r, -, hr, -⟩ :=
    ddNormalize_safe (B := 1162 * safeUnit) hP hpr hcr3 (by linarith) (by linarith)
  simp only [Primitives.ddMul, Primitives.twoProduct, hp, hc1, ht0, ht1, hc2, hc3, hr,
    Option.bind_eq_bind, Option.bind_some, Option.isSome_some]

end Kalyx.Proofs.Binary64DoubleDoubleMath.SafeRange
