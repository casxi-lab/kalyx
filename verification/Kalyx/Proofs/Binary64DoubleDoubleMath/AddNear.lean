module

public import Kalyx.Spec.Binary64.DoubleDouble
public import Kalyx.Proofs.Binary64DoubleDoubleMath.AddTrace
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.HalfUlpBounds
import Kalyx.Proofs.Binary64.TwoSumResiduals
import Kalyx.Proofs.Binary64.DoubleDoubleParts
import Kalyx.Proofs.Binary64DoubleDoubleMath.Operands
import Kalyx.Proofs.Binary64DoubleDoubleMath.AddCancellation
import Mathlib.Util.CountHeartbeats

/-!
# Double-double error bounds: addition under cancellation of the high parts

Helper module of the proofs that the double-double algorithms meet their error
bounds; it registers nothing and imports no generated code. The sum of the high parts is
here at most half of the larger one, hence exact. Either the sum of the low parts is no
larger than the exact result, and the two remaining roundings are small against it, or
the low parts cancel the high sum, and then every step of the addition is exact.
-/

namespace Kalyx.Proofs.Binary64DoubleDoubleMath.AddNear

open Kalyx.Spec.Binary64
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.HalfUlpBounds
open Kalyx.Proofs.Binary64.TwoSumResiduals
open Kalyx.Proofs.Binary64.DoubleDoubleParts
open Kalyx.Proofs.Binary64DoubleDoubleMath.Operands
open Kalyx.Proofs.Binary64DoubleDoubleMath.AddTrace
open Kalyx.Proofs.Binary64DoubleDoubleMath.AddCancellation

variable {x y s t v : DD} {c w : Real}

/-- With an exact sum of the high parts, the first correction is the high part of the sum
of the low parts. -/
private theorem exact_high (h : Trace x y s t v c w) (hm : binary64.repr (x.hi + y.hi)) :
    s.hi = x.hi + y.hi /\ s.lo = 0 /\ c = t.hi := by
  obtain ⟨h1, h2⟩ := stored_exact h.s_normal h.s_value hm
  refine ⟨h1, h2, ?_⟩
  rw [h.c_eq, h2, zero_add, nearest_self binary64 h.t_normal.1]

/-- The addition is exact when the sum of the high parts is, and its sum with the rounded
sum of the low parts is too. -/
public theorem exact_of_mem (h : Trace x y s t v c w) (hm : binary64.repr (x.hi + y.hi))
    (ht : binary64.repr (x.hi + y.hi + t.hi)) : v.hi + w = x.value + y.value := by
  obtain ⟨h1, -, h3⟩ := exact_high h hm
  obtain ⟨h4, h5⟩ := stored_exact h.v_normal (by rw [h.v_value, h1, h3]) ht
  have h6 := h.t_value
  rw [h.w_eq, h5, add_zero, nearest_self binary64 h.t_normal.2.1, h4]
  simp only [DD.value] at h6 ⊢
  linarith

/-- The bound when the sum of the low parts is no larger than the exact result. -/
private theorem bound_of_low_le (hx : x.Normalized binary64) (hy : y.Normalized binary64)
    (h : Trace x y s t v c w) (hm : binary64.repr (x.hi + y.hi))
    (hl : |x.lo + y.lo| <= |x.value + y.value|) :
    RelErrorBound (v.hi + w) (x.value + y.value) ddAddError := by
  obtain ⟨h1, h2, h3⟩ := exact_high h hm
  have hu := unitRoundoff_pos
  have ht := stored_low_relative h.t_normal h.t_value hx.2.1 hy.2.1
  have hv := stored_low_relative h.v_normal h.v_value h.s_normal.1 h.c_mem
  have hw := sum_error_relative h.t_normal.2.1 h.v_normal.2.1 h.w_finite
  have he := h.error_le (e1 := 0)
    (by rw [h2, zero_add, nearest_self binary64 h.t_normal.1, sub_self, abs_zero]) hw
  have hs : |s.hi + c| <= |x.value + y.value| + |t.lo| := by
    have h4 := h.t_value
    rw [show s.hi + c = x.value + y.value + -t.lo by
      simp only [DD.value] at h4 ⊢
      linarith, <- abs_neg t.lo]
    exact abs_add_le _ _
  have hA := abs_nonneg (x.value + y.value)
  -- Multiples of the bounds of the two low parts by powers of `u`.
  have h5 := mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left hl hu.le)) hu.le
  have h6 := mul_le_mul_of_nonneg_left h5 hu.le
  have h7 := mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left hs hu.le)) hu.le
  have h8 := mul_le_mul_of_nonneg_left (abs_add_le t.lo v.lo) hu.le
  have h9 := mul_nonneg (pow_pos hu 2).le hA
  have h10 := mul_nonneg (pow_pos hu 3).le hA
  rw [RelErrorBound, ddAddError]
  linarith

/-- The addition is exact when the low parts cancel the sum of the high parts, which
spans at least half of the bound `2 q` of the sum of the low parts. -/
private theorem exact_of_low_gt (hx : x.Normalized binary64) (hy : y.Normalized binary64)
    (h : Trace x y s t v c w) (hm : binary64.repr (x.hi + y.hi)) {q : Real}
    (hq : PowerOfTwo q) (hH : q <= x.hi + y.hi) (hL : |x.lo + y.lo| <= 2 * q)
    (hl : |x.value + y.value| < |x.lo + y.lo|) : v.hi + w = x.value + y.value := by
  have hq0 := hq.pos
  have hn := h.t_normal.2.2.2
  rw [h.t_value] at hn
  have hv := le_abs_self (x.value + y.value)
  rw [show x.value + y.value = (x.hi + y.hi) + (x.lo + y.lo) by simp only [DD.value]; ring] at hv hl
  have hneg : x.lo + y.lo < 0 := by
    by_contra hc
    rw [abs_of_nonneg (not_lt.1 hc)] at hl
    linarith
  rw [abs_of_neg hneg] at hl
  have h1 : t.hi <= 0 := hn ▸ nearest_le binary64 (zero_mem binary64) hneg.le
  have h2 := stored_high_le h.t_normal h.t_value hx.2.1 hy.2.1 hq.double 1
    (by norm_num) (by norm_num) (by norm_num) hL
  rw [abs_of_nonpos h1] at h2
  have key : x.hi + y.hi <= 2 * -t.hi -> binary64.repr (x.hi + y.hi + t.hi) := by
    intro hk
    have hs := sterbenz binary64 (neg_mem binary64 h.t_normal.1) hm (by linarith) hk
    rwa [sub_neg_eq_add] at hs
  refine exact_of_mem h hm ?_
  by_cases hc : x.hi + y.hi <= -t.hi
  . exact key (by linarith)
  rcases half_mem_or_add_mem binary64 hm h.t_normal.1
    (by rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith) with hh | hh
  . have h3 := nearest_le binary64 (neg_mem binary64 hh) (z := x.lo + y.lo) (by linarith)
    rw [hn] at h3
    exact key (by linarith)
  . exact hh

/-- A positive sum of two representable values from half of the scale `B` on is at least
`u B`, a unit of their common grid. -/
private theorem grid_le {a b B : Real} (ha : binary64.repr a) (hb : binary64.repr b)
    (hB : PowerOfTwo B) (h1 : B / 2 <= |a|) (h2 : B / 2 <= |b|) (h : 0 < a + b) :
    unitRoundoff * B <= a + b := by
  have hp := hB.roundoff.pos
  obtain ⟨k, hk⟩ := hB.half
  rw [hk] at h1 h2
  obtain ⟨m, hm⟩ := repr_multiple binary64 ha h1
  obtain ⟨n, hn⟩ := repr_multiple binary64 hb h2
  have hq : (2 : Real) ^ (k - ((binary64.p : Int) - 1)) = unitRoundoff * B := by
    change (2 : Real) ^ (k - 52) = _
    rw [binade_quantum, <- hk]
    ring
  rw [hq] at hm hn
  have hs : a + b = ((m + n : Int) : Real) * (unitRoundoff * B) := by
    rw [hm, hn]
    push_cast
    ring
  rw [hs] at h ⊢
  have h3 : (0 : Real) < ((m + n : Int) : Real) := (mul_pos_iff_of_pos_right hp).1 h
  have h4 : 0 < m + n := by exact_mod_cast h3
  have h5 : (1 : Real) <= ((m + n : Int) : Real) := by exact_mod_cast (by omega : 1 <= m + n)
  linarith [mul_le_mul_of_nonneg_right h5 hp.le]

/-- The error bound when the high parts cancel to at most half of the larger one. -/
public theorem near_bound (hx : x.Normalized binary64) (hy : y.Normalized binary64)
    (h : Trace x y s t v c w) (h0 : 0 < x.hi) (ho : |y.hi| <= x.hi)
    (hf : x.hi + y.hi <= x.hi / 2) :
    RelErrorBound (v.hi + w) (x.value + y.value) ddAddError := by
  have hneg : y.hi < 0 := by linarith
  have ho' := ho
  rw [abs_of_neg hneg] at ho'
  have hm : binary64.repr (x.hi + y.hi) := by
    have hs := sterbenz binary64 (neg_mem binary64 hy.1) hx.1 (by linarith) (by linarith)
    rwa [sub_neg_eq_add] at hs
  by_cases hz : x.hi + y.hi = 0
  . exact relErrorBound_of_eq (exact_of_mem h hm (by rw [hz, zero_add]; exact h.t_normal.1))
  by_cases hl : |x.lo + y.lo| <= |x.value + y.value|
  . exact bound_of_low_le hx hy h hm hl
  obtain ⟨B, hB, h1, -, hxl, hyl, -⟩ := operands_le hx hy h0 ho
  have hp := hB.pos
  have hH := grid_le hx.1 hy.1 hB (by rw [abs_of_pos h0]; linarith)
    (by rw [abs_of_neg hneg]; linarith)
    (lt_of_le_of_ne (by linarith) (Ne.symm hz))
  exact relErrorBound_of_eq (exact_of_low_gt hx hy h hm hB.roundoff hH
    ((abs_add_le _ _).trans (by linarith)) (not_le.1 hl))

end Kalyx.Proofs.Binary64DoubleDoubleMath.AddNear
