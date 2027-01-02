module

public import Kalyx.Spec.Binary64.DoubleDouble
public import Kalyx.Proofs.Binary64DoubleDoubleMath.AddTrace
import Kalyx.Proofs.Binary64DoubleDoubleMath.Operands
import Kalyx.Proofs.Binary64DoubleDoubleMath.AddCancellation
import Mathlib.Util.CountHeartbeats

/-!
# Double-double error bounds: addition without cancellation of the high parts

Helper module of the proofs that the double-double algorithms meet their error
bounds; it registers nothing and imports no generated code. The sum of the high parts is
here more than half of the larger one. With `B` the power of two that opens the binade of
that part and `u` the unit roundoff, three ranges of the sum are estimated apart, each
with its own power of two for every intermediate result: up to `(1 - 2 u) B`, up to
`(2 - 4 u) B`, and above. In each the two corrections lose at most `3 u^2` times a scale
of which the exact sum reaches the part `1 - 4 u`.
-/

namespace Kalyx.Proofs.Binary64DoubleDoubleMath.AddFar

open Kalyx.Spec.Binary64
open Kalyx.Proofs.Binary64DoubleDoubleMath.Operands
open Kalyx.Proofs.Binary64DoubleDoubleMath.AddTrace
open Kalyx.Proofs.Binary64DoubleDoubleMath.AddCancellation

variable {x y s t v : DD} {c w B : Real}

/-- The products of a scale with the unit roundoff that the estimates compare. -/
private theorem scale_le (hB : 0 < B) :
    0 < unitRoundoff * B /\ 1048576 * (unitRoundoff * B) <= B /\
      1048576 * (unitRoundoff * (unitRoundoff * B)) <= unitRoundoff * B := by
  have hu := mul_pos unitRoundoff_pos hB
  have h1 := mul_le_mul_of_nonneg_right unitRoundoff_small hB.le
  have h2 := mul_le_mul_of_nonneg_right unitRoundoff_small hu.le
  exact ⟨hu, by linarith, by linarith⟩

/-- A sum of high parts up to `(1 - 2 u) B`: the second high part is negative and below
`B`, so that its low part halves. -/
private theorem low_range (hx : x.Normalized binary64) (hy : y.Normalized binary64)
    (h : Trace x y s t v c w) (hB : PowerOfTwo B) (h1 : B <= x.hi)
    (hxl : |x.lo| <= unitRoundoff * B) (hyl : |y.hi| < B -> |y.lo| <= unitRoundoff * B / 2)
    (hf : x.hi / 2 < x.hi + y.hi)
    (hr : x.hi + y.hi <= (1 - 2 * unitRoundoff) * B) :
    RelErrorBound (v.hi + w) (x.value + y.value) ddAddError := by
  obtain ⟨hq, hq1, hq2⟩ := scale_le hB.pos
  have hyl' := hyl (by rw [abs_of_neg (by linarith)]; linarith)
  have hH : |x.hi + y.hi| = x.hi + y.hi := abs_of_pos (by linarith)
  have hL : |x.lo + y.lo| <= 3 * (unitRoundoff * B / 2) := (abs_add_le _ _).trans (by linarith)
  have ht1 := stored_high_le h.t_normal h.t_value hx.2.1 hy.2.1 hB.roundoff.half 3
    (by norm_num) (by norm_num) (by norm_num) hL
  have ht2 := stored_low_le h.t_normal h.t_value hx.2.1 hy.2.1 hB.roundoff.double
    (by linarith)
  have hs1 := stored_high_le h.s_normal h.s_value hx.1 hy.1 hB.roundoff.double
    4503599627370495 (by norm_num) (by norm_num) (r := (1 - 2 * unitRoundoff) * B)
    (by push_cast; linarith [roundoff_scale B]) (by rwa [hH])
  have hs2 := stored_low_le h.s_normal h.s_value hx.1 hy.1 hB (by linarith)
  have hc : |s.lo + t.hi| <= 2 * (unitRoundoff * B) := (abs_add_le _ _).trans (by linarith)
  have hce := sum_error_le h.s_normal.2.1 h.t_normal.1 hB.roundoff.double hc h.c_finite
  have hc1 := sum_abs_le h.s_normal.2.1 h.t_normal.1 hB.roundoff.double 1 (by norm_num)
    (by norm_num) (by norm_num) hc
  rw [<- h.c_eq] at hc1
  have hv2 := stored_low_le h.v_normal h.v_value h.s_normal.1 h.c_mem hB
    ((abs_add_le _ _).trans (by linarith))
  have hwe := sum_error_le h.t_normal.2.1 h.v_normal.2.1 hB.roundoff
    ((abs_add_le _ _).trans (by linarith)) h.w_finite
  refine relErrorBound_of_scale (S := B / 2) hB.half.pos.le ?_ ?_
  . linarith [exact_sum_ge x y]
  . linarith [h.error_le hce hwe]

/-- A sum of high parts between `(1 - 2 u) B` and `(2 - 4 u) B`. -/
private theorem middle_range (hx : x.Normalized binary64) (hy : y.Normalized binary64)
    (h : Trace x y s t v c w) (hB : PowerOfTwo B) (hxl : |x.lo| <= unitRoundoff * B)
    (hyl : |y.lo| <= unitRoundoff * B) (hf : (1 - 2 * unitRoundoff) * B < x.hi + y.hi)
    (hr : x.hi + y.hi <= (2 - 4 * unitRoundoff) * B) :
    RelErrorBound (v.hi + w) (x.value + y.value) ddAddError := by
  obtain ⟨hq, hq1, hq2⟩ := scale_le hB.pos
  have hH : |x.hi + y.hi| = x.hi + y.hi := abs_of_pos (by linarith)
  have hL : |x.lo + y.lo| <= 2 * (unitRoundoff * B) := (abs_add_le _ _).trans (by linarith)
  have ht1 := stored_high_le h.t_normal h.t_value hx.2.1 hy.2.1 hB.roundoff.double 1
    (by norm_num) (by norm_num) (by norm_num) hL
  have ht2 := stored_low_le h.t_normal h.t_value hx.2.1 hy.2.1 hB.roundoff.double hL
  have hs1 := stored_high_le h.s_normal h.s_value hx.1 hy.1 hB.roundoff.double
    9007199254740990 (by norm_num) (by norm_num) (r := (2 - 4 * unitRoundoff) * B)
    (by push_cast; linarith [roundoff_scale B]) (by rwa [hH])
  have hs2 := stored_low_le h.s_normal h.s_value hx.1 hy.1 hB.double (by linarith)
  have hc : |s.lo + t.hi| <= 3 * (unitRoundoff * B) := (abs_add_le _ _).trans (by linarith)
  have hce := sum_error_le h.s_normal.2.1 h.t_normal.1 hB.roundoff.double.double
    (by linarith) h.c_finite
  have hc1 := sum_abs_le h.s_normal.2.1 h.t_normal.1 hB.roundoff 3 (by norm_num)
    (by norm_num) (by norm_num) hc
  rw [<- h.c_eq] at hc1
  have hv2 := stored_low_le h.v_normal h.v_value h.s_normal.1 h.c_mem hB.double
    ((abs_add_le _ _).trans (by linarith))
  have hwe := sum_error_le h.t_normal.2.1 h.v_normal.2.1 hB.roundoff.double
    ((abs_add_le _ _).trans (by linarith)) h.w_finite
  refine relErrorBound_of_scale hB.pos.le ?_ ?_
  . linarith [exact_sum_ge x y]
  . linarith [h.error_le hce hwe]

/-- A sum of high parts above `(2 - 4 u) B`. -/
private theorem high_range (hx : x.Normalized binary64) (hy : y.Normalized binary64)
    (h : Trace x y s t v c w) (hB : PowerOfTwo B) (hxl : |x.lo| <= unitRoundoff * B)
    (hyl : |y.lo| <= unitRoundoff * B) (hf : (2 - 4 * unitRoundoff) * B < x.hi + y.hi)
    (hr : x.hi + y.hi <= 4 * B) :
    RelErrorBound (v.hi + w) (x.value + y.value) ddAddError := by
  obtain ⟨hq, hq1, hq2⟩ := scale_le hB.pos
  have hH : |x.hi + y.hi| = x.hi + y.hi := abs_of_pos (by linarith)
  have hL : |x.lo + y.lo| <= 2 * (unitRoundoff * B) := (abs_add_le _ _).trans (by linarith)
  have ht1 := stored_high_le h.t_normal h.t_value hx.2.1 hy.2.1 hB.roundoff.double 1
    (by norm_num) (by norm_num) (by norm_num) hL
  have ht2 := stored_low_le h.t_normal h.t_value hx.2.1 hy.2.1 hB.roundoff.double hL
  have hs1 := stored_high_le h.s_normal h.s_value hx.1 hy.1 hB.double.double 1
    (by norm_num) (by norm_num) (r := 4 * B) (by push_cast; ring) (by linarith)
  have hs2 := stored_low_le h.s_normal h.s_value hx.1 hy.1 hB.double.double (by linarith)
  have hc : |s.lo + t.hi| <= 2 * (2 * (unitRoundoff * B)) :=
    (abs_add_le _ _).trans (by linarith)
  have hce := sum_error_le h.s_normal.2.1 h.t_normal.1 hB.roundoff.double.double hc h.c_finite
  have hc1 := sum_abs_le h.s_normal.2.1 h.t_normal.1 hB.roundoff.double.double 1 (by norm_num)
    (by norm_num) (by norm_num) hc
  rw [<- h.c_eq] at hc1
  have hv2 := stored_low_le h.v_normal h.v_value h.s_normal.1 h.c_mem hB.double.double.double
    ((abs_add_le _ _).trans (by linarith))
  have hwe := sum_error_le h.t_normal.2.1 h.v_normal.2.1 hB.roundoff.double.double.double
    ((abs_add_le _ _).trans (by linarith)) h.w_finite
  refine relErrorBound_of_scale hB.double.pos.le ?_ ?_
  . linarith [exact_sum_ge x y]
  . linarith [h.error_le hce hwe]

/-- The error bound when the high parts do not cancel to half of the larger one. -/
public theorem far_bound (hx : x.Normalized binary64) (hy : y.Normalized binary64)
    (h : Trace x y s t v c w) (h0 : 0 < x.hi) (ho : |y.hi| <= x.hi)
    (hf : x.hi / 2 < x.hi + y.hi) :
    RelErrorBound (v.hi + w) (x.value + y.value) ddAddError := by
  obtain ⟨B, hB, h1, h2, hxl, hyl, hyl'⟩ := operands_le hx hy h0 ho
  rcases le_or_gt (x.hi + y.hi) ((1 - 2 * unitRoundoff) * B) with hr | hr
  . exact low_range hx hy h hB h1 hxl hyl' hf hr
  rcases le_or_gt (x.hi + y.hi) ((2 - 4 * unitRoundoff) * B) with hr' | hr'
  . exact middle_range hx hy h hB hxl hyl hr hr'
  . exact high_range hx hy h hB hxl hyl hr'
      (by linarith [le_abs_self y.hi, (scale_le hB.pos).1])

end Kalyx.Proofs.Binary64DoubleDoubleMath.AddFar
