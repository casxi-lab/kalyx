module

public import Kalyx.Spec.Binary64.DoubleDouble
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.HalfUlpBounds
import Kalyx.Proofs.Binary64.DoubleDoubleParts
import Kalyx.Proofs.Binary64DoubleDoubleMath.Rounding
import Kalyx.Proofs.Binary64DoubleDoubleMath.Operands
import Mathlib.Util.CountHeartbeats

/-!
# Double-double error bounds: rounded sums of representable values

Helper module of the proofs that the double-double algorithms meet their error
bounds; it registers nothing and imports no generated code. The sum of two representable
values lies on their common grid, so it is exact where it is subnormal, and its rounding
has a relative error bound everywhere. The bounds here are stated against a power of two
of any exponent. They hold up to the overflow threshold and need no lower bound, and the
estimates that use them are linear in the scale.
-/

namespace Kalyx.Proofs.Binary64DoubleDoubleMath.AddCancellation

open Kalyx.Spec.Binary64
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.HalfUlpBounds
open Kalyx.Proofs.Binary64.DoubleDoubleParts
open Kalyx.Proofs.Binary64DoubleDoubleMath.Rounding
open Kalyx.Proofs.Binary64DoubleDoubleMath.Operands

/-! ## Powers of two -/

/-- A scale: a power of two of any exponent. -/
@[expose] public def PowerOfTwo (s : Real) : Prop := exists m : Int, s = (2 : Real) ^ m

/-- A power of two is positive. -/
public theorem PowerOfTwo.pos {s : Real} (h : PowerOfTwo s) : 0 < s := by
  obtain ⟨m, rfl⟩ := h
  exact two_zpow_pos m

/-- Twice a power of two is one. -/
public theorem PowerOfTwo.double {s : Real} (h : PowerOfTwo s) : PowerOfTwo (2 * s) := by
  obtain ⟨m, rfl⟩ := h
  exact ⟨m + 1, (two_zpow_succ m).symm⟩

/-- Half a power of two is one. -/
public theorem PowerOfTwo.half {s : Real} (h : PowerOfTwo s) : PowerOfTwo (s / 2) := by
  obtain ⟨m, rfl⟩ := h
  have hs := two_zpow_succ (m - 1)
  rw [sub_add_cancel] at hs
  exact ⟨m - 1, by linarith⟩

/-- The unit roundoff times a power of two is one. -/
public theorem PowerOfTwo.roundoff {s : Real} (h : PowerOfTwo s) :
    PowerOfTwo (unitRoundoff * s) := by
  obtain ⟨m, rfl⟩ := h
  have hs := unitRoundoff_pow_mul 1 m
  rw [pow_one] at hs
  exact ⟨_, hs⟩

/-! ## The rounding of a sum -/

/-- A sum of two representable values is exact up to the start of the normal range. -/
private theorem small_sum_mem {x y : Real} (hx : binary64.repr x) (hy : binary64.repr y)
    (h : |x + y| <= (2 : Real) ^ (-1022 : Int)) : binary64.repr (x + y) := by
  obtain ⟨m, hm⟩ := multiple_ulp binary64 (a := 0) hx (by rw [abs_zero]; exact abs_nonneg x)
  obtain ⟨n, hn⟩ := multiple_ulp binary64 (a := 0) hy (by rw [abs_zero]; exact abs_nonneg y)
  rw [ulp_zero] at hm hn
  refine mem_of_multiple binary64 le_rfl (qmin_le_qmax binary64) ⟨m + n, ?_⟩ (h.trans_lt ?_)
  . rw [hm, hn]
    push_cast
    ring
  . rw [<- zpow_natCast, <- two_zpow_add]
    exact zpow_lt_zpow_right₀ (by norm_num) (by decide)

/-- A sum of two representable values within the power of two `s` is rounded with an
error of at most half the unit roundoff times `s`. -/
public theorem sum_error_le {x y s : Real} (hx : binary64.repr x) (hy : binary64.repr y)
    (hs : PowerOfTwo s) (h : |x + y| <= s) (ht : |x + y| < binary64.threshold) :
    |binary64.nearest (x + y) - (x + y)| <= unitRoundoff * s / 2 := by
  have hexact : binary64.repr (x + y) ->
      |binary64.nearest (x + y) - (x + y)| <= unitRoundoff * s / 2 := by
    intro hm
    rw [nearest_self binary64 hm, sub_self, abs_zero]
    linarith [hs.roundoff.pos]
  obtain ⟨m, rfl⟩ := hs
  by_cases hm : m <= -1022
  . exact hexact (small_sum_mem hx hy (h.trans (two_zpow_le_two_zpow hm)))
  rcases h.lt_or_eq with hlt | heq
  . have he := rounding_error_quantum binary64 (q := m - 53)
      (show (-1074 : Int) <= m - 53 by omega)
      (show |x + y| < (2 : Real) ^ (m - 53 + 53) by rwa [sub_add_cancel]) ht
    have h1 := unitRoundoff_pow_mul 1 m
    have h2 := two_zpow_succ (m - 53 - 1)
    rw [pow_one, Nat.cast_one, mul_one] at h1
    rw [sub_add_cancel] at h2
    linarith
  . have hmax : m < binary64.emax + 1 := by
      have hlt := ht.trans (threshold_lt binary64)
      rw [heq] at hlt
      exact (zpow_lt_zpow_iff_right₀ (by norm_num)).1 hlt
    have hp := two_zpow_mem binary64 (k := m) (show (-1074 : Int) <= m by omega) (by omega)
    rw [<- heq] at hp
    rcases abs_choice (x + y) with hc | hc
    . exact hexact (by rwa [hc] at hp)
    . exact hexact (by simpa only [hc, neg_neg] using neg_mem binary64 hp)

/-- The rounding of a sum has the relative error bound of the normal range everywhere
below the overflow threshold. -/
public theorem sum_error_relative {x y : Real} (hx : binary64.repr x) (hy : binary64.repr y)
    (ht : |x + y| < binary64.threshold) :
    |binary64.nearest (x + y) - (x + y)| <= unitRoundoff * |x + y| := by
  by_cases h0 : x + y = 0
  . rw [h0, nearest_self binary64 (zero_mem binary64), sub_self, abs_zero, mul_zero]
  . have h := sum_error_le hx hy ⟨_, rfl⟩ (abs_lt_two_zpow_log_succ (x + y)).le ht
    rw [two_zpow_succ] at h
    linarith [mul_le_mul_of_nonneg_left (two_zpow_log_le h0) unitRoundoff_pos.le]

/-- A multiple of a power of two with a coefficient of at most 53 bits that bounds a sum
of two representable values bounds its rounding. Below the grid of the format the sum is
exact, and above the finite range the rounding saturates, so the exponent is free. -/
public theorem sum_abs_le {x y s r : Real} (hx : binary64.repr x) (hy : binary64.repr y)
    (hs : PowerOfTwo s) (n : Int) (h0 : 0 <= n) (hn : n < 2 ^ 53) (hr : (n : Real) * s = r)
    (h : |x + y| <= r) : |binary64.nearest (x + y)| <= r := by
  obtain ⟨e, rfl⟩ := hs
  subst hr
  have hp := two_zpow_pos e
  have hn0 : (0 : Real) <= n := by exact_mod_cast h0
  have hn1 : (n : Real) < 2 ^ 53 := by exact_mod_cast hn
  by_cases he : e < -1074
  . have hsmall : (n : Real) * (2 : Real) ^ e <= (2 : Real) ^ (-1022 : Int) := by
      calc (n : Real) * (2 : Real) ^ e <= (2 : Real) ^ 53 * (2 : Real) ^ e :=
            mul_le_mul_of_nonneg_right hn1.le hp.le
        _ = (2 : Real) ^ (((53 : Nat) : Int) + e) := by rw [two_zpow_add, zpow_natCast]
        _ <= (2 : Real) ^ (-1022 : Int) := two_zpow_le_two_zpow (by omega)
    rwa [nearest_self binary64 (small_sum_mem hx hy (h.trans hsmall))]
  by_cases hbig : binary64.maxFinite <= (n : Real) * (2 : Real) ^ e
  . have hm := nearest_mem binary64 (x + y)
    exact (abs_le.2 ⟨neg_maxFinite_le binary64 hm, le_maxFinite binary64 hm⟩).trans hbig
  refine nearest_abs_le_anchor binary64 (mem_of_multiple binary64 (q := min e 971)
    (le_min ((by decide : binary64.qmin <= -1074).trans (not_lt.1 he)) (by decide))
    ((min_le_right _ _).trans (by decide)) (multiple_of_le (min_le_left _ _) ⟨n, rfl⟩) ?_) h
  rw [abs_of_nonneg (mul_nonneg hn0 hp.le)]
  rcases le_total e 971 with hc | hc
  . rw [min_eq_left hc]
    exact mul_lt_mul_of_pos_right hn1 hp
  . rw [min_eq_right hc, <- zpow_natCast, <- two_zpow_add]
    exact (not_le.1 hbig).trans ((maxFinite_lt binary64).trans_le
      (two_zpow_le_two_zpow (by decide)))

/-! ## The parts of a stored sum -/

/-- The low part of the stored sum of two representable values. -/
private theorem stored_low {z : DD} {x y : Real} (hz : z.Normalized binary64)
    (hv : z.value = x + y) :
    |z.lo| = |binary64.nearest (x + y) - (x + y)| /\ |x + y| < binary64.threshold := by
  have hn := hz.2.2.2
  have ht := hz.2.2.1
  rw [hv] at hn ht
  rw [hn, <- hv, abs_sub_comm, DD.value, add_sub_cancel_left]
  exact ⟨rfl, by rw [<- DD.value, hv]; exact ht⟩

/-- The low part of a stored sum within the power of two `s`. -/
public theorem stored_low_le {z : DD} {x y s : Real} (hz : z.Normalized binary64)
    (hv : z.value = x + y) (hx : binary64.repr x) (hy : binary64.repr y) (hs : PowerOfTwo s)
    (h : |x + y| <= s) : |z.lo| <= unitRoundoff * s / 2 := by
  have hl := stored_low hz hv
  rw [hl.1]
  exact sum_error_le hx hy hs h hl.2

/-- The low part of a stored sum, relative to the sum. -/
public theorem stored_low_relative {z : DD} {x y : Real} (hz : z.Normalized binary64)
    (hv : z.value = x + y) (hx : binary64.repr x) (hy : binary64.repr y) :
    |z.lo| <= unitRoundoff * |x + y| := by
  have hl := stored_low hz hv
  rw [hl.1]
  exact sum_error_relative hx hy hl.2

/-- The high part of a stored sum within a multiple of a power of two. -/
public theorem stored_high_le {z : DD} {x y s r : Real} (hz : z.Normalized binary64)
    (hv : z.value = x + y) (hx : binary64.repr x) (hy : binary64.repr y) (hs : PowerOfTwo s)
    (n : Int) (h0 : 0 <= n) (hn : n < 2 ^ 53) (hr : (n : Real) * s = r)
    (h : |x + y| <= r) : |z.hi| <= r := by
  rw [<- hz.2.2.2, hv]
  exact sum_abs_le hx hy hs n h0 hn hr h

/-- A representable stored sum is its high part. -/
public theorem stored_exact {z : DD} {r : Real} (hz : z.Normalized binary64)
    (hv : z.value = r) (hr : binary64.repr r) : z.hi = r /\ z.lo = 0 := by
  have hn := hz.2.2.2
  rw [hv, nearest_self binary64 hr] at hn
  refine ⟨hn.symm, ?_⟩
  rw [DD.value, <- hn] at hv
  linarith

/-! ## The operands of an addition -/

/-- The low part of a normalized pair whose high part is below a power of two. -/
private theorem low_below {d : DD} {s : Real} (hd : d.Normalized binary64)
    (hs : PowerOfTwo s) (h : |d.hi| < s) : |d.lo| <= unitRoundoff * s / 2 := by
  by_cases h0 : d.hi = 0
  . rw [lo_eq_zero_of_hi hd h0, abs_zero]
    linarith [hs.roundoff.pos]
  . obtain ⟨m, rfl⟩ := hs
    have hk : Int.log 2 |d.hi| < m :=
      (zpow_lt_zpow_iff_right₀ (by norm_num)).1 ((two_zpow_log_le h0).trans_lt h)
    have hm := two_zpow_le_two_zpow (show Int.log 2 |d.hi| + 1 <= m by omega)
    rw [two_zpow_succ] at hm
    linarith [low_binade_bound hd h0, mul_le_mul_of_nonneg_left hm unitRoundoff_pos.le]

/-- Two operands with the larger, positive high part first, against the power of two `B`
that opens the binade of this part. The low part of the second operand halves with the
bound of its high part. -/
public theorem operands_le {x y : DD} (hx : x.Normalized binary64) (hy : y.Normalized binary64)
    (h0 : 0 < x.hi) (ho : |y.hi| <= x.hi) :
    exists B : Real, PowerOfTwo B /\ B <= x.hi /\ x.hi <= (2 - 2 * unitRoundoff) * B /\
      |x.lo| <= unitRoundoff * B /\ |y.lo| <= unitRoundoff * B /\
      (|y.hi| < B -> |y.lo| <= unitRoundoff * B / 2) := by
  have h1 := two_zpow_log_le h0.ne'
  have h2 := input_binade_upper hx.1 h0.ne'
  have h3 := low_binade_bound hx h0.ne'
  have hB : PowerOfTwo ((2 : Real) ^ Int.log 2 |x.hi|) := ⟨_, rfl⟩
  generalize (2 : Real) ^ Int.log 2 |x.hi| = B at h1 h2 h3 hB
  rw [abs_of_pos h0] at h1 h2
  refine ⟨B, hB, h1, h2, h3, ?_, low_below hy hB⟩
  have h4 := low_below hy hB.double (by linarith [hB.roundoff.pos])
  linarith

/-- The exact sum is at least the sum of the high parts less the low parts. -/
public theorem exact_sum_ge (x y : DD) :
    x.hi + y.hi - |x.lo + y.lo| <= |x.value + y.value| := by
  have h1 := neg_abs_le (x.lo + y.lo)
  have h2 := le_abs_self (x.value + y.value)
  simp only [DD.value] at h2 ⊢
  linarith

/-! ## The published constant -/

/-- An exact result meets the bound. -/
public theorem relErrorBound_of_eq {r e : Real} (h : r = e) : RelErrorBound r e ddAddError := by
  have hu := unitRoundoff_pos
  rw [RelErrorBound, h, sub_self, abs_zero, ddAddError]
  positivity

/-- An error of `3 u^2 S` meets the bound when the exact value reaches `(1 - 4 u) S`. The
term `13 u^3` of the constant pays for the missing `4 u S`, with a margin of
`u^3 (1 - 52 u)`. -/
public theorem relErrorBound_of_scale {r e S : Real} (hS : 0 <= S)
    (hv : (1 - 4 * unitRoundoff) * S <= |e|) (he : |r - e| <= 3 * unitRoundoff ^ 2 * S) :
    RelErrorBound r e ddAddError := by
  have hu := unitRoundoff_pos
  have hs := unitRoundoff_small
  have h0 : 0 <= ddAddError := by
    unfold ddAddError
    positivity
  have h1 : 3 * unitRoundoff ^ 2 <= ddAddError * (1 - 4 * unitRoundoff) := by
    have h2 := mul_nonneg (pow_pos hu 3).le (by linarith : 0 <= 1 - 52 * unitRoundoff)
    unfold ddAddError
    linarith
  calc |r - e| <= 3 * unitRoundoff ^ 2 * S := he
    _ <= ddAddError * (1 - 4 * unitRoundoff) * S := mul_le_mul_of_nonneg_right h1 hS
    _ = ddAddError * ((1 - 4 * unitRoundoff) * S) := mul_assoc _ _ _
    _ <= ddAddError * |e| := mul_le_mul_of_nonneg_left hv h0

end Kalyx.Proofs.Binary64DoubleDoubleMath.AddCancellation
