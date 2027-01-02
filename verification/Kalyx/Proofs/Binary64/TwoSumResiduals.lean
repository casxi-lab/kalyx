module

public import Kalyx.Spec.Binary64.Format
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.HalfUlpBounds
import Mathlib.Util.CountHeartbeats

/-!
# Binary formats: the residuals of a rounded sum

Helper module of the proofs about the error-free transformations; it registers
nothing and speaks of the reals only. For representable `x` and `y`, the error of
the rounded sum `s` of `x + y` is representable (`residual_mem`). When `x` dominates
in magnitude, so is `s - x` (`nearest_sub_mem`), and otherwise the difference `s - x`
is a sum to which both facts apply again (`differences_mem`). No fact here depends on
how ties are broken, and none needs a bound on `x + y`: beyond the finite range,
`nearest` saturates.
-/

namespace Kalyx.Proofs.Binary64.TwoSumResiduals

open Kalyx.Spec.Binary64
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.HalfUlpBounds

/-! ## Nearby values and doubles -/

private theorem sterbenz_ordered (F : Format) {x y : Real} (hx : F.repr x) (hy : F.repr y)
    (h0 : 0 <= x) (hxy : x <= y) (hyx : y <= 2 * x) : F.repr (y - x) := by
  obtain ⟨m, hm⟩ := multiple_ulp F (a := x) hx le_rfl
  obtain ⟨n, hn⟩ := multiple_ulp F (a := x) hy (abs_le_abs_of_nonneg h0 hxy)
  refine mem_of_multiple_ulp F hx ⟨n - m, ?_⟩ ?_
  . push_cast
    linarith
  . rw [abs_of_nonneg (by linarith), abs_of_nonneg h0]
    linarith

/-- Sterbenz: the difference of two values within a factor of two of each other is
representable. The bounds make both values nonnegative. The double-double error bounds
use it where the high parts cancel. -/
public theorem sterbenz (F : Format) {x y : Real} (hx : F.repr x) (hy : F.repr y)
    (h1 : x <= 2 * y) (h2 : y <= 2 * x) : F.repr (y - x) := by
  rcases le_total x y with h | h
  . exact sterbenz_ordered F hx hy (by linarith) h h2
  . rw [<- neg_sub]
    exact neg_mem F (sterbenz_ordered F hy hx (by linarith) h h1)

/-- The double of a representable value is representable or lies above the finite
range, where rounding to nearest saturates: it bounds the roundings below it. -/
private theorem nearest_le_double (F : Format) {x z : Real} (hx : F.repr x) (h0 : 0 <= x)
    (h : z <= 2 * x) : F.nearest z <= 2 * x := by
  by_cases hd : F.repr (2 * x)
  . exact nearest_le F hd h
  . refine (le_maxFinite F (nearest_mem F z)).trans ?_
    by_contra hc
    obtain ⟨m, e, hm, he1, he2, hxe⟩ := (mem_repr_iff F).1 hx
    apply hd
    by_cases he : e < F.qmax
    . refine (mem_repr_iff F).2 ⟨m, e + 1, hm, by omega, by omega, ?_⟩
      rw [hxe, two_zpow_add, zpow_one]
      ring
    . obtain rfl : e = F.qmax := by omega
      have hz : (0 : Real) < (2 : Real) ^ F.qmax := zpow_pos (by norm_num) _
      refine mem_of_multiple F he1 le_rfl ⟨2 * m, ?_⟩ ?_
      . rw [hxe]
        push_cast
        ring
      . rw [abs_of_nonneg (by linarith)]
        have hlt := not_le.1 hc
        rw [Format.maxFinite, sub_mul, one_mul] at hlt
        linarith

/-! ## The residual of a sum -/

/-- A sum whose rounding is smaller in magnitude than both operands is exact. -/
private theorem add_mem_of_nearest_lt (F : Format) {x y : Real} (hx : F.repr x)
    (hy : F.repr y) (hyx : |y| <= |x|) (h : |F.nearest (x + y)| < |y|) : F.repr (x + y) := by
  obtain ⟨m, hm⟩ := multiple_ulp F (a := y) hx hyx
  obtain ⟨n, hn⟩ := multiple_ulp F (a := y) hy le_rfl
  refine mem_of_multiple_ulp F hy ⟨m + n, ?_⟩ ?_
  . push_cast
    linarith
  . by_contra hc
    exact absurd (abs_le_abs_nearest F hy (not_le.1 hc).le) (not_le.2 h)

private theorem residual_mem_ordered (F : Format) {x y : Real} (hx : F.repr x)
    (hy : F.repr y) (hyx : |y| <= |x|) : F.repr (x + y - F.nearest (x + y)) := by
  rcases lt_or_ge |F.nearest (x + y)| |y| with h | h
  . rw [nearest_self F (add_mem_of_nearest_lt F hx hy hyx h), sub_self]
    exact zero_mem F
  . obtain ⟨m, hm⟩ := multiple_ulp F (a := y) hx hyx
    obtain ⟨n, hn⟩ := multiple_ulp F (a := y) hy le_rfl
    obtain ⟨k, hk⟩ := multiple_ulp F (a := y) (nearest_mem F (x + y)) h
    refine mem_of_multiple_ulp F hy ⟨m + n - k, ?_⟩ ?_
    . push_cast
      linarith
    . have hb := nearest_best_all F (z := x + y) hx
      rwa [add_sub_cancel_left] at hb

/-- The error of a rounded sum of two representable values is representable. -/
public theorem residual_mem (F : Format) {x y : Real} (hx : F.repr x) (hy : F.repr y) :
    F.repr (x + y - F.nearest (x + y)) := by
  rcases le_total |y| |x| with h | h
  . exact residual_mem_ordered F hx hy h
  . rw [add_comm x y]
    exact residual_mem_ordered F hy hx h

/-! ## The rounded sum less an operand -/

/-- Half a representable value is representable, or the value lies on the lowest
grid, which contains the sums that do not exceed it. The double-double error bounds use
it where the low parts cancel the high ones. -/
public theorem half_mem_or_add_mem (F : Format) {x y : Real} (hx : F.repr x)
    (hy : F.repr y) (h : |x + y| <= |x|) : F.repr (x / 2) \/ F.repr (x + y) := by
  obtain ⟨m, e, hm, he1, he2, hxe⟩ := (mem_repr_iff F).1 hx
  by_cases he : F.qmin < e
  . left
    refine (mem_repr_iff F).2 ⟨m, e - 1, hm, by omega, by omega, ?_⟩
    have hs := two_zpow_add (e - 1) 1
    rw [sub_add_cancel, zpow_one] at hs
    rw [hxe, hs]
    ring
  . right
    obtain rfl : e = F.qmin := by omega
    have hz : (0 : Real) < (2 : Real) ^ F.qmin := zpow_pos (by norm_num) _
    obtain ⟨n, hn⟩ := multiple_ulp F (a := 0) hy (by rw [abs_zero]; exact abs_nonneg y)
    rw [ulp_zero] at hn
    refine mem_of_multiple F le_rfl he2 ⟨m + n, ?_⟩ (h.trans_lt ?_)
    . rw [hxe, hn]
      push_cast
      ring
    . rw [hxe, abs_mul, abs_of_pos hz]
      have hm' : |(m : Real)| < (2 : Real) ^ F.p := by
        have hi : |m| < 2 ^ F.p := by omega
        exact_mod_cast hi
      exact mul_lt_mul_of_pos_right hm' hz

private theorem nearest_sub_mem_nonneg (F : Format) {x y : Real} (hx : F.repr x)
    (hy : F.repr y) (h0 : 0 <= x) (hyx : |y| <= x) : F.repr (F.nearest (x + y) - x) := by
  obtain ⟨hy1, hy2⟩ := abs_le.1 hyx
  have hs0 : 0 <= F.nearest (x + y) := le_nearest F (zero_mem F) (by linarith)
  have hs2 : F.nearest (x + y) <= 2 * x := nearest_le_double F hx h0 (by linarith)
  rcases le_or_gt x (2 * F.nearest (x + y)) with h | h
  . exact sterbenz F hx (nearest_mem F _) h hs2
  . -- The rounded sum is below `x / 2`: the operands cancel and the sum is exact.
    have hyneg : y < 0 := by
      by_contra hc
      have := le_nearest F hx (z := x + y) (by linarith)
      linarith
    have hmem : F.repr (x + y) := by
      rcases half_mem_or_add_mem F hx hy
        (by rw [abs_of_nonneg (by linarith), abs_of_nonneg h0]; linarith) with hh | hh
      . rcases le_or_gt (x / 2) (x + y) with hc | hc
        . have := le_nearest F hh hc
          linarith
        . have := sterbenz F (neg_mem F hy) hx (by linarith) (by linarith)
          rwa [sub_neg_eq_add] at this
      . exact hh
    rw [nearest_self F hmem, add_sub_cancel_left]
    exact hy

/-- The rounded sum less the operand of the larger magnitude is representable. -/
private theorem nearest_sub_mem (F : Format) {x y : Real} (hx : F.repr x) (hy : F.repr y)
    (hyx : |y| <= |x|) : F.repr (F.nearest (x + y) - x) := by
  rcases le_total 0 x with h | h
  . exact nearest_sub_mem_nonneg F hx hy h (by rwa [abs_of_nonneg h] at hyx)
  . have hn := neg_mem F (nearest_sub_mem_nonneg F (neg_mem F hx) (neg_mem F hy)
      (by linarith) (by rwa [abs_neg, <- abs_of_nonpos h]))
    rw [<- neg_add, nearest_neg] at hn
    rwa [show -(-F.nearest (x + y) - -x) = F.nearest (x + y) - x by ring] at hn

/-- With `s` the rounded sum of `x` and `y`, and `v` the rounded difference of `s` and
`x`, the differences of `s` and `v` and of `y` and `v` are representable. Whichever
operand dominates, these two subtractions of `twoSum` are therefore exact. -/
public theorem differences_mem (F : Format) {x y : Real} (hx : F.repr x) (hy : F.repr y) :
    F.repr (F.nearest (x + y) - F.nearest (F.nearest (x + y) - x)) /\
      F.repr (y - F.nearest (F.nearest (x + y) - x)) := by
  have herr := residual_mem F hx hy
  rcases le_total |y| |x| with h | h
  . -- The first difference is exact, so the two others are `x` and the error.
    rw [nearest_self F (nearest_sub_mem F hx hy h), sub_sub_cancel]
    refine ⟨hx, ?_⟩
    rwa [show y - (F.nearest (x + y) - x) = x + y - F.nearest (x + y) by ring]
  constructor
  . rcases le_or_gt |x| |F.nearest (x + y)| with hs | hs
    . -- The first difference is the sum of `s` and `-x`, where `s` dominates.
      have hm := neg_mem F (nearest_sub_mem F (nearest_mem F (x + y)) (neg_mem F hx)
        (by rwa [abs_neg]))
      rwa [neg_sub, <- sub_eq_add_neg] at hm
    . -- The operands cancel, so that the sum is exact.
      rw [add_comm x y] at hs
      have hm := add_mem_of_nearest_lt F hy hx h hs
      rw [add_comm y x] at hm
      rw [nearest_self F hm, add_sub_cancel_left, nearest_self F hy, add_sub_cancel_right]
      exact hx
  . -- The first difference is `y` less the error, where `y` dominates.
    have hb := nearest_best_all F (z := x + y) hy
    rw [add_sub_cancel_right] at hb
    have hm := neg_mem F (nearest_sub_mem F hy (neg_mem F herr) (by rw [abs_neg]; exact hb.trans h))
    rwa [neg_sub, show y + -(x + y - F.nearest (x + y)) = F.nearest (x + y) - x by ring] at hm

end Kalyx.Proofs.Binary64.TwoSumResiduals
