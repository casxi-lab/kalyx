module

public import Kalyx.Spec.Binary64.Format
import Kalyx.Proofs.Binary64.Format
import Mathlib.Util.CountHeartbeats

/-!
# Binary formats: multiples of a quantum and the half-ulp bound

Helper module of the proofs about the error of rounding to nearest and about the
error-free transformations; it registers nothing and speaks of the reals only.

A representable value is an integer multiple of the unit in the last place of
every real that is no larger in magnitude, and a multiple of that unit which is
no larger than its representable real is representable. These two facts replace
the choice of a common exponent in the arguments about differences and residuals.
The half-ulp bound holds for every real below the overflow threshold, so it covers
the reals above `maxFinite` that still round to a finite value.
-/

namespace Kalyx.Proofs.Binary64.HalfUlpBounds

open Kalyx.Spec.Binary64
open Kalyx.Proofs.Binary64.Format

/-! ## Multiples of a power of two -/

/-- The bound `2 ^ p * 2 ^ q` on the coefficients at the exponent `q`, as one power. -/
private theorem two_pow_p_mul (F : Format) (q : Int) :
    (2 : Real) ^ F.p * (2 : Real) ^ q = (2 : Real) ^ ((F.p : Int) + q) := by
  rw [two_zpow_add, zpow_natCast]

/-- A multiple of a power of two is a multiple of every smaller one. -/
public theorem multiple_of_le {z : Real} {q e : Int} (h : q <= e)
    (hz : exists n : Int, z = (n : Real) * (2 : Real) ^ e) :
    exists n : Int, z = (n : Real) * (2 : Real) ^ q := by
  obtain ⟨n, rfl⟩ := hz
  refine ⟨n * 2 ^ (e - q).toNat, ?_⟩
  have he : e = ((e - q).toNat : Int) + q := by omega
  conv_lhs => rw [he, two_zpow_add, zpow_natCast]
  push_cast
  ring

/-- A multiple of `2 ^ q` below `2 ^ p * 2 ^ q` in magnitude is representable, for
every quantum exponent `q` of the format. -/
public theorem mem_of_multiple (F : Format) {z : Real} {q : Int} (h1 : F.qmin <= q)
    (h2 : q <= F.qmax) (hz : exists n : Int, z = (n : Real) * (2 : Real) ^ q)
    (h : |z| < (2 : Real) ^ F.p * (2 : Real) ^ q) : F.repr z := by
  obtain ⟨n, rfl⟩ := hz
  have hq : (0 : Real) < (2 : Real) ^ q := zpow_pos (by norm_num) q
  rw [abs_mul, abs_of_pos hq] at h
  have hn : |(n : Real)| < (2 : Real) ^ F.p := lt_of_mul_lt_mul_right h hq.le
  have hn' : |n| < (2 : Int) ^ F.p := by exact_mod_cast hn
  exact (mem_repr_iff F).2 ⟨n, q, by omega, h1, h2, rfl⟩

/-- The powers of two from the least positive value to the top binade are
representable, at the precision `1` too. -/
public theorem two_zpow_mem (F : Format) {k : Int} (h1 : F.qmin <= k) (h2 : k <= F.emax) :
    F.repr ((2 : Real) ^ k) := by
  have hp := F.p_pos
  have hk : (0 : Real) < (2 : Real) ^ k := zpow_pos (by norm_num) k
  refine mem_of_multiple F (q := min k F.qmax) (le_min h1 (qmin_le_qmax F)) (min_le_right _ _)
    (multiple_of_le (min_le_left _ _) ⟨1, by push_cast; ring⟩) ?_
  rw [abs_of_pos hk, two_pow_p_mul]
  refine zpow_lt_zpow_right₀ (by norm_num) ?_
  unfold Format.qmax
  omega

/-! ## The unit in the last place -/

/-- The binade of a nonzero real below `2 ^ (emax + 1)`. Both `maxFinite` and
`threshold` lie below this power. -/
public theorem log_le_emax (F : Format) {x : Real} (h0 : Ne x 0)
    (h : |x| < (2 : Real) ^ (F.emax + 1)) : Int.log 2 |x| <= F.emax := by
  have := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) (abs_pos.2 h0)).1 (by exact_mod_cast h)
  omega

/-- Below `2 ^ (emax + 1)` the quantum exponent is one of the format. -/
private theorem quantumExp_bounds (F : Format) {x : Real}
    (h : |x| < (2 : Real) ^ (F.emax + 1)) :
    F.qmin <= F.quantumExp x /\ F.quantumExp x <= F.qmax := by
  by_cases h0 : x = 0
  . rw [h0, quantumExp_zero]
    exact ⟨le_rfl, qmin_le_qmax F⟩
  . have hl := log_le_emax F h0 h
    have he := F.emin_nonpos.trans (emax_nonneg F)
    rw [quantumExp_of_ne_zero F h0]
    unfold Format.qmin Format.qmax
    omega

/-- A real is below `2 ^ p` units in its last place, zero and the subnormal range
included. -/
private theorem abs_lt_two_pow_mul_ulp (F : Format) (x : Real) :
    |x| < (2 : Real) ^ F.p * F.ulp x := by
  by_cases h0 : x = 0
  . rw [h0, abs_zero]
    exact mul_pos (by positivity) (ulp_pos F 0)
  . rw [Format.ulp, two_pow_p_mul, quantumExp_of_ne_zero F h0]
    exact (abs_lt_two_zpow_log_succ x).trans_le (two_zpow_le_two_zpow (by omega))

/-- A representable value is a multiple of the unit in the last place of every
real that is no larger in magnitude. At `a = 0` this unit is `2 ^ qmin`. -/
public theorem multiple_ulp (F : Format) {a v : Real} (hv : F.repr v) (h : |a| <= |v|) :
    exists n : Int, v = (n : Real) * F.ulp a := by
  unfold Format.ulp
  have hlow : F.quantumExp a = F.qmin ->
      exists n : Int, v = (n : Real) * (2 : Real) ^ F.quantumExp a := by
    intro hq
    obtain ⟨m, e, _, he, _, hm⟩ := (mem_repr_iff F).1 hv
    rw [hq]
    exact multiple_of_le he ⟨m, hm⟩
  by_cases h0 : a = 0
  . exact hlow (by rw [h0, quantumExp_zero])
  by_cases hl : F.emin <= Int.log 2 |a|
  . rw [quantumExp_of_ne_zero F h0, max_eq_left hl]
    exact repr_multiple F hv ((two_zpow_log_le h0).trans h)
  . exact hlow (by rw [quantumExp_of_ne_zero F h0, max_eq_right (by omega)]; rfl)

/-- A multiple of the unit in the last place of a representable value is
representable when it is no larger in magnitude than that value. -/
public theorem mem_of_multiple_ulp (F : Format) {a z : Real} (ha : F.repr a)
    (hz : exists n : Int, z = (n : Real) * F.ulp a) (h : |z| <= |a|) : F.repr z := by
  have ha' : |a| <= F.maxFinite := abs_le.2 ⟨neg_maxFinite_le F ha, le_maxFinite F ha⟩
  have hq := quantumExp_bounds F (ha'.trans_lt (maxFinite_lt F))
  exact mem_of_multiple F hq.1 hq.2 hz (h.trans_lt (abs_lt_two_pow_mul_ulp F a))

/-! ## Rounding to nearest -/

/-- Rounding to nearest is a best approximation on the whole real line, where it
saturates at `maxFinite`. -/
public theorem nearest_best_all (F : Format) {z f : Real} (hf : F.repr f) :
    |z - F.nearest z| <= |z - f| := by
  have h1 := neg_maxFinite_le F hf
  have h2 := le_maxFinite F hf
  by_cases hlo : z < -F.maxFinite
  . have hn : F.nearest z = -F.maxFinite := by rw [Format.nearest, ite_eq_left hlo]
    rw [hn, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  by_cases hhi : F.maxFinite < z
  . have hn : F.nearest z = F.maxFinite := by
      rw [Format.nearest, ite_eq_right hlo, ite_eq_left hhi]
    rw [hn, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  exact nearest_best F (not_lt.1 hlo) (not_lt.1 hhi) hf

/-- A representable lower bound of a real bounds its rounding. -/
public theorem le_nearest (F : Format) {f z : Real} (hf : F.repr f) (h : f <= z) :
    f <= F.nearest z := by
  simpa only [nearest_self F hf] using nearest_mono F h

/-- A representable upper bound of a real bounds its rounding. -/
public theorem nearest_le (F : Format) {f z : Real} (hf : F.repr f) (h : z <= f) :
    F.nearest z <= f := by
  simpa only [nearest_self F hf] using nearest_mono F h

/-- Rounding to nearest keeps a magnitude above that of a representable value. -/
public theorem abs_le_abs_nearest (F : Format) {f z : Real} (hf : F.repr f)
    (h : |f| <= |z|) : |f| <= |F.nearest z| := by
  have hm : F.repr |f| := by
    rcases abs_choice f with hc | hc <;> rw [hc]
    . exact hf
    . exact neg_mem F hf
  rcases le_total 0 z with hz | hz
  . rw [abs_of_nonneg hz] at h
    exact (le_nearest F hm h).trans (le_abs_self _)
  . rw [abs_of_nonpos hz] at h
    have hn := le_nearest F hm h
    rw [nearest_neg] at hn
    exact hn.trans (neg_le_abs _)

/-- The bound between `maxFinite` and the threshold: the rounding saturates, and the
corner is half a unit of the top binade wide. -/
private theorem half_ulp_saturated (F : Format) {x : Real} (hm : F.maxFinite < x)
    (h : x < F.threshold) : |x - F.nearest x| <= F.ulp x / 2 := by
  have hx := (maxFinite_pos F).trans hm
  have hn : F.nearest x = F.maxFinite := by
    rw [Format.nearest, ite_eq_right (by linarith [maxFinite_pos F]), ite_eq_left hm]
  have hmem := two_zpow_mem F ((qmin_nonpos F).trans (emax_nonneg F)) le_rfl
  have hl : Int.log 2 |x| = F.emax := by
    rw [abs_of_pos hx]
    exact log_eq_of_bounds ((le_maxFinite F hmem).trans hm.le) (h.trans (threshold_lt F))
  have hu : F.ulp x = (2 : Real) ^ F.qmax := by
    rw [Format.ulp, quantumExp_of_ne_zero F hx.ne', hl,
      max_eq_left (F.emin_nonpos.trans (emax_nonneg F))]
    rfl
  have hg : (2 : Real) ^ F.qmax = (2 : Real) ^ (F.emax - F.p) * 2 := by
    rw [show F.qmax = (F.emax - F.p) + 1 by unfold Format.qmax; omega, two_zpow_add, zpow_one]
  unfold Format.threshold at h
  rw [hn, abs_of_pos (by linarith), hu, hg]
  linarith

/-- The point of the quantum grid above a real of the finite range that is not on the
grid is representable, a carry into the next binade included. -/
private theorem grid_succ_mem (F : Format) {x : Real} (hx : x <= F.maxFinite)
    (hq : F.qmin <= F.quantumExp x /\ F.quantumExp x <= F.qmax) {n : Int} (h0 : 0 <= n)
    (hn : n < (2 : Int) ^ F.p) (hlt : (n : Real) * F.ulp x < x) :
    F.repr (((n : Real) + 1) * F.ulp x) := by
  have hup := ulp_pos F x
  by_cases hc : n + 1 < (2 : Int) ^ F.p
  . have h1 : (0 : Real) <= n := by exact_mod_cast h0
    have h2 : (n : Real) + 1 < (2 : Real) ^ F.p := by exact_mod_cast hc
    refine mem_of_multiple F hq.1 hq.2 ⟨n + 1, by push_cast; rfl⟩ ?_
    rw [abs_of_pos (mul_pos (by linarith) hup)]
    exact mul_lt_mul_of_pos_right h2 hup
  . have hp : (n : Real) + 1 = (2 : Real) ^ F.p := by
      have : n + 1 = (2 : Int) ^ F.p := by omega
      exact_mod_cast this
    have hne : Ne (F.quantumExp x) F.qmax := by
      intro he
      rw [Format.ulp, he, eq_sub_of_add_eq hp] at hlt
      exact absurd hx (not_le.2 hlt)
    rw [hp, Format.ulp, two_pow_p_mul]
    refine two_zpow_mem F (by omega) ?_
    unfold Format.qmax at hq hne
    omega

private theorem half_ulp_nonneg (F : Format) {x : Real} (h0 : 0 <= x) (h : x < F.threshold) :
    |x - F.nearest x| <= F.ulp x / 2 := by
  by_cases hm : F.maxFinite < x
  . exact half_ulp_saturated F hm h
  have hup := ulp_pos F x
  have hq := quantumExp_bounds F (x := x)
    (by rw [abs_of_nonneg h0]; exact (not_lt.1 hm).trans_lt (maxFinite_lt F))
  have hlt := abs_lt_two_pow_mul_ulp F x
  rw [abs_of_nonneg h0] at hlt
  -- `n` counts the units in the last place below `x`.
  obtain ⟨n, hn⟩ : exists n : Int, n = Int.floor (x / F.ulp x) := ⟨_, rfl⟩
  have hd : (n : Real) * F.ulp x <= x := by
    rw [hn]
    exact (le_div_iff₀ hup).1 (Int.floor_le _)
  have hu : x < ((n : Real) + 1) * F.ulp x := by
    rw [hn]
    exact (div_lt_iff₀ hup).1 (Int.lt_floor_add_one _)
  have hn0 : 0 <= n := by
    rw [hn]
    exact Int.floor_nonneg.2 (div_nonneg h0 hup.le)
  have hn1 : n < (2 : Int) ^ F.p := by
    have : (n : Real) < (2 : Real) ^ F.p := lt_of_mul_lt_mul_right (hd.trans_lt hlt) hup.le
    exact_mod_cast this
  have hdm : F.repr ((n : Real) * F.ulp x) := by
    refine mem_of_multiple F hq.1 hq.2 ⟨n, rfl⟩ ?_
    rw [abs_of_nonneg (mul_nonneg (by exact_mod_cast hn0) hup.le)]
    exact hd.trans_lt hlt
  rcases hd.eq_or_lt with hx | hx
  . rw [nearest_self F (by rw [<- hx]; exact hdm), sub_self, abs_zero]
    linarith
  -- The rounding is as close as either neighbour, so twice the error is at most one unit.
  have h1 := nearest_best_all F (z := x) hdm
  have h2 := nearest_best_all F (z := x) (grid_succ_mem F (not_lt.1 hm) hq hn0 hn1 hx)
  rw [abs_of_nonneg (by linarith : 0 <= x - (n : Real) * F.ulp x)] at h1
  rw [abs_of_nonpos (by linarith : x - ((n : Real) + 1) * F.ulp x <= 0)] at h2
  linarith

/-- Below the overflow threshold, rounding to nearest moves a real by at most half
its unit in the last place. -/
public theorem half_ulp (F : Format) {x : Real} (h : |x| < F.threshold) :
    |x - F.nearest x| <= F.ulp x / 2 := by
  rcases le_total 0 x with h0 | h0
  . exact half_ulp_nonneg F h0 (by rwa [abs_of_nonneg h0] at h)
  . have hh := half_ulp_nonneg F (x := -x) (by linarith) (by rwa [abs_of_nonpos h0] at h)
    rwa [nearest_neg, ulp_neg, <- neg_sub_neg, neg_neg, neg_neg, abs_sub_comm] at hh

end Kalyx.Proofs.Binary64.HalfUlpBounds
