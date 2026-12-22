module

public import Kalyx.Statements.Enclosures.Series
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Util.CountHeartbeats

/-!
# Enclosures specification: proofs for series remainders, evaluator bounds, summation, and elementary series kernels

Proves `SeriesRemainderAndTaylorBounds`, `EvaluatorErrorBounds`,
`SummationLoopAndProgress`, and `ElementarySeriesContracts` of
`Kalyx.Statements.Enclosures.Series`.
-/

namespace Kalyx.Proofs.Enclosures.Series

open Kalyx.Spec.Enclosures
open Kalyx.Statements.Enclosures

/-! ## Pure-ASCII algebra helpers -/

private theorem div_le_iff_pos {a b c : Real} (hb : 0 < b) : a / b <= c <-> a <= c * b := by
  constructor
  . intro h
    have h1 := mul_le_mul_of_nonneg_right h hb.le
    have h2 : a / b * b = a := by field_simp
    linarith
  . intro h
    have h1 := div_le_div_of_nonneg_right h hb.le
    have h2 : c * b / b = c := by field_simp
    linarith

private theorem le_div_iff_pos {a b c : Real} (hc : 0 < c) : a <= b / c <-> a * c <= b := by
  constructor
  . intro h
    have h1 := mul_le_mul_of_nonneg_right h hc.le
    have h2 : b / c * c = b := by field_simp
    linarith
  . intro h
    have h1 := div_le_div_of_nonneg_right h hc.le
    have h2 : a * c / c = a := by field_simp
    linarith

private theorem div_lt_iff_pos {a b c : Real} (hb : 0 < b) : a / b < c <-> a < c * b := by
  constructor
  . intro h
    have h1 := mul_lt_mul_of_pos_right h hb
    have h2 : a / b * b = a := by field_simp
    linarith
  . intro h
    have h1 := div_lt_div_of_pos_right h hb
    have h2 : c * b / b = c := by field_simp
    linarith

private theorem pow_le_pow_nonneg {a b : Real} (ha : 0 <= a) (hab : a <= b) (n : Nat) :
    a ^ n <= b ^ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mul_le_mul ih hab ha (pow_nonneg (ha.trans hab) n)

private theorem geom_sum2_mul_local (t x : Real) (k : Nat) :
    (Finset.range (k + 1)).sum (fun i => t ^ i * x ^ (k - i)) * (t - x) =
      t ^ (k + 1) - x ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have hshift : (Finset.range (k + 1)).sum (fun i => t ^ i * x ^ (k + 1 - i)) =
        x * (Finset.range (k + 1)).sum (fun i => t ^ i * x ^ (k - i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hle : i <= k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have heq : k + 1 - i = (k - i) + 1 := by omega
      rw [heq, pow_succ]
      ring
    rw [hshift, add_mul, mul_assoc, ih]
    ring

/-! ## Elementary real calculus helpers (local MVT, powers, log, arctan) -/

private theorem hasDerivAt_const_mul_local (c : Real) {f : Real -> Real} {f' x : Real}
    (hf : HasDerivAt f f' x) : HasDerivAt (fun t => c * f t) (c * f') x := by
  rw [hasDerivAt_iff_tendsto] at hf
  rw [hasDerivAt_iff_tendsto]
  have h1 : Filter.Tendsto
      (fun t => |c| * (Inv.inv (norm (t - x)) * norm (f t - f x - HSMul.hSMul (t - x) f')))
      (nhds x) (nhds 0) := by
    simpa [mul_zero] using hf.const_mul |c|
  refine h1.congr (fun t => ?_)
  simp only [Real.norm_eq_abs, smul_eq_mul]
  have heq : c * f t - c * f x - (t - x) * (c * f') = c * (f t - f x - (t - x) * f') := by ring
  rw [heq, abs_mul]
  ring

private theorem mvt_nonneg {f f' : Real -> Real} {a b : Real} (hab : a <= b)
    (hfc : ContinuousOn f (Set.Icc a b))
    (hfd : forall x, a < x -> x < b -> HasDerivAt f (f' x) x)
    (hf' : forall x, a < x -> x < b -> 0 <= f' x) : f a <= f b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  . exact le_rfl
  . by_contra hba
    have hltf : f b < f a := not_le.mp hba
    let slope : Real := (f b - f a) / (b - a)
    have hslope : slope < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hltf) (sub_pos.mpr hlt)
    let g : Real -> Real := fun t => f t - slope * (t - a)
    have hgc : ContinuousOn g (Set.Icc a b) :=
      hfc.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have hgab : g a = g b := by
      dsimp only [g, slope]
      have hne : Ne (b - a) 0 := sub_ne_zero.mpr (ne_of_gt hlt)
      field_simp
      ring
    cases exists_hasDerivAt_eq_zero hlt hgc hgab (fun x hx => by
      have hlin : HasDerivAt (fun t : Real => slope * (t - a)) slope x := by
        have hsub : HasDerivAt (fun t : Real => t - a) (1 - 0) x :=
          (hasDerivAt_id' x).sub (hasDerivAt_const x a)
        simpa using hasDerivAt_const_mul_local slope hsub
      exact (hfd x hx.1 hx.2).sub hlin) with
    | intro c hc =>
      have hfc0 : f' c = slope := sub_eq_zero.mp hc.2
      have hge0 : 0 <= f' c := hf' c hc.1.1 hc.1.2
      linarith

private theorem hasDerivAt_pow_local (n : Nat) (x : Real) :
    HasDerivAt (fun t : Real => t ^ n) ((n : Real) * x ^ (n - 1)) x := by
  cases n with
  | zero =>
    simpa using hasDerivAt_const x (1 : Real)
  | succ k =>
    simp only [Nat.add_sub_cancel]
    rw [hasDerivAt_iff_tendsto]
    let q : Real -> Real := fun t =>
      |(Finset.range (k + 1)).sum (fun i => t ^ i * x ^ (k - i)) - ((k + 1 : Nat) : Real) * x ^ k|
    have hq_cont : Continuous q := by
      have hs : Continuous (fun t : Real =>
          (Finset.range (k + 1)).sum (fun i => t ^ i * x ^ (k - i))) :=
        continuous_finsetSum _ (fun i _ => (continuous_pow i).mul continuous_const)
      exact (hs.sub continuous_const).abs
    have hqx : q x = 0 := by
      dsimp only [q]
      have hsum : (Finset.range (k + 1)).sum (fun i => x ^ i * x ^ (k - i)) =
          ((k + 1 : Nat) : Real) * x ^ k := by
        have hsum1 : (Finset.range (k + 1)).sum (fun i => x ^ i * x ^ (k - i)) =
            (Finset.range (k + 1)).sum (fun _ => x ^ k) := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          rw [<- pow_add]
          have hle : i <= k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [Nat.add_sub_of_le hle]
        rw [hsum1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hsum, sub_self, abs_zero]
    have hq0 : Filter.Tendsto q (nhds x) (nhds 0) := by
      rw [<- hqx]
      exact hq_cont.continuousAt.tendsto
    refine squeeze_zero (fun t => by positivity) (fun t => ?_) hq0
    simp only [Real.norm_eq_abs, smul_eq_mul]
    by_cases htx : t = x
    . subst htx; simp [q]
    . have hne : Ne |t - x| 0 := abs_ne_zero.mpr (sub_ne_zero.mpr htx)
      have hgeom := geom_sum2_mul_local t x k
      have hfac : t ^ (k + 1) - x ^ (k + 1) - (t - x) * (((k + 1 : Nat) : Real) * x ^ k) =
          (t - x) * ((Finset.range (k + 1)).sum (fun i => t ^ i * x ^ (k - i)) -
            ((k + 1 : Nat) : Real) * x ^ k) := by
        rw [<- hgeom]; ring
      rw [hfac, abs_mul, <- div_eq_inv_mul]
      have hdiv : |t - x| * q t / |t - x| = q t := by field_simp
      rw [hdiv]

private theorem hasDerivAt_log_local {x : Real} (hx : 0 < x) :
    HasDerivAt Real.log (1 / x) x := by
  rw [hasDerivAt_iff_tendsto]
  let u : Real -> Real := fun y => Real.log y - Real.log x
  have hu0 : Filter.Tendsto u (nhds x) (nhds 0) := by
    have hc := (Real.continuousAt_log hx.ne').tendsto.sub (tendsto_const_nhds (x := Real.log x))
    simpa [u] using hc
  have hbound : Filter.Tendsto (fun y => (6 / x) * |u y|) (nhds x) (nhds 0) := by
    simpa [mul_zero] using (hu0.abs).const_mul (6 / x)
  have hev_pos : Filter.Eventually (fun y => 0 < y) (nhds x) :=
    (isOpen_Ioi.mem_nhds hx)
  have hev_u : Filter.Eventually (fun y => |u y| <= 1 / 2) (nhds x) := by
    have hmem := isOpen_Ioo.mem_nhds
      (And.intro (by norm_num : -(1 / 2 : Real) < 0) (by norm_num : (0 : Real) < 1 / 2))
    filter_upwards [hu0.eventually hmem] with y hy
    exact (abs_le.mpr (And.intro hy.1.le hy.2.le))
  refine squeeze_zero' (Filter.Eventually.of_forall (fun y => by positivity)) ?_ hbound
  filter_upwards [hev_pos, hev_u] with y hy huy
  simp only [Real.norm_eq_abs, smul_eq_mul]
  by_cases hyx : y = x
  . subst hyx
    have : 0 <= (6 / y) * |u y| := by positivity
    simpa [sub_self] using this
  . have h1 : |u y| <= 1 := huy.trans (by norm_num)
    have hexp := Real.exp_bound h1 (n := 2) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
    have hy_eq : y - x = x * (Real.exp (u y) - 1) := by
      dsimp only [u]
      rw [Real.exp_sub, Real.exp_log hy, Real.exp_log hx]
      field_simp
    have hdiff : Real.log y - Real.log x - (y - x) * (1 / x) =
        -(Real.exp (u y) - (1 + u y)) := by
      rw [hy_eq]
      dsimp only [u]
      field_simp
      ring
    have habs_diff : |Real.log y - Real.log x - (y - x) * (1 / x)| <= |u y| ^ 2 * (3 / 2) := by
      rw [hdiff, abs_neg]
      have hexp' : |Real.exp (u y) - (1 + u y)| <= |u y| ^ 2 * (3 / 4) := by
        simpa [add_comm] using hexp
      have hsq : 0 <= |u y| ^ 2 := by positivity
      linarith
    have htri : |u y| - |Real.exp (u y) - (1 + u y)| <= |Real.exp (u y) - 1| := by
      have h := abs_sub_abs_le_abs_sub (u y) (-(Real.exp (u y) - (1 + u y)))
      have heq : u y - -(Real.exp (u y) - (1 + u y)) = Real.exp (u y) - 1 := by ring
      rw [heq, abs_neg] at h
      exact h
    have hlow : (1 / 4) * |u y| <= |Real.exp (u y) - 1| := by
      have hexp' : |Real.exp (u y) - (1 + u y)| <= |u y| ^ 2 * (3 / 2) := by
        rw [<- abs_neg, <- hdiff]; exact habs_diff
      have hsq : |u y| ^ 2 * (3 / 2) <= (3 / 4) * |u y| := by nlinarith [abs_nonneg (u y)]
      linarith
    have hyx_low : (x / 4) * |u y| <= |y - x| := by
      rw [hy_eq, abs_mul, abs_of_pos hx]
      nlinarith
    have hyx_pos : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hyx)
    rw [<- div_eq_inv_mul, div_le_iff_pos hyx_pos]
    have hmul : |u y| ^ 2 * (3 / 2) <= (6 / x) * |u y| * |y - x| := by
      have hstep : (6 / x) * |u y| * ((x / 4) * |u y|) = |u y| ^ 2 * (3 / 2) := by
        field_simp
        ring
      have hnonneg : 0 <= (6 / x) * |u y| := by positivity
      calc |u y| ^ 2 * (3 / 2)
          = (6 / x) * |u y| * ((x / 4) * |u y|) := hstep.symm
        _ <= (6 / x) * |u y| * |y - x| := mul_le_mul_of_nonneg_left hyx_low hnonneg
    exact habs_diff.trans hmul

private theorem hasDerivAt_arctan_local (x : Real) :
    HasDerivAt Real.arctan (1 / (1 + x ^ 2)) x := by
  rw [hasDerivAt_iff_tendsto]
  let a : Real := Real.arctan x
  let u : Real -> Real := fun y => Real.arctan y - a
  have hca : 0 < Real.cos a := Real.cos_arctan_pos x
  have hu0 : Filter.Tendsto u (nhds x) (nhds 0) := by
    have hc := (Real.continuousAt_arctan (x := x)).tendsto.sub (tendsto_const_nhds (x := a))
    simpa [u, a] using hc
  have hcos_tend : Filter.Tendsto (fun y => Real.cos (Real.arctan y)) (nhds x) (nhds (Real.cos a)) :=
    (Real.continuous_cos.comp Real.continuous_arctan).continuousAt.tendsto
  have hbound : Filter.Tendsto
      (fun y => 2 * |u y| ^ 2 + |Real.cos (Real.arctan y) - Real.cos a| / Real.cos (Real.arctan y))
      (nhds x) (nhds 0) := by
    have h1 : Filter.Tendsto (fun y => 2 * |u y| ^ 2) (nhds x) (nhds 0) := by
      have := ((hu0.abs).pow 2).const_mul 2
      simpa using this
    have h2 : Filter.Tendsto
        (fun y => |Real.cos (Real.arctan y) - Real.cos a| / Real.cos (Real.arctan y))
        (nhds x) (nhds 0) := by
      have hnum : Filter.Tendsto (fun y => |Real.cos (Real.arctan y) - Real.cos a|)
          (nhds x) (nhds 0) := by
        simpa using (hcos_tend.sub (tendsto_const_nhds (x := Real.cos a))).abs
      have hdiv : Filter.Tendsto
          (fun y => |Real.cos (Real.arctan y) - Real.cos a| / Real.cos (Real.arctan y))
          (nhds x) (nhds (0 / Real.cos a)) := hnum.div hcos_tend hca.ne'
      rwa [zero_div] at hdiv
    simpa using h1.add h2
  have hev_u : Filter.Eventually (fun y => |u y| <= 1 / 2) (nhds x) := by
    have hmem := isOpen_Ioo.mem_nhds
      (And.intro (by norm_num : -(1 / 2 : Real) < 0) (by norm_num : (0 : Real) < 1 / 2))
    filter_upwards [hu0.eventually hmem] with y hy
    exact abs_le.mpr (And.intro hy.1.le hy.2.le)
  refine squeeze_zero' (Filter.Eventually.of_forall (fun y => by positivity)) ?_ hbound
  filter_upwards [hev_u] with y huy
  simp only [Real.norm_eq_abs, smul_eq_mul]
  have hcb : 0 < Real.cos (Real.arctan y) := Real.cos_arctan_pos y
  by_cases hyx : y = x
  . subst hyx
    have : 0 <= 2 * |u y| ^ 2 + |Real.cos (Real.arctan y) - Real.cos a| / Real.cos (Real.arctan y) := by
      positivity
    simpa [sub_self] using this
  . have h1 : |u y| <= 1 := huy.trans (by norm_num)
    have hsb := Real.sin_bound h1
    have hsin_diff : |Real.sin (u y) - u y| <= |u y| ^ 3 := by
      have htri : |Real.sin (u y) - u y| <=
          |Real.sin (u y) - (u y - u y ^ 3 / 6)| + |u y ^ 3 / 6| := by
        have := abs_add_le (Real.sin (u y) - (u y - u y ^ 3 / 6)) (-(u y ^ 3 / 6))
        rw [abs_neg] at this
        have heq : Real.sin (u y) - (u y - u y ^ 3 / 6) + -(u y ^ 3 / 6) =
            Real.sin (u y) - u y := by ring
        rwa [heq] at this
      have habs3 : |u y ^ 3 / 6| = |u y| ^ 3 / 6 := by
        rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : Real) < 6)]
      have h3 : 0 <= |u y| ^ 3 := by positivity
      have hpow5 : |u y| ^ 5 <= |u y| ^ 3 := by
        have h2 : |u y| ^ 2 <= 1 := by nlinarith [abs_nonneg (u y)]
        have hsplit : |u y| ^ 5 = |u y| ^ 3 * |u y| ^ 2 := by ring
        nlinarith
      linarith
    have hsin_low : (1 / 2) * |u y| <= |Real.sin (u y)| := by
      have htri := abs_sub_abs_le_abs_sub (u y) (-(Real.sin (u y) - u y))
      have heq : u y - -(Real.sin (u y) - u y) = Real.sin (u y) := by ring
      rw [heq, abs_neg] at htri
      have hcube : |u y| ^ 3 <= (1 / 2) * |u y| := by
        have : |u y| ^ 2 <= 1 / 4 := by nlinarith [abs_nonneg (u y)]
        nlinarith [abs_nonneg (u y)]
      linarith
    have htan_sub : y - x = Real.sin (u y) / (Real.cos (Real.arctan y) * Real.cos a) := by
      have hy_t : y = Real.sin (Real.arctan y) / Real.cos (Real.arctan y) := by
        rw [<- Real.tan_eq_sin_div_cos, Real.tan_arctan]
      have hx_t : x = Real.sin a / Real.cos a := by
        rw [<- Real.tan_eq_sin_div_cos, Real.tan_arctan]
      dsimp only [u]
      rw [Real.sin_sub]
      conv_lhs => rw [hy_t, hx_t]
      have hca_ne : Ne (Real.cos a) 0 := hca.ne'
      have hcb_ne : Ne (Real.cos (Real.arctan y)) 0 := hcb.ne'
      field_simp
    have hprod_le1 : Real.cos (Real.arctan y) * Real.cos a <= 1 := by
      have hca1 : Real.cos a <= 1 := Real.cos_le_one a
      have hcb1 : Real.cos (Real.arctan y) <= 1 := Real.cos_le_one _
      nlinarith
    have hsin_le_yx : |Real.sin (u y)| <= |y - x| := by
      rw [htan_sub, abs_div, abs_of_pos (mul_pos hcb hca)]
      rw [le_div_iff_pos (mul_pos hcb hca)]
      nlinarith [abs_nonneg (Real.sin (u y))]
    have hu_le_2yx : |u y| <= 2 * |y - x| := by linarith
    have hcsq : 1 / (1 + x ^ 2) = Real.cos a ^ 2 := (Real.cos_sq_arctan x).symm
    have hrem_eq : Real.arctan y - Real.arctan x - (y - x) * (1 / (1 + x ^ 2)) =
        (u y - Real.sin (u y)) +
        ((Real.cos (Real.arctan y) - Real.cos a) / Real.cos (Real.arctan y)) * Real.sin (u y) := by
      rw [hcsq, htan_sub]
      dsimp only [u, a]
      have hca_ne : Ne (Real.cos a) 0 := hca.ne'
      have hcb_ne : Ne (Real.cos (Real.arctan y)) 0 := hcb.ne'
      field_simp
      ring
    have habs_rem : |Real.arctan y - Real.arctan x - (y - x) * (1 / (1 + x ^ 2))| <=
        |u y| ^ 3 + (|Real.cos (Real.arctan y) - Real.cos a| / Real.cos (Real.arctan y)) * |y - x| := by
      rw [hrem_eq]
      have h1 := abs_add_le (u y - Real.sin (u y))
        (((Real.cos (Real.arctan y) - Real.cos a) / Real.cos (Real.arctan y)) * Real.sin (u y))
      rw [abs_sub_comm (u y), abs_mul, abs_div, abs_of_pos hcb] at h1
      have h2 : (|Real.cos (Real.arctan y) - Real.cos a| / Real.cos (Real.arctan y)) *
          |Real.sin (u y)| <=
          (|Real.cos (Real.arctan y) - Real.cos a| / Real.cos (Real.arctan y)) * |y - x| :=
        mul_le_mul_of_nonneg_left hsin_le_yx (by positivity)
      linarith
    have hyx_pos : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hyx)
    rw [<- div_eq_inv_mul, div_le_iff_pos hyx_pos]
    have hu3 : |u y| ^ 3 <= 2 * |u y| ^ 2 * |y - x| := by
      have hsq : 0 <= |u y| ^ 2 := by positivity
      have hstep : |u y| ^ 3 = |u y| ^ 2 * |u y| := by ring
      rw [hstep]
      nlinarith
    linarith

/-! ## Series remainder and Taylor bound helpers -/

private theorem enclosure_of_bound (S T y : Real) (h : |y - S| <= T) :
    S - T <= y /\ y <= S + T := by
  have h' := abs_sub_le_iff.mp h
  exact And.intro (by linarith) (by linarith)

private theorem exp_taylor_remainder (x : Real) (hx0 : 0 <= x) (hx1 : x <= 1) (n : Nat)
    (hn : 0 < n) :
    0 <= Real.exp x - (Finset.range n).sum (fun m => x ^ m / (Nat.factorial m : Real)) /\
    Real.exp x - (Finset.range n).sum (fun m => x ^ m / (Nat.factorial m : Real)) <=
      2 * (x ^ n / (Nat.factorial n : Real)) := by
  refine And.intro (sub_nonneg.mpr (Real.sum_le_exp_of_nonneg hx0 n)) ?_
  have h := (abs_sub_le_iff.mp
    (Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) hn)).1
  rw [abs_of_nonneg hx0] at h
  refine h.trans ?_
  have hf : (0 : Real) < (Nat.factorial n : Real) := by exact_mod_cast Nat.factorial_pos n
  have hn' : (1 : Real) <= (n : Real) := by exact_mod_cast hn
  have hxn : 0 <= x ^ n := pow_nonneg hx0 n
  rw [Nat.cast_succ, mul_div_assoc', div_le_iff_pos (by positivity)]
  have hle : x ^ n * ((n : Real) + 1) <= 2 * x ^ n * (n : Real) := by nlinarith
  calc x ^ n * ((n : Real) + 1) <= 2 * x ^ n * (n : Real) := hle
    _ = 2 * (x ^ n / (Nat.factorial n : Real)) * ((Nat.factorial n : Real) * (n : Real)) := by
        field_simp

private theorem hasDerivAt_log_sub_poly (n : Nat) {t : Real} (ht : t < 1) :
    HasDerivAt
      (fun u : Real => Real.log (1 - u) +
        (Finset.range n).sum (fun i => u ^ (i + 1) / ((i + 1 : Nat) : Real)))
      (-(t ^ n / (1 - t))) t := by
  have hlog : HasDerivAt (fun u : Real => Real.log (1 - u)) (-(1 / (1 - t))) t := by
    have h1 : HasDerivAt (fun u : Real => 1 - u) (-1) t := by
      simpa using (hasDerivAt_const t (1 : Real)).fun_sub (hasDerivAt_id' t)
    have h2 := (hasDerivAt_log_local (sub_pos.mpr ht)).comp t h1
    simpa [Function.comp_def, mul_neg_one] using h2
  have hsum : HasDerivAt
      (fun u : Real => (Finset.range n).sum (fun i => u ^ (i + 1) / ((i + 1 : Nat) : Real)))
      ((Finset.range n).sum (fun i => t ^ i)) t := by
    refine HasDerivAt.fun_sum (fun i _ => ?_)
    have hpow := hasDerivAt_pow_local (i + 1) t
    have hcm := hasDerivAt_const_mul_local (1 / ((i + 1 : Nat) : Real)) hpow
    have hne : Ne ((i + 1 : Nat) : Real) 0 := by positivity
    have hfun : (fun u : Real => 1 / ((i + 1 : Nat) : Real) * u ^ (i + 1)) =
        (fun u : Real => u ^ (i + 1) / ((i + 1 : Nat) : Real)) := by
      ext u; ring
    have hval : 1 / ((i + 1 : Nat) : Real) * (((i + 1 : Nat) : Real) * t ^ (i + 1 - 1)) = t ^ i := by
      simp only [Nat.add_sub_cancel]
      field_simp
    rwa [hfun, hval] at hcm
  have hadd := hlog.add hsum
  have hgeom : (Finset.range n).sum (fun i => t ^ i) = (1 - t ^ n) / (1 - t) := by
    have hne : Ne (t - 1) 0 := sub_ne_zero.mpr (ne_of_lt ht)
    have hg := geom_sum_mul t n
    have h1 : (Finset.range n).sum (fun i => t ^ i) * (1 - t) = 1 - t ^ n := by linarith
    have hne' : Ne (1 - t) 0 := sub_ne_zero.mpr (ne_of_gt ht)
    exact (eq_div_iff hne').mpr h1
  have hval : -(1 / (1 - t)) + (Finset.range n).sum (fun i => t ^ i) = -(t ^ n / (1 - t)) := by
    rw [hgeom]
    have hne' : Ne (1 - t) 0 := sub_ne_zero.mpr (ne_of_gt ht)
    field_simp
    ring
  rwa [hval] at hadd

private theorem log_taylor_encloses (x : Real) (hx : |x| < 1) (n : Nat) :
    -(Finset.range n).sum (fun i => x ^ (i + 1) / ((i + 1 : Nat) : Real)) -
      |x| ^ (n + 1) / (1 - |x|) <= Real.log (1 - x) /\
    Real.log (1 - x) <=
      -(Finset.range n).sum (fun i => x ^ (i + 1) / ((i + 1 : Nat) : Real)) +
      |x| ^ (n + 1) / (1 - |x|) := by
  let R : Real -> Real := fun u =>
    Real.log (1 - u) + (Finset.range n).sum (fun i => u ^ (i + 1) / ((i + 1 : Nat) : Real))
  have hR0 : R 0 = 0 := by
    simp [R]
  have hR_cont : forall a b : Real, b < 1 -> ContinuousOn R (Set.Icc a b) := by
    intro a b hb
    have hlog : ContinuousOn (fun u : Real => Real.log (1 - u)) (Set.Icc a b) := by
      intro u hu
      have hpos : Ne (1 - u) 0 := sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt hu.2 hb))
      exact (Real.continuousAt_log hpos).comp_continuousWithinAt
        (continuousOn_const.sub continuousOn_id u hu)
    have hsum : ContinuousOn
        (fun u : Real => (Finset.range n).sum (fun i => u ^ (i + 1) / ((i + 1 : Nat) : Real)))
        (Set.Icc a b) :=
      (continuous_finsetSum _ (fun i _ => (continuous_pow (i + 1)).div_const _)).continuousOn
    exact hlog.add hsum
  have hgoal : |R x| <= |x| ^ (n + 1) / (1 - |x|) := by
    rcases le_total 0 x with hx0 | hx0
    . have hx1 : x < 1 := by rwa [abs_of_nonneg hx0] at hx
      rw [abs_of_nonneg hx0]
      have hupper : R x <= 0 := by
        have h := mvt_nonneg hx0 (hR_cont 0 x hx1).neg
          (fun t ht0 htx => (hasDerivAt_log_sub_poly n (lt_trans htx hx1)).neg)
          (fun t ht0 htx => by
            have h1 : 0 < 1 - t := sub_pos.mpr (lt_trans htx hx1)
            have : 0 <= t ^ n / (1 - t) := by positivity
            linarith)
        simp only [Pi.neg_apply, hR0, neg_zero] at h
        linarith
      have hlower : -(x ^ (n + 1) / (1 - x)) <= R x := by
        let G : Real -> Real := fun u => R u + u ^ (n + 1) / (1 - x)
        have hGc : ContinuousOn G (Set.Icc 0 x) :=
          (hR_cont 0 x hx1).add (((continuous_pow (n + 1)).div_const _).continuousOn)
        have hGd : forall t, 0 < t -> t < x ->
            HasDerivAt G (-(t ^ n / (1 - t)) + ((n + 1 : Nat) : Real) * t ^ n / (1 - x)) t := by
          intro t _ htx
          have h1 := hasDerivAt_log_sub_poly n (lt_trans htx hx1)
          have h2 := hasDerivAt_const_mul_local (1 / (1 - x)) (hasDerivAt_pow_local (n + 1) t)
          have hfun : (fun u : Real => 1 / (1 - x) * u ^ (n + 1)) =
              (fun u : Real => u ^ (n + 1) / (1 - x)) := by ext u; ring
          have hval : 1 / (1 - x) * (((n + 1 : Nat) : Real) * t ^ (n + 1 - 1)) =
              ((n + 1 : Nat) : Real) * t ^ n / (1 - x) := by
            simp only [Nat.add_sub_cancel]; ring
          rw [hfun, hval] at h2
          exact h1.add h2
        have hle := mvt_nonneg hx0 hGc hGd (fun t ht0 htx => by
          have h1x : 0 < 1 - x := sub_pos.mpr hx1
          have h1t : 1 - x <= 1 - t := by linarith
          have htn : 0 <= t ^ n := by positivity
          have hn1 : (1 : Real) <= ((n + 1 : Nat) : Real) := by
            have : 1 <= n + 1 := Nat.succ_pos n
            exact_mod_cast this
          have hdiv : t ^ n / (1 - t) <= t ^ n / (1 - x) :=
            div_le_div_of_nonneg_left htn h1x h1t
          have hmul : t ^ n / (1 - x) <= ((n + 1 : Nat) : Real) * t ^ n / (1 - x) := by
            have : t ^ n <= ((n + 1 : Nat) : Real) * t ^ n := by nlinarith
            exact div_le_div_of_nonneg_right this h1x.le
          linarith)
        have hG0 : G 0 = 0 := by simp [G, hR0]
        rw [hG0] at hle
        dsimp only [G] at hle
        linarith
      have hpos_rhs : 0 <= x ^ (n + 1) / (1 - x) := div_nonneg (pow_nonneg hx0 _) (sub_pos.mpr hx1).le
      exact abs_le.mpr (And.intro hlower (hupper.trans hpos_rhs))
    . let y : Real := -x
      have hy0 : 0 <= y := neg_nonneg.mpr hx0
      have hy1 : y < 1 := by
        have : |x| = y := abs_of_nonpos hx0
        linarith
      have hxy : |x| = y := abs_of_nonpos hx0
      rw [hxy]
      let g : Real -> Real := fun u => R (-u)
      have hgc : ContinuousOn g (Set.Icc 0 y) := by
        refine (hR_cont (-y) 0 (by norm_num)).comp continuousOn_neg ?_
        intro u hu
        exact And.intro (by linarith [hu.2]) (by linarith [hu.1])
      have hgd : forall t, 0 < t -> t < y ->
          HasDerivAt g ((-t) ^ n / (1 + t)) t := by
        intro t ht0 _
        have h1 : HasDerivAt (fun u : Real => -u) (-1) t := (hasDerivAt_id' t).fun_neg
        have h2 := (hasDerivAt_log_sub_poly n (by linarith : -t < 1)).comp t h1
        have hval : -((-t) ^ n / (1 - -t)) * -1 = (-t) ^ n / (1 + t) := by ring
        simpa [g, R, Function.comp_def, hval] using h2
      have habs_g' : forall t, 0 < t -> t < y ->
          |(-t) ^ n / (1 + t)| <= ((n + 1 : Nat) : Real) * t ^ n / (1 - y) := by
        intro t ht0 _
        have h1y : 0 < 1 - y := sub_pos.mpr hy1
        have h1t : 0 < 1 + t := by linarith
        rw [abs_div, abs_pow, abs_neg, abs_of_pos ht0, abs_of_pos h1t]
        have hle1 : t ^ n / (1 + t) <= t ^ n := by
          rw [div_le_iff_pos h1t]
          nlinarith [pow_nonneg ht0.le n]
        have hle2 : t ^ n <= t ^ n / (1 - y) := by
          rw [le_div_iff_pos h1y]
          nlinarith [pow_nonneg ht0.le n]
        have hn1 : (1 : Real) <= ((n + 1 : Nat) : Real) := by
          have : 1 <= n + 1 := Nat.succ_pos n
          exact_mod_cast this
        have hle3 : t ^ n / (1 - y) <= ((n + 1 : Nat) : Real) * t ^ n / (1 - y) := by
          have : t ^ n <= ((n + 1 : Nat) : Real) * t ^ n := by nlinarith [pow_nonneg ht0.le n]
          exact div_le_div_of_nonneg_right this h1y.le
        linarith
      have hU_deriv : forall t : Real, HasDerivAt (fun u : Real => u ^ (n + 1) / (1 - y))
          (((n + 1 : Nat) : Real) * t ^ n / (1 - y)) t := by
        intro t
        have h2 := hasDerivAt_const_mul_local (1 / (1 - y)) (hasDerivAt_pow_local (n + 1) t)
        have hfun : (fun u : Real => 1 / (1 - y) * u ^ (n + 1)) =
            (fun u : Real => u ^ (n + 1) / (1 - y)) := by ext u; ring
        have hval : 1 / (1 - y) * (((n + 1 : Nat) : Real) * t ^ (n + 1 - 1)) =
            ((n + 1 : Nat) : Real) * t ^ n / (1 - y) := by
          simp only [Nat.add_sub_cancel]; ring
        rwa [hfun, hval] at h2
      have hUp : g y <= y ^ (n + 1) / (1 - y) := by
        have h := mvt_nonneg hy0
          ((((continuous_pow (n + 1)).div_const _).continuousOn).sub hgc)
          (fun t ht0 hty => (hU_deriv t).sub (hgd t ht0 hty))
          (fun t ht0 hty => by
            have hb := (abs_le.mp (habs_g' t ht0 hty)).2
            linarith)
        simp only [Pi.sub_apply, g, neg_zero, hR0, zero_pow (Nat.succ_ne_zero n), zero_div, sub_self] at h
        linarith
      have hLo : -(y ^ (n + 1) / (1 - y)) <= g y := by
        have h := mvt_nonneg hy0
          ((((continuous_pow (n + 1)).div_const _).continuousOn).add hgc)
          (fun t ht0 hty => (hU_deriv t).add (hgd t ht0 hty))
          (fun t ht0 hty => by
            have hb := (abs_le.mp (habs_g' t ht0 hty)).1
            linarith)
        simp only [Pi.add_apply, g, neg_zero, hR0, zero_pow (Nat.succ_ne_zero n), zero_div, add_zero] at h
        linarith
      have hgy : g y = R x := by simp [g, y]
      rw [<- hgy]
      exact abs_le.mpr (And.intro hLo hUp)
  have henc := enclosure_of_bound
    (-(Finset.range n).sum (fun i => x ^ (i + 1) / ((i + 1 : Nat) : Real)))
    (|x| ^ (n + 1) / (1 - |x|)) (Real.log (1 - x))
  refine henc ?_
  have heq : Real.log (1 - x) -
      -(Finset.range n).sum (fun i => x ^ (i + 1) / ((i + 1 : Nat) : Real)) = R x := by
    dsimp only [R]; ring
  rw [heq]
  exact hgoal

private theorem hasDerivAt_log_atanh_rem (n : Nat) {t : Real} (ht0 : -1 < t) (ht1 : t < 1) :
    HasDerivAt
      (fun u : Real => Real.log (1 + u) - Real.log (1 - u) -
        (Finset.range n).sum (fun k => 2 * (u ^ (2 * k + 1) / (2 * (k : Real) + 1))))
      (2 * t ^ (2 * n) / (1 - t ^ 2)) t := by
  have hlog1 : HasDerivAt (fun u : Real => Real.log (1 + u)) (1 / (1 + t)) t := by
    have h1 : HasDerivAt (fun u : Real => 1 + u) 1 t := by
      simpa using (hasDerivAt_const t (1 : Real)).fun_add (hasDerivAt_id' t)
    simpa [Function.comp_def] using (hasDerivAt_log_local (by linarith : 0 < 1 + t)).comp t h1
  have hlog2 : HasDerivAt (fun u : Real => Real.log (1 - u)) (-(1 / (1 - t))) t := by
    have h1 : HasDerivAt (fun u : Real => 1 - u) (-1) t := by
      simpa using (hasDerivAt_const t (1 : Real)).fun_sub (hasDerivAt_id' t)
    simpa [Function.comp_def, mul_neg_one] using (hasDerivAt_log_local (by linarith : 0 < 1 - t)).comp t h1
  have hsum : HasDerivAt
      (fun u : Real =>
        (Finset.range n).sum (fun k => 2 * (u ^ (2 * k + 1) / (2 * (k : Real) + 1))))
      ((Finset.range n).sum (fun k => 2 * (t ^ 2) ^ k)) t := by
    refine HasDerivAt.fun_sum (fun k _ => ?_)
    have hpow := hasDerivAt_pow_local (2 * k + 1) t
    have hcm := hasDerivAt_const_mul_local (2 / (2 * (k : Real) + 1)) hpow
    have hne : Ne (2 * (k : Real) + 1) 0 := by positivity
    have hfun : (fun u : Real => 2 / (2 * (k : Real) + 1) * u ^ (2 * k + 1)) =
        (fun u : Real => 2 * (u ^ (2 * k + 1) / (2 * (k : Real) + 1))) := by ext u; ring
    have hval : 2 / (2 * (k : Real) + 1) *
        (((2 * k + 1 : Nat) : Real) * t ^ (2 * k + 1 - 1)) = 2 * (t ^ 2) ^ k := by
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [<- pow_mul]
      field_simp
    rwa [hfun, hval] at hcm
  have hcomb := (hlog1.sub hlog2).sub hsum
  have hgeom : (Finset.range n).sum (fun k => 2 * (t ^ 2) ^ k) =
      2 * ((1 - (t ^ 2) ^ n) / (1 - t ^ 2)) := by
    rw [<- Finset.mul_sum]
    congr 1
    have h1 : (Finset.range n).sum (fun k => (t ^ 2) ^ k) * (1 - t ^ 2) = 1 - (t ^ 2) ^ n := by
      linarith [geom_sum_mul (t ^ 2) n]
    have hne : Ne (1 - t ^ 2) 0 := by nlinarith
    exact (eq_div_iff hne).mpr h1
  have hval : 1 / (1 + t) - -(1 / (1 - t)) -
      (Finset.range n).sum (fun k => 2 * (t ^ 2) ^ k) = 2 * t ^ (2 * n) / (1 - t ^ 2) := by
    rw [hgeom, <- pow_mul]
    have h1 : Ne (1 + t) 0 := by linarith
    have h2 : Ne (1 - t) 0 := by linarith
    have h3 : Ne (1 - t ^ 2) 0 := by nlinarith
    field_simp
    ring
  rwa [hval] at hcomb

private theorem log_atanh_remainder (z : Real) (hz0 : 0 <= z) (hz1 : z < 1) (n : Nat) :
    0 <= Real.log (1 + z) - Real.log (1 - z) -
      (Finset.range n).sum (fun k => 2 * (z ^ (2 * k + 1) / (2 * (k : Real) + 1))) /\
    Real.log (1 + z) - Real.log (1 - z) -
      (Finset.range n).sum (fun k => 2 * (z ^ (2 * k + 1) / (2 * (k : Real) + 1))) <=
      2 * (z ^ (2 * n + 1) / (2 * (n : Real) + 1)) / (1 - z ^ 2) := by
  let L : Real -> Real := fun u =>
    Real.log (1 + u) - Real.log (1 - u) -
      (Finset.range n).sum (fun k => 2 * (u ^ (2 * k + 1) / (2 * (k : Real) + 1)))
  have hL0 : L 0 = 0 := by simp [L]
  have hLc : ContinuousOn L (Set.Icc 0 z) := by
    have h1 : ContinuousOn (fun u : Real => Real.log (1 + u)) (Set.Icc 0 z) := by
      intro u hu
      exact (Real.continuousAt_log (by linarith [hu.1])).comp_continuousWithinAt
        (continuousOn_const.add continuousOn_id u hu)
    have h2 : ContinuousOn (fun u : Real => Real.log (1 - u)) (Set.Icc 0 z) := by
      intro u hu
      exact (Real.continuousAt_log (by linarith [hu.2])).comp_continuousWithinAt
        (continuousOn_const.sub continuousOn_id u hu)
    have h3 : ContinuousOn
        (fun u : Real => (Finset.range n).sum (fun k => 2 * (u ^ (2 * k + 1) / (2 * (k : Real) + 1))))
        (Set.Icc 0 z) :=
      (continuous_finsetSum _ (fun k _ =>
        continuous_const.mul ((continuous_pow (2 * k + 1)).div_const _))).continuousOn
    exact (h1.sub h2).sub h3
  have hlow : 0 <= L z := by
    have h := mvt_nonneg hz0 hLc
      (fun t ht0 htz => hasDerivAt_log_atanh_rem n (by linarith) (lt_trans htz hz1))
      (fun t ht0 htz => by
        have ht1 : t < 1 := lt_trans htz hz1
        have hden : 0 < 1 - t ^ 2 := by nlinarith
        positivity)
    rwa [hL0] at h
  have hup : L z <= 2 * (z ^ (2 * n + 1) / (2 * (n : Real) + 1)) / (1 - z ^ 2) := by
    let U : Real -> Real := fun u => 2 * (u ^ (2 * n + 1) / (2 * (n : Real) + 1)) / (1 - z ^ 2)
    have hUc : ContinuousOn U (Set.Icc 0 z) :=
      ((continuous_const.mul ((continuous_pow (2 * n + 1)).div_const _)).div_const _).continuousOn
    have hUd : forall t : Real, HasDerivAt U (2 * t ^ (2 * n) / (1 - z ^ 2)) t := by
      intro t
      have hpow := hasDerivAt_pow_local (2 * n + 1) t
      have hcm := hasDerivAt_const_mul_local
        (2 / ((2 * (n : Real) + 1) * (1 - z ^ 2))) hpow
      have hne : Ne (2 * (n : Real) + 1) 0 := by positivity
      have hne2 : Ne (1 - z ^ 2) 0 := by nlinarith
      have hfun : (fun u : Real => 2 / ((2 * (n : Real) + 1) * (1 - z ^ 2)) * u ^ (2 * n + 1)) = U := by
        ext u; dsimp only [U]; field_simp
      have hval : 2 / ((2 * (n : Real) + 1) * (1 - z ^ 2)) *
          (((2 * n + 1 : Nat) : Real) * t ^ (2 * n + 1 - 1)) = 2 * t ^ (2 * n) / (1 - z ^ 2) := by
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        field_simp
      rwa [hfun, hval] at hcm
    have h := mvt_nonneg hz0 (hUc.sub hLc)
      (fun t ht0 htz => (hUd t).sub (hasDerivAt_log_atanh_rem n (by linarith) (lt_trans htz hz1)))
      (fun t ht0 htz => by
        have hdenz : 0 < 1 - z ^ 2 := by nlinarith
        have hle : 1 - z ^ 2 <= 1 - t ^ 2 := by nlinarith
        have hnum : 0 <= 2 * t ^ (2 * n) := by positivity
        have hd := div_le_div_of_nonneg_left hnum hdenz hle
        linarith)
    have hU0 : U 0 = 0 := by simp [U]
    simp only [Pi.sub_apply, hU0, hL0, sub_self] at h
    linarith
  exact And.intro hlow hup

/-- Proves `SeriesRemainderAndTaylorBounds`. -/
public theorem seriesRemainderAndTaylorBounds : SeriesRemainderAndTaylorBounds := by
  refine And.intro enclosure_of_bound (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ (And.intro exp_taylor_remainder
    (And.intro log_taylor_encloses (And.intro log_atanh_remainder ?_))))))))
  . intro s t ht
    refine And.intro (by simp only [Ball.ofRadius]; ring) ?_
    intro y hy
    have henc := enclosure_of_bound (s : Real) (t : Real) y hy
    simp only [Ball.Mem, Ball.ofRadius]
    push_cast
    exact henc
  . intro r t ht
    cases r <;> simp only [Remainder.ball, Remainder.lower] <;> linarith
  . intro t ht rho
    refine And.intro ?_ ?_
    . intro h0 hle
      simp only [Ball.Mem, Remainder.ball, Remainder.lower, Rat.cast_zero]
      exact And.intro h0 hle
    . intro habs
      simp only [Ball.Mem, Remainder.ball, Remainder.lower, Rat.cast_neg]
      exact abs_le.mp habs
  . intro s r t ht S y hS hy
    have hadd : (s.add (r.ball t ht)).Mem y := by
      simp only [Ball.Mem, Ball.add]
      push_cast
      exact And.intro (by linarith [hS.1, hy.1]) (by linarith [hS.2, hy.2])
    exact And.intro hadd hadd
  . intro x hx n hn
    exact enclosure_of_bound _ _ _ (Real.exp_bound hx hn)
  . intro x hx
    have hsb : |Real.sin x - (x - x ^ 3 / 6)| <= |x| ^ 4 * (5 / 96) := by
      have h1 := Real.sin_bound hx
      have hpow : |x| ^ 5 <= |x| ^ 4 := by
        have h4 : 0 <= |x| ^ 4 := by positivity
        have hsplit : |x| ^ 5 = |x| ^ 4 * |x| := by ring
        nlinarith
      have h4 : 0 <= |x| ^ 4 := by positivity
      linarith
    have hs := enclosure_of_bound _ _ _ hsb
    have hc := enclosure_of_bound _ _ _ (Real.cos_bound hx)
    exact And.intro hs.1 (And.intro hs.2 (And.intro hc.1 hc.2))

/-! ## Evaluator error bounds -/

/-- Proves `EvaluatorErrorBounds`. -/
public theorem evaluatorErrorBounds : EvaluatorErrorBounds := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))
  . intro f y r n hf h0 hr0 hr1 hratio
    have ht := (hasSum_nat_add_iff' n).mpr hf
    have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (f n)
    have hle : forall i, f (i + n) <= f n * r ^ i := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        calc f (i + 1 + n) = f (i + n + 1) := by rw [Nat.add_right_comm]
          _ <= r * f (i + n) := hratio _ (Nat.le_add_left n i)
          _ <= r * (f n * r ^ i) := mul_le_mul_of_nonneg_left ih hr0
          _ = f n * r ^ (i + 1) := by ring
    refine And.intro (ht.nonneg (fun i => h0 _)) ?_
    rw [div_eq_mul_inv]
    exact hasSum_le hle ht hg
  . intro f r n hr0 hr1 hratio
    have hle : forall i, |f (i + n)| <= |f n| * r ^ i := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        calc |f (i + 1 + n)| = |f (i + n + 1)| := by rw [Nat.add_right_comm]
          _ <= r * |f (i + n)| := hratio _ (Nat.le_add_left n i)
          _ <= r * (|f n| * r ^ i) := mul_le_mul_of_nonneg_left ih hr0
          _ = |f n| * r ^ (i + 1) := by ring
    have hg : Summable (fun i => |f n| * r ^ i) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left _
    have hts : Summable (fun i => f (i + n)) :=
      Summable.of_norm_bounded hg (fun i => by rw [Real.norm_eq_abs]; exact hle i)
    have hs : Summable f := (summable_nat_add_iff n).mp hts
    refine And.intro hs ?_
    rw [<- hs.sum_add_tsum_nat_add n, add_sub_cancel_left]
    calc |tsum (fun i => f (i + n))|
        <= tsum (fun i => |f (i + n)|) := by
          have h := norm_tsum_le_tsum_norm (f := fun i => f (i + n))
            (by simpa only [Real.norm_eq_abs] using hts.abs)
          simpa only [Real.norm_eq_abs] using h
      _ <= tsum (fun i => |f n| * r ^ i) := Summable.tsum_le_tsum hle hts.abs hg
      _ = |f n| / (1 - r) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  . intro f hfa hf0
    cases hfa.tendsto_alternating_series_of_tendsto_zero hf0 with
    | intro l hl =>
      exact Exists.intro l (And.intro hl (fun k =>
        And.intro (hfa.alternating_series_le_tendsto hl k)
          (hfa.tendsto_le_alternating_series hl k)))
  . intro f hfa l hl n
    cases Nat.even_or_odd' n with
    | intro k hk =>
      rcases hk with rfl | rfl
      . have h1 := hfa.alternating_series_le_tendsto hl k
        have h2 := hfa.tendsto_le_alternating_series hl k
        rw [Finset.sum_range_succ, Even.neg_one_pow (even_two_mul k), one_mul] at h2
        rw [abs_sub_le_iff]
        exact And.intro (by linarith) (by linarith)
      . have h1 := hfa.alternating_series_le_tendsto hl (k + 1)
        have h2 := hfa.tendsto_le_alternating_series hl k
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ,
          Odd.neg_one_pow (odd_two_mul_add_one k), neg_one_mul] at h1
        rw [abs_sub_le_iff]
        exact And.intro (by linarith) (by linarith)
  . intro c d y h
    rcases le_total c d with hcd | hcd
    . rw [min_eq_left hcd, max_eq_right hcd] at h
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    . rw [min_eq_right hcd, max_eq_left hcd] at h
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  . intro v n h
    exact enclosure_of_bound _ _ _ (GenContFract.abs_sub_convs_le h)
  . intro e rho hrho N h
    induction N with
    | zero => simp
    | succ N ih =>
      calc |e 0| <= rho ^ N * |e N| := ih (fun n hn => h n (by omega))
        _ <= rho ^ N * (rho * |e (N + 1)|) :=
          mul_le_mul_of_nonneg_left (h N (by omega)) (pow_nonneg hrho N)
        _ = rho ^ (N + 1) * |e (N + 1)| := by ring
  . intro e kappa delta hkappa N h
    induction N with
    | zero => simp
    | succ N ih =>
      have h1 := h N (by omega)
      have h2 := mul_le_mul_of_nonneg_left (ih (fun n hn => h n (by omega))) hkappa
      have h3 : (Finset.range (N + 1)).sum (fun i => kappa ^ i) =
          1 + kappa * (Finset.range N).sum (fun i => kappa ^ i) := by
        rw [Finset.sum_range_succ', Finset.mul_sum]
        simp only [pow_zero, pow_succ]
        rw [add_comm]
        congr 1
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [h3, pow_succ]
      linarith

/-! ## Summation loop and progress -/

private theorem threshold_pos (bits : Nat) : 0 < threshold bits := by
  unfold threshold
  positivity

private theorem summation_partition (tail : Nat -> Rat) (t : Rat) (fuel start : Nat) :
    (exists n, summation tail t fuel start = .ok n) \/
    summation tail t fuel start = .state .iterationLimit := by
  induction fuel generalizing start with
  | zero => exact Or.inr rfl
  | succ fuel ih =>
    unfold summation
    by_cases ht : tail start <= t
    . simp only [ht, ite_true]; exact Or.inl (Exists.intro start rfl)
    . simp only [ht, ite_false]; exact ih (start + 1)

private theorem summation_ok (tail : Nat -> Rat) (t : Rat) (fuel start n : Nat)
    (h : summation tail t fuel start = .ok n) :
    start <= n /\ n < start + fuel /\ tail n <= t /\
    (forall m, start <= m -> m < n -> t < tail m) := by
  induction fuel generalizing start with
  | zero => cases h
  | succ fuel ih =>
    unfold summation at h
    by_cases ht : tail start <= t
    . simp only [ht, ite_true] at h
      cases h
      exact And.intro le_rfl (And.intro (by omega) (And.intro ht
        (fun m h1 h2 => absurd h1 (not_le.mpr h2))))
    . simp only [ht, ite_false] at h
      have hrec := ih (start + 1) h
      refine And.intro (by omega) (And.intro (by omega) (And.intro hrec.2.2.1 ?_))
      intro m hm1 hm2
      rcases Nat.eq_or_lt_of_le hm1 with rfl | hm
      . exact not_le.mp ht
      . exact hrec.2.2.2 m hm hm2

private theorem summation_limit_iff (tail : Nat -> Rat) (t : Rat) (fuel start : Nat) :
    summation tail t fuel start = .state .iterationLimit <->
    (forall n, start <= n -> n < start + fuel -> t < tail n) := by
  induction fuel generalizing start with
  | zero =>
    constructor
    . intro _ n h1 h2; omega
    . intro _; rfl
  | succ fuel ih =>
    unfold summation
    by_cases ht : tail start <= t
    . simp only [ht, ite_true]
      constructor
      . intro h; cases h
      . intro h; exact absurd (h start le_rfl (by omega)) (not_lt.mpr ht)
    . simp only [ht, ite_false, ih (start + 1)]
      constructor
      . intro h n h1 h2
        rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
        . exact not_le.mp ht
        . exact h n hlt (by omega)
      . intro h n h1 h2
        exact h n (by omega) (by omega)

private theorem sumSeries_of_tail (tail : Nat -> Rat) (bits maximum n : Nat)
    (h : tail n <= threshold bits) (hn : n < maximum) :
    exists m, m <= n /\ sumSeries tail bits maximum = .ok m := by
  rcases summation_partition tail (threshold bits) maximum 0 with hm | hl
  . cases hm with
    | intro m hm =>
      refine Exists.intro m (And.intro ?_ hm)
      have hok := summation_ok tail (threshold bits) maximum 0 m hm
      by_contra hc
      exact absurd (hok.2.2.2 n (Nat.zero_le n) (not_le.mp hc)) (not_lt.mpr h)
  . exact absurd ((summation_limit_iff tail (threshold bits) maximum 0).mp hl n
      (Nat.zero_le n) (by omega)) (not_lt.mpr h)

/-- Proves `SummationLoopAndProgress`. -/
public theorem summationLoopAndProgress : SummationLoopAndProgress := by
  refine And.intro threshold_pos (And.intro ?_ (And.intro summation_partition
    (And.intro summation_ok (And.intro summation_limit_iff (And.intro (fun _ _ => rfl)
    (And.intro ?_ (And.intro ?_ (And.intro sumSeries_of_tail
    (And.intro ?_ (And.intro ?_ ?_))))))))))
  . intro q bits
    simp [small]
  . intro sums tail htail y hbound bits maximum n h
    have hok := summation_ok tail (threshold bits) maximum 0 n h
    have henc := enclosure_of_bound (sums n : Real) (tail n : Real) y (hbound n)
    refine And.intro ?_ (And.intro (by omega) ?_)
    . simp only [Ball.Mem, Ball.ofRadius]
      push_cast
      exact henc
    . simp only [Ball.ofRadius]
      linarith [hok.2.2.1]
  . intro sums exact tail htail r y hsums hbound bits maximum n h
    have hok := summation_ok tail (threshold bits) maximum 0 n h
    have hmem : ((sums n).enclose (tail n) (htail n) r).Mem y := by
      simp only [Ball.enclose, Ball.Mem, Ball.add]
      push_cast
      exact And.intro (by linarith [(hsums n).1, (hbound n).1])
        (by linarith [(hsums n).2, (hbound n).2])
    refine And.intro hmem (And.intro (by omega) ?_)
    have hw : (r.ball (tail n) (htail n)).hi - (r.ball (tail n) (htail n)).lo <= 2 * tail n := by
      cases r <;> simp only [Remainder.ball, Remainder.lower] <;> linarith [htail n]
    linarith [hok.2.2.1]
  . intro tail h bits
    cases (h.eventually (gt_mem_nhds (threshold_pos bits))).exists with
    | intro J hJ =>
      exact Exists.intro J (fun maximum hm => sumSeries_of_tail tail bits maximum J hJ.le hm)
  . intro tail bits maximum maximum' i h hm
    have hok := summation_ok tail (threshold bits) maximum 0 i h
    rcases summation_partition tail (threshold bits) maximum' 0 with hi' | hl
    . cases hi' with
      | intro i' hi' =>
        have hok' := summation_ok tail (threshold bits) maximum' 0 i' hi'
        have he : i' = i := by
          rcases lt_trichotomy i' i with hlt | heq | hgt
          . exact absurd hok'.2.2.1 (not_le.mpr (hok.2.2.2 i' (Nat.zero_le _) hlt))
          . exact heq
          . exact absurd hok.2.2.1 (not_le.mpr (hok'.2.2.2 i (Nat.zero_le _) hgt))
        rwa [he] at hi'
    . exact absurd hok.2.2.1 (not_le.mpr
        ((summation_limit_iff tail (threshold bits) maximum' 0).mp hl i
          (Nat.zero_le _) (by omega)))
  . intro u rho h0 hrho0 hrho1 h
    have hle : forall n, u n <= u 0 * rho ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        calc u (n + 1) <= rho * u n := h n
          _ <= rho * (u 0 * rho ^ n) := mul_le_mul_of_nonneg_left ih hrho0
          _ = u 0 * rho ^ (n + 1) := by ring
    have hg : Filter.Tendsto (fun n => u 0 * rho ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrho0 hrho1).const_mul (u 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg h0 hle

/-! ## Elementary series contracts -/

private theorem hasDerivAt_atan_rem (n : Nat) (t : Real) :
    HasDerivAt
      (fun u : Real => Real.arctan u -
        (Finset.range n).sum (fun k => (-1 : Real) ^ k * atanSeriesTerm u k))
      ((-1 : Real) ^ n * t ^ (2 * n) / (1 + t ^ 2)) t := by
  have hatan := hasDerivAt_arctan_local t
  have hsum : HasDerivAt
      (fun u : Real =>
        (Finset.range n).sum (fun k => (-1 : Real) ^ k * atanSeriesTerm u k))
      ((Finset.range n).sum (fun k => (-(t ^ 2)) ^ k)) t := by
    refine HasDerivAt.fun_sum (fun k _ => ?_)
    have hpow := hasDerivAt_pow_local (2 * k + 1) t
    have hcm := hasDerivAt_const_mul_local ((-1 : Real) ^ k / (2 * (k : Real) + 1)) hpow
    have hne : Ne (2 * (k : Real) + 1) 0 := by positivity
    have hfun : (fun u : Real => (-1 : Real) ^ k / (2 * (k : Real) + 1) * u ^ (2 * k + 1)) =
        (fun u : Real => (-1 : Real) ^ k * atanSeriesTerm u k) := by
      ext u; unfold atanSeriesTerm; ring
    have hval : (-1 : Real) ^ k / (2 * (k : Real) + 1) *
        (((2 * k + 1 : Nat) : Real) * t ^ (2 * k + 1 - 1)) = (-(t ^ 2)) ^ k := by
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have hneg : (-(t ^ 2)) ^ k = (-1 : Real) ^ k * t ^ (2 * k) := by
        rw [neg_eq_neg_one_mul, mul_pow, <- pow_mul]
      rw [hneg]
      field_simp
    rwa [hfun, hval] at hcm
  have hsub := hatan.sub hsum
  have hgeom : (Finset.range n).sum (fun k => (-(t ^ 2)) ^ k) =
      (1 - (-(t ^ 2)) ^ n) / (1 + t ^ 2) := by
    have h1 : (Finset.range n).sum (fun k => (-(t ^ 2)) ^ k) * (1 + t ^ 2) =
        1 - (-(t ^ 2)) ^ n := by
      have hg := geom_sum_mul (-(t ^ 2)) n
      linarith
    have hne : Ne (1 + t ^ 2) 0 := by positivity
    exact (eq_div_iff hne).mpr h1
  have hval : 1 / (1 + t ^ 2) - (Finset.range n).sum (fun k => (-(t ^ 2)) ^ k) =
      (-1 : Real) ^ n * t ^ (2 * n) / (1 + t ^ 2) := by
    rw [hgeom]
    have hneg : (-(t ^ 2)) ^ n = (-1 : Real) ^ n * t ^ (2 * n) := by
      rw [neg_eq_neg_one_mul, mul_pow, <- pow_mul]
    rw [hneg]
    have hne : Ne (1 + t ^ 2) 0 := by positivity
    field_simp
    ring
  rwa [hval] at hsub

private theorem atan_series_tail_bound (x : Real) (hx0 : 0 <= x) (n : Nat) :
    |Real.arctan x -
      (Finset.range n).sum (fun k => (-1 : Real) ^ k * atanSeriesTerm x k)| <=
      atanSeriesTerm x n := by
  let A : Real -> Real := fun u =>
    Real.arctan u - (Finset.range n).sum (fun k => (-1 : Real) ^ k * atanSeriesTerm u k)
  let U : Real -> Real := fun u => atanSeriesTerm u n
  have hA0 : A 0 = 0 := by simp [A, atanSeriesTerm]
  have hU0 : U 0 = 0 := by simp [U, atanSeriesTerm]
  have hAc : ContinuousOn A (Set.Icc 0 x) :=
    (Real.continuous_arctan.sub (continuous_finsetSum _ (fun k _ =>
      continuous_const.mul ((continuous_pow (2 * k + 1)).div_const _)))).continuousOn
  have hUc : ContinuousOn U (Set.Icc 0 x) :=
    ((continuous_pow (2 * n + 1)).div_const _).continuousOn
  have hUd : forall t : Real, HasDerivAt U (t ^ (2 * n)) t := by
    intro t
    have hpow := hasDerivAt_pow_local (2 * n + 1) t
    have hcm := hasDerivAt_const_mul_local (1 / (2 * (n : Real) + 1)) hpow
    have hne : Ne (2 * (n : Real) + 1) 0 := by positivity
    have hfun : (fun u : Real => 1 / (2 * (n : Real) + 1) * u ^ (2 * n + 1)) = U := by
      ext u; dsimp only [U, atanSeriesTerm]; ring
    have hval : 1 / (2 * (n : Real) + 1) *
        (((2 * n + 1 : Nat) : Real) * t ^ (2 * n + 1 - 1)) = t ^ (2 * n) := by
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      field_simp
    rwa [hfun, hval] at hcm
  have habs_A' : forall t : Real, 0 <= t ->
      |(-1 : Real) ^ n * t ^ (2 * n) / (1 + t ^ 2)| <= t ^ (2 * n) := by
    intro t _
    have hden : 0 < 1 + t ^ 2 := by positivity
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg (sq_nonneg t) _ |> fun h => by rwa [<- pow_mul] at h),
      abs_of_pos hden, div_le_iff_pos hden]
    nlinarith [pow_nonneg (sq_nonneg t) n, show t ^ (2 * n) = (t ^ 2) ^ n by rw [<- pow_mul]]
  have hUp : A x <= U x := by
    have h := mvt_nonneg hx0 (hUc.sub hAc)
      (fun t _ _ => (hUd t).sub (hasDerivAt_atan_rem n t))
      (fun t ht0 _ => by
        have hb := (abs_le.mp (habs_A' t ht0.le)).2
        linarith)
    simp only [Pi.sub_apply, hU0, hA0, sub_self] at h
    linarith
  have hLo : -(U x) <= A x := by
    have h := mvt_nonneg hx0 (hUc.add hAc)
      (fun t _ _ => (hUd t).add (hasDerivAt_atan_rem n t))
      (fun t ht0 _ => by
        have hb := (abs_le.mp (habs_A' t ht0.le)).1
        linarith)
    simp only [Pi.add_apply, hU0, hA0, add_zero] at h
    linarith
  exact abs_le.mpr (And.intro hLo hUp)

/-- Proves `ElementarySeriesContracts`. -/
public theorem elementarySeriesContracts : ElementarySeriesContracts := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro Real.arctan_neg (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))))))
  . intro Q vc q t bits ht
    unfold ValuationContract.small small
    rw [vc.cmp_sound, ht]
    cases hc : compare (vc.val q) (threshold bits) with
    | lt =>
      have hlt := (compare_lt_iff_lt (a := vc.val q) (b := threshold bits)).mp hc
      simp [hlt.le]
    | eq =>
      have heq := (compare_eq_iff_eq (a := vc.val q) (b := threshold bits)).mp hc
      simp [heq]
    | gt =>
      have hgt := (compare_gt_iff_gt (a := vc.val q) (b := threshold bits)).mp hc
      simp [not_le.mpr hgt]
  . intro x hx0 hx1 n
    have h := exp_taylor_remainder x hx0 (by linarith) (n + 1) (Nat.succ_pos n)
    have hsum_eq : (Finset.range (n + 1)).sum (expSeriesTerm x) =
        (Finset.range (n + 1)).sum (fun m => x ^ m / (Nat.factorial m : Real)) := rfl
    rw [hsum_eq]
    simpa [expSeriesTerm, tailMultiplier] using h
  . intro x s
    rw [<- Real.exp_nat_mul]
    congr 1
    push_cast
    have hne : Ne ((2 : Real) ^ s) 0 := by positivity
    field_simp
  . intro x
    rw [Real.exp_neg, one_div]
  . intro z hz0 hz1 n
    have h := log_atanh_remainder z hz0 (by linarith) n
    refine And.intro h.1 ?_
    refine h.2.trans ?_
    simp only [tailMultiplier, Rat.cast_ofNat]
    have hden : (8 / 9 : Real) <= 1 - z ^ 2 := by nlinarith
    have hpos : 0 < 1 - z ^ 2 := by linarith
    have hterm : 0 <= z ^ (2 * n + 1) / (2 * (n : Real) + 1) := by positivity
    rw [div_le_iff_pos hpos]
    nlinarith
  . intro m hm1 hm2
    have hpos : 0 < m + 1 := by linarith
    refine And.intro (div_nonneg (by linarith) hpos.le) (And.intro ?_ ?_)
    . rw [div_lt_iff_pos hpos]; linarith
    . have h1 : 1 + (m - 1) / (m + 1) = 2 * m / (m + 1) := by field_simp; ring
      have h2 : 1 - (m - 1) / (m + 1) = 2 / (m + 1) := by field_simp; ring
      rw [h1, h2, <- Real.log_div (by positivity) (by positivity)]
      congr 1
      field_simp
  . intro q e hq
    have hlog2 : Real.log (1 + (1 / 3 : Real)) - Real.log (1 - (1 / 3 : Real)) = Real.log 2 := by
      rw [<- Real.log_div (by norm_num) (by norm_num)]
      congr 1
      norm_num
    rw [hlog2, Real.log_div hq.ne' (by positivity), Real.log_zpow]
    ring
  . intro x hx0 hx1
    have hanti : Antitone (atanSeriesTerm x) := by
      refine antitone_nat_of_succ_le (fun k => ?_)
      unfold atanSeriesTerm
      have hd1 : (0 : Real) < 2 * (k : Real) + 1 := by positivity
      have hd2 : (0 : Real) < 2 * ((k + 1 : Nat) : Real) + 1 := by positivity
      have hnum : x ^ (2 * (k + 1) + 1) <= x ^ (2 * k + 1) := by
        have hpow : x ^ (2 * (k + 1) + 1) = x ^ 2 * x ^ (2 * k + 1) := by ring
        rw [hpow]
        have hx2 : x ^ 2 <= 1 := by nlinarith
        nlinarith [pow_nonneg hx0 (2 * k + 1)]
      have hden : 2 * (k : Real) + 1 <= 2 * ((k + 1 : Nat) : Real) + 1 := by
        push_cast; linarith
      have hstep1 : x ^ (2 * (k + 1) + 1) / (2 * ((k + 1 : Nat) : Real) + 1) <=
          x ^ (2 * k + 1) / (2 * ((k + 1 : Nat) : Real) + 1) :=
        div_le_div_of_nonneg_right hnum hd2.le
      have hstep2 : x ^ (2 * k + 1) / (2 * ((k + 1 : Nat) : Real) + 1) <=
          x ^ (2 * k + 1) / (2 * (k : Real) + 1) :=
        div_le_div_of_nonneg_left (pow_nonneg hx0 _) hd1 hden
      exact hstep1.trans hstep2
    have htend : Filter.Tendsto (atanSeriesTerm x) Filter.atTop (nhds 0) := by
      have hg : Filter.Tendsto (fun k : Nat => (1 / 2 : Real) ^ k) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      refine squeeze_zero (fun k => by unfold atanSeriesTerm; positivity) (fun k => ?_) hg
      unfold atanSeriesTerm
      have hden : (1 : Real) <= 2 * (k : Real) + 1 := by
        have hk0 : (0 : Real) <= (k : Real) := Nat.cast_nonneg k
        linarith
      have h1 : x ^ (2 * k + 1) / (2 * (k : Real) + 1) <= x ^ (2 * k + 1) :=
        div_le_self (pow_nonneg hx0 _) hden
      have h2 : x ^ (2 * k + 1) <= (1 / 2 : Real) ^ (2 * k + 1) :=
        pow_le_pow_nonneg hx0 hx1 _
      have h3 : (1 / 2 : Real) ^ (2 * k + 1) <= (1 / 2 : Real) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    refine And.intro hanti (And.intro htend ?_)
    intro n
    have hb := atan_series_tail_bound x hx0 n
    simp only [tailMultiplier, Rat.cast_ofNat]
    have hnn : 0 <= atanSeriesTerm x n := by unfold atanSeriesTerm; positivity
    linarith
  . intro x hx
    have h := Real.arctan_inv_of_pos hx
    rw [<- one_div] at h
    linarith
  . intro x hx
    let y : Real := (x - 1) / (x + 1)
    have hpos : 0 < x + 1 := by linarith
    have hlt : 1 * y < 1 := by
      dsimp only [y]
      rw [one_mul, div_lt_iff_pos hpos]
      linarith
    have hadd := Real.arctan_add hlt
    rw [Real.arctan_one] at hadd
    have heq : (1 + y) / (1 - y) = x := by
      dsimp only [y]
      field_simp
      ring
    rw [one_mul, heq] at hadd
    exact hadd.symm
  . intro x hx1 hx2
    have hpos : 0 < x + 1 := by linarith
    rw [abs_le, le_div_iff_pos hpos, div_le_iff_pos hpos]
    exact And.intro (by linarith) (by linarith)
  . unfold machinPi
    have h := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
    rw [<- one_div, <- one_div] at h
    linarith

end Kalyx.Proofs.Enclosures.Series
