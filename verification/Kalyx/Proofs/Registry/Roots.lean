module

public import Kalyx.Proofs.Registry.NegativeAxis
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Util.CountHeartbeats

/-!
# Function registry: the principal roots

The principal root `root u d` for a natural degree `d ≥ 1`: its power, its
zeros and its argument, with the characterization `root_eq_iff` of the root as
the one number of the principal range with the power `u`; its values at the
nonnegative and the negative reals; its limits, with the jumps and the cut of
`rootn`; and its derivatives, with the point 0 at which there is none from the
degree 2. What holds of `sqrt` is the case `d = 2` by `fn_sqrt_eq_rootn`.
-/

namespace Kalyx.Proofs.Registry

open Filter Topology
open Kalyx.Spec.Registry

variable {d : ℕ} {u : ℂ}

/-! ## The power, the zeros and the argument -/

private theorem natCast_ne_zero (hd : 1 ≤ d) : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)

/-- The root to the power of its degree is the operand. -/
public theorem root_pow (hd : 1 ≤ d) (u : ℂ) : root u d ^ d = u :=
  Complex.cpow_nat_inv_pow u (by omega)

/-- The root of 0 is 0. -/
public theorem root_zero (hd : 1 ≤ d) : root 0 d = 0 :=
  Complex.zero_cpow (inv_ne_zero (natCast_ne_zero hd))

/-- The root of 1 is 1. -/
@[simp] public theorem root_one (d : ℂ) : root 1 d = 1 := Complex.one_cpow _

/-- The root of the degree 1 is the operand. -/
@[simp] public theorem root_degree_one (u : ℂ) : root u 1 = u := by
  rw [root, inv_one, Complex.cpow_one]

/-- The root is 0 only at 0. -/
public theorem root_eq_zero_iff (hd : 1 ≤ d) : root u d = 0 ↔ u = 0 := by
  constructor
  · intro h
    rw [← root_pow hd u, h, zero_pow (by omega)]
  · rintro rfl
    exact root_zero hd

/-- Away from 0 the root is `exp ((log u) / d)`. -/
private theorem root_eq_exp (hu : u ≠ 0) (d : ℂ) :
    root u d = Complex.exp (Complex.log u * d⁻¹) := Complex.cpow_def_of_ne_zero hu _

private theorem arg_div_mem (hd : 1 ≤ d) (u : ℂ) :
    -(Real.pi / d) < u.arg / d ∧ u.arg / d ≤ Real.pi / d := by
  have h0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [← neg_div]
  exact ⟨div_lt_div_of_pos_right (Complex.neg_pi_lt_arg u) h0,
    div_le_div_of_nonneg_right (Complex.arg_le_pi u) h0.le⟩

private theorem pi_div_le (hd : 1 ≤ d) : Real.pi / d ≤ Real.pi :=
  div_le_self Real.pi_pos.le (by exact_mod_cast hd)

/-- The argument of the root is that of the operand divided by the degree. -/
private theorem arg_root (hd : 1 ≤ d) (hu : u ≠ 0) : (root u d).arg = u.arg / d := by
  have him : (Complex.log u * (d : ℂ)⁻¹).im = u.arg / d := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_mul_ofReal, Complex.log_im,
      div_eq_mul_inv]
  obtain ⟨h1, h2⟩ := arg_div_mem hd u
  have h3 := pi_div_le hd
  rw [root_eq_exp hu, ← Complex.log_im (Complex.exp (Complex.log u * (d : ℂ)⁻¹)),
    Complex.log_exp (by rw [him]; linarith) (by rw [him]; linarith), him]

/-- The root is the one number that is 0 or has its argument in
`(-π/d, π/d]`, and whose power is the operand. -/
public theorem root_eq_iff (hd : 1 ≤ d) {u w : ℂ} :
    root u d = w ↔ (w = 0 ∨ -(Real.pi / d) < w.arg ∧ w.arg ≤ Real.pi / d) ∧ w ^ d = u := by
  constructor
  · rintro rfl
    refine ⟨?_, root_pow hd u⟩
    rcases eq_or_ne u 0 with rfl | hu
    · exact .inl (root_zero hd)
    · rw [arg_root hd hu]
      exact .inr (arg_div_mem hd u)
  · rintro ⟨rfl | h, rfl⟩
    · rw [zero_pow (by omega)]
      exact root_zero hd
    · exact Complex.pow_cpow_nat_inv (by omega) h.1 h.2

/-! ## Values at the reals -/

/-- The root of a nonnegative real is its real root. -/
public theorem root_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) (d : ℕ) :
    root x d = ((x ^ (1 / d : ℝ) : ℝ) : ℂ) := by
  rw [Complex.ofReal_cpow hx, one_div, Complex.ofReal_inv, Complex.ofReal_natCast, root]

/-- The root of a negative real `u` is `|u| ^ (1/d) e ^ (i π / d)`. -/
public theorem root_of_mem_negativeReals (hu : u ∈ negativeReals) (d : ℕ) :
    root u d =
      ((‖u‖ ^ (1 / d : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi / d)) := by
  have h0 := ne_zero_of_mem_negativeReals hu
  rw [root_eq_exp h0, log_of_mem_negativeReals hu, add_mul, Complex.exp_add,
    Real.rpow_def_of_pos (norm_pos_iff.2 h0), Complex.ofReal_exp]
  congr 2
  · rw [Complex.ofReal_mul, one_div, Complex.ofReal_inv, Complex.ofReal_natCast]
  · ring

/-- The root of a negative real `x` is `|x| ^ (1/d) e ^ (i π / d)`. -/
public theorem root_ofReal_of_neg {x : ℝ} (hx : x < 0) (d : ℕ) :
    root x d =
      ((|x| ^ (1 / d : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi / d)) := by
  rw [root_of_mem_negativeReals (ofReal_mem_negativeReals.2 hx), Complex.norm_real,
    Real.norm_eq_abs]

private theorem angle_eq (d : ℕ) :
    Complex.I * (Real.pi / d) = ((Real.pi / d : ℝ) : ℂ) * Complex.I := by
  push_cast
  ring

/-- The real part of the root of a negative real. -/
public theorem root_re (hu : u ∈ negativeReals) (d : ℕ) :
    (root u d).re = ‖u‖ ^ (1 / d : ℝ) * Real.cos (Real.pi / d) := by
  rw [root_of_mem_negativeReals hu, angle_eq, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of the root of a negative real. -/
private theorem root_im (hu : u ∈ negativeReals) (d : ℕ) :
    (root u d).im = ‖u‖ ^ (1 / d : ℝ) * Real.sin (Real.pi / d) := by
  rw [root_of_mem_negativeReals hu, angle_eq, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im]

/-- The imaginary part of the root of a negative real is positive from the
degree 2, so the root is not real. -/
public theorem root_im_pos (hd : 2 ≤ d) (hu : u ∈ negativeReals) : 0 < (root u d).im := by
  have h1 : (1 : ℝ) < d := by exact_mod_cast hd
  rw [root_im hu]
  refine mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 (ne_zero_of_mem_negativeReals hu)) _) ?_
  exact Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (one_pos.trans h1))
    (div_lt_self Real.pi_pos h1)

/-- The square root of -1 is `i`. -/
public theorem root_neg_one_two : root (-1) 2 = Complex.I := by
  have h := root_of_mem_negativeReals neg_one_mem_negativeReals 2
  have h2 : Complex.I * (Real.pi / (2 : ℕ)) = Real.pi / 2 * Complex.I := by
    push_cast
    ring
  rw [h2, Complex.exp_pi_div_two_mul_I, norm_neg, norm_one, Real.one_rpow, Complex.ofReal_one,
    one_mul] at h
  exact_mod_cast h

/-! ## Derivatives -/

private theorem eventually_root_eq_exp (hu : u ≠ 0) (d : ℂ) :
    ∀ᶠ z in 𝓝 u, root z d = Complex.exp (Complex.log z * d⁻¹) :=
  (eventually_ne_nhds hu).mono fun _ hz => root_eq_exp hz d

private theorem root_mul_inv (hd : 1 ≤ d) (hu : u ≠ 0) :
    root u d * u⁻¹ = (root u d ^ (d - 1))⁻¹ := by
  have h : root u d ^ (d - 1) * root u d = u := by
    rw [← pow_succ, Nat.sub_add_cancel hd, root_pow hd]
  refine eq_inv_of_mul_eq_one_left ?_
  calc
    root u d * u⁻¹ * root u d ^ (d - 1) = root u d ^ (d - 1) * root u d * u⁻¹ := by ring
    _ = 1 := by rw [h, mul_inv_cancel₀ hu]

/-- The derivative of the root off the nonpositive axis is
`(1/d) (r ^ (d - 1))⁻¹` for the root `r`. -/
private theorem hasDerivAt_root (hd : 1 ≤ d) (hu : u ∈ Complex.slitPlane) :
    HasDerivAt (fun z => root z d) (1 / d * (root u d ^ (d - 1))⁻¹) u := by
  have h0 := Complex.slitPlane_ne_zero hu
  have h := ((Complex.hasDerivAt_log hu).mul_const (d : ℂ)⁻¹).cexp
  refine (h.congr_of_eventuallyEq (eventually_root_eq_exp h0 d)).congr_deriv ?_
  change Complex.exp (Complex.log u * (d : ℂ)⁻¹) * (u⁻¹ * (d : ℂ)⁻¹) = _
  rw [← root_eq_exp h0, ← root_mul_inv hd h0]
  ring

private theorem root_neg_one (d : ℕ) :
    root (-1) d = Complex.exp (Complex.I * (Real.pi / d)) := by
  rw [root_of_mem_negativeReals neg_one_mem_negativeReals, norm_neg, norm_one, Real.one_rpow,
    Complex.ofReal_one, one_mul]

private theorem root_eq_mul {t : ℝ} (ht : t < 0) (d : ℕ) :
    root t d = root ((-t : ℝ) : ℂ) d * root (-1) d := by
  rw [root_ofReal_of_neg ht, root_ofReal_of_nonneg (neg_pos.2 ht).le, root_neg_one,
    abs_of_neg ht]

/-- The derivative of the root along the real line is given by the same formula
at every real but 0, the negative ones included. -/
private theorem hasDerivAt_root_ofReal (hd : 1 ≤ d) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => root t d) (1 / d * (root x d ^ (d - 1))⁻¹) x := by
  rcases hx.lt_or_gt with hn | hp
  · have h1 : root (-1) d ^ (d - 1) * root (-1) d = -1 := by
      rw [← pow_succ, Nat.sub_add_cancel hd, root_pow hd]
    have h2 : (root (-1) d ^ (d - 1))⁻¹ = -root (-1) d :=
      inv_eq_of_mul_eq_one_right (by rw [mul_neg, h1, neg_neg])
    have h := ((hasDerivAt_root hd (Complex.ofReal_mem_slitPlane.2
      (neg_pos.2 hn))).comp_ofReal.scomp x (hasDerivAt_neg x)).mul_const (root (-1) d)
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds hn] with t (ht : t < 0)
      exact root_eq_mul ht d
    · rw [root_eq_mul hn, mul_pow, mul_inv, h2, neg_smul, one_smul]
      ring
  · exact (hasDerivAt_root hd (Complex.ofReal_mem_slitPlane.2 hp)).comp_ofReal

/-- From the degree 2 the root has no derivative at 0 along the real line: its
power, the identity, would have the derivative 0. -/
private theorem not_differentiableAt_root_ofReal (hd : 2 ≤ d) :
    ¬DifferentiableAt ℝ (fun t : ℝ => root t d) 0 := by
  intro h
  have h1 := h.hasDerivAt.fun_pow d
  have h2 : HasDerivAt (fun t : ℝ => root t d ^ d) 1 0 := by
    simp only [root_pow (one_le_two.trans hd)]
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have h3 : (d : ℂ) * root ((0 : ℝ) : ℂ) d ^ (d - 1) * deriv (fun t : ℝ => root t d) 0 = 1 :=
    h1.unique h2
  rw [Complex.ofReal_zero, root_zero (one_le_two.trans hd), zero_pow (by omega), mul_zero,
    zero_mul] at h3
  exact zero_ne_one h3

/-- From the degree 2 the root has no complex derivative at 0. -/
private theorem not_differentiableAt_root (hd : 2 ≤ d) :
    ¬DifferentiableAt ℂ (fun z => root z d) 0 := by
  intro h
  rw [← Complex.ofReal_zero] at h
  exact not_differentiableAt_root_ofReal hd h.hasDerivAt.comp_ofReal.differentiableAt

/-! ## Limits -/

/-- The root is continuous off the nonpositive axis. -/
public theorem continuousAt_root (hd : 1 ≤ d) (hu : u ∈ Complex.slitPlane) :
    ContinuousAt (fun z => root z d) u := (hasDerivAt_root hd hu).continuousAt

/-- The root is continuous at 0. -/
public theorem continuousAt_root_zero (hd : 1 ≤ d) : ContinuousAt (fun z => root z d) 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε ^ d, pow_pos hε d, fun z hz => ?_⟩
  rw [dist_zero_right] at hz
  rw [root_zero hd, dist_zero_right]
  refine lt_of_pow_lt_pow_left₀ d hε.le ?_
  rwa [← norm_pow, root_pow hd]

/-- At a negative real the root has its value as the limit from the closed upper
half-plane. -/
public theorem tendsto_root_upperSide (hu : u ∈ negativeReals) (d : ℂ) :
    Tendsto (fun z => root z d) (𝓝[upperSide] u) (𝓝 (root u d)) := by
  have h0 := ne_zero_of_mem_negativeReals hu
  rw [root_eq_exp h0]
  refine ((tendsto_log_upperSide hu).mul_const d⁻¹).cexp.congr' ?_
  exact nhdsWithin_le_nhds ((eventually_root_eq_exp h0 d).mono fun _ hz => hz.symm)

/-- At a negative real the limit of the root from the open lower half-plane is
the conjugate of its value, so `|u| ^ (1/d) e ^ (-i π / d)`. -/
public theorem tendsto_root_lowerSide (hu : u ∈ negativeReals) (d : ℕ) :
    Tendsto (fun z => root z d) (𝓝[lowerSide] u) (𝓝 (starRingEnd ℂ (root u d))) := by
  have h0 := ne_zero_of_mem_negativeReals hu
  rw [root_eq_exp h0, ← Complex.exp_conj, map_mul, map_inv₀, map_natCast]
  refine ((tendsto_log_lowerSide hu).mul_const (d : ℂ)⁻¹).cexp.congr' ?_
  exact nhdsWithin_le_nhds ((eventually_root_eq_exp h0 d).mono fun _ hz => hz.symm)

/-! ## The record `rootn` -/

variable {n : ℕ}

private theorem isSome_fn_rootn (hn : 1 ≤ n) (u : ℂ) : (Key.rootn.fn n u).isSome :=
  Option.isSome_iff_exists.2 ⟨_, value_rootn hn u⟩

/-- `rootn` at the degree 1 has no jump. -/
public theorem jumps_rootn_one : jumps (Key.rootn.fn 1) = ∅ := by
  rw [fn_rootn_one]
  exact (represents_of_forall fun _ => rfl : Represents some id).jumps_eq_empty continuousOn_id

/-- The jumps of `rootn` from the degree 2 are the negative reals. -/
public theorem jumps_rootn (hn : 2 ≤ n) : jumps (Key.rootn.fn n) = negativeReals := by
  have h1 : 1 ≤ n := one_le_two.trans hn
  refine (represents_rootn h1).jumps_eq_negativeReals (fun z _ => isSome_fn_rootn h1 z)
    (fun z _ hz => ?_) (fun z hz => tendsto_root_lowerSide hz n)
    fun z hz => (root_im_pos hn hz).ne'
  rcases eq_or_ne z 0 with rfl | h0
  · exact continuousAt_root_zero h1
  · exact continuousAt_root h1 (mem_slitPlane_iff_ne.2 ⟨h0, hz⟩)

/-- The cut of `rootn` at the degree 1 is empty. -/
public theorem cutOf_rootn_one : cutOf (Key.rootn.fn 1) = ∅ := cutOf_eq_empty jumps_rootn_one

/-- The cut of `rootn` from the degree 2 is the nonpositive axis. -/
public theorem cutOf_rootn (hn : 2 ≤ n) : cutOf (Key.rootn.fn n) = nonpositiveReals :=
  cutOf_eq_nonpositiveReals (jumps_rootn hn)

/-- `rootn` has a jump, at the degree 2. -/
public theorem hasJump_rootn : Key.rootn.HasJump :=
  ⟨2, one_le_two, -1, (jumps_rootn le_rfl).symm ▸ neg_one_mem_negativeReals⟩

/-- `sqrt` has a jump. -/
public theorem hasJump_sqrt : Key.sqrt.HasJump :=
  ⟨1, le_rfl, -1, by
    rw [fn_sqrt_eq_rootn, jumps_rootn le_rfl]
    exact neg_one_mem_negativeReals⟩

/-- The derivative of `rootn` off the nonpositive axis. -/
public theorem hasComplexDeriv_rootn (hn : 1 ≤ n) (hu : u ∈ Complex.slitPlane) :
    HasComplexDeriv (Key.rootn.fn n) u (1 / n * (root u n ^ (n - 1))⁻¹) :=
  (represents_rootn hn).hasComplexDeriv_iff.2
    ⟨Eventually.of_forall (isSome_fn_rootn hn), hasDerivAt_root hn hu⟩

/-- The derivative of `rootn` along the real line at every real but 0. -/
public theorem hasRealDeriv_rootn (hn : 1 ≤ n) {x : ℝ} (hx : x ≠ 0) :
    HasRealDeriv (Key.rootn.fn n) x (1 / n * (root x n ^ (n - 1))⁻¹) :=
  (represents_rootn hn).hasRealDeriv_iff.2
    ⟨Eventually.of_forall fun t => isSome_fn_rootn hn t, hasDerivAt_root_ofReal hn hx⟩

/-- `rootn` has at 0 no complex derivative from the degree 2. -/
public theorem zero_notMem_complexSet_rootn (hn : 2 ≤ n) : 0 ∉ complexSet (Key.rootn.fn n) :=
  fun h => not_differentiableAt_root hn
    ((represents_rootn (one_le_two.trans hn)).mem_complexSet_iff.1 h).2

/-- `rootn` has at 0 no derivative along the real line from the degree 2. -/
public theorem zero_notMem_realSet_rootn (hn : 2 ≤ n) : 0 ∉ realSet (Key.rootn.fn n) :=
  fun h => not_differentiableAt_root_ofReal hn
    ((represents_rootn (one_le_two.trans hn)).mem_realSet_iff.1 h).2

end Kalyx.Proofs.Registry
