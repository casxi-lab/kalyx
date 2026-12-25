module

public import Kalyx.Proofs.Registry.Functions
public import Kalyx.Spec.Registry.Facts
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Util.CountHeartbeats

/-!
# Function registry: the negative real axis

The negative reals and the nonpositive real axis, on which `log` and the roots
from the degree 2 have their cut: membership, the closure, the plane off the
axis as the slit plane of Mathlib, and the points near one of the axis. Then
`log` there: its value, its limits from both sides, its jumps and its cut, and
its derivatives. `Represents.jumps_eq_negativeReals` is the part of the
argument that `log` shares with the roots.
-/

namespace Kalyx.Proofs.Registry

open Filter Topology
open Kalyx.Spec.Registry

variable {u : ℂ}

/-! ## Membership -/

/-- A real is a negative real when it is less than 0. -/
@[simp] public theorem ofReal_mem_negativeReals {x : ℝ} : (x : ℂ) ∈ negativeReals ↔ x < 0 :=
  ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- A negative real is not 0. -/
public theorem ne_zero_of_mem_negativeReals (h : u ∈ negativeReals) : u ≠ 0 := by
  rintro rfl
  exact lt_irrefl _ h.2

/-- -1 is a negative real. -/
public theorem neg_one_mem_negativeReals : (-1 : ℂ) ∈ negativeReals := ⟨by simp, by simp⟩

/-- The nonpositive axis is 0 with the negative reals. -/
public theorem mem_nonpositiveReals_iff : u ∈ nonpositiveReals ↔ u = 0 ∨ u ∈ negativeReals := by
  constructor
  · rintro ⟨him, hre⟩
    rcases hre.eq_or_lt with h | h
    · exact .inl (Complex.ext h him)
    · exact .inr ⟨him, h⟩
  · rintro (rfl | h)
    · exact ⟨rfl, le_rfl⟩
    · exact ⟨h.1, h.2.le⟩

/-- The plane off the nonpositive axis is the slit plane. -/
public theorem notMem_nonpositiveReals_iff : u ∉ nonpositiveReals ↔ u ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  constructor
  · intro h
    rcases lt_or_ge 0 u.re with hre | hre
    · exact .inl hre
    · exact .inr fun him => h ⟨him, hre⟩
  · rintro (h | h) hu
    · exact absurd hu.2 (not_le.2 h)
    · exact h hu.1

/-- The slit plane is the plane without 0 and the negative reals. -/
public theorem mem_slitPlane_iff_ne : u ∈ Complex.slitPlane ↔ u ≠ 0 ∧ u ∉ negativeReals :=
  notMem_nonpositiveReals_iff.symm.trans ((not_congr mem_nonpositiveReals_iff).trans not_or)

/-! ## The closure and the points nearby -/

private theorem closure_ray (a : ℝ) :
    closure {z : ℂ | z.im = 0 ∧ z.re < a} = {z : ℂ | z.im = 0 ∧ z.re ≤ a} := by
  have h : {z : ℂ | z.im = 0 ∧ z.re < a} = Set.Iio a ×ℂ {0} := by
    ext z
    rw [Complex.mem_reProdIm]
    exact and_comm
  rw [h, Complex.closure_reProdIm, closure_Iio, closure_singleton]
  ext z
  rw [Complex.mem_reProdIm]
  exact and_comm

/-- The closure of the negative reals is the nonpositive axis. -/
private theorem closure_negativeReals : closure negativeReals = nonpositiveReals := closure_ray 0

/-- A function whose jumps are the negative reals has the nonpositive axis as
its cut. -/
public theorem cutOf_eq_nonpositiveReals {f : ℂ → Option ℂ} (h : jumps f = negativeReals) :
    cutOf f = nonpositiveReals := by rw [cutOf, h, closure_negativeReals]

/-- Every real, seen from the open lower half-plane, is a limit of its points. -/
private theorem nhdsWithin_lowerSide_neBot (h : u.im = 0) : NeBot (𝓝[lowerSide] u) := by
  rw [← mem_closure_iff_nhdsWithin_neBot, lowerSide, Complex.closure_setOfPred_im_lt]
  exact h.le

/-- Arbitrarily near a point of the nonpositive axis there are other negative
reals. -/
private theorem frequently_mem_negativeReals (h : u ∈ nonpositiveReals) :
    ∃ᶠ z in 𝓝[≠] u, z ∈ negativeReals := by
  have hu : u ∈ closure {z : ℂ | z.im = 0 ∧ z.re < u.re} := by
    rw [closure_ray]
    exact ⟨h.1, le_rfl⟩
  rw [frequently_nhdsWithin_iff]
  refine (mem_closure_iff_frequently.1 hu).mono ?_
  rintro z ⟨h1, h2⟩
  exact ⟨⟨h1, h2.trans_le h.2⟩, fun hz => h2.ne (by rw [Set.mem_singleton_iff.1 hz])⟩

/-- A function with a jump at every negative real has no pole on the
nonpositive axis. -/
public theorem not_isPole_of_mem_nonpositiveReals {f : ℂ → Option ℂ}
    (hj : jumps f = negativeReals) (h : u ∈ nonpositiveReals) : ¬IsPole f u :=
  not_isPole_of_frequently ((frequently_mem_negativeReals h).mono fun _ hz hc =>
    (complexSet_subset hc).2 (hj ▸ hz))

/-! ## Jumps at the negative reals -/

/-- A number that is not real is not its conjugate. -/
public theorem ne_conj {v : ℂ} (h : v.im ≠ 0) : v ≠ starRingEnd ℂ v :=
  fun e => h (Complex.conj_eq_iff_im.1 e.symm)

/-- The jumps are the negative reals, when the representative is continuous at
the other points of the domain, and at a negative real has a value that is not
real and the conjugate of that value as its limit from below. -/
public theorem Represents.jumps_eq_negativeReals {f : ℂ → Option ℂ} {F : ℂ → ℂ}
    (hF : Represents f F) (hd : ∀ z ≠ 0, (f z).isSome)
    (hc : ∀ z ∈ domainOf f, z ∉ negativeReals → ContinuousAt F z)
    (hl : ∀ z ∈ negativeReals, Tendsto F (𝓝[lowerSide] z) (𝓝 (starRingEnd ℂ (F z))))
    (hi : ∀ z ∈ negativeReals, (F z).im ≠ 0) : jumps f = negativeReals := by
  refine Set.ext fun z => ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hn
    exact hF.notMem_jumps (hc z (hF.mem_jumps_iff.1 h).1 hn) h
  · have := nhdsWithin_lowerSide_neBot h.1
    refine hF.mem_jumps ?_ (hl z h) (ne_conj (hi z h))
    exact (eventually_ne_nhds (ne_zero_of_mem_negativeReals h)).mono fun w hw => hd w hw

/-! ## The logarithm on the axis -/

/-- The argument of a negative real is `π`. -/
public theorem arg_of_mem_negativeReals (h : u ∈ negativeReals) : u.arg = Real.pi :=
  Complex.arg_eq_pi_iff.2 ⟨h.2, h.1⟩

/-- The principal logarithm of a negative real is `ln |u| + π i`. -/
public theorem log_of_mem_negativeReals (h : u ∈ negativeReals) :
    Complex.log u = Real.log ‖u‖ + Real.pi * Complex.I := by
  rw [Complex.log, arg_of_mem_negativeReals h]

/-- The imaginary part of the logarithm of a negative real is `π`. -/
public theorem log_im_of_mem_negativeReals (h : u ∈ negativeReals) :
    (Complex.log u).im = Real.pi := by
  rw [Complex.log_im, arg_of_mem_negativeReals h]

/-- At a negative real the logarithm has its value as the limit from the closed
upper half-plane. -/
public theorem tendsto_log_upperSide (h : u ∈ negativeReals) :
    Tendsto Complex.log (𝓝[upperSide] u) (𝓝 (Complex.log u)) :=
  Complex.continuousWithinAt_log_of_re_neg_of_im_zero h.2 h.1

/-- At a negative real the limit of the logarithm from the open lower half-plane
is the conjugate of its value. -/
public theorem tendsto_log_lowerSide (h : u ∈ negativeReals) :
    Tendsto Complex.log (𝓝[lowerSide] u) (𝓝 (starRingEnd ℂ (Complex.log u))) := by
  have hv : starRingEnd ℂ (Complex.log u) = Real.log ‖u‖ - Real.pi * Complex.I := by
    rw [log_of_mem_negativeReals h, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I, mul_neg, sub_eq_add_neg]
  rw [hv]
  exact Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero h.2 h.1

/-- The jumps of `log` are the negative reals. -/
public theorem jumps_log (n : ℕ) : jumps (Key.log.fn n) = negativeReals := by
  refine (represents_log n).jumps_eq_negativeReals (fun z hz => isSome_log.2 hz) ?_
    (fun z hz => tendsto_log_lowerSide hz) fun z hz => ?_
  · intro z hz hn
    exact continuousAt_clog (mem_slitPlane_iff_ne.2 ⟨isSome_log.1 hz, hn⟩)
  · rw [log_im_of_mem_negativeReals hz]
    exact Real.pi_ne_zero

/-- The cut of `log` is the nonpositive axis. -/
public theorem cutOf_log (n : ℕ) : cutOf (Key.log.fn n) = nonpositiveReals :=
  cutOf_eq_nonpositiveReals (jumps_log n)

/-- `log` has a jump. -/
public theorem hasJump_log : Key.log.HasJump :=
  ⟨1, le_rfl, -1, (jumps_log 1).symm ▸ neg_one_mem_negativeReals⟩

/-- The derivative of `log` off the axis is the reciprocal. -/
public theorem hasComplexDeriv_log (n : ℕ) (h : u ∈ Complex.slitPlane) :
    HasComplexDeriv (Key.log.fn n) u u⁻¹ :=
  (represents_log n).hasComplexDeriv_iff.2
    ⟨(eventually_ne_nhds (Complex.slitPlane_ne_zero h)).mono fun _ hz => isSome_log.2 hz,
      Complex.hasDerivAt_log h⟩

/-- The derivative of `log` along the real line is the reciprocal at every real
but 0, the negative ones included. -/
public theorem hasRealDeriv_log (n : ℕ) {x : ℝ} (h : x ≠ 0) :
    HasRealDeriv (Key.log.fn n) x (x : ℂ)⁻¹ := by
  rcases h.lt_or_gt with hn | hp
  · refine (represents_log n).hasRealDeriv_iff.2
      ⟨(eventually_ne_nhds h).mono fun t ht => isSome_log.2 (Complex.ofReal_ne_zero.2 ht), ?_⟩
    have hd := ((Complex.hasDerivAt_log (Complex.ofReal_mem_slitPlane.2
      (neg_pos.2 hn))).comp_ofReal.scomp x (hasDerivAt_neg x)).add_const (Real.pi * Complex.I)
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds hn] with t (ht : t < 0)
      rw [log_of_mem_negativeReals (ofReal_mem_negativeReals.2 ht), Complex.norm_real,
        Real.norm_eq_abs, abs_of_neg ht, Function.comp_apply,
        Complex.ofReal_log (neg_pos.2 ht).le]
    · rw [Complex.ofReal_neg, inv_neg, neg_smul, one_smul, neg_neg]
  · exact hasRealDeriv_of_hasComplexDeriv
      (hasComplexDeriv_log n (Complex.ofReal_mem_slitPlane.2 hp))

end Kalyx.Proofs.Registry
