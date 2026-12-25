module

public import Kalyx.Statements.Registry.Items
import Kalyx.Proofs.Registry.Derivatives
import Kalyx.Proofs.Registry.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Util.CountHeartbeats

/-!
# Function registry: the zeros, the poles and the analyticity

`zerosAndPoles` and `analyticityHolds` prove the statements of
`Kalyx.Statements.Registry.Items` record by record. The points with a complex
derivative are those of the regions of `derivativesOnRegions`
(`complexSet_eq`).

Only `tan` has poles, at the zeros of the cosine. A record that is continuous
has none, nor has one without a complex derivative, and near each point of
`(-∞, 0]` the records with a cut have points without one.

A record on the real line is real-analytic where the real function of Mathlib
is. At the ends of `[-1, 1]` neither the arcsine nor the arccosine has a
derivative from inside the interval, so neither is real-analytic there, and in
the same way the corner of the absolute value at 0 is excluded
(`differentiableWithinAt_of_realAnalyticAt`).
-/

namespace Kalyx.Proofs.Registry.Analytic

open Filter Topology
open Kalyx.Spec.Registry hiding ZerosAndPoles
open Kalyx.Statements.Registry

/-! ## The regions of the records -/

private theorem region_holds {key : Key} {r : Region}
    (hr : registry.label key .region = .region r) : r.Holds key := by
  have h := (Derivatives.derivativesOnRegions key).2
  rw [hr] at h
  exact h

/-- The points with a complex derivative are those of the region of the
label. -/
private theorem complexSet_eq {key : Key} {r : Region}
    (hr : registry.label key .region = .region r) {n : ℕ} (hn : 1 ≤ n) :
    complexSet (key.fn n) = r.complex (key.fn n) :=
  ((region_holds hr).2.2 n hn).2.2.1.symm

/-! ## Records without a pole -/

private theorem holds_noPoles {key : Key} {x : Spec.Registry.ZerosAndPoles} (hx : x.poles = ∅)
    (h : key.Every fun f => {u | f u = some 0} = x.zeros ∧ ∀ p, ¬IsPole f p) :
    x.Holds key ∧ PoleExpansion.Holds key .noPoles :=
  ⟨fun n hn => ⟨(h n hn).1, Eq.trans (Set.eq_empty_iff_forall_notMem.2 (h n hn).2) hx.symm,
    fun p hp => absurd hp ((h n hn).2 p)⟩, fun n hn => (h n hn).2⟩

/-- The zeros of a function with a value everywhere. -/
private theorem zeros_eq {f : ℂ → Option ℂ} {F : ℂ → ℂ} {s : Set ℂ} (h : ∀ u, f u = some (F u))
    (hs : ∀ u, F u = 0 ↔ u ∈ s) : {u | f u = some 0} = s :=
  Set.ext fun u => Iff.trans (by rw [Set.mem_ofPred_eq, h u, Option.some_inj]) (hs u)

/-- The zero of a function that is defined only at reals and has the values of a
real function there. -/
private theorem zeros_real {f : ℂ → Option ℂ} {F : ℝ → ℝ} {a : ℝ} {w : ℂ} (hw : (a : ℂ) = w)
    (hF : Represents f fun u => (F u.re : ℂ)) (hr : ∀ u, (f u).isSome → u.im = 0)
    (ha : (f a).isSome) (h0 : ∀ t : ℝ, (f t).isSome → (F t = 0 ↔ t = a)) :
    {u | f u = some 0} = {w} := by
  subst hw
  refine Set.ext fun u => ⟨fun h => ?_, ?_⟩
  · obtain ⟨hs, hv⟩ := hF.eq_some_iff.1 h
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : ℂ) = u := ⟨u.re, Complex.ext rfl (hr u hs).symm⟩
    exact congrArg Complex.ofReal ((h0 t hs).1 (Complex.ofReal_eq_zero.1 hv.symm))
  · rintro (rfl : u = a)
    exact hF.eq_some_iff.2 ⟨ha, (Complex.ofReal_eq_zero.2 ((h0 a ha).2 rfl)).symm⟩

/-- A function whose jumps are the negative reals and that is continuous on the
slit plane has no pole. -/
private theorem not_isPole_offCut {f : ℂ → Option ℂ} {F : ℂ → ℂ} (hF : Represents f F)
    (hj : jumps f = negativeReals) (hc : ∀ u ∈ Complex.slitPlane, ContinuousAt F u) (p : ℂ) :
    ¬IsPole f p := by
  by_cases hp : p ∈ nonpositiveReals
  · exact not_isPole_of_mem_nonpositiveReals hj hp
  · exact hF.not_isPole (hc p (notMem_nonpositiveReals_iff.1 hp))

private theorem cos_eq_zero (u : ℂ) : Complex.cos u = 0 ↔ u ∈ oddHalfPis :=
  Complex.cos_eq_zero_iff.trans (exists_congr fun k => by rw [mul_div_assoc])

private theorem poles_sin :
    ZerosAndPoles.Holds .sin .multiplesOfPi ∧ PoleExpansion.Holds .sin .noPoles :=
  holds_noPoles rfl fun n _ => ⟨zeros_eq value_sin fun _ => Complex.sin_eq_zero_iff,
    fun _ => (represents_sin n).not_isPole Complex.continuous_sin.continuousAt⟩

private theorem poles_cos :
    ZerosAndPoles.Holds .cos .oddHalfPiMultiples ∧ PoleExpansion.Holds .cos .noPoles :=
  holds_noPoles rfl fun n _ => ⟨zeros_eq value_cos cos_eq_zero,
    fun _ => (represents_cos n).not_isPole Complex.continuous_cos.continuousAt⟩

private theorem poles_asin :
    ZerosAndPoles.Holds .asin .zeroAtOrigin ∧ PoleExpansion.Holds .asin .noPoles :=
  holds_noPoles rfl fun n hn =>
    ⟨zeros_real (F := Real.arcsin) Complex.ofReal_zero (represents_asin n)
        (fun _ h => (isSome_asin.1 h).1) (isSome_asin.2 ⟨rfl, by norm_num, by norm_num⟩)
        fun _ _ => Real.arcsin_eq_zero_iff,
      not_isPole_of_complexSet_eq_empty
        (complexSet_eq (key := .asin) (r := .realOpenUnitInterval) rfl hn)⟩

private theorem poles_acos :
    ZerosAndPoles.Holds .acos .zeroAtOne ∧ PoleExpansion.Holds .acos .noPoles :=
  holds_noPoles rfl fun n hn =>
    ⟨zeros_real (F := Real.arccos) Complex.ofReal_one (represents_acos n)
        (fun _ h => (isSome_acos.1 h).1) (isSome_acos.2 ⟨rfl, by norm_num, by norm_num⟩)
        fun _ ht => Real.arccos_eq_zero.trans
          ⟨fun h => le_antisymm (isSome_acos.1 ht).2.2 h, fun h => h.ge⟩,
      not_isPole_of_complexSet_eq_empty
        (complexSet_eq (key := .acos) (r := .realOpenUnitInterval) rfl hn)⟩

private theorem poles_atan :
    ZerosAndPoles.Holds .atan .zeroAtOrigin ∧ PoleExpansion.Holds .atan .noPoles :=
  holds_noPoles rfl fun n hn =>
    ⟨zeros_real (F := Real.arctan) Complex.ofReal_zero (represents_atan n)
        (fun _ h => isSome_atan.1 h) (isSome_atan.2 rfl) fun _ _ => Real.arctan_eq_zero_iff,
      not_isPole_of_complexSet_eq_empty (complexSet_eq (key := .atan) (r := .realLine) rfl hn)⟩

private theorem poles_exp :
    ZerosAndPoles.Holds .exp .noZeros ∧ PoleExpansion.Holds .exp .noPoles :=
  holds_noPoles rfl fun n _ =>
    ⟨zeros_eq value_exp fun u => iff_of_false (Complex.exp_ne_zero u) (Set.notMem_empty u),
      fun _ => (represents_exp n).not_isPole Complex.continuous_exp.continuousAt⟩

private theorem poles_log :
    ZerosAndPoles.Holds .log .zeroAtOne ∧ PoleExpansion.Holds .log .noPoles := by
  refine holds_noPoles rfl fun n _ => ⟨Set.ext fun u => ⟨fun h => ?_, ?_⟩,
    not_isPole_offCut (represents_log n) (jumps_log n) fun _ hu => continuousAt_clog hu⟩
  · obtain ⟨hs, h0⟩ := (represents_log n).eq_some_iff.1 h
    exact (Complex.exp_log (isSome_log.1 hs)).symm.trans (by rw [← h0, Complex.exp_zero])
  · rintro (rfl : u = 1)
    exact (value_log one_ne_zero).trans (congrArg some Complex.log_one)

/-- The zero of a root, and that it has no pole. -/
private theorem poles_fn_rootn {n : ℕ} (hn : 1 ≤ n) :
    {u | Key.rootn.fn n u = some 0} = ZerosAndPoles.zeros .zeroAtOrigin ∧
      ∀ p, ¬IsPole (Key.rootn.fn n) p := by
  refine ⟨zeros_eq (value_rootn hn) fun _ => root_eq_zero_iff hn, ?_⟩
  rcases hn.eq_or_lt with rfl | h2
  · rw [fn_rootn_one]
    exact fun p => (represents_of_forall fun _ => rfl : Represents some id).not_isPole
      continuousAt_id
  · exact not_isPole_offCut (represents_rootn hn) (jumps_rootn h2) fun _ hu =>
      continuousAt_root hn hu

private theorem poles_sqrt :
    ZerosAndPoles.Holds .sqrt .zeroAtOrigin ∧ PoleExpansion.Holds .sqrt .noPoles :=
  holds_noPoles rfl (every_sqrt.2 (poles_fn_rootn one_le_two))

private theorem poles_rootn :
    ZerosAndPoles.Holds .rootn .zeroAtOrigin ∧ PoleExpansion.Holds .rootn .noPoles :=
  holds_noPoles rfl fun _ hn => poles_fn_rootn hn

private theorem poles_abs :
    ZerosAndPoles.Holds .abs .zeroAtOrigin ∧ PoleExpansion.Holds .abs .noPoles :=
  holds_noPoles rfl fun _ hn =>
    ⟨zeros_eq value_abs fun _ => Complex.ofReal_eq_zero.trans norm_eq_zero,
      not_isPole_of_complexSet_eq_empty (complexSet_eq (key := .abs) (r := .realNonzero) rfl hn)⟩

/-! ## The poles of the tangent -/

private theorem sin_ne_zero {p : ℂ} (h : Complex.cos p = 0) : Complex.sin p ≠ 0 := fun h' => by
  simpa [h, h'] using Complex.sin_sq_add_cos_sq p

private theorem eventually_cos_ne_zero {p : ℂ} (h : Complex.cos p = 0) :
    ∀ᶠ z in 𝓝[≠] p, Complex.cos z ≠ 0 :=
  (Complex.hasDerivAt_cos p).eventually_ne (neg_ne_zero.2 (sin_ne_zero h))

/-- The poles of `tan` are the zeros of the cosine. -/
private theorem isPole_tan_iff (n : ℕ) {p : ℂ} :
    IsPole (Key.tan.fn n) p ↔ Complex.cos p = 0 := by
  constructor
  · intro h
    by_contra hc
    exact (represents_tan n).not_isPole (Complex.continuousAt_tan.2 hc) h
  · intro h
    exact (represents_tan n).isPole
      ((eventually_cos_ne_zero h).mono fun _ hz => ⟨_, hasComplexDeriv_tan n hz⟩)
      (Complex.tendsto_norm_tan_of_cos_eq_zero h)

/-- A pole `p` of `tan` is simple: `(z - p) / cos z` tends to the inverse of the
derivative of the cosine at `p`. -/
private theorem hasSimpleLimit_tan (n : ℕ) {p : ℂ} (h : Complex.cos p = 0) :
    HasSimpleLimit (Key.tan.fn n) p := by
  have hs : -Complex.sin p ≠ 0 := neg_ne_zero.2 (sin_ne_zero h)
  have h1 : Tendsto (fun z => (slope Complex.cos p z)⁻¹) (𝓝[≠] p) (𝓝 (-Complex.sin p)⁻¹) :=
    (hasDerivAt_iff_tendsto_slope.1 (Complex.hasDerivAt_cos p)).inv₀ hs
  have h2 : Tendsto Complex.sin (𝓝[≠] p) (𝓝 (Complex.sin p)) :=
    Complex.continuous_sin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine (represents_tan n).hasSimpleLimit
    ((eventually_cos_ne_zero h).mono fun _ hz => isSome_tan.2 hz)
    (mul_ne_zero (sin_ne_zero h) (inv_ne_zero hs)) ((h2.mul h1).congr fun z => ?_)
  rw [slope_def_field, h, sub_zero, inv_div, Complex.tan_eq_sin_div_cos]
  ring

private theorem poles_tan :
    ZerosAndPoles.Holds .tan .tangentZerosAndPoles ∧
      PoleExpansion.Holds .tan .tangentQuotient := by
  refine ⟨fun n _ => ⟨Set.ext fun u => ⟨fun h => ?_, fun h => ?_⟩,
      Set.ext fun p => (isPole_tan_iff n).trans (cos_eq_zero p), fun p hp => ?_⟩,
    fun n _ => ⟨⟨Real.pi / 2, (isPole_tan_iff n).2 Complex.cos_pi_div_two⟩, fun p hp => ?_⟩⟩
  · obtain ⟨hs, h0⟩ := (represents_tan n).eq_some_iff.1 h
    rw [Complex.tan_eq_sin_div_cos] at h0
    exact Complex.sin_eq_zero_iff.1 ((div_eq_zero_iff.1 h0.symm).resolve_right (isSome_tan.1 hs))
  · have h0 : Complex.sin u = 0 := Complex.sin_eq_zero_iff.2 h
    refine (value_tan fun hc => sin_ne_zero hc h0).trans (congrArg some ?_)
    rw [Complex.tan_eq_sin_div_cos, h0, zero_div]
  · have h := (isPole_tan_iff n).1 hp
    exact ⟨value_tan_eq_none h, hasSimpleLimit_tan n h⟩
  · have h := (isPole_tan_iff n).1 hp
    exact ⟨h, sin_ne_zero h, (eventually_cos_ne_zero h).mono fun z hz =>
      (value_tan hz).trans (congrArg some (Complex.tan_eq_sin_div_cos z))⟩

/-- Proves `ZerosAndPoles`. -/
public theorem zerosAndPoles : ZerosAndPoles := by
  intro key
  cases key
  exacts [poles_sin, poles_cos, poles_tan, poles_asin, poles_acos, poles_atan, poles_exp, poles_log,
    poles_sqrt, poles_rootn, poles_abs]

/-! ## Real-analytic points -/

/-- A function that is real-analytic at `x`, and has near `x` in `s` the values
of the real function `G`, makes `G` differentiable at `x` within `s`. -/
private theorem differentiableWithinAt_of_realAnalyticAt {f : ℂ → Option ℂ} {G : ℝ → ℝ}
    {s : Set ℝ} {x : ℝ} (h : RealAnalyticAt f x) (hx : x ∈ s)
    (hG : ∀ᶠ t : ℝ in 𝓝[s] x, f t = some (G t : ℂ)) : DifferentiableWithinAt ℝ G s x := by
  obtain ⟨-, F, hF, he⟩ := h
  have hd : DifferentiableWithinAt ℝ (fun t => (F t).re) s x :=
    ((Complex.differentiable_re (F x)).comp x hF.differentiableAt).differentiableWithinAt
  refine hd.congr_of_eventuallyEq_of_mem ?_ hx
  filter_upwards [nhdsWithin_le_nhds he, hG] with t h1 h2
  rw [← h1 _ h2, Complex.ofReal_re]

/-- A function with the values of an analytic real function is real-analytic. -/
private theorem realAnalyticAt_of_analyticAt {f : ℂ → Option ℂ} {G : ℝ → ℝ} {x : ℝ}
    (hx : (f x).isSome) (hG : Represents f fun u => (G u.re : ℂ)) (h : AnalyticAt ℝ G x) :
    RealAnalyticAt f x :=
  ⟨hx, fun t => (G t : ℂ), (Complex.ofRealCLM.analyticAt (G x)).comp h,
    Eventually.of_forall fun t v hv => hG t v hv⟩

/-! ## Analyticity -/

private theorem analytic_entire {key : Key} {d : ℂ → ℂ}
    (hd : ∀ n u, HasComplexDeriv (key.fn n) u (d u)) (hr : ∀ n, RealOnReals (key.fn n)) :
    Analyticity.Holds key .entire :=
  fun n _ => ⟨Set.eq_univ_of_forall fun u => ⟨d u, hd n u⟩, hr n⟩

private theorem analytic_tan : Analyticity.Holds .tan .meromorphic := by
  intro n hn
  refine ⟨((region_holds (key := .tan) (r := .domain) rfl).2.2 n hn).1, fun h => ?_,
    complexSet_eq (key := .tan) (r := .domain) rfl hn,
    fun p hp => (isPole_tan_iff n).2 (not_not.1 fun hc => hp (isSome_tan.2 hc)),
    realOnReals_tan n⟩
  have h2 : (Real.pi / 2 : ℂ) ∈ domainOf (Key.tan.fn n) := by
    rw [h]
    exact Set.mem_univ _
  exact isSome_tan.1 h2 Complex.cos_pi_div_two

/-- A record on `[-1, 1]` with the values of a real function that is analytic
inside the interval, and has at neither end a derivative from inside. -/
private theorem analytic_interval {key : Key} {G : ℝ → ℝ}
    (hs : ∀ n u, (key.fn n u).isSome ↔ u.im = 0 ∧ -1 ≤ u.re ∧ u.re ≤ 1)
    (hF : ∀ n, Represents (key.fn n) fun u => (G u.re : ℂ))
    (hG : ∀ t : ℝ, t ≠ -1 → t ≠ 1 → AnalyticAt ℝ G t)
    (h1 : ¬DifferentiableWithinAt ℝ G (Set.Ici (-1)) (-1))
    (h2 : ¬DifferentiableWithinAt ℝ G (Set.Iic 1) 1) :
    Analyticity.Holds key .realAnalyticOnOpenUnitInterval := by
  intro n _
  have hv (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : key.fn n t = some (G t : ℂ) :=
    (hF n).eq_some ((hs n t).2 ⟨rfl, ht⟩)
  refine ⟨fun u hu => ((hs n u).1 hu).1,
    Set.ext fun t => ⟨fun h => ((hs n t).1 h).2, fun h => (hs n t).2 ⟨rfl, h⟩⟩,
    Set.ext fun t => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have ha : RealAnalyticAt (key.fn n) t := h
    have ht : -1 ≤ t ∧ t ≤ 1 := ((hs n t).1 ha.1).2
    refine ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩
    · rintro rfl
      refine h1 (differentiableWithinAt_of_realAnalyticAt ha Set.self_mem_Ici ?_)
      filter_upwards [Icc_mem_nhdsGE (neg_lt_self zero_lt_one)] with s hs using hv s hs
    · rintro rfl
      refine h2 (differentiableWithinAt_of_realAnalyticAt ha Set.self_mem_Iic ?_)
      filter_upwards [Icc_mem_nhdsLE (neg_lt_self zero_lt_one)] with s hs using hv s hs
  · have ht : -1 < t ∧ t < 1 := h
    exact realAnalyticAt_of_analyticAt ((hs n t).2 ⟨rfl, ht.1.le, ht.2.le⟩) (hF n)
      (hG t ht.1.ne' ht.2.ne)

private theorem analytic_asin : Analyticity.Holds .asin .realAnalyticOnOpenUnitInterval :=
  analytic_interval (G := Real.arcsin) (fun _ _ => isSome_asin) represents_asin
    (fun _ h1 h2 => (Real.contDiffAt_arcsin h1 h2).analyticAt)
    (fun h => Real.differentiableWithinAt_arcsin_Ici.1 h rfl)
    fun h => Real.differentiableWithinAt_arcsin_Iic.1 h rfl

private theorem analytic_acos : Analyticity.Holds .acos .realAnalyticOnOpenUnitInterval :=
  analytic_interval (G := Real.arccos) (fun _ _ => isSome_acos) represents_acos
    (fun _ h1 h2 => (Real.contDiffAt_arccos h1 h2).analyticAt)
    (fun h => Real.differentiableWithinAt_arccos_Ici.1 h rfl)
    fun h => Real.differentiableWithinAt_arccos_Iic.1 h rfl

private theorem analytic_atan : Analyticity.Holds .atan .realAnalyticOnReals :=
  fun n _ => ⟨fun _ hu => isSome_atan.1 hu, Set.eq_univ_of_forall fun _ =>
    realAnalyticAt_of_analyticAt (G := Real.arctan) (isSome_atan.2 rfl) (represents_atan n)
      Real.contDiff_arctan.contDiffAt.analyticAt⟩

private theorem analytic_log : Analyticity.Holds .log .offCut :=
  ⟨hasJump_log, fun _ hn => ⟨complexSet_eq (key := .log) (r := .offCutOrRealDomain) rfl hn,
    fun _ hx => ⟨_, value_log_ofReal hx⟩⟩⟩

private theorem fn_rootn_ofReal {n : ℕ} (hn : 1 ≤ n) (x : ℝ) (hx : 0 < x) :
    ∃ y : ℝ, Key.rootn.fn n x = some (y : ℂ) :=
  ⟨_, (value_rootn hn x).trans (congrArg some (root_ofReal_of_nonneg hx.le n))⟩

private theorem analytic_sqrt : Analyticity.Holds .sqrt .offCut :=
  ⟨hasJump_sqrt, fun n hn => ⟨complexSet_eq (key := .sqrt) (r := .offCutOrRealNonzero) rfl hn, by
    rw [fn_sqrt_eq_rootn]
    exact fn_rootn_ofReal one_le_two⟩⟩

private theorem analytic_rootn : Analyticity.Holds .rootn .offCut :=
  ⟨hasJump_rootn, fun _ hn =>
    ⟨complexSet_eq (key := .rootn) (r := .offCutOrRealNonzero) rfl hn, fn_rootn_ofReal hn⟩⟩

private theorem analytic_abs : Analyticity.Holds .abs .notAnalytic := by
  intro n hn
  have hc : complexSet (Key.abs.fn n) = ∅ := complexSet_eq (key := .abs) (r := .realNonzero) rfl hn
  refine ⟨fun s _ ⟨u, hu⟩ h => ?_, rfl, fun h => ?_⟩
  · have hu := h hu
    rw [hc] at hu
    exact Set.notMem_empty u hu
  · have hd := differentiableWithinAt_univ.1 (differentiableWithinAt_of_realAnalyticAt
      (G := fun t => |t|) h (Set.mem_univ (0 : ℝ)) (Eventually.of_forall value_abs_ofReal))
    have h0 : (0 : ℝ) ∈ realSet (Key.abs.fn n) :=
      ⟨_, _, Eventually.of_forall value_abs_ofReal, hd.hasDerivAt.ofReal_comp⟩
    rcases ((region_holds (key := .abs) (r := .realNonzero) rfl).2.2 n hn).2.2.2.2 0 h0 with h1 | h1
    · exact (show (0 : ℝ) ≠ 0 from h1) rfl
    · exact Set.notMem_empty _ h1

/-- Proves `AnalyticityHolds`. -/
public theorem analyticityHolds : AnalyticityHolds := by
  intro key
  cases key
  exacts [analytic_entire hasComplexDeriv_sin realOnReals_sin,
    analytic_entire hasComplexDeriv_cos realOnReals_cos, analytic_tan, analytic_asin, analytic_acos,
    analytic_atan, analytic_entire hasComplexDeriv_exp realOnReals_exp, analytic_log, analytic_sqrt,
    analytic_rootn, analytic_abs]

end Kalyx.Proofs.Registry.Analytic
