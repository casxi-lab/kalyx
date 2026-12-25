module

public import Kalyx.Statements.Registry.Items
import Kalyx.Proofs.Registry.Roots
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Util.CountHeartbeats

/-!
# Function registry: the derivatives and their regions

`derivativesOnRegions` proves the statement of `Kalyx.Statements.Registry.Items`
record by record. For the function of a record at one degree, `Fits` collects
what has to be shown: both regions are open, at each of their points the record
has the derivative that its formula gives, and it has none elsewhere. The two
labels follow from it, since a derivative is unique (`holds`).

The records are of three kinds: those with a complex derivative on their whole
domain (`holds_domain`), those with a cut (`fits_offCut`), and those with a
derivative along the real line only (`fits_real`). `rootn` of degree 1, the
identity, is treated by itself, and `sqrt` is `rootn` of degree 2. That `abs`
has no complex derivative is `complexSet_abs`: its derivative at `u ≠ 0` would
be `‖u‖` in the direction of `u` and 0 along the circle.
-/

namespace Kalyx.Proofs.Registry.Derivatives

open Filter Topology
open Kalyx.Spec.Registry Kalyx.Statements.Registry
open Kalyx.Spec.Terms (zpowMeaning)

/-! ## From one degree to the labels -/

/-- What the derivative formula `g` and the region `r` state of the function `f`
of a record at one degree. -/
private structure Fits (f g : ℂ → Option ℂ) (r : Region) : Prop where
  openComplex : IsOpen (r.complex f)
  openReal : IsOpen (r.real f)
  complexDeriv : ∀ u ∈ r.complex f, ∃ d, HasComplexDeriv f u d ∧ g u = some d
  realDeriv : ∀ t ∈ r.real f, ∃ d, HasRealDeriv f t d ∧ g t = some d
  complexOnly : ∀ u ∈ complexSet f, u ∈ r.complex f
  realOnly : ∀ t ∈ realSet f, t ∈ r.real f ∨ (t : ℂ) ∈ r.complex f

/-- The two labels of a record hold when formula and region fit it at every
degree, and the region has the jump and the point 0 that its label asks for. -/
private theorem holds {key : Key} {x : Derivative} {r : Region}
    (hj : r ∈ [.offCutOrRealDomain, .offCutOrRealNonzero] → key.HasJump)
    (h0 : r = .offCutOrRealNonzero →
      ∃ n, 1 ≤ n ∧ (0 : ℂ) ∈ domainOf (key.fn n) ∧ (0 : ℝ) ∉ realSet (key.fn n))
    (h : ∀ n, 1 ≤ n → Fits (key.fn n) (fun u => x.formula key n u) r) :
    x.Holds key ∧ r.Holds key := by
  refine ⟨fun n hn => ⟨fun u d hd => ?_, fun t d hd => ?_⟩, hj, h0, fun n hn => ?_⟩
  · obtain ⟨e, he, hg⟩ := (h n hn).complexDeriv u ((h n hn).complexOnly u ⟨d, hd⟩)
    exact hg.trans (congrArg some (hasComplexDeriv_unique he hd))
  · rcases (h n hn).realOnly t ⟨d, hd⟩ with ht | ht
    · obtain ⟨e, he, hg⟩ := (h n hn).realDeriv t ht
      exact hg.trans (congrArg some (hasRealDeriv_unique he hd))
    · obtain ⟨e, he, hg⟩ := (h n hn).complexDeriv t ht
      exact hg.trans (congrArg some (hasRealDeriv_unique (hasRealDeriv_of_hasComplexDeriv he) hd))
  · refine ⟨(h n hn).openComplex, (h n hn).openReal, Set.ext fun u => ⟨fun hu => ?_, ?_⟩,
      fun t ht => ?_, (h n hn).realOnly⟩
    · obtain ⟨d, hd, -⟩ := (h n hn).complexDeriv u hu
      exact ⟨d, hd⟩
    · exact (h n hn).complexOnly u
    · obtain ⟨d, hd, -⟩ := (h n hn).realDeriv t ht
      exact ⟨d, hd⟩

/-! ## The formulas -/

private theorem zpowMeaning_of_ne {x : ℂ} (h : x ≠ 0) (k : ℤ) : zpowMeaning x k = some (x ^ k) :=
  ite_eq_right fun h' : x = 0 ∧ k < 0 => h h'.1

private theorem zpowMeaning_neg_one {x : ℂ} (h : x ≠ 0) : zpowMeaning x (-1) = some x⁻¹ := by
  rw [zpowMeaning_of_ne h, zpow_neg_one]

private theorem formula_tan {u : ℂ} (h : Complex.cos u ≠ 0) :
    zpowMeaning (Complex.cos u) (-2) = some (1 / Complex.cos u ^ 2) := by
  rw [zpowMeaning_of_ne h, zpow_neg, zpow_ofNat, one_div]

/-- On `(-1, 1)` the square root in the formula of `asin` is the real one. -/
private theorem formula_asin {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    (value .sqrt [1 - (t : ℂ) ^ 2]).bind (zpowMeaning · (-1)) =
      some ((1 / √(1 - t ^ 2) : ℝ) : ℂ) := by
  have hp : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have h := root_ofReal_of_nonneg hp.le 2
  rw [Nat.cast_ofNat, Nat.cast_ofNat, ← Real.sqrt_eq_rpow, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow] at h
  rw [value_sqrt, h, Option.bind_some,
    zpowMeaning_neg_one (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hp).ne'), one_div,
    Complex.ofReal_inv]

private theorem formula_acos {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    ((value .sqrt [1 - (t : ℂ) ^ 2]).bind (zpowMeaning · (-1))).map (-·) =
      some ((-(1 / √(1 - t ^ 2)) : ℝ) : ℂ) := by
  rw [formula_asin ht, Option.map_some, Complex.ofReal_neg]

private theorem formula_atan (t : ℝ) :
    zpowMeaning (1 + (t : ℂ) ^ 2) (-1) = some ((1 / (1 + t ^ 2) : ℝ) : ℂ) := by
  have h : 1 + (t : ℂ) ^ 2 = ((1 + t ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]
  have h0 : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  rw [h, zpowMeaning_neg_one (Complex.ofReal_ne_zero.2 h0), one_div, Complex.ofReal_inv]

/-- The formula of `rootn`, which has a value at 0 only at the degree 1. -/
private theorem formula_rootn {n : ℕ} (hn : 1 ≤ n) {u : ℂ} (hu : u ≠ 0 ∨ n = 1) :
    Derivative.formula .rootn n u .rootPower = some (1 / n * (root u n ^ (n - 1))⁻¹) := by
  have h : root u n ^ (n - 1) ≠ 0 := by
    rcases hu with hu | rfl
    · exact pow_ne_zero _ (mt (root_eq_zero_iff hn).1 hu)
    · rw [Nat.sub_self, pow_zero]
      exact one_ne_zero
  simp only [Derivative.formula, Key.degree, Option.bind_some, fn_rootn, value_rootn hn,
    zpowMeaning_neg_one h, Option.map_some]

private theorem formula_sqrt (n : ℕ) :
    (fun u => Derivative.formula .sqrt n u .rootPower) =
      fun u => Derivative.formula .rootn 2 u .rootPower := by
  funext u
  simp only [Derivative.formula, Key.degree, fn_sqrt_eq_rootn]

/-! ## Records with a complex derivative on their domain -/

private theorem holds_domain {key : Key} {x : Derivative} (ho : ∀ n, IsOpen (domainOf (key.fn n)))
    (hd : ∀ n u, u ∈ domainOf (key.fn n) →
      ∃ d, HasComplexDeriv (key.fn n) u d ∧ x.formula key n u = some d) :
    x.Holds key ∧ Region.Holds key .domain :=
  holds (by simp) (by simp) fun n _ =>
    { openComplex := ho n
      openReal := (ho n).preimage Complex.continuous_ofReal
      complexDeriv := hd n
      realDeriv := fun t ht =>
        (hd n t ht).imp fun _ h => ⟨hasRealDeriv_of_hasComplexDeriv h.1, h.2⟩
      complexOnly := fun _ hu => (complexSet_subset hu).1
      realOnly := fun _ ht => .inl (isSome_of_mem_realSet ht) }

private theorem holds_sin : Derivative.Holds .sin .cosine ∧ Region.Holds .sin .domain :=
  holds_domain (fun n => by rw [domainOf_sin]; exact isOpen_univ)
    fun n u _ => ⟨_, hasComplexDeriv_sin n u, value_cos u⟩

private theorem holds_cos : Derivative.Holds .cos .negativeSine ∧ Region.Holds .cos .domain :=
  holds_domain (fun n => by rw [domainOf_cos]; exact isOpen_univ)
    fun n u _ => ⟨_, hasComplexDeriv_cos n u, rfl⟩

private theorem holds_tan :
    Derivative.Holds .tan .inverseCosineSquared ∧ Region.Holds .tan .domain :=
  holds_domain
    (fun n => by
      rw [domainOf_tan]
      exact isOpen_ne_fun Complex.continuous_cos continuous_const)
    fun n _ hu => ⟨_, hasComplexDeriv_tan n (isSome_tan.1 hu), formula_tan (isSome_tan.1 hu)⟩

private theorem holds_exp : Derivative.Holds .exp .itself ∧ Region.Holds .exp .domain :=
  holds_domain (fun n => by rw [domainOf_exp]; exact isOpen_univ)
    fun n u _ => ⟨_, hasComplexDeriv_exp n u, value_exp u⟩

/-! ## Records with a cut -/

/-- A function whose jumps are the negative reals, with the derivative of the
formula on the slit plane and at the reals other than 0, and with none at 0. -/
private theorem fits_offCut {f g : ℂ → Option ℂ} {r : Region}
    (hc : r.complex f = domainOf f \ cutOf f) (hr : ∀ t : ℝ, t ∈ r.real f ↔ t ≠ 0)
    (hj : jumps f = negativeReals) (hs : ∀ u ≠ 0, (f u).isSome)
    (h0 : (0 : ℂ) ∉ complexSet f) (h0' : (0 : ℝ) ∉ realSet f)
    (hd : ∀ u ∈ Complex.slitPlane, ∃ d, HasComplexDeriv f u d ∧ g u = some d)
    (hd' : ∀ t : ℝ, t ≠ 0 → ∃ d, HasRealDeriv f t d ∧ g t = some d) : Fits f g r := by
  have hp (u : ℂ) : u ∈ r.complex f ↔ u ∈ Complex.slitPlane := by
    rw [hc, cutOf_eq_nonpositiveReals hj]
    exact ⟨fun h => notMem_nonpositiveReals_iff.1 h.2,
      fun h => ⟨hs u (Complex.slitPlane_ne_zero h), notMem_nonpositiveReals_iff.2 h⟩⟩
  exact
    { openComplex := by rw [Set.ext hp]; exact Complex.isOpen_slitPlane
      openReal := by rw [show r.real f = {t | t ≠ 0} from Set.ext hr]; exact isOpen_ne
      complexDeriv := fun u hu => hd u ((hp u).1 hu)
      realDeriv := fun t ht => hd' t ((hr t).1 ht)
      complexOnly := fun u hu => (hp u).2 (mem_slitPlane_iff_ne.2 ⟨fun h => h0 (h ▸ hu),
        fun h => (complexSet_subset hu).2 ((Set.ext_iff.1 hj u).2 h)⟩)
      realOnly := fun t ht => .inl ((hr t).2 fun h => h0' (h ▸ ht)) }

private theorem holds_log :
    Derivative.Holds .log .reciprocal ∧ Region.Holds .log .offCutOrRealDomain :=
  holds (fun _ => hasJump_log) (by simp) fun n _ =>
    fits_offCut rfl (fun _ => isSome_log.trans Complex.ofReal_ne_zero) (jumps_log n)
      (fun _ hu => isSome_log.2 hu) (fun h => isSome_log.1 (complexSet_subset h).1 rfl)
      (fun h => isSome_log.1 (isSome_of_mem_realSet h) Complex.ofReal_zero)
      (fun _ hu =>
        ⟨_, hasComplexDeriv_log n hu, zpowMeaning_neg_one (Complex.slitPlane_ne_zero hu)⟩)
      fun _ ht => ⟨_, hasRealDeriv_log n ht, zpowMeaning_neg_one (Complex.ofReal_ne_zero.2 ht)⟩

private theorem fits_rootn {n : ℕ} (hn : 1 ≤ n) :
    Fits (Key.rootn.fn n) (fun u => Derivative.formula .rootn n u .rootPower)
      .offCutOrRealNonzero := by
  have hs (u : ℂ) : (Key.rootn.fn n u).isSome := isSome_rootn.2 ⟨n, hn, rfl⟩
  have hr (t : ℝ) : t ∈ Region.real (Key.rootn.fn n) .offCutOrRealNonzero ↔ t ≠ 0 :=
    ⟨fun h : (t : ℂ) ∈ domainOf _ ∧ t ≠ 0 => h.2, fun h => ⟨hs t, h⟩⟩
  have hd (t : ℝ) (ht : t ≠ 0) : ∃ d, HasRealDeriv (Key.rootn.fn n) t d ∧
      Derivative.formula .rootn n t .rootPower = some d :=
    ⟨_, hasRealDeriv_rootn hn ht, formula_rootn hn (.inl (Complex.ofReal_ne_zero.2 ht))⟩
  rcases hn.eq_or_lt with rfl | h2
  · -- The identity has a derivative everywhere, also at 0.
    have hu (u : ℂ) : u ∈ Region.complex (Key.rootn.fn 1) .offCutOrRealNonzero :=
      ⟨hs u, by rw [cutOf_rootn_one]; exact Set.notMem_empty u⟩
    have ho : Region.real (Key.rootn.fn 1) .offCutOrRealNonzero = {t | t ≠ 0} := Set.ext hr
    exact
      { openComplex := by rw [Set.eq_univ_of_forall hu]; exact isOpen_univ
        openReal := by rw [ho]; exact isOpen_ne
        complexDeriv := fun u _ =>
          ⟨1, ⟨id, Eventually.of_forall (congrFun fn_rootn_one), hasDerivAt_id u⟩,
            (formula_rootn (u := u) hn (.inr rfl)).trans (by simp)⟩
        realDeriv := fun t ht => hd t ((hr t).1 ht)
        complexOnly := fun u _ => hu u
        realOnly := fun t _ => .inr (hu t) }
  · exact fits_offCut rfl hr (jumps_rootn h2) (fun u _ => hs u) (zero_notMem_complexSet_rootn h2)
      (zero_notMem_realSet_rootn h2)
      (fun u hu => ⟨_, hasComplexDeriv_rootn hn hu,
        formula_rootn hn (.inl (Complex.slitPlane_ne_zero hu))⟩) hd

private theorem holds_rootn :
    Derivative.Holds .rootn .rootPower ∧ Region.Holds .rootn .offCutOrRealNonzero :=
  holds (fun _ => hasJump_rootn)
    (fun _ => ⟨2, one_le_two, isSome_rootn.2 ⟨2, one_le_two, rfl⟩,
      zero_notMem_realSet_rootn le_rfl⟩)
    fun _ hn => fits_rootn hn

private theorem holds_sqrt :
    Derivative.Holds .sqrt .rootPower ∧ Region.Holds .sqrt .offCutOrRealNonzero :=
  holds (fun _ => hasJump_sqrt)
    (fun _ => ⟨1, le_rfl, rfl, by
      rw [fn_sqrt_eq_rootn]
      exact zero_notMem_realSet_rootn le_rfl⟩)
    fun n _ => by
      rw [formula_sqrt, fn_sqrt_eq_rootn]
      exact fits_rootn one_le_two

/-! ## Records with a derivative along the real line only -/

/-- A function without a complex derivative that has, on an open set of reals,
the values and the derivative of a real function, and elsewhere none. -/
private theorem fits_real {f g : ℂ → Option ℂ} {F : ℝ → ℝ} {r : Region} (hr : r.complex f = ∅)
    (hc : complexSet f = ∅) (ho : IsOpen (r.real f)) (hF : ∀ t ∈ r.real f, f t = some (F t : ℂ))
    (hd : ∀ t ∈ r.real f, ∃ d : ℝ, HasDerivAt F d t ∧ g t = some (d : ℂ))
    (hs : ∀ t ∈ realSet f, t ∈ r.real f) : Fits f g r where
  openComplex := by rw [hr]; exact isOpen_empty
  openReal := ho
  complexDeriv u hu := by
    rw [hr] at hu
    exact absurd hu (Set.notMem_empty u)
  realDeriv t ht := by
    obtain ⟨d, h, hg⟩ := hd t ht
    refine ⟨d, ⟨fun s => (F s : ℂ), ?_, h.ofReal_comp⟩, hg⟩
    filter_upwards [ho.mem_nhds ht] with s h using hF s h
  complexOnly u hu := by
    rw [hc] at hu
    exact absurd hu (Set.notMem_empty u)
  realOnly t ht := .inl (hs t ht)

/-- A function that is defined only at reals of `[-1, 1]` has no derivative at
the ends, near which it is not defined on the outer side. -/
private theorem mem_Ioo_of_mem_realSet {f : ℂ → Option ℂ}
    (h : ∀ t : ℝ, (f t).isSome → t ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ) (ht : t ∈ realSet f) :
    t ∈ Set.Ioo (-1 : ℝ) 1 := by
  obtain ⟨d, hd⟩ := ht
  rw [← interior_Icc, mem_interior_iff_mem_nhds]
  filter_upwards [eventually_isSome_of_hasRealDeriv hd] with s hs using h s hs

private theorem holds_asin :
    Derivative.Holds .asin .arcsine ∧ Region.Holds .asin .realOpenUnitInterval :=
  holds (by simp) (by simp) fun _ _ =>
    fits_real (F := Real.arcsin) rfl (complexSet_eq_empty fun _ h => (isSome_asin.1 h).1) isOpen_Ioo
      (fun t (ht : t ∈ Set.Ioo (-1 : ℝ) 1) => value_asin_ofReal ht.1.le ht.2.le)
      (fun t (ht : t ∈ Set.Ioo (-1 : ℝ) 1) =>
        ⟨_, Real.hasDerivAt_arcsin ht.1.ne' ht.2.ne, formula_asin ht⟩)
      (mem_Ioo_of_mem_realSet fun _ h => (isSome_asin.1 h).2)

private theorem holds_acos :
    Derivative.Holds .acos .arccosine ∧ Region.Holds .acos .realOpenUnitInterval :=
  holds (by simp) (by simp) fun _ _ =>
    fits_real (F := Real.arccos) rfl (complexSet_eq_empty fun _ h => (isSome_acos.1 h).1) isOpen_Ioo
      (fun t (ht : t ∈ Set.Ioo (-1 : ℝ) 1) => value_acos_ofReal ht.1.le ht.2.le)
      (fun t (ht : t ∈ Set.Ioo (-1 : ℝ) 1) =>
        ⟨_, Real.hasDerivAt_arccos ht.1.ne' ht.2.ne, formula_acos ht⟩)
      (mem_Ioo_of_mem_realSet fun _ h => (isSome_acos.1 h).2)

private theorem holds_atan :
    Derivative.Holds .atan .arctangent ∧ Region.Holds .atan .realLine :=
  holds (by simp) (by simp) fun _ _ =>
    fits_real (F := Real.arctan) rfl (complexSet_eq_empty fun _ h => isSome_atan.1 h) isOpen_univ
      (fun t _ => value_atan_ofReal t)
      (fun t _ => ⟨_, Real.hasDerivAt_arctan t, formula_atan t⟩) fun t _ => Set.mem_univ t

/-! ## The absolute value -/

private theorem hasDerivAt_ofReal (t : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t :=
  (hasDerivAt_id t).ofReal_comp.congr_deriv Complex.ofReal_one

/-- `abs` has no derivative at 0: it would be 1 from the right and -1 from the
left. -/
private theorem zero_notMem_realSet_abs (n : ℕ) : (0 : ℝ) ∉ realSet (Key.abs.fn n) := by
  rintro ⟨d, hd⟩
  have h : HasDerivAt (fun t : ℝ => ((|t| : ℝ) : ℂ)) d 0 :=
    ((hasRealDeriv_iff_of_real (f := Key.abs.fn n) (G := fun t : ℝ => ((|t| : ℝ) : ℂ))
      fun t _ hv => Option.some_injective _ (hv.symm.trans (value_abs_ofReal t))).1 hd).2
  have h1 : d = 1 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h.hasDerivWithinAt
    ((hasDerivAt_ofReal 0).hasDerivWithinAt.congr
      (fun t (ht : 0 ≤ t) => congrArg Complex.ofReal (abs_of_nonneg ht)) (by simp))
  have h2 : d = -1 := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ h.hasDerivWithinAt
    ((hasDerivAt_ofReal 0).fun_neg.hasDerivWithinAt.congr
      (fun t (ht : t ≤ 0) =>
        (congrArg Complex.ofReal (abs_of_nonpos ht)).trans (Complex.ofReal_neg t)) (by simp))
  exact absurd (h1.symm.trans h2) (by norm_num)

/-- `abs` has no complex derivative. At 0 it has none along the real line. At
`u ≠ 0`, along the path `t ↦ u exp (t c)`, a derivative `d` would give
`d u c = ‖u‖ Re c`, which is false for `c = i`. -/
private theorem complexSet_abs (n : ℕ) : complexSet (Key.abs.fn n) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro u ⟨d, hd⟩
  rcases eq_or_ne u 0 with rfl | hu
  · rw [← Complex.ofReal_zero] at hd
    exact zero_notMem_realSet_abs n ⟨d, hasRealDeriv_of_hasComplexDeriv hd⟩
  · have h := ((represents_abs n).hasComplexDeriv_iff.1 hd).2
    have key (c : ℂ) : d * (u * c) = ((‖u‖ * c.re : ℝ) : ℂ) := by
      have hp : HasDerivAt (fun t : ℝ => u * Complex.exp (t * c)) (u * c) 0 :=
        (((hasDerivAt_ofReal 0).mul_const c).cexp.const_mul u).congr_deriv (by simp)
      have h1 : HasDerivAt (fun t : ℝ => ((‖u‖ * Real.exp (t * c.re) : ℝ) : ℂ))
          (d * (u * c)) 0 := by
        refine (h.comp_of_eq (0 : ℝ) hp (by simp)).congr_of_eventuallyEq
          (Eventually.of_forall fun t => ?_)
        change ((‖u‖ * Real.exp (t * c.re) : ℝ) : ℂ) = ((‖u * Complex.exp (t * c)‖ : ℝ) : ℂ)
        rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul]
      exact h1.unique
        (((hasDerivAt_mul_const c.re).exp.const_mul ‖u‖).congr_deriv (by simp)).ofReal_comp
    have h1 : d * u = (‖u‖ : ℂ) := by simpa using key 1
    have h2 : d * u = 0 := by simpa using key Complex.I
    exact hu (norm_eq_zero.1 (Complex.ofReal_eq_zero.1 (h1.symm.trans h2)))

private theorem exists_deriv_abs (n : ℕ) {t : ℝ} (ht : t ≠ 0) : ∃ d : ℝ,
    HasDerivAt (fun s : ℝ => |s|) d t ∧ Derivative.formula .abs n t .sign = some (d : ℂ) := by
  rcases ht.lt_or_gt with h | h
  · refine ⟨-1, (hasDerivAt_neg' t).congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [Iio_mem_nhds h] with s hs using abs_of_neg hs
    · simp [Derivative.formula, h, h.not_gt]
  · refine ⟨1, (hasDerivAt_id' t).congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [Ioi_mem_nhds h] with s hs using abs_of_pos hs
    · simp [Derivative.formula, h]

private theorem holds_abs : Derivative.Holds .abs .sign ∧ Region.Holds .abs .realNonzero :=
  holds (by simp) (by simp) fun n _ =>
    fits_real (F := fun t => |t|) rfl (complexSet_abs n) isOpen_ne (fun t _ => value_abs_ofReal t)
      (fun _ ht => exists_deriv_abs n ht)
      fun t ht (h : t = 0) => zero_notMem_realSet_abs n (h ▸ ht)

/-! ## The statement -/

/-- Proves `DerivativesOnRegions`. -/
public theorem derivativesOnRegions : DerivativesOnRegions := by
  intro key
  cases key
  exacts [holds_sin, holds_cos, holds_tan, holds_asin, holds_acos, holds_atan, holds_exp, holds_log,
    holds_sqrt, holds_rootn, holds_abs]

end Kalyx.Proofs.Registry.Derivatives
