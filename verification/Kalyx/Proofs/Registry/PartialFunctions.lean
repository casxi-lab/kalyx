module

public import Kalyx.Spec.Registry.Semantics
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Util.CountHeartbeats

/-!
# Function registry: partial functions through ordinary ones

The notions of `Kalyx.Spec.Registry.Semantics` are defined from a partial
function `ℂ → Option ℂ`. The lemmas here read them from an ordinary function
`F : ℂ → ℂ` that has the values of the partial one on its domain
(`Represents`), so that the proofs about the records can use the lemmas of
Mathlib about `F`: limits along a set, jumps and the cut; complex and real
derivatives, with the sets on which they exist; and poles.
-/

namespace Kalyx.Proofs.Registry

open Filter Topology
open Kalyx.Spec.Registry

variable {f : ℂ → Option ℂ} {F : ℂ → ℂ}

/-! ## Values -/

/-- `F` has the values of `f` on the domain of `f`. -/
@[expose] public def Represents (f : ℂ → Option ℂ) (F : ℂ → ℂ) : Prop :=
  ∀ u v, f u = some v → v = F u

/-- A function with a value everywhere is represented by its values. -/
public theorem represents_of_forall (h : ∀ u, f u = some (F u)) : Represents f F :=
  fun u _ hv => Option.some_injective _ (hv.symm.trans (h u))

/-- The domain of a function with a value everywhere is the whole plane. -/
public theorem domainOf_eq_univ (h : ∀ u, f u = some (F u)) : domainOf f = Set.univ :=
  Set.eq_univ_of_forall fun u => show (f u).isSome by rw [h u, Option.isSome_some]

/-- In the domain, the value is that of the representative. -/
public theorem Represents.eq_some (hF : Represents f F) {u : ℂ} (hu : (f u).isSome) :
    f u = some (F u) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hu
  rw [hv, hF u v hv]

/-- A value is one in the domain and that of the representative. -/
public theorem Represents.eq_some_iff (hF : Represents f F) {u v : ℂ} :
    f u = some v ↔ (f u).isSome ∧ v = F u :=
  ⟨fun h => ⟨by rw [h, Option.isSome_some], hF u v h⟩, fun h => h.2 ▸ hF.eq_some h.1⟩

/-- In the domain, the completed value is that of the representative. -/
private theorem Represents.getD_eq (hF : Represents f F) {u : ℂ} (hu : (f u).isSome) (c : ℂ) :
    (f u).getD c = F u := by
  rw [hF.eq_some hu, Option.getD_some]

/-! ## Limits, jumps and the cut -/

/-- A limit of `f` along `s` is one of the representative along the points of
`s` in the domain. -/
private theorem Represents.tendsWithin_iff (hF : Represents f F) {s : Set ℂ} {u v : ℂ} :
    TendsWithin f s u v ↔ Tendsto F (𝓝[s ∩ domainOf f] u) (𝓝 v) := by
  constructor
  · intro h
    refine (h.mono_left (nhdsWithin_mono u Set.inter_subset_left)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hF.getD_eq hz.2 v
  · intro h
    refine tendsto_iff_forall_eventually_mem.2 fun U hU => ?_
    have h1 := eventually_nhdsWithin_iff.1 (tendsto_iff_forall_eventually_mem.1 h U hU)
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with z hz hs
    cases hv : f z with
    | none => exact mem_of_mem_nhds hU
    | some w =>
      rw [Option.getD_some, hF z w hv]
      exact hz ⟨hs, show (f z).isSome by rw [hv, Option.isSome_some]⟩

/-- A limit of the representative along `s` is one of `f`. -/
public theorem Represents.tendsWithin (hF : Represents f F) {s : Set ℂ} {u v : ℂ}
    (h : Tendsto F (𝓝[s] u) (𝓝 v)) : TendsWithin f s u v :=
  hF.tendsWithin_iff.2 (h.mono_left (nhdsWithin_mono u Set.inter_subset_left))

/-- Where the representative is continuous, the value of `f` is its limit along
every set. -/
public theorem Represents.tendsWithin_of_continuousAt (hF : Represents f F) (s : Set ℂ) {u v : ℂ}
    (hc : ContinuousAt F u) (hv : f u = some v) : TendsWithin f s u v :=
  hF.tendsWithin (hF u v hv ▸ hc.tendsto.mono_left nhdsWithin_le_nhds)

/-- The jumps are the points of the domain at which the representative is not
continuous within the domain. -/
public theorem Represents.mem_jumps_iff (hF : Represents f F) {u : ℂ} :
    u ∈ jumps f ↔ u ∈ domainOf f ∧ ¬ContinuousWithinAt F (domainOf f) u := by
  constructor
  · rintro ⟨v, hv, h⟩
    refine ⟨show (f u).isSome by rw [hv, Option.isSome_some], fun hc => h ?_⟩
    rw [hF.tendsWithin_iff, Set.univ_inter, hF u v hv]
    exact hc
  · rintro ⟨hd, h⟩
    refine ⟨F u, hF.eq_some hd, fun ht => h ?_⟩
    rw [hF.tendsWithin_iff, Set.univ_inter] at ht
    exact ht

/-- A point at which the representative is continuous is no jump. -/
public theorem Represents.notMem_jumps (hF : Represents f F) {u : ℂ} (hc : ContinuousAt F u) :
    u ∉ jumps f :=
  fun h => (hF.mem_jumps_iff.1 h).2 hc.continuousWithinAt

/-- A function with a representative that is continuous on the domain has no
jump. -/
public theorem Represents.jumps_eq_empty (hF : Represents f F)
    (hc : ContinuousOn F (domainOf f)) : jumps f = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun u h =>
    (hF.mem_jumps_iff.1 h).2 (hc u (hF.mem_jumps_iff.1 h).1)

/-- A point near which `f` is defined is a jump, when the representative has
along some set another limit than its value. -/
public theorem Represents.mem_jumps (hF : Represents f F) {u w : ℂ} {s : Set ℂ} [NeBot (𝓝[s] u)]
    (hd : ∀ᶠ z in 𝓝 u, (f z).isSome) (hw : Tendsto F (𝓝[s] u) (𝓝 w)) (hne : F u ≠ w) :
    u ∈ jumps f := by
  refine hF.mem_jumps_iff.2 ⟨hd.self_of_nhds, fun hc => hne ?_⟩
  exact tendsto_nhds_unique ((hc.continuousAt hd).tendsto.mono_left nhdsWithin_le_nhds) hw

/-- Without a jump the cut is empty. -/
public theorem cutOf_eq_empty (h : jumps f = ∅) : cutOf f = ∅ := by rw [cutOf, h, closure_empty]

/-! ## Derivatives -/

/-- `f` is defined near a point at which it has a complex derivative. -/
private theorem eventually_isSome_of_hasComplexDeriv {u d : ℂ} (h : HasComplexDeriv f u d) :
    ∀ᶠ z in 𝓝 u, (f z).isSome := by
  obtain ⟨G, hG, -⟩ := h
  filter_upwards [hG] with z hz
  rw [hz, Option.isSome_some]

/-- `f` is defined at the reals near one at which it has a real derivative. -/
public theorem eventually_isSome_of_hasRealDeriv {x : ℝ} {d : ℂ} (h : HasRealDeriv f x d) :
    ∀ᶠ t : ℝ in 𝓝 x, (f t).isSome := by
  obtain ⟨G, hG, -⟩ := h
  filter_upwards [hG] with t ht
  rw [ht, Option.isSome_some]

/-- The complex derivatives of `f` are those of the representative at the
points near which `f` is defined. -/
public theorem Represents.hasComplexDeriv_iff (hF : Represents f F) {u d : ℂ} :
    HasComplexDeriv f u d ↔ (∀ᶠ z in 𝓝 u, (f z).isSome) ∧ HasDerivAt F d u := by
  constructor
  · intro h
    refine ⟨eventually_isSome_of_hasComplexDeriv h, ?_⟩
    obtain ⟨G, hG, hd⟩ := h
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hG] with z hz
    exact (hF z _ hz).symm
  · rintro ⟨hs, hd⟩
    exact ⟨F, hs.mono fun z hz => hF.eq_some hz, hd⟩

/-- The real derivatives of `f` are those of a function `G` with the values of
`f` at the reals, at the points near which `f` is defined. -/
public theorem hasRealDeriv_iff_of_real {G : ℝ → ℂ} (hG : ∀ (t : ℝ) v, f t = some v → v = G t)
    {x : ℝ} {d : ℂ} :
    HasRealDeriv f x d ↔ (∀ᶠ t : ℝ in 𝓝 x, (f t).isSome) ∧ HasDerivAt G d x := by
  constructor
  · intro h
    refine ⟨eventually_isSome_of_hasRealDeriv h, ?_⟩
    obtain ⟨H, hH, hd⟩ := h
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hH] with t ht
    exact (hG t _ ht).symm
  · rintro ⟨hs, hd⟩
    refine ⟨G, hs.mono fun t ht => ?_, hd⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ht
    rw [hv, hG t v hv]

/-- The real derivatives of `f` are those of the representative at the reals
near which `f` is defined. -/
public theorem Represents.hasRealDeriv_iff (hF : Represents f F) {x : ℝ} {d : ℂ} :
    HasRealDeriv f x d ↔
      (∀ᶠ t : ℝ in 𝓝 x, (f t).isSome) ∧ HasDerivAt (fun t : ℝ => F t) d x :=
  hasRealDeriv_iff_of_real fun t v h => hF t v h

/-- The points with a complex derivative, read from the representative. -/
public theorem Represents.mem_complexSet_iff (hF : Represents f F) {u : ℂ} :
    u ∈ complexSet f ↔ (∀ᶠ z in 𝓝 u, (f z).isSome) ∧ DifferentiableAt ℂ F u := by
  constructor
  · rintro ⟨d, h⟩
    exact ⟨(hF.hasComplexDeriv_iff.1 h).1, (hF.hasComplexDeriv_iff.1 h).2.differentiableAt⟩
  · rintro ⟨hs, h⟩
    exact ⟨_, hF.hasComplexDeriv_iff.2 ⟨hs, h.hasDerivAt⟩⟩

/-- The reals with a real derivative, read from the representative. -/
public theorem Represents.mem_realSet_iff (hF : Represents f F) {x : ℝ} :
    x ∈ realSet f ↔
      (∀ᶠ t : ℝ in 𝓝 x, (f t).isSome) ∧ DifferentiableAt ℝ (fun t : ℝ => F t) x := by
  constructor
  · rintro ⟨d, h⟩
    exact ⟨(hF.hasRealDeriv_iff.1 h).1, (hF.hasRealDeriv_iff.1 h).2.differentiableAt⟩
  · rintro ⟨hs, h⟩
    exact ⟨_, hF.hasRealDeriv_iff.2 ⟨hs, h.hasDerivAt⟩⟩

/-- A complex derivative is the only one. -/
public theorem hasComplexDeriv_unique {u d e : ℂ} (h : HasComplexDeriv f u d)
    (h' : HasComplexDeriv f u e) : d = e := by
  obtain ⟨G, hG, hd⟩ := h
  obtain ⟨H, hH, he⟩ := h'
  refine hd.unique (he.congr_of_eventuallyEq ?_)
  filter_upwards [hG, hH] with z h1 h2
  exact Option.some_injective _ (h1.symm.trans h2)

/-- A real derivative is the only one. -/
public theorem hasRealDeriv_unique {x : ℝ} {d e : ℂ} (h : HasRealDeriv f x d)
    (h' : HasRealDeriv f x e) : d = e := by
  obtain ⟨G, hG, hd⟩ := h
  obtain ⟨H, hH, he⟩ := h'
  refine hd.unique (he.congr_of_eventuallyEq ?_)
  filter_upwards [hG, hH] with t h1 h2
  exact Option.some_injective _ (h1.symm.trans h2)

/-- A complex derivative at a real is the derivative along the real line. -/
public theorem hasRealDeriv_of_hasComplexDeriv {x : ℝ} {d : ℂ} (h : HasComplexDeriv f x d) :
    HasRealDeriv f x d := by
  obtain ⟨G, hG, hd⟩ := h
  exact ⟨fun t => G t, (Complex.continuous_ofReal.tendsto x).eventually hG, hd.comp_ofReal⟩

/-- A point with a complex derivative is in the domain and no jump. -/
public theorem complexSet_subset : complexSet f ⊆ domainOf f \ jumps f := by
  rintro u ⟨d, h⟩
  refine ⟨(eventually_isSome_of_hasComplexDeriv h).self_of_nhds, ?_⟩
  obtain ⟨G, hG, hd⟩ := h
  rintro ⟨v, hv, hj⟩
  obtain rfl : v = G u := Option.some_injective _ (hv.symm.trans hG.self_of_nhds)
  refine hj (Tendsto.congr' ?_ (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  filter_upwards [nhdsWithin_le_nhds hG] with z hz
  rw [hz, Option.getD_some]

/-- A real with a derivative along the real line is in the domain. -/
public theorem isSome_of_mem_realSet {x : ℝ} (h : x ∈ realSet f) : (f x).isSome := by
  obtain ⟨d, h⟩ := h
  exact (eventually_isSome_of_hasRealDeriv h).self_of_nhds

/-- A function that is defined only at reals has no complex derivative. -/
public theorem complexSet_eq_empty (h : ∀ u, (f u).isSome → u.im = 0) : complexSet f = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro u ⟨d, hd⟩
  have hs := eventually_isSome_of_hasComplexDeriv hd
  have hc : Continuous fun t : ℝ => u + t * Complex.I := by fun_prop
  have ht : Tendsto (fun t : ℝ => u + t * Complex.I) (𝓝[≠] 0) (𝓝 u) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, h1, h2⟩ := ((ht.eventually hs).and self_mem_nhdsWithin).exists
  have h3 : t = 0 := by simpa [h u hs.self_of_nhds] using h _ h1
  exact h2 h3

/-! ## Poles -/

/-- A pole of the representative is one of `f`, when `f` has a complex
derivative at the other points near it. -/
public theorem Represents.isPole (hF : Represents f F) {p : ℂ}
    (hd : ∀ᶠ z in 𝓝[≠] p, z ∈ complexSet f)
    (h : Tendsto (fun z => ‖F z‖) (𝓝[≠] p) atTop) : IsPole f p := by
  refine ⟨hd, h.congr' ?_⟩
  filter_upwards [hd] with z hz
  rw [hF.getD_eq (complexSet_subset hz).1]

/-- The limit that makes a pole simple, read from the representative. -/
public theorem Represents.hasSimpleLimit (hF : Represents f F) {p c : ℂ}
    (hd : ∀ᶠ z in 𝓝[≠] p, (f z).isSome) (hc : c ≠ 0)
    (h : Tendsto (fun z => (z - p) * F z) (𝓝[≠] p) (𝓝 c)) : HasSimpleLimit f p := by
  refine ⟨c, hc, h.congr' ?_⟩
  filter_upwards [hd] with z hz
  rw [hF.getD_eq hz]

/-- A point at which the representative is continuous is no pole. -/
public theorem Represents.not_isPole (hF : Represents f F) {p : ℂ} (hc : ContinuousAt F p) :
    ¬IsPole f p := by
  rintro ⟨-, ht⟩
  have hb : ∀ᶠ z in 𝓝[≠] p, ‖F z‖ < ‖F p‖ + 1 :=
    nhdsWithin_le_nhds (hc.norm.tendsto.eventually_lt_const (lt_add_one _))
  obtain ⟨z, h1, h2⟩ := (hb.and (ht.eventually_ge_atTop (‖F p‖ + 1))).exists
  cases hv : f z with
  | none =>
    rw [hv, Option.getD_none, norm_zero] at h2
    linarith [norm_nonneg (F p)]
  | some v =>
    rw [hv, Option.getD_some, hF z v hv] at h2
    linarith

/-- A point is no pole when arbitrarily near it there are others without a
complex derivative. -/
public theorem not_isPole_of_frequently {p : ℂ} (h : ∃ᶠ z in 𝓝[≠] p, z ∉ complexSet f) :
    ¬IsPole f p :=
  fun hp => h (hp.1.mono fun _ hz hn => hn hz)

/-- A function without a complex derivative anywhere has no pole. -/
public theorem not_isPole_of_complexSet_eq_empty (h : complexSet f = ∅) (p : ℂ) : ¬IsPole f p := by
  refine not_isPole_of_frequently (Eventually.frequently (Eventually.of_forall fun z => ?_))
  rw [h]
  exact Set.notMem_empty z

end Kalyx.Proofs.Registry
