module

public import Kalyx.Statements.Registry.Items
import Kalyx.Proofs.Registry.Roots
import Mathlib.Util.CountHeartbeats

/-!
# Function registry: the cuts

Proves `CutsExact` of `Kalyx.Statements.Registry.Items`, record by record. A
record that is continuous on its domain has no jump, and holds the three labels
`NoCut` (`noCut_of`). The jumps of `log` and of the roots are the negative reals,
by `Kalyx.Proofs.Registry.NegativeAxis` and `Kalyx.Proofs.Registry.Roots`; what
their labels state of the values on the cut follows from the limits of the
logarithm and of the root from both sides (`above_of`, `value_of`). `sqrt` is
`rootn` at the degree 2.
-/

namespace Kalyx.Proofs.Registry.Cuts

open Filter Topology
open Kalyx.Spec.Registry Kalyx.Statements.Registry

/-! ## Records without a cut -/

private theorem noCut_of {key : Key} (h : ∀ n, jumps (key.fn n) = ∅) :
    Cut.noCut.Holds key ∧ ClosedSide.noCut.Holds key ∧ CutValue.noCut.Holds key :=
  ⟨fun n _ => h n, fun n _ => h n, fun n _ => h n⟩

/-- The case of a record on the reals, with the real function `g`. -/
private theorem real_noCut {key : Key} (g : ℝ → ℝ)
    (hF : ∀ n, Represents (key.fn n) fun u => ((g u.re : ℝ) : ℂ)) (hg : Continuous g) :
    Cut.noCut.Holds key ∧ ClosedSide.noCut.Holds key ∧ CutValue.noCut.Holds key :=
  noCut_of fun n => (hF n).jumps_eq_empty
    (Complex.continuous_ofReal.comp (hg.comp Complex.continuous_re)).continuousOn

/-! ## Values on the cut -/

/-- What the label `Above` states of a function with the representative `F` and
jumps at the negative reals: `F` tends to its value from above and to the
conjugate of that value, which is not real, from below, and is continuous at 0
if `f` is defined there. -/
private theorem above_of {f : ℂ → Option ℂ} {F : ℂ → ℂ} (hF : Represents f F)
    (hj : jumps f = negativeReals) (h0 : ∀ v, f 0 = some v → ContinuousAt F 0)
    (hu : ∀ u ∈ negativeReals, Tendsto F (𝓝[upperSide] u) (𝓝 (F u)))
    (hl : ∀ u ∈ negativeReals, Tendsto F (𝓝[lowerSide] u) (𝓝 (starRingEnd ℂ (F u))))
    (hi : ∀ u ∈ negativeReals, (F u).im ≠ 0) :
    (∀ u ∈ cutOf f, ∀ v, f u = some v → TendsWithin f upperSide u v) ∧
      ∀ u ∈ jumps f, ∃ w, TendsWithin f lowerSide u w ∧ f u ≠ some w := by
  constructor
  · intro u h v hv
    rw [cutOf_eq_nonpositiveReals hj, mem_nonpositiveReals_iff] at h
    rcases h with rfl | h
    · exact hF.tendsWithin_of_continuousAt upperSide (h0 v hv) hv
    · rw [hF u v hv]
      exact hF.tendsWithin (hu u h)
  · intro u h
    rw [hj] at h
    exact ⟨starRingEnd ℂ (F u), hF.tendsWithin (hl u h), fun e => ne_conj (hi u h) (hF u _ e).symm⟩

/-- The value at a jump, with its limit from above. -/
private theorem value_of {f : ℂ → Option ℂ} {F : ℂ → ℂ} (hF : Represents f F)
    (hj : jumps f = negativeReals)
    (hu : ∀ u ∈ negativeReals, Tendsto F (𝓝[upperSide] u) (𝓝 (F u))) {u : ℂ} (h : u ∈ jumps f) :
    u ∈ negativeReals ∧ f u = some (F u) ∧ TendsWithin f upperSide u (F u) := by
  have h1 := hF.eq_some (hF.mem_jumps_iff.1 h).1
  rw [hj] at h
  exact ⟨h, h1, hF.tendsWithin (hu u h)⟩

private theorem log_cuts :
    Cut.logarithm.Holds .log ∧ ClosedSide.above.Holds .log ∧ CutValue.logarithm.Holds .log := by
  refine ⟨fun n _ => ⟨jumps_log n, cutOf_log n, value_log_zero⟩, ⟨hasJump_log, fun n _ => ?_⟩,
    ⟨hasJump_log, fun n _ u hu => ?_⟩⟩
  · refine above_of (represents_log n) (jumps_log n) (fun v hv => ?_)
      (fun _ h => tendsto_log_upperSide h) (fun _ h => tendsto_log_lowerSide h)
      fun _ h => (log_im_of_mem_negativeReals h).trans_ne Real.pi_ne_zero
    exact absurd (value_log_zero.symm.trans hv).symm (Option.some_ne_none v)
  · obtain ⟨h1, h2, h3⟩ := value_of (represents_log n) (jumps_log n)
      (fun _ h => tendsto_log_upperSide h) hu
    exact ⟨Complex.log u, congrArg some (log_of_mem_negativeReals h1).symm, h2, h3⟩

variable {d : ℕ}

/-- From the degree 2 the cut of `rootn` is that of the label `Root`. -/
private theorem root_cut (hd : 2 ≤ d) : Cut.root.HoldsFor (Key.rootn.fn d) := by
  have h1 : 1 ≤ d := one_le_two.trans hd
  have h0 : Key.rootn.fn d 0 = some 0 :=
    (value_rootn h1 0).trans (congrArg some (root_zero h1))
  exact ⟨jumps_rootn hd, cutOf_rootn hd, h0,
    (represents_rootn h1).tendsWithin_of_continuousAt Set.univ (continuousAt_root_zero h1) h0⟩

private theorem root_above (hd : 2 ≤ d) :
    (∀ u ∈ cutOf (Key.rootn.fn d), ∀ v, Key.rootn.fn d u = some v →
      TendsWithin (Key.rootn.fn d) upperSide u v) ∧
      ∀ u ∈ jumps (Key.rootn.fn d), ∃ w, TendsWithin (Key.rootn.fn d) lowerSide u w ∧
        Key.rootn.fn d u ≠ some w := by
  have h1 : 1 ≤ d := one_le_two.trans hd
  exact above_of (represents_rootn h1) (jumps_rootn hd) (fun _ _ => continuousAt_root_zero h1)
    (fun _ h => tendsto_root_upperSide h d) (fun _ h => tendsto_root_lowerSide h d)
    fun _ h => (root_im_pos hd h).ne'

private theorem root_value (hd : 2 ≤ d) {u : ℂ} (hu : u ∈ jumps (Key.rootn.fn d)) :
    ∃ v, CutValue.root.formula (some d) u = some v ∧ Key.rootn.fn d u = some v ∧
      TendsWithin (Key.rootn.fn d) upperSide u v := by
  obtain ⟨h1, h2, h3⟩ := value_of (represents_rootn (one_le_two.trans hd)) (jumps_rootn hd)
    (fun _ h => tendsto_root_upperSide h d) hu
  exact ⟨root u d, congrArg some (root_of_mem_negativeReals h1 d).symm, h2, h3⟩

private theorem sqrt_cuts :
    Cut.root.Holds .sqrt ∧ ClosedSide.above.Holds .sqrt ∧ CutValue.root.Holds .sqrt := by
  refine ⟨fun _ _ => ?_, ⟨hasJump_sqrt, every_sqrt.2 (root_above le_rfl)⟩,
    ⟨hasJump_sqrt, fun _ _ _ hu => ?_⟩⟩
  · rw [fn_sqrt_eq_rootn]
    exact root_cut le_rfl
  · rw [fn_sqrt_eq_rootn] at hu ⊢
    exact root_value le_rfl hu

/-- At the degree 1 `rootn` is the identity, without a jump. -/
private theorem rootn_cuts : Cut.rootFromDegreeTwo.Holds .rootn ∧ ClosedSide.above.Holds .rootn ∧
    CutValue.root.Holds .rootn := by
  refine ⟨fun n hn => ?_, ⟨hasJump_rootn, fun _ hn => ?_⟩, ⟨hasJump_rootn, fun _ hn u hu => ?_⟩⟩
  · rcases hn.eq_or_lt with rfl | h
    · exact jumps_rootn_one
    · have hr : Cut.rootFromDegreeTwo.atDegree n = .root := ite_eq_right (by omega)
      rw [hr]
      exact root_cut h
  · rcases hn.eq_or_lt with rfl | h
    · refine ⟨fun u hu => ?_, fun u hu => ?_⟩
      · rw [cutOf_rootn_one] at hu
        exact absurd hu (Set.notMem_empty u)
      · rw [jumps_rootn_one] at hu
        exact absurd hu (Set.notMem_empty u)
    · exact root_above h
  · rcases hn.eq_or_lt with rfl | h
    · rw [jumps_rootn_one] at hu
      exact absurd hu (Set.notMem_empty u)
    · exact root_value h hu

/-! ## The statement -/

/-- Proves `CutsExact`. -/
public theorem cutsExact : CutsExact := by
  intro key
  cases key with
  | sin =>
    exact noCut_of fun n => (represents_sin n).jumps_eq_empty Complex.continuous_sin.continuousOn
  | cos =>
    exact noCut_of fun n => (represents_cos n).jumps_eq_empty Complex.continuous_cos.continuousOn
  | tan =>
    refine noCut_of fun n => (represents_tan n).jumps_eq_empty ?_
    rw [domainOf_tan]
    exact Complex.continuousOn_tan
  | asin => exact real_noCut Real.arcsin represents_asin Real.continuous_arcsin
  | acos => exact real_noCut Real.arccos represents_acos Real.continuous_arccos
  | atan => exact real_noCut Real.arctan represents_atan Real.continuous_arctan
  | exp =>
    exact noCut_of fun n => (represents_exp n).jumps_eq_empty Complex.continuous_exp.continuousOn
  | log => exact log_cuts
  | sqrt => exact sqrt_cuts
  | rootn => exact rootn_cuts
  | abs =>
    exact noCut_of fun n => (represents_abs n).jumps_eq_empty
      (Complex.continuous_ofReal.comp continuous_norm).continuousOn

end Kalyx.Proofs.Registry.Cuts
