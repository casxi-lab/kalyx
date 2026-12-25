module

public import Kalyx.Statements.Registry.Items
import Kalyx.Proofs.Registry.Domains
import Kalyx.Proofs.Registry.NegativeAxis
import Mathlib.Util.CountHeartbeats

/-!
# Function registry: the numerical slots

Proves `NumericalSlots` of `Kalyx.Statements.Registry.Items`. The four slots as
a table, and which records need a real enclosure or are eligible, are decided by
evaluation. The kernels and the binary64 entries name the record itself, but
that the kernel of `sqrt` is a root of the degree 2. The requirement follows
from the support of the record, and the eligible records are `sin`, `cos`, `exp`
and `log`, whose derivatives are constant multiples of each other or of the
reciprocal, that of `log` also at the negative reals.
-/

namespace Kalyx.Proofs.Registry.Numerical

open Kalyx.Spec.Registry Kalyx.Statements.Registry
open Kalyx.Spec.Terms (zpowMeaning)

/-! ## Kernels, requirements and binary64 entries -/

/-- The kernel of a record encloses its function. -/
private theorem kernel_holds (key : Key) : (registry.label key .kernel).Holds key := by
  cases key
  case sqrt => exact fun n _ u => congrFun (fn_sqrt_eq_rootn n) u
  all_goals exact fun _ _ _ => rfl

/-- A record with a value at every operand that is not real has one at `i`. -/
private theorem noRequirement_holds {key : Key} (h : Support.complex.Holds key) :
    Requirement.noRequirement.Holds key := by
  intro n hn
  have hI : Complex.I.im ≠ 0 := by
    rw [Complex.I_im]
    exact one_ne_zero
  exact ⟨Complex.I, hI, h n hn _ hI⟩

/-- A record with real arguments only has a real operand wherever it has a
value. -/
private theorem realEnclosure_holds {key : Key} (h : Support.real.Holds key) :
    Requirement.realEnclosure.Holds key := by
  intro n hn u hu
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hu
  exact (h n hn u v hv).1

/-- The requirement of a record on its operand holds, by its support. -/
private theorem requirement_holds (key : Key) : (registry.label key .requirement).Holds key := by
  have h := (Domains.domainsExact key).2.1
  cases key
  case asin | acos | atan => exact realEnclosure_holds h
  all_goals exact noRequirement_holds h

/-- The binary64 entry of a record computes its function. -/
private theorem binary64_holds (key : Key) : (registry.label key .binary64).Holds key := by
  cases key <;> exact fun _ _ _ _ => Iff.rfl

/-! ## Eligible records -/

/-- The records that are eligible for Taylor models. -/
private def eligible : List Key := [.sin, .cos, .exp, .log]

/-- A record whose complex derivative is everywhere a constant times a record of
the list has a rule in the list. -/
private theorem hasRuleIn_of_key {key k : Key} (hk : k ∈ eligible) (c : ℂ) {F : ℂ → ℂ}
    (hF : ∀ n u, k.fn n u = some (F u)) (hd : ∀ n u, HasComplexDeriv (key.fn n) u (c * F u)) :
    key.HasRuleIn eligible := by
  refine fun n _ => ⟨c, k.fn n, .inl ⟨k, hk, rfl⟩, fun x _ =>
    ⟨c * F x, hasRealDeriv_of_hasComplexDeriv (hd n x), ?_⟩⟩
  rw [hF, Option.map_some]

/-- The derivative of `log` along the real line is the power -1 of the operand. -/
private theorem hasRuleIn_log : Key.log.HasRuleIn eligible := by
  refine fun n _ => ⟨1, (zpowMeaning · (-1)), .inr ⟨-1, rfl⟩, fun x hx => ?_⟩
  have h0 : (x : ℂ) ≠ 0 := isSome_log.1 hx
  refine ⟨(x : ℂ)⁻¹, hasRealDeriv_log n (Complex.ofReal_ne_zero.1 h0), ?_⟩
  have h1 : ¬((x : ℂ) = 0 ∧ (-1 : ℤ) < 0) := fun h => h0 h.1
  change (zpowMeaning (x : ℂ) (-1)).map (1 * ·) = some (x : ℂ)⁻¹
  rw [zpowMeaning, ite_eq_right h1, Option.map_some, one_mul, zpow_neg_one]

/-- Each of the eligible records has a rule among them. -/
private theorem hasRuleIn_eligible : ∀ key ∈ eligible, key.HasRuleIn eligible := by
  intro key hk
  simp only [eligible, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · refine hasRuleIn_of_key (k := .cos) (by decide) 1 (fun _ => value_cos) fun n u => ?_
    rw [one_mul]
    exact hasComplexDeriv_sin n u
  · refine hasRuleIn_of_key (k := .sin) (by decide) (-1) (fun _ => value_sin) fun n u => ?_
    rw [neg_one_mul]
    exact hasComplexDeriv_cos n u
  · refine hasRuleIn_of_key (k := .exp) (by decide) 1 (fun _ => value_exp) fun n u => ?_
    rw [one_mul]
    exact hasComplexDeriv_exp n u
  · exact hasRuleIn_log

/-- The label of the eligibility of a record holds. -/
private theorem taylorModel_holds (key : Key) : (registry.label key .taylorModel).Holds key := by
  cases key
  case sin | cos | exp | log => exact ⟨eligible, by decide, hasRuleIn_eligible⟩
  all_goals exact trivial

/-- The records with the label `Eligible` are these four. -/
private theorem filter_eligible :
    (Key.all.filter fun k => registry.label k .taylorModel = .taylorModel .eligible) =
      eligible := by decide +kernel

/-! ## The statement -/

/-- Proves `NumericalSlots`. -/
public theorem numericalSlots : NumericalSlots := by
  refine ⟨by decide +kernel, fun key => ⟨kernel_holds key, requirement_holds key,
    taylorModel_holds key, binary64_holds key⟩, fun key => ?_, fun key h => ?_⟩
  · exact (by decide +kernel : ∀ k ∈ Key.all,
      registry.label k .requirement = .requirement .realEnclosure ↔
        registry.label k .support = .support .real) key (mem_keys key)
  · have hk : key ∈ eligible := by
      rw [← filter_eligible]
      exact List.mem_filter.2 ⟨mem_keys key, decide_eq_true h⟩
    rw [filter_eligible]
    exact hasRuleIn_eligible key hk

end Kalyx.Proofs.Registry.Numerical
