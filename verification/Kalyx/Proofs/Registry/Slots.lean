module

public import Kalyx.Statements.Registry.Items
import Kalyx.Proofs.Registry.Roots
import Mathlib.Util.CountHeartbeats

/-!
# Function registry: the inference and the exempt slots

Proves `InferenceHolds` and `ExemptSlotsEmpty` of
`Kalyx.Statements.Registry.Items`. The classes of the values follow from the
values at the reals; at a negative real a root is not real from the degree 2,
and its real part is 0 only where `cos (π / d)` is, at the degree 2. That a
record gives every slot once, and `Empty` exactly in the exempt ones, is decided
by evaluation of the items in the order in which every record gives them, so
that no pair of a record and a slot is searched on its own.
-/

namespace Kalyx.Proofs.Registry.Slots

open Kalyx.Spec.Registry Kalyx.Statements.Registry

/-! ## Inference -/

/-- A record with the values of a real function is real-valued. -/
private theorem realValued_holds {key : Key} {F : ℂ → ℝ}
    (hF : ∀ n, Represents (key.fn n) fun u => (F u : ℂ)) : Inference.realValued.Holds key := by
  intro n _ u v h
  rw [hF n u v h, Complex.ofReal_im]

/-- For a degree `d ≥ 1`, the cosine of `π / d` is 0 only at the degree 2. -/
private theorem cos_pi_div_eq_zero_iff {d : ℕ} (hd : 1 ≤ d) :
    Real.cos (Real.pi / d) = 0 ↔ d = 2 := by
  constructor
  · intro h
    by_contra h2
    rcases (show d = 1 ∨ 3 ≤ d by omega) with rfl | h3
    · rw [Nat.cast_one, div_one, Real.cos_pi] at h
      norm_num at h
    · have h4 : (2 : ℝ) < d := by exact_mod_cast h3
      have h5 : 0 < Real.pi / d := div_pos Real.pi_pos (by linarith)
      have h6 : 0 < Real.cos (Real.pi / d) := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos], div_lt_div_of_pos_left Real.pi_pos two_pos h4⟩
      exact h6.ne' h
  · rintro rfl
    rw [Nat.cast_ofNat, Real.cos_pi_div_two]

/-- The classes of the values of the root of a degree `d ≥ 1`. -/
private theorem root_holds {d : ℕ} (hd : 1 ≤ d) :
    (∀ x : ℝ, 0 < x → ∃ y : ℝ, 0 < y ∧ Key.rootn.fn d x = some (y : ℂ)) ∧
      (∀ x : ℝ, 0 ≤ x → ∃ y : ℝ, 0 ≤ y ∧ Key.rootn.fn d x = some (y : ℂ)) ∧
      (∀ u, u ≠ 0 → Key.rootn.fn d u ≠ some 0) ∧
      ∀ x : ℝ, x < 0 → ∃ v, Key.rootn.fn d x = some v ∧
        (d = 1 → v = x) ∧ (2 ≤ d → v.im ≠ 0) ∧ (v.re = 0 ↔ d = 2) := by
  have hr (x : ℝ) (hx : 0 ≤ x) : Key.rootn.fn d x = some ((x ^ (1 / d : ℝ) : ℝ) : ℂ) := by
    rw [fn_rootn, value_rootn hd, root_ofReal_of_nonneg hx]
  refine ⟨fun x hx => ⟨_, Real.rpow_pos_of_pos hx _, hr x hx.le⟩,
    fun x hx => ⟨_, Real.rpow_nonneg hx _, hr x hx⟩, fun u hu h => hu ?_, fun x hx => ?_⟩
  · rw [fn_rootn, value_rootn hd, Option.some_inj] at h
    exact (root_eq_zero_iff hd).1 h
  · have hu := ofReal_mem_negativeReals.2 hx
    refine ⟨root x d, value_rootn hd x, ?_, fun h => (root_im_pos h hu).ne', ?_⟩
    · rintro rfl
      rw [Nat.cast_one, root_degree_one]
    · have h0 : ‖(x : ℂ)‖ ^ (1 / d : ℝ) ≠ 0 :=
        (Real.rpow_pos_of_pos (norm_pos_iff.2 (ne_zero_of_mem_negativeReals hu)) _).ne'
      rw [root_re hu, mul_eq_zero, or_iff_right h0]
      exact cos_pi_div_eq_zero_iff hd

/-- Proves `InferenceHolds`. -/
public theorem inferenceHolds : InferenceHolds := by
  intro key
  cases key
  case sin => exact fun n _ => realOnReals_sin n
  case cos => exact fun n _ => realOnReals_cos n
  case tan => exact fun n _ => realOnReals_tan n
  case asin => exact realValued_holds represents_asin
  case acos => exact realValued_holds represents_acos
  case atan => exact realValued_holds represents_atan
  case exp =>
    refine fun n _ => ⟨fun x => ⟨Real.exp x, Real.exp_pos x, ?_⟩, fun u h => ?_⟩
    · rw [fn_exp, value_exp, Complex.ofReal_exp]
    · rw [fn_exp, value_exp, Option.some_inj] at h
      exact Complex.exp_ne_zero u h
  case log => exact fun _ _ x hx => ⟨Real.log x, value_log_ofReal hx⟩
  case sqrt =>
    refine fun n _ => ⟨2, rfl, ?_⟩
    rw [fn_sqrt_eq_rootn]
    exact root_holds one_le_two
  case rootn => exact fun n hn => ⟨n, rfl, root_holds hn⟩
  case abs =>
    refine fun n _ => ⟨?_, fun u => ⟨‖u‖, rfl, norm_nonneg u, norm_pos_iff.2⟩⟩
    rw [fn_abs, value_abs, norm_zero, Complex.ofReal_zero]

/-! ## Slots -/

/-- Every record gives the slots in one order, the filled ones first. -/
private theorem slots_items (key : Key) :
    (registry.items key).map Label.slot = filledSlots ++ exemptSlots :=
  (by decide +kernel : ∀ k ∈ Key.all,
    (registry.items k).map Label.slot = filledSlots ++ exemptSlots) key (mem_keys key)

/-- Each slot is given once in this order. -/
private theorem countP_slots (slot : Slot) :
    (filledSlots ++ exemptSlots).countP (· = slot) = 1 :=
  (by decide +kernel : ∀ s ∈ Slot.all, (filledSlots ++ exemptSlots).countP (· = s) = 1)
    slot (mem_slots slot)

/-- An item of a record is `Empty` exactly in an exempt slot. -/
private theorem item_eq_empty_iff {key : Key} {l : Label} (h : l ∈ registry.items key) :
    l = .empty l.slot ↔ l.slot ∈ exemptSlots :=
  (by decide +kernel : ∀ k ∈ Key.all, ∀ l ∈ registry.items k,
    l = .empty l.slot ↔ l.slot ∈ exemptSlots) key (mem_keys key) l h

/-- A record has one item in every slot. -/
private theorem length_filter_slot (key : Key) (slot : Slot) :
    ((registry.items key).filter (·.slot = slot)).length = 1 := by
  have h := countP_slots slot
  rw [← slots_items key, List.countP_map, List.countP_eq_length_filter] at h
  exact h

/-- The label of a record in a slot is `Empty` exactly in an exempt slot. -/
private theorem label_eq_empty_iff (key : Key) (slot : Slot) :
    registry.label key slot = .empty slot ↔ slot ∈ exemptSlots := by
  cases h : (registry.items key).find? (·.slot = slot) with
  | none =>
    have h1 := length_filter_slot key slot
    rw [List.filter_eq_nil_iff.2 (List.find?_eq_none.1 h)] at h1
    exact absurd h1 Nat.zero_ne_one
  | some l =>
    have hs : l.slot = slot :=
      of_decide_eq_true (List.find?_some (p := fun x : Label => decide (x.slot = slot)) h)
    rw [Table.label, h, Option.getD_some, ← hs]
    exact item_eq_empty_iff (List.mem_of_find?_eq_some h)

/-- Proves `ExemptSlotsEmpty`. -/
public theorem exemptSlotsEmpty : ExemptSlotsEmpty :=
  ⟨rfl, List.Nodup.of_map Slot.ctorIdx (List.nodup_range (n := 39)), mem_slots, rfl,
    by decide +kernel, length_filter_slot, label_eq_empty_iff⟩

end Kalyx.Proofs.Registry.Slots
