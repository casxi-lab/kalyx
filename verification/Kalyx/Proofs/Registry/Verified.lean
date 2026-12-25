module

public import Kalyx.Statements.Registry.Items
import Kalyx.Proofs.Registry.Analytic
import Kalyx.Proofs.Registry.Cuts
import Kalyx.Proofs.Registry.Derivatives
import Kalyx.Proofs.Registry.Domains
import Kalyx.Proofs.Registry.Functions
import Kalyx.Proofs.Registry.Identities
import Kalyx.Proofs.Registry.Numerical
import Kalyx.Proofs.Registry.Slots
import Kalyx.Proofs.Registry.Symmetries
import Kalyx.Proofs.Registry.Values
import Mathlib.Util.CountHeartbeats

/-!
# Function registry: the verified set

Proves `VerifiedFacts` of `Kalyx.Statements.Registry.Items`. A verified cell is
one of a filled slot other than `expansion` whose label states something, so
each fact of the registry holds by the theorem about its slot, and an identity
by that about the list. The facts of a table are all different when its
identities are, since a label determines its slot; only the numbers of the cells
in each part are found by evaluation. What the set holds of an arbitrary table
is public: the proofs about the rejected registries use it.
-/

namespace Kalyx.Proofs.Registry.Verified

open Kalyx.Spec.Registry Kalyx.Statements.Registry

/-! ## The cells of a part -/

/-- The cells are those of the filled slots. -/
private theorem mem_cells (key : Key) (slot : Slot) :
    (key, slot) ∈ cells ↔ slot ∉ exemptSlots := by
  constructor
  · intro h
    obtain ⟨k, -, h⟩ := List.mem_flatMap.1 h
    obtain ⟨s, hs, he⟩ := List.mem_map.1 h
    cases he
    exact of_decide_eq_true (List.mem_filter.1 hs).2
  · exact fun h => List.mem_flatMap.2 ⟨key, mem_keys key,
      List.mem_map.2 ⟨slot, List.mem_filter.2 ⟨mem_slots slot, decide_eq_true h⟩, rfl⟩⟩

/-- No cell is listed twice. -/
private theorem nodup_cells : cells.Nodup := by
  have h1 : Key.all.Nodup := by decide +kernel
  have h2 : filledSlots.Nodup := Slots.exemptSlotsEmpty.2.1.filter _
  exact h1.product h2

private theorem mem_cellsOf {table : Table} {part : Part} {key : Key} {slot : Slot} :
    (key, slot) ∈ table.cellsOf part ↔ slot ∉ exemptSlots ∧ table.part key slot = part :=
  List.mem_filter.trans (and_congr (mem_cells key slot) decide_eq_true_iff)

private theorem mem_unverifiedSlots (slot : Slot) : slot ∈ unverifiedSlots ↔ slot = .expansion :=
  List.mem_singleton

private theorem part_eq_verified_iff {table : Table} {key : Key} {slot : Slot} :
    table.part key slot = .verified ↔ slot ≠ .expansion ∧ table.silent key slot = false := by
  by_cases h1 : slot = .expansion
  · simp [Table.part, mem_unverifiedSlots, h1]
  · cases h2 : table.silent key slot <;> simp [Table.part, mem_unverifiedSlots, h1, h2]

private theorem part_eq_unverified_iff {table : Table} {key : Key} {slot : Slot} :
    table.part key slot = .unverified ↔ slot = .expansion := by
  by_cases h1 : slot = .expansion
  · simp [Table.part, mem_unverifiedSlots, h1]
  · cases h2 : table.silent key slot <;> simp [Table.part, mem_unverifiedSlots, h1, h2]

/-! ## The facts of a table -/

/-- A label that is none of those that state nothing is not silent. -/
private theorem silent_eq_false {table : Table} {key : Key} {slot : Slot}
    (h : table.label key slot ∉
      [.atZero .noValue, .atOne .noValue, .atMinusOne .noValue, .atUnit .noValue,
        .family .noFamily, .signRule .noSignRule, .principalRange .singleValued,
        .taylorModel .notEligible])
    (h' : ¬(table.label key slot = .quarterTurns QuarterTable.none ∧
      table.label key .family ≠ .family .quarterTurns)) : table.silent key slot = false := by
  unfold Table.silent
  split
  case h_9 entries he =>
    refine Bool.eq_false_iff.2 fun hb => h' ?_
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hb
    exact ⟨he.trans (congrArg Label.quarterTurns (of_decide_eq_true h1)), of_decide_eq_true h2⟩
  case h_10 => rfl
  all_goals
    rename_i he
    exact absurd (by simp [he]) h

/-- In every table, a label of a filled slot other than `expansion` is a fact of
the verified set, unless it states nothing. -/
public theorem cell_mem_facts {table : Table} {key : Key} {slot : Slot} (h1 : slot ∉ exemptSlots)
    (h2 : slot ≠ .expansion)
    (h3 : table.label key slot ∉
      [.atZero .noValue, .atOne .noValue, .atMinusOne .noValue, .atUnit .noValue,
        .family .noFamily, .signRule .noSignRule, .principalRange .singleValued,
        .taylorModel .notEligible])
    (h4 : ¬(table.label key slot = .quarterTurns QuarterTable.none ∧
      table.label key .family ≠ .family .quarterTurns)) :
    .cell key (table.label key slot) ∈ table.facts :=
  List.mem_append_left _ (List.mem_map.2 ⟨(key, slot),
    mem_cellsOf.2 ⟨h1, part_eq_verified_iff.2 ⟨h2, silent_eq_false h3 h4⟩⟩, rfl⟩)

/-- In every table, each identity is a fact of the verified set. -/
public theorem identity_mem_facts {table : Table} {entry : IdentityEntry}
    (h : entry ∈ table.identities) : .identity entry ∈ table.facts :=
  List.mem_append_right _ (List.mem_map_of_mem h)

private theorem slot_label (table : Table) (key : Key) (slot : Slot) :
    (table.label key slot).slot = slot := by
  unfold Table.label
  cases h : (table.items key).find? (·.slot = slot) with
  | none => rfl
  | some l =>
    exact of_decide_eq_true (List.find?_some (p := fun x : Label => decide (x.slot = slot)) h)

/-- The facts of a table are all different when its identities are. -/
private theorem nodup_facts {table : Table} (h : table.identities.Nodup) : table.facts.Nodup := by
  refine List.nodup_append.2 ⟨(nodup_cells.filter _).map fun x y he => ?_,
    h.map fun x y he => Fact.identity.inj he, fun a ha b hb hab => ?_⟩
  · obtain ⟨h1, h2⟩ := Fact.cell.inj he
    exact Prod.ext h1 ((slot_label table x.1 x.2).symm.trans
      ((congrArg Label.slot h2).trans (slot_label table y.1 y.2)))
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hb
    simp at hab

/-! ## The facts of the registry -/

/-- The label of a verified cell holds, by the theorem about its slot. -/
private theorem label_holds {key : Key} {slot : Slot} (h1 : slot ∉ exemptSlots)
    (h2 : slot ≠ .expansion) (h3 : registry.silent key slot = false) :
    (registry.label key slot).Holds key := by
  cases slot
  case domain => exact (Domains.domainsExact key).1
  case support => exact (Domains.domainsExact key).2.1
  case undefinedPoints => exact (Domains.domainsExact key).2.2
  case cut => exact (Cuts.cutsExact key).1
  case closedSide => exact (Cuts.cutsExact key).2.1
  case cutValue => exact (Cuts.cutsExact key).2.2
  case principalRange => exact Values.principalRanges.2 key
  case atZero => exact (Values.pointValues key).1
  case atOne => exact (Values.pointValues key).2.1
  case atMinusOne => exact (Values.pointValues key).2.2.1
  case atUnit => exact (Values.pointValues key).2.2.2.1
  case family => exact (Values.pointValues key).2.2.2.2.1
  case quarterTurns =>
    refine (Values.pointValues key).2.2.2.2.2 ?_
    by_contra! h
    simp [Table.silent, h] at h3
  case period => exact (Symmetries.symmetries key).1
  case parity => exact (Symmetries.symmetries key).2.1
  case signRule => exact (Symmetries.symmetries key).2.2.1
  case conjugation => exact (Symmetries.symmetries key).2.2.2
  case zerosAndPoles => exact (Analytic.zerosAndPoles key).1
  case poleExpansion => exact (Analytic.zerosAndPoles key).2
  case derivative => exact (Derivatives.derivativesOnRegions key).1
  case region => exact (Derivatives.derivativesOnRegions key).2
  case kernel => exact (Numerical.numericalSlots.2.1 key).1
  case requirement => exact (Numerical.numericalSlots.2.1 key).2.1
  case taylorModel => exact (Numerical.numericalSlots.2.1 key).2.2.1
  case binary64 => exact (Numerical.numericalSlots.2.1 key).2.2.2
  case analyticity => exact Analytic.analyticityHolds key
  case inference => exact Slots.inferenceHolds key
  case expansion => exact absurd rfl h2
  all_goals exact absurd (by decide +kernel) h1

private theorem facts_hold : ∀ fact ∈ registry.facts, fact.Holds := by
  intro fact h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨⟨key, slot⟩, hc, rfl⟩ := List.mem_map.1 h
    obtain ⟨h1, h2⟩ := mem_cellsOf.1 hc
    obtain ⟨h3, h4⟩ := part_eq_verified_iff.1 h2
    exact label_holds h1 h3 h4
  · obtain ⟨entry, he, rfl⟩ := List.mem_map.1 h
    exact Identities.identitiesHold.2.1 entry he

/-- Proves `VerifiedFacts`. -/
public theorem verifiedFacts : VerifiedFacts := by
  have hv : (registry.cellsOf .verified).length = 237 := by decide +kernel
  have hi : registry.identities.length = 10 := rfl
  refine ⟨facts_hold, by simp [Table.facts, hv, hi], nodup_facts (by decide +kernel), hi,
    by decide +kernel, mem_cells, hv, by decide +kernel, by decide +kernel, fun key slot => ?_,
    fun _ => ⟨fun _ _ => cell_mem_facts, fun _ => identity_mem_facts⟩⟩
  refine mem_cellsOf.trans ((and_congr_right fun _ => part_eq_unverified_iff).trans
    (and_iff_right_of_imp ?_))
  rintro rfl
  decide +kernel

end Kalyx.Proofs.Registry.Verified
