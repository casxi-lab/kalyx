module

public import Kalyx.Spec.Encoding.Stepping
public import Kalyx.Proofs.Encoding.CompositeValues
import Kalyx.Proofs.Encoding.StageTables
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: stepping an iterator

What the steps of leaf stages need (`LeafStage.advance`):
* the elements that positions choose come from the sources of the enumeration, and a function
  on the values can be applied before or after the choice;
* a legal state stays legal (`legal_advance`);
* an integer is its own canonical form;
* the count of a range is zero when it has passed its stop, and otherwise one more than the
  count after a step.

What the planned proofs still need belongs here.
-/

namespace Kalyx.Proofs.Encoding.Stepping

open Kalyx.Spec.Encoding
open Kalyx.Proofs.Encoding.Values
open Kalyx.Proofs.Encoding.StageTables
open Kalyx.Proofs.Encoding.CompositeValues

/-! ## What a step keeps -/

private theorem mem_chosen {axes : List (List DataValue)} {ps : List Nat} {v : DataValue}
    (h : v ∈ chosen axes ps) : exists xs, xs ∈ axes /\ v ∈ xs := by
  obtain ⟨p, hp, h⟩ := List.mem_filterMap.mp h
  exact ⟨p.1, (List.of_mem_zip hp).1, List.mem_of_getElem? h⟩

private theorem mem_axes {kind : EnumKind} {sources : List (List DataValue)} {k : Nat}
    {xs : List DataValue} {v : DataValue} (h : xs ∈ kind.axes sources k) (hv : v ∈ xs) :
    xs ∈ sources := by
  cases kind with
  | product => exact h
  | permutation | combination =>
    obtain rfl := List.eq_of_mem_replicate h
    cases sources with
    | nil => cases hv
    | cons xs sources => exact List.mem_cons_self

private theorem legal_advance {s : LeafStage DataValue} (h : s.legal = true) :
    s.advance.2.legal = true := by
  cases s with
  | cursor items index =>
    simp only [LeafStage.advance]
    split
    · next hx => exact decide_eq_true (List.getElem?_eq_some_iff.mp hx).1
    · exact h
  | range next stop step => simp only [LeafStage.advance]; split <;> exact h
  | count | repeats => exact h
  | enumeration kind sources k ps done =>
    cases done with
    | true => exact h
    | false =>
      simp only [LeafStage.legal, Bool.and_eq_true] at h
      obtain ⟨later, ho⟩ := onward_eq_cons h.1.2
      cases later with
      | nil =>
        simp only [LeafStage.advance, ho, List.tail_cons, LeafStage.legal, Bool.and_eq_true]
        exact ⟨h.1, rfl⟩
      | cons next later =>
        simp only [LeafStage.advance, ho, List.tail_cons, LeafStage.legal, Bool.and_eq_true]
        exact ⟨⟨h.1.1, (onward_next ho).1⟩, rfl⟩

private theorem ofInt_canonical (z : Int) :
    (Part1Value.number (RawFraction.mk z 1 Nat.one_pos)).Canonical :=
  Nat.coprime_one_right _

/-! ## Canonical forms -/

private theorem chosen_map (f : DataValue -> DataValue) (kind : EnumKind)
    (sources : List (List DataValue)) (k : Nat) (ps : List Nat) :
    chosen (kind.axes (sources.map fun s => s.map f) k) ps =
      (chosen (kind.axes sources k) ps).map f := by
  have ha : kind.axes (sources.map fun s => s.map f) k =
      (kind.axes sources k).map fun s => s.map f := by
    cases kind <;> cases sources <;> simp [EnumKind.axes]
  rw [ha, chosen, chosen, List.zip_map_left, List.filterMap_map, List.map_filterMap]
  refine congrArg (fun g => List.filterMap g _) (funext fun p => ?_)
  simp

private theorem canonicalize_ofInt (z : Int) : (DataValue.ofInt z).canonicalize = .ofInt z :=
  (canonicalize_atom _).trans
    (congrArg DataValue.atom (part1Value_canonicalize_eq_self _ (ofInt_canonical z)))

/-! ## Forecasts -/

section Ranges

variable {next stop step : Int}

/-- What a range has left, in the direction of its step. -/
private def distance (next stop step : Int) : Int :=
  if 0 < step then stop - next else next - stop

private theorem rangePassed_iff : rangePassed next stop step = true <->
    distance next stop step <= 0 := by
  unfold rangePassed distance
  split <;> rw [decide_eq_true_iff] <;> omega

private theorem distance_add : distance (next + step) stop step =
    distance next stop step - step.natAbs := by
  unfold distance
  split <;> omega

private theorem rangeCount_eq : rangeCount next stop step =
    ((distance next stop step + step.natAbs - 1) / step.natAbs).toNat := rfl

private theorem rangeCount_passed (hs : Ne step 0) (h : rangePassed next stop step = true) :
    rangeCount next stop step = 0 := by
  have ha : 0 < (step.natAbs : Int) := by omega
  have hd := rangePassed_iff.mp h
  rw [rangeCount_eq]
  exact Int.toNat_of_nonpos (Int.le_of_lt_add_one (Int.ediv_lt_of_lt_mul ha (by omega)))

private theorem rangeCount_advance (hs : Ne step 0) (h : Not (rangePassed next stop step = true)) :
    rangeCount next stop step = rangeCount
      (if rangePassed (next + step) stop step then stop else next + step) stop step + 1 := by
  have ha : 0 < (step.natAbs : Int) := by omega
  have hd : 0 < distance next stop step := Int.not_le.mp (mt rangePassed_iff.mpr h)
  have hc : rangeCount next stop step =
      ((distance next stop step - 1) / step.natAbs).toNat + 1 := by
    have h0 := Int.ediv_nonneg (a := distance next stop step - 1) (by omega) (Int.le_of_lt ha)
    rw [rangeCount_eq, show distance next stop step + step.natAbs - 1 =
        distance next stop step - 1 + 1 * step.natAbs by omega,
      Int.add_mul_ediv_right _ _ (Int.ne_of_gt ha)]
    omega
  rw [hc]
  refine congrArg (. + 1) ?_
  split
  · next hp =>
    have hq := rangePassed_iff.mp hp
    rw [distance_add] at hq
    rw [Int.ediv_eq_zero_of_lt (by omega) (by omega), rangeCount_passed hs]
    · rfl
    · exact rangePassed_iff.mpr (by unfold distance; split <;> omega)
  · rw [rangeCount_eq, distance_add, Int.sub_add_cancel]

end Ranges

end Kalyx.Proofs.Encoding.Stepping
