module

public import Kalyx.Spec.Encoding.Stepping
public import Kalyx.Proofs.Encoding.CompositeValues
import Kalyx.Proofs.Encoding.StageTables
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: stepping an iterator

What one step does to the state of a tree of stages (`Stage.advance`), whatever the user
functions in it give (`Applying`): it keeps the conditions on values when their results meet
them, it does the same before and after canonicalization when these results do, and it takes
one value off a forecast that is known exactly when it yields. From these follow the same facts
for any number of steps, and what a forecast says of the values that an iterator yields.
-/

namespace Kalyx.Proofs.Encoding.Stepping

open Kalyx.Spec.Encoding
open Kalyx.Proofs.Encoding.Values
open Kalyx.Proofs.Encoding.StageTables
open Kalyx.Proofs.Encoding.CompositeValues

/-! ## What a step keeps -/

/-- A step keeps a property of values, and yields values that have it. -/
@[expose] public def Keeps (apply : Applying) (P : DataValue -> Prop) (s : Stage DataValue) :
    Prop :=
  P (.iterator s) -> P (.iterator (s.advance apply).2) /\
    forall v, (s.advance apply).1 = .yields v -> P v

/-- The results of user functions have a property that the function and its argument have. -/
@[expose] public def Applies (apply : Applying) (P : DataValue -> Prop) : Prop :=
  forall (f : Func DataValue) (v w : DataValue), P (.function f) -> P v -> apply f v = some w -> P w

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

/-- A step keeps every condition that all integers meet, when a step of a leaf stage and the
results of the functions do. -/
private theorem keeps_on {C : Cond} (hi : forall z, C.On (.ofInt z))
    (hz : forall z, C.field (.integer z))
    (hl : forall s : LeafStage DataValue, C.leaf s = true -> C.leaf s.advance.2 = true)
    {apply : Applying} (ha : Applies apply C.On) (s : Stage DataValue) : Keeps apply C.On s := by
  induction s with
  | leaf s =>
    intro h
    obtain ⟨h, _, hv⟩ := (on_leaf C s).mp h
    suffices hs : (forall v, v ∈ s.advance.2.held .list -> C.On v) /\
        forall v, s.advance.1 = .yields v -> C.On v from
      ⟨(on_leaf C _).mpr ⟨hl s h, fun z _ => hz z, hs.1⟩, hs.2⟩
    cases s with
    | cursor items index =>
      simp only [LeafStage.advance]
      split
      · next v hx =>
        refine ⟨hv, fun w hw => ?_⟩
        cases hw
        exact (on_list C items).mp (hv _ List.mem_cons_self) _ (List.mem_of_getElem? hx)
      · exact ⟨hv, fun _ h => by cases h⟩
    | range next stop step =>
      simp only [LeafStage.advance]
      split
      · exact ⟨hv, fun _ h => by cases h⟩
      · exact ⟨hv, fun w hw => by cases hw; exact hi next⟩
    | count next step => exact ⟨hv, fun w hw => by cases hw; exact hi next⟩
    | repeats v => exact ⟨hv, fun w hw => by cases hw; exact hv _ List.mem_cons_self⟩
    | enumeration kind sources k ps done =>
      cases done with
      | true => exact ⟨hv, fun _ h => by cases h⟩
      | false =>
        refine ⟨by simp only [LeafStage.advance]; split <;> exact hv, fun w hw => ?_⟩
        cases hw
        refine (on_tuple C _).mpr fun v h => ?_
        obtain ⟨xs, hx, h⟩ := mem_chosen h
        exact (on_list C xs).mp (hv _ (List.mem_map_of_mem (mem_axes hx h))) v h
  | zip l r p ihl ihr =>
    intro h
    have h := (on_zip C l r p).mp h
    cases p with
    | none =>
      have hs := ihl h.1
      rcases ho : l.advance apply with ⟨v | _ | _ | _, l'⟩ <;> rw [ho] at hs <;>
        simp only [Stage.advance, ho]
      · exact ⟨(on_zip C ..).mpr ⟨hs.1, h.2.1, List.forall_mem_singleton.mpr (hs.2 v rfl)⟩,
          fun _ h => by cases h⟩
      · exact ⟨(on_zip C ..).mpr ⟨hs.1, h.2⟩, fun _ h => by cases h⟩
      · exact ⟨(on_zip C ..).mpr ⟨hs.1, h.2⟩, fun _ h => by cases h⟩
      · exact ⟨(on_zip C ..).mpr ⟨hs.1, h.2⟩, fun _ h => by cases h⟩
    | some v =>
      have hs := ihr h.2.1
      rcases ho : r.advance apply with ⟨w | _ | _ | _, r'⟩ <;> rw [ho] at hs <;>
        simp only [Stage.advance, ho]
      · refine ⟨(on_zip C ..).mpr ⟨h.1, hs.1, fun _ h => by cases h⟩, fun _ hw => ?_⟩
        cases hw
        exact (on_tuple C _).mpr (List.forall_mem_cons.mpr
          ⟨h.2.2 v List.mem_cons_self, List.forall_mem_singleton.mpr (hs.2 w rfl)⟩)
      · exact ⟨(on_zip C ..).mpr ⟨h.1, hs.1, h.2.2⟩, fun _ h => by cases h⟩
      · exact ⟨(on_zip C ..).mpr ⟨h.1, hs.1, h.2.2⟩, fun _ h => by cases h⟩
      · exact ⟨(on_zip C ..).mpr ⟨h.1, hs.1, h.2.2⟩, fun _ h => by cases h⟩
  | apply kind s f ih =>
    intro h
    obtain ⟨hv, hf⟩ := (on_apply C kind s f).mp h
    have hs := ih hv
    rcases ho : s.advance apply with ⟨v | _ | _ | _, s'⟩ <;> rw [ho] at hs <;>
      simp only [Stage.advance, ho]
    · split
      · next w hw =>
        exact ⟨(on_apply C ..).mpr ⟨hs.1, hf⟩,
          fun _ he => by cases he; exact ha f v w hf (hs.2 v rfl) hw⟩
      · exact ⟨(on_apply C ..).mpr ⟨hs.1, hf⟩, hs.2⟩
      · exact ⟨(on_apply C ..).mpr ⟨hs.1, hf⟩, fun _ h => by cases h⟩
      · exact ⟨(on_apply C ..).mpr ⟨hv, hf⟩, fun _ h => by cases h⟩
    all_goals exact ⟨(on_apply C ..).mpr ⟨hs.1, hf⟩, fun _ h => by cases h⟩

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

public theorem keeps_wellFormed {apply : Applying} (ha : Applies apply DataValue.WellFormed)
    (s : Stage DataValue) : Keeps apply DataValue.WellFormed s := by
  rw [show DataValue.WellFormed = wellFormedCond.On from
    funext fun v => propext (wellFormed_iff v)] at ha ⊢
  exact keeps_on (fun _ => (on_atom _ _).mpr trivial) (fun _ => trivial)
    (fun _ => legal_advance) ha s

public theorem keeps_canonical {apply : Applying} (ha : Applies apply DataValue.Canonical)
    (s : Stage DataValue) : Keeps apply DataValue.Canonical s := by
  rw [show DataValue.Canonical = canonicalCond.On from
    funext fun v => propext (canonical_iff v)] at ha ⊢
  exact keeps_on (fun _ => (on_atom _ _).mpr trivial) (fun _ => trivial) (fun _ _ => rfl) ha s

/-- The integers of a range and of a count have to be ones that the library can hold. -/
public theorem keeps_accepted {M : Reval} {T : CommandTable} (hM : M.AcceptsIntegers)
    {apply : Applying} (ha : Applies apply (DataValue.Accepted M T)) (s : Stage DataValue) :
    Keeps apply (DataValue.Accepted M T) s := by
  rw [show DataValue.Accepted M T = (acceptedCond M T).On from
    funext fun v => propext (accepted_iff M T v)] at ha ⊢
  exact keeps_on (fun z => (on_atom _ _).mpr (hM z)) (fun _ => trivial) (fun _ _ => rfl) ha s

/-- An iterator that is done, or that a function stops, stays as it is. -/
public theorem advance_ended {apply : Applying} {s : Stage DataValue}
    (h : (s.advance apply).1 = .done \/ (s.advance apply).1 = .stops) :
    (s.advance apply).2 = s := by
  induction s with
  | leaf s =>
    cases s with
    | cursor items index =>
      cases hx : items[index]? with
      | none => simp only [Stage.advance, LeafStage.advance, hx]
      | some v => simp [Stage.advance, LeafStage.advance, hx] at h
    | range next stop step =>
      by_cases hp : rangePassed next stop step = true
      · simp only [Stage.advance, LeafStage.advance, hp, ite_true]
      · simp [Stage.advance, LeafStage.advance, hp] at h
    | count | repeats => simp [Stage.advance, LeafStage.advance] at h
    | enumeration kind sources k ps done =>
      cases done with
      | true => rfl
      | false => simp [Stage.advance, LeafStage.advance] at h
  | zip l r p ihl ihr =>
    cases p with
    | none =>
      rcases ha : l.advance apply with ⟨v | _ | _ | _, l'⟩ <;> rw [ha] at ihl <;>
        simp [Stage.advance, ha] at h ihl ⊢ <;> exact ihl
    | some v =>
      rcases ha : r.advance apply with ⟨w | _ | _ | _, r'⟩ <;> rw [ha] at ihr <;>
        simp [Stage.advance, ha] at h ihr ⊢ <;> exact ihr
  | apply kind s f ih =>
    rcases ha : s.advance apply with ⟨v | _ | _ | _, s'⟩ <;> rw [ha] at ih <;>
      simp only [Stage.advance, ha] at h ⊢
    · split at h <;> simp at h ⊢
    · simp at h
    · rw [show s' = s from ih (.inl rfl)]
    · rw [show s' = s from ih (.inr rfl)]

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
  canonicalize_atom _

/-- Canonicalizing before a step or behind it makes no difference, when it makes none for the
functions. -/
private theorem advance_canonicalize {apply : Applying}
    (ha : forall f v, apply (Func.canonicalize f) v.canonicalize =
      (apply f v).map DataValue.canonicalize) (s : Stage DataValue) :
    (stageMap DataValue.canonicalize s).sorted.advance apply =
      ((s.advance apply).1.map DataValue.canonicalize,
        (stageMap DataValue.canonicalize (s.advance apply).2).sorted) := by
  induction s with
  | leaf s =>
    cases s with
    | cursor items index =>
      cases hx : items[index]? <;>
        simp [stageMap, Stage.sorted, LeafStage.map, Stage.advance, LeafStage.advance,
          StepOutcome.map, hx]
    | range next stop step =>
      by_cases hp : rangePassed next stop step = true <;>
        simp [stageMap, Stage.sorted, LeafStage.map, Stage.advance, LeafStage.advance,
          StepOutcome.map, hp, canonicalize_ofInt]
    | count next step =>
      simp only [stageMap, Stage.sorted, LeafStage.map, Stage.advance, LeafStage.advance,
        StepOutcome.map, canonicalize_ofInt]
    | repeats v => rfl
    | enumeration kind sources k ps done =>
      cases done with
      | true => rfl
      | false =>
        simp only [stageMap, Stage.sorted, LeafStage.map, Stage.advance, LeafStage.advance,
          StepOutcome.map, canonicalize_tuple, chosen_map, onward_map]
        cases (kind.onward sources k ps).tail <;> rfl
  | zip l r p ihl ihr =>
    cases p with
    | none =>
      rcases ho : l.advance apply with ⟨v | _ | _ | _, l'⟩ <;>
        simp only [stageMap, Stage.sorted, Stage.advance, Option.map, ihl, ho, StepOutcome.map]
    | some v =>
      rcases ho : r.advance apply with ⟨w | _ | _ | _, r'⟩ <;>
        simp only [stageMap, Stage.sorted, Stage.advance, Option.map, ihr, ho, StepOutcome.map,
          canonicalize_tuple, List.map]
  | apply kind s f ih =>
    rcases ho : s.advance apply with ⟨v | _ | _ | _, s'⟩ <;>
      simp only [stageMap, Stage.sorted, Stage.advance, ih, ho, StepOutcome.map]
    have ha := ha f v
    rw [Func.canonicalize] at ha
    rw [ha]
    cases kind with
    | map => cases apply f v <;> rfl
    | filter =>
      cases apply f v with
      | none => rfl
      | some w =>
        cases w with
        | atom a => cases a with
          | truth b => cases b <;> rfl
          | _ => rfl
        | _ => rfl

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

private theorem min_zero (f : Forecast) : f.min (.exact 0) = .exact 0 := by
  cases f with
  | exact n => exact congrArg Forecast.exact (Nat.min_zero n)
  | never | unknown => rfl

/-- The states of the leaf stages of a tree are legal. -/
private def LegalLeaves : Stage DataValue -> Prop
  | .leaf s => s.legal = true
  | .zip l r _ => LegalLeaves l /\ LegalLeaves r
  | .apply _ s _ => LegalLeaves s

private theorem legalLeaves_of_wellFormed {s : Stage DataValue}
    (h : (DataValue.iterator s).WellFormed) : LegalLeaves s := by
  rw [wellFormed_iff] at h
  induction s with
  | leaf s => exact ((on_leaf _ s).mp h).1
  | zip l r p ihl ihr => have h := (on_zip _ l r p).mp h; exact ⟨ihl h.1, ihr h.2.1⟩
  | apply kind s f ih => exact ih ((on_apply _ kind s f).mp h).1

private theorem legalLeaves_advance (apply : Applying) {s : Stage DataValue} (h : LegalLeaves s) :
    LegalLeaves (s.advance apply).2 := by
  induction s with
  | leaf s => exact legal_advance h
  | zip l r p ihl ihr =>
    have hl := ihl h.1
    have hr := ihr h.2
    cases p with
    | none =>
      rcases ha : l.advance apply with ⟨v | _ | _ | _, l'⟩ <;> rw [ha] at hl <;>
        simp only [Stage.advance, ha] <;> exact ⟨hl, h.2⟩
    | some v =>
      rcases ha : r.advance apply with ⟨w | _ | _ | _, r'⟩ <;> rw [ha] at hr <;>
        simp only [Stage.advance, ha] <;> exact ⟨h.1, hr⟩
  | apply kind s f ih =>
    have hs := ih h
    rcases ha : s.advance apply with ⟨v | _ | _ | _, s'⟩ <;> rw [ha] at hs <;>
      simp only [Stage.advance, ha]
    · split <;> first | exact hs | exact h
    all_goals exact hs

/-- What a step with the outcome `o` does to a forecast that is known: it is 0 when the iterator
is done, one less behind a step that yields, and the same behind every other one. -/
private def Counts (o : StepOutcome) (f f' : Forecast) : Prop :=
  Ne f .unknown -> match o with
    | .done => f = .exact 0
    | .yields _ => f = f'.succ
    | .skips | .stops => f = f'

/-- A forecast that takes the place of the left one of two, when this one is known: when it is
not, and the smaller one is, that is 0. -/
private theorem min_left {f f' g : Forecast} (h : Ne f .unknown -> f = f')
    (hn : Ne (f.min g) .unknown) : f.min g = f'.min g := by
  cases f with
  | exact n => rw [h nofun]
  | never => rw [h nofun]
  | unknown =>
    match g with
    | .exact 0 => rw [min_zero, min_zero]
    | .exact (_ + 1) | .never | .unknown => exact absurd rfl hn

/-- With a value that waits, the smaller one of two forecasts is known only when the right one
is. -/
private theorem right_known {f g : Forecast} (h : Ne (f.succ.min g) .unknown) :
    Ne g .unknown := by
  rintro rfl
  cases f <;> exact h rfl

private theorem forecast_leaf {s : LeafStage DataValue} (hs : s.legal = true) :
    Counts s.advance.1 s.forecast s.advance.2.forecast := by
  intro _
  cases s with
  | cursor items index =>
    cases hx : items[index]? with
    | none =>
      simp only [LeafStage.advance, hx]
      exact congrArg Forecast.exact (Nat.sub_eq_zero_of_le (List.getElem?_eq_none_iff.mp hx))
    | some v =>
      have hi := (List.getElem?_eq_some_iff.mp hx).1
      simp only [LeafStage.advance, hx]
      exact congrArg Forecast.exact
        (by omega : items.length - index = items.length - (index + 1) + 1)
  | range next stop step =>
    have hn : Ne step 0 := bne_iff_ne.mp hs
    by_cases hp : rangePassed next stop step = true
    · simp only [LeafStage.advance, hp, ite_true]
      exact congrArg Forecast.exact (rangeCount_passed hn hp)
    · simp only [LeafStage.advance, hp]
      exact congrArg Forecast.exact (rangeCount_advance hn hp)
  | count | repeats => rfl
  | enumeration kind sources k ps done =>
    cases done with
    | true => rfl
    | false =>
      simp only [LeafStage.legal, Bool.and_eq_true] at hs
      obtain ⟨later, ho⟩ := onward_eq_cons hs.1.2
      cases later with
      | nil => simp [LeafStage.advance, LeafStage.forecast, ho, Forecast.succ]
      | cons next later =>
        simp [LeafStage.advance, LeafStage.forecast, ho, (onward_next ho).2, Forecast.succ]

private theorem forecast_advance (apply : Applying) {s : Stage DataValue} (h : LegalLeaves s) :
    Counts (s.advance apply).1 s.forecast (s.advance apply).2.forecast := by
  induction s with
  | leaf s => exact forecast_leaf h
  | zip l r p ihl ihr =>
    intro hn
    cases p with
    | none =>
      have hf := ihl h.1
      rcases ha : l.advance apply with ⟨v | _ | _ | _, l'⟩ <;> rw [ha] at hf <;>
        simp only [Stage.advance, ha]
      · exact min_left hf hn
      · exact min_left hf hn
      · exact (min_left hf hn).trans (by cases r.forecast <;> rfl)
      · exact min_left hf hn
    | some v =>
      have hf := ihr h.2 (right_known hn)
      rcases ha : r.advance apply with ⟨w | _ | _ | _, r'⟩ <;> rw [ha] at hf <;>
        simp only [Stage.advance, ha]
      · change l.forecast.succ.min r.forecast = (l.forecast.min r'.forecast).succ
        change Ne (l.forecast.succ.min r.forecast) .unknown at hn
        rw [show r.forecast = _ from hf] at hn ⊢
        revert hn
        cases l.forecast <;> cases r'.forecast <;> intro hn <;> first
          | rfl
          | exact (hn rfl).elim
          | exact congrArg Forecast.exact (Nat.succ_min_succ ..)
      · exact congrArg (Forecast.min _) hf
      · exact (congrArg (Forecast.min _) hf).trans (min_zero _)
      · exact congrArg (Forecast.min _) hf
  | apply kind s f ih =>
    have hf := fun (hn : Ne (Stage.apply kind s f).forecast .unknown) =>
      ih h fun hs => hn (by cases kind <;> simp [Stage.forecast, hs, Forecast.filtered])
    rcases ha : s.advance apply with ⟨v | _ | _ | _, s'⟩ <;> rw [ha] at hf <;>
      simp only [Stage.advance, ha]
    · split
      · exact hf
      · intro hn
        have hf : s.forecast = s'.forecast.succ := hf hn
        change Ne s.forecast.filtered _ at hn
        change s.forecast.filtered = s'.forecast.filtered.succ
        rw [hf] at hn ⊢
        revert hn
        cases s'.forecast <;> intro hn <;> first | rfl | exact (hn rfl).elim
      · intro hn
        have hf : s.forecast = s'.forecast.succ := hf hn
        change Ne s.forecast.filtered _ at hn
        change s.forecast.filtered = s'.forecast.filtered
        rw [hf] at hn ⊢
        revert hn
        cases s'.forecast <;> intro hn <;> first | rfl | exact (hn rfl).elim
      · exact fun _ => rfl
    all_goals
      intro hn
      have he : s.forecast = _ := hf hn
      cases kind
      · exact he
      · exact congrArg Forecast.filtered he

/-! ## Skipping -/

variable {apply : Applying}

/-- An iterator ends a step otherwise than by skipping, at once or behind steps that skip. -/
private inductive Settles (apply : Applying) : Stage DataValue -> Prop where
  | now {s : Stage DataValue} (h : Ne (s.advance apply).1 .skips) : Settles apply s
  | later {s : Stage DataValue} (h : (s.advance apply).1 = .skips)
      (hs : Settles apply (s.advance apply).2) : Settles apply s

private theorem settles_zip {l r : Stage DataValue} (hl : Settles apply l)
    (hr : Settles apply r) (p : Option DataValue) : Settles apply (.zip l r p) := by
  have hp (l : Stage DataValue) (v : DataValue) : Settles apply (.zip l r (some v)) := by
    induction hr with
    | @now r h =>
      refine .now ?_
      rcases ha : r.advance apply with ⟨w | _ | _ | _, r'⟩ <;> rw [ha] at h <;>
        simp only [Stage.advance, ha]
      · exact fun h => by cases h
      all_goals exact h
    | @later r h _ ih =>
      rcases ha : r.advance apply with ⟨o, r'⟩
      rw [ha] at h ih
      cases h
      exact .later (by simp only [Stage.advance, ha]) (by simpa only [Stage.advance, ha] using ih)
  cases p with
  | some v => exact hp l v
  | none =>
    induction hl with
    | @now l h =>
      rcases ha : l.advance apply with ⟨v | _ | _ | _, l'⟩ <;> rw [ha] at h
      · exact .later (by simp only [Stage.advance, ha])
          (by simpa only [Stage.advance, ha] using hp l' v)
      · exact absurd rfl h
      all_goals exact .now (by simp only [Stage.advance, ha]; exact h)
    | @later l h _ ih =>
      rcases ha : l.advance apply with ⟨o, l'⟩
      rw [ha] at h ih
      cases h
      exact .later (by simp only [Stage.advance, ha]) (by simpa only [Stage.advance, ha] using ih)

/-- Only a `filter` can skip forever. -/
private theorem settles {s : Stage DataValue} (h : s.filterless = true) : Settles apply s := by
  induction s with
  | leaf s =>
    refine .now ?_
    cases s with
    | cursor | range =>
      simp only [Stage.advance, LeafStage.advance]; split <;> exact fun h => by cases h
    | count | repeats => exact fun h => by cases h
    | enumeration _ _ _ _ done => cases done <;> exact fun h => by cases h
  | zip l r p ihl ihr =>
    have h := (Bool.and_eq_true _ _).mp h
    exact settles_zip (ihl h.1) (ihr h.2) p
  | apply kind s f ih =>
    obtain ⟨hk, h'⟩ := (Bool.and_eq_true _ _).mp h
    obtain rfl := eq_of_beq hk
    have hs := ih h'
    clear ih h h' hk
    induction hs with
    | @now s hs =>
      refine .now ?_
      rcases ha : s.advance apply with ⟨v | _ | _ | _, s'⟩ <;> rw [ha] at hs <;>
        simp only [Stage.advance, ha]
      · cases apply f v <;> exact fun h => by cases h
      all_goals exact hs
    | @later s hs _ ih' =>
      rcases ha : s.advance apply with ⟨o, s'⟩
      rw [ha] at hs ih'
      cases hs
      exact .later (by simp only [Stage.advance, ha]) (by simpa only [Stage.advance, ha] using ih')

/-! ## Any number of steps -/

private theorem yielded_succ (s : Stage DataValue) (n : Nat) : s.yielded apply (n + 1) =
    (s.advance apply).2.yielded apply n + if (s.advance apply).1.isYield = true then 1 else 0 :=
  List.countP_cons

public theorem after_add (s : Stage DataValue) (m n : Nat) :
    s.after apply (m + n) = (s.after apply m).after apply n := by
  induction m generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add]; exact ih (s.advance apply).2

private theorem outcomes_add (s : Stage DataValue) (m n : Nat) :
    s.outcomes apply (m + n) = s.outcomes apply m ++ (s.after apply m).outcomes apply n := by
  induction m generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add]; exact congrArg ((s.advance apply).1 :: .) (ih (s.advance apply).2)

private theorem yielded_add (s : Stage DataValue) (m n : Nat) :
    s.yielded apply (m + n) = s.yielded apply m + (s.after apply m).yielded apply n := by
  rw [Stage.yielded, outcomes_add, List.countP_append]
  rfl

private theorem outcomes_length (s : Stage DataValue) (n : Nat) :
    (s.outcomes apply n).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact congrArg (. + 1) (ih (s.advance apply).2)

/-- The outcomes behind `m` steps are those of the state that these lead to. -/
public theorem outcomes_drop (s : Stage DataValue) (m n : Nat) :
    (s.outcomes apply (m + n)).drop m = (s.after apply m).outcomes apply n := by
  rw [outcomes_add]
  exact List.drop_left' (outcomes_length s m)

public theorem outcomes_canonicalize (ha : forall f v, apply (Func.canonicalize f) v.canonicalize =
    (apply f v).map DataValue.canonicalize) (s : Stage DataValue) (n : Nat) :
    (stageMap DataValue.canonicalize s).sorted.outcomes apply n =
      (s.outcomes apply n).map (StepOutcome.map DataValue.canonicalize) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [Stage.outcomes, advance_canonicalize ha, ih, List.map_cons]

/-- What a step keeps, any number of them does. -/
private theorem after_keeps {P : Stage DataValue -> Prop}
    (hk : forall s, P s -> P (s.advance apply).2) {s : Stage DataValue} (h : P s) (n : Nat) :
    P (s.after apply n) := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih => exact ih (hk s h)

public theorem keeps_after {P : DataValue -> Prop} (hk : forall s, Keeps apply P s)
    {s : Stage DataValue} (h : P (.iterator s)) (n : Nat) : P (.iterator (s.after apply n)) :=
  after_keeps (P := fun s => P (.iterator s)) (fun s h => (hk s h).1) h n

private theorem legalLeaves_after {s : Stage DataValue} (h : LegalLeaves s) (n : Nat) :
    LegalLeaves (s.after apply n) :=
  after_keeps (fun _ => legalLeaves_advance apply) h n

/-- The forecast of a stage that gives `n` more values. -/
private def ahead (n : Nat) : Forecast -> Forecast
  | .exact m => .exact (m + n)
  | .never => .never
  | .unknown => .unknown

private theorem forecast_after {s : Stage DataValue} (h : LegalLeaves s)
    (hn : Ne s.forecast .unknown) (n : Nat) :
    s.forecast = ahead (s.yielded apply n) (s.after apply n).forecast := by
  induction n generalizing s with
  | zero => change s.forecast = ahead 0 s.forecast; cases s.forecast <;> rfl
  | succ n ih =>
    have hf := forecast_advance apply h hn
    have ih := ih (legalLeaves_advance apply h)
    rw [yielded_succ]
    change _ = ahead _ ((s.advance apply).2.after apply n).forecast
    cases ha : (s.advance apply).1 with
    | yields v =>
      simp only [ha] at hf
      have hn' : Ne (s.advance apply).2.forecast .unknown := fun he => hn (by rw [hf, he]; rfl)
      rw [hf, ih hn']
      cases ((s.advance apply).2.after apply n).forecast <;> rfl
    | skips => simp only [ha] at hf; rw [hf] at hn ⊢; exact ih hn
    | done => rw [advance_ended (.inl ha)] at ih ⊢; exact ih hn
    | stops => rw [advance_ended (.inr ha)] at ih ⊢; exact ih hn

/-- An iterator that is done has yielded as many values as its forecast said. -/
private theorem forecast_done {s : Stage DataValue} (h : LegalLeaves s)
    (hn : Ne s.forecast .unknown) {m : Nat} (hd : ((s.after apply m).advance apply).1 = .done) :
    s.forecast = .exact (s.yielded apply m) := by
  have ha := forecast_after (apply := apply) h hn m
  have hf := forecast_advance apply (legalLeaves_after h m) fun he => hn (by rw [ha, he]; rfl)
  simp only [hd] at hf
  rw [ha, hf, ahead, Nat.zero_add]

/-! ## Without a `filter`, and when no function stops the iterator -/

private theorem filterless_advance {s : Stage DataValue} (h : s.filterless = true) :
    (s.advance apply).2.filterless = true := by
  induction s with
  | leaf => rfl
  | zip l r p ihl ihr =>
    obtain ⟨hl, hr⟩ := (Bool.and_eq_true _ _).mp h
    have ihl := ihl hl
    have ihr := ihr hr
    cases p with
    | none =>
      rcases ha : l.advance apply with ⟨v | _ | _ | _, l'⟩ <;> rw [ha] at ihl <;>
        simp only [Stage.advance, ha] <;> exact (Bool.and_eq_true _ _).mpr ⟨ihl, hr⟩
    | some v =>
      rcases ha : r.advance apply with ⟨w | _ | _ | _, r'⟩ <;> rw [ha] at ihr <;>
        simp only [Stage.advance, ha] <;> exact (Bool.and_eq_true _ _).mpr ⟨hl, ihr⟩
  | apply kind s f ih =>
    have h' := (Bool.and_eq_true _ _).mp h
    have hs := ih h'.2
    rcases ha : s.advance apply with ⟨v | _ | _ | _, s'⟩ <;> rw [ha] at hs <;>
      simp only [Stage.advance, ha]
    · split <;> first | exact h | exact (Bool.and_eq_true _ _).mpr ⟨h'.1, hs⟩
    all_goals exact (Bool.and_eq_true _ _).mpr ⟨h'.1, hs⟩

private theorem not_stops (ht : forall f v, Ne (apply f v) none) {s : Stage DataValue}
    (h : s.filterless = true) : Ne (s.advance apply).1 .stops := by
  induction s with
  | leaf s =>
    cases s with
    | cursor | range =>
      simp only [Stage.advance, LeafStage.advance]; split <;> exact fun h => by cases h
    | count | repeats => exact fun h => by cases h
    | enumeration _ _ _ _ done => cases done <;> exact fun h => by cases h
  | zip l r p ihl ihr =>
    have h := (Bool.and_eq_true _ _).mp h
    have hl := ihl h.1
    have hr := ihr h.2
    cases p with
    | none =>
      rcases ha : l.advance apply with ⟨v | _ | _ | _, l'⟩ <;> rw [ha] at hl <;>
        simp only [Stage.advance, ha] <;> first | exact hl | exact fun h => by cases h
    | some v =>
      rcases ha : r.advance apply with ⟨w | _ | _ | _, r'⟩ <;> rw [ha] at hr <;>
        simp only [Stage.advance, ha] <;> first | exact hr | exact fun h => by cases h
  | apply kind s f ih =>
    have h := (Bool.and_eq_true _ _).mp h
    obtain rfl := eq_of_beq h.1
    have hs := ih h.2
    rcases ha : s.advance apply with ⟨v | _ | _ | _, s'⟩ <;> rw [ha] at hs <;>
      simp only [Stage.advance, ha]
    · cases hw : apply f v with
      | none => exact absurd hw (ht f v)
      | some w => exact fun h => by cases h
    all_goals exact hs

private theorem forecast_known {s : Stage DataValue} (h : s.filterless = true) :
    Ne s.forecast .unknown := by
  induction s with
  | leaf s => cases s <;> exact fun h => by cases h
  | zip l r p ihl ihr =>
    have h := (Bool.and_eq_true _ _).mp h
    have hl := ihl h.1
    have hr := ihr h.2
    simp only [Stage.forecast]
    cases hf : l.forecast <;> cases hg : r.forecast <;> cases p <;>
      simp_all [Forecast.succ, Forecast.min]
  | apply kind s f ih =>
    have h := (Bool.and_eq_true _ _).mp h
    obtain rfl := eq_of_beq h.1
    exact ih h.2

private theorem filterless_after {s : Stage DataValue} (h : s.filterless = true) (n : Nat) :
    (s.after apply n).filterless = true :=
  after_keeps (P := fun s => s.filterless = true) (fun _ => filterless_advance) h n

/-- An iterator gives no more value and is done, or gives one more. -/
private theorem yields_next (ht : forall f v, Ne (apply f v) none) {s : Stage DataValue}
    (h : LegalLeaves s) (hs : s.filterless = true) :
    (s.forecast = .exact 0 /\ exists n, s.yielded apply n = 0 /\
        ((s.after apply n).advance apply).1 = .done) \/
      exists n, s.yielded apply n = 1 := by
  obtain ⟨n, hy, hn⟩ : exists n, s.yielded apply n = 0 /\
      Ne ((s.after apply n).advance apply).1 .skips := by
    clear h
    induction settles (apply := apply) hs with
    | @now s h => exact ⟨0, rfl, h⟩
    | @later s h _ ih =>
      obtain ⟨n, hy, hn⟩ := ih (filterless_advance hs)
      exact ⟨n + 1, by rw [yielded_succ, h, hy]; rfl, hn⟩
  cases ho : ((s.after apply n).advance apply).1 with
  | yields v =>
    refine .inr ⟨n + 1, ?_⟩
    rw [yielded_add, hy, yielded_succ, ho]
    rfl
  | skips => exact absurd ho hn
  | done => exact .inl ⟨by rw [forecast_done h (forecast_known hs) ho, hy], n, hy, ho⟩
  | stops => exact absurd ho (not_stops ht (filterless_after hs n))

/-- An iterator with a forecast other than `exact m` for the `m < n` yields `n` more values. -/
private theorem yields_many (ht : forall f v, Ne (apply f v) none) {s : Stage DataValue}
    (h : LegalLeaves s) (hs : s.filterless = true) (n : Nat)
    (hf : forall m, m < n -> Ne s.forecast (.exact m)) : exists m, s.yielded apply m = n := by
  induction n generalizing s with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    rcases yields_next ht h hs with ⟨h0, _⟩ | ⟨m, hm⟩
    · exact absurd h0 (hf 0 (Nat.succ_pos n))
    · obtain ⟨k, hk⟩ := ih (legalLeaves_after h m) (filterless_after hs m) fun j hj he =>
        hf (j + 1) (Nat.succ_lt_succ hj)
          (by rw [forecast_after h (forecast_known hs) m, hm, he]; rfl)
      exact ⟨m + k, by rw [yielded_add, hm, hk, Nat.add_comm]⟩

/-- The last condition of `CompositeCostAgreement`. -/
public theorem forecast_steps (apply : Applying) (s : Stage DataValue)
    (h : (DataValue.iterator s).WellFormed) :
    let done (m : Nat) := ((s.after apply m).advance apply).1 = .done
    (forall n m, s.forecast = .exact n ->
      s.yielded apply m <= n /\ (done m -> s.yielded apply m = n)) /\
    (forall m, s.forecast = .never -> Not (done m)) /\
    (s.filterless = true -> (forall f v, Ne (apply f v) none) ->
      (forall n, s.forecast = .exact n <-> exists m, s.yielded apply m = n /\ done m) /\
      (s.forecast = .never -> forall n, exists m, s.yielded apply m = n)) := by
  have h := legalLeaves_of_wellFormed h
  dsimp only
  refine ⟨fun n m hf => ⟨?_, fun hd => ?_⟩, fun m hf hd => ?_, fun hs ht => ⟨fun n => ⟨fun hf => ?_,
    fun ⟨m, hy, hd⟩ => ?_⟩, fun hf n => yields_many ht h hs n fun m _ he => ?_⟩⟩
  · have ha := forecast_after (apply := apply) h (by rw [hf]; nofun) m
    rw [hf] at ha
    cases hg : (s.after apply m).forecast <;> rw [hg] at ha <;> cases ha
    exact Nat.le_add_left _ _
  · have ha := forecast_done h (by rw [hf]; nofun) hd
    rw [hf] at ha
    cases ha
    rfl
  · have ha := forecast_done h (by rw [hf]; nofun) hd
    rw [hf] at ha
    cases ha
  · have hn := forecast_known hs
    obtain ⟨m, hm⟩ := yields_many ht h hs n fun m hm he => by
      rw [hf] at he; cases he; exact Nat.lt_irrefl _ hm
    rcases yields_next ht (legalLeaves_after h m) (filterless_after hs m) with
      ⟨_, k, hk, hd⟩ | ⟨k, hk⟩
    · exact ⟨m + k, by rw [yielded_add, hm, hk, Nat.add_zero], by rw [after_add]; exact hd⟩
    · have ha := forecast_after (apply := apply) h hn (m + k)
      rw [hf, yielded_add, hm, hk] at ha
      cases hg : (s.after apply (m + k)).forecast <;> rw [hg] at ha <;> cases ha
  · rw [forecast_done h (forecast_known hs) hd, hy]
  · rw [hf] at he; cases he

end Kalyx.Proofs.Encoding.Stepping
