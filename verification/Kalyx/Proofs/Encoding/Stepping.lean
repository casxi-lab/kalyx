module

public import Kalyx.Spec.Encoding.Stepping
public import Kalyx.Proofs.Encoding.CompositeValues
import Kalyx.Proofs.Encoding.StageTables
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: stepping an iterator

What one step does to the state of a tree of stages (`Stage.advance`): it keeps the
conditions on values, it does the same before and after canonicalization, and it takes one
value off the forecast exactly when it yields. From these follow the same facts for any
number of steps, and that the forecast is the number of values that an iterator yields.
-/

namespace Kalyx.Proofs.Encoding.Stepping

open Kalyx.Spec.Encoding
open Kalyx.Proofs.Encoding.Values
open Kalyx.Proofs.Encoding.StageTables
open Kalyx.Proofs.Encoding.CompositeValues

/-! ## What a step keeps -/

/-- A step keeps a property of values, and yields values that have it. -/
@[expose] public def Keeps (P : DataValue -> Prop) (s : Stage DataValue) : Prop :=
  P (.iterator s) -> P (.iterator s.advance.2) /\ forall v, s.advance.1 = .yields v -> P v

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

/-- A step keeps every condition that all integers meet, when a step of a leaf stage does. -/
private theorem keeps_on {C : Cond} (hi : forall z, C.On (.ofInt z))
    (hz : forall z, C.field (.integer z))
    (hl : forall s : LeafStage DataValue, C.leaf s = true -> C.leaf s.advance.2 = true)
    (s : Stage DataValue) : Keeps C.On s := by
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
      rcases ha : l.advance with ⟨v | _ | _, l'⟩ <;> rw [ha] at hs <;>
        simp only [Stage.advance, ha]
      · exact ⟨(on_zip C ..).mpr ⟨hs.1, h.2.1, List.forall_mem_singleton.mpr (hs.2 v rfl)⟩,
          fun _ h => by cases h⟩
      · exact ⟨(on_zip C ..).mpr ⟨hs.1, h.2⟩, fun _ h => by cases h⟩
      · exact ⟨(on_zip C ..).mpr ⟨hs.1, h.2⟩, fun _ h => by cases h⟩
    | some v =>
      have hs := ihr h.2.1
      rcases ha : r.advance with ⟨w | _ | _, r'⟩ <;> rw [ha] at hs <;>
        simp only [Stage.advance, ha]
      · refine ⟨(on_zip C ..).mpr ⟨h.1, hs.1, fun _ h => by cases h⟩, fun _ hw => ?_⟩
        cases hw
        exact (on_tuple C _).mpr (List.forall_mem_cons.mpr
          ⟨h.2.2 v List.mem_cons_self, List.forall_mem_singleton.mpr (hs.2 w rfl)⟩)
      · exact ⟨(on_zip C ..).mpr ⟨h.1, hs.1, h.2.2⟩, fun _ h => by cases h⟩
      · exact ⟨(on_zip C ..).mpr ⟨h.1, hs.1, h.2.2⟩, fun _ h => by cases h⟩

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

public theorem keeps_wellFormed (s : Stage DataValue) : Keeps DataValue.WellFormed s := by
  rw [show DataValue.WellFormed = wellFormedCond.On from funext fun v => propext (wellFormed_iff v)]
  exact keeps_on (fun _ => (on_atom _ _).mpr trivial) (fun _ => trivial)
    (fun _ => legal_advance) s

public theorem keeps_canonical (s : Stage DataValue) : Keeps DataValue.Canonical s := by
  rw [show DataValue.Canonical = canonicalCond.On from funext fun v => propext (canonical_iff v)]
  exact keeps_on (fun z => (on_atom _ _).mpr (ofInt_canonical z)) (fun _ => trivial)
    (fun _ _ => rfl) s

public theorem keeps_accepted (M : Reval) (s : Stage DataValue) :
    Keeps (DataValue.Accepted M) s := by
  rw [show DataValue.Accepted M = Cond.On { field := onAtoms (Accepted M) } from
    funext fun v => propext (accepted_iff M v)]
  exact keeps_on (fun _ => (on_atom _ _).mpr trivial) (fun _ => trivial) (fun _ _ => rfl) s

/-- An iterator that is done stays as it is. -/
public theorem advance_done {s : Stage DataValue} (h : s.advance.1 = .done) : s.advance.2 = s := by
  induction s with
  | leaf s =>
    cases s with
    | cursor items index =>
      cases hx : items[index]? with
      | none => simp only [Stage.advance, LeafStage.advance, hx]
      | some v => simp only [Stage.advance, LeafStage.advance, hx] at h; cases h
    | range next stop step =>
      by_cases hp : rangePassed next stop step = true
      · simp only [Stage.advance, LeafStage.advance, hp, ite_true]
      · simp only [Stage.advance, LeafStage.advance, hp] at h; cases h
    | count | repeats => cases h
    | enumeration kind sources k ps done =>
      cases done with
      | true => rfl
      | false => cases h
  | zip l r p ihl ihr =>
    cases p with
    | none =>
      rcases ha : l.advance with ⟨v | _ | _, l'⟩ <;> rw [ha] at ihl <;>
        simp only [Stage.advance, ha] at h ⊢ <;> cases h
      rw [show l' = l from ihl rfl]
    | some v =>
      rcases ha : r.advance with ⟨w | _ | _, r'⟩ <;> rw [ha] at ihr <;>
        simp only [Stage.advance, ha] at h ⊢ <;> cases h
      rw [show r' = r from ihr rfl]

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

/-- Canonicalizing before a step or behind it makes no difference. -/
private theorem advance_canonicalize (s : Stage DataValue) :
    (stageMap DataValue.canonicalize s).advance =
      (s.advance.1.map DataValue.canonicalize, stageMap DataValue.canonicalize s.advance.2) := by
  induction s with
  | leaf s =>
    cases s with
    | cursor items index =>
      cases hx : items[index]? <;>
        simp [stageMap, LeafStage.map, Stage.advance, LeafStage.advance, StepOutcome.map, hx]
    | range next stop step =>
      by_cases hp : rangePassed next stop step = true <;>
        simp [stageMap, LeafStage.map, Stage.advance, LeafStage.advance, StepOutcome.map, hp,
          canonicalize_ofInt]
    | count next step =>
      simp only [stageMap, LeafStage.map, Stage.advance, LeafStage.advance, StepOutcome.map,
        canonicalize_ofInt]
    | repeats v => rfl
    | enumeration kind sources k ps done =>
      cases done with
      | true => rfl
      | false =>
        simp only [stageMap, LeafStage.map, Stage.advance, LeafStage.advance, StepOutcome.map,
          canonicalize_tuple, chosen_map, onward_map]
        cases (kind.onward sources k ps).tail <;> rfl
  | zip l r p ihl ihr =>
    cases p with
    | none =>
      rcases ha : l.advance with ⟨v | _ | _, l'⟩ <;>
        simp only [stageMap, Stage.advance, Option.map, ihl, ha, StepOutcome.map]
    | some v =>
      rcases ha : r.advance with ⟨w | _ | _, r'⟩ <;>
        simp only [stageMap, Stage.advance, Option.map, ihr, ha, StepOutcome.map,
          canonicalize_tuple, List.map]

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

private theorem min_zero_left (f : Forecast) : (Forecast.exact 0).min f = .exact 0 := by
  cases f with
  | exact n => exact congrArg Forecast.exact (Nat.zero_min n)
  | never => rfl

private theorem min_zero_right (f : Forecast) : f.min (.exact 0) = .exact 0 := by
  cases f with
  | exact n => exact congrArg Forecast.exact (Nat.min_zero n)
  | never => rfl

private theorem succ_min_succ (f g : Forecast) : f.succ.min g.succ = (f.min g).succ := by
  cases f <;> cases g <;> try rfl
  exact congrArg Forecast.exact (Nat.succ_min_succ ..)

/-- The forecast of a legal state: 0 when the iterator is done, one less behind a step that
yields, and the same behind one that skips. -/
private theorem forecast_advance {s : Stage DataValue} (h : (DataValue.iterator s).WellFormed) :
    match s.advance.1 with
    | .done => s.forecast = .exact 0
    | .yields _ => s.forecast = s.advance.2.forecast.succ
    | .skips => s.forecast = s.advance.2.forecast := by
  rw [wellFormed_iff] at h
  induction s with
  | leaf s =>
    have hs : s.legal = true := ((on_leaf _ s).mp h).1
    cases s with
    | cursor items index =>
      cases hx : items[index]? with
      | none =>
        simp only [Stage.advance, LeafStage.advance, hx]
        exact congrArg Forecast.exact (Nat.sub_eq_zero_of_le (List.getElem?_eq_none_iff.mp hx))
      | some v =>
        have hi := (List.getElem?_eq_some_iff.mp hx).1
        simp only [Stage.advance, LeafStage.advance, hx]
        exact congrArg Forecast.exact
          (by omega : items.length - index = items.length - (index + 1) + 1)
    | range next stop step =>
      have hn : Ne step 0 := bne_iff_ne.mp hs
      by_cases hp : rangePassed next stop step = true
      · simp only [Stage.advance, LeafStage.advance, hp, ite_true]
        exact congrArg Forecast.exact (rangeCount_passed hn hp)
      · simp only [Stage.advance, LeafStage.advance, hp]
        exact congrArg Forecast.exact (rangeCount_advance hn hp)
    | count | repeats => rfl
    | enumeration kind sources k ps done =>
      cases done with
      | true => rfl
      | false =>
        simp only [LeafStage.legal, Bool.and_eq_true] at hs
        obtain ⟨later, ho⟩ := onward_eq_cons hs.1.2
        cases later with
        | nil => simp [Stage.advance, LeafStage.advance, Stage.forecast, LeafStage.forecast, ho,
            Forecast.succ]
        | cons next later => simp [Stage.advance, LeafStage.advance, Stage.forecast,
            LeafStage.forecast, ho, (onward_next ho).2, Forecast.succ]
  | zip l r p ihl ihr =>
    have h := (on_zip _ l r p).mp h
    cases p with
    | none =>
      have hf := ihl h.1
      rcases ha : l.advance with ⟨v | _ | _, l'⟩ <;> simp only [ha] at hf <;>
        simp only [Stage.advance, ha, Stage.forecast, hf]
      · rfl
      · exact min_zero_left _
    | some v =>
      have hf := ihr h.2.1
      rcases ha : r.advance with ⟨w | _ | _, r'⟩ <;> simp only [ha] at hf <;>
        simp only [Stage.advance, ha, Stage.forecast, hf]
      · exact succ_min_succ _ _
      · exact min_zero_right _

/-! ## Skipping -/

/-- An iterator yields or is done, at once or behind steps that skip. -/
private inductive Settles : Stage DataValue -> Prop where
  | now {s : Stage DataValue} (h : Ne s.advance.1 .skips) : Settles s
  | later {s : Stage DataValue} (h : s.advance.1 = .skips) (hs : Settles s.advance.2) : Settles s

private theorem settles_zip {l r : Stage DataValue} (hl : Settles l) (hr : Settles r)
    (p : Option DataValue) : Settles (.zip l r p) := by
  have hp (l : Stage DataValue) (v : DataValue) : Settles (.zip l r (some v)) := by
    induction hr with
    | @now r h =>
      refine .now ?_
      rcases ha : r.advance with ⟨w | _ | _, r'⟩ <;> rw [ha] at h <;>
        simp only [Stage.advance, ha]
      · exact fun h => by cases h
      · exact h
      · exact h
    | @later r h _ ih =>
      rcases ha : r.advance with ⟨o, r'⟩
      rw [ha] at h ih
      cases h
      exact .later (by simp only [Stage.advance, ha]) (by simpa only [Stage.advance, ha] using ih)
  cases p with
  | some v => exact hp l v
  | none =>
    induction hl with
    | @now l h =>
      rcases ha : l.advance with ⟨v | _ | _, l'⟩ <;> rw [ha] at h
      · exact .later (by simp only [Stage.advance, ha])
          (by simpa only [Stage.advance, ha] using hp l' v)
      · exact absurd rfl h
      · exact .now (by simp only [Stage.advance, ha]; exact h)
    | @later l h _ ih =>
      rcases ha : l.advance with ⟨o, l'⟩
      rw [ha] at h ih
      cases h
      exact .later (by simp only [Stage.advance, ha]) (by simpa only [Stage.advance, ha] using ih)

private theorem settles (s : Stage DataValue) : Settles s := by
  induction s with
  | leaf s =>
    refine .now ?_
    cases s with
    | cursor | range =>
      simp only [Stage.advance, LeafStage.advance]; split <;> exact fun h => by cases h
    | count | repeats => exact fun h => by cases h
    | enumeration _ _ _ _ done => cases done <;> exact fun h => by cases h
  | zip l r p ihl ihr => exact settles_zip ihl ihr p

private theorem yielded_succ (s : Stage DataValue) (n : Nat) : s.yielded (n + 1) =
    s.advance.2.yielded n + if s.advance.1.isYield = true then 1 else 0 :=
  List.countP_cons

/-- An iterator cannot skip forever: behind some steps without a value it yields or is
done. -/
private theorem skips_end (s : Stage DataValue) :
    exists n, s.yielded n = 0 /\
      ((s.after n).advance.1 = .done \/ exists v, (s.after n).advance.1 = .yields v) := by
  induction settles s with
  | @now s h =>
    refine ⟨0, rfl, ?_⟩
    change s.advance.1 = .done \/ exists v, s.advance.1 = .yields v
    cases ha : s.advance.1 with
    | yields v => exact .inr ⟨v, rfl⟩
    | skips => exact absurd ha h
    | done => exact .inl rfl
  | @later s h _ ih =>
    obtain ⟨n, hy, hn⟩ := ih
    exact ⟨n + 1, by rw [yielded_succ, h, hy]; rfl, hn⟩

/-! ## Any number of steps -/

public theorem after_add (s : Stage DataValue) (m n : Nat) :
    s.after (m + n) = (s.after m).after n := by
  induction m generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add]; exact ih s.advance.2

private theorem outcomes_add (s : Stage DataValue) (m n : Nat) :
    s.outcomes (m + n) = s.outcomes m ++ (s.after m).outcomes n := by
  induction m generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add]; exact congrArg (s.advance.1 :: .) (ih s.advance.2)

private theorem yielded_add (s : Stage DataValue) (m n : Nat) :
    s.yielded (m + n) = s.yielded m + (s.after m).yielded n := by
  rw [Stage.yielded, outcomes_add, List.countP_append]
  rfl

private theorem outcomes_length (s : Stage DataValue) (n : Nat) : (s.outcomes n).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact congrArg (. + 1) (ih s.advance.2)

/-- The outcomes behind `m` steps are those of the state that these lead to. -/
public theorem outcomes_drop (s : Stage DataValue) (m n : Nat) :
    (s.outcomes (m + n)).drop m = (s.after m).outcomes n := by
  rw [outcomes_add]
  exact List.drop_left' (outcomes_length s m)

public theorem outcomes_canonicalize (s : Stage DataValue) (n : Nat) :
    (stageMap DataValue.canonicalize s).outcomes n =
      (s.outcomes n).map (StepOutcome.map DataValue.canonicalize) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [Stage.outcomes, advance_canonicalize, ih, List.map_cons]

/-- What a step keeps, any number of them does. -/
public theorem keeps_after {P : DataValue -> Prop} (hk : forall s, Keeps P s) {s : Stage DataValue}
    (h : P (.iterator s)) (n : Nat) : P (.iterator (s.after n)) := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih => exact ih (hk s h).1

/-- The forecast of a stage that gives `n` more values. -/
private def ahead (n : Nat) : Forecast -> Forecast
  | .exact m => .exact (m + n)
  | .never => .never

private theorem forecast_after {s : Stage DataValue} (h : (DataValue.iterator s).WellFormed)
    (n : Nat) : s.forecast = ahead (s.yielded n) (s.after n).forecast := by
  induction n generalizing s with
  | zero => change s.forecast = ahead 0 s.forecast; cases s.forecast <;> rfl
  | succ n ih =>
    have hf := forecast_advance h
    have ih := ih (keeps_wellFormed s h).1
    rw [yielded_succ]
    change _ = ahead _ (s.advance.2.after n).forecast
    cases ha : s.advance.1 with
    | yields v =>
      simp only [ha] at hf
      rw [hf, ih]
      cases (s.advance.2.after n).forecast <;> rfl
    | skips => simp only [ha] at hf; rw [hf]; exact ih
    | done => rw [advance_done ha] at ih ⊢; exact ih

/-- A well-formed iterator gives no more value and is done, or gives one more. -/
private theorem yields_next {s : Stage DataValue} (h : (DataValue.iterator s).WellFormed) :
    (s.forecast = .exact 0 /\ exists n, s.yielded n = 0 /\ (s.after n).advance.1 = .done) \/
      exists n, s.yielded n = 1 := by
  obtain ⟨n, hy, hd | ⟨v, hv⟩⟩ := skips_end s
  · have hf := forecast_advance (keeps_after keeps_wellFormed h n)
    simp only [hd] at hf
    exact .inl ⟨by rw [forecast_after h n, hy, hf]; rfl, n, hy, hd⟩
  · refine .inr ⟨n + 1, ?_⟩
    rw [yielded_add, hy, yielded_succ, hv]
    rfl

/-- The forecast is `exact n` when the iterator yields exactly `n` more values and then is
done. -/
public theorem forecast_eq_exact_iff {s : Stage DataValue} (n : Nat)
    (h : (DataValue.iterator s).WellFormed) :
    s.forecast = .exact n <-> exists m, s.yielded m = n /\ (s.after m).advance.1 = .done := by
  constructor
  · intro hf
    induction n generalizing s with
    | zero =>
      rcases yields_next h with ⟨_, hd⟩ | ⟨m, hm⟩
      · exact hd
      · rw [forecast_after h m, hm] at hf
        cases hs : (s.after m).forecast <;> rw [hs] at hf <;> cases hf
    | succ n ih =>
      rcases yields_next h with ⟨h0, _⟩ | ⟨m, hm⟩
      · rw [h0] at hf; cases hf
      · have hs : (s.after m).forecast = .exact n := by
          rw [forecast_after h m, hm] at hf
          cases hs : (s.after m).forecast <;> rw [hs] at hf <;> cases hf
          rfl
        obtain ⟨k, hk, hd⟩ := ih (keeps_after keeps_wellFormed h m) hs
        exact ⟨m + k, by rw [yielded_add, hm, hk, Nat.add_comm], by rw [after_add]; exact hd⟩
  · rintro ⟨m, rfl, hd⟩
    have hf := forecast_advance (keeps_after keeps_wellFormed h m)
    simp only [hd] at hf
    rw [forecast_after h m, hf, ahead, Nat.zero_add]

/-- An iterator with the forecast `never` yields without end. -/
public theorem yields_of_never {s : Stage DataValue} (n : Nat)
    (h : (DataValue.iterator s).WellFormed) (hf : s.forecast = .never) :
    exists m, s.yielded m = n := by
  induction n generalizing s with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    rcases yields_next h with ⟨h0, _⟩ | ⟨m, hm⟩
    · rw [h0] at hf; cases hf
    · have hs : (s.after m).forecast = .never := by
        rw [forecast_after h m] at hf
        cases hs : (s.after m).forecast with
        | exact k => rw [hs] at hf; cases hf
        | never => rfl
      obtain ⟨k, hk⟩ := ih (keeps_after keeps_wellFormed h m) hs
      exact ⟨m + k, by rw [yielded_add, hm, hk, Nat.add_comm]⟩

end Kalyx.Proofs.Encoding.Stepping
