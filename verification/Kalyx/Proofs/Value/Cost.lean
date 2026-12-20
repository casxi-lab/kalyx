module

public import Kalyx.Statements.Value
import Mathlib.Util.CountHeartbeats

/-!
# Value model: proofs for storage cost formulas and unified limits

One theorem for each registered statement of `Kalyx.Statements.Value` in this
group, whose type is exactly that statement.
-/

namespace Kalyx.Proofs.Value.Cost

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Value
open Kalyx.Statements.Value

private theorem cost_nodes_pos {A : Type} (C : Costing A) (v : Val A) :
    1 <= (cost C v).nodes := by
  cases v with
  | atom a => exact C.nodes_pos a
  | text chars => simp [cost, stringCost]
  | list items => simp [cost, storageAdd, containerOverhead]
  | tuple items => simp [cost, storageAdd, containerOverhead]
  | record fields => simp [cost, storageAdd, containerOverhead]
  | map entries => simp [cost, storageAdd, containerOverhead]

private theorem costList_append {A : Type} (C : Costing A) :
    forall xs ys : List (Val A),
      costList C (xs ++ ys) = storageAdd (costList C xs) (costList C ys)
  | [], ys => by
    simp [costList, storageAdd, storageZero]
  | x :: xs, ys => by
    simp only [List.cons_append, costList, costList_append C xs ys, storageAdd]
    congr 1 <;> omega

private theorem cost_le_costList_of_mem {A : Type} (C : Costing A) (v : Val A) :
    forall items : List (Val A), List.Mem v items -> storageLe (cost C v) (costList C items)
  | [], h => by cases h
  | x :: xs, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    . simp only [costList, storageAdd, storageLe]
      exact And.intro (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    . have ih := cost_le_costList_of_mem C v xs hmem
      simp only [storageLe] at ih
      simp only [costList, storageAdd, storageLe]
      exact And.intro (Nat.le_trans ih.1 (Nat.le_add_left _ _))
        (Nat.le_trans ih.2 (Nat.le_add_left _ _))

private theorem length_le_costList_nodes {A : Type} (C : Costing A) :
    forall items : List (Val A), items.length <= (costList C items).nodes
  | [] => Nat.le_refl 0
  | x :: xs => by
    have hx := cost_nodes_pos C x
    have hxs := length_le_costList_nodes C xs
    simp only [List.length_cons, costList, storageAdd]
    omega

private theorem findRecord_filter_ne {A : Type} (m name : String) (hne : Not (m = name)) :
    forall l : List (Prod String (Val A)),
      findRecord m (l.filter fun b => b.1 != name) = findRecord m l
  | [] => rfl
  | (k, v) :: rest => by
    by_cases hkn : k = name
    . subst hkn
      have hnm : Not (k = m) := fun h => hne h.symm
      simp [List.filter, findRecord, hnm, findRecord_filter_ne m k hne rest]
    . have hne_bool : (k != name) = true := by
        simp [bne_iff_ne, hkn]
      simp [List.filter, hne_bool, findRecord, findRecord_filter_ne m name hne rest]

private theorem nodup_map_fst_filter {A : Type} (p : Prod String (Val A) -> Bool) :
    forall l : List (Prod String (Val A)),
      (l.map Prod.fst).Nodup -> ((l.filter p).map Prod.fst).Nodup
  | [], _ => by simp
  | (k, v) :: rest, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have ih := nodup_map_fst_filter p rest hnd.2
    cases hp : p (k, v)
    . simp [List.filter, hp, ih]
    . simp only [List.filter, hp, List.map_cons, List.nodup_cons]
      refine And.intro ?_ ih
      intro hmem
      cases List.mem_map.mp hmem with
      | intro e hpair =>
        have he_rest : List.Mem e rest := (List.mem_filter.mp hpair.1).1
        exact hnd.1 (List.mem_map.mpr (Exists.intro e (And.intro he_rest hpair.2)))

/-- Proves `StorageCostFormulas`. -/
public theorem storageCostFormulas : StorageCostFormulas := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))
  . intro A C
    exact And.intro rfl (And.intro rfl (And.intro rfl rfl))
  . intro A C chars
    rfl
  . intro A C name v rest
    simp only [cost, costRecord, storageAdd, containerOverhead, keyExtra]
    congr 1 <;> omega
  . intro A C k v rest
    simp only [cost, costMap, storageAdd, containerOverhead, keyExtra]
    congr 1 <;> omega
  . intro A C v
    exact cost_nodes_pos C v
  . intro A C xs ys
    constructor
    . simp only [cost, costList_append, storageAdd, containerOverhead]
      congr 1 <;> omega
    . simp only [cost, costList_append, storageAdd, containerOverhead]
      congr 1 <;> omega
  . intro A C xs ys
    simp only [cost, stringCost, storageAdd, containerOverhead, List.map_append, List.sum_append]
    congr 1
    omega
  . intro A C items v hmem
    have hle := cost_le_costList_of_mem C v items hmem
    simp only [storageLe] at hle
    simp only [cost, storageAdd, containerOverhead, storageLe]
    exact And.intro (And.intro (by omega) (by omega)) (by omega)
  . intro A C items
    exact length_le_costList_nodes C items

/-- Proves `UnifiedLimitsAdmission`. -/
public theorem unifiedLimitsAdmission : UnifiedLimitsAdmission := by
  refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
    (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
    (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))))))))
  . intro lim retained candidate
    simp only [checkStorage, storageAdd]
    refine And.intro ?_ (And.intro ?_ ?_)
    . by_cases h1 : lim.maxNodes < retained.nodes + candidate.nodes
      . simp [h1]
      . by_cases h2 : lim.maxStorageBytes < retained.bytes + candidate.bytes <;> simp [h1, h2]
    . by_cases h1 : lim.maxNodes < retained.nodes + candidate.nodes
      . have hnot : Not (retained.nodes + candidate.nodes <= lim.maxNodes) := by omega
        simp [h1, hnot]
      . have hle : retained.nodes + candidate.nodes <= lim.maxNodes := by omega
        by_cases h2 : lim.maxStorageBytes < retained.bytes + candidate.bytes <;> simp [h1, hle, h2]
    . by_cases h1 : lim.maxNodes < retained.nodes + candidate.nodes
      . have hnot : Not (retained.nodes + candidate.nodes <= lim.maxNodes) := by omega
        simp [h1, hnot]
      . have hle1 : retained.nodes + candidate.nodes <= lim.maxNodes := by omega
        by_cases h2 : lim.maxStorageBytes < retained.bytes + candidate.bytes
        . have hnot2 : Not (retained.bytes + candidate.bytes <= lim.maxStorageBytes) := by omega
          simp [h1, h2, hnot2]
        . have hle2 : retained.bytes + candidate.bytes <= lim.maxStorageBytes := by omega
          simp [h1, h2, hle1, hle2]
  . intro a b
    simp only [checkedAddStorage, storageAdd]
    refine And.intro ?_ (And.intro ?_ ?_)
    . by_cases h1 : u64Max < a.nodes + b.nodes
      . simp [h1]
      . by_cases h2 : u64Max < a.bytes + b.bytes <;> simp [h1, h2]
    . by_cases h1 : u64Max < a.nodes + b.nodes
      . have hnot : Not (a.nodes + b.nodes <= u64Max) := by omega
        simp [h1, hnot]
      . have hle : a.nodes + b.nodes <= u64Max := by omega
        by_cases h2 : u64Max < a.bytes + b.bytes <;> simp [h1, hle, h2]
    . by_cases h1 : u64Max < a.nodes + b.nodes
      . have hnot : Not (a.nodes + b.nodes <= u64Max) := by omega
        simp [h1, hnot]
      . have hle1 : a.nodes + b.nodes <= u64Max := by omega
        by_cases h2 : u64Max < a.bytes + b.bytes
        . have hnot2 : Not (a.bytes + b.bytes <= u64Max) := by omega
          simp [h1, h2, hnot2]
        . have hle2 : a.bytes + b.bytes <= u64Max := by omega
          simp [h1, h2, hle1, hle2]
  . intro A C lim retained a b v
    cases a with
    | text xs =>
      cases b with
      | text ys =>
        have hpred : Storage.mk 1 (8 + (xs.map Char.utf8Size).sum + (ys.map Char.utf8Size).sum) =
            cost C (.text (xs ++ ys)) := by
          simp only [cost, stringCost, List.map_append, List.sum_append]
          congr 1
          omega
        simp only [concatChecked, concat, produceChecked, hpred]
        cases hchk : checkStorage lim retained (cost C (.text (xs ++ ys))) <;>
          (simp [ValueOutcome.bind]; intro h; subst h; simp [hchk])
      | atom _ | list _ | tuple _ | record _ | map _ =>
        exact Iff.intro (fun h => by cases h) (fun h => by cases h.1)
    | list xs =>
      cases b with
      | list ys =>
        have hpred : storageAdd containerOverhead (storageAdd (costList C xs) (costList C ys)) =
            cost C (.list (xs ++ ys)) := by
          simp [cost, costList_append]
        simp only [concatChecked, concat, produceChecked, hpred]
        cases hchk : checkStorage lim retained (cost C (.list (xs ++ ys))) <;>
          (simp [ValueOutcome.bind]; intro h; subst h; simp [hchk])
      | atom _ | text _ | tuple _ | record _ | map _ =>
        exact Iff.intro (fun h => by cases h) (fun h => by cases h.1)
    | tuple xs =>
      cases b with
      | tuple ys =>
        have hpred : storageAdd containerOverhead (storageAdd (costList C xs) (costList C ys)) =
            cost C (.tuple (xs ++ ys)) := by
          simp [cost, costList_append]
        simp only [concatChecked, concat, produceChecked, hpred]
        cases hchk : checkStorage lim retained (cost C (.tuple (xs ++ ys))) <;>
          (simp [ValueOutcome.bind]; intro h; subst h; simp [hchk])
      | atom _ | text _ | list _ | record _ | map _ =>
        exact Iff.intro (fun h => by cases h) (fun h => by cases h.1)
    | atom _ | record _ | map _ =>
      cases b <;> exact Iff.intro (fun h => by cases h) (fun h => by cases h.1)
  . intro A C lim frames e e' name v hass
    simp only [Env.assignChecked] at hass
    split at hass
    . cases hass
    . split at hass
      . cases hass
      . cases hchk : checkStorage lim frames (e.predictStorage C name v)
        . rw [hchk] at hass
          simp only [ValueOutcome.bind] at hass
          split at hass
          . cases hass
          . cases hass
            refine And.intro ?_ (And.intro ?_ (And.intro rfl (And.intro ?_ ?_)))
            . simp [Env.lookup, findRecord]
            . intro m hne
              simp only [Env.lookup, findRecord]
              have hne' : Not (name = m) := fun h => hne h.symm
              simp [hne', Env.without, findRecord_filter_ne m name hne]
            . simpa [Env.storage, Env.predictStorage, costRecord] using hchk
            . intro hnd
              simp only [List.map_cons, List.nodup_cons, Env.without]
              refine And.intro ?_ (nodup_map_fst_filter _ e.bindings hnd)
              intro hmem
              cases List.mem_map.mp hmem with
              | intro b hpair =>
                have hbne := (List.mem_filter.mp hpair.1).2
                simp [hpair.2] at hbne
        . rw [hchk] at hass; cases hass
        . rw [hchk] at hass; cases hass
        . rw [hchk] at hass; cases hass
        . rw [hchk] at hass; cases hass
  . intro A C lim frames e name v hno
    simp only [Env.defineAtomic]
    cases hass : e.assignChecked C lim frames name v
    . exact absurd hass (hno _)
    . rfl
    . rfl
    . rfl
    . rfl

end Kalyx.Proofs.Value.Cost
