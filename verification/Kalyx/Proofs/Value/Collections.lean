module

public import Kalyx.Statements.Value
import Mathlib.Util.CountHeartbeats

/-!
# Value model: proofs for collection operations and `max_depth`

One theorem for each registered statement of `Kalyx.Statements.Value` in this
group, whose type is exactly that statement.
-/

namespace Kalyx.Proofs.Value.Collections

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Value
open Kalyx.Statements.Value

/-! ## Strict total order helpers for record and map key sorting -/

private theorem uint32_eq_of_toNat {a b : UInt32} (h : a.toNat = b.toNat) : a = b := by
  have ha : UInt32.ofNat a.toNat = a := UInt32.ofNat_toNat
  have hb : UInt32.ofNat b.toNat = b := UInt32.ofNat_toNat
  rw [<- ha, <- hb, h]

private theorem compareChars_swap :
    forall a b : List Char, (compareChars a b).swap = compareChars b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | c :: cs, d :: ds => by
    simp only [compareChars]
    by_cases h1 : c.val < d.val
    . have h2 : Not (d.val < c.val) := Nat.not_lt_of_gt h1
      simp [h1, h2]
    . by_cases h2 : d.val < c.val
      . simp [h1, h2]
      . simp [h1, h2, compareChars_swap cs ds]

private theorem compareChars_eq_iff :
    forall a b : List Char, compareChars a b = .eq <-> a = b
  | [], [] => by simp [compareChars]
  | [], _ :: _ => by simp [compareChars]
  | _ :: _, [] => by simp [compareChars]
  | c :: cs, d :: ds => by
    simp only [compareChars, List.cons.injEq]
    by_cases h1 : c.val < d.val
    . have hne : Not (c = d) := fun h => by subst h; exact Nat.lt_irrefl _ h1
      simp [h1, hne]
    . by_cases h2 : d.val < c.val
      . have hne : Not (c = d) := fun h => by subst h; exact Nat.lt_irrefl _ h2
        simp [h1, h2, hne]
      . have hcd : c = d := by
          apply Char.ext
          apply uint32_eq_of_toNat
          have h1' : Not (c.val.toNat < d.val.toNat) := h1
          have h2' : Not (d.val.toNat < c.val.toNat) := h2
          omega
        simp [hcd, compareChars_eq_iff cs ds]

private theorem compareChars_lt_trans :
    forall a b c : List Char,
      compareChars a b = .lt -> compareChars b c = .lt -> compareChars a c = .lt
  | [], [], _, h1, _ => by cases h1
  | [], _ :: _, [], _, h2 => by cases h2
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2
  | c :: cs, d :: ds, e :: es, h1, h2 => by
    simp only [compareChars] at h1 h2
    simp only [compareChars]
    by_cases hcd : c.val < d.val
    . by_cases hde : d.val < e.val
      . have hce : c.val < e.val := Nat.lt_trans hcd hde
        simp [hce]
      . by_cases hed : e.val < d.val
        . simp [hde, hed] at h2
        . have hde_eq : d.val = e.val := by
            apply uint32_eq_of_toNat
            have hde' : Not (d.val.toNat < e.val.toNat) := hde
            have hed' : Not (e.val.toNat < d.val.toNat) := hed
            omega
          have hce : c.val < e.val := by rw [<- hde_eq]; exact hcd
          simp [hce]
    . by_cases hdc : d.val < c.val
      . simp [hcd, hdc] at h1
      . have hcd_eq : c.val = d.val := by
          apply uint32_eq_of_toNat
          have hcd' : Not (c.val.toNat < d.val.toNat) := hcd
          have hdc' : Not (d.val.toNat < c.val.toNat) := hdc
          omega
        simp only [hcd, hdc, ite_false] at h1
        rw [hcd_eq]
        by_cases hde : d.val < e.val
        . simp [hde]
        . by_cases hed : e.val < d.val
          . simp [hde, hed] at h2
          . simp only [hde, hed, ite_false] at h2
            simp only [hde, hed, ite_false]
            exact compareChars_lt_trans cs ds es h1 h2

private theorem compareString_swap (a b : String) :
    (compareString a b).swap = compareString b a :=
  compareChars_swap a.toList b.toList

private theorem compareString_eq_iff (a b : String) :
    compareString a b = .eq <-> a = b := by
  rw [compareString, compareChars_eq_iff]
  exact Iff.intro String.ext (congrArg String.toList)

private theorem compareString_lt_trans {a b c : String}
    (h1 : compareString a b = .lt) (h2 : compareString b c = .lt) :
    compareString a c = .lt :=
  compareChars_lt_trans a.toList b.toList c.toList h1 h2

private theorem stringLt_irrefl (a : String) : Not (stringLt a a) := by
  intro h
  have heq : compareString a a = .eq := (compareString_eq_iff a a).mpr rfl
  rw [stringLt, heq] at h
  cases h

private theorem stringLeDec_total (a b : String) :
    (stringLeDec a b || stringLeDec b a) = true := by
  simp only [stringLeDec]
  cases h : compareString a b
  . simp
  . simp
  . rw [<- compareString_swap a b, h]
    simp

private theorem stringLeDec_trans {a b c : String}
    (h1 : stringLeDec a b = true) (h2 : stringLeDec b c = true) :
    stringLeDec a c = true := by
  simp only [stringLeDec, bne_iff_ne, ne_eq] at h1 h2
  simp only [stringLeDec, bne_iff_ne, ne_eq]
  cases hab : compareString a b
  . cases hbc : compareString b c
    . have hac : compareString a c = .lt := compareString_lt_trans hab hbc
      rw [hac]
      decide
    . have heq : b = c := (compareString_eq_iff b c).mp hbc
      subst heq
      rw [hab]
      decide
    . exact absurd hbc h2
  . have heq : a = b := (compareString_eq_iff a b).mp hab
    subst heq
    exact h2
  . exact absurd hab h1

private theorem compareBool_swap (a b : Bool) : (compareBool a b).swap = compareBool b a := by
  cases a <;> cases b <;> rfl

private theorem compareBool_eq_iff (a b : Bool) : compareBool a b = .eq <-> a = b := by
  cases a <;> cases b <;> simp [compareBool]

private theorem compareBool_lt_trans {a b c : Bool}
    (h1 : compareBool a b = .lt) (h2 : compareBool b c = .lt) : compareBool a c = .lt := by
  cases a <;> cases b <;> cases c <;> simp [compareBool] at h1 h2

private theorem int_compare_swap (a b : Int) : (compare a b).swap = compare b a := by
  simp only [compare, compareOfLessAndEq]
  split_ifs <;> first | rfl | omega

private theorem int_compare_eq_iff (a b : Int) : compare a b = .eq <-> a = b := by
  simp only [compare, compareOfLessAndEq]
  split_ifs <;> simp <;> omega

private theorem int_compare_lt_iff (a b : Int) : compare a b = .lt <-> a < b := by
  simp only [compare, compareOfLessAndEq]
  split_ifs <;> simp <;> omega

private theorem mapKey_cmp_swap (a b : MapKey) : (MapKey.cmp a b).swap = MapKey.cmp b a := by
  cases a <;> cases b
  . exact compareBool_swap _ _
  . rfl
  . rfl
  . rfl
  . exact int_compare_swap _ _
  . rfl
  . rfl
  . rfl
  . exact compareString_swap _ _

private theorem mapKey_cmp_eq_iff (a b : MapKey) : MapKey.cmp a b = .eq <-> a = b := by
  cases a <;> cases b
  . simp [MapKey.cmp, compareBool_eq_iff]
  . simp [MapKey.cmp, MapKey.tag, compare, compareOfLessAndEq]
  . simp [MapKey.cmp, MapKey.tag, compare, compareOfLessAndEq]
  . simp [MapKey.cmp, MapKey.tag, compare, compareOfLessAndEq]
  . simp [MapKey.cmp]
  . simp [MapKey.cmp, MapKey.tag, compare, compareOfLessAndEq]
  . simp [MapKey.cmp, MapKey.tag, compare, compareOfLessAndEq]
  . simp [MapKey.cmp, MapKey.tag, compare, compareOfLessAndEq]
  . simp [MapKey.cmp, compareString_eq_iff]

private theorem mapKey_lt_trans {a b c : MapKey}
    (h1 : MapKey.lt a b) (h2 : MapKey.lt b c) : MapKey.lt a c := by
  simp only [MapKey.lt] at h1 h2
  simp only [MapKey.lt]
  cases a <;> cases b <;> cases c
  . exact compareBool_lt_trans h1 h2
  . rfl
  . rfl
  . simp [MapKey.cmp, MapKey.tag, compare, compareOfLessAndEq] at h2
  . rfl
  . rfl
  . simp [MapKey.cmp, MapKey.tag, compare, compareOfLessAndEq] at h2
  . simp [MapKey.cmp, MapKey.tag, compare, compareOfLessAndEq] at h2
  . rfl
  . simp [MapKey.cmp, MapKey.tag, compare, compareOfLessAndEq] at h1
  . simp [MapKey.cmp, MapKey.tag, compare, compareOfLessAndEq] at h1
  . simp [MapKey.cmp, MapKey.tag, compare, compareOfLessAndEq] at h1
  . simp [MapKey.cmp, MapKey.tag, compare, compareOfLessAndEq] at h2
  . simp only [MapKey.cmp, int_compare_lt_iff] at h1 h2
    simp only [MapKey.cmp, int_compare_lt_iff]
    omega
  . rfl
  . simp [MapKey.cmp, MapKey.tag, compare, compareOfLessAndEq] at h2
  . simp [MapKey.cmp, MapKey.tag, compare, compareOfLessAndEq] at h2
  . rfl
  . simp [MapKey.cmp, MapKey.tag, compare, compareOfLessAndEq] at h1
  . simp [MapKey.cmp, MapKey.tag, compare, compareOfLessAndEq] at h1
  . simp [MapKey.cmp, MapKey.tag, compare, compareOfLessAndEq] at h1
  . simp [MapKey.cmp, MapKey.tag, compare, compareOfLessAndEq] at h1
  . simp [MapKey.cmp, MapKey.tag, compare, compareOfLessAndEq] at h1
  . simp [MapKey.cmp, MapKey.tag, compare, compareOfLessAndEq] at h1
  . simp [MapKey.cmp, MapKey.tag, compare, compareOfLessAndEq] at h2
  . simp [MapKey.cmp, MapKey.tag, compare, compareOfLessAndEq] at h2
  . exact compareString_lt_trans h1 h2

private theorem mapKey_lt_irrefl (a : MapKey) : Not (MapKey.lt a a) := by
  intro h
  have heq : MapKey.cmp a a = .eq := (mapKey_cmp_eq_iff a a).mpr rfl
  rw [MapKey.lt, heq] at h
  cases h

private theorem mapKey_leDec_total (a b : MapKey) :
    (MapKey.leDec a b || MapKey.leDec b a) = true := by
  simp only [MapKey.leDec]
  cases h : MapKey.cmp a b
  . simp
  . simp
  . rw [<- mapKey_cmp_swap a b, h]
    simp

private theorem mapKey_leDec_trans {a b c : MapKey}
    (h1 : MapKey.leDec a b = true) (h2 : MapKey.leDec b c = true) :
    MapKey.leDec a c = true := by
  simp only [MapKey.leDec, bne_iff_ne, ne_eq] at h1 h2
  simp only [MapKey.leDec, bne_iff_ne, ne_eq]
  cases hab : MapKey.cmp a b
  . cases hbc : MapKey.cmp b c
    . have hac : MapKey.cmp a c = .lt := mapKey_lt_trans hab hbc
      rw [hac]
      decide
    . have heq : b = c := (mapKey_cmp_eq_iff b c).mp hbc
      subst heq
      rw [hab]
      decide
    . exact absurd hbc h2
  . have heq : a = b := (mapKey_cmp_eq_iff a b).mp hab
    subst heq
    exact h2
  . exact absurd hab h1

/-! ## General list, `hasNoDup`, and strictly sorted uniqueness helpers -/

private theorem hasNoDup_iff_nodup {B : Type} [DecidableEq B] :
    forall xs : List B, hasNoDup xs = true <-> xs.Nodup
  | [] => by simp [hasNoDup]
  | x :: xs => by
    simp [hasNoDup, hasNoDup_iff_nodup xs]

private theorem pairwise_strict_of_le_nodup {K : Type} {cmp : K -> K -> Ordering}
    (heq : forall a b, cmp a b = .eq <-> a = b) :
    forall ks : List K,
      List.Pairwise (fun a b => (cmp a b != .gt) = true) ks ->
      ks.Nodup ->
      List.Pairwise (fun a b => cmp a b = .lt) ks
  | [], _, _ => List.Pairwise.nil
  | k :: ks, hle, hnd => by
    rw [List.pairwise_cons] at hle
    rw [List.pairwise_cons]
    rw [List.nodup_cons] at hnd
    refine And.intro ?_ (pairwise_strict_of_le_nodup heq ks hle.2 hnd.2)
    intro x hx
    have h1 := hle.1 x hx
    have hne : Not (k = x) := fun he => hnd.1 (by rw [he]; exact hx)
    simp only [bne_iff_ne, ne_eq] at h1
    cases hc : cmp k x
    . rfl
    . exact absurd ((heq k x).mp hc) hne
    . exact absurd hc h1

private theorem eq_of_perm_pairwise_strict {E K : Type} (key : E -> K)
    (lt : K -> K -> Prop)
    (hirrefl : forall k, Not (lt k k))
    (htrans : forall a b c, lt a b -> lt b c -> lt a c) :
    forall s1 s2 : List E,
      s1.Perm s2 ->
      List.Pairwise (fun a b => lt (key a) (key b)) s1 ->
      List.Pairwise (fun a b => lt (key a) (key b)) s2 ->
      s1 = s2
  | [], s2, hperm, _, _ => List.Perm.nil_eq hperm
  | a :: as, [], hperm, _, _ => by
    have hnil := List.Perm.nil_eq hperm.symm
    cases hnil
  | a :: as, b :: bs, hperm, hp1, hp2 => by
    rw [List.pairwise_cons] at hp1 hp2
    have hmem_a : List.Mem a (b :: bs) := hperm.subset (List.Mem.head as)
    have hmem_b : List.Mem b (a :: as) := hperm.symm.subset (List.Mem.head bs)
    rcases List.mem_cons.mp hmem_a with hab | ha_bs
    . subst hab
      have htail : as.Perm bs := (List.perm_cons a).mp hperm
      rw [eq_of_perm_pairwise_strict key lt hirrefl htrans as bs htail hp1.2 hp2.2]
    . rcases List.mem_cons.mp hmem_b with hba | hb_as
      . subst hba
        have htail : as.Perm bs := (List.perm_cons b).mp hperm
        rw [eq_of_perm_pairwise_strict key lt hirrefl htrans as bs htail hp1.2 hp2.2]
      . have h1 : lt (key a) (key b) := hp1.1 b hb_as
        have h2 : lt (key b) (key a) := hp2.1 a ha_bs
        exact absurd (htrans _ _ _ h1 h2) (hirrefl (key a))

private theorem recordFieldsWF_of_forall {A : Type} :
    forall l : List (Prod String (Val A)),
      (forall e, List.Mem e l -> WellFormed e.2) -> RecordFieldsWF l
  | [], _ => trivial
  | (k, v) :: rest, h =>
    And.intro (h (k, v) (List.Mem.head rest))
      (recordFieldsWF_of_forall rest fun e he => h e (List.Mem.tail _ he))

private theorem mapEntriesWF_of_forall {A : Type} :
    forall l : List (Prod MapKey (Val A)),
      (forall e, List.Mem e l -> WellFormed e.2) -> MapEntriesWF l
  | [], _ => trivial
  | (k, v) :: rest, h =>
    And.intro (h (k, v) (List.Mem.head rest))
      (mapEntriesWF_of_forall rest fun e he => h e (List.Mem.tail _ he))

private theorem sortRecordEntries_pairwise_strict {A : Type}
    (l : List (Prod String (Val A))) (hnd : (l.map Prod.fst).Nodup) :
    List.Pairwise (fun a b => stringLt a.1 b.1) (sortRecordEntries l) := by
  have hperm : (sortRecordEntries l).Perm l := List.mergeSort_perm l _
  have hnd' : ((sortRecordEntries l).map Prod.fst).Nodup :=
    (hperm.map Prod.fst).nodup_iff.mpr hnd
  have hsorted : List.Pairwise (fun a b => stringLeDec a.1 b.1 = true) (sortRecordEntries l) := by
    apply List.pairwise_mergeSort
    . intro a b c hab hbc
      exact stringLeDec_trans hab hbc
    . intro a b
      exact stringLeDec_total a.1 b.1
  have hsorted_map : List.Pairwise (fun a b => (compareString a b != .gt) = true)
      ((sortRecordEntries l).map Prod.fst) :=
    List.pairwise_map.mpr hsorted
  have hstrict_map := pairwise_strict_of_le_nodup compareString_eq_iff _ hsorted_map hnd'
  exact List.pairwise_map.mp hstrict_map

private theorem sortMapEntries_pairwise_strict {A : Type}
    (l : List (Prod MapKey (Val A))) (hnd : (l.map Prod.fst).Nodup) :
    List.Pairwise (fun a b => MapKey.lt a.1 b.1) (sortMapEntries l) := by
  have hperm : (sortMapEntries l).Perm l := List.mergeSort_perm l _
  have hnd' : ((sortMapEntries l).map Prod.fst).Nodup :=
    (hperm.map Prod.fst).nodup_iff.mpr hnd
  have hsorted : List.Pairwise (fun a b => MapKey.leDec a.1 b.1 = true) (sortMapEntries l) := by
    apply List.pairwise_mergeSort
    . intro a b c hab hbc
      exact mapKey_leDec_trans hab hbc
    . intro a b
      exact mapKey_leDec_total a.1 b.1
  have hsorted_map : List.Pairwise (fun a b => (MapKey.cmp a b != .gt) = true)
      ((sortMapEntries l).map Prod.fst) :=
    List.pairwise_map.mpr hsorted
  have hstrict_map := pairwise_strict_of_le_nodup mapKey_cmp_eq_iff _ hsorted_map hnd'
  exact List.pairwise_map.mp hstrict_map

/-! ## Nesting depth and cost helpers -/

private theorem nestList_depth {A : Type} (a : A) :
    forall n : Nat, (nestList n (.atom a)).depth = n
  | 0 => rfl
  | n + 1 => by
    simp only [nestList, Val.depth, listMaxDepth, nestList_depth a n]
    omega

private theorem nestList_cost {A : Type} (C : Costing A) (a : A) :
    forall n : Nat,
      cost C (nestList n (.atom a)) =
        Storage.mk (n + (C.atomCost a).nodes) (8 * n + (C.atomCost a).bytes)
  | 0 => by
    simp [nestList, cost]
  | n + 1 => by
    simp only [nestList, cost, costList, nestList_cost C a n, storageAdd,
      containerOverhead, storageZero]
    congr 1 <;> omega

/-- Proves `WellFormedCollectionOperations`. -/
public theorem wellFormedCollectionOperations : WellFormedCollectionOperations := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))))))
  . intro A l v hwf hrec
    simp only [recordOfEntries] at hrec
    split at hrec
    . rename_i hcond
      cases hrec
      simp only [Bool.and_eq_true, List.all_eq_true, hasNoDup_iff_nodup] at hcond
      have hperm : (sortRecordEntries l).Perm l := List.mergeSort_perm l _
      have hstrict := sortRecordEntries_pairwise_strict l hcond.2
      refine And.intro ?_ (Exists.intro (sortRecordEntries l) (And.intro rfl hperm))
      refine And.intro (List.pairwise_map.mpr hstrict) (And.intro ?_ ?_)
      . intro f hf
        exact hcond.1 f (hperm.subset hf)
      . exact recordFieldsWF_of_forall (sortRecordEntries l) fun e he => hwf e (hperm.subset he)
    . cases hrec
  . intro A l l' hperm
    simp only [recordOfEntries]
    have hall : l.all (fun e => isIdentifier e.1) = l'.all (fun e => isIdentifier e.1) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      exact Iff.intro (fun h x hx => h x (hperm.symm.subset hx))
        (fun h x hx => h x (hperm.subset hx))
    have hnd : hasNoDup (l.map Prod.fst) = hasNoDup (l'.map Prod.fst) := by
      apply Bool.eq_iff_iff.mpr
      simp only [hasNoDup_iff_nodup]
      exact (hperm.map Prod.fst).nodup_iff
    rw [hall, hnd]
    split
    . rename_i hcond
      simp only [Bool.and_eq_true, hasNoDup_iff_nodup] at hcond
      have hnd1 : (l.map Prod.fst).Nodup := (hperm.map Prod.fst).nodup_iff.mpr hcond.2
      have hnd2 : (l'.map Prod.fst).Nodup := hcond.2
      have hperm_s : (sortRecordEntries l).Perm (sortRecordEntries l') :=
        (List.mergeSort_perm l _).trans (hperm.trans (List.mergeSort_perm l' _).symm)
      have heq := eq_of_perm_pairwise_strict Prod.fst stringLt stringLt_irrefl
        (fun _ _ _ h1 h2 => compareString_lt_trans h1 h2)
        (sortRecordEntries l) (sortRecordEntries l') hperm_s
        (sortRecordEntries_pairwise_strict l hnd1)
        (sortRecordEntries_pairwise_strict l' hnd2)
      rw [heq]
    . rfl
  . intro A l
    simp only [recordOfEntries]
    split
    . rename_i hcond
      simp only [Bool.and_eq_true, List.all_eq_true, hasNoDup_iff_nodup] at hcond
      constructor
      . intro h; cases h
      . intro hdisj
        cases hdisj with
        | inl hex =>
          cases hex with
          | intro e hpair =>
            have htrue := hcond.1 e hpair.1
            have hfalse := hpair.2
            rw [htrue] at hfalse
            cases hfalse
        | inr hnotnd =>
          exact absurd hcond.2 hnotnd
    . rename_i hcond
      constructor
      . intro _
        simp only [Bool.and_eq_true, List.all_eq_true, hasNoDup_iff_nodup, not_and_or] at hcond
        cases hcond with
        | inl hnotall =>
          left
          have hfalse : l.all (fun e => isIdentifier e.1) = false := by
            cases hall : l.all (fun e => isIdentifier e.1)
            . rfl
            . exfalso
              apply hnotall
              intro x hx
              exact (List.all_eq_true.mp hall) x hx
          have hex := List.all_eq_false.mp hfalse
          cases hex with
          | intro e hpair =>
            exact Exists.intro e (And.intro hpair.1 (by cases hid : isIdentifier e.1 <;> simp_all))
        | inr hnotnd =>
          exact Or.inr hnotnd
      . intro _; rfl
  . intro A l v hwf hmap
    simp only [mapOfEntries] at hmap
    split at hmap
    . rename_i hcond
      cases hmap
      rw [hasNoDup_iff_nodup] at hcond
      have hperm : (sortMapEntries l).Perm l := List.mergeSort_perm l _
      have hstrict := sortMapEntries_pairwise_strict l hcond
      refine And.intro ?_ (Exists.intro (sortMapEntries l) (And.intro rfl hperm))
      refine And.intro (List.pairwise_map.mpr hstrict) ?_
      exact mapEntriesWF_of_forall (sortMapEntries l) fun e he => hwf e (hperm.subset he)
    . cases hmap
  . intro A l l' hperm
    simp only [mapOfEntries]
    have hnd : hasNoDup (l.map Prod.fst) = hasNoDup (l'.map Prod.fst) := by
      apply Bool.eq_iff_iff.mpr
      simp only [hasNoDup_iff_nodup]
      exact (hperm.map Prod.fst).nodup_iff
    rw [hnd]
    split
    . rename_i hcond
      rw [hasNoDup_iff_nodup] at hcond
      have hnd1 : (l.map Prod.fst).Nodup := (hperm.map Prod.fst).nodup_iff.mpr hcond
      have hperm_s : (sortMapEntries l).Perm (sortMapEntries l') :=
        (List.mergeSort_perm l _).trans (hperm.trans (List.mergeSort_perm l' _).symm)
      have heq := eq_of_perm_pairwise_strict Prod.fst MapKey.lt mapKey_lt_irrefl
        (fun _ _ _ h1 h2 => mapKey_lt_trans h1 h2)
        (sortMapEntries l) (sortMapEntries l') hperm_s
        (sortMapEntries_pairwise_strict l hnd1)
        (sortMapEntries_pairwise_strict l' hcond)
      rw [heq]
    . rfl
  . intro A l
    simp only [mapOfEntries]
    split
    . rename_i hcond
      rw [hasNoDup_iff_nodup] at hcond
      exact Iff.intro (fun h => by cases h) (fun hnot => absurd hcond hnot)
    . rename_i hcond
      rw [hasNoDup_iff_nodup] at hcond
      exact Iff.intro (fun _ => hcond) (fun _ => rfl)
  . intro A items i v
    simp only [index]
    cases h : items[i]? <;> simp
  . intro A items i hle
    simp only [index, List.getElem?_eq_none hle]
  . intro B xs lo hi
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
    . intro hlohi hhi
      refine Exists.intro ((xs.drop lo).take (hi - lo)) (And.intro ?_ (And.intro ?_ ?_))
      . have h1 : Not (xs.length < hi) := Nat.not_lt.mpr hhi
        have h2 : Not (hi < lo) := Nat.not_lt.mpr hlohi
        simp [sliceList, h1, h2]
      . simp [List.length_take, List.length_drop]
        omega
      . intro k hk
        simp [hk]
    . simp [sliceList]
    . intro hlt
      simp [sliceList, hlt]
    . intro hhi hlo
      have h1 : Not (xs.length < hi) := Nat.not_lt.mpr hhi
      simp [sliceList, h1, hlo]
  . intro A a b v n m hcat hla hlb
    cases a <;> cases b <;> simp only [concat] at hcat <;> cases hcat
    all_goals simp only [length, ValueOutcome.value.injEq] at hla hlb
    all_goals simp [length, List.length_append, hla, hlb]
  . intro A entries k
    simp only [contains, lookup]
    cases h : findMap k entries <;> simp
  . intro A v
    rfl

/-- Proves `MaxDepthBoundaryEnforcement`. -/
public theorem maxDepthBoundaryEnforcement : MaxDepthBoundaryEnforcement := by
  refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
    (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))))
  . intro ctx maxDepth d henf
    simp only [checkDepthFor, henf, Bool.true_and]
    constructor
    . by_cases h : maxDepth < d <;> simp [h]
    . by_cases h : maxDepth < d
      . have hnot : Not (d <= maxDepth) := by omega
        simp [h, hnot]
      . have hle : d <= maxDepth := by omega
        simp [h, hle]
  . intro ctx maxDepth d henf
    simp [checkDepthFor, henf]
  . intro A a n
    exact nestList_depth a n
  . intro A C a n
    exact nestList_cost C a n
  . intro A C a hnodes hbytes
    rw [nestList_depth, nestList_cost]
    refine And.intro rfl (And.intro rfl ?_)
    simp only [checkStorage, storageAdd, storageZero, Limits.default]
    have h1 : Not (8192 < 8191 + (C.atomCost a).nodes) := by omega
    have h2 : Not (262144 < 65528 + (C.atomCost a).bytes) := by omega
    simp [h1, h2]

end Kalyx.Proofs.Value.Collections
