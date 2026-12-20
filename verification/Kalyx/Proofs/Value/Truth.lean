module

public import Kalyx.Statements.Value
import Mathlib.Util.CountHeartbeats

/-!
# Value model: proofs for unified Truth, equality, and MapKey order

One theorem for each registered statement of `Kalyx.Statements.Value` in this
group, whose type is exactly that statement.
-/

namespace Kalyx.Proofs.Value.Truth

open Kalyx.Spec.Value
open Kalyx.Statements.Value

private theorem uint32_eq_of_toNat {a b : UInt32} (h : a.toNat = b.toNat) : a = b := by
  have ha : UInt32.ofNat a.toNat = a := UInt32.ofNat_toNat
  have hb : UInt32.ofNat b.toNat = b := UInt32.ofNat_toNat
  rw [<- ha, <- hb, h]

private theorem truth_and_sound {a b : Truth} {P Q : Prop}
    (ha : a.Sound P) (hb : b.Sound Q) : (Truth.and a b).Sound (P /\ Q) := by
  cases a <;> cases b <;> constructor
  . intro h; cases h
  . intro _ hpq; exact ha.2 rfl hpq.1
  . intro h; cases h
  . intro _ hpq; exact ha.2 rfl hpq.1
  . intro h; cases h
  . intro _ hpq; exact ha.2 rfl hpq.1
  . intro h; cases h
  . intro _ hpq; exact hb.2 rfl hpq.2
  . intro _; exact And.intro (ha.1 rfl) (hb.1 rfl)
  . intro h; cases h
  . intro h; cases h
  . intro h; cases h
  . intro h; cases h
  . intro _ hpq; exact hb.2 rfl hpq.2
  . intro h; cases h
  . intro h; cases h
  . intro h; cases h
  . intro h; cases h

private theorem truth_sound_iff {t : Truth} {P Q : Prop}
    (ht : t.Sound P) (hiff : P <-> Q) : t.Sound Q :=
  And.intro (fun h => hiff.mp (ht.1 h)) (fun h hq => ht.2 h (hiff.mpr hq))

private theorem truth_ofDecide_sound (P : Prop) [Decidable P] :
    (Truth.ofDecide P).Sound P := by
  by_cases h : P
  . simp [Truth.ofDecide, Truth.Sound, h]
  . simp [Truth.ofDecide, Truth.Sound, h]

private theorem truth_and_false_right (a : Truth) : Truth.and a .false = .false := by
  cases a <;> rfl

private theorem truth_false_sound {P : Prop} (h : Not P) : Truth.Sound .false P :=
  And.intro (fun hf => by cases hf) (fun _ => h)

mutual
private theorem equal_sound {A : Type} (eq : A -> A -> Truth)
    (heq : forall a b, (eq a b).Sound (a = b)) :
    forall v w : Val A, (equal eq v w).Sound (v = w)
  | .atom a, .atom b => by
    simp only [equal]
    exact truth_sound_iff (heq a b) (by simp)
  | .text xs, .text ys => by
    simp only [equal]
    exact truth_sound_iff (truth_ofDecide_sound (xs = ys)) (by simp)
  | .list xs, .list ys => by
    simp only [equal]
    exact truth_sound_iff (equalList_sound eq heq xs ys) (by simp)
  | .tuple xs, .tuple ys => by
    simp only [equal]
    exact truth_sound_iff (equalList_sound eq heq xs ys) (by simp)
  | .record xs, .record ys => by
    simp only [equal]
    exact truth_sound_iff (equalRecord_sound eq heq xs ys) (by simp)
  | .map xs, .map ys => by
    simp only [equal]
    exact truth_sound_iff (equalMap_sound eq heq xs ys) (by simp)
  | .atom _, .text _ | .atom _, .list _ | .atom _, .tuple _ | .atom _, .record _ | .atom _, .map _
  | .text _, .atom _ | .text _, .list _ | .text _, .tuple _ | .text _, .record _ | .text _, .map _
  | .list _, .atom _ | .list _, .text _ | .list _, .tuple _ | .list _, .record _ | .list _, .map _
  | .tuple _, .atom _ | .tuple _, .text _ | .tuple _, .list _ | .tuple _, .record _ | .tuple _, .map _
  | .record _, .atom _ | .record _, .text _ | .record _, .list _ | .record _, .tuple _ | .record _, .map _
  | .map _, .atom _ | .map _, .text _ | .map _, .list _ | .map _, .tuple _ | .map _, .record _ => by
    simp only [equal]
    exact truth_false_sound (fun h => by cases h)

private theorem equalList_sound {A : Type} (eq : A -> A -> Truth)
    (heq : forall a b, (eq a b).Sound (a = b)) :
    forall xs ys : List (Val A), (equalList eq xs ys).Sound (xs = ys)
  | [], [] => by
    simp [equalList, Truth.Sound]
  | [], _ :: _ => by
    simp only [equalList]
    exact truth_false_sound (fun h => by cases h)
  | _ :: _, [] => by
    simp only [equalList]
    exact truth_false_sound (fun h => by cases h)
  | x :: xs, y :: ys => by
    simp only [equalList]
    exact truth_sound_iff
      (truth_and_sound (equal_sound eq heq x y) (equalList_sound eq heq xs ys))
      (by simp)

private theorem equalRecord_sound {A : Type} (eq : A -> A -> Truth)
    (heq : forall a b, (eq a b).Sound (a = b)) :
    forall xs ys : List (Prod String (Val A)), (equalRecord eq xs ys).Sound (xs = ys)
  | [], [] => by
    simp [equalRecord, Truth.Sound]
  | [], _ :: _ => by
    simp only [equalRecord]
    exact truth_false_sound (fun h => by cases h)
  | _ :: _, [] => by
    simp only [equalRecord]
    exact truth_false_sound (fun h => by cases h)
  | (m, x) :: xs, (n, y) :: ys => by
    simp only [equalRecord]
    exact truth_sound_iff
      (truth_and_sound
        (truth_and_sound (truth_ofDecide_sound (m = n)) (equal_sound eq heq x y))
        (equalRecord_sound eq heq xs ys))
      (by simp)

private theorem equalMap_sound {A : Type} (eq : A -> A -> Truth)
    (heq : forall a b, (eq a b).Sound (a = b)) :
    forall xs ys : List (Prod MapKey (Val A)), (equalMap eq xs ys).Sound (xs = ys)
  | [], [] => by
    simp [equalMap, Truth.Sound]
  | [], _ :: _ => by
    simp only [equalMap]
    exact truth_false_sound (fun h => by cases h)
  | _ :: _, [] => by
    simp only [equalMap]
    exact truth_false_sound (fun h => by cases h)
  | (k, x) :: xs, (l, y) :: ys => by
    simp only [equalMap]
    exact truth_sound_iff
      (truth_and_sound
        (truth_and_sound (truth_ofDecide_sound (k = l)) (equal_sound eq heq x y))
        (equalMap_sound eq heq xs ys))
      (by simp)
end

private theorem equalList_length_ne {A : Type} (eq : A -> A -> Truth) :
    forall (xs ys : List (Val A)), Not (xs.length = ys.length) -> equalList eq xs ys = .false
  | [], [], h => absurd rfl h
  | [], _ :: _, _ => by simp [equalList]
  | _ :: _, [], _ => by simp [equalList]
  | _ :: xs, _ :: ys, h => by
    have h' : Not (xs.length = ys.length) := fun heq => h (by simp [heq])
    simp only [equalList, equalList_length_ne eq xs ys h', truth_and_false_right]

private theorem beq_symm_of_eq {B : Type} [BEq B] [LawfulBEq B] (a b : B) :
    (a == b) = (b == a) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact Iff.intro Eq.symm Eq.symm

mutual
private theorem storedEq_refl {A : Type} (eqA : A -> A -> Bool)
    (hrefl : forall a, eqA a a = true) :
    forall v : Val A, storedEq eqA v v = true
  | .atom a => by simp [storedEq, hrefl a]
  | .text xs => by simp [storedEq]
  | .list xs => by simp [storedEq, storedEqList_refl eqA hrefl xs]
  | .tuple xs => by simp [storedEq, storedEqList_refl eqA hrefl xs]
  | .record xs => by simp [storedEq, storedEqRecord_refl eqA hrefl xs]
  | .map xs => by simp [storedEq, storedEqMap_refl eqA hrefl xs]

private theorem storedEqList_refl {A : Type} (eqA : A -> A -> Bool)
    (hrefl : forall a, eqA a a = true) :
    forall xs : List (Val A), storedEqList eqA xs xs = true
  | [] => by simp [storedEqList]
  | x :: xs => by
    simp [storedEqList, storedEq_refl eqA hrefl x, storedEqList_refl eqA hrefl xs]

private theorem storedEqRecord_refl {A : Type} (eqA : A -> A -> Bool)
    (hrefl : forall a, eqA a a = true) :
    forall xs : List (Prod String (Val A)), storedEqRecord eqA xs xs = true
  | [] => by simp [storedEqRecord]
  | (_, x) :: xs => by
    simp [storedEqRecord, storedEq_refl eqA hrefl x, storedEqRecord_refl eqA hrefl xs]

private theorem storedEqMap_refl {A : Type} (eqA : A -> A -> Bool)
    (hrefl : forall a, eqA a a = true) :
    forall xs : List (Prod MapKey (Val A)), storedEqMap eqA xs xs = true
  | [] => by simp [storedEqMap]
  | (_, x) :: xs => by
    simp [storedEqMap, storedEq_refl eqA hrefl x, storedEqMap_refl eqA hrefl xs]
end

mutual
private theorem storedEq_symm {A : Type} (eqA : A -> A -> Bool)
    (hsymm : forall a b, eqA a b = eqA b a) :
    forall v w : Val A, storedEq eqA v w = storedEq eqA w v
  | .atom a, .atom b => by simp [storedEq, hsymm a b]
  | .text xs, .text ys => by
    simp only [storedEq]
    exact beq_symm_of_eq xs ys
  | .list xs, .list ys => by simp [storedEq, storedEqList_symm eqA hsymm xs ys]
  | .tuple xs, .tuple ys => by simp [storedEq, storedEqList_symm eqA hsymm xs ys]
  | .record xs, .record ys => by simp [storedEq, storedEqRecord_symm eqA hsymm xs ys]
  | .map xs, .map ys => by simp [storedEq, storedEqMap_symm eqA hsymm xs ys]
  | .atom _, .text _ | .atom _, .list _ | .atom _, .tuple _ | .atom _, .record _ | .atom _, .map _
  | .text _, .atom _ | .text _, .list _ | .text _, .tuple _ | .text _, .record _ | .text _, .map _
  | .list _, .atom _ | .list _, .text _ | .list _, .tuple _ | .list _, .record _ | .list _, .map _
  | .tuple _, .atom _ | .tuple _, .text _ | .tuple _, .list _ | .tuple _, .record _ | .tuple _, .map _
  | .record _, .atom _ | .record _, .text _ | .record _, .list _ | .record _, .tuple _ | .record _, .map _
  | .map _, .atom _ | .map _, .text _ | .map _, .list _ | .map _, .tuple _ | .map _, .record _ => by
    simp [storedEq]

private theorem storedEqList_symm {A : Type} (eqA : A -> A -> Bool)
    (hsymm : forall a b, eqA a b = eqA b a) :
    forall xs ys : List (Val A), storedEqList eqA xs ys = storedEqList eqA ys xs
  | [], [] => by simp [storedEqList]
  | [], _ :: _ => by simp [storedEqList]
  | _ :: _, [] => by simp [storedEqList]
  | x :: xs, y :: ys => by
    simp [storedEqList, storedEq_symm eqA hsymm x y, storedEqList_symm eqA hsymm xs ys]

private theorem storedEqRecord_symm {A : Type} (eqA : A -> A -> Bool)
    (hsymm : forall a b, eqA a b = eqA b a) :
    forall xs ys : List (Prod String (Val A)), storedEqRecord eqA xs ys = storedEqRecord eqA ys xs
  | [], [] => by simp [storedEqRecord]
  | [], _ :: _ => by simp [storedEqRecord]
  | _ :: _, [] => by simp [storedEqRecord]
  | (m, x) :: xs, (n, y) :: ys => by
    simp [storedEqRecord, beq_symm_of_eq m n, storedEq_symm eqA hsymm x y,
      storedEqRecord_symm eqA hsymm xs ys]

private theorem storedEqMap_symm {A : Type} (eqA : A -> A -> Bool)
    (hsymm : forall a b, eqA a b = eqA b a) :
    forall xs ys : List (Prod MapKey (Val A)), storedEqMap eqA xs ys = storedEqMap eqA ys xs
  | [], [] => by simp [storedEqMap]
  | [], _ :: _ => by simp [storedEqMap]
  | _ :: _, [] => by simp [storedEqMap]
  | (k, x) :: xs, (l, y) :: ys => by
    simp [storedEqMap, beq_symm_of_eq k l, storedEq_symm eqA hsymm x y,
      storedEqMap_symm eqA hsymm xs ys]
end

mutual
private theorem storedEq_trans {A : Type} (eqA : A -> A -> Bool)
    (htrans : forall a b c, eqA a b = true -> eqA b c = true -> eqA a c = true) :
    forall u v w : Val A, storedEq eqA u v = true -> storedEq eqA v w = true ->
      storedEq eqA u w = true
  | .atom a, v, w, h1, h2 => by
    cases v <;> simp only [storedEq] at h1 <;> try cases h1
    cases w <;> simp only [storedEq] at h2 <;> try cases h2
    simp only [storedEq]
    exact htrans a _ _ h1 h2
  | .text xs, v, w, h1, h2 => by
    cases v <;> simp only [storedEq] at h1 <;> try cases h1
    cases w <;> simp only [storedEq] at h2 <;> try cases h2
    simp only [beq_iff_eq] at h1 h2
    simp only [storedEq, beq_iff_eq]
    exact h1.trans h2
  | .list xs, v, w, h1, h2 => by
    cases v <;> simp only [storedEq] at h1 <;> try cases h1
    cases w <;> simp only [storedEq] at h2 <;> try cases h2
    simp only [storedEq]
    exact storedEqList_trans eqA htrans xs _ _ h1 h2
  | .tuple xs, v, w, h1, h2 => by
    cases v <;> simp only [storedEq] at h1 <;> try cases h1
    cases w <;> simp only [storedEq] at h2 <;> try cases h2
    simp only [storedEq]
    exact storedEqList_trans eqA htrans xs _ _ h1 h2
  | .record xs, v, w, h1, h2 => by
    cases v <;> simp only [storedEq] at h1 <;> try cases h1
    cases w <;> simp only [storedEq] at h2 <;> try cases h2
    simp only [storedEq]
    exact storedEqRecord_trans eqA htrans xs _ _ h1 h2
  | .map xs, v, w, h1, h2 => by
    cases v <;> simp only [storedEq] at h1 <;> try cases h1
    cases w <;> simp only [storedEq] at h2 <;> try cases h2
    simp only [storedEq]
    exact storedEqMap_trans eqA htrans xs _ _ h1 h2

private theorem storedEqList_trans {A : Type} (eqA : A -> A -> Bool)
    (htrans : forall a b c, eqA a b = true -> eqA b c = true -> eqA a c = true) :
    forall xs ys zs : List (Val A),
      storedEqList eqA xs ys = true -> storedEqList eqA ys zs = true ->
      storedEqList eqA xs zs = true
  | [], ys, zs, h1, h2 => by
    cases ys <;> simp only [storedEqList] at h1 <;> try cases h1
    cases zs <;> simp only [storedEqList] at h2 <;> try cases h2
    simp [storedEqList]
  | x :: xs, ys, zs, h1, h2 => by
    cases ys <;> simp only [storedEqList] at h1 <;> try cases h1
    cases zs <;> simp only [storedEqList] at h2 <;> try cases h2
    simp only [Bool.and_eq_true] at h1 h2
    simp only [storedEqList, Bool.and_eq_true]
    exact And.intro (storedEq_trans eqA htrans x _ _ h1.1 h2.1)
      (storedEqList_trans eqA htrans xs _ _ h1.2 h2.2)

private theorem storedEqRecord_trans {A : Type} (eqA : A -> A -> Bool)
    (htrans : forall a b c, eqA a b = true -> eqA b c = true -> eqA a c = true) :
    forall xs ys zs : List (Prod String (Val A)),
      storedEqRecord eqA xs ys = true -> storedEqRecord eqA ys zs = true ->
      storedEqRecord eqA xs zs = true
  | [], ys, zs, h1, h2 => by
    cases ys <;> simp only [storedEqRecord] at h1 <;> try cases h1
    cases zs <;> simp only [storedEqRecord] at h2 <;> try cases h2
    simp [storedEqRecord]
  | (m1, x) :: xs, ys, zs, h1, h2 => by
    cases ys with
    | nil => simp only [storedEqRecord] at h1; cases h1
    | cons py ys' =>
      cases py with
      | mk m2 y =>
        cases zs with
        | nil => simp only [storedEqRecord] at h2; cases h2
        | cons pz zs' =>
          cases pz with
          | mk m3 z =>
            simp only [storedEqRecord, Bool.and_eq_true, beq_iff_eq] at h1 h2
            simp only [storedEqRecord, Bool.and_eq_true, beq_iff_eq]
            exact And.intro (And.intro (h1.1.1.trans h2.1.1) (storedEq_trans eqA htrans x y z h1.1.2 h2.1.2))
              (storedEqRecord_trans eqA htrans xs ys' zs' h1.2 h2.2)

private theorem storedEqMap_trans {A : Type} (eqA : A -> A -> Bool)
    (htrans : forall a b c, eqA a b = true -> eqA b c = true -> eqA a c = true) :
    forall xs ys zs : List (Prod MapKey (Val A)),
      storedEqMap eqA xs ys = true -> storedEqMap eqA ys zs = true ->
      storedEqMap eqA xs zs = true
  | [], ys, zs, h1, h2 => by
    cases ys <;> simp only [storedEqMap] at h1 <;> try cases h1
    cases zs <;> simp only [storedEqMap] at h2 <;> try cases h2
    simp [storedEqMap]
  | (k1, x) :: xs, ys, zs, h1, h2 => by
    cases ys with
    | nil => simp only [storedEqMap] at h1; cases h1
    | cons py ys' =>
      cases py with
      | mk k2 y =>
        cases zs with
        | nil => simp only [storedEqMap] at h2; cases h2
        | cons pz zs' =>
          cases pz with
          | mk k3 z =>
            simp only [storedEqMap, Bool.and_eq_true, beq_iff_eq] at h1 h2
            simp only [storedEqMap, Bool.and_eq_true, beq_iff_eq]
            exact And.intro (And.intro (h1.1.1.trans h2.1.1) (storedEq_trans eqA htrans x y z h1.1.2 h2.1.2))
              (storedEqMap_trans eqA htrans xs ys' zs' h1.2 h2.2)
end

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

/-- Proves `UnifiedTruthAlgebra`. -/
public theorem unifiedTruthAlgebra : UnifiedTruthAlgebra := by
  refine And.intro ?_ (And.intro rfl (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro ?_
    (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl rfl))))))))))))))
  . intro b
    cases b <;> rfl
  . intro a b
    cases a <;> cases b <;> rfl
  . intro a b c
    cases a <;> cases b <;> cases c <;> rfl
  . intro a
    cases a <;> exact And.intro rfl rfl
  . intro a b P Q ha hb
    exact truth_and_sound ha hb
  . intro t
    cases t <;> exact And.intro rfl rfl

/-- Proves `StructuralEqualitySoundness`. -/
public theorem structuralEqualitySoundness : StructuralEqualitySoundness := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . intro A eq heq v w
    exact equal_sound eq heq v w
  . intro A eq xs ys hne
    simp only [equal]
    exact equalList_length_ne eq xs ys hne
  . intro A eq a xs
    simp [equal]
  . intro A eqA hrefl hsymm htrans
    exact And.intro (storedEq_refl eqA hrefl)
      (And.intro (storedEq_symm eqA hsymm) (storedEq_trans eqA htrans))

/-- Proves `MapKeyTotalOrder`. -/
public theorem mapKeyTotalOrder : MapKeyTotalOrder := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro rfl (And.intro ?_ (And.intro ?_ (And.intro rfl (And.intro rfl rfl)))))))))
  . intro a h
    have heq : MapKey.cmp a a = .eq := (mapKey_cmp_eq_iff a a).mpr rfl
    rw [MapKey.lt, heq] at h
    cases h
  . intro a b c h1 h2
    exact mapKey_lt_trans h1 h2
  . intro a b
    cases hc : MapKey.cmp a b
    . exact Or.inl hc
    . exact Or.inr (Or.inl ((mapKey_cmp_eq_iff a b).mp hc))
    . right
      right
      rw [MapKey.lt, <- mapKey_cmp_swap a b, hc]
      rfl
  . intro a b
    refine And.intro Iff.rfl (And.intro (mapKey_cmp_eq_iff a b) ?_)
    constructor
    . intro h
      rw [MapKey.lt, <- mapKey_cmp_swap a b, h]
      rfl
    . intro h
      have hswap : (MapKey.cmp b a).swap = MapKey.cmp a b := mapKey_cmp_swap b a
      rw [<- hswap, h]
      rfl
  . intro b n s
    exact And.intro rfl (And.intro rfl rfl)
  . intro m n hmn
    exact (int_compare_lt_iff m n).mpr hmn
  . intro s t hst
    exact hst

end Kalyx.Proofs.Value.Truth
