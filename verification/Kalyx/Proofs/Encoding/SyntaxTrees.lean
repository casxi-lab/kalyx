module

public import Kalyx.Spec.Encoding.ProgramCodec
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: trees of syntax, shared proof layer

What proofs about `SyntaxTree` use:
* `syntaxTree_induct`: a property passes from the children of a node to the node;
* one equation for a node for `encode`, `cost`, `depth`, `fields` and `accepted`, and when a
  node is `fits` or `spelled`;
* which positions agree: a body and the position inside it (`fits_inner`), and where a block
  stands, which does not depend on the position (`children_takesBlock`). A tree that fits is
  spelled (`spelled_of_fits`);
* `layer_of_admits`: only a statement can count nothing in the depth;
* `decimal_iff`: the test of `Shape.legal` for a denominator is that it divides a power of ten.
-/

namespace Kalyx.Proofs.Encoding.SyntaxTrees

open Kalyx.Spec.Fields (Storage)
open Kalyx.Spec.Value (MapKey containerOverhead keyExtra storageAdd stringCost)
open Kalyx.Spec.Encoding

/-! ## Folds and induction -/

section Fold

variable {R : Type} (m : Shape -> List R -> R)

private theorem foldTrees_eq (ts : List SyntaxTree) :
    foldTrees m ts = ts.map (SyntaxTree.fold m) := by
  induction ts with | nil => simp [foldTrees] | cons _ _ ih => simp [foldTrees, ih]

private theorem fold_node (h : Shape) (ts : List SyntaxTree) :
    (SyntaxTree.node h ts).fold m = m h (ts.map (SyntaxTree.fold m)) := by
  simp only [SyntaxTree.fold, foldTrees_eq]

end Fold

/-- Induction on trees: a property holds of every tree when it passes from the children of a
node to the node. -/
@[elab_as_elim]
public theorem syntaxTree_induct {motive : SyntaxTree -> Prop}
    (node : forall h ts, (forall t, t ∈ ts -> motive t) -> motive (.node h ts))
    (t : SyntaxTree) : motive t :=
  SyntaxTree.rec (motive_1 := motive) (motive_2 := fun ts => forall t, t ∈ ts -> motive t) node
    (fun _ h => absurd h List.not_mem_nil) (fun _ _ h hs => List.forall_mem_cons.mpr ⟨h, hs⟩) t

/-! ## The equations of a node -/

public theorem encode_node (h : Shape) (ts : List SyntaxTree) : (SyntaxTree.node h ts).encode =
    h.code.toList ++ h.encode ++ ts.flatMap SyntaxTree.encode :=
  (fold_node _ h ts).trans (congrArg (h.code.toList ++ h.encode ++ .) List.flatMap_def.symm)

public theorem cost_node (h : Shape) (ts : List SyntaxTree) : (SyntaxTree.node h ts).cost =
    storageAdd h.cost (storageSum (ts.map SyntaxTree.cost)) :=
  fold_node _ h ts

public theorem depth_node (h : Shape) (ts : List SyntaxTree) : (SyntaxTree.node h ts).depth =
    h.layer + deepest (ts.map SyntaxTree.depth) :=
  fold_node _ h ts

public theorem fields_node (h : Shape) (ts : List SyntaxTree) : (SyntaxTree.node h ts).fields =
    h.fields ++ ts.flatMap SyntaxTree.fields :=
  (fold_node _ h ts).trans (congrArg (h.fields ++ .) List.flatMap_def.symm)

public theorem accepted_node (T : CommandTable) (h : Shape) (ts : List SyntaxTree) :
    (SyntaxTree.node h ts).accepted T = (h.accepted T && ts.all fun t => t.accepted T) :=
  (fold_node _ h ts).trans (congrArg (h.accepted T && .) List.all_map)

public theorem fits_node (p : Position) (h : Shape) (ts : List SyntaxTree) :
    (SyntaxTree.node h ts).fits p = true <-> p.admits h.code = true /\ h.legal = true /\
      (h.children p).length = ts.length /\
        forall q t, (q, t) ∈ (h.children p).zip ts -> t.fits q = true := by
  rw [SyntaxTree.fits, fold_node]
  simp only [List.length_map, List.zip_map_right, List.all_map, Bool.and_eq_true, List.all_eq_true,
    beq_iff_eq, and_assoc, Prod.forall]
  rfl

private theorem fold_isBlock {R : Type} (m : Shape -> List (Prod Bool R) -> R) (t : SyntaxTree) :
    (t.fold (R := Prod Bool R) fun h rs => (h.code.isNone, m h rs)).1 = t.isBlock := by
  cases t; rw [fold_node]; rfl

private theorem map_eq_map_iff {A B C : Type} (f : A -> C) (g : B -> C) (xs : List A)
    (ys : List B) : ys.map g = xs.map f <->
      xs.length = ys.length /\ forall x y, (x, y) ∈ xs.zip ys -> g y = f x := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih => cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq, ih, List.length_cons, Nat.add_right_cancel_iff,
        List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, or_imp, forall_and, and_imp,
        forall_eq_apply_imp_iff, forall_eq]
      exact and_left_comm

/-- With one element each, the second elements of the pairs are the elements of the second
list. -/
public theorem forall_zip_right {A B : Type} {xs : List A} {ys : List B}
    (h : xs.length = ys.length) (P : B -> Prop) :
    (forall x y, (x, y) ∈ xs.zip ys -> P y) <-> forall y, y ∈ ys -> P y := by
  have hm : (xs.zip ys).map Prod.snd = ys := List.map_snd_zip (Nat.le_of_eq h.symm)
  conv => rhs; rw [<- hm]
  simp only [List.mem_map, Prod.exists]
  exact ⟨fun h y ⟨x, z, hz, he⟩ => he ▸ h x z hz, fun h x y hy => h y ⟨x, y, hy, rfl⟩⟩

/-! ## Positions -/

/-- The number of children, and where a block stands, do not depend on the position. -/
private theorem children_takesBlock (p q : Position) (h : Shape) :
    (h.children p).map Position.takesBlock = (h.children q).map Position.takesBlock := by
  cases h <;> simp only [Shape.children, List.map_replicate] <;> rfl

public theorem spelled_node (p : Position) (h : Shape) (ts : List SyntaxTree) :
    (SyntaxTree.node h ts).spelled = true <-> (h.children p).length = ts.length /\
      forall q t, (q, t) ∈ (h.children p).zip ts ->
        t.spelled = true /\ t.isBlock = q.takesBlock := by
  rw [SyntaxTree.spelled, fold_node, children_takesBlock _ p]
  simp only [List.map_map, List.all_map, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  have he (m : Shape -> List (Prod Bool Bool) -> Bool) :
      ts.map (Prod.fst ∘ SyntaxTree.fold (R := Prod Bool Bool) fun h rs =>
          (h.code.isNone, m h rs)) =
        ts.map SyntaxTree.isBlock := List.map_congr_left fun t _ => fold_isBlock m t
  rw [he, map_eq_map_iff]
  constructor
  · exact fun h => ⟨h.2.1, fun q t ht =>
      ⟨(forall_zip_right h.2.1 (fun t => t.spelled = true)).mpr h.1 q t ht, h.2.2 q t ht⟩⟩
  · exact fun h => ⟨(forall_zip_right h.1 (fun t => t.spelled = true)).mp
      fun q t ht => (h.2 q t ht).1, h.1, fun q t ht => (h.2 q t ht).2⟩

private theorem inner_inner (p : Position) : p.inner.inner = p.inner := by
  cases p with
  | body mode => cases mode <;> rfl
  | _ => rfl

private theorem children_inner (p : Position) (h : Shape) : h.children p.inner = h.children p := by
  unfold Shape.children; rw [inner_inner]

private theorem admits_inner (p : Position) (c : Option Byte) : p.inner.admits c = p.admits c := by
  unfold Position.admits; rw [inner_inner]

/-- A tree fits as the body of a function when it fits at the position inside. -/
public theorem fits_inner (p : Position) (t : SyntaxTree) : t.fits p.inner = t.fits p := by
  cases t; rw [Bool.eq_iff_iff, fits_node, fits_node, children_inner, admits_inner]

/-- A position takes a shape without a code exactly when it takes a block. -/
public theorem takesBlock_of_admits {p : Position} {c : Option Byte} (h : p.admits c = true) :
    c.isNone = p.takesBlock := by
  unfold Position.admits at h; unfold Position.takesBlock
  generalize p.inner = q at h
  cases q <;> cases c <;> first | rfl | cases h

/-- A tree that fits has a spelling of its own, and is a block where one stands. -/
public theorem spelled_of_fits {p : Position} {t : SyntaxTree} (h : t.fits p = true) :
    t.spelled = true /\ t.isBlock = p.takesBlock := by
  induction t using syntaxTree_induct generalizing p with
  | node s ts ih =>
    have h := (fits_node p s ts).mp h
    exact ⟨(spelled_node p s ts).mpr ⟨h.2.2.1, fun q t ht =>
      ih t (List.of_mem_zip ht).2 (h.2.2.2 q t ht)⟩, takesBlock_of_admits h.1⟩

/-- No position other than a statement takes the code of a statement. -/
public theorem not_admits_statement {p : Position} (hp : forall last, Ne p (.statement last))
    (c : Nat) (h1 : 0x1B <= c) (h2 : c <= 0x20) : p.admits (some c) = false := by
  have hq (last : Bool) : Ne p.inner (.statement last) := by
    cases p with
    | body mode => cases mode <;> exact fun h => nomatch h
    | statement last => exact absurd rfl (hp last)
    | _ => exact fun h => nomatch h
  unfold Position.admits
  generalize p.inner = q at hq
  cases q with
  | statement last => exact absurd rfl (hq last)
  | value core => cases core <;> simp [Byte] <;> omega
  | body | block => rfl
  | _ => simp [Byte]; omega

/-- A shape that a position other than a statement takes counts one level. -/
public theorem layer_of_admits {p : Position} (hp : forall last, Ne p (.statement last))
    {h : Shape} (ha : p.admits h.code = true) : h.layer = 1 := by
  cases h <;> first
    | rfl
    | (rw [Shape.code, not_admits_statement hp _ (by decide) (by decide)] at ha; cases ha)

/-! ## Costs and fields -/

/-- Every node costs at least one node. -/
public theorem syntax_cost_pos (t : SyntaxTree) : 1 <= t.cost.nodes := by
  obtain ⟨h, ts⟩ := t
  have hh : 1 <= h.cost.nodes := by
    cases h <;> simp [Shape.cost, stringCost, containerOverhead, storageAdd, keyExtra,
      FunctionHead.names]
  rw [cost_node]
  exact Nat.le_trans hh (Nat.le_add_right _ _)

/-- Syntax holds no atom. -/
public theorem syntax_no_atom (t : SyntaxTree) (a : Part1Value) :
    Not (WireField.atom a ∈ t.fields) := by
  have hk (k : MapKey) : Not (WireField.atom a ∈ MapKey.wireFields k) := by
    cases k <;> simp [MapKey.wireFields]
  have ho (o : Operand) : Not (WireField.atom a ∈ o.fields) := by
    cases o <;> simp [Operand.fields, Ident.wireField]
  induction t using syntaxTree_induct with
  | node h ts ih =>
    rw [fields_node, List.mem_append, List.mem_flatMap]
    rintro (hm | ⟨t, ht, hm⟩)
    · cases h <;> simp [Shape.fields, Ident.wireField, hk, ho] at hm
    · exact ih t ht hm

/-! ## Decimal denominators -/

private theorem dvd_ten_pow (n : Nat) (den k : Nat) (hk : Dvd.dvd den (10 ^ k))
    (hn : den < 2 ^ n) : Dvd.dvd den (10 ^ n) := by
  induction n generalizing den k with
  | zero =>
    obtain rfl : den = 0 := Nat.lt_one_iff.mp hn
    exact absurd (Nat.zero_dvd.mp hk) (Nat.ne_of_gt (Nat.pow_pos (by decide)))
  | succ n ih =>
    by_cases hc : Nat.Coprime den 10
    · rw [(Nat.Coprime.pow_right k hc).eq_one_of_dvd hk]; exact Nat.one_dvd _
    · cases k with
      | zero => rw [Nat.dvd_one.mp hk]; exact Nat.one_dvd _
      | succ k =>
        have hg : 0 < Nat.gcd den 10 := Nat.gcd_pos_of_pos_right den (by decide)
        obtain ⟨e, he⟩ := Nat.gcd_dvd_left den 10
        obtain ⟨t, ht⟩ := Nat.gcd_dvd_right den 10
        have hd : Dvd.dvd e (10 ^ k * t) := by
          refine Nat.dvd_of_mul_dvd_mul_left hg ?_
          rw [<- he, Nat.mul_left_comm, <- ht]; exact hk
        have hco : Nat.Coprime e t := by
          have h := Nat.coprime_div_gcd_div_gcd hg
          rwa [Nat.div_eq_of_eq_mul_right hg he, Nat.div_eq_of_eq_mul_right hg ht] at h
        have hlt : e < 2 ^ n := by
          have h2 : 2 * e <= Nat.gcd den 10 * e :=
            Nat.mul_le_mul_right e (Nat.lt_of_le_of_ne hg (Ne.symm hc))
          rw [<- he] at h2
          rw [Nat.pow_succ] at hn
          omega
        rw [he, Nat.pow_succ, Nat.mul_comm]
        exact Nat.mul_dvd_mul (ih e k (hco.dvd_of_dvd_mul_right hd) hlt) (Nat.gcd_dvd_right den 10)

/-- A denominator divides some power of ten exactly when it divides the one that
`Shape.legal` looks at. -/
public theorem decimal_iff (den : Nat) :
    10 ^ den.size % den = 0 <-> exists k, Dvd.dvd den (10 ^ k) :=
  ⟨fun h => ⟨_, Nat.dvd_of_mod_eq_zero h⟩,
    fun ⟨k, h⟩ => Nat.mod_eq_zero_of_dvd (dvd_ten_pow _ den k h (Nat.lt_size_self den))⟩

end Kalyx.Proofs.Encoding.SyntaxTrees
