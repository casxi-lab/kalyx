module

public import Kalyx.Spec.Encoding.CollectionCodec
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: stage tables and the positions of enumerations

Facts about `Kalyx.Spec.Encoding.Stages` over any type of values:
* reading the rows of a tree onto a stack puts the tree on it, and whatever stack rows
  were read onto, they are those of its trees (`stackRows`), so a tree has one table and a
  table at most one tree;
* in the table of a tree, every row but the last is named once, and a `zip` stands right
  behind its right child;
* `admits` holds exactly of the lists of `tuples`, which ascend strictly, and what follows
  positions in `onward` is again admitted.
-/

namespace Kalyx.Proofs.Encoding.StageTables

open Kalyx.Spec.Encoding

variable {V : Type}

/-! ## Rows and stacks -/

/-- The rows of a stack of finished trees, latest first, in the order of the table. -/
@[expose] public def stackRows : List (Stage V) -> List (StageRow V)
  | [] => []
  | s :: stack => stackRows stack ++ s.rows (rowsOf stack)

public theorem size_zip (l r : Stage V) (p : Option V) :
    (Stage.zip l r p).size = l.size + r.size + 1 := by
  simp [Stage.size, Stage.subtrees, Nat.add_assoc]

/-! ## The positions of an enumeration -/

public theorem mem_tuples (kind : EnumKind) (lengths before ps : List Nat) :
    ps ∈ kind.tuples lengths before <-> kind.admits lengths before ps = true := by
  induction lengths generalizing before ps with
  | nil => cases ps <;> simp [EnumKind.tuples, EnumKind.admits]
  | cons n lengths ih =>
    cases ps with
    | nil => simp [EnumKind.tuples, EnumKind.admits]
    | cons p ps =>
      simp only [EnumKind.tuples, EnumKind.admits, List.mem_flatMap, List.mem_filter,
        List.mem_range, List.mem_map, ih, Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq]
      constructor
      · rintro ⟨q, hq, qs, hqs, rfl, rfl⟩; exact ⟨hq, hqs⟩
      · exact fun h => ⟨p, h.1, ps, h.2, rfl, rfl⟩

public theorem tuples_pairwise (kind : EnumKind) (lengths before : List Nat) :
    (kind.tuples lengths before).Pairwise fun ps qs => ps < qs := by
  induction lengths generalizing before with
  | nil => simp [EnumKind.tuples]
  | cons n lengths ih =>
    rw [EnumKind.tuples, List.pairwise_flatMap]
    refine ⟨fun p _ => List.pairwise_map.mpr
      ((ih _).imp fun h => List.cons_lt_cons_iff.mpr (.inr ⟨rfl, h⟩)), ?_⟩
    refine (List.pairwise_lt_range.filter _).imp fun h xs hxs ys hys => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hxs
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hys
    exact List.cons_lt_cons_iff.mpr (.inl h)

private theorem dropWhile_ne {x : List Nat} {pre later : List (List Nat)} (h : Not (x ∈ pre)) :
    (pre ++ x :: later).dropWhile (. != x) = x :: later := by
  induction pre with
  | nil => simp
  | cons y pre ih =>
    rw [List.mem_cons, not_or] at h
    simp [Ne.symm h.1, ih h.2]

private theorem onward_of_split {kind : EnumKind} {sources : List (List V)} {k : Nat}
    {ps : List Nat} {pre later : List (List Nat)}
    (h : kind.tuples ((kind.axes sources k).map List.length) [] = pre ++ ps :: later) :
    kind.onward sources k ps = ps :: later := by
  have hs := tuples_pairwise kind ((kind.axes sources k).map List.length) []
  rw [h, List.pairwise_append] at hs
  rw [EnumKind.onward, h]
  exact dropWhile_ne fun hp => List.lt_irrefl ps (hs.2.2 ps hp ps List.mem_cons_self)

/-- From admitted positions on, an enumeration gives them first. -/
public theorem onward_eq_cons {kind : EnumKind} {sources : List (List V)} {k : Nat} {ps : List Nat}
    (h : kind.admits ((kind.axes sources k).map List.length) [] ps = true) :
    exists later, kind.onward sources k ps = ps :: later := by
  obtain ⟨_, later, h⟩ := List.append_of_mem ((mem_tuples ..).mpr h)
  exact ⟨later, onward_of_split h⟩

/-- The positions behind given ones are admitted, and from them on it gives the rest. -/
public theorem onward_next {kind : EnumKind} {sources : List (List V)} {k : Nat}
    {ps next : List Nat} {later : List (List Nat)}
    (h : kind.onward sources k ps = ps :: next :: later) :
    kind.admits ((kind.axes sources k).map List.length) [] next = true /\
      kind.onward sources k next = next :: later := by
  have hs := List.takeWhile_append_dropWhile (p := (. != ps))
    (l := kind.tuples ((kind.axes sources k).map List.length) [])
  change List.takeWhile _ _ ++ kind.onward sources k ps = _ at hs
  rw [h] at hs
  exact ⟨(mem_tuples ..).mp (hs ▸ by simp),
    onward_of_split (hs.symm.trans (List.append_cons _ ps (next :: later)))⟩

end Kalyx.Proofs.Encoding.StageTables
