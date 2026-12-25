module

public import Kalyx.Spec.Encoding.CollectionCodec
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: stage tables and the positions of enumerations

Facts about `Kalyx.Spec.Encoding.Stages` over any type of values:
* reading the rows of a tree onto a stack puts the tree on it, and whatever stack rows
  were read onto, they are those of its trees (`stackRows`), so a tree has one table and a
  table at most one tree;
* in the table of a tree, every row but the last is named once, and a `zip` and an `apply`
  stand right behind their last child;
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

public theorem size_pos (s : Stage V) : 1 <= s.size := by
  cases s with
  | leaf => exact Nat.le_refl 1
  | _ => simp only [Stage.size, Stage.subtrees, List.length_append, List.length_cons]; omega

public theorem size_zip (l r : Stage V) (p : Option V) :
    (Stage.zip l r p).size = l.size + r.size + 1 := by
  simp [Stage.size, Stage.subtrees, Nat.add_assoc]

public theorem size_apply (kind : ApplyKind) (s : Stage V) (f : Func V) :
    (Stage.apply kind s f).size = s.size + 1 := by
  simp [Stage.size, Stage.subtrees]

public theorem rowsOf_cons (s : Stage V) (stack : List (Stage V)) :
    rowsOf (s :: stack) = rowsOf stack + s.size := by
  simp [rowsOf, Nat.add_comm]

public theorem rows_length (s : Stage V) (base : Nat) : (s.rows base).length = s.size := by
  induction s generalizing base with
  | leaf => rfl
  | zip l r p ihl ihr => simp [Stage.rows, ihl, ihr, size_zip, Nat.add_assoc]
  | apply k s f ih => simp [Stage.rows, ih, size_apply]

/-- Reading the rows of a tree onto the stack that they are made for adds the tree. -/
private theorem foldlM_rows (s : Stage V) (stack : List (Stage V)) :
    (s.rows (rowsOf stack)).foldlM pushRow stack = some (s :: stack) := by
  induction s generalizing stack with
  | leaf => rfl
  | zip l r p ihl ihr =>
    have hl := size_pos l
    have hr := size_pos r
    simp only [Stage.rows, List.foldlM_append, ihl, <- rowsOf_cons, Option.bind_eq_bind,
      Option.bind_some, ihr]
    simp only [List.foldlM_cons, List.foldlM_nil, pushRow, rowsOf_cons]
    rw [ite_eq_left (by omega)]
    rfl
  | apply k s f ih =>
    have hs := size_pos s
    simp only [Stage.rows, List.foldlM_append, ih, Option.bind_eq_bind, Option.bind_some,
      List.foldlM_cons, List.foldlM_nil, pushRow, rowsOf_cons]
    rw [ite_eq_left (by omega)]
    rfl

/-- Reading one row onto a stack adds this row, and leaves a stack that is not empty. -/
public theorem stackRows_pushRow {stack out : List (Stage V)} {row : StageRow V}
    (h : pushRow stack row = some out) :
    Ne out [] /\ stackRows out = stackRows stack ++ [row] := by
  cases row with
  | leaf s => cases h; exact ⟨List.cons_ne_nil _ _, rfl⟩
  | zip l r p =>
    match stack, h with
    | [], h => cases h
    | [_], h => cases h
    | right :: left :: stack, h =>
      simp only [pushRow] at h
      split at h
      · next hc =>
        cases h
        rw [rowsOf_cons right, rowsOf_cons left] at hc
        have hl : l = rowsOf stack + left.size - 1 := by omega
        have hr : r = rowsOf stack + left.size + right.size - 1 := by omega
        refine ⟨List.cons_ne_nil _ _, ?_⟩
        simp only [stackRows, Stage.rows, rowsOf_cons left, hl, hr, List.append_assoc]
      · cases h
  | apply k i f =>
    match stack, h with
    | [], h => cases h
    | s :: stack, h =>
      simp only [pushRow] at h
      split at h
      · next hc =>
        cases h
        rw [rowsOf_cons] at hc
        refine ⟨List.cons_ne_nil _ _, ?_⟩
        rw [stackRows, stackRows, Stage.rows, List.append_assoc, <- hc, Nat.add_sub_cancel]
      · cases h

/-- Reading any rows onto a stack adds them. -/
private theorem stackRows_foldlM {rows : List (StageRow V)} {stack out : List (Stage V)}
    (h : rows.foldlM pushRow stack = some out) : stackRows out = stackRows stack ++ rows := by
  induction rows generalizing stack with
  | nil =>
    obtain rfl : stack = out := Option.some.inj h
    exact (List.append_nil _).symm
  | cons row rows ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨mid, hm, h⟩ := Option.bind_eq_some_iff.mp h
    rw [ih h, (stackRows_pushRow hm).2, List.append_assoc]
    rfl

/-- The table of a tree reads as this tree. -/
public theorem stageOfRows_rows (s : Stage V) : stageOfRows (s.rows 0) = some s := by
  rw [stageOfRows, show (s.rows 0).foldlM pushRow [] = some [s] from foldlM_rows s []]

/-- Only the table of a tree reads as this tree. -/
public theorem rows_of_stageOfRows {rows : List (StageRow V)} {s : Stage V}
    (h : stageOfRows rows = some s) : rows = s.rows 0 := by
  unfold stageOfRows at h
  split at h
  · next root hr => cases h; exact (stackRows_foldlM hr).symm
  · cases h

/-- In the table of a tree, a `zip` stands right behind its right child, and that behind the
left one. -/
public theorem rows_zip {s : Stage V} {base i l r : Nat} {p : Option V}
    (h : (s.rows base)[i]? = some (.zip l r p)) : l < r /\ r + 1 = base + i := by
  induction s generalizing base i with
  | leaf s => cases i <;> simp [Stage.rows] at h
  | zip a b q iha ihb =>
    have ha := size_pos a
    have hb := size_pos b
    rw [Stage.rows, List.append_assoc, List.getElem?_append, rows_length] at h
    split at h
    · exact iha h
    · rw [List.getElem?_append, rows_length] at h
      split at h
      · have := ihb h; omega
      · obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h
        rw [List.getElem_singleton] at he
        simp only [List.length_singleton] at hi
        cases he
        omega
  | apply k s f ih =>
    rw [Stage.rows, List.getElem?_append] at h
    split at h
    · exact ih h
    · obtain ⟨_, he⟩ := List.getElem?_eq_some_iff.mp h
      cases (List.getElem_singleton _).symm.trans he

/-- An `apply` stands right behind its source. -/
public theorem rows_apply {s : Stage V} {base i j : Nat} {k : ApplyKind} {f : Func V}
    (h : (s.rows base)[i]? = some (.apply k j f)) : j + 1 = base + i := by
  induction s generalizing base i with
  | leaf s => cases i <;> simp [Stage.rows] at h
  | zip a b q iha ihb =>
    rw [Stage.rows, List.append_assoc, List.getElem?_append, rows_length] at h
    split at h
    · exact iha h
    · rw [List.getElem?_append, rows_length] at h
      split at h
      · have := ihb h; omega
      · obtain ⟨_, he⟩ := List.getElem?_eq_some_iff.mp h
        cases (List.getElem_singleton _).symm.trans he
  | apply k s f ih =>
    have hs := size_pos s
    rw [Stage.rows, List.getElem?_append, rows_length] at h
    split at h
    · exact ih h
    · obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h
      rw [List.getElem_singleton] at he
      simp only [List.length_singleton] at hi
      cases he
      omega

/-- In the table of a tree, every row but the last is named once, and nothing else is. -/
public theorem countP_names (s : Stage V) (base i : Nat) :
    (s.rows base).countP (StageRow.names i) =
      if base <= i /\ i + 1 < base + s.size then 1 else 0 := by
  induction s generalizing base with
  | leaf s =>
    rw [show (Stage.leaf s).size = 1 from rfl, ite_eq_right (by omega)]
    rfl
  | zip a b q iha ihb =>
    have ha := size_pos a
    have hb := size_pos b
    rw [Stage.rows, List.countP_append, List.countP_append, iha, ihb, size_zip,
      List.countP_singleton]
    simp only [StageRow.names, Bool.or_eq_true, beq_iff_eq]
    (repeat' split) <;> omega
  | apply k s f ih =>
    have hs := size_pos s
    rw [Stage.rows, List.countP_append, ih, size_apply, List.countP_singleton]
    simp only [StageRow.names, beq_iff_eq]
    (repeat' split) <;> omega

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
