module

public import Kalyx.Spec.Encoding.CollectionCodec
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: stage tables

The rows of a tree of stages in the table that stands for it, over any type of values:
their number is the size of the tree, and whatever stack rows were read onto, they are
those of its trees (`stackRows`).
-/

namespace Kalyx.Proofs.Encoding.StageTables

open Kalyx.Spec.Encoding

variable {V : Type}

/-- The rows of a stack of finished trees, latest first, in the order of the table. -/
@[expose] public def stackRows : List (Stage V) -> List (StageRow V)
  | [] => []
  | s :: stack => stackRows stack ++ s.rows (rowsOf stack)

public theorem size_pos (s : Stage V) : 1 <= s.size := by
  cases s with
  | leaf => exact Nat.le_refl 1
  | zip l r p => simp only [Stage.size, Stage.subtrees, List.length_append, List.length_cons]; omega

public theorem size_zip (l r : Stage V) (p : Option V) :
    (Stage.zip l r p).size = l.size + r.size + 1 := by
  simp [Stage.size, Stage.subtrees, Nat.add_assoc]

public theorem rows_length (s : Stage V) (base : Nat) : (s.rows base).length = s.size := by
  induction s generalizing base with
  | leaf => rfl
  | zip l r p ihl ihr => simp [Stage.rows, ihl, ihr, size_zip, Nat.add_assoc]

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
        have h1 : rowsOf (left :: stack) = rowsOf stack + left.size := by
          simp [rowsOf, Nat.add_comm]
        have h2 : rowsOf (right :: left :: stack) = rowsOf stack + left.size + right.size := by
          rw [<- h1]; simp [rowsOf, Nat.add_comm]
        rw [h1, h2] at hc
        have hl : l = rowsOf stack + left.size - 1 := by omega
        have hr : r = rowsOf stack + left.size + right.size - 1 := by omega
        refine ⟨List.cons_ne_nil _ _, ?_⟩
        simp only [stackRows, Stage.rows, h1, hl, hr, List.append_assoc]
      · cases h

end Kalyx.Proofs.Encoding.StageTables
