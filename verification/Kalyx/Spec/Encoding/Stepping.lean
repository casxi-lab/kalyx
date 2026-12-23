module

public import Kalyx.Spec.Encoding.Collections

/-!
# Stable value encoding: stepping an iterator

What an iterator gives, as a pure function on its state, so that statements can say that
a decoded iterator goes on like the one that was encoded
(`docs/components/encoding/contract.md#composite-iterators-user-functions-and-programs`).
One step has one of three outcomes: it yields a value, it skips, or the iterator is
done. A `zip` asks one of its sides in each step, so the step that gives its left value
skips.

This module does not say what a step costs and which limits it checks; the integers of
a range and of a count are exact here.
-/

@[expose] public section

namespace Kalyx.Spec.Encoding

/-- The outcome of one step. -/
inductive StepOutcome where
  | yields (value : DataValue)
  | skips
  | done

/-- Apply a function to the value of an outcome. -/
def StepOutcome.map (f : DataValue -> DataValue) : StepOutcome -> StepOutcome
  | .yields v => .yields (f v)
  | .skips => .skips
  | .done => .done

/-- Whether an outcome yields a value. -/
def StepOutcome.isYield : StepOutcome -> Bool
  | .yields _ => true
  | .skips | .done => false

/-- An integer as a value. -/
def DataValue.ofInt (z : Int) : DataValue :=
  .atom (.number (RawFraction.mk z 1 Nat.one_pos))

/-- Whether the next integer of a range has reached or passed the stop. -/
def rangePassed (next stop step : Int) : Bool :=
  if 0 < step then decide (stop <= next) else decide (next <= stop)

/-- The elements that positions choose from their axes. -/
def chosen (axes : List (List DataValue)) (positions : List Nat) : List DataValue :=
  (axes.zip positions).filterMap fun p => p.1[p.2]?

/-- One step of a leaf stage, with the state after it:
* a cursor yields the element at its index;
* a range yields `next` and goes on by `step`; when that reaches or passes `stop`, `stop`
  itself becomes `next`;
* a count does the same without an end, and a repeating stage yields its value forever;
* an enumeration yields the tuple of the elements at its positions and goes on to the next
  positions. After the last ones it keeps them and sets `done`.

A stage that is done stays as it is. -/
def LeafStage.advance : LeafStage DataValue -> Prod StepOutcome (LeafStage DataValue)
  | .cursor items index =>
    match items[index]? with
    | some v => (.yields v, .cursor items (index + 1))
    | none => (.done, .cursor items index)
  | .range next stop step =>
    if rangePassed next stop step then (.done, .range next stop step)
    else
      let after := if rangePassed (next + step) stop step then stop else next + step
      (.yields (.ofInt next), .range after stop step)
  | .count next step => (.yields (.ofInt next), .count (next + step) step)
  | .enumeration kind sources k positions true =>
    (.done, .enumeration kind sources k positions true)
  | .enumeration kind sources k positions false =>
    (.yields (.tuple (chosen (kind.axes sources k) positions)),
      match (kind.onward sources k positions).tail with
      | [] => .enumeration kind sources k positions true
      | after :: _ => .enumeration kind sources k after false)
  | .repeats v => (.yields v, .repeats v)

/-- One step of a tree of stages, with the state after it. A `zip` without a pending value
asks its left side and keeps what it yields; with one it asks its right side and yields the
pair. When the side that it asks is done, the `zip` is done, and keeps a pending
value. -/
def Stage.advance : Stage DataValue -> Prod StepOutcome (Stage DataValue)
  | .leaf s => (s.advance.1, .leaf s.advance.2)
  | .zip left right none =>
    match left.advance with
    | (.yields v, left) => (.skips, .zip left right (some v))
    | (outcome, left) => (outcome, .zip left right none)
  | .zip left right (some v) =>
    match right.advance with
    | (.yields w, right) => (.yields (.tuple [v, w]), .zip left right none)
    | (outcome, right) => (outcome, .zip left right (some v))

/-- The state after `n` steps. -/
def Stage.after : Nat -> Stage DataValue -> Stage DataValue
  | 0, s => s
  | n + 1, s => Stage.after n s.advance.2

/-- The outcomes of the first `n` steps. -/
def Stage.outcomes : Nat -> Stage DataValue -> List StepOutcome
  | 0, _ => []
  | n + 1, s => s.advance.1 :: Stage.outcomes n s.advance.2

/-- The number of values that the first `n` steps yield. -/
def Stage.yielded (n : Nat) (s : Stage DataValue) : Nat :=
  (s.outcomes n).countP StepOutcome.isYield

end Kalyx.Spec.Encoding

end
