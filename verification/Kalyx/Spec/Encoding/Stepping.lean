module

public import Kalyx.Spec.Encoding.Collections

/-!
# Stable value encoding: stepping an iterator

What an iterator gives, as a pure function on its state, so that statements can say that
a decoded iterator goes on like the one that was encoded
(`docs/components/encoding/contract.md#composite-iterators-user-functions-and-programs`).
One step has one of four outcomes: it yields a value, it skips, the iterator is done, or it
stops. A `zip` asks one of its sides in each step, so the step that gives its left value
skips, and so does the step in which a `filter` leaves a value out.

What a user function gives for an argument is a parameter (`Applying`): this module does not
say how a function is evaluated. `ApplyLaws` lists what the statements need of it. Neither
does it say what a step costs and which limits it checks; the integers of a range and of a
count are exact here.
-/

@[expose] public section

namespace Kalyx.Spec.Encoding

/-! ## User functions as a parameter -/

/-- What user functions give: the result of a function for one argument, or none when it
gives none, whatever the reason is. -/
abbrev Applying := Func DataValue -> DataValue -> Option DataValue

/-- The function with canonical captures, in the order of their names. -/
def Func.canonicalize (f : Func DataValue) : Func DataValue :=
  (f.map DataValue.canonicalize).sorted

/-- What the statements on steps need of the results of user functions: they are values that
the library can hold, canonical when the function and the argument are, and they depend on
the function and the argument only up to canonical form. -/
structure ApplyLaws (M : Reval) (T : CommandTable) (apply : Applying) : Prop where
  wellFormed : forall (f : Func DataValue) (v w : DataValue),
    (DataValue.function f).WellFormed -> v.WellFormed -> apply f v = some w -> w.WellFormed
  canonical : forall (f : Func DataValue) (v w : DataValue),
    (DataValue.function f).Canonical -> v.Canonical -> apply f v = some w -> w.Canonical
  accepted : forall (f : Func DataValue) (v w : DataValue),
    (DataValue.function f).Accepted M T -> v.Accepted M T -> apply f v = some w -> w.Accepted M T
  canonicalize : forall (f : Func DataValue) (v : DataValue),
    apply f.canonicalize v.canonicalize = (apply f v).map DataValue.canonicalize

/-! ## Steps -/

/-- The outcome of one step. A step `stops` when a user function gives no result, or a
predicate a result that is neither `true` nor `false`. -/
inductive StepOutcome where
  | yields (value : DataValue)
  | skips
  | done
  | stops

/-- Apply a function to the value of an outcome. -/
def StepOutcome.map (f : DataValue -> DataValue) : StepOutcome -> StepOutcome
  | .yields v => .yields (f v)
  | .skips => .skips
  | .done => .done
  | .stops => .stops

/-- Whether an outcome yields a value. -/
def StepOutcome.isYield : StepOutcome -> Bool
  | .yields _ => true
  | .skips | .done | .stops => false

/-- The payload of the `term` that is the integer `z`: one node, the shape byte `0x17` of a
number and then the fraction of `z` over 1. -/
def integerTerm (z : Int) : List UInt8 :=
  (0x17 :: encodeFraction (RawFraction.mk z 1 Nat.one_pos)).map UInt8.ofNat

/-- An integer as a range or a count yields it: a `term`, not a `number`. -/
def DataValue.ofInt (z : Int) : DataValue :=
  .atom (.structured .term (integerTerm z))

/-- The library can hold every integer that a range or a count yields: `M` accepts the bytes
`integerTerm z` as the payload of a `term` for every `z`. The payload of a `term` is opaque to
this specification, so not every `M` does, and what a step yields could then not be decoded.

The codec of the library is expected to: they are the bytes that the contract gives a number
(`docs/components/encoding/contract.md#term-nodes`), which `write_term` in
`src/encoding/terms.rs` writes for the term that `integer_value` in
`src/value/collection/iteration/driver.rs` makes, and `read_part` there reads. No proof here
covers that code. -/
def Reval.AcceptsIntegers (M : Reval) : Prop :=
  forall z : Int, M.accept (.structured .term) (integerTerm z) = true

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
pair. When the side that it asks is done or stops, so does the `zip`, and keeps a pending
value.

An `apply` asks its source and applies its function to what that yields. A `map` yields the
result; a `filter` yields the value itself when the result is `true`, and skips when it is
`false`. When the function gives nothing else, the step stops and the state stays as it was
before the step, so no value is lost and the next step stops as well. -/
def Stage.advance (apply : Applying) : Stage DataValue -> Prod StepOutcome (Stage DataValue)
  | .leaf s => (s.advance.1, .leaf s.advance.2)
  | .zip left right none =>
    match left.advance apply with
    | (.yields v, left) => (.skips, .zip left right (some v))
    | (outcome, left) => (outcome, .zip left right none)
  | .zip left right (some v) =>
    match right.advance apply with
    | (.yields w, right) => (.yields (.tuple [v, w]), .zip left right none)
    | (outcome, right) => (outcome, .zip left right (some v))
  | .apply kind source f =>
    match source.advance apply with
    | (.yields v, after) =>
      match kind, apply f v with
      | .map, some w => (.yields w, .apply kind after f)
      | .filter, some (.atom (.truth .true)) => (.yields v, .apply kind after f)
      | .filter, some (.atom (.truth .false)) => (.skips, .apply kind after f)
      | _, _ => (.stops, .apply kind source f)
    | (outcome, after) => (outcome, .apply kind after f)

/-- The state after `n` steps. -/
def Stage.after (apply : Applying) : Nat -> Stage DataValue -> Stage DataValue
  | 0, s => s
  | n + 1, s => Stage.after apply n (s.advance apply).2

/-- The outcomes of the first `n` steps. -/
def Stage.outcomes (apply : Applying) : Nat -> Stage DataValue -> List StepOutcome
  | 0, _ => []
  | n + 1, s => (s.advance apply).1 :: Stage.outcomes apply n (s.advance apply).2

/-- The number of values that the first `n` steps yield. -/
def Stage.yielded (apply : Applying) (n : Nat) (s : Stage DataValue) : Nat :=
  (s.outcomes apply n).countP StepOutcome.isYield

end Kalyx.Spec.Encoding

end
