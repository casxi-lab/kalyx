module

public import Kalyx.Spec.Encoding.Programs

/-!
# Stable value encoding: the stages of an iterator

An iterator (`0x49`) is a tree of stages
(`docs/components/encoding/contract.md#composite-iterators-user-functions-and-programs`).
This module defines the eight stages, over any type `V` of the values inside them:

* `LeafStage V`: the stages without a child stage, `cursor` (`0x00`), `range`
  (`0x01`), `count` (`0x02`), `enumeration` (`0x04`) and `repeats` (`0x07`);
* `Stage V`: a leaf, `zip` (`0x03`) of two stages with the value that its left side has
  given and that waits for the right side, or `apply`, a user function that maps
  (`0x05`) or filters (`0x06`) the values of its source;
* `legal`: the state of a stage is one that a constructor or a step makes;
* `forecast`: how many values a stage still gives, that it never finishes, or that this
  cannot be told. The forecast is derived from the state and never encoded;
* `own`: what a stage costs beside the values inside it;
* `rows` and `stageOfRows`: the stage tree as a table in left-before-right
  post-order, in which a `zip` and an `apply` name their children by their positions.

The state of a stage always names what it gives next: `next` of a range or a
count, `index` of a cursor, `positions` of an enumeration. There is no stage for
"finished": a cursor is finished at the length of its list, a range when `next` has
reached or passed `stop`, and an enumeration when `done` is set, which keeps the
last positions.
-/

@[expose] public section

namespace Kalyx.Spec.Encoding

open Kalyx.Spec.Fields (Storage)

variable {V W : Type}

/-! ## Enumerations of positions -/

/-- The three enumerations of positions in lists. -/
inductive EnumKind where
  | product
  | permutation
  | combination
  deriving DecidableEq, Repr

/-- Wire byte of an `EnumKind`. -/
def EnumKind.byte : EnumKind -> Byte
  | .product => 0x00
  | .permutation => 0x01
  | .combination => 0x02

/-- Decode an `EnumKind` byte. -/
def EnumKind.ofByte : Byte -> Dec EnumKind
  | 0x00 => .ok .product
  | 0x01 => .ok .permutation
  | 0x02 => .ok .combination
  | _ => .error .invalid

/-- The lists that the positions of one tuple index, one for each position: the
sources of a product, and `k` times the only source otherwise. -/
def EnumKind.axes (kind : EnumKind) (sources : List (List V)) (k : Nat) : List (List V) :=
  match kind with
  | .product => sources
  | .permutation | .combination => List.replicate k (sources.headD [])

/-- The largest `k` of an enumeration: a product chooses nothing and writes 0, and the
other kinds choose at most all positions of their source. -/
def EnumKind.maxChosen (kind : EnumKind) (sources : List (List V)) : Nat :=
  match kind with
  | .product => 0
  | .permutation | .combination => (sources.headD []).length

/-- Whether position `p` may follow the positions `before`, latest first: a
permutation repeats none, and a combination is strictly ascending. -/
def EnumKind.allows (kind : EnumKind) (before : List Nat) (p : Nat) : Bool :=
  match kind with
  | .product => true
  | .permutation => !before.contains p
  | .combination => before.head?.all fun q => decide (q < p)

/-- Whether a list of positions is one that the enumeration gives: one position for
each axis, below its length and allowed after the ones before it. -/
def EnumKind.admits (kind : EnumKind) : List Nat -> List Nat -> List Nat -> Bool
  | [], _, [] => true
  | n :: lengths, before, p :: ps =>
    decide (p < n) && kind.allows before p && kind.admits lengths (p :: before) ps
  | _, _, _ => false

/-- All lists of positions of an enumeration, in ascending lexicographic order. -/
def EnumKind.tuples (kind : EnumKind) : List Nat -> List Nat -> List (List Nat)
  | [], _ => [[]]
  | n :: lengths, before =>
    ((List.range n).filter (kind.allows before)).flatMap fun p =>
      (kind.tuples lengths (p :: before)).map (p :: .)

/-- The lists of positions of an enumeration from `positions` on, `positions`
included; empty when the enumeration does not give `positions`. -/
def EnumKind.onward (kind : EnumKind) (sources : List (List V)) (k : Nat) (positions : List Nat) :
    List (List Nat) :=
  (kind.tuples ((kind.axes sources k).map List.length) []).dropWhile (. != positions)

/-! ## Stages -/

/-- The stages without a child stage. The source of a cursor and the sources of an
enumeration are lists. -/
inductive LeafStage (V : Type) where
  | cursor (items : List V) (index : Nat)
  | range (next stop step : Int)
  | count (next step : Int)
  | enumeration (kind : EnumKind) (sources : List (List V)) (k : Nat) (positions : List Nat)
      (done : Bool)
  | repeats (value : V)
  deriving DecidableEq, Repr

/-- What a stage does with a user function: `map` gives its result for each value of the
source, and `filter` gives the values for which the result is the truth value `true`. -/
inductive ApplyKind where
  | map
  | filter
  deriving DecidableEq, Repr

/-- A stage: a leaf, the pairs of two stages, or a user function applied to the values of a
stage. `pending` is the value that the left stage has given and that waits for one of the
right stage. -/
inductive Stage (V : Type) where
  | leaf (stage : LeafStage V)
  | zip (left right : Stage V) (pending : Option V)
  | apply (kind : ApplyKind) (source : Stage V) (f : Func V)
  deriving Repr

/-- One row of a stage table: a leaf, or a `zip` or an `apply` with the positions of its
children in the table. -/
inductive StageRow (V : Type) where
  | leaf (stage : LeafStage V)
  | zip (left right : Nat) (pending : Option V)
  | apply (kind : ApplyKind) (source : Nat) (f : Func V)
  deriving Repr

/-- Wire tag of a leaf stage. -/
def LeafStage.tag : LeafStage V -> Byte
  | .cursor .. => 0x00
  | .range .. => 0x01
  | .count .. => 0x02
  | .enumeration .. => 0x04
  | .repeats .. => 0x07

/-- Wire tag of a `zip`. -/
def zipTag : Byte := 0x03

/-- Wire tag of a stage that applies a user function. -/
def ApplyKind.tag : ApplyKind -> Byte
  | .map => 0x05
  | .filter => 0x06

/-- Apply a function to the values inside a leaf stage. -/
def LeafStage.map (f : V -> W) : LeafStage V -> LeafStage W
  | .cursor items index => .cursor (items.map f) index
  | .range next stop step => .range next stop step
  | .count next step => .count next step
  | .enumeration kind sources k positions done =>
    .enumeration kind (sources.map fun s => s.map f) k positions done
  | .repeats value => .repeats (f value)

/-- Apply a function to the values inside a row. -/
def StageRow.map (f : V -> W) : StageRow V -> StageRow W
  | .leaf s => .leaf (s.map f)
  | .zip left right pending => .zip left right (pending.map f)
  | .apply kind source g => .apply kind source (g.map f)

/-- The values that a leaf stage holds, in wire order, where `list` makes the value
of a source from its elements. -/
def LeafStage.held (list : List V -> V) : LeafStage V -> List V
  | .cursor items _ => [list items]
  | .range .. | .count .. => []
  | .enumeration _ sources _ _ _ => sources.map list
  | .repeats value => [value]

/-- The values that a row holds, as `LeafStage.held`; `function` makes the value of a user
function. -/
def StageRow.held (list : List V -> V) (function : Func V -> V) : StageRow V -> List V
  | .leaf s => s.held list
  | .zip _ _ pending => pending.toList
  | .apply _ _ f => [function f]

/-- The integers that a leaf stage writes, in wire order. -/
def LeafStage.numbers : LeafStage V -> List Int
  | .range next stop step => [next, stop, step]
  | .count next step => [next, step]
  | .cursor .. | .enumeration .. | .repeats .. => []

/-- All stages of a tree in left-before-right post-order, the root last. -/
def Stage.subtrees : Stage V -> List (Stage V)
  | .leaf s => [.leaf s]
  | .zip left right pending => left.subtrees ++ right.subtrees ++ [.zip left right pending]
  | .apply kind source f => source.subtrees ++ [.apply kind source f]

/-- The number of stages of a tree. -/
def Stage.size (s : Stage V) : Nat :=
  s.subtrees.length

/-- The values that the root of a tree holds itself, in wire order, as `StageRow.held`. A
stage that applies a function holds one value, the function. -/
def Stage.held (list : List V -> V) (function : Func V -> V) : Stage V -> List V
  | .leaf s => s.held list
  | .zip _ _ pending => pending.toList
  | .apply _ _ f => [function f]

/-- The integers that the root of a tree writes. -/
def Stage.numbers : Stage V -> List Int
  | .leaf s => s.numbers
  | .zip .. | .apply .. => []

/-! ## Legal states -/

/-- The number of integers from `next` in strides of `step` up to, and without,
`stop`. -/
def rangeCount (next stop step : Int) : Nat :=
  let distance := if 0 < step then stop - next else next - stop
  ((distance + step.natAbs - 1) / step.natAbs).toNat

/-- Whether the state of a leaf stage is one that exists:
* a cursor stands at an element or at the end of its list;
* the step of a range or a count is not zero. A range may stand beyond its stop from
  the start;
* a product has `k = 0`; a permutation and a combination have one source and
  `1 <= k`, at most the length of the source. The positions are among those that the
  enumeration gives, and `done` stands at the last of them only.

An enumeration that gives nothing has no legal state. -/
def LeafStage.legal : LeafStage V -> Bool
  | .cursor items index => decide (index <= items.length)
  | .range _ _ step | .count _ step => step != 0
  | .enumeration kind sources k positions done =>
    (kind == .product || (sources.length == 1 && decide (1 <= k))) &&
      decide (k <= kind.maxChosen sources) &&
      kind.admits ((kind.axes sources k).map List.length) [] positions &&
      (!done || (kind.onward sources k positions).length == 1)
  | .repeats _ => true

/-- Whether an enumeration lists as many positions as its kind and its `k` ask for. The
encoding does not write their number, so a state without this property has no spelling of
its own. -/
def LeafStage.spelled : LeafStage V -> Bool
  | .enumeration kind sources k positions _ => positions.length == (kind.axes sources k).length
  | _ => true

/-- Whether the root of a tree is legal. A `zip` takes any value as its pending one, and an
`apply` any function: where the value comes from and how many parameters the function has
are not checked. -/
def Stage.rootLegal : Stage V -> Bool
  | .leaf s => s.legal
  | .zip .. | .apply .. => true

/-! ## Forecasts -/

/-- How many values a stage still gives: exactly `n`, or it never finishes, or the state
does not tell, since a `filter` stands in it. A user function that stops ends the stage
earlier; a forecast does not count on that. -/
inductive Forecast where
  | exact (n : Nat)
  | never
  | unknown
  deriving DecidableEq, Repr

/-- Bytes that a forecast counts in the cost of its stage: `ceil(|n| / 8)`, and nothing
when the stage never finishes or the state does not tell. -/
def Forecast.bytes : Forecast -> Nat
  | .exact n => (n.size + 7) / 8
  | .never | .unknown => 0

/-- The forecast of a stage that gives one more value. -/
def Forecast.succ : Forecast -> Forecast
  | .exact n => .exact (n + 1)
  | .never => .never
  | .unknown => .unknown

/-- The forecast of a stage that finishes with the shorter one of two: nothing is left when
one of them gives nothing more, whatever the other one is, and otherwise the state does not
tell when it does not tell for one of them. -/
def Forecast.min : Forecast -> Forecast -> Forecast
  | .exact m, .exact n => .exact (Nat.min m n)
  | .exact m, .never => .exact m
  | .never, f => f
  | .exact 0, .unknown | .unknown, .exact 0 => .exact 0
  | .exact _, .unknown | .unknown, _ => .unknown

/-- The forecast of a `filter` from the one of its source: a source that gives nothing more
or never finishes stays so, and otherwise the state does not tell. -/
def Forecast.filtered : Forecast -> Forecast
  | .exact 0 => .exact 0
  | .never => .never
  | .exact _ | .unknown => .unknown

/-- The forecast of a leaf stage. -/
def LeafStage.forecast : LeafStage V -> Forecast
  | .cursor items index => .exact (items.length - index)
  | .range next stop step => .exact (rangeCount next stop step)
  | .count .. | .repeats .. => .never
  | .enumeration kind sources k positions done =>
    .exact (if done then 0 else (kind.onward sources k positions).length)

/-- The forecast of a tree. A `zip` finishes with the shorter side, and a pending value
counts as one more of the left side. A `map` gives as many values as its source. -/
def Stage.forecast : Stage V -> Forecast
  | .leaf s => s.forecast
  | .zip left right pending =>
    (if pending.isSome then left.forecast.succ else left.forecast).min right.forecast
  | .apply .map source _ => source.forecast
  | .apply .filter source _ => source.forecast.filtered

/-- Whether no stage of a tree is a `filter`. -/
def Stage.filterless : Stage V -> Bool
  | .leaf _ => true
  | .zip left right _ => left.filterless && right.filterless
  | .apply kind source _ => kind == .map && source.filterless

/-! ## Costs of the stages themselves -/

/-- The cost of a stage without the values that it holds: one node and 16 bytes with
the bytes of its forecast, 8 bytes for each position and each source of an
enumeration, and `(1, |z| + 4)` for each integer. -/
def stageCost (forecast : Forecast) (slots : Nat) (numbers : List Int) : Storage :=
  Storage.mk (1 + numbers.length) (16 + forecast.bytes + 8 * slots + (numbers.map intBytes).sum)

/-- The number of positions and sources of an enumeration. -/
def LeafStage.slots : LeafStage V -> Nat
  | .enumeration _ sources _ positions _ => positions.length + sources.length
  | .cursor .. | .range .. | .count .. | .repeats .. => 0

/-- The cost of the root of a tree without its children and the values that it
holds. -/
def Stage.own : Stage V -> Storage
  | .leaf s => stageCost s.forecast s.slots s.numbers
  | .zip left right pending => stageCost (Stage.zip left right pending).forecast 0 []
  | .apply kind source f => stageCost (Stage.apply kind source f).forecast 0 []

/-! ## Stage tables -/

/-- The table of a tree whose first row has position `base` in the whole table:
the left tree, the right tree, and then the `zip` that names the last row of each. An
`apply` follows its source and names the last row of it. -/
def Stage.rows : Stage V -> Nat -> List (StageRow V)
  | .leaf s, _ => [.leaf s]
  | .zip left right pending, base =>
    left.rows base ++ right.rows (base + left.size) ++
      [.zip (base + left.size - 1) (base + left.size + right.size - 1) pending]
  | .apply kind source f, base => source.rows base ++ [.apply kind (base + source.size - 1) f]

/-- The number of rows that a stack of finished trees, latest first, stands for. -/
def rowsOf (stack : List (Stage V)) : Nat :=
  (stack.map Stage.size).sum

/-- Read one row: a leaf starts a tree, a `zip` joins the two latest trees when it names the
last row of each, and an `apply` stands on the latest tree when it names the last row of
that. Every other position fails, and with it a shared, a later, a missing or an exchanged
child. -/
def pushRow : List (Stage V) -> StageRow V -> Option (List (Stage V))
  | stack, .leaf s => some (.leaf s :: stack)
  | right :: left :: stack, .zip l r pending =>
    if l + 1 = rowsOf (left :: stack) /\ r + 1 = rowsOf (right :: left :: stack) then
      some (.zip left right pending :: stack)
    else none
  | source :: stack, .apply kind i f =>
    if i + 1 = rowsOf (source :: stack) then some (.apply kind source f :: stack) else none
  | _, .zip .. | _, .apply .. => none

/-- The tree of a stage table. A table without rows has none, and neither has a table
with rows that the last one does not reach. -/
def stageOfRows (rows : List (StageRow V)) : Option (Stage V) :=
  match rows.foldlM pushRow [] with
  | some [root] => some root
  | _ => none

/-- Whether a row names the row at position `i` as its child. -/
def StageRow.names (i : Nat) : StageRow V -> Bool
  | .leaf _ => false
  | .zip left right _ => left == i || right == i
  | .apply _ source _ => source == i

end Kalyx.Spec.Encoding

end
