module

public import Kalyx.Spec.Encoding.Stages

/-!
# Stable value encoding: composite values, their costs and limits

`DataValue` extends the values of the first part (`Part1Value`, here the atoms) by the
six kinds of the second part, `text` (`0x44`), `list` (`0x45`), `tuple` (`0x46`),
`record` (`0x47`), `map` (`0x48`) and `iterator` (`0x49`), and the three of the third
part, `function` (`0x4A`), `program` (`0x4B`) and `stream` (`0x4D`). This module defines,
for such values:

* `Measure` and `DataValue.fold`: a function on values given by one case for each
  kind, from the results for the values inside;
* `canonicalize`, `Canonical` and `Same`: atoms in canonical form, and the entries of
  records and maps and the captures of functions in strictly ascending order of their
  keys. The syntax of a program or a function has one form only;
* `WellFormed`: no repeated key, a legal state of every stage, and syntax that fits where
  it stands (`SyntaxTree.fits`). Only such values exist in the library;
* `cost`, `depth`, and the fields that are compared with a limit;
* `Accepted` and `FitsBody`, as for the first part, of which both are the conditions
  on the atoms. `Accepted` also has the conditions on the names in programs and functions.

The costs of containers, strings and keys are those of
`docs/components/value/contract.md#storage-cost-formulas`, with the constants of
`Kalyx.Spec.Value.Cost`; the cost of a stage is `stageCost` and that of a node of syntax
`Shape.cost`, which define them. Depth, legal states and limits follow
`docs/components/encoding/contract.md`.
-/

@[expose] public section

namespace Kalyx.Spec.Encoding

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Value
  (Limits MapKey Val ValueKind compareString containerOverhead keyExtra storageAdd storageZero
   stringCost stringLeDec)

/-! ## Values and functions on them -/

/-- The state of a random stream: the key, the counter of its next draw, and the path of
labels that leads to it from the root stream. The type does not bound the counter and the
labels, which are 64-bit numbers of the library; `WireField.check` does. -/
structure StreamState where
  key : List UInt8
  key_length : key.length = 32
  counter : Nat
  path : List Nat
  deriving DecidableEq, Repr

/-- The data values. A list is an iterator source as a list of values, so no other kind can
stand there. -/
inductive DataValue where
  | atom (a : Part1Value)
  | text (chars : List Char)
  | list (items : List DataValue)
  | tuple (items : List DataValue)
  | record (fields : List (Prod Ident DataValue))
  | map (entries : List (Prod MapKey DataValue))
  | iterator (root : Stage DataValue)
  | function (f : Func DataValue)
  | program (body : SyntaxTree)
  | stream (state : StreamState)

/-- A function on values, given by one case for each kind from the results for the
values inside. -/
structure Measure (R : Type) where
  atom : Part1Value -> R
  text : List Char -> R
  list : List R -> R
  tuple : List R -> R
  record : List (Prod Ident R) -> R
  map : List (Prod MapKey R) -> R
  iterator : Stage R -> R
  function : Func R -> R
  program : SyntaxTree -> R
  stream : StreamState -> R

mutual
/-- The function that `m` gives. -/
def DataValue.fold {R : Type} (m : Measure R) : DataValue -> R
  | .atom a => m.atom a
  | .text chars => m.text chars
  | .list items => m.list (foldList m items)
  | .tuple items => m.tuple (foldList m items)
  | .record fields => m.record (foldFields m fields)
  | .map entries => m.map (foldEntries m entries)
  | .iterator root => m.iterator (foldStage m root)
  | .function f => m.function (foldFunc m f)
  | .program body => m.program body
  | .stream state => m.stream state

/-- `DataValue.fold` on every element of a list. -/
def foldList {R : Type} (m : Measure R) : List DataValue -> List R
  | [] => []
  | v :: vs => v.fold m :: foldList m vs

/-- `DataValue.fold` on every value of a record. -/
def foldFields {R : Type} (m : Measure R) : List (Prod Ident DataValue) -> List (Prod Ident R)
  | [] => []
  | (x, v) :: es => (x, v.fold m) :: foldFields m es

/-- `DataValue.fold` on every value of a map. -/
def foldEntries {R : Type} (m : Measure R) :
    List (Prod MapKey DataValue) -> List (Prod MapKey R)
  | [] => []
  | (k, v) :: es => (k, v.fold m) :: foldEntries m es

/-- `DataValue.fold` on every element of every source. -/
def foldSources {R : Type} (m : Measure R) : List (List DataValue) -> List (List R)
  | [] => []
  | s :: ss => foldList m s :: foldSources m ss

/-- `DataValue.fold` on the values inside a leaf stage. -/
def foldLeaf {R : Type} (m : Measure R) : LeafStage DataValue -> LeafStage R
  | .cursor items index => .cursor (foldList m items) index
  | .range next stop step => .range next stop step
  | .count next step => .count next step
  | .enumeration kind sources k positions done =>
    .enumeration kind (foldSources m sources) k positions done
  | .repeats value => .repeats (value.fold m)

/-- `DataValue.fold` on the pending value of a `zip`. -/
def foldPending {R : Type} (m : Measure R) : Option DataValue -> Option R
  | none => none
  | some v => some (v.fold m)

/-- `DataValue.fold` on the captured values of a function. -/
def foldFunc {R : Type} (m : Measure R) : Func DataValue -> Func R
  | .mk head body captures => .mk head body (foldFields m captures)

/-- `DataValue.fold` on the values inside a tree of stages. -/
def foldStage {R : Type} (m : Measure R) : Stage DataValue -> Stage R
  | .leaf s => .leaf (foldLeaf m s)
  | .zip left right pending =>
    .zip (foldStage m left) (foldStage m right) (foldPending m pending)
  | .apply kind source f => .apply kind (foldStage m source) (foldFunc m f)
end

/-- The kind of a value. -/
def DataValue.kind : DataValue -> ValueKind
  | .atom a => a.kind
  | .text _ => .text
  | .list _ => .list
  | .tuple _ => .tuple
  | .record _ => .record
  | .map _ => .map
  | .iterator _ => .iterator
  | .function _ => .userFunction
  | .program _ => .program
  | .stream _ => .randomStream

/-- Canonical 1-byte wire tag of a value. -/
def DataValue.tag (v : DataValue) : Byte :=
  v.kind.descriptor.tag

/-! ## Canonical form -/

/-- Strict UTF-8 order of two record keys. -/
def Ident.ltDec (x y : Ident) : Bool :=
  compareString x.name y.name == .lt

/-- Entries in ascending order of their keys, entries with one key in the order in which
they came. -/
def sortKeyed {K V : Type} (le : K -> K -> Bool) (es : List (Prod K V)) : List (Prod K V) :=
  es.mergeSort fun a b => le a.1 b.1

/-- A function with its captures in the order of their names. -/
def Func.sorted {V : Type} (f : Func V) : Func V :=
  { f with captures := sortKeyed (fun x y => stringLeDec x.name y.name) f.captures }

/-- A tree of stages with the captures of every function that it applies in the order of
their names. The values inside the stages stay as they are. -/
def Stage.sorted {V : Type} : Stage V -> Stage V
  | .leaf s => .leaf s
  | .zip left right pending => .zip left.sorted right.sorted pending
  | .apply kind source f => .apply kind source.sorted f.sorted

/-- Canonicalize a value prior to encoding: canonicalize every atom, and bring the
entries of every record and map and the captures of every function, also of one that a stage
applies, into the order of their keys. The syntax of a function or a program stays as it is,
and so does a stream. -/
def DataValue.canonicalize : DataValue -> DataValue :=
  DataValue.fold {
    atom := fun a => .atom a.canonicalize
    text := .text
    list := .list
    tuple := .tuple
    record := fun es => .record (sortKeyed (fun x y => stringLeDec x.name y.name) es)
    map := fun es => .map (sortKeyed MapKey.leDec es)
    iterator := fun root => .iterator root.sorted
    function := fun f => .function f.sorted
    program := .program
    stream := .stream }

/-- Whether every record satisfies `names` on its keys and every function on the names of
its captures, every map `keys` on its keys, every leaf stage `leaf`, and the syntax of
every function and program `code` with the position where it stands, at every depth. The
definition of a function stands like the one of a local function, as a statement that is not
the last one. -/
def DataValue.everywhere (names : List Ident -> Bool) (keys : List MapKey -> Bool)
    (leaf : LeafStage Bool -> Bool) (code : Position -> SyntaxTree -> Bool) : DataValue -> Bool :=
  let function (f : Func Bool) :=
    names (f.captures.map Prod.fst) && code (.statement false) f.code && f.captures.all Prod.snd
  DataValue.fold {
    atom := fun _ => true
    text := fun _ => true
    list := fun bs => bs.all id
    tuple := fun bs => bs.all id
    record := fun es => names (es.map Prod.fst) && es.all Prod.snd
    map := fun es => keys (es.map Prod.fst) && es.all Prod.snd
    iterator := fun root => root.subtrees.all fun s =>
      (match s with
        | .leaf l => leaf l
        | .zip .. | .apply .. => true) && (s.held (fun bs => bs.all id) function).all id
    function := function
    program := code .block
    stream := fun _ => true }

/-- Whether keys stand in strictly ascending order. -/
def ascending {K : Type} (lt : K -> K -> Bool) (ks : List K) : Bool :=
  decide (ks.Pairwise fun a b => lt a b = true)

/-- Whether the keys of every record and map and the captures of every function stand in
strictly ascending order: the UTF-8 order of names, and the order `false < true <` the
integers `<` the texts of map keys. -/
def DataValue.keysAscend : DataValue -> Bool :=
  DataValue.everywhere (ascending Ident.ltDec) (ascending MapKey.ltDec) (fun _ => true)
    fun _ _ => true

/-- The conditions that every value of the library meets, up to the order of its entries: no
record or map repeats a key and no function a capture, every stage is legal, and the syntax
of every function and program fits where it stands. Where the pending value of a `zip` comes
from and which names a function captures are not among them. -/
def DataValue.WellFormed (v : DataValue) : Prop :=
  v.everywhere (fun ks => decide ks.Nodup) (fun ks => decide ks.Nodup) LeafStage.legal
    SyntaxTree.fits = true

/-- Whether every enumeration, at every depth, lists as many positions as it asks for, and
the syntax of every function and program is spelled, with a block where one stands, so that
the value has a spelling of its own whether or not it is well formed. -/
def DataValue.Spelled (v : DataValue) : Prop :=
  v.everywhere (fun _ => true) (fun _ => true) LeafStage.spelled
    (fun p t => t.spelled && t.isBlock == p.takesBlock) = true

/-! ## The parts that are compared with a limit -/

/-- A part of a value that is compared with a limit of its own: an atom, an integer, a
string of `n` UTF-8 bytes, a 64-bit number of a stream, or a path of `n` labels. -/
inductive WireField where
  | atom (a : Part1Value)
  | integer (z : Int)
  | string (n : Nat)
  | counter (n : Nat)
  | labels (n : Nat)
  deriving DecidableEq, Repr

/-- UTF-8 byte length of a string. -/
def utf8Size (chars : List Char) : Nat :=
  (chars.map Char.utf8Size).sum

/-- The field of a map key; a truth key has none. -/
def MapKey.wireFields : MapKey -> List WireField
  | .bool _ => []
  | .integer z => [.integer z]
  | .text s => [.string (utf8Size s.toList)]

/-- The field of an identifier. -/
def Ident.wireField (x : Ident) : WireField :=
  .string x.bytes.length

/-- The field of an operand; that of a value is in its child node. -/
def Operand.fields : Operand -> List WireField
  | .value => []
  | .word w => [w.wireField]

/-- The fields in the own data of a node, in wire order. Their numbers and codes have no
limit of their own. -/
def Shape.fields : Shape -> List WireField
  | .number num den => [.integer num, .integer den]
  | .symbol x | .derivative x | .letIn x | .forIn x | .call x _ | .usercall x _ => [x.wireField]
  | .substitute names | .record names => names.map Ident.wireField
  | .text chars => [.string (utf8Size chars)]
  | .map keys => keys.flatMap MapKey.wireFields
  | .localfn head => head.names.map Ident.wireField
  | .commandcall command operands =>
    .string command.bytes.length :: operands.flatMap Operand.fields
  | _ => []

/-- All fields of a tree in wire order. -/
def SyntaxTree.fields : SyntaxTree -> List WireField :=
  SyntaxTree.fold fun shape children => shape.fields ++ children.flatten

/-- All fields of a value in wire order. -/
def DataValue.fields : DataValue -> List WireField :=
  let function (f : Func (List WireField)) :=
    f.code.fields ++ f.captures.flatMap fun e => e.1.wireField :: e.2
  DataValue.fold {
    atom := fun a => [.atom a]
    text := fun chars => [.string (utf8Size chars)]
    list := List.flatten
    tuple := List.flatten
    record := fun es => es.flatMap fun e => e.1.wireField :: e.2
    map := fun es => es.flatMap fun e => MapKey.wireFields e.1 ++ e.2
    iterator := fun root => root.subtrees.flatMap fun s =>
      s.numbers.map .integer ++ (s.held List.flatten function).flatten
    function := function
    program := SyntaxTree.fields
    stream := fun g => .counter g.counter :: .labels g.path.length :: g.path.map .counter }

/-- All atoms of a value in wire order. -/
def DataValue.atoms (v : DataValue) : List Part1Value :=
  v.fields.filterMap fun
    | .atom a => some a
    | .integer _ | .string _ | .counter _ | .labels _ => none

/-- A value is canonical when its atoms are and its keys ascend. A repeated key is not in
strictly ascending order, so of the conditions of `WellFormed` only the legal stages are
left for a canonical value. -/
def DataValue.Canonical (v : DataValue) : Prop :=
  (forall a, List.Mem a v.atoms -> a.Canonical) /\ v.keysAscend = true

/-- Canonical sameness of values (`ENC-R01`): equal canonical forms. -/
def DataValue.Same (v w : DataValue) : Prop :=
  v.canonicalize = w.canonicalize

/-- The library can hold a value when it can hold every atom inside it and the syntax of
every function and program meets the conditions on names, with `T` the commands that a
program may run. The other kinds have no condition that is checked after the limits. -/
def DataValue.Accepted (M : Reval) (T : CommandTable) (v : DataValue) : Prop :=
  (forall a, List.Mem a v.atoms -> Kalyx.Spec.Encoding.Accepted M a) /\
    v.everywhere (fun _ => true) (fun _ => true) (fun _ => true) (fun _ t => t.accepted T) = true

instance instDecidableDataValueAccepted (M : Reval) (T : CommandTable) (v : DataValue) :
    Decidable (v.Accepted M T) :=
  inferInstanceAs (Decidable ((forall a, Membership.mem v.atoms a -> Encoding.Accepted M a) /\
    v.everywhere (fun _ => true) (fun _ => true) (fun _ => true) (fun _ t => t.accepted T) = true))

/-! ## Storage costs and nesting depth -/

/-- Sum of storage costs, without a bound. -/
def storageSum (cs : List Storage) : Storage :=
  cs.foldr storageAdd storageZero

/-- Bytes that a map key adds to its container: 1 for a truth value, `|z| + 4` for an
integer, and the UTF-8 bytes of a text. -/
def MapKey.storedBytes : MapKey -> Nat
  | .bool _ => 1
  | .integer z => intBytes z
  | .text s => utf8Size s.toList

/-- UTF-8 bytes of a list of names. -/
def namesSize (names : List Ident) : Nat :=
  (names.map fun x => x.bytes.length).sum

/-- The cost of an operand itself: a word is a node of its name, and a value a child node
with a cost of its own. -/
def Operand.cost : Operand -> Storage
  | .value => storageZero
  | .word w => Storage.mk 1 w.bytes.length

/-- The cost of a node without its child nodes, always at least one node:
* a number costs what an exact rational costs, and a constant or a name its bytes;
  `undefined` has 9, a truth value, a relation and a property 1;
* a sum or a product has one byte for each operand;
* a text, a list, a tuple, a record and a map cost what the values cost, and the head of a
  function a container of its name, with one node more for each parameter;
* a command costs its name, and one node more for each word;
* every other node has no bytes. -/
def Shape.cost : Shape -> Storage
  | .number num den => Storage.mk 1 (num.size + den.size + 3)
  | .constant c => Storage.mk 1 c.nameBytes
  | .undefined => Storage.mk 1 9
  | .symbol x | .derivative x | .letIn x | .forIn x | .call x _ | .usercall x _ =>
    Storage.mk 1 x.bytes.length
  | .sum ops => Storage.mk 1 (ops.length + 1)
  | .product ops => Storage.mk 1 (ops.length + 1)
  | .substitute names => Storage.mk 1 (namesSize names)
  | .truth _ | .comparison _ | .property _ => Storage.mk 1 1
  | .text chars => stringCost chars
  | .list _ | .tuple _ => containerOverhead
  | .record names => storageAdd containerOverhead (keyExtra (namesSize names))
  | .map keys => storageAdd containerOverhead (keyExtra (keys.map MapKey.storedBytes).sum)
  | .localfn head => Storage.mk head.names.length (8 + namesSize head.names)
  | .commandcall command operands =>
    storageAdd (Storage.mk 1 command.bytes.length) (storageSum (operands.map Operand.cost))
  | .negate | .power | .piecewise | .root | .croot | .ctrue _ | .defined | .not | .and _ | .or _
  | .expr | .ret | .ifThen | .block _ => Storage.mk 1 0

/-- Exact cost of a tree: the sum over its nodes. -/
def SyntaxTree.cost : SyntaxTree -> Storage :=
  SyntaxTree.fold fun shape children => storageAdd shape.cost (storageSum children)

/-- Exact `(nodes, bytes)` cost of a value (`ENC-R07`): the containers, strings and keys
cost what the value model says. An iterator costs one container, every stage its own
cost, and the values inside the stages theirs; a source costs what the list costs. A
function costs its definition, and its captures what the entries of a record cost. A
program costs one container and its statements, and a stream one node with 32 bytes for its
key and 8 bytes for each label, for the counter and for the path itself. -/
def DataValue.cost (M : Reval) : DataValue -> Storage :=
  let container (cs : List Storage) := storageAdd containerOverhead (storageSum cs)
  let function (f : Func Storage) := storageAdd f.code.cost
    (storageSum (f.captures.map fun e => storageAdd (keyExtra e.1.bytes.length) e.2))
  DataValue.fold {
    atom := fun a => a.cost M
    text := stringCost
    list := container
    tuple := container
    record := fun es => container (es.map fun e => storageAdd (keyExtra e.1.bytes.length) e.2)
    map := fun es => container (es.map fun e => storageAdd (keyExtra (MapKey.storedBytes e.1)) e.2)
    iterator := fun root =>
      container (root.subtrees.map fun s =>
        storageAdd s.own (storageSum (s.held container function)))
    function := function
    program := fun body => storageAdd containerOverhead body.cost
    stream := fun g => Storage.mk 1 (48 + 8 * g.path.length) }

/-- The largest of a list of depths, 0 for none. -/
def deepest (ds : List Nat) : Nat :=
  ds.foldr max 0

/-- What a node adds to the depth of its child nodes: nothing for a statement other than a
local function, and 1 for every other node, a block and an expression without children
included. -/
def Shape.layer : Shape -> Nat
  | .expr | .letIn _ | .forIn _ | .ret | .ifThen => 0
  | _ => 1

/-- Nesting depth of a tree. The words of a command are data and count nothing. -/
def SyntaxTree.depth : SyntaxTree -> Nat :=
  SyntaxTree.fold fun shape children => shape.layer + deepest children

/-- Nesting depth of a tree of stages, each of which counts 1, from the depths of the
values inside; `list` is the depth of a source from those of its elements, and `function`
the depth of a function from those of its captures. -/
def Stage.depth (list : List Nat -> Nat) (function : Func Nat -> Nat) : Stage Nat -> Nat
  | .leaf s => 1 + deepest (s.held list)
  | .zip left right pending =>
    1 + max (max (left.depth list function) (right.depth list function)) (deepest pending.toList)
  | .apply _ source f => 1 + max (source.depth list function) (function f)

/-- Nesting depth of a value: every container and every stage counts 1 more than the
deepest value inside, a text counts 0, and an atom has the depth of the first part, 1 for
a leaf term. Keys and the envelope of an iterator count nothing. A function counts 1 more
than its body and its deepest capture, a program as much as its block, and a stream 0. -/
def DataValue.depth (M : Reval) : DataValue -> Nat :=
  let container (ds : List Nat) := 1 + deepest ds
  let function (f : Func Nat) := max f.code.depth (container (f.captures.map Prod.snd))
  DataValue.fold {
    atom := fun a => a.depth M
    text := fun _ => 0
    list := container
    tuple := container
    record := fun es => container (es.map Prod.snd)
    map := fun es => container (es.map Prod.snd)
    iterator := Stage.depth container function
    function := function
    program := SyntaxTree.depth
    stream := fun _ => 0 }

/-! ## Limits -/

/-- First exceeded limit of a field, or `none`. -/
def WireField.check (M : Reval) (W : WireLimits) : WireField -> Option LimitField
  | .atom a => a.checkFields M W
  | .integer z => exceeds .integerBits W.maxIntegerBits z.natAbs.size
  | .string n => exceeds .inputBytes W.maxInputBytes n
  | .counter n => exceeds .integerBits W.iterations n
  | .labels n => exceeds .depth W.maxDepth n

/-- First exceeded limit of the fields of a value, or `none`. -/
def DataValue.checkFields (M : Reval) (W : WireLimits) (v : DataValue) : Option LimitField :=
  firstLimitFailure (WireField.check M W) v.fields

/-- First exceeded limit among the fields and `maxDepth`, or `none`. Encoding and decoding
both make this check, so a value that is nested too deeply does not encode either. -/
def DataValue.checkClassFits (M : Reval) (W : WireLimits) (v : DataValue) : Option LimitField :=
  firstExceeded [v.checkFields M W, exceeds .depth W.maxDepth (v.depth M)]

/-- The limit that validating the atoms of a value again exceeds, or `none`. -/
def DataValue.checkRecheck (M : Reval) (L : Limits) (v : DataValue) : Option LimitField :=
  firstLimitFailure (fun a => a.checkRecheck M L) v.atoms

/-- Whether a value fits the body limits of `L`: its fields and its depth, the limits of
validating its atoms again, and its cost within `maxNodes` and `maxStorageBytes`. -/
def DataValue.FitsBody (M : Reval) (L : Limits) (v : DataValue) : Prop :=
  v.checkClassFits M (wireLimits L) = none /\ v.checkRecheck M L = none /\
    (v.cost M).nodes <= L.maxNodes /\ (v.cost M).bytes <= L.maxStorageBytes

/-! ## The collection values of the value model -/

/-- The value of the value model (`Kalyx.Spec.Value.Val`) with the same structure, its
atoms those of the first part; none when an iterator, a function, a program or a stream
stands inside. -/
def DataValue.toVal : DataValue -> Option (Val Part1Value) :=
  DataValue.fold {
    atom := fun a => some (.atom a)
    text := fun chars => some (.text chars)
    list := fun vs => .list <$> vs.mapM id
    tuple := fun vs => .tuple <$> vs.mapM id
    record := fun es => .record <$> es.mapM fun e => Prod.mk e.1.name <$> e.2
    map := fun es => .map <$> es.mapM fun e => Prod.mk e.1 <$> e.2
    iterator := fun _ => none
    function := fun _ => none
    program := fun _ => none
    stream := fun _ => none }

end Kalyx.Spec.Encoding

end
