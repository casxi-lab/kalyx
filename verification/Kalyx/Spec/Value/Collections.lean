module

public import Kalyx.Spec.Value.Truth

/-!
# Value model: collection values, structural equality, operations, and depth

This module specifies the release 0.3 collection value layer over an abstract
atom type `A` (`docs/components/value/contract.md`, `COL-R01` through
`COL-R06`), adapted from the value and collection subset of the reference
specification:

* `Val A` models atoms and the five release 0.3 collection kinds (`text`,
  `list`, `tuple`, `record`, `map`). Arrays, typed columns, and data tables
  are excluded from release 0.3.
* `WellFormed` enforces strictly ascending identifier keys (UTF-8 / Unicode
  scalar order) on `record` and strictly ascending `MapKey` order on `map`,
  recursively on all children.
* Two equalities are distinguished: user-level three-valued structural
  equality (`equal`, folding with `Truth.and` from `Truth.true`) and
  stored-form two-valued equality (`storedEq`, matching Rust `PartialEq`/`Eq`).
* Operations (`length`, `index`, `slice`, `concat`, `field`, `lookup`,
  `lookupTruth`, `contains`, `recordOfEntries`, `mapOfEntries`) follow the
  exact 0-based positions, error precedence, and fault mapping of `COL-R02`
  through `COL-R06`.
* Nesting depth (`Val.depth`) and the `max_depth` boundary rule separate
  boundary contexts (`literalParse`, `wireEncode`, `wireDecode`, which enforce
  `depth <= maxDepth`) from runtime contexts (`runtimeConstruct`,
  `runtimeTraverse`, which are exempt from `max_depth` and bounded instead by
  storage and work).
-/

@[expose] public section

namespace Kalyx.Spec.Value

/-! ## Identifier syntax for record keys and session bindings -/

/-- Whether a character is an ASCII letter (`A`..`Z` or `a`..`z`). -/
def isAsciiAlpha (c : Char) : Bool :=
  (0x41 <= c.val && c.val <= 0x5A) || (0x61 <= c.val && c.val <= 0x7A)

/-- Whether a character is an ASCII alphanumeric character. -/
def isAsciiAlphanum (c : Char) : Bool :=
  isAsciiAlpha c || isAsciiDigit c

/-- Identifier syntax `[A-Za-z_][A-Za-z0-9_]*` for record keys and binding
names (ASCII only). -/
def isIdentifier (name : String) : Bool :=
  match name.toList with
  | [] => false
  | c :: cs => (isAsciiAlpha c || c == '_') && cs.all fun d => isAsciiAlphanum d || d == '_'

/-! ## Collection values (`Val A`) -/

/-- A collection value over an abstract atom type `A`: an atom, a UTF-8 text
string (sequence of Unicode scalar values), a list, a tuple, an
identifier-keyed record, or a typed-key map. Arrays, typed columns, and data
tables are excluded. -/
inductive Val (A : Type) where
  | atom (a : A)
  | text (chars : List Char)
  | list (items : List (Val A))
  | tuple (items : List (Val A))
  | record (fields : List (Prod String (Val A)))
  | map (entries : List (Prod MapKey (Val A)))

variable {A : Type}

mutual
/-- Well-formedness of a value (`COL-R02`): record keys are valid ASCII
identifiers in strictly ascending UTF-8 / Unicode scalar order; map keys are
in strictly ascending `MapKey.lt` order; and every child is well formed. -/
def WellFormed : Val A -> Prop
  | .atom _ => True
  | .text _ => True
  | .list items => AllWellFormed items
  | .tuple items => AllWellFormed items
  | .record fields =>
    List.Pairwise stringLt (fields.map Prod.fst) /\
      (forall f, List.Mem f fields -> isIdentifier f.1 = true) /\
      RecordFieldsWF fields
  | .map entries =>
    List.Pairwise MapKey.lt (entries.map Prod.fst) /\ MapEntriesWF entries

/-- Every element of a list of values is well formed. -/
def AllWellFormed : List (Val A) -> Prop
  | [] => True
  | v :: rest => WellFormed v /\ AllWellFormed rest

/-- Every field value of a record is well formed. -/
def RecordFieldsWF : List (Prod String (Val A)) -> Prop
  | [] => True
  | (_, v) :: rest => WellFormed v /\ RecordFieldsWF rest

/-- Every entry value of a map is well formed. -/
def MapEntriesWF : List (Prod MapKey (Val A)) -> Prop
  | [] => True
  | (_, v) :: rest => WellFormed v /\ MapEntriesWF rest
end

/-! ## Structural three-valued equality and stored-form equality (`COL-R01`) -/

mutual
/-- User-level three-valued structural equality over an atom equality test
`eq : A -> A -> Truth`: distinct kinds return `false`; same-kind collections
with differing lengths or keys return `false`; component comparisons fold with
`Truth.and` starting from `Truth.true`. -/
def equal (eq : A -> A -> Truth) : Val A -> Val A -> Truth
  | .atom a, .atom b => eq a b
  | .text xs, .text ys => Truth.ofDecide (xs = ys)
  | .list xs, .list ys => equalList eq xs ys
  | .tuple xs, .tuple ys => equalList eq xs ys
  | .record xs, .record ys => equalRecord eq xs ys
  | .map xs, .map ys => equalMap eq xs ys
  | _, _ => .false

/-- Elementwise three-valued equality of two value lists. -/
def equalList (eq : A -> A -> Truth) : List (Val A) -> List (Val A) -> Truth
  | [], [] => .true
  | x :: xs, y :: ys => Truth.and (equal eq x y) (equalList eq xs ys)
  | _, _ => .false

/-- Entrywise three-valued equality of two record field lists. -/
def equalRecord (eq : A -> A -> Truth) :
    List (Prod String (Val A)) -> List (Prod String (Val A)) -> Truth
  | [], [] => .true
  | (m, x) :: xs, (n, y) :: ys =>
    Truth.and (Truth.and (Truth.ofDecide (m = n)) (equal eq x y)) (equalRecord eq xs ys)
  | _, _ => .false

/-- Entrywise three-valued equality of two map entry lists. -/
def equalMap (eq : A -> A -> Truth) :
    List (Prod MapKey (Val A)) -> List (Prod MapKey (Val A)) -> Truth
  | [], [] => .true
  | (k, x) :: xs, (l, y) :: ys =>
    Truth.and (Truth.and (Truth.ofDecide (k = l)) (equal eq x y)) (equalMap eq xs ys)
  | _, _ => .false
end

mutual
/-- Stored-form two-valued equality (modeling Rust `PartialEq`/`Eq` `==`):
compares stored forms totally over a boolean atom equality `eqA`. -/
def storedEq (eqA : A -> A -> Bool) : Val A -> Val A -> Bool
  | .atom a, .atom b => eqA a b
  | .text xs, .text ys => xs == ys
  | .list xs, .list ys => storedEqList eqA xs ys
  | .tuple xs, .tuple ys => storedEqList eqA xs ys
  | .record xs, .record ys => storedEqRecord eqA xs ys
  | .map xs, .map ys => storedEqMap eqA xs ys
  | _, _ => false

/-- Elementwise stored-form equality of value lists. -/
def storedEqList (eqA : A -> A -> Bool) : List (Val A) -> List (Val A) -> Bool
  | [], [] => true
  | x :: xs, y :: ys => storedEq eqA x y && storedEqList eqA xs ys
  | _, _ => false

/-- Entrywise stored-form equality of record field lists. -/
def storedEqRecord (eqA : A -> A -> Bool) :
    List (Prod String (Val A)) -> List (Prod String (Val A)) -> Bool
  | [], [] => true
  | (m, x) :: xs, (n, y) :: ys => m == n && storedEq eqA x y && storedEqRecord eqA xs ys
  | _, _ => false

/-- Entrywise stored-form equality of map entry lists. -/
def storedEqMap (eqA : A -> A -> Bool) :
    List (Prod MapKey (Val A)) -> List (Prod MapKey (Val A)) -> Bool
  | [], [] => true
  | (k, x) :: xs, (l, y) :: ys => k == l && storedEq eqA x y && storedEqMap eqA xs ys
  | _, _ => false
end

/-! ## Collection operations (`COL-R03` through `COL-R06`) -/

/-- Number of characters, elements, fields, or entries (`COL-R05`). -/
def length : Val A -> ValueOutcome Nat
  | .text chars => .value chars.length
  | .list items | .tuple items => .value items.length
  | .record fields => .value fields.length
  | .map entries => .value entries.length
  | .atom _ => .fault .unsupported

/-- 0-based element access for `text` (one-character text), `list`, and `tuple`
(`COL-R03`): out-of-range positions and wrong kinds report `unsupported`. -/
def index : Val A -> Nat -> ValueOutcome (Val A)
  | .text chars, i =>
    match chars[i]? with
    | some c => .value (.text [c])
    | none => .fault .unsupported
  | .list items, i | .tuple items, i =>
    match items[i]? with
    | some v => .value v
    | none => .fault .unsupported
  | _, _ => .fault .unsupported

/-- Half-open `[lo, hi)` slice of a sequence (`COL-R04`): `hi > len` reports
`unsupported`, otherwise `lo > hi` reports `invalidInterval`. -/
def sliceList {B : Type} (xs : List B) (lo hi : Nat) : ValueOutcome (List B) :=
  if xs.length < hi then .fault .unsupported
  else if hi < lo then .fault .invalidInterval
  else .value ((xs.drop lo).take (hi - lo))

/-- Half-open `[lo, hi)` slicing of `text`, `list`, and `tuple` (`COL-R04`). -/
def slice : Val A -> Nat -> Nat -> ValueOutcome (Val A)
  | .text chars, lo, hi => (sliceList chars lo hi).map .text
  | .list items, lo, hi => (sliceList items lo hi).map .list
  | .tuple items, lo, hi => (sliceList items lo hi).map .tuple
  | _, _, _ => .fault .unsupported

/-- Same-kind concatenation of `text`, `list`, and `tuple` (`COL-R05`). -/
def concat : Val A -> Val A -> ValueOutcome (Val A)
  | .text xs, .text ys => .value (.text (xs ++ ys))
  | .list xs, .list ys => .value (.list (xs ++ ys))
  | .tuple xs, .tuple ys => .value (.tuple (xs ++ ys))
  | _, _ => .fault .unsupported

/-- Lookup a field name in a record association list. -/
def findRecord (name : String) : List (Prod String (Val A)) -> Option (Val A)
  | [] => none
  | (n, v) :: rest => if n = name then some v else findRecord name rest

/-- Lookup a typed key in a map association list. -/
def findMap (key : MapKey) : List (Prod MapKey (Val A)) -> Option (Val A)
  | [] => none
  | (k, v) :: rest => if k = key then some v else findMap key rest

/-- Record field access (`COL-R06`): missing field or non-record reports
`unsupported`. -/
def field : Val A -> String -> ValueOutcome (Val A)
  | .record fields, name =>
    match findRecord name fields with
    | some v => .value v
    | none => .fault .unsupported
  | _, _ => .fault .unsupported

/-- Map lookup by typed key (`COL-R06`): missing key or non-map reports
`unsupported`. -/
def lookup : Val A -> MapKey -> ValueOutcome (Val A)
  | .map entries, key =>
    match findMap key entries with
    | some v => .value v
    | none => .fault .unsupported
  | _, _ => .fault .unsupported

/-- Map lookup from a `Truth` key (`COL-R06`): `Truth.unknown` fails with
`unsupported` before lookup. -/
def lookupTruth (v : Val A) (t : Truth) : ValueOutcome (Val A) :=
  (MapKey.ofTruth t).bind (lookup v)

/-- Whether a map contains a typed key (`COL-R06`). -/
def contains : Val A -> MapKey -> ValueOutcome Bool
  | .map entries, key => .value (findMap key entries).isSome
  | _, _ => .fault .unsupported

/-! ## Construction from unordered entries (`COL-R02`) -/

/-- Whether a list of decidable-equality elements has no duplicates. -/
def hasNoDup {B : Type} [DecidableEq B] : List B -> Bool
  | [] => true
  | x :: xs => !(xs.contains x) && hasNoDup xs

/-- Sort record entries in ascending UTF-8 / Unicode scalar key order. -/
def sortRecordEntries (l : List (Prod String (Val A))) : List (Prod String (Val A)) :=
  l.mergeSort fun a b => stringLeDec a.1 b.1

/-- Construct a canonical record from unordered entries (`COL-R02`): rejects
any non-identifier key or duplicate key with `invalidBinding`. -/
def recordOfEntries (l : List (Prod String (Val A))) : ValueOutcome (Val A) :=
  if l.all (fun e => isIdentifier e.1) && hasNoDup (l.map Prod.fst) then
    .value (.record (sortRecordEntries l))
  else
    .fault .invalidBinding

/-- Sort map entries in ascending `MapKey` total order. -/
def sortMapEntries (l : List (Prod MapKey (Val A))) : List (Prod MapKey (Val A)) :=
  l.mergeSort fun a b => MapKey.leDec a.1 b.1

/-- Construct a canonical map from unordered typed-key entries (`COL-R02`):
rejects duplicate keys with `invalidBinding`. -/
def mapOfEntries (l : List (Prod MapKey (Val A))) : ValueOutcome (Val A) :=
  if hasNoDup (l.map Prod.fst) then
    .value (.map (sortMapEntries l))
  else
    .fault .invalidBinding

/-! ## Nesting depth and `max_depth` boundary rule -/

mutual
/-- Container nesting depth of a value: atoms and strings have depth 0; each
nested collection container (`list`, `tuple`, `record`, `map`) increments
depth by 1 over the maximum depth of its children. -/
def Val.depth : Val A -> Nat
  | .atom _ => 0
  | .text _ => 0
  | .list items => 1 + listMaxDepth items
  | .tuple items => 1 + listMaxDepth items
  | .record fields => 1 + recordMaxDepth fields
  | .map entries => 1 + mapMaxDepth entries

/-- Maximum nesting depth across a list of child values (0 for empty). -/
def listMaxDepth : List (Val A) -> Nat
  | [] => 0
  | v :: rest => max v.depth (listMaxDepth rest)

/-- Maximum nesting depth across record field values. -/
def recordMaxDepth : List (Prod String (Val A)) -> Nat
  | [] => 0
  | (_, v) :: rest => max v.depth (recordMaxDepth rest)

/-- Maximum nesting depth across map entry values. -/
def mapMaxDepth : List (Prod MapKey (Val A)) -> Nat
  | [] => 0
  | (_, v) :: rest => max v.depth (mapMaxDepth rest)
end

/-- Build an `n`-deep singly nested list wrapping `base`:
`nestList 0 base = base` and `nestList (n + 1) base = .list [nestList n base]`. -/
def nestList : Nat -> Val A -> Val A
  | 0, base => base
  | n + 1, base => .list [nestList n base]

/-- Execution contexts for `max_depth` enforcement
(`docs/components/value/contract.md#depth-enforcement-and-explicit-stack-traversals`). -/
inductive DepthContext where
  | literalParse
  | wireEncode
  | wireDecode
  | runtimeConstruct
  | runtimeTraverse
  deriving DecidableEq, Repr

/-- Whether `ctx` enforces `Limits.maxDepth`: true only at literal parsing
and wire encoding/decoding boundaries; false at runtime construction and
explicit-stack traversal. -/
def enforcesMaxDepth : DepthContext -> Bool
  | .literalParse => true
  | .wireEncode => true
  | .wireDecode => true
  | .runtimeConstruct => false
  | .runtimeTraverse => false

/-- Check nesting depth `depth` against `maxDepth` for context `ctx`.
Boundary contexts fail with `resourceLimit .depth` when `maxDepth < depth`;
runtime contexts never fail on `maxDepth`. -/
def checkDepthFor (ctx : DepthContext) (maxDepth depth : Nat) : ValueOutcome Unit :=
  if enforcesMaxDepth ctx && decide (maxDepth < depth) then
    .resourceLimit .depth
  else
    .value ()

end Kalyx.Spec.Value

end
