module

public meta import Kalyx.Spec.Encoding.CollectionCodec
public meta import Kalyx.Spec.Encoding.Stepping
meta import all Kalyx.SpecTests.Encoding.Tests

/-!
# Executable specification tests for collection values and iterators

Concrete `#guard` tests of the second part of the encoding:
* the six kinds, with their bytes, costs and depths, and the three kinds of map keys;
* the stages without a user function in their states: at the start, on the way, done, and
  with a pending value;
* what is refused: unordered and repeated keys, illegal states, tables that are not the
  one of a tree, unknown and reserved tags, and truncated and prolonged input;
* a decoded iterator goes on like the one that was encoded;
* the limits, each just enough and one less;
* the samples of the first part, alone and inside a list.

The parameters `permissive` and `strict`, and the samples, are those of
`Kalyx.SpecTests.Encoding.Tests`.
-/

namespace Kalyx.SpecTests.Encoding.Collections

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Value (Limits MapKey)
open Kalyx.Spec.Encoding
open Kalyx.SpecTests.Encoding

meta section
deriving instance BEq for Except, SyntaxTree, Func, LeafStage, Stage, DataValue, StepOutcome
end

/-! ## Fixtures -/

meta def big : Limits := limitsGenerous 4096
meta def num (z : Int) : DataValue := .atom (.number (RawFraction.mk z 1 Nat.one_pos))
/-- An integer as a range or a count yields it, which is a `term`. -/
meta def given (z : Int) : DataValue := .ofInt z
meta def nums (zs : List Int) : List DataValue := zs.map num
meta def halfV : DataValue := .atom (.number half)
meta def yes : DataValue := .atom (.truth .true)
meta def str (s : String) : DataValue := .text s.toList
meta def idA : Ident := Ident.mk "a" (by decide)
meta def idB : Ident := Ident.mk "B" (by decide)
meta def ident (s : String) : Ident := if h : validIdent s = true then Ident.mk s h else idA

/-- A row of a table of commands. -/
meta def row (name : String) (counts : Option (List Nat))
    (words : List (Prod Nat (Option (List Ident))) := []) : CommandRow :=
  let command := if h : validCommand name = true then CommandName.mk name h
    else CommandName.mk "a" (by decide)
  CommandRow.mk command counts words
/-- The commands of the tests. Any identifier is a word of `col-field`, and `precision` has
five words. -/
meta def commands : CommandTable := [row "iter-product" none, row "iter-collect" (some [1]),
  row "col-len" (some [1]), row "col-elem" (some [2]), row "col-field" (some [2]) [(1, none)],
  row "precision" (some [2, 4, 6, 7])
    [(1, some (["nearest", "down", "up", "zero", "away"].map ident))]]
/-- User functions that give no result; the iterators here have none. -/
meta def noResults : Applying := fun _ _ => none

meta def read (bs : List Byte) : Dec DataValue := DataValue.decode strict commands big bs
/-- The input of a version byte and a body is not an encoding. -/
meta def bad (body : List Byte) : Bool := read (version :: body) == .error .invalid
/-- A value as it stands, with its keys in the given order, is refused. -/
meta def refused (v : DataValue) : Bool := bad v.encodeBody
meta def keeps (L : Limits) (v : DataValue) : Bool :=
  DataValue.decode strict commands L v.encode == .ok v
meta def over (L : Limits) (v : DataValue) (f : LimitField) : Bool :=
  DataValue.decode strict commands L v.encode == .error (.resourceLimit f)
/-- A canonical value with its cost and its depth, which it needs in full. -/
meta def costs (v : DataValue) (nodes bytes depth : Nat) : Bool :=
  let exact := { big with maxNodes := nodes, maxStorageBytes := bytes, maxDepth := depth }
  v.cost strict == Storage.mk nodes bytes && v.depth strict == depth && keeps exact v &&
    over { exact with maxNodes := nodes - 1 } v .nodes &&
    over { exact with maxStorageBytes := bytes - 1 } v .storageBytes &&
    (depth == 0 || over { exact with maxDepth := depth - 1 } v .depth)

meta def iter (s : LeafStage DataValue) : DataValue := .iterator (.leaf s)
meta def zipOf (l r : Stage DataValue) : Stage DataValue := .zip l r none
/-- The number of values that a stage still gives. -/
meta def left (v : DataValue) : Option Nat :=
  match v with
  | .iterator s => match s.forecast with
    | .exact n => some n
    | .never | .unknown => none
  | _ => none
/-- An iterator after `n` steps. -/
meta def stepped (n : Nat) (s : Stage DataValue) : DataValue := .iterator (s.after noResults n)

/-! ## Texts and containers -/

#guard (str "a\u00E9").encode == [0x01, 0x44, 0x03, 0xFF, 0x61, 0xC3, 0xA9]
#guard costs (str "a\u00E9") 1 11 0
#guard bad [0x44, 0x01, 0xFF, 0xC3] && bad [0x44, 0x04, 0xFF, 0x61, 0xC3, 0xA9]
-- The bytes of a text are checked before its cost, here 9 bytes, is charged.
#guard
  let L := { big with maxStorageBytes := 8 }
  DataValue.decode strict commands L [0x01, 0x44, 0x01, 0xFF, 0xC3] == .error .invalid &&
    over L (str "a") .storageBytes

meta def pair : List DataValue := [halfV, yes]
#guard (DataValue.list pair).encode ==
  [0x01, 0x45, 0x02, 0xFF, 0x17, 0x00, 0x01, 0xFF, 0x02, 0xFF, 0x23, 0x11]
#guard costs (.list pair) 3 15 2 && costs (.tuple pair) 3 15 2
#guard (DataValue.tuple pair).encode == version :: 0x46 :: (DataValue.list pair).encode.drop 2

meta def recordSample : DataValue := .record [(idB, num 1), (idA, str "x")]
#guard recordSample.encode == [0x01, 0x47, 0x02, 0xFF, 0x01, 0xFF, 0x42, 0x17, 0x00, 0x01, 0xFF,
  0x01, 0xFF, 0x01, 0xFF, 0x61, 0x44, 0x01, 0xFF, 0x78]
#guard (DataValue.record [(idA, str "x"), (idB, num 1)]).encode == recordSample.encode
#guard costs recordSample 3 24 2
-- Names out of order, repeated, empty, and `1a`.
#guard refused (.record [(idA, yes), (idB, yes)]) && refused (.record [(idA, yes), (idA, yes)])
#guard bad [0x47, 0x01, 0xFF, 0xFF, 0x23, 0x11] &&
  bad [0x47, 0x01, 0xFF, 0x02, 0xFF, 0x31, 0x61, 0x23, 0x11] &&
  read [0x01, 0x47, 0x01, 0xFF, 0x02, 0xFF, 0x61, 0x31, 0x23, 0x11] ==
    .ok (.record [(Ident.mk "a1" (by decide), yes)])
-- A record may use the names that a symbol cannot have.
#guard costs (.record [(idPi, num 1)]) 2 15 2
#guard keeps big (.record [(idI, yes), (idPi, yes), (idUndefined, yes)])

meta def keySample : List (Prod MapKey DataValue) :=
  [(.bool false, num 1), (.bool true, num 2), (.integer (-1), num 3), (.integer 2, num 4),
    (.text "1", num 5), (.text "\u00E9", num 6)]
#guard (DataValue.map keySample.reverse).encode == [0x01, 0x48, 0x06, 0xFF,
  0x00, 0x00, 0x17, 0x00, 0x01, 0xFF, 0x01, 0xFF, 0x00, 0x01, 0x17, 0x00, 0x02, 0xFF, 0x01, 0xFF,
  0x01, 0x01, 0x01, 0xFF, 0x17, 0x00, 0x03, 0xFF, 0x01, 0xFF,
  0x01, 0x00, 0x02, 0xFF, 0x17, 0x00, 0x04, 0xFF, 0x01, 0xFF,
  0x02, 0x01, 0xFF, 0x31, 0x17, 0x00, 0x05, 0xFF, 0x01, 0xFF,
  0x02, 0x02, 0xFF, 0xC3, 0xA9, 0x17, 0x00, 0x06, 0xFF, 0x01, 0xFF]
#guard (DataValue.map keySample).encode.length == 61 && costs (.map keySample) 7 62 2
#guard refused (.map [(.integer 0, yes), (.bool false, yes)]) &&
  refused (.map [(.bool false, yes), (.bool false, yes)])
#guard bad [0x48, 0x01, 0xFF, 0x03, 0x00, 0x23, 0x11] &&
  bad [0x48, 0x01, 0xFF, 0x00, 0x02, 0x23, 0x11]
#guard costs (.map [(.bool true, yes)]) 2 10 1 && costs (.map [(.integer 300, yes)]) 2 22 1 &&
  costs (.map [(.text "ab", yes)]) 2 11 1

#guard [DataValue.list [], .tuple [], .record [], .map []].all fun v => costs v 1 8 1

-- What the library cannot hold inside a list: a reserved name, and a refused payload.
#guard
  let name := DataValue.list [.atom (.symbol idPi)]
  let payload := DataValue.list [.atom (.structured .term [0xFF])]
  read name.encode == .error .invalid &&
    DataValue.decode permissive commands big name.encode == .error .invalid &&
    read payload.encode == .error .invalid &&
    DataValue.decode permissive commands big payload.encode == .ok payload
#guard read [0x01, 0x45, 0x01, 0xFF, 0xC0] == .error .unsupported && bad [0x45, 0x01, 0xFF, 0x50]

/-! ## Stages -/

meta def cursorAt (i : Nat) : DataValue := iter (.cursor (nums [1, 2]) i)
#guard costs (cursorAt 0) 5 44 3 && costs (cursorAt 2) 5 43 3 && refused (cursorAt 3)
#guard bad [0x49, 0x01, 0xFF, 0x00, 0x46, 0xFF, 0xFF] &&
  read [0x01, 0x49, 0x01, 0xFF, 0x00, 0x45, 0xFF, 0xFF] == .ok (iter (.cursor [] 0))

meta def range (next stop step : Int) : DataValue := iter (.range next stop step)
#guard (range 0 2 1).encode ==
  [0x01, 0x49, 0x01, 0xFF, 0x01, 0x00, 0xFF, 0x00, 0x02, 0xFF, 0x00, 0x01, 0xFF]
#guard costs (range 0 2 1) 5 40 1 && left (range 0 2 1) == some 2
#guard [range (-5) 5 4, range 5 (-5) (-4)].all fun v => costs v 5 46 1 && left v == some 3
#guard refused (range 0 2 0) && refused (iter (.count 0 0))
-- A range may stand at its stop, or beyond it in either direction, and gives nothing then.
#guard costs (range 2 2 1) 5 41 1 && costs (range 7 5 1) 5 43 1 &&
  costs (range 5 7 (-1)) 5 43 1 &&
  [range 2 2 1, range 7 5 1, range 5 7 (-1)].all (fun v => left v == some 0) &&
  (range 2 2 1).encode != (range 7 5 1).encode
-- A forecast of 255 values takes one byte in the cost, and one of 256 takes two.
#guard costs (range 0 255 1) 5 46 1 && costs (range 0 256 1) 5 48 1

#guard (iter (.count 0 1)).encode == [0x01, 0x49, 0x01, 0xFF, 0x02, 0x00, 0xFF, 0x00, 0x01, 0xFF]
#guard costs (iter (.count 0 1)) 4 33 1 && left (iter (.count 0 1)) == none

-- A count may step over `maxIntegerBits`; a range stops at its end instead.
#guard
  let L := { big with maxStorageBytes := 65536, maxIntegerBits := 4096 }
  let count := Stage.leaf (.count (2 ^ 4096 - 1) 1)
  let range := Stage.leaf (.range (2 ^ 4096 - 2) (2 ^ 4096 - 1) 2)
  keeps L (.iterator count) && over L (stepped 1 count) .integerBits &&
    keeps L (.iterator range) && keeps L (stepped 1 range) &&
    stepped 1 range == iter (.range (2 ^ 4096 - 1) (2 ^ 4096 - 1) 2)

meta def repeated : DataValue := iter (.repeats (.list (nums [1, 2])))
#guard repeated.encode ==
  [0x01, 0x49, 0x01, 0xFF, 0x07] ++ (DataValue.list (nums [1, 2])).encodeBody
#guard costs repeated 5 43 3 && left repeated == none

-- A pending value stands in the state after the first step of a `zip`.
meta def zipLists : Stage DataValue :=
  zipOf (.leaf (.cursor (nums [1]) 0)) (.leaf (.cursor (nums [7]) 0))
#guard costs (stepped 0 zipLists) 8 87 4 && costs (stepped 1 zipLists) 9 91 4 &&
  costs (stepped 2 zipLists) 8 84 4 && costs (stepped 3 zipLists) 8 84 4
#guard zipLists.outcomes noResults 4 == [.skips, .yields (.tuple (nums [1, 7])), .done, .done]
#guard stepped 1 zipLists ==
  .iterator (.zip (.leaf (.cursor (nums [1]) 1)) (.leaf (.cursor (nums [7]) 0)) (some (num 1)))

-- A `zip` whose left side is longer is done with a pending value.
#guard
  let s := zipOf (.leaf (.range 0 3 1)) (.leaf (.range 0 1 1))
  s.outcomes noResults 4 == [.skips, .yields (.tuple [given 0, given 0]), .skips, .done] &&
    stepped 4 s ==
      .iterator (.zip (.leaf (.range 2 3 1)) (.leaf (.range 1 1 1)) (some (given 1))) &&
    left (stepped 4 s) == some 0 && keeps big (stepped 4 s)

-- An integer that a range has yielded waits in a `zip` as a `term`: 0, and -300.
#guard
  let waiting (next stop step : Int) := stepped 1 (zipOf (.leaf (.range next stop step))
    (.leaf (.count 0 1)))
  (waiting 0 2 1).encode == [0x01, 0x49, 0x03, 0xFF, 0x01, 0x00, 0x01, 0xFF, 0x00, 0x02, 0xFF,
      0x00, 0x01, 0xFF, 0x02, 0x00, 0xFF, 0x00, 0x01, 0xFF, 0x03, 0xFF, 0x01, 0xFF, 0x01,
      0x00, 0x05, 0xFF, 0x17, 0x00, 0xFF, 0x01, 0xFF] && costs (waiting 0 2 1) 16 96 6 &&
    (waiting (-300) 0 100).encode == [0x01, 0x49, 0x03, 0xFF, 0x01, 0x01, 0xC8, 0xFF, 0x00, 0xFF,
      0x00, 0x64, 0xFF, 0x02, 0x00, 0xFF, 0x00, 0x01, 0xFF, 0x03, 0xFF, 0x01, 0xFF, 0x01,
      0x00, 0x07, 0xFF, 0x17, 0x01, 0x2D, 0x01, 0xFF, 0x01, 0xFF] &&
    costs (waiting (-300) 0 100) 18 109 8

meta def zipNested : Stage DataValue :=
  zipOf (zipOf (.leaf (.range 0 3 1)) (.leaf (.count 0 1))) (.leaf (.repeats (str "a")))
#guard (DataValue.iterator zipNested).encode == [0x01, 0x49, 0x05, 0xFF,
  0x01, 0x00, 0xFF, 0x00, 0x03, 0xFF, 0x00, 0x01, 0xFF, 0x02, 0x00, 0xFF, 0x00, 0x01, 0xFF,
  0x03, 0xFF, 0x01, 0xFF, 0x00, 0x07, 0x44, 0x01, 0xFF, 0x61,
  0x03, 0x02, 0xFF, 0x03, 0xFF, 0x00]
#guard costs (.iterator zipNested) 12 124 3 && left (.iterator zipNested) == some 3

-- Exchanged and shared children, a stage that nothing names, and no stage.
#guard
  let r : StageRow DataValue := .leaf (.range 0 2 1)
  let table (rows : List (StageRow DataValue)) := read (encodeTable rows)
  table [r, r, .zip 0 1 none] == .ok (.iterator (zipOf (.leaf (.range 0 2 1))
      (.leaf (.range 0 2 1)))) &&
    [[r, r, .zip 1 0 none], [r, .zip 0 0 none], [r, r, .zip 1 1 none], [r, r], []].all fun rows =>
      table rows == .error .invalid

-- The position of a child fails where it is read when it is greater than the number of rows
-- before the `zip`; every other wrong one fails after the pending value has been charged.
#guard
  let r : StageRow DataValue := .leaf (.range 0 2 1)
  let table (left right : Nat) := DataValue.decode strict commands { big with maxNodes := 14 }
    (encodeTable [r, r, .zip left right (some (.list (List.replicate 10 yes)))])
  table 3 1 == .error .invalid && table 0 3 == .error .invalid &&
    [table 0 1, table 1 0, table 2 1, table 0 2].all (. == .error (.resourceLimit .nodes))

-- A stage checks its state first and then its depth, and it is charged last: a step of 0 and
-- a `zip` that is too deep are reported where the nodes are one too few for the stage.
#guard
  let zeroStep : List Byte :=
    [0x01, 0x49, 0x01, 0xFF, 0x01, 0x00, 0xFF, 0x00, 0x02, 0xFF, 0x00, 0xFF]
  let both := DataValue.iterator (zipOf (.leaf (.range 0 2 1)) (.leaf (.range 0 2 1)))
  DataValue.decode strict commands { big with maxNodes := 4 } zeroStep == .error .invalid &&
    over { big with maxNodes := 4 } (range 0 2 1) .nodes &&
    over { big with maxNodes := 9, maxDepth := 1 } both .depth &&
    over { big with maxNodes := 9 } both .nodes
-- It checks its children before both: a `zip` that names other ones than the two stages before
-- it is refused where a right one would need one node or one level more.
#guard
  let r : StageRow DataValue := .leaf (.range 0 2 1)
  let short : List (Prod Limits LimitField) :=
    [({ big with maxNodes := 9 }, .nodes), ({ big with maxDepth := 1 }, .depth)]
  short.all fun (limits, field) =>
    let table (left right : Nat) := DataValue.decode strict commands limits
      (encodeTable [r, r, .zip left right none])
    table 0 1 == .error (.resourceLimit field) &&
      [table 1 0, table 0 0, table 1 1].all (. == .error .invalid)

/-! ## Enumerations -/

meta def enum (kind : EnumKind) (sources : List (List Int)) (k : Nat) (at_ : List Nat)
    (done : Bool) : DataValue :=
  iter (.enumeration kind (sources.map nums) k at_ done)
meta def product (at_ : List Nat) (done : Bool) : DataValue :=
  enum .product [[1, 2], [3, 4, 5]] 0 at_ done
#guard costs (product [0, 0] false) 9 104 3 && costs (product [1, 1] false) 9 104 3 &&
  costs (product [1, 2] true) 9 103 3
#guard [product [0, 0] false, product [1, 1] false, product [1, 2] true].map left ==
  [some 6, some 2, some 0]
#guard
  let perm := enum .permutation [[1, 2, 3]] 2 [0, 1] false
  let comb := enum .combination [[1, 2, 3, 4, 5]] 2 [1, 3] false
  costs perm 6 74 3 && left perm == some 6 && costs comb 8 88 3 && left comb == some 5
-- All the bytes of a permutation and of a combination, which fix the codes of the two kinds.
#guard
  let perm := enum .permutation [[1, 2, 3]] 2 [0, 1] false
  let comb := enum .combination [[1, 2, 3]] 2 [0, 2] false
  let permBytes : List Byte := [0x01, 0x49, 0x01, 0xFF, 0x04, 0x01, 0x01, 0xFF, 0x45, 0x03, 0xFF,
    0x17, 0x00, 0x01, 0xFF, 0x01, 0xFF, 0x17, 0x00, 0x02, 0xFF, 0x01, 0xFF,
    0x17, 0x00, 0x03, 0xFF, 0x01, 0xFF, 0x02, 0xFF, 0xFF, 0x01, 0xFF, 0x00]
  let combBytes : List Byte := [0x01, 0x49, 0x01, 0xFF, 0x04, 0x02, 0x01, 0xFF, 0x45, 0x03, 0xFF,
    0x17, 0x00, 0x01, 0xFF, 0x01, 0xFF, 0x17, 0x00, 0x02, 0xFF, 0x01, 0xFF,
    0x17, 0x00, 0x03, 0xFF, 0x01, 0xFF, 0x02, 0xFF, 0xFF, 0x02, 0xFF, 0x00]
  perm.encode == permBytes && read permBytes == .ok perm &&
    comb.encode == combBytes && read combBytes == .ok comb
#guard
  let empty (done : Bool) := enum .product [] 0 [] done
  costs (empty false) 2 25 1 && left (empty false) == some 1 &&
    costs (empty true) 2 24 1 && left (empty true) == some 0 &&
    (empty false).encode == [0x01, 0x49, 0x01, 0xFF, 0x04, 0x00, 0xFF, 0xFF, 0x00] &&
    (empty true).encode == [0x01, 0x49, 0x01, 0xFF, 0x04, 0x00, 0xFF, 0xFF, 0x01]
-- A `k` that does not belong to its kind, and two sources of a permutation or a combination.
#guard refused (enum .product [[1]] 1 [0] false) && refused (enum .permutation [[1]] 0 [] false) &&
  refused (enum .combination [[1]] 0 [] false) &&
  refused (enum .product [[1], [2]] 1 [0, 0] false) &&
  refused (enum .permutation [[1], [2]] 1 [0] false) &&
  refused (enum .combination [[1], [2]] 1 [0] false) &&
  keeps big (enum .combination [[1]] 1 [0] false)
-- `done` before the last positions, and a third `done` byte.
#guard refused (product [1, 1] true) &&
  refused (enum .permutation [[1, 2, 3]] 2 [0, 1] true) &&
  bad ((product [1, 2] true).encodeBody.dropLast ++ [0x02]) &&
  keeps big (product [1, 2] true)
-- Positions behind the source, repeated, not ascending, and an empty factor.
#guard refused (product [2, 0] false) && refused (enum .permutation [[1, 2, 3]] 2 [1, 1] false) &&
  refused (enum .combination [[1, 2, 3]] 2 [1, 0] false) &&
  refused (enum .product [[1], []] 0 [0, 0] false) &&
  keeps big (enum .permutation [[1, 2, 3]] 2 [1, 0] false)
-- The last of three positions is compared with the first one too. All elements may be chosen.
#guard refused (enum .permutation [[1, 2, 3]] 3 [0, 1, 0] false) &&
  (let p := enum .permutation [[1, 2, 3]] 3 [0, 1, 2] false; left p == some 6 && keeps big p) &&
  refused (enum .combination [[1, 2, 3, 4]] 3 [0, 2, 1] false) &&
  left (enum .combination [[1, 2, 3, 4]] 3 [0, 1, 2] false) == some 4
-- Codes behind the last kind; with the code 0 these bytes are the empty product above.
#guard [0x03, 0xC0, 0xFF].all fun kind => bad [0x49, 0x01, 0xFF, 0x04, kind, 0xFF, 0xFF, 0x00]
-- The values inside are charged before the state of their stage is checked, and the stage after
-- that: the envelope and the source `[1]` cost 3 nodes, and none is left for the stage.
#guard [iter (.cursor (nums [1]) 2), enum .product [[1]] 1 [0] false,
    enum .product [[1]] 0 [1] false, enum .permutation [[1]] 0 [] false].all fun v =>
  let next (nodes : Nat) := DataValue.decode strict commands { big with maxNodes := nodes }
    (version :: v.encodeBody)
  next 2 == .error (.resourceLimit .nodes) && next 3 == .error .invalid

-- Which states have a spelling: all but an enumeration with a wrong number of positions.
#guard
  let stages : List (LeafStage DataValue) := [.enumeration .product [nums [1]] 1 [0] false,
    .enumeration .permutation [nums [1, 2]] 2 [1, 1] false, .cursor (nums [1]) 2, .range 0 2 0,
    .count 0 0, .enumeration .product [nums [1]] 0 [] false]
  stages.map LeafStage.spelled == [true, true, true, true, true, false]
meta instance (v : DataValue) : Decidable v.Spelled := by
  unfold DataValue.Spelled; infer_instance
-- A value is `Spelled` also when it has an illegal state, or keys out of order or repeated.
#guard
  let unordered : List DataValue := [.record [(idA, yes), (idB, yes)],
    .record [(idA, yes), (idA, yes)], .map [(.integer 0, yes), (.bool false, yes)]]
  unordered.all (fun v => decide v.Spelled && !v.keysAscend) &&
    decide (iter (.cursor (nums [1]) 2)).Spelled &&
    !decide (iter (.enumeration .product [nums [1]] 0 [] false)).Spelled
-- A `zip` keeps any pending value, also one that its left side cannot have given.
#guard [Stage.leaf (.cursor (nums [1]) 0), .leaf (.cursor [] 0), .leaf (.range 0 2 1)].all fun s =>
  [yes, .list [str "a"]].all fun v => keeps big (.iterator (.zip s s (some v)))
-- A text key may be a name that no symbol has.
#guard keeps big (.map [(.text "i", yes), (.text "pi", yes), (.text "undefined", yes)])

-- The source of an enumeration is a list as well, here `[true]`, and no tuple.
#guard
  let table (tag : Byte) :=
    [0x49, 0x01, 0xFF, 0x04, 0x00, 0x01, 0xFF, tag, 0x01, 0xFF, 0x23, 0x11, 0xFF, 0xFF, 0x00]
  read (version :: table 0x45) == .ok (iter (.enumeration .product [[yes]] 0 [0] false)) &&
    bad (table 0x46)
-- A source of another kind fails at its tag, also when the limits have no room for it.
#guard [[0x00], [0x04, 0x00, 0x01, 0xFF], [0x04, 0x02, 0x01, 0xFF]].all fun stage =>
  let source (tag : Byte) := DataValue.decode strict commands { big with maxNodes := 3 }
    ([0x01, 0x49, 0x01, 0xFF] ++ stage ++
      tag :: (DataValue.list (List.replicate 9 yes)).encodeBody.drop 1)
  source 0x45 == .error (.resourceLimit .nodes) && source 0x46 == .error .invalid &&
    source 0xC0 == .error .unsupported
-- The number of sources is at most the nodes that are left, here 4095.
#guard
  let sources (n : Nat) := read ([0x01, 0x49, 0x01, 0xFF, 0x04, 0x00] ++ encodeNat n)
  sources 4096 == .error (.resourceLimit .nodes) && sources 4095 == .error .invalid

-- Tags behind the last stage.
#guard
  let table (tag : Byte) := [0x49, 0x01, 0xFF, tag, 0x00, 0xFF, 0x00, 0x01, 0xFF]
  read (version :: table 0x02) == .ok (iter (.count 0 1)) &&
    [0x08, 0xC0].all fun tag => bad (table tag)

/-! ## Going on after decoding -/

meta def stageSamples : List (Stage DataValue) :=
  [cursorAt 0, range (-5) 5 4, iter (.count 7 (-3)), repeated,
    enum .permutation [[1, 2, 3]] 2 [0, 1] false].filterMap (fun
      | .iterator s => some s
      | _ => none) ++ [zipNested, zipLists]
#guard stageSamples.length == 7 && stageSamples.all fun s =>
  (List.range 9).all fun n =>
    match read (stepped n s).encode with
    | .ok (.iterator t) =>
      DataValue.iterator t == stepped n s &&
        t.outcomes noResults 8 == (s.outcomes noResults (n + 8)).drop n
    | _ => false
#guard
  let s := Stage.leaf (.enumeration .combination [nums [1, 2, 3]] 2 [0, 1] false)
  s.outcomes noResults 4 == [.yields (.tuple (nums [1, 2])), .yields (.tuple (nums [1, 3])),
    .yields (.tuple (nums [2, 3])), .done]
-- The table of a tree of stages is the encoding of its iterator, with every row in its state.
#guard ([cursorAt 1, product [1, 2] true, enum .permutation [[1, 2, 3]] 2 [1, 0] false] ++
    stageSamples.map DataValue.iterator).all fun
  | .iterator s => encodeTable (s.rows 0) == (DataValue.iterator s).encode
  | _ => false
-- What the other stages give, value by value: a cursor goes forward, a count and a range add
-- their step, a range ends at its stop, and the last position of an enumeration moves first. It
-- gives tuples, also of one element, and the product without sources the empty one, once.
#guard
  let gives (s : LeafStage DataValue) (outcomes : List StepOutcome) :=
    (Stage.leaf s).outcomes noResults outcomes.length == outcomes
  let int (z : Int) : StepOutcome := .yields (given z)
  let tuple (zs : List Int) : StepOutcome := .yields (.tuple (nums zs))
  gives (.cursor (nums [1, 2]) 0) [.yields (num 1), .yields (num 2), .done] &&
    gives (.count 7 (-3)) [int 7, int 4, int 1] &&
    gives (.range 5 (-5) (-4)) [int 5, int 1, int (-3), .done] &&
    stepped 3 (.leaf (.range 5 (-5) (-4))) == range (-5) (-5) (-4) &&
    gives (.enumeration .product [nums [1, 2], nums [3, 4]] 0 [0, 0] false)
      [tuple [1, 3], tuple [1, 4], tuple [2, 3], tuple [2, 4], .done] &&
    gives (.enumeration .permutation [nums [1, 2, 3]] 2 [0, 1] false) [tuple [1, 2], tuple [1, 3],
      tuple [2, 1], tuple [2, 3], tuple [3, 1], tuple [3, 2], .done] &&
    gives (.enumeration .product [nums [1, 2]] 0 [0] false) [tuple [1], tuple [2], .done] &&
    gives (.enumeration .combination [nums [1, 2]] 1 [0] false) [tuple [1], tuple [2], .done] &&
    gives (.enumeration .product [] 0 [] false) [tuple [], .done] &&
    gives (.repeats (str "a")) [.yields (str "a"), .yields (str "a")]

/-! ## Limits and depth -/

/-- `v` in `n` lists, or in lists and repeating iterators by turns. -/
meta def nested (n : Nat) (v : DataValue) : DataValue := Nat.repeat (fun v => .list [v]) n v
meta def byTurns : Nat -> DataValue -> DataValue
  | 0, v => v
  | n + 1, v => if n % 2 = 0 then .list [byTurns n v] else iter (.repeats (byTurns n v))

#guard keeps .default (nested 128 (str "")) && over .default (nested 129 (str "")) .depth
#guard keeps .default (nested 127 (num 1)) && over .default (nested 128 (num 1)) .depth
#guard (byTurns 128 (str "")).depth strict == 128 && keeps .default (byTurns 128 (str "")) &&
  over { Limits.default with maxDepth := 127 } (byTurns 128 (str "")) .depth

-- `costs` above compares each sample with its exact limits and one less; the others keep
-- those of a map and a `zip` apart.
#guard
  let m := DataValue.map keySample
  let z := stepped 1 zipLists
  keeps { big with maxNodes := 7 } m && over { big with maxNodes := 6 } m .nodes &&
    keeps { big with maxStorageBytes := 62 } m &&
    over { big with maxStorageBytes := 61 } m .storageBytes &&
    keeps { big with maxNodes := 9 } z && over { big with maxNodes := 8 } z .nodes &&
    keeps { big with maxStorageBytes := 91 } z &&
    over { big with maxStorageBytes := 90 } z .storageBytes

#guard
  let v := DataValue.map [(.integer 300, yes)]
  keeps { big with maxIntegerBits := 9 } v && over { big with maxIntegerBits := 8 } v .integerBits
#guard
  let v := DataValue.list [.atom (zeroPrime 7 (by decide))]
  over { big with maxIntegerBits := 5 } v .integerBits && keeps { big with maxIntegerBits := 6 } v

#guard ([str "a\u00E9", .list pair, .tuple pair, recordSample, .map keySample, cursorAt 1,
    range 0 2 1, product [1, 1] false] ++ stageSamples.map DataValue.iterator).all fun v =>
  keeps big v && read v.encode.dropLast == .error .invalid &&
    read (v.encode ++ [0x00]) == .error .invalid

/-! ## The values of the first part -/

#guard part1Samples.all fun a =>
  let v := DataValue.atom a
  v.encode == encode a && read (encode a) == (decode strict big (encode a)).map .atom &&
    keeps big v && v.cost strict == a.cost strict && keeps big (.list [v, yes])
#guard part1Samples.length == 44

end Kalyx.SpecTests.Encoding.Collections
