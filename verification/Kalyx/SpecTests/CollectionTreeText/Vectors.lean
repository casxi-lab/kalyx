module

public import Kalyx.Statements.CollectionTreeText.VectorWitnesses
public meta import Kalyx.Statements.CollectionTreeText.VectorWitnesses

/-!
# Collection tree and text core: the frozen vectors, run

The tables of `Kalyx.Statements.CollectionTreeText.Vectors`, checked when this module is
built. The first 22 run through the extracted functions and through those of the
specification. The other 29 reach functions without a definition, so they run
through the specification only, with `workChargeModel`.

The rest compares the constructors of the extracted types with those of the
specification by name, since `TreeAbstractionFaithful` allows a representation that
exchanges two of them.
-/

namespace Kalyx.SpecTests.CollectionTreeText.Vectors

open Aeneas.Std hiding Error
open KalyxGen.CollectionTreeText
open Kalyx.Spec.Fields (LimitField)
open Kalyx.Spec.Value
open Kalyx.Statements.CollectionTreeText
open Kalyx.Statements.CollectionTreeText.Vectors

/-! ## Reading results -/

/-- What a call returns, `none` when it does not return normally. -/
private meta def returned {A : Type} (call : Result A) : Option A :=
  match call.match with
  | .ok a => some a
  | _ => none

mutual
/-- Whether two trees are the same. -/
private meta partial def sameTree : SpecTree Sample -> SpecTree Sample -> Bool
  | .atom a, .atom b => a == b
  | .text a, .text b => a == b
  | .list a, .list b => sameTrees a b
  | .tuple a, .tuple b => sameTrees a b
  | .record ks a, .record ls b => ks == ls && sameTrees a b
  | .map ks a, .map ls b => ks == ls && sameTrees a b
  | _, _ => false

/-- Whether two lists of trees are the same. -/
private meta partial def sameTrees : List (SpecTree Sample) -> List (SpecTree Sample) -> Bool
  | [], [] => true
  | a :: s, b :: t => sameTree a b && sameTrees s t
  | _, _ => false
end

/-- Whether `run` ends every vector of the table in its result. -/
private meta def ends {Input Output : Type} (same : Output -> Output -> Bool)
    (run : Input -> WorkCtx -> Except LimitField (Prod Output WorkCtx))
    (cases : List (Case Input Output)) : Bool :=
  cases.all fun v =>
    match run v.input { used := 0, limit := v.limit }, v.result with
    | .ok (a, c), .ok (b, d) => same a b && c == d
    | .error e, .error f => e == f
    | _, _ => false

/-- The integers of the vectors have no value to stand for. -/
private meta def noInteger : number.Integer -> Int := fun _ => 0

private meta def sameAtoms (p q : Sample) (c : WorkCtx) : Except LimitField (Prod Truth WorkCtx) :=
  .ok (p.same q, c)

/-! ## The vectors -/

#guard starts.length + minima.length + ranges.length + finished.length + counts.length +
  offsets.length + comparisons.length + copies.length + equalities.length + walks.length == 51

-- The first 22 on the extracted functions.
#guard starts.all fun v => returned (value.collection.text.starts_character v.1) == some v.2
#guard minima.all fun v =>
  (returned (value.collection.tree.smaller v.1.1 v.1.2)).map (fun n => n.val) == some v.2
#guard ranges.all fun v =>
  (returned (value.collection.tree.slice_bounds v.1.1 v.1.2.1 v.1.2.2)).map boundsOf == some v.2
#guard finished.all fun v =>
  ((returned (value.collection.tree.finish v.1 (vec [num 1]))).map
    fun t => sameTree (treeOf noInteger t) v.2) == some true

-- The first 22 on the specification.
#guard starts.all fun v => startsCharacter (byteOf v.1) == v.2
#guard minima.all fun v => smaller v.1.1.val v.1.2.val == v.2
#guard ranges.all fun v => sliceBounds v.1.1.val v.1.2.1.val v.1.2.2.val == v.2
#guard finished.all fun v =>
  sameTree (finish (shapeOf noInteger v.1) [.atom (.number 1)]) v.2

-- The other 29 on the specification.
#guard ends (fun m n => m == n) (charCount workChargeModel) counts
#guard ends (fun m n => m == n) (fun i => charOffset workChargeModel i.1 i.2.val) offsets
#guard ends (fun a b => a == b)
  (fun i => compareKeys workChargeModel stringKeyLen compareString i.1 i.2) comparisons
#guard ends sameTrees
  (fun items => copyItems workChargeModel (fun a => a) (treesOf noInteger items.val)) copies
#guard ends (fun a b => a == b)
  (fun i => equalItems workChargeModel sameAtoms (fun _ => 0)
    (treesOf noInteger i.1.val) (treesOf noInteger i.2.val)) equalities
#guard ends (fun a b => a == b)
  (fun i => equalWalk workChargeModel sameAtoms (fun _ => 0)
    (treesOf noInteger i.1.val) (treesOf noInteger i.2.val) .true) walks

/-! ## Each constructor stands for the one of its name -/

/-- The values `code` stand under `of` for the values `spec`, in that order. -/
private meta def named {A B : Type} [BEq B] (of : A -> B) (code : List A) (spec : List B) : Bool :=
  code.map of == spec

#guard named truthOf [.True, .False, .Unknown] [.true, .false, .unknown]
#guard [Truth.true, .false, .unknown].all fun t => truthOf (codeTruth t) == t
#guard named boundsOf [.Within, .EndBeyond, .StartAfterEnd] [.within, .endBeyond, .startAfterEnd]
#guard named (mapKeyOf noInteger) [.Bool true, .Text "a"] [.bool true, .text "a"]
#guard named (shapeOf noInteger) [.List, .Tuple, .Record (vec ["a"]), .Map (vec [.Bool true])]
  [.list, .tuple, .record ["a"], .map [.bool true]]
#guard sameTrees
  (treesOf noInteger [num 1, str "a", .List (vec [num 1]), .Tuple (vec [num 1]),
    .Record (vec ["a"]) (vec [num 1]), .Map (vec [.Bool true]) (vec [num 1])])
  [.atom (.number 1), .text "a", .list [.atom (.number 1)], .tuple [.atom (.number 1)],
    .record ["a"] [.atom (.number 1)], .map [.bool true] [.atom (.number 1)]]

-- No integer key can be written out, since the declared type has no known element.
example (integerOf : number.Integer -> Int) (n : number.Integer) :
    mapKeyOf integerOf (.Integer n) = .integer (integerOf n) := rfl

/-! ## Rules that no vector separates -/

-- Two lists of keys that differ after an equal pair; lists of different lengths.
#guard sameKeys workChargeModel stringKeyLen compareString ["a", "b"] ["a", "c"]
  (WorkCtx.mk 0 4) == .ok (false, WorkCtx.mk 4 4)
#guard sameKeys workChargeModel stringKeyLen compareString ["a", "b"] ["a", "c"]
  (WorkCtx.mk 0 3) == .error .work
#guard sameKeys workChargeModel stringKeyLen compareString ["a"] ["a", "b"]
  (WorkCtx.mk 0 0) == .ok (false, WorkCtx.mk 0 0)

-- The length of a key is its number of bytes, not of characters.
#guard compareKeys workChargeModel stringKeyLen compareString "\u00e9" "\u00e9a"
  (WorkCtx.mk 0 3) == .ok (.lt, WorkCtx.mk 3 3)
#guard compareKeys workChargeModel stringKeyLen compareString "\u00e9" "\u00e9a"
  (WorkCtx.mk 0 2) == .error .work

-- Bytes that are no UTF-8: two continuation bytes start no character.
#guard charCount workChargeModel [0x80, 0xbf] (WorkCtx.mk 0 2) == .ok (0, WorkCtx.mk 2 2)
#guard charOffset workChargeModel [0x80, 0xbf] 0 (WorkCtx.mk 0 2) == .ok (2, WorkCtx.mk 2 2)

end Kalyx.SpecTests.CollectionTreeText.Vectors
