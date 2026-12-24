module

public import Kalyx.Statements.CollectionTreeText.Representation

/-!
# Collection tree and text core: the frozen vectors

51 inputs of the ten extracted functions with their written-out results, in one
table for each function. `CollectionVectorWitnesses` says that the extracted
functions give these results, and `Kalyx.SpecTests.CollectionTreeText.Vectors` reads
the same tables.

The first four functions reach no function without a definition, so their 22 vectors
need no premise. The other 29 take the premises on the functions that they call and
start from a context with no work done and the limit of the vector. For them the
premise on the charge is taken with `workChargeModel`: they speak of a request
without a deadline that is not cancelled.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KalyxGen.CollectionTreeText
open Kalyx.Spec.Fields (LimitField)
open Kalyx.Spec.Value

namespace Kalyx.Statements.CollectionTreeText

namespace Vectors

/-! ## Atoms and trees -/

/-- An atom of the vectors: a symbol or a number. -/
inductive Sample where
  | symbol (label : String)
  | number (n : Nat)
  deriving DecidableEq

/-- Numbers compare by value; of other atoms only the same are known to be equal. -/
def Sample.same : Sample -> Sample -> Truth
  | .number m, .number n => Truth.ofDecide (m = n)
  | p, q => if p = q then .true else .unknown

/-- A truth value of the code. -/
def codeTruth : Truth -> CodeTruth
  | .true => .True
  | .false => .False
  | .unknown => .Unknown

/-- The atom type of the vectors. Comparing and copying return and charge nothing;
the methods that the functions of this target do not call panic. -/
def sampleAtom : CodeAtom Sample where
  cost _ _ := fail .panic
  check _ _ := fail .panic
  same p q c := ok (.Ok (codeTruth (p.same q)), c)
  same_stored _ _ _ := fail .panic
  duplicate a := ok a

abbrev Node := CodeTree Sample

def x : Node := .Atom (.symbol "x")
def y : Node := .Atom (.symbol "y")
def num (n : Nat) : Node := .Atom (.number n)
def str (s : String) : Node := .Text s

def vec {T : Type} (items : List T) (h : items.length <= Usize.max := by scalar_tac) :
    alloc.vec.Vec T := alloc.vec.Vec.from items h
def slice {T : Type} (items : List T) (h : items.length <= Usize.max := by scalar_tac) :
    Slice T := Slice.from items h

/-! ## The tables -/

/-- An input, the limit of the work and the result: the value with the work done, or
`none` for the error of exhausted work. -/
structure Case (Input Output : Type) where
  input : Input
  limit : Nat
  expected : Option (Prod Output Nat)

/-- Vectors 1 to 6: a byte and whether it starts a character. -/
def starts : List (Prod Std.U8 Bool) :=
  [(0#u8, true), (127#u8, true), (128#u8, false), (191#u8, false), (192#u8, true), (255#u8, true)]

/-- Vectors 7 to 10: two amounts and the smaller. -/
def minima : List (Prod (Prod Std.U64 Std.U64) Nat) :=
  [((3#u64, 7#u64), 3), ((9#u64, 4#u64), 4), ((5#u64, 5#u64), 5),
    ((0#u64, 18446744073709551615#u64), 0)]

/-- Vectors 11 to 18: a length, the two ends of a range and its classification. -/
def ranges : List (Prod (Prod Std.Usize (Prod Std.Usize Std.Usize)) SliceBounds) :=
  [((5#usize, 1#usize, 4#usize), .within), ((5#usize, 4#usize, 2#usize), .startAfterEnd),
    ((5#usize, 6#usize, 7#usize), .endBeyond), ((5#usize, 7#usize, 6#usize), .endBeyond),
    ((5#usize, 5#usize, 5#usize), .within), ((5#usize, 0#usize, 5#usize), .within),
    ((0#usize, 0#usize, 0#usize), .within), ((5#usize, 0#usize, 6#usize), .endBeyond)]

/-- Vectors 19 to 22: a shape and the container of it that holds the number 1. -/
def finished : List (Prod CodeShape (SpecTree Sample)) :=
  [(.List, .list [.atom (.number 1)]), (.Tuple, .tuple [.atom (.number 1)]),
    (.Record (vec ["a"]), .record ["a"] [.atom (.number 1)]),
    (.Map (vec [.Bool false]), .map [.bool false] [.atom (.number 1)])]

/-- The UTF-8 bytes of an `e` with an acute accent and an `a`. -/
def accented : List UInt8 := [0xc3, 0xa9, 0x61]

/-- Vectors 23 to 26: bytes and the number of characters. -/
def counts : List (Case (List UInt8) Nat) :=
  [Case.mk [] 0 (some (0, 0)), Case.mk accented 3 (some (2, 3)), Case.mk accented 2 none,
    Case.mk [0xf0, 0x9f, 0x98, 0x80] 4 (some (1, 4))]

/-- Vectors 27 to 31: bytes, the position of a character and its offset. -/
def offsets : List (Case (Prod (List UInt8) Std.Usize) Nat) :=
  [Case.mk (accented, 0#usize) 1 (some (0, 1)), Case.mk (accented, 1#usize) 3 (some (2, 3)),
    Case.mk (accented, 2#usize) 3 (some (3, 3)), Case.mk (accented, 1#usize) 2 none,
    Case.mk ([], 0#usize) 0 (some (0, 0))]

/-- Vectors 32 to 36: two strings and their order. -/
def comparisons : List (Case (Prod String String) Ordering) :=
  [Case.mk ("ab", "abcd") 3 (some (.lt, 3)), Case.mk ("ab", "abcd") 2 none,
    Case.mk ("b", "a") 2 (some (.gt, 2)), Case.mk ("a", "a") 2 (some (.eq, 2)),
    Case.mk ("\u00e9", "z") 2 (some (.gt, 2))]

/-- The number 1 and a map from `false` to the text `ok`. -/
def mixed : Slice Node := slice [num 1, .Map (vec [.Bool false]) (vec [str "ok"])]

/-- Vectors 37 to 40: trees and their copies. -/
def copies : List (Case (Slice Node) (List (SpecTree Sample))) :=
  [Case.mk (slice []) 1 (some ([], 1)),
    Case.mk mixed 10 (some ([.atom (.number 1), .map [.bool false] [.text "ok"]], 6)),
    Case.mk mixed 5 none,
    Case.mk (slice [.List (vec [.List (vec [])])]) 5 (some ([.list [.list []]], 5))]

/-- Vectors 41 to 48: two slices and whether they are equal. -/
def equalities : List (Case (Prod (Slice Node) (Slice Node)) Truth) :=
  [Case.mk (slice [.List (vec [x, num 1])], slice [.List (vec [y, num 1])]) 20
      (some (.unknown, 5)),
    Case.mk (slice [.List (vec [x, num 1])], slice [.List (vec [y, num 1])]) 4 none,
    Case.mk (slice [.List (vec [x, num 1])], slice [.List (vec [y, num 2])]) 20
      (some (.false, 3)),
    Case.mk (slice [.List (vec [x, num 1])], slice []) 0 (some (.false, 0)),
    Case.mk (slice [str "ab"], slice [str "ab"]) 5 (some (.true, 5)),
    Case.mk (slice [str "ab"], slice [str "abc"]) 4 (some (.false, 4)),
    Case.mk (slice [.Record (vec ["a"]) (vec [num 1])],
      slice [.Record (vec ["b"]) (vec [num 1])]) 3 (some (.false, 3)),
    Case.mk (slice [.List (vec [])], slice [.Tuple (vec [])]) 1 (some (.false, 1))]

/-- Vectors 49 to 51: two slices of the same length and whether they are equal. -/
def walks : List (Case (Prod (Slice Node) (Slice Node)) Truth) :=
  [Case.mk (slice [], slice []) 1 (some (.true, 1)),
    Case.mk (slice [x, num 1], slice [y, num 1]) 3 (some (.unknown, 3)),
    Case.mk (slice [x, num 1], slice [y, num 2]) 2 (some (.false, 2))]

/-! ## Reading a table -/

/-- The result of a vector in the form of the specification. -/
def Case.result {Input Output : Type} (v : Case Input Output) :
    Except LimitField (Prod Output WorkCtx) :=
  match v.expected with
  | some (value, used) => .ok (value, { used := used, limit := v.limit })
  | none => .error .work

/-- From every context that `sees` reads as no work done and the limit of the
vector, `call` gives the result of the vector. -/
def Case.Holds {Input Output B : Type} (v : Case Input Output) (sees : Ctx -> WorkCtx -> Prop)
    (of : B -> Output) (call : Ctx -> Result (CodeOutcome B)) : Prop :=
  forall c, sees c { used := 0, limit := v.limit } ->
    Gives (Reading.limited sees) of (call c) v.result

end Vectors

open Vectors

/-- The extracted functions return normally with the written-out results of the 51
vectors: the first 22 without a premise, the others for every charge that is
`workChargeModel` on the contexts that `sees` relates to an amount of work, whatever
that relation is. In vectors 23 to 31 the text is any for which `as_bytes` returns the
bytes of the vector. A vector without a value ends in the error that `max_work` was
exceeded. Vectors 41 to 51 have no map key: `MapKeyCompares` stands before them because
the refinement statements of the two functions take it, not because an input uses it.

The results are written in the types of the specification and not computed by it, so
the statement also fixes which constructor each one of the code stands for, on these
inputs. It rejects a copy that does not charge for the end of a container. -/
def CollectionVectorWitnesses : Prop :=
  (forall v, List.Mem v starts -> value.collection.text.starts_character v.1 = ok v.2) /\
  (forall v, List.Mem v minima ->
    ReturnsAs (fun n => n.val) (value.collection.tree.smaller v.1.1 v.1.2) v.2) /\
  (forall v, List.Mem v ranges ->
    ReturnsAs boundsOf (value.collection.tree.slice_bounds v.1.1 v.1.2.1 v.1.2.2) v.2) /\
  (forall z v, List.Mem v finished ->
    ReturnsAs (treeOf z) (value.collection.tree.finish v.1 (vec [num 1])) v.2) /\
  (forall sees : Ctx -> WorkCtx -> Prop,
    ChargeRefines chargeFn workChargeModel (Reading.limited sees) ->
      (forall v, List.Mem v counts -> forall text bytes, BytesOf asBytesFn text bytes ->
        bytes.val.map byteOf = v.input ->
          v.Holds sees (fun n => n.val) (value.collection.text.char_count text)) /\
      (forall v, List.Mem v offsets -> forall text bytes, BytesOf asBytesFn text bytes ->
        bytes.val.map byteOf = v.input.1 ->
          v.Holds sees (fun n => n.val) (value.collection.text.char_offset text v.input.2)) /\
      (StringLen lenFn -> StringCmp cmpFn -> forall v, List.Mem v comparisons ->
        v.Holds sees (fun o => o) (value.collection.tree.compare_keys
          alloc.string.String.Insts.KalyxValueCollectionKeyKey v.input.1 v.input.2)) /\
      (PopsLast popFn -> StringClone cloneFn -> MapKeyCopies keyCopyFn ->
        forall z v, List.Mem v copies ->
          v.Holds sees (fun r => treesOf z r.val)
            (value.collection.tree.copy_items sampleAtom v.input)) /\
      (PopsLast popFn -> StringLen lenFn -> StringEq eqFn -> StringCmp cmpFn ->
        forall (z : number.Integer -> Int) (mapKeyLen : MapKey -> Nat),
          MapKeyCompares keyBytesFn keyOrderFn z mapKeyLen ->
            (forall v, List.Mem v equalities ->
              v.Holds sees truthOf
                (value.collection.tree.equal_items sampleAtom v.input.1 v.input.2)) /\
            (forall v, List.Mem v walks ->
              v.Holds sees truthOf
                (value.collection.tree.equal_walk sampleAtom v.input.1 v.input.2))))

end Kalyx.Statements.CollectionTreeText

end
