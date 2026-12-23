module

public import Kalyx.Statements.CollectionTreeText.Representation

/-!
# Collection tree: refinement statements

Registered A3 statements about eight functions of `src/value/collection/tree.rs`:
each, as extracted into `KalyxGen.CollectionTreeText`, returns normally with the
whole result of the function of the same name in `Kalyx.Spec.Value.TreeText`, the
error and the context after a failed charge included.

The premises on comparing and copying say that they always return, so the result
alone does not show whether a function charges before it compares or copies. The
clauses that speak of the first failed charge do, and take no premise on the work
that the charge pays for. The order of the later steps has no clause of its own.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KalyxGen.CollectionTreeText
open Kalyx.Spec.Value

namespace Kalyx.Statements.CollectionTreeText

/-! ## Functions without a context -/

/-- `smaller` returns normally with the smaller of any two amounts. It rejects one
that returns the larger. -/
def SmallerRefines : Prop :=
  forall a b : Std.U64,
    ReturnsAs (fun n => n.val) (value.collection.tree.smaller a b) (smaller a.val b.val)

/-- `slice_bounds` returns normally with the classification of the specification
for any length and any two ends. It rejects one that refuses an end equal to the
length, and one that tests the order of the ends first. -/
def SliceBoundsRefines : Prop :=
  forall length lo hi : Std.Usize,
    ReturnsAs boundsOf (value.collection.tree.slice_bounds length lo hi)
      (sliceBounds length.val lo.val hi.val)

/-- `finish` returns normally and puts the entries and the keys that it is given,
unchanged, into the container of the shape, which is what `finish` of the
specification does. It rejects one that makes a list of a tuple. -/
def FinishRefines : Prop :=
  forall (A : Type) (built : alloc.vec.Vec (CodeTree A)),
    value.collection.tree.finish .List built = ok (.List built) /\
    value.collection.tree.finish .Tuple built = ok (.Tuple built) /\
    (forall keys, value.collection.tree.finish (.Record keys) built = ok (.Record keys built)) /\
    (forall keys, value.collection.tree.finish (.Map keys) built = ok (.Map keys built)) /\
    (forall z shape, ReturnsAs (treeOf z) (value.collection.tree.finish shape built)
      (finish (shapeOf z shape) (treesOf z built.val)))

/-! ## Keys -/

/-- `compare_keys` in three clauses.
1. Without any premise, it is: take both lengths, charge one more than the smaller,
   and compare only if the charge succeeded. So one that compares first is rejected.
2. It returns normally with the whole result of `compareKeys`, a failed charge
   included, for every type of keys whose implementation measures and compares the
   two keys as given.
3. `Key for String` is such an implementation on the strings that fit, with the
   number of bytes and the order of the specification. -/
def CompareKeysRefines : Prop :=
  (forall (K : Type) (inst : CodeKey K) (a b : K) (c : Ctx),
    value.collection.tree.compare_keys inst a b c = do
      let la <- inst.logical_bytes a
      let lb <- inst.logical_bytes b
      let (charged, c1) <-
        chargeFn c (core.num.U64.saturating_add (if la < lb then la else lb) 1#u64)
      match charged with
      | .Ok _ => do
        let order <- inst.order a b
        ok (.Ok order, c1)
      | .Err e => ok (.Err e, c1)) /\
  (forall (S E : Type) (M : ChargeModel S E) (R : Reading S E), ChargeRefines chargeFn M R ->
    forall (K : Type) (inst : CodeKey K) (keyLen : K -> Nat) (keyCmp : K -> K -> Ordering)
      (a b : K), KeyImplements inst keyLen keyCmp [a, b] ->
        forall (c : Ctx) (s : S), R.sees c s ->
          Gives R (fun o => o) (value.collection.tree.compare_keys inst a b c)
            (compareKeys M keyLen keyCmp a b s)) /\
  (StringLen lenFn -> StringCmp cmpFn ->
    forall keys : List String, (forall k, List.Mem k keys -> StringFits k) ->
      KeyImplements alloc.string.String.Insts.KalyxValueCollectionKeyKey
        stringKeyLen compareString keys)

/-- `same_keys` returns normally with the whole result of `sameKeys`, a failed charge
included; key lists of different lengths differ without a charge. When keys compare
equal exactly if they have the same image under `of`, the answer `true` means that
the two lists have the same images, entry by entry. It rejects a comparison that
stops at the first pair of equal keys and answers `true`. -/
def SameKeysRefines : Prop :=
  forall (S E : Type) (M : ChargeModel S E) (R : Reading S E), ChargeRefines chargeFn M R ->
    forall (K : Type) (inst : CodeKey K) (keyLen : K -> Nat) (keyCmp : K -> K -> Ordering)
      (a b : Slice K), KeyImplements inst keyLen keyCmp (a.val ++ b.val) ->
        forall (c : Ctx) (s : S), R.sees c s ->
          Gives R (fun v => v) (value.collection.tree.same_keys inst a b c)
            (sameKeys M keyLen keyCmp a.val b.val s) /\
          (forall (L : Type) (of : K -> L), (forall x y, keyCmp x y = .eq <-> of x = of y) ->
            forall (answer : Bool) (c1 : Ctx),
              value.collection.tree.same_keys inst a b c = ok (.Ok answer, c1) ->
                (answer = true <-> a.val.map of = b.val.map of))

/-! ## Walks -/

/-- `copy_items` in two clauses.
1. If the first charge, of one unit, fails, it returns that error and the context
   after it, whatever copying does. So one that copies first is rejected.
2. It returns normally with the whole result of `copyItems`: the copies, whose atoms
   are those that `duplicate` returns, and the context, or the first failed charge
   and the context after it.

The second clause holds for every `integerOf`, and what the function returns does
not depend on it, so by the last clause of `TreeAbstractionFaithful` it determines
the returned trees, integer keys included. That they are the trees that were given,
when `dup` changes nothing, needs a third fact: that `copyItems` of the
specification returns its input. `TreeTraversalAndKeyCompare` says so for
`workChargeModel` only, and no registered statement says it for every `M`. -/
def CopyItemsRefines : Prop :=
  PopsLast popFn ->
    (forall (A : Type) (inst : CodeAtom A) (items : Slice (CodeTree A)) (c c1 : Ctx) (e : Err),
      chargeFn c 1#u64 = ok (.Err e, c1) ->
        value.collection.tree.copy_items inst items c = ok (.Err e, c1)) /\
    (StringClone cloneFn -> MapKeyCopies keyCopyFn ->
      forall (S E : Type) (M : ChargeModel S E) (R : Reading S E), ChargeRefines chargeFn M R ->
        forall (A : Type) (inst : CodeAtom A) (dup : A -> A), AtomDuplicates inst dup ->
          forall (z : number.Integer -> Int) (items : Slice (CodeTree A)),
            StackFits (treesOf z items.val) ->
            forall (c : Ctx) (s : S), R.sees c s ->
              Gives R (fun v => treesOf z v.val) (value.collection.tree.copy_items inst items c)
                (copyItems M dup (treesOf z items.val) s))

/-- `equal_walk` in three clauses.
1. If the first charge, of one unit, fails, it returns that error and the context
   after it, whatever comparing does.
2. If both slices begin with a string and the charge for the two strings fails, it
   returns that error and the context after it, whatever comparing them does.
3. On two slices with the same number of entries it returns normally with the whole
   result of `equalWalk` that begins with the answer `true`, a failed charge or a
   failed comparison of two atoms included.

The slices must have the same number of entries: with none on the left and one on the
right the code answers `True` and the specification `false`, and with one on the left
and none on the right the code indexes out of bounds. Both callers, `equal_items` and
the walk itself where it enters two containers, compare the numbers first. It rejects
a walk that forgets an `Unknown` once a later pair is equal. -/
def EqualWalkRefines : Prop :=
  PopsLast popFn ->
    (forall (A : Type) (inst : CodeAtom A) (left right : Slice (CodeTree A)) (c c1 : Ctx)
        (e : Err),
      chargeFn c 1#u64 = ok (.Err e, c1) ->
        value.collection.tree.equal_walk inst left right c = ok (.Err e, c1)) /\
    (forall (A : Type) (inst : CodeAtom A) (left right : Slice (CodeTree A)) (a b : String)
        (ls rs : List (CodeTree A)) (la lb : Std.Usize) (c c1 c2 : Ctx) (e : Err),
      left.val = .Text a :: ls -> right.val = .Text b :: rs ->
      chargeFn c 1#u64 = ok (.Ok (), c1) ->
      lenFn a = ok la -> lenFn b = ok lb ->
      chargeFn c1 (core.num.U64.saturating_add
        (if UScalar.cast .U64 la < UScalar.cast .U64 lb
          then UScalar.cast .U64 la else UScalar.cast .U64 lb) 1#u64) = ok (.Err e, c2) ->
        value.collection.tree.equal_walk inst left right c = ok (.Err e, c2)) /\
    (StringLen lenFn -> StringEq eqFn -> StringCmp cmpFn ->
      forall (S E : Type) (M : ChargeModel S E) (R : Reading S E), ChargeRefines chargeFn M R ->
        forall (z : number.Integer -> Int) (mapKeyLen : MapKey -> Nat),
          MapKeyCompares keyBytesFn keyOrderFn z mapKeyLen ->
          forall (A : Type) (inst : CodeAtom A) (same : A -> A -> S -> Except E (Prod Truth S)),
            AtomCompares R inst same ->
            forall left right : Slice (CodeTree A),
              SameLength left right -> StackFits (treesOf z left.val) ->
              StringsFit (treesOf z left.val) -> StringsFit (treesOf z right.val) ->
              forall (c : Ctx) (s : S), R.sees c s ->
                Gives R truthOf (value.collection.tree.equal_walk inst left right c)
                  (equalWalk M same mapKeyLen (treesOf z left.val) (treesOf z right.val) .true s))

/-- `equal_items` returns normally with the whole result of `equalItems`, a failed
charge or a failed comparison of two atoms included, also on slices with different
numbers of entries, which differ without a charge. It rejects one that charges before
it compares the numbers of entries. -/
def EqualItemsRefines : Prop :=
  PopsLast popFn -> StringLen lenFn -> StringEq eqFn -> StringCmp cmpFn ->
    forall (S E : Type) (M : ChargeModel S E) (R : Reading S E), ChargeRefines chargeFn M R ->
      forall (z : number.Integer -> Int) (mapKeyLen : MapKey -> Nat),
        MapKeyCompares keyBytesFn keyOrderFn z mapKeyLen ->
        forall (A : Type) (inst : CodeAtom A) (same : A -> A -> S -> Except E (Prod Truth S)),
          AtomCompares R inst same ->
          forall left right : Slice (CodeTree A),
            StackFits (treesOf z left.val) ->
            StringsFit (treesOf z left.val) -> StringsFit (treesOf z right.val) ->
            forall (c : Ctx) (s : S), R.sees c s ->
              Gives R truthOf (value.collection.tree.equal_items inst left right c)
                (equalItems M same mapKeyLen (treesOf z left.val) (treesOf z right.val) s)

end Kalyx.Statements.CollectionTreeText

end
