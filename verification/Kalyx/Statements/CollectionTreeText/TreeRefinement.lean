module

public import Kalyx.Statements.CollectionTreeText.Representation

/-!
# Collection tree: refinement statements

Registered A3 statements about eight functions of `src/value/collection/tree.rs`:
each, as extracted into `KalyxGen.CollectionTreeText`, returns normally with the
whole result of the function of the same name in `Kalyx.Spec.Value.TreeText`, the
error and the context after a failed charge included.

## No work before its charge

The premises on comparing and copying say that they always return, so the result
alone does not show whether a function charges before it compares or copies. Other
clauses show it. They take no premise on comparing or copying, so they hold whatever
that work does, and a function that does the work first does not meet them:

- If a charge fails, the function returns that error and the context after it. This
  is said of each function that charges from its start, and of its loop from every
  state, so of every step and not only of the first. The definitions
  `CopyKeysStops`, `CopyItemsLoopStops` and `EqualWalkLoopStops` hold clauses of this
  kind and are parts of the registered statements.
- Where a function charges nothing itself, all that it does is said: `same_keys` on
  lists of different lengths returns `false`, and `equal_items` only compares the
  numbers of entries and calls `equal_walk`.

What follows the last charge that a step makes itself, once it has succeeded, until
the next step begins or the function returns, is fixed by the result alone. A string
or a key that is read or copied there without a charge does not show, whether it
belongs to the next step, to a pair that need not be compared, or to the entries of
the step itself, a second time.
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

/-! ## The loops of the walks -/

/-- The stack of `copy_items`, whose last frame is the top. A frame holds the shape of
a container, its entries, the position of the next entry and the copies made. -/
abbrev CopyFrames (A : Type) := alloc.vec.Vec
  (Prod CodeShape (Prod (Slice (CodeTree A)) (Prod Std.Usize (alloc.vec.Vec (CodeTree A)))))

/-- The stack of `equal_walk`, whose last frame is the top. A frame holds the entries of
two containers and the position of the next pair of entries. -/
abbrev PairFrames (A : Type) := alloc.vec.Vec
  (Prod (Slice (CodeTree A)) (Prod (Slice (CodeTree A)) Std.Usize))

/-- The top frame has `entry` next. -/
def NextEntry {A : Type} (frames : CopyFrames A) (entry : CodeTree A) : Prop :=
  exists shape items next built,
    frames.val.getLast? = some (shape, items, next, built) /\ items.val[next.val]? = some entry

/-- The top frame has the pair of `left` and `right` next. -/
def NextPair {A : Type} (pairs : PairFrames A) (left right : CodeTree A) : Prop :=
  exists xs ys next, pairs.val.getLast? = some (xs, ys, next) /\
    xs.val[next.val]? = some left /\ ys.val[next.val]? = some right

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

/-- `same_keys` in four clauses.
1. On two lists of the same length, if `compare_keys` fails on the first pair of keys,
   it returns that error and the context after it. This takes no premise, and by the
   first clause of `CompareKeysRefines` a failed charge ends `compare_keys` before
   `order` is called. So one that compares two keys before it charges for them is
   rejected, whatever `order` does.
2. The same holds of its loop at every position, so of every pair of keys.
3. On two lists of different lengths it returns `false` and the context as it was.
   This takes no premise either, so one that compares two keys there, where nothing
   is charged, is rejected.
4. It returns normally with the whole result of `sameKeys`, a failed charge included.
   When keys compare equal exactly if they have the same image under `of`, the answer
   `true` means that the two lists have the same images, entry by entry. This rejects
   a comparison that stops at the first pair of equal keys and answers `true`. -/
def SameKeysRefines : Prop :=
  (forall (K : Type) (inst : CodeKey K) (a b : Slice K) (x y : K) (xs ys : List K)
      (c c1 : Ctx) (e : Err),
    a.val = x :: xs -> b.val = y :: ys -> xs.length = ys.length ->
    value.collection.tree.compare_keys inst x y c = ok (.Err e, c1) ->
      value.collection.tree.same_keys inst a b c = ok (.Err e, c1)) /\
  (forall (K : Type) (inst : CodeKey K) (a b : Slice K) (index : Std.Usize) (x y : K)
      (c c1 : Ctx) (e : Err),
    a.val[index.val]? = some x -> b.val[index.val]? = some y ->
    value.collection.tree.compare_keys inst x y c = ok (.Err e, c1) ->
      value.collection.tree.same_keys_walk_loop inst a b c index = ok (.Err e, c1)) /\
  (forall (K : Type) (inst : CodeKey K) (a b : Slice K) (c : Ctx),
    Not (a.val.length = b.val.length) ->
      value.collection.tree.same_keys inst a b c = ok (.Ok false, c)) /\
  (forall (S E : Type) (M : ChargeModel S E) (R : Reading S E), ChargeRefines chargeFn M R ->
    forall (K : Type) (inst : CodeKey K) (keyLen : K -> Nat) (keyCmp : K -> K -> Ordering)
      (a b : Slice K), KeyImplements inst keyLen keyCmp (a.val ++ b.val) ->
        forall (c : Ctx) (s : S), R.sees c s ->
          Gives R (fun v => v) (value.collection.tree.same_keys inst a b c)
            (sameKeys M keyLen keyCmp a.val b.val s) /\
          (forall (L : Type) (of : K -> L), (forall x y, keyCmp x y = .eq <-> of x = of y) ->
            forall (answer : Bool) (c1 : Ctx),
              value.collection.tree.same_keys inst a b c = ok (.Ok answer, c1) ->
                (answer = true <-> a.val.map of = b.val.map of)))

/-- `copy_keys`, which `copy_items` calls for a record and for a map, charges one unit
for each key before it copies the key: if that charge fails, for the first key or, in
the loop, for the key at any position, it returns that error and the context after it,
whatever `copy` does. It rejects one that copies a key before it charges for it. -/
def CopyKeysStops : Prop :=
  (forall (K : Type) (inst : CodeKey K) (keys : Slice K) (c c1 : Ctx) (e : Err),
    Not (keys.val = []) -> chargeFn c 1#u64 = ok (.Err e, c1) ->
      value.collection.tree.copy_keys inst keys c = ok (.Err e, c1)) /\
  (forall (K : Type) (inst : CodeKey K) (keys : Slice K) (copies : alloc.vec.Vec K)
      (index : Std.Usize) (c c1 : Ctx) (e : Err),
    index.val < keys.val.length -> chargeFn c 1#u64 = ok (.Err e, c1) ->
      value.collection.tree.copy_keys_loop inst keys c copies index = ok (.Err e, c1))

/-! ## Walks -/

/-- The loop of `copy_items`, from any state.
1. If a frame is left and the charge of one unit fails, it returns that error and the
   context after it, whatever copying does. So a step that copies an entry before it
   charges for it is rejected.
2. If the next entry is a record, the charge of one unit succeeds and `copy_keys` fails
   on the names, it returns the error of `copy_keys` and the context after it, whatever
   copying does. So a step that also copies the names itself, before it calls
   `copy_keys`, which charges for each of them, is rejected.
3. The same for the keys of a map. -/
def CopyItemsLoopStops : Prop :=
  forall (A : Type) (inst : CodeAtom A) (frames : CopyFrames A)
      (result : alloc.vec.Vec (CodeTree A)) (c c1 c2 : Ctx) (e : Err),
    (Not (frames.val = []) -> chargeFn c 1#u64 = ok (.Err e, c1) ->
      value.collection.tree.copy_items_loop inst frames c result = ok (.Err e, c1)) /\
    (forall names children, NextEntry frames (.Record names children) ->
      chargeFn c 1#u64 = ok (.Ok (), c1) ->
      value.collection.tree.copy_keys alloc.string.String.Insts.KalyxValueCollectionKeyKey
        (alloc.vec.Vec.deref names) c1 = ok (.Err e, c2) ->
        value.collection.tree.copy_items_loop inst frames c result = ok (.Err e, c2)) /\
    (forall keys children, NextEntry frames (.Map keys children) ->
      chargeFn c 1#u64 = ok (.Ok (), c1) ->
      value.collection.tree.copy_keys value.collection.key.MapKey.Insts.KalyxValueCollectionKeyKey
        (alloc.vec.Vec.deref keys) c1 = ok (.Err e, c2) ->
        value.collection.tree.copy_items_loop inst frames c result = ok (.Err e, c2))

/-- `copy_items` in four clauses.
1. `CopyKeysStops`, without a premise: `copy_keys` charges for a key before it copies it.
2. If the first charge, of one unit, fails, it returns that error and the context
   after it, whatever copying does. So one that copies before the walk is rejected.
3. `CopyItemsLoopStops`: the same at every later step, and for the keys of a container.
4. It returns normally with the whole result of `copyItems`: the copies, whose atoms
   are those that `duplicate` returns, and the context, or the first failed charge
   and the context after it.

The fourth clause holds for every `integerOf`, and what the function returns does
not depend on it, so by the last clause of `TreeAbstractionFaithful` it determines
the returned trees, integer keys included. That they are the trees that were given,
when `dup` changes nothing, needs a third fact: that `copyItems` of the
specification returns its input. `TreeTraversalAndKeyCompare` says so for
`workChargeModel` only, and no registered statement says it for every `M`.

One that copied the entries of a container before it called `copy_keys` would not meet
the third clause. Other orders of copying do not show, since every charge is of one
unit and the copies are the same: charging for all keys, then copying the entries and
then the keys, or copying a container of atoms and strings from its end and reversing
the copies. -/
def CopyItemsRefines : Prop :=
  CopyKeysStops /\
  (PopsLast popFn ->
    (forall (A : Type) (inst : CodeAtom A) (items : Slice (CodeTree A)) (c c1 : Ctx) (e : Err),
      chargeFn c 1#u64 = ok (.Err e, c1) ->
        value.collection.tree.copy_items inst items c = ok (.Err e, c1)) /\
    CopyItemsLoopStops /\
    (StringClone cloneFn -> MapKeyCopies keyCopyFn ->
      forall (S E : Type) (M : ChargeModel S E) (R : Reading S E), ChargeRefines chargeFn M R ->
        forall (A : Type) (inst : CodeAtom A) (dup : A -> A), AtomDuplicates inst dup ->
          forall (z : number.Integer -> Int) (items : Slice (CodeTree A)),
            StackFits (treesOf z items.val) ->
            forall (c : Ctx) (s : S), R.sees c s ->
              Gives R (fun v => treesOf z v.val) (value.collection.tree.copy_items inst items c)
                (copyItems M dup (treesOf z items.val) s)))

/-- The loop of `equal_walk`, from any state.
1. If a frame is left and the charge of one unit fails, it returns that error and the
   context after it, whatever comparing does. So a step that compares two entries
   before it charges for them is rejected.
2. If the next pair is two strings, the charge of one unit succeeds and the charge for
   the two strings fails, it returns that error and the context after it, whatever
   comparing the strings does.
3. If the next pair is two records with the same number of entries, the charge of one
   unit succeeds and `same_keys` fails on the names, it returns the error of
   `same_keys` and the context after it, whatever comparing does. So a step that also
   compares the names itself, before it calls `same_keys`, is rejected.
4. The same for the keys of two maps. -/
def EqualWalkLoopStops : Prop :=
  forall (A : Type) (inst : CodeAtom A) (pairs : PairFrames A) (answer : CodeTruth)
      (c c1 c2 : Ctx) (e : Err),
    (Not (pairs.val = []) -> chargeFn c 1#u64 = ok (.Err e, c1) ->
      value.collection.tree.equal_walk_loop inst pairs c answer = ok (.Err e, c1)) /\
    (forall (a b : String) (la lb : Std.Usize), NextPair pairs (.Text a) (.Text b) ->
      chargeFn c 1#u64 = ok (.Ok (), c1) ->
      lenFn a = ok la -> lenFn b = ok lb ->
      chargeFn c1 (core.num.U64.saturating_add
        (if UScalar.cast .U64 la < UScalar.cast .U64 lb
          then UScalar.cast .U64 la else UScalar.cast .U64 lb) 1#u64) = ok (.Err e, c2) ->
        value.collection.tree.equal_walk_loop inst pairs c answer = ok (.Err e, c2)) /\
    (forall ks ls cs ds, NextPair pairs (.Record ks cs) (.Record ls ds) ->
      cs.val.length = ds.val.length ->
      chargeFn c 1#u64 = ok (.Ok (), c1) ->
      value.collection.tree.same_keys alloc.string.String.Insts.KalyxValueCollectionKeyKey
        (alloc.vec.Vec.deref ks) (alloc.vec.Vec.deref ls) c1 = ok (.Err e, c2) ->
        value.collection.tree.equal_walk_loop inst pairs c answer = ok (.Err e, c2)) /\
    (forall ks ls cs ds, NextPair pairs (.Map ks cs) (.Map ls ds) ->
      cs.val.length = ds.val.length ->
      chargeFn c 1#u64 = ok (.Ok (), c1) ->
      value.collection.tree.same_keys value.collection.key.MapKey.Insts.KalyxValueCollectionKeyKey
        (alloc.vec.Vec.deref ks) (alloc.vec.Vec.deref ls) c1 = ok (.Err e, c2) ->
        value.collection.tree.equal_walk_loop inst pairs c answer = ok (.Err e, c2))

/-- `equal_walk` in four clauses.
1. If the first charge, of one unit, fails, it returns that error and the context
   after it, whatever comparing does.
2. If both slices begin with a string and the charge for the two strings fails, it
   returns that error and the context after it, whatever comparing them does.
3. `EqualWalkLoopStops`: the same at every later step, for any two strings and for the
   keys of any two containers.
4. On two slices with the same number of entries it returns normally with the whole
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
    EqualWalkLoopStops /\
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

/-- `equal_items` in two clauses.
1. Without any premise, it is `equal_walk` on two slices with the same number of
   entries, and on others it returns `False` and the context as it was. So what the
   first three clauses of `EqualWalkRefines` say of a charge that fails holds of it as
   well, and one that compares two strings before it calls `equal_walk`, or where the
   numbers of entries differ, is rejected.
2. It returns normally with the whole result of `equalItems`, a failed charge or a
   failed comparison of two atoms included. It rejects one that charges before it
   compares the numbers of entries. -/
def EqualItemsRefines : Prop :=
  (forall (A : Type) (inst : CodeAtom A) (left right : Slice (CodeTree A)) (c : Ctx),
    value.collection.tree.equal_items inst left right c =
      if left.val.length = right.val.length
      then value.collection.tree.equal_walk inst left right c
      else ok (.Ok .False, c)) /\
  (PopsLast popFn -> StringLen lenFn -> StringEq eqFn -> StringCmp cmpFn ->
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
                (equalItems M same mapKeyLen (treesOf z left.val) (treesOf z right.val) s))

end Kalyx.Statements.CollectionTreeText

end
