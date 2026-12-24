module

public import Kalyx.Spec.Value.Cost

/-!
# Value model: collection tree and text core specifications

This module specifies the ten functions of the `dyn`-free collection tree and
text core planned for implementation refinement:

* text UTF-8 scanning (`startsCharacter`, `charCount`, `charOffset`);
* range and size helpers (`smaller`, `sliceBounds`);
* charged key comparison (`compareKeys`, and pairwise `sameKeys`);
* generic `Tree A` container reassembly and charged explicit-stack walks
  (`finish`, `copyItems`, `equalItems`, `equalWalk`).

Arrays, typed columns, data tables, and `copy_extents` are excluded from
release 0.3.

Every charged operation is parameterized by an abstract `ChargeModel Ctx Err`
so refinement proofs can instantiate `Ctx` with an extracted request context
and `charge` with the cut function `charge` of `tree.rs`, which only calls
`Context::charge`, while executable specification tests and budget-monotonicity
statements instantiate it with `WorkCtx`.
-/

@[expose] public section

namespace Kalyx.Spec.Value

open Kalyx.Spec.Fields (LimitField)

/-! ## Abstract and concrete work-charging models -/

/-- Abstract work-charging hook: `charge amount ctx` either succeeds with an
updated context or fails with an error of type `Err`. -/
structure ChargeModel (Ctx Err : Type) where
  charge : Nat -> Ctx -> Except Err Ctx

/-- Minimal concrete work-budget context for executable specification tests and
work-budget properties. -/
structure WorkCtx where
  used : Nat
  limit : Nat
  deriving DecidableEq, Repr

/-- Work-charging model for `WorkCtx`: fails with `ValueOutcome.resourceLimit
.work` (represented via `LimitField`) when `used + amount > limit`, and
otherwise increments `used` by `amount`. -/
def workChargeModel : ChargeModel WorkCtx LimitField where
  charge amount ctx :=
    if ctx.used + amount <= ctx.limit then
      .ok { ctx with used := ctx.used + amount }
    else
      .error .work

/-! ## Text UTF-8 scanning (`starts_character`, `char_count`, `char_offset`) -/

/-- Whether a UTF-8 byte starts a Unicode scalar value: its two high bits are
not `10` (`byte &&& 0xC0 != 0x80`), equivalently `byte < 0x80` or
`byte >= 0xC0`. -/
def startsCharacter (byte : UInt8) : Bool :=
  (byte &&& 0xC0) != 0x80

/-- Helper loop for `charCount`: scans remaining `bytes`, charging 1 unit per
byte and counting bytes satisfying `startsCharacter`. -/
def charCountAux {Ctx Err : Type} (M : ChargeModel Ctx Err) :
    List UInt8 -> Nat -> Ctx -> Except Err (Prod Nat Ctx)
  | [], count, ctx => .ok (count, ctx)
  | b :: rest, count, ctx =>
    match M.charge 1 ctx with
    | .error e => .error e
    | .ok ctx' =>
      let count' := if startsCharacter b then count + 1 else count
      charCountAux M rest count' ctx'

/-- Character count over a UTF-8 byte sequence (`char_count`): charges 1 unit
per byte scanned and counts start bytes, stopping at the first failed charge. -/
def charCount {Ctx Err : Type} (M : ChargeModel Ctx Err) (bytes : List UInt8) (ctx : Ctx) :
    Except Err (Prod Nat Ctx) :=
  charCountAux M bytes 0 ctx

/-- Pure specification of the byte offset of the `pos`-th character start byte
in `bytes`, or `bytes.length` when fewer than `pos + 1` start bytes exist. -/
def nthStartOffsetAux : List UInt8 -> Nat -> Nat -> Nat -> Nat
  | [], _, idx, _ => idx
  | b :: rest, pos, idx, seen =>
    if startsCharacter b then
      if seen == pos then idx
      else nthStartOffsetAux rest pos (idx + 1) (seen + 1)
    else
      nthStartOffsetAux rest pos (idx + 1) seen

/-- Pure byte offset of the `pos`-th character in `bytes`, or `bytes.length`
when `pos` is at or beyond the number of start bytes. -/
def nthStartOffset (bytes : List UInt8) (pos : Nat) : Nat :=
  nthStartOffsetAux bytes pos 0 0

/-- Helper loop for `charOffset`: scans remaining `bytes` starting at byte
`idx` with `seen` start bytes observed so far, charging 1 unit per byte
scanned and returning `idx` immediately when the `pos`-th start byte is hit. -/
def charOffsetAux {Ctx Err : Type} (M : ChargeModel Ctx Err) :
    List UInt8 -> Nat -> Nat -> Nat -> Ctx -> Except Err (Prod Nat Ctx)
  | [], _, idx, _, ctx => .ok (idx, ctx)
  | b :: rest, pos, idx, seen, ctx =>
    match M.charge 1 ctx with
    | .error e => .error e
    | .ok ctx' =>
      if startsCharacter b then
        if seen == pos then .ok (idx, ctx')
        else charOffsetAux M rest pos (idx + 1) (seen + 1) ctx'
      else
        charOffsetAux M rest pos (idx + 1) seen ctx'

/-- Byte offset of character `pos` in a UTF-8 byte sequence (`char_offset`),
or `bytes.length` if fewer than `pos + 1` characters exist, charging 1 unit
for every byte scanned up to and including the matching start byte (or all
bytes if none matches). -/
def charOffset {Ctx Err : Type} (M : ChargeModel Ctx Err) (bytes : List UInt8) (pos : Nat)
    (ctx : Ctx) : Except Err (Prod Nat Ctx) :=
  charOffsetAux M bytes pos 0 0 ctx

/-! ## Bounds and comparison helpers (`smaller`, `slice_bounds`, `compare_keys`) -/

/-- Minimum of two natural numbers (`smaller`). -/
def smaller (a b : Nat) : Nat :=
  if a < b then a else b

/-- Classification of a half-open range `[lo, hi)` against a sequence length
(`SliceBounds` in `tree.rs`). -/
inductive SliceBounds where
  | within
  | endBeyond
  | startAfterEnd
  deriving DecidableEq, Repr

/-- Classify `[lo, hi)` against `len` (`slice_bounds`): checks `hi > len`
(`endBeyond`) before `lo > hi` (`startAfterEnd`), else `within`. -/
def sliceBounds (len lo hi : Nat) : SliceBounds :=
  if len < hi then .endBeyond
  else if hi < lo then .startAfterEnd
  else .within

/-- Charged key comparison (`compare_keys`): charges `smaller (keyLen a)
(keyLen b) + 1` work units before returning `keyCmp a b`. -/
def compareKeys {Ctx Err K : Type} (M : ChargeModel Ctx Err) (keyLen : K -> Nat)
    (keyCmp : K -> K -> Ordering) (a b : K) (ctx : Ctx) :
    Except Err (Prod Ordering Ctx) :=
  match M.charge (smaller (keyLen a) (keyLen b) + 1) ctx with
  | .error e => .error e
  | .ok ctx' => .ok (keyCmp a b, ctx')

/-- Pairwise charged key equality (`same_keys`): unequal key list lengths
return `false` with zero charges; otherwise compares pairwise via
`compareKeys`, stopping at the first unequal pair or failed charge. -/
def sameKeysAux {Ctx Err K : Type} (M : ChargeModel Ctx Err) (keyLen : K -> Nat)
    (keyCmp : K -> K -> Ordering) :
    List K -> List K -> Ctx -> Except Err (Prod Bool Ctx)
  | [], [], ctx => .ok (true, ctx)
  | a :: xs, b :: ys, ctx =>
    match compareKeys M keyLen keyCmp a b ctx with
    | .error e => .error e
    | .ok (.eq, ctx') => sameKeysAux M keyLen keyCmp xs ys ctx'
    | .ok (_, ctx') => .ok (false, ctx')
  | _, _, ctx => .ok (false, ctx)

/-- Pairwise charged equality of two key lists (`same_keys`). -/
def sameKeys {Ctx Err K : Type} (M : ChargeModel Ctx Err) (keyLen : K -> Nat)
    (keyCmp : K -> K -> Ordering) (xs ys : List K) (ctx : Ctx) :
    Except Err (Prod Bool Ctx) :=
  if xs.length != ys.length then .ok (false, ctx)
  else sameKeysAux M keyLen keyCmp xs ys ctx

/-- Charged key copying helper (`copy_keys`): charges 1 unit per key before
copying it. -/
def copyKeys {Ctx Err K : Type} (M : ChargeModel Ctx Err) :
    List K -> Ctx -> Except Err (Prod (List K) Ctx)
  | [], ctx => .ok ([], ctx)
  | k :: rest, ctx =>
    match M.charge 1 ctx with
    | .error e => .error e
    | .ok ctx' =>
      match copyKeys M rest ctx' with
      | .error e => .error e
      | .ok (ks', ctx'') => .ok (k :: ks', ctx'')

/-! ## Generic `dyn`-free collection tree (`Tree A`) and traversals -/

/-- Stored collection tree over an abstract atom type `A` (`Tree<Atom>`):
six variants covering atoms and the five release 0.3 collection kinds. Arrays,
typed columns, and data tables are excluded. -/
inductive Tree (A : Type) where
  | atom (a : A)
  | text (s : String)
  | list (items : List (Tree A))
  | tuple (items : List (Tree A))
  | record (keys : List String) (items : List (Tree A))
  | map (keys : List MapKey) (items : List (Tree A))

/-- Container shape carried by a copy frame (`CopyShape` in `tree.rs`, without
`Array`). -/
inductive CopyShape where
  | list
  | tuple
  | record (keys : List String)
  | map (keys : List MapKey)
  deriving DecidableEq, Repr

/-- Reassemble a completed container from its `CopyShape` and copied child
list (`finish` in `tree.rs`). -/
def finish {A : Type} (shape : CopyShape) (built : List (Tree A)) : Tree A :=
  match shape with
  | .list => .list built
  | .tuple => .tuple built
  | .record keys => .record keys built
  | .map keys => .map keys built

mutual
/-- Structural well-formedness of a stored `Tree`: every `record` and `map`
has parallel key and child lists of equal length, recursively. -/
def Tree.Valid {A : Type} : Tree A -> Prop
  | .atom _ => True
  | .text _ => True
  | .list items => TreeListValid items
  | .tuple items => TreeListValid items
  | .record keys items => keys.length = items.length /\ TreeListValid items
  | .map keys items => keys.length = items.length /\ TreeListValid items

/-- Every tree in a list is structurally valid. -/
def TreeListValid {A : Type} : List (Tree A) -> Prop
  | [] => True
  | t :: rest => t.Valid /\ TreeListValid rest
end

mutual
/-- Interpret a stored `Tree A` as a logical `Val A` by zipping parallel
key and child lists. -/
def Tree.toVal {A : Type} : Tree A -> Val A
  | .atom a => .atom a
  | .text s => .text s.toList
  | .list items => .list (treeListToVals items)
  | .tuple items => .tuple (treeListToVals items)
  | .record keys items => .record (keys.zip (treeListToVals items))
  | .map keys items => .map (keys.zip (treeListToVals items))

/-- Interpret a list of stored trees as a list of logical values. -/
def treeListToVals {A : Type} : List (Tree A) -> List (Val A)
  | [] => []
  | t :: rest => t.toVal :: treeListToVals rest
end

mutual
/-- Exact number of unit work charges performed by `copyItems` on a tree node
(excluding the caller's step charge for the node itself): 0 for `atom`/`text`,
child walk steps for `list`/`tuple`, and `keys.length` plus child walk steps
for `record`/`map`. -/
def copyTreeWork {A : Type} : Tree A -> Nat
  | .atom _ => 0
  | .text _ => 0
  | .list items => copyItemsWork items
  | .tuple items => copyItemsWork items
  | .record keys items => keys.length + copyItemsWork items
  | .map keys items => keys.length + copyItemsWork items

/-- Exact number of unit work charges performed by `copyItems` on `items`:
one charge per element, its subtree charges, plus one charge for closing the
frame. -/
def copyItemsWork {A : Type} : List (Tree A) -> Nat
  | [] => 1
  | t :: rest => 1 + copyTreeWork t + copyItemsWork rest
end

mutual
/-- Charged copy of a single tree node (after the caller charged 1 unit for
the node step). -/
def copyTree {A Ctx Err : Type} (M : ChargeModel Ctx Err) (duplicate : A -> A) :
    Tree A -> Ctx -> Except Err (Prod (Tree A) Ctx)
  | .atom a, ctx => .ok (.atom (duplicate a), ctx)
  | .text s, ctx => .ok (.text s, ctx)
  | .list cs, ctx =>
    match copyItems M duplicate cs ctx with
    | .error e => .error e
    | .ok (cs', ctx') => .ok (finish .list cs', ctx')
  | .tuple cs, ctx =>
    match copyItems M duplicate cs ctx with
    | .error e => .error e
    | .ok (cs', ctx') => .ok (finish .tuple cs', ctx')
  | .record ks cs, ctx =>
    match copyKeys M ks ctx with
    | .error e => .error e
    | .ok (ks', ctx1) =>
      match copyItems M duplicate cs ctx1 with
      | .error e => .error e
      | .ok (cs', ctx2) => .ok (finish (.record ks') cs', ctx2)
  | .map ks cs, ctx =>
    match copyKeys M ks ctx with
    | .error e => .error e
    | .ok (ks', ctx1) =>
      match copyItems M duplicate cs ctx1 with
      | .error e => .error e
      | .ok (cs', ctx2) => .ok (finish (.map ks') cs', ctx2)

/-- Charged explicit-stack copy walk over `items` (`copy_items` in `tree.rs`):
charges 1 unit before handling each element and 1 unit at the end of every
container's child list, calling `duplicate` on atoms only and copying keys
before descending into children. -/
def copyItems {A Ctx Err : Type} (M : ChargeModel Ctx Err) (duplicate : A -> A) :
    List (Tree A) -> Ctx -> Except Err (Prod (List (Tree A)) Ctx)
  | [], ctx =>
    match M.charge 1 ctx with
    | .error e => .error e
    | .ok ctx' => .ok ([], ctx')
  | t :: rest, ctx =>
    match M.charge 1 ctx with
    | .error e => .error e
    | .ok ctx1 =>
      match copyTree M duplicate t ctx1 with
      | .error e => .error e
      | .ok (t', ctx2) =>
        match copyItems M duplicate rest ctx2 with
        | .error e => .error e
        | .ok (rest', ctx3) => .ok (t' :: rest', ctx3)
end

/-- Key byte-length measure for `MapKey` in charged key comparison,
parameterized by an arbitrary `mapKeyLen : MapKey -> Nat`. -/
def stringKeyLen (s : String) : Nat := s.utf8ByteSize

mutual
/-- Charged three-valued comparison of one pair of tree nodes (after the
caller charged 1 unit for the pair step), threading the running `acc : Truth`
and short-circuiting immediately on `.false` or error. -/
def equalTree {A Ctx Err : Type} (M : ChargeModel Ctx Err)
    (same : A -> A -> Ctx -> Except Err (Prod Truth Ctx))
    (mapKeyLen : MapKey -> Nat) :
    Tree A -> Tree A -> Truth -> Ctx -> Except Err (Prod Truth Ctx)
  | .atom p, .atom q, acc, ctx =>
    match same p q ctx with
    | .error e => .error e
    | .ok (.false, ctx') => .ok (.false, ctx')
    | .ok (.unknown, ctx') => .ok (.unknown, ctx')
    | .ok (.true, ctx') => .ok (acc, ctx')
  | .text a, .text b, acc, ctx =>
    match M.charge (smaller a.utf8ByteSize b.utf8ByteSize + 1) ctx with
    | .error e => .error e
    | .ok ctx' => if a == b then .ok (acc, ctx') else .ok (.false, ctx')
  | .list cs, .list ds, acc, ctx =>
    if cs.length != ds.length then .ok (.false, ctx)
    else equalWalk M same mapKeyLen cs ds acc ctx
  | .tuple cs, .tuple ds, acc, ctx =>
    if cs.length != ds.length then .ok (.false, ctx)
    else equalWalk M same mapKeyLen cs ds acc ctx
  | .record ks cs, .record ls ds, acc, ctx =>
    if cs.length != ds.length then .ok (.false, ctx)
    else
      match sameKeys M stringKeyLen compareString ks ls ctx with
      | .error e => .error e
      | .ok (false, ctx1) => .ok (.false, ctx1)
      | .ok (true, ctx1) => equalWalk M same mapKeyLen cs ds acc ctx1
  | .map ks cs, .map ls ds, acc, ctx =>
    if cs.length != ds.length then .ok (.false, ctx)
    else
      match sameKeys M mapKeyLen MapKey.cmp ks ls ctx with
      | .error e => .error e
      | .ok (false, ctx1) => .ok (.false, ctx1)
      | .ok (true, ctx1) => equalWalk M same mapKeyLen cs ds acc ctx1
  | _, _, _, ctx => .ok (.false, ctx)

/-- Charged three-valued equality walk (`equal_walk` in `tree.rs`) over two
equal-length tree slices: charges 1 unit per step (including end-of-slice),
short-circuits immediately on `.false`, keeps `.unknown` once observed without
promoting to `.true`, and stops at the first failed charge or atom hook error. -/
def equalWalk {A Ctx Err : Type} (M : ChargeModel Ctx Err)
    (same : A -> A -> Ctx -> Except Err (Prod Truth Ctx))
    (mapKeyLen : MapKey -> Nat) :
    List (Tree A) -> List (Tree A) -> Truth -> Ctx -> Except Err (Prod Truth Ctx)
  | [], [], acc, ctx =>
    match M.charge 1 ctx with
    | .error e => .error e
    | .ok ctx' => .ok (acc, ctx')
  | x :: xs, y :: ys, acc, ctx =>
    match M.charge 1 ctx with
    | .error e => .error e
    | .ok ctx1 =>
      match equalTree M same mapKeyLen x y acc ctx1 with
      | .error e => .error e
      | .ok (.false, ctx2) => .ok (.false, ctx2)
      | .ok (acc', ctx2) => equalWalk M same mapKeyLen xs ys acc' ctx2
  | _, _, _, ctx => .ok (.false, ctx)
end

/-- Top-level charged three-valued equality of two tree slices (`equal_items`
in `tree.rs`): unequal slice lengths return `.false` with zero charges;
otherwise delegates to `equalWalk` starting from `Truth.true`. -/
def equalItems {A Ctx Err : Type} (M : ChargeModel Ctx Err)
    (same : A -> A -> Ctx -> Except Err (Prod Truth Ctx))
    (mapKeyLen : MapKey -> Nat)
    (left right : List (Tree A)) (ctx : Ctx) : Except Err (Prod Truth Ctx) :=
  if left.length != right.length then .ok (.false, ctx)
  else equalWalk M same mapKeyLen left right .true ctx

end Kalyx.Spec.Value

end
