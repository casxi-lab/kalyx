module

public import KalyxGen.CollectionTreeText.Funs
public import Kalyx.Statements.Value

/-!
# The extracted collection tree and text core: its values and the premises

How the values of `src/value/collection/{key,text,tree}.rs`, as Aeneas translates
them into `KalyxGen.CollectionTreeText`, stand for the values of
`Kalyx.Spec.Value.TreeText`, and what the refinement statements assume of the
functions that the extraction leaves without a definition.

## Values

`treeOf` reads a stored tree constructor by constructor and entry by entry, in
order. `number.Integer` is a declared type without content, so the statements
take an arbitrary function `integerOf` from it to the integers.

## Calls

`Gives R of call expected` says that `call` returns normally and that what it
returns is the whole `expected` result of the specification: on success the value
under `of` and the context under `R`, on failure the error together with the
context after it. `R : Reading S E` says which contexts and errors of the
specification the ones of the code stand for. `sees` is a relation and not a
function, so that it can leave out the contexts for which a charge model says
nothing, such as those with a deadline for `workChargeModel`.

## Premises

The generated code declares the functions that the extraction leaves without a
definition with the keyword `axiom`: they have a type and no property. The functions
of the statements call ten of them. What a statement needs of these is one of the
predicates below, applied to the declared function. `PremisesSatisfiable` says that
the predicates can all hold at once. It does not say that they hold for the
functions of Rust, and Lean cannot prove that `context.Context` has an element,
since its observer is a declared type without content. An eleventh declared
function, `Vec::append`, is called only by the `drop` of a tree, which no statement
is about, so it has no premise.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KalyxGen.CollectionTreeText
open Kalyx.Spec.Fields (LimitField)
open Kalyx.Spec.Value
open Kalyx.Statements.Value (infallibleChargeModel)

namespace Kalyx.Statements.CollectionTreeText

/-! ## The extracted types -/

abbrev CodeTree (A : Type) := value.collection.tree.Tree A
abbrev CodeMapKey := value.collection.key.MapKey
abbrev CodeShape := value.collection.tree.CopyShape
abbrev CodeBounds := value.collection.tree.SliceBounds
abbrev CodeTruth := shared.Truth
abbrev CodeKey (K : Type) := value.collection.key.Key K
abbrev CodeAtom (A : Type) := value.collection.tree.Atom A
abbrev Ctx := context.Context
abbrev Err := error.Error

/-- The tree of the specification. Mathlib has a `Tree` of its own. -/
abbrev SpecTree (A : Type) := Kalyx.Spec.Value.Tree A

/-- What a function returns that takes `&mut Context` and returns `Result<B>`:
the result and the context afterwards, also when it fails. -/
abbrev CodeOutcome (B : Type) := Prod (core.result.Result B Err) Ctx

/-! ## Values of the code as values of the specification -/

/-- A byte of the code as a byte of the specification. -/
def byteOf (b : Std.U8) : UInt8 := UInt8.ofNat b.val

/-- A truth value. -/
def truthOf : CodeTruth -> Truth
  | .True => .true
  | .False => .false
  | .Unknown => .unknown

/-- A classification of a range. -/
def boundsOf : CodeBounds -> SliceBounds
  | .Within => .within
  | .EndBeyond => .endBeyond
  | .StartAfterEnd => .startAfterEnd

/-- A map key; an integer key becomes its image under `integerOf`. -/
def mapKeyOf (integerOf : number.Integer -> Int) : CodeMapKey -> MapKey
  | .Bool b => .bool b
  | .Integer n => .integer (integerOf n)
  | .Text s => .text s

/-- The shape of a container under construction, with its keys in order. -/
def shapeOf (integerOf : number.Integer -> Int) : CodeShape -> CopyShape
  | .List => .list
  | .Tuple => .tuple
  | .Record keys => .record keys.val
  | .Map keys => .map (keys.val.map (mapKeyOf integerOf))

mutual
/-- A stored tree: atoms and strings as they are, containers entry by entry. -/
def treeOf {A : Type} (integerOf : number.Integer -> Int) : CodeTree A -> SpecTree A
  | .Atom a => .atom a
  | .Text s => .text s
  | .List items => .list (vecOf integerOf items)
  | .Tuple items => .tuple (vecOf integerOf items)
  | .Record keys items => .record keys.val (vecOf integerOf items)
  | .Map keys items => .map (keys.val.map (mapKeyOf integerOf)) (vecOf integerOf items)
termination_by structural tree => tree

/-- The entries of a vector of trees, in order. -/
def vecOf {A : Type} (integerOf : number.Integer -> Int) :
    alloc.vec.Vec (CodeTree A) -> List (SpecTree A)
  | .mk items => sliceOf integerOf items
termination_by structural items => items

/-- The entries of a slice of trees, in order. -/
def sliceOf {A : Type} (integerOf : number.Integer -> Int) :
    Slice (CodeTree A) -> List (SpecTree A)
  | .mk _ items _ => entriesOf integerOf items
termination_by structural items => items

/-- The entries of a list of trees with its length in the type, in order. -/
def entriesOf {A : Type} (integerOf : number.Integer -> Int) :
    {n : Nat} -> Aeneas.Data.ListN.ListN (CodeTree A) n -> List (SpecTree A)
  | _, .nil => []
  | _, .cons tree rest => treeOf integerOf tree :: entriesOf integerOf rest
termination_by structural _ items => items
end

/-- The trees of a list, in order. That `vecOf` and `sliceOf` are this function on
the entries is a part of `TreeAbstractionFaithful`. -/
def treesOf {A : Type} (integerOf : number.Integer -> Int) (trees : List (CodeTree A)) :
    List (SpecTree A) :=
  trees.map (treeOf integerOf)

/-! ## Calls -/

/-- Which contexts and errors of a specification with contexts `S` and errors `E`
the contexts `C` and errors `X` stand for. `seen e c x` says it of an error `e`
together with the context `c` after the failure.

In every use `C` and `X` are the types `Ctx` and `Err` of the code, which `Reading`
puts in. They are parameters here because Lean adds theorems of its own to a
structure, for instance that equal values have equal fields, and a theorem outside
the proofs may rest on the three standard axioms alone. With `Ctx` in the fields,
these theorems would rest on the declared type `Observer` inside `Ctx` as well. -/
structure ReadingOf (C X S E : Type) where
  sees : C -> S -> Prop
  seen : X -> C -> E -> Prop

/-- Which contexts and errors of a specification with contexts `S` and errors `E`
the ones of the code stand for. `seen e c x` says it of an error `e` together with
the context `c` after the failure. -/
abbrev Reading (S E : Type) := ReadingOf Ctx Err S E

/-- The strongest reading: the context itself, and as the error of the
specification the error of the code together with the context after it. -/
def Reading.exact : Reading Ctx (Prod Err Ctx) where
  sees := Eq
  seen e c x := x = (e, c)

/-- The error of a charge that would exceed `max_work`. -/
def IsWorkError (e : Err) : Prop :=
  exists exceeded, e.cause = .ResourceLimit exceeded /\ exceeded.id = .Field .Work

/-- A reading for `workChargeModel`, with any relation `sees` between contexts and
amounts of work. Its only error is that of exhausted work, so it speaks of requests
without a deadline that are not cancelled. -/
def Reading.limited (sees : Ctx -> WorkCtx -> Prop) : Reading WorkCtx LimitField where
  sees := sees
  seen e _ x := x = .work /\ IsWorkError e

section
variable {S E B D : Type}

/-- What a call returned stands for a result of the specification. -/
def Agrees (R : Reading S E) (of : B -> D) : CodeOutcome B -> Except E (Prod D S) -> Prop
  | (.Ok b, c), .ok (d, s) => of b = d /\ R.sees c s
  | (.Err e, c), .error x => R.seen e c x
  | _, _ => False

/-- `call` returns normally, neither panicking nor running forever, and what it
returns stands for `expected`: the value and the context on success, the error and
the context after it on failure. -/
def Gives (R : Reading S E) (of : B -> D) (call : Result (CodeOutcome B))
    (expected : Except E (Prod D S)) : Prop :=
  exists r, call = ok r /\ Agrees R of r expected

/-- `call`, which takes no context, returns normally, and its value stands for
`expected`. -/
def ReturnsAs (of : B -> D) (call : Result B) (expected : D) : Prop :=
  exists b, call = ok b /\ of b = expected
end

/-! ## The premises

Each is a predicate of a function, and the statements apply it to the declared
one. -/

/-- The bytes of a string of Rust: at most `isize::MAX`. -/
def StringFits (s : String) : Prop := s.utf8ByteSize <= Usize.max / 2

/-- The text of a map key fits. -/
def MapKeyFits : CodeMapKey -> Prop
  | .Bool _ => True
  | .Integer _ => True
  | .Text s => StringFits s

/-- `Vec::pop` returns the last entry and the vector without it, and `none` and the
empty vector on an empty one, for every type of entries. -/
def PopsLast (pop : forall T : Type, alloc.vec.Vec T ->
    Result (Prod (Option T) (alloc.vec.Vec T))) : Prop :=
  forall (T : Type) (v : alloc.vec.Vec T),
    exists rest, pop T v = ok (v.val.getLast?, rest) /\ rest.val = v.val.dropLast

/-- `String::len` returns the number of bytes of every string that fits. Of all
strings of Lean it could not hold: they have no bound and the result is a
`usize`. -/
def StringLen (len : String -> Result Std.Usize) : Prop :=
  forall s, StringFits s -> exists n, len s = ok n /\ n.val = s.utf8ByteSize

/-- `==` of `String` returns whether the two strings are the same. -/
def StringEq (eq : String -> String -> Result Bool) : Prop :=
  forall a b, eq a b = ok (a == b)

/-- `Ord::cmp` of `String` returns the order of the specification, by characters. -/
def StringCmp (cmp : String -> String -> Result Ordering) : Prop :=
  forall a b, cmp a b = ok (compareString a b)

/-- `Clone::clone` of `String` returns the same string. -/
def StringClone (clone : String -> Result String) : Prop :=
  forall s, clone s = ok s

/-- `str::as_bytes` returns `bytes` for `text`. It says neither that `bytes` is
valid UTF-8 nor that it encodes `text`. -/
def BytesOf (asBytes : Str -> Result (Slice Std.U8)) (text : Str) (bytes : Slice Std.U8) : Prop :=
  asBytes text = ok bytes

/-- An implementation of `Key` measures and compares the listed keys by `keyLen`
and `keyCmp`. A length of `u64::MAX` is left out: one more unit would saturate. It
does not speak of `copy`, which the comparisons do not call. -/
def KeyImplements {K : Type} (inst : CodeKey K) (keyLen : K -> Nat) (keyCmp : K -> K -> Ordering)
    (keys : List K) : Prop :=
  (forall k, List.Mem k keys ->
    exists n, inst.logical_bytes k = ok n /\ n.val = keyLen k /\ n.val < U64.max) /\
  (forall a b, List.Mem a keys -> List.Mem b keys -> inst.order a b = ok (keyCmp a b))

/-- `Key for MapKey` measures every key whose text fits by `mapKeyLen` and compares
all keys in the order of the specification. -/
def MapKeyCompares (logicalBytes : CodeMapKey -> Result Std.U64)
    (order : CodeMapKey -> CodeMapKey -> Result Ordering)
    (integerOf : number.Integer -> Int) (mapKeyLen : MapKey -> Nat) : Prop :=
  (forall k, MapKeyFits k ->
    exists n, logicalBytes k = ok n /\ n.val = mapKeyLen (mapKeyOf integerOf k) /\
      n.val < U64.max) /\
  (forall k l, order k l = ok (MapKey.cmp (mapKeyOf integerOf k) (mapKeyOf integerOf l)))

/-- `Key for MapKey` copies a key to the same key. -/
def MapKeyCopies (copy : CodeMapKey -> Result CodeMapKey) : Prop :=
  forall k, copy k = ok k

/-- Both halves. A statement takes only the half that its function calls. -/
def MapKeyImplements (logicalBytes : CodeMapKey -> Result Std.U64)
    (order : CodeMapKey -> CodeMapKey -> Result Ordering) (copy : CodeMapKey -> Result CodeMapKey)
    (integerOf : number.Integer -> Int) (mapKeyLen : MapKey -> Nat) : Prop :=
  MapKeyCompares logicalBytes order integerOf mapKeyLen /\ MapKeyCopies copy

/-- The `duplicate` of an atom type returns `dup`. -/
def AtomDuplicates {A : Type} (inst : CodeAtom A) (dup : A -> A) : Prop :=
  forall a, inst.duplicate a = ok (dup a)

/-- The `same` of an atom type returns what `same` gives, errors and contexts
included. -/
def AtomCompares {S E A : Type} (R : Reading S E) (inst : CodeAtom A)
    (same : A -> A -> S -> Except E (Prod Truth S)) : Prop :=
  forall p q c s, R.sees c s -> Gives R truthOf (inst.same p q c) (same p q s)

/-- Both halves. Nothing is said of `cost`, `check` and `same_stored`, which the
functions of this target do not call. -/
def AtomReturns {S E A : Type} (R : Reading S E) (inst : CodeAtom A) (dup : A -> A)
    (same : A -> A -> S -> Except E (Prod Truth S)) : Prop :=
  AtomDuplicates inst dup /\ AtomCompares R inst same

/-- Charging returns normally on the contexts that `R` sees, and `M` gives its
success or failure, the error and the context afterwards. -/
def ChargeRefines {S E : Type} (charge : Ctx -> Std.U64 -> Result (CodeOutcome Unit))
    (M : ChargeModel S E) (R : Reading S E) : Prop :=
  forall c s units, R.sees c s ->
    Gives R (fun u => u) (charge c units) ((M.charge units.val s).map fun s1 => ((), s1))

/-! ### Conditions on the input -/

mutual
/-- The steps of a walk inside one entry, without the step of the entry itself. -/
def treeSteps {A : Type} : SpecTree A -> Nat
  | .atom _ => 0
  | .text _ => 0
  | .list items => itemsSteps items
  | .tuple items => itemsSteps items
  | .record _ items => itemsSteps items
  | .map _ items => itemsSteps items

/-- The steps of a walk over the entries: one for each entry, one for the end of
each container and one for the end of this list. -/
def itemsSteps {A : Type} : List (SpecTree A) -> Nat
  | [] => 1
  | tree :: rest => 1 + treeSteps tree + itemsSteps rest
end

/-- The stack of a walk fits into a vector: each of its frames has a step to go. -/
def StackFits {A : Type} (items : List (SpecTree A)) : Prop := itemsSteps items <= Usize.max

mutual
/-- Every string of a tree fits, those among its keys included. -/
def TreeFits {A : Type} : SpecTree A -> Prop
  | .atom _ => True
  | .text s => StringFits s
  | .list items => StringsFit items
  | .tuple items => StringsFit items
  | .record keys items => (forall s, List.Mem s keys -> StringFits s) /\ StringsFit items
  | .map keys items =>
    (forall s, List.Mem (MapKey.text s) keys -> StringFits s) /\ StringsFit items

/-- Every string of the trees fits, those among their keys included. -/
def StringsFit {A : Type} : List (SpecTree A) -> Prop
  | [] => True
  | tree :: rest => TreeFits tree /\ StringsFit rest
end

/-- Two slices have the same number of entries. -/
def SameLength {T : Type} (left right : Slice T) : Prop := left.val.length = right.val.length

/-! ### The declared functions -/

/-- `Vec::pop` with the allocator `Global`, the only one that the code uses. -/
noncomputable abbrev popFn (T : Type) (v : alloc.vec.Vec T) :
    Result (Prod (Option T) (alloc.vec.Vec T)) := alloc.vec.Vec.pop alloc.alloc.Global v
noncomputable abbrev lenFn := alloc.string.String.len
noncomputable abbrev eqFn := alloc.string.String.Insts.CoreCmpPartialEqString.eq
noncomputable abbrev cmpFn := alloc.string.String.Insts.CoreCmpOrd.cmp
noncomputable abbrev cloneFn := alloc.string.String.Insts.CoreCloneClone.clone
noncomputable abbrev asBytesFn := core.str.Str.as_bytes
noncomputable abbrev chargeFn := value.collection.tree.charge
noncomputable abbrev keyBytesFn :=
  value.collection.key.MapKey.Insts.KalyxValueCollectionKeyKey.logical_bytes
noncomputable abbrev keyOrderFn :=
  value.collection.key.MapKey.Insts.KalyxValueCollectionKeyKey.order
noncomputable abbrev keyCopyFn :=
  value.collection.key.MapKey.Insts.KalyxValueCollectionKeyKey.copy

/-! ## The premises can hold -/

/-- The work of a context and its limit. -/
def workOf (c : Ctx) : WorkCtx := { used := c.work.val, limit := c.limits.max_work.val }

/-- Every context, read as its work and its limit. -/
def Reading.metered : Reading WorkCtx LimitField :=
  Reading.limited fun c s => workOf c = s

/-- Every context, for a charge that never fails. -/
def Reading.unmetered : Reading Unit Empty where
  sees _ _ := True
  seen _ _ _ := False

/-- One group of ten functions on the generated types meets all premises at once,
with one atom type, one key type and two slices that meet the conditions on them. Its
`charge` meets the premise under two readings, the exact one and that of
`workChargeModel`, under which it succeeds or fails by the limit. Another `charge`,
which always succeeds, meets it for `infallibleChargeModel`. Each of the three
readings sees every context, so none of this holds for want of a context that is
seen. Each premise on a declared function also rejects a function, so none of them
holds of all, and so do `KeyImplements`, `StackFits`, `StringsFit` and `SameLength` for
a key type or an input.

It would be false if `StringLen` spoke of every string of Lean. It does not say that
the functions of Rust meet the premises, nor that `context.Context` has an element:
Lean cannot prove that, so the clauses that reject a `charge` speak of every context
`c`. `Context::charge` has `max_work` and can fail, so it does not meet the premise
for `infallibleChargeModel` with a reading that sees a context. What the
specification says for that model alone, that `equalItems` agrees with `equalList`,
therefore does not pass to the code this way. -/
def PremisesSatisfiable : Prop :=
  (exists (pop : forall T : Type, alloc.vec.Vec T -> Result (Prod (Option T) (alloc.vec.Vec T)))
      (len : String -> Result Std.Usize) (eq : String -> String -> Result Bool)
      (cmp : String -> String -> Result Ordering) (clone : String -> Result String)
      (asBytes : Str -> Result (Slice Std.U8))
      (charge : Ctx -> Std.U64 -> Result (CodeOutcome Unit))
      (keyBytes : CodeMapKey -> Result Std.U64)
      (keyOrder : CodeMapKey -> CodeMapKey -> Result Ordering)
      (keyCopy : CodeMapKey -> Result CodeMapKey)
      (integerOf : number.Integer -> Int) (mapKeyLen : MapKey -> Nat)
      (atom : CodeAtom Nat) (key : CodeKey Nat) (left right : Slice (CodeTree Nat)),
    PopsLast pop /\ StringLen len /\ StringEq eq /\ StringCmp cmp /\ StringClone clone /\
      (forall text, exists bytes, BytesOf asBytes text bytes) /\
      MapKeyImplements keyBytes keyOrder keyCopy integerOf mapKeyLen /\
      (forall s, mapKeyLen (.text s) = s.utf8ByteSize) /\
      (exists M : ChargeModel Ctx (Prod Err Ctx), ChargeRefines charge M Reading.exact) /\
      ChargeRefines charge workChargeModel Reading.metered /\
      (forall (S E : Type) (R : Reading S E),
        AtomReturns R atom (fun a => a) fun p q s => .ok (Truth.ofDecide (p = q), s)) /\
      KeyImplements key (fun _ => 1) compare [0, 1] /\
      2 <= left.val.length /\ SameLength left right /\
      StackFits (treesOf integerOf left.val) /\
      StringsFit (treesOf integerOf left.val) /\ StringsFit (treesOf integerOf right.val)) /\
  (exists charge : Ctx -> Std.U64 -> Result (CodeOutcome Unit),
    ChargeRefines charge infallibleChargeModel Reading.unmetered) /\
  (forall c, exists s, Reading.exact.sees c s) /\
  (forall c, exists s, Reading.metered.sees c s) /\
  (forall c, exists s, Reading.unmetered.sees c s) /\
  Not (PopsLast fun _ v => ok (v.val.head?, v)) /\
  Not (StringLen fun _ => ok 0#usize) /\
  Not (StringEq fun _ _ => ok true) /\
  Not (StringCmp fun _ _ => ok .eq) /\
  Not (StringClone fun _ => ok "") /\
  (forall text bytes, Not (BytesOf (fun _ => fail .panic) text bytes)) /\
  (forall keyBytes z l, Not (MapKeyCompares keyBytes (fun _ _ => ok .eq) z l)) /\
  (forall keyOrder z l, Not (MapKeyCompares (fun _ => ok 18446744073709551615#u64) keyOrder z l)) /\
  Not (MapKeyCopies fun _ => ok (.Bool false)) /\
  (forall (copy : Nat -> Result Nat) keyLen, Not (KeyImplements
    { logical_bytes := fun _ => ok 1#u64, order := fun _ _ => ok .eq, copy := copy }
    keyLen compare [0, 1])) /\
  (forall (copy : Nat -> Result Nat) keyLen keyCmp, Not (KeyImplements
    { logical_bytes := fun _ => ok 18446744073709551615#u64, order := fun a b => ok (compare a b),
      copy := copy } keyLen keyCmp [0])) /\
  (forall c : Ctx, c.work.val = c.limits.max_work.val ->
    Not (ChargeRefines (fun c _ => ok (.Ok (), c)) workChargeModel Reading.metered)) /\
  (forall (c : Ctx) (e : Err), c.work.val < c.limits.max_work.val ->
    Not (ChargeRefines (fun c _ => ok (.Err e, c)) workChargeModel Reading.metered)) /\
  (forall (_ : Ctx) (M : ChargeModel Ctx (Prod Err Ctx)),
    Not (ChargeRefines (fun _ _ => fail .panic) M Reading.exact)) /\
  (exists items : List (SpecTree Nat), Not (StackFits items)) /\
  (exists items : List (SpecTree Nat), Not (StringsFit items)) /\
  Not (SameLength (Slice.new Nat) (Slice.from [0] (by scalar_tac)))

/-! ## The representation keeps what differs -/

/-- The functions above keep every difference between two values, except that an
integer key is known only by its image under `integerOf`. The clauses on keys,
shapes and trees say it for one layer: two values have the same image exactly when
they have the same constructor and their parts have the same images. The last
clause puts the images under all functions `integerOf` together: trees that agree
under each of them are the same tree.

It rejects a representation that drops the keys of a record. It does not say that
some `integerOf` keeps all integers apart, which Lean cannot prove. It allows a
representation that exchanges two constructors with the same parts:
`CollectionVectorWitnesses` and the checks of
`Kalyx.SpecTests.CollectionTreeText.Vectors` compare the constructors by name. -/
def TreeAbstractionFaithful : Prop :=
  (forall a b : CodeTruth, truthOf a = truthOf b <-> a = b) /\
  (forall a b : CodeBounds, boundsOf a = boundsOf b <-> a = b) /\
  (forall a b : Std.U8, byteOf a = byteOf b <-> a = b) /\
  (forall b : Std.U8, (byteOf b).toNat = b.val) /\
  (forall z k l, mapKeyOf z k = mapKeyOf z l <->
    match k, l with
    | .Bool a, .Bool b => a = b
    | .Integer m, .Integer n => z m = z n
    | .Text a, .Text b => a = b
    | _, _ => False) /\
  (forall z s t, shapeOf z s = shapeOf z t <->
    match s, t with
    | .List, .List => True
    | .Tuple, .Tuple => True
    | .Record ks, .Record ls => ks = ls
    | .Map ks, .Map ls => ks.val.map (mapKeyOf z) = ls.val.map (mapKeyOf z)
    | _, _ => False) /\
  (forall (A : Type) z (v : alloc.vec.Vec (CodeTree A)), vecOf z v = treesOf z v.val) /\
  (forall (A : Type) z (s : Slice (CodeTree A)), sliceOf z s = treesOf z s.val) /\
  (forall (A : Type) z (t u : CodeTree A), treeOf z t = treeOf z u <->
    match t, u with
    | .Atom a, .Atom b => a = b
    | .Text a, .Text b => a = b
    | .List cs, .List ds => treesOf z cs.val = treesOf z ds.val
    | .Tuple cs, .Tuple ds => treesOf z cs.val = treesOf z ds.val
    | .Record ks cs, .Record ls ds => ks = ls /\ treesOf z cs.val = treesOf z ds.val
    | .Map ks cs, .Map ls ds =>
      ks.val.map (mapKeyOf z) = ls.val.map (mapKeyOf z) /\ treesOf z cs.val = treesOf z ds.val
    | _, _ => False) /\
  (forall (A : Type) (t u : CodeTree A), (forall z, treeOf z t = treeOf z u) -> t = u)

end Kalyx.Statements.CollectionTreeText

end
