module

public import Kalyx.Spec.Value.TreeText

/-!
# Statements about the value model and collection tree/text core

The registered statements of `Kalyx.Spec.Value`, each a proposition named here
and proved, or to be proved, by a theorem under `Kalyx.Proofs.Value`. They are
written from the value model contract (`docs/components/value/contract.md`),
the shared result types contract (`docs/components/shared-results/contract.md`),
the encoding tag-space contract (`docs/components/encoding/contract.md`), and
the value-kinds rules of `docs/semantics.md`.

Twelve propositions cover the release 0.3 value model:

1. `ValueKindRegistry`: 53 active constructible value kinds (37 existing + 16
   release 0.3), distinct canonical names and disjoint wire tags, 4 reserved
   non-constructible slots (`0xC0..=0xC3`, total 57 slots), and exclusion of
   `boolean`, arrays, columns, data tables, and reserved-slot constructors.
2. `ErasedPolynomialDispatch`: closed five-ring dispatch (`ErasedPoly`) with
   exact downcasting and `variableMismatch` on cross-ring or unequal-parent
   operations.
3. `Binary64BitIdentity`: finite-only IEEE 754 bit patterns, distinct `+0.0`
   and `-0.0`, and lossless 28-byte pure-integer lowercase hex display.
4. `UnifiedTruthAlgebra`: unified three-valued `Truth` absorbing `Boolean`,
   strong Kleene `Truth.and`, three-valued `Truth.equal`, and iterator `filter`
   predicate classification (`MathState.undecided` on `unknown`).
5. `StructuralEqualitySoundness`: soundness of three-valued `equal` (`COL-R01`)
   and equivalence-relation laws of two-valued `storedEq`.
6. `MapKeyTotalOrder`: tag-first cross-kind strict total order
   (`0x00 Bool < 0x01 Integer < 0x02 Text`) and rejection of `Truth.unknown` as
   a map key with `unsupported`.
7. `WellFormedCollectionOperations`: canonical unordered construction of
   records and maps (`COL-R02`) and collection operations (`COL-R03`..`COL-R06`).
8. `MaxDepthBoundaryEnforcement`: `max_depth` enforced at literal-parse and
   wire encode/decode boundaries, exempt at runtime construction and traversal
   (bounded instead by storage and work).
9. `StorageCostFormulas`: exact `COL-R08` `(nodes, bytes)` formulas --
   container `(1, 8)`, string `(1, 8 + b)`, key extra `(0, b(k))` -- plus
   positivity, concatenation additivity, nesting monotonicity, and length bound.
10. `UnifiedLimitsAdmission`: nine-field `Limits`, unified `max_nodes` /
    `max_storage_bytes` admission with `nodes` overflow priority (`COL-R09`),
    and atomic session assignment (`COL-R10`).
11. `TextScanAndSliceBounds`: specifications of `starts_character`,
    `char_count`, `char_offset`, `smaller`, and `slice_bounds`.
12. `TreeTraversalAndKeyCompare`: specifications of `compare_keys`, `finish`,
    `copy_items`, `equal_items`, and `equal_walk` without arrays or data tables.
-/

@[expose] public section

namespace Kalyx.Statements.Value

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Value

/-! ## Helper definitions for statements -/

/-- Exact number of unit work charges executed by `charOffset` on `bytes` for
character index `pos`: `nthStartOffset bytes pos + 1` when `pos` lies within
the character count, and `bytes.length` otherwise. -/
def offsetCharges (bytes : List UInt8) (pos : Nat) : Nat :=
  if pos < (bytes.filter startsCharacter).length then
    nthStartOffset bytes pos + 1
  else
    bytes.length

/-- Infallible zero-state charge model used to relate `equalItems` /
`equalWalk` to recursive `equalList` whenever all charges succeed. -/
def infallibleChargeModel : ChargeModel Unit Empty where
  charge _ _ := .ok ()

/-- Pure atom equality hook lifted into `infallibleChargeModel`. -/
def pureAtomSame {A : Type} (eq : A -> A -> Truth) :
    A -> A -> Unit -> Except Empty (Prod Truth Unit) :=
  fun p q _ => .ok (eq p q, ())

/-! ## Value kinds, erased polynomials, and finite binary64 -/

/-- The static value-kind registry freezes 53 active constructible kinds (37
existing release 0.1-0.2 kinds in `0x00..=0x24` and 16 release 0.3 kinds in
`0x40..=0x4F`), pairwise distinct valid kind names and wire tags, 4 reserved
non-constructible slot tags (`0xC0..=0xC3`) totaling 57 registered slots, no
separate `boolean` or deferred collection/reserved constructible kinds, and
deterministic `resolveConstructibleTag` behavior. -/
def ValueKindRegistry : Prop :=
  ValueKind.all.length = 53 /\
  (ValueKind.all.filter fun k => k.descriptor.origin == .existing0102).length = 37 /\
  (ValueKind.all.filter fun k => k.descriptor.origin == .release03).length = 16 /\
  (forall k : ValueKind, List.Mem k ValueKind.all) /\
  (ValueKind.all.map fun k => k.descriptor.name).Nodup /\
  (ValueKind.all.map fun k => k.descriptor.tag).Nodup /\
  (forall k : ValueKind, isKindName k.descriptor.name = true) /\
  (forall k : ValueKind,
    match k.descriptor.origin with
    | .existing0102 => k.descriptor.tag <= 0x24
    | .release03 => 0x40 <= k.descriptor.tag /\ k.descriptor.tag <= 0x4F) /\
  (forall k : ValueKind,
    Not (k.descriptor.name = "boolean") /\
    Not (k.descriptor.name = "array") /\
    Not (k.descriptor.name = "column") /\
    Not (k.descriptor.name = "data-table") /\
    Not (k.descriptor.name = "quantity") /\
    Not (k.descriptor.name = "date") /\
    Not (k.descriptor.name = "distribution") /\
    Not (k.descriptor.name = "geometry")) /\
  reservedSlotTags.length = 4 /\
  totalRegisteredSlots = 57 /\
  (forall k : ValueKind, resolveConstructibleTag k.descriptor.tag = .value k) /\
  (forall t : Nat, List.Mem t reservedSlotTags ->
    resolveConstructibleTag t = .fault .unsupported) /\
  (forall t : Nat, ValueKind.ofTag? t = none -> reservedSlotTags.contains t = false ->
    resolveConstructibleTag t = .fault .invalidEncoding)

/-- Closed five-ring dispatch for erased univariate polynomials
(`ErasedPolynomial`): five base scalar rings, exact downcasting, and
`variableMismatch` on cross-ring or unequal-parent pairs. -/
def ErasedPolynomialDispatch : Prop :=
  BaseScalarRing.all.length = 5 /\
  BaseScalarRing.all.Nodup /\
  (forall r : BaseScalarRing, List.Mem r BaseScalarRing.all) /\
  (forall (Parent Elem : Type) (target : BaseScalarRing) (p : ErasedPoly Parent Elem),
    p.downcast target = some (p.parent, p.poly) <-> p.ring = target) /\
  (forall (Parent Elem : Type) (sameParent : BaseScalarRing -> Parent -> Parent -> Bool)
      (a b : ErasedPoly Parent Elem),
    (ErasedPoly.checkPair sameParent a b = .value () <->
      a.ring = b.ring /\ sameParent a.ring a.parent b.parent = true) /\
    (ErasedPoly.checkPair sameParent a b = .fault .variableMismatch <->
      Not (a.ring = b.ring) \/ sameParent a.ring a.parent b.parent = false))

/-- Finite IEEE 754 `binary64` bit-pattern identity: non-finite bit patterns
(exponent `0x7FF`) are rejected with `invalidEncoding`, `+0.0` and `-0.0` are
distinct finite values, and pure-integer `binary64Display` produces a fixed
28-byte lossless bijection on all 64-bit bit patterns. -/
def Binary64BitIdentity : Prop :=
  mkBinary64Bits 0x0000000000000000 = .value 0x0000000000000000 /\
  mkBinary64Bits 0x8000000000000000 = .value 0x8000000000000000 /\
  Not (binary64Display 0x0000000000000000 = binary64Display 0x8000000000000000) /\
  (forall bits : Nat, bits < 2 ^ 64 -> binary64Exponent bits = 0x7FF ->
    mkBinary64Bits bits = .fault .invalidEncoding) /\
  (forall bits : Nat, bits < 2 ^ 64 -> Not (binary64Exponent bits = 0x7FF) ->
    mkBinary64Bits bits = .value bits) /\
  (forall bits : Nat, (binary64Display bits).utf8ByteSize = 28) /\
  (forall b1 b2 : Nat, b1 < 2 ^ 64 -> b2 < 2 ^ 64 ->
    binary64Display b1 = binary64Display b2 -> b1 = b2)

/-! ## Unified Truth, structural equality, and MapKey total order -/

/-- Unified three-valued `Truth` absorbing `Boolean`: exact embedding of
booleans, strong Kleene conjunction (`Truth.and`), three-valued equality
(`Truth.equal`), and `filterDecision` (`unknown` settles to
`MathState.undecided`, non-truth fails with `unsupported`). -/
def UnifiedTruthAlgebra : Prop :=
  (forall b : Bool, Truth.toBool? (Truth.ofBool b) = some b) /\
  Truth.toBool? .unknown = none /\
  (forall a b : Truth, Truth.and a b = Truth.and b a) /\
  (forall a b c : Truth, Truth.and (Truth.and a b) c = Truth.and a (Truth.and b c)) /\
  (forall a : Truth, Truth.and .true a = a /\ Truth.and .false a = .false) /\
  (forall (a b : Truth) (P Q : Prop),
    a.Sound P -> b.Sound Q -> (Truth.and a b).Sound (P /\ Q)) /\
  Truth.equal .true .true = .true /\
  Truth.equal .false .false = .true /\
  Truth.equal .true .false = .false /\
  Truth.equal .false .true = .false /\
  (forall t : Truth, Truth.equal .unknown t = .unknown /\ Truth.equal t .unknown = .unknown) /\
  Truth.storedEq .unknown .unknown = true /\
  filterDecision (some .true) = .keep /\
  filterDecision (some .false) = .skip /\
  filterDecision (some .unknown) = .state .undecided /\
  filterDecision none = .fault .unsupported

/-- Two equalities on collection values (`COL-R01`): three-valued structural
`equal` is sound whenever atom equality is sound and returns `false` across
distinct constructors or lengths, while two-valued `storedEq` is an
equivalence relation whenever the atom boolean equality is. -/
def StructuralEqualitySoundness : Prop :=
  (forall (A : Type) (eq : A -> A -> Truth),
    (forall a b, (eq a b).Sound (a = b)) ->
    forall v w : Val A, (equal eq v w).Sound (v = w)) /\
  (forall (A : Type) (eq : A -> A -> Truth) (xs ys : List (Val A)),
    Not (xs.length = ys.length) -> equal eq (.list xs) (.list ys) = .false) /\
  (forall (A : Type) (eq : A -> A -> Truth) (a : A) (xs : List Char),
    equal eq (.atom a) (.text xs) = .false) /\
  (forall (A : Type) (eqA : A -> A -> Bool),
    (forall a, eqA a a = true) ->
    (forall a b, eqA a b = eqA b a) ->
    (forall a b c, eqA a b = true -> eqA b c = true -> eqA a c = true) ->
    (forall v : Val A, storedEq eqA v v = true) /\
    (forall v w : Val A, storedEq eqA v w = storedEq eqA w v) /\
    (forall u v w : Val A,
      storedEq eqA u v = true -> storedEq eqA v w = true -> storedEq eqA u w = true))

/-- Cross-kind strict total order on `MapKey` (`0x00 Bool < 0x01 Integer <
0x02 Text`) and rejection of `Truth.unknown` as a map key with `unsupported`. -/
def MapKeyTotalOrder : Prop :=
  (forall a : MapKey, Not (MapKey.lt a a)) /\
  (forall a b c : MapKey, MapKey.lt a b -> MapKey.lt b c -> MapKey.lt a c) /\
  (forall a b : MapKey, MapKey.lt a b \/ a = b \/ MapKey.lt b a) /\
  (forall a b : MapKey,
    (MapKey.cmp a b = .lt <-> MapKey.lt a b) /\
    (MapKey.cmp a b = .eq <-> a = b) /\
    (MapKey.cmp a b = .gt <-> MapKey.lt b a)) /\
  (forall (b : Bool) (n : Int) (s : String),
    MapKey.lt (.bool b) (.integer n) /\
    MapKey.lt (.integer n) (.text s) /\
    MapKey.lt (.bool b) (.text s)) /\
  MapKey.lt (.bool Bool.false) (.bool Bool.true) /\
  (forall m n : Int, m < n -> MapKey.lt (.integer m) (.integer n)) /\
  (forall s t : String, stringLt s t -> MapKey.lt (.text s) (.text t)) /\
  MapKey.ofTruth .false = .value (.bool Bool.false) /\
  MapKey.ofTruth .true = .value (.bool Bool.true) /\
  MapKey.ofTruth .unknown = .fault .unsupported

/-! ## Collection construction, operations, and `max_depth` boundary rule -/

/-- Well-formed canonical construction (`COL-R02`) and collection operations
(`COL-R03` through `COL-R06`): unordered record/map construction produces
strictly ordered unique-key collections invariant under entry permutations,
and indexing, slicing, concatenation, field access, and map lookup obey their
exact success and fault contracts. -/
def WellFormedCollectionOperations : Prop :=
  (forall (A : Type) (l : List (Prod String (Val A))) (v : Val A),
    (forall e, List.Mem e l -> WellFormed e.2) ->
    recordOfEntries l = .value v ->
    WellFormed v /\ exists fields, v = .record fields /\ fields.Perm l) /\
  (forall (A : Type) (l l' : List (Prod String (Val A))),
    l.Perm l' -> recordOfEntries l = recordOfEntries l') /\
  (forall (A : Type) (l : List (Prod String (Val A))),
    recordOfEntries l = .fault .invalidBinding <->
      (exists e, List.Mem e l /\ isIdentifier e.1 = false) \/
      Not (l.map Prod.fst).Nodup) /\
  (forall (A : Type) (l : List (Prod MapKey (Val A))) (v : Val A),
    (forall e, List.Mem e l -> WellFormed e.2) ->
    mapOfEntries l = .value v ->
    WellFormed v /\ exists entries, v = .map entries /\ entries.Perm l) /\
  (forall (A : Type) (l l' : List (Prod MapKey (Val A))),
    l.Perm l' -> mapOfEntries l = mapOfEntries l') /\
  (forall (A : Type) (l : List (Prod MapKey (Val A))),
    mapOfEntries l = .fault .invalidBinding <-> Not (l.map Prod.fst).Nodup) /\
  (forall (A : Type) (items : List (Val A)) (i : Nat) (v : Val A),
    index (.list items) i = .value v <-> items[i]? = some v) /\
  (forall (A : Type) (items : List (Val A)) (i : Nat),
    items.length <= i -> index (.list items) i = .fault .unsupported) /\
  (forall (B : Type) (xs : List B) (lo hi : Nat),
    (lo <= hi -> hi <= xs.length ->
      exists ys, sliceList xs lo hi = .value ys /\ ys.length = hi - lo /\
        forall k, k < hi - lo -> ys[k]? = xs[lo + k]?) /\
    sliceList xs 0 xs.length = .value xs /\
    (xs.length < hi -> sliceList xs lo hi = .fault .unsupported) /\
    (hi <= xs.length -> hi < lo -> sliceList xs lo hi = .fault .invalidInterval)) /\
  (forall (A : Type) (a b v : Val A) (n m : Nat),
    concat a b = .value v -> length a = .value n -> length b = .value m ->
    length v = .value (n + m)) /\
  (forall (A : Type) (entries : List (Prod MapKey (Val A))) (k : MapKey),
    contains (.map entries) k = .value true <-> exists v, lookup (.map entries) k = .value v) /\
  (forall (A : Type) (v : Val A), lookupTruth v .unknown = .fault .unsupported)

/-- Boundary enforcement of `max_depth` and runtime exemption: literal parsing
and wire encoding/decoding enforce `depth <= maxDepth` (reporting
`LimitField.depth`), while runtime construction and explicit-stack traversals
are exempt from `maxDepth` and bounded instead by `maxNodes` and
`maxStorageBytes` (including 8,191-deep nested lists under default limits). -/
def MaxDepthBoundaryEnforcement : Prop :=
  enforcesMaxDepth .literalParse = true /\
  enforcesMaxDepth .wireEncode = true /\
  enforcesMaxDepth .wireDecode = true /\
  enforcesMaxDepth .runtimeConstruct = false /\
  enforcesMaxDepth .runtimeTraverse = false /\
  (forall (ctx : DepthContext) (maxDepth d : Nat),
    enforcesMaxDepth ctx = true ->
    (checkDepthFor ctx maxDepth d = .resourceLimit .depth <-> maxDepth < d) /\
    (checkDepthFor ctx maxDepth d = .value () <-> d <= maxDepth)) /\
  (forall (ctx : DepthContext) (maxDepth d : Nat),
    enforcesMaxDepth ctx = false ->
    checkDepthFor ctx maxDepth d = .value ()) /\
  (forall (A : Type) (a : A) (n : Nat),
    (nestList n (.atom a)).depth = n) /\
  (forall (A : Type) (C : Costing A) (a : A) (n : Nat),
    cost C (nestList n (.atom a)) =
      Storage.mk (n + (C.atomCost a).nodes) (8 * n + (C.atomCost a).bytes)) /\
  (forall (A : Type) (C : Costing A) (a : A),
    (C.atomCost a).nodes = 1 -> (C.atomCost a).bytes <= 196616 ->
    checkDepthFor .wireEncode Limits.default.maxDepth (nestList 8191 (.atom a)).depth =
      .resourceLimit .depth /\
    checkDepthFor .runtimeConstruct Limits.default.maxDepth (nestList 8191 (.atom a)).depth =
      .value () /\
    checkStorage Limits.default storageZero (cost C (nestList 8191 (.atom a))) = .value ())

/-! ## `COL-R08` cost formulas and unified nine-field `Limits` admission -/

/-- Exact `COL-R08` logical `(nodes, bytes)` cost formulas -- container
`(1, 8)`, string `(1, 8 + b)`, key extra `(0, b(k))` -- and their algebraic
invariants: positivity, concatenation additivity, nesting monotonicity, and
element-count bound. -/
def StorageCostFormulas : Prop :=
  (forall (A : Type) (C : Costing A),
    cost C (.list []) = Storage.mk 1 8 /\
    cost C (.tuple []) = Storage.mk 1 8 /\
    cost C (.record []) = Storage.mk 1 8 /\
    cost C (.map []) = Storage.mk 1 8) /\
  (forall (A : Type) (C : Costing A) (chars : List Char),
    cost C (.text chars) = Storage.mk 1 (8 + (chars.map Char.utf8Size).sum)) /\
  (forall (A : Type) (C : Costing A) (name : String) (v : Val A)
      (rest : List (Prod String (Val A))),
    cost C (.record ((name, v) :: rest)) =
      storageAdd (storageAdd (keyExtra name.utf8ByteSize) (cost C v)) (cost C (.record rest))) /\
  (forall (A : Type) (C : Costing A) (k : MapKey) (v : Val A)
      (rest : List (Prod MapKey (Val A))),
    cost C (.map ((k, v) :: rest)) =
      storageAdd (storageAdd (keyExtra (C.mapKeyBytes k)) (cost C v)) (cost C (.map rest))) /\
  (forall (A : Type) (C : Costing A) (v : Val A), 1 <= (cost C v).nodes) /\
  (forall (A : Type) (C : Costing A) (xs ys : List (Val A)),
    storageAdd (cost C (.list (xs ++ ys))) containerOverhead =
      storageAdd (cost C (.list xs)) (cost C (.list ys)) /\
    storageAdd (cost C (.tuple (xs ++ ys))) containerOverhead =
      storageAdd (cost C (.tuple xs)) (cost C (.tuple ys))) /\
  (forall (A : Type) (C : Costing A) (xs ys : List Char),
    storageAdd (cost C (.text (xs ++ ys))) containerOverhead =
      storageAdd (cost C (.text xs)) (cost C (.text ys))) /\
  (forall (A : Type) (C : Costing A) (items : List (Val A)) (v : Val A),
    List.Mem v items ->
    storageLe (cost C v) (cost C (.list items)) /\
      (cost C v).nodes < (cost C (.list items)).nodes) /\
  (forall (A : Type) (C : Costing A) (items : List (Val A)),
    items.length <= (costList C items).nodes)

/-- Nine-field `Limits` admission (`COL-R09`) and atomic unified-pool session
assignment (`COL-R10`): `LimitField.nodes` takes priority over
`LimitField.storageBytes` on dual overflow, checked concatenation verifies the
exact predicted result cost after checking operand kinds, and failed session
definitions leave the environment unchanged. -/
def UnifiedLimitsAdmission : Prop :=
  Limits.default.get .work = 100000 /\
  Limits.default.get .inputBytes = 65536 /\
  Limits.default.get .outputBytes = 65536 /\
  Limits.default.get .depth = 128 /\
  Limits.default.get .nodes = 8192 /\
  Limits.default.get .storageBytes = 262144 /\
  Limits.default.get .integerBits = 4096 /\
  Limits.default.get .exponent = 4096 /\
  Limits.default.get .frames = 32 /\
  (forall (lim : Limits) (retained candidate : Storage),
    (checkStorage lim retained candidate = .resourceLimit .nodes <->
      lim.maxNodes < retained.nodes + candidate.nodes) /\
    (checkStorage lim retained candidate = .resourceLimit .storageBytes <->
      retained.nodes + candidate.nodes <= lim.maxNodes /\
      lim.maxStorageBytes < retained.bytes + candidate.bytes) /\
    (checkStorage lim retained candidate = .value () <->
      retained.nodes + candidate.nodes <= lim.maxNodes /\
      retained.bytes + candidate.bytes <= lim.maxStorageBytes)) /\
  (forall (a b : Storage),
    (checkedAddStorage a b = .resourceLimit .nodes <-> u64Max < a.nodes + b.nodes) /\
    (checkedAddStorage a b = .resourceLimit .storageBytes <->
      a.nodes + b.nodes <= u64Max /\ u64Max < a.bytes + b.bytes) /\
    (checkedAddStorage a b = .value (storageAdd a b) <->
      a.nodes + b.nodes <= u64Max /\ a.bytes + b.bytes <= u64Max)) /\
  (forall (A : Type) (C : Costing A) (lim : Limits) (retained : Storage) (a b v : Val A),
    concatChecked C lim retained a b = .value v <->
      concat a b = .value v /\ checkStorage lim retained (cost C v) = .value ()) /\
  (forall (A : Type) (C : Costing A) (lim : Limits) (frames : Storage)
      (e e' : Env A) (name : String) (v : Val A),
    e.assignChecked C lim frames name v = .value e' ->
    e'.lookup name = some v /\
    (forall m, Not (m = name) -> e'.lookup m = e.lookup m) /\
    e'.version = e.version + 1 /\
    checkStorage lim frames (e'.storage C) = .value () /\
    ((e.bindings.map Prod.fst).Nodup -> (e'.bindings.map Prod.fst).Nodup)) /\
  (forall (A : Type) (C : Costing A) (lim : Limits) (frames : Storage)
      (e : Env A) (name : String) (v : Val A),
    (forall e', Not (e.assignChecked C lim frames name v = .value e')) ->
    (e.defineAtomic C lim frames name v).2 = e)

/-! ## Collection tree and text refinement specifications (10 functions) -/

/-- Specification of the five text-scan and range-bound functions
(`starts_character`, `char_count`, `char_offset`, `smaller`, `slice_bounds`). -/
def TextScanAndSliceBounds : Prop :=
  (forall b : UInt8, startsCharacter b = true <-> b.toNat < 0x80 \/ 0xC0 <= b.toNat) /\
  (forall (bytes : List UInt8) (ctx : WorkCtx),
    (ctx.used + bytes.length <= ctx.limit ->
      charCount workChargeModel bytes ctx =
        .ok ((bytes.filter startsCharacter).length, { ctx with used := ctx.used + bytes.length })) /\
    (ctx.used <= ctx.limit -> ctx.limit < ctx.used + bytes.length ->
      charCount workChargeModel bytes ctx = .error .work)) /\
  (forall (bytes : List UInt8) (pos : Nat),
    nthStartOffset bytes pos <= bytes.length /\
    (pos < (bytes.filter startsCharacter).length ->
      let idx := nthStartOffset bytes pos
      idx < bytes.length /\
      (exists b, bytes[idx]? = some b /\ startsCharacter b = true) /\
      ((bytes.take idx).filter startsCharacter).length = pos) /\
    ((bytes.filter startsCharacter).length <= pos ->
      nthStartOffset bytes pos = bytes.length)) /\
  (forall (bytes : List UInt8) (pos : Nat) (ctx : WorkCtx),
    (ctx.used + offsetCharges bytes pos <= ctx.limit ->
      charOffset workChargeModel bytes pos ctx =
        .ok (nthStartOffset bytes pos, { ctx with used := ctx.used + offsetCharges bytes pos })) /\
    (ctx.used <= ctx.limit -> ctx.limit < ctx.used + offsetCharges bytes pos ->
      charOffset workChargeModel bytes pos ctx = .error .work)) /\
  (forall a b : Nat, smaller a b = min a b) /\
  (forall len lo hi : Nat,
    (sliceBounds len lo hi = .endBeyond <-> len < hi) /\
    (sliceBounds len lo hi = .startAfterEnd <-> hi <= len /\ hi < lo) /\
    (sliceBounds len lo hi = .within <-> lo <= hi /\ hi <= len)) /\
  (forall (B : Type) (xs : List B) (lo hi : Nat),
    (sliceBounds xs.length lo hi = .endBeyond -> sliceList xs lo hi = .fault .unsupported) /\
    (sliceBounds xs.length lo hi = .startAfterEnd -> sliceList xs lo hi = .fault .invalidInterval) /\
    (sliceBounds xs.length lo hi = .within -> exists ys, sliceList xs lo hi = .value ys))

/-- Specification of the five tree-traversal and key-comparison functions
(`compare_keys`, `finish`, `copy_items`, `equal_items`, `equal_walk`),
excluding arrays, columns, data tables, and `copy_extents`. -/
def TreeTraversalAndKeyCompare : Prop :=
  (forall (K : Type) (keyLen : K -> Nat) (keyCmp : K -> K -> Ordering)
      (a b : K) (ctx : WorkCtx),
    let w := smaller (keyLen a) (keyLen b) + 1
    (ctx.used + w <= ctx.limit ->
      compareKeys workChargeModel keyLen keyCmp a b ctx =
        .ok (keyCmp a b, { ctx with used := ctx.used + w })) /\
    (ctx.limit < ctx.used + w ->
      compareKeys workChargeModel keyLen keyCmp a b ctx = .error .work)) /\
  (forall (Ctx Err K : Type) (M : ChargeModel Ctx Err) (keyLen : K -> Nat)
      (keyCmp : K -> K -> Ordering) (a b : K) (ctx : Ctx) (e : Err),
    M.charge (smaller (keyLen a) (keyLen b) + 1) ctx = .error e ->
    compareKeys M keyLen keyCmp a b ctx = .error e) /\
  (forall (A : Type) (cs : List (Tree A)) (rks : List String) (mks : List MapKey),
    finish .list cs = .list cs /\
    finish .tuple cs = .tuple cs /\
    finish (.record rks) cs = .record rks cs /\
    finish (.map mks) cs = .map mks cs) /\
  (forall (A : Type) (items : List (Tree A)) (ctx : WorkCtx),
    (ctx.used + copyItemsWork items <= ctx.limit ->
      copyItems workChargeModel id items ctx =
        .ok (items, { ctx with used := ctx.used + copyItemsWork items })) /\
    (ctx.used <= ctx.limit -> ctx.limit < ctx.used + copyItemsWork items ->
      copyItems workChargeModel id items ctx = .error .work)) /\
  (forall (A Ctx Err : Type) (M : ChargeModel Ctx Err) (dup : A -> A)
      (items : List (Tree A)) (ctx : Ctx) (e : Err),
    M.charge 1 ctx = .error e ->
    copyItems M dup items ctx = .error e) /\
  (forall (A Ctx Err : Type) (M : ChargeModel Ctx Err)
      (same : A -> A -> Ctx -> Except Err (Prod Truth Ctx))
      (mapKeyLen : MapKey -> Nat) (left right : List (Tree A)) (ctx : Ctx),
    Not (left.length = right.length) ->
    equalItems M same mapKeyLen left right ctx = .ok (.false, ctx)) /\
  (forall (A Ctx Err : Type) (M : ChargeModel Ctx Err)
      (same : A -> A -> Ctx -> Except Err (Prod Truth Ctx))
      (mapKeyLen : MapKey -> Nat) (left right : List (Tree A)) (acc : Truth)
      (ctx : Ctx) (e : Err),
    left.length = right.length ->
    M.charge 1 ctx = .error e ->
    equalWalk M same mapKeyLen left right acc ctx = .error e) /\
  (forall (A : Type) (eq : A -> A -> Truth) (mapKeyLen : MapKey -> Nat)
      (left right : List (Tree A)),
    TreeListValid left -> TreeListValid right ->
    equalItems infallibleChargeModel (pureAtomSame eq) mapKeyLen left right () =
      .ok (equalList eq (treeListToVals left) (treeListToVals right), ()))

end Kalyx.Statements.Value

end
