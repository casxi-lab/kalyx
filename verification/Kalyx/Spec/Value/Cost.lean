module

public import Kalyx.Spec.Value.Collections

/-!
# Value model: storage cost formulas, nine-field Limits, and admission

This module specifies the exact logical `(nodes, bytes)` cost formulas
(`COL-R08`), cached `O(1)` storage envelope, nine-field `Limits` record,
pre-allocation admission checks (`COL-R09`), and atomic session assignment
over the unified `max_nodes` / `max_storage_bytes` pool (`COL-R10`), matching
`docs/components/value/contract.md`.

* Container overhead: `(1, 8)` for `list`, `tuple`, `record`, and `map`.
* String cost: `(1, 8 + b)` where `b` is the UTF-8 byte length of the text.
* Key extra: `(0, b(k))` per entry -- `name.utf8ByteSize` for record keys and
  `C.mapKeyBytes k` (with `C.mapKeyBytes (.text s) = s.utf8ByteSize`) for map
  keys.
* Dual-component overflow and admission priority: `LimitField.nodes` is
  reported before `LimitField.storageBytes` when both components exceed their
  limits or overflow `u64::MAX`.
* Unified session pool: session bindings, open frames, reserved temporaries,
  and candidate values share `max_nodes` and `max_storage_bytes` directly with
  no tenth limit field and no hidden proportional sub-caps.
-/

@[expose] public section

namespace Kalyx.Spec.Value

open Kalyx.Spec.Fields (LimitField Storage)

/-! ## Nine-field `Limits` record -/

/-- The nine-field request limits record (`src/context/limits.rs`,
`docs/components/value/contract.md#nine-field-limits-mapping-and-unified-session-pool`).
No tenth field is added. -/
structure Limits where
  maxWork : Nat
  maxInputBytes : Nat
  maxOutputBytes : Nat
  maxDepth : Nat
  maxNodes : Nat
  maxStorageBytes : Nat
  maxIntegerBits : Nat
  maxExponent : Nat
  maxFrames : Nat
  deriving DecidableEq, Repr

/-- Default request limits (`Limits::new` in `src/context/limits.rs`). -/
def Limits.default : Limits where
  maxWork := 100000
  maxInputBytes := 65536
  maxOutputBytes := 65536
  maxDepth := 128
  maxNodes := 8192
  maxStorageBytes := 262144
  maxIntegerBits := 4096
  maxExponent := 4096
  maxFrames := 32

/-- Read the field of `Limits` corresponding to a `LimitField`. -/
def Limits.get (lim : Limits) : LimitField -> Nat
  | .work => lim.maxWork
  | .inputBytes => lim.maxInputBytes
  | .outputBytes => lim.maxOutputBytes
  | .depth => lim.maxDepth
  | .nodes => lim.maxNodes
  | .storageBytes => lim.maxStorageBytes
  | .integerBits => lim.maxIntegerBits
  | .exponent => lim.maxExponent
  | .frames => lim.maxFrames

/-! ## Storage algebra and `COL-R08` cost formulas -/

/-- Zero storage cost `(0, 0)`. -/
def storageZero : Storage := Storage.mk 0 0

/-- Componentwise addition of storage costs. -/
def storageAdd (a b : Storage) : Storage :=
  Storage.mk (a.nodes + b.nodes) (a.bytes + b.bytes)

/-- Componentwise partial order on storage costs. -/
def storageLe (a b : Storage) : Prop :=
  a.nodes <= b.nodes /\ a.bytes <= b.bytes

/-- Exact `COL-R08` container overhead: `(1, 8)` (one node and eight bytes). -/
def containerOverhead : Storage := Storage.mk 1 8

/-- Exact `COL-R08` string storage cost: `(1, 8 + b)` where `b` is the UTF-8
byte length of the characters. -/
def stringCost (chars : List Char) : Storage :=
  Storage.mk 1 (8 + (chars.map Char.utf8Size).sum)

/-- Exact `COL-R08` per-key storage overhead: `(0, b(k))`. -/
def keyExtra (keyBytes : Nat) : Storage := Storage.mk 0 keyBytes

/-- Atom and map-key costing parameters supplied by the scalar/value layer:
every atom costs at least one node, and a text `MapKey` adds exactly its UTF-8
byte length. -/
structure Costing (A : Type) where
  atomCost : A -> Storage
  nodes_pos : forall a, 1 <= (atomCost a).nodes
  mapKeyBytes : MapKey -> Nat
  text_key_bytes : forall s, mapKeyBytes (.text s) = s.utf8ByteSize

variable {A : Type}

mutual
/-- Exact logical `(nodes, bytes)` storage cost of a value (`COL-R08`). -/
def cost (C : Costing A) : Val A -> Storage
  | .atom a => C.atomCost a
  | .text chars => stringCost chars
  | .list items => storageAdd containerOverhead (costList C items)
  | .tuple items => storageAdd containerOverhead (costList C items)
  | .record fields => storageAdd containerOverhead (costRecord C fields)
  | .map entries => storageAdd containerOverhead (costMap C entries)

/-- Sum of costs of a list of child values. -/
def costList (C : Costing A) : List (Val A) -> Storage
  | [] => storageZero
  | v :: rest => storageAdd (cost C v) (costList C rest)

/-- Sum of costs of record entries, adding `(0, name.utf8ByteSize)` per key. -/
def costRecord (C : Costing A) : List (Prod String (Val A)) -> Storage
  | [] => storageZero
  | (name, v) :: rest =>
    storageAdd (storageAdd (keyExtra name.utf8ByteSize) (cost C v)) (costRecord C rest)

/-- Sum of costs of map entries, adding `(0, C.mapKeyBytes k)` per key. -/
def costMap (C : Costing A) : List (Prod MapKey (Val A)) -> Storage
  | [] => storageZero
  | (k, v) :: rest =>
    storageAdd (storageAdd (keyExtra (C.mapKeyBytes k)) (cost C v)) (costMap C rest)
end

/-- Core `Value` envelope storing `(KindId, cached Storage, payload)` so
`StorageCost::storage` runs in `O(1)` time without traversing children. -/
structure CachedValue (A : Type) where
  kind : ValueKind
  cached : Storage
  payload : Val A

/-- The `O(1)` cached storage invariant: the stored `cached` field equals the
exact recursive `COL-R08` cost of `payload`. -/
def CachedValue.Consistent (C : Costing A) (cv : CachedValue A) : Prop :=
  cv.cached = cost C cv.payload

/-! ## Checked storage addition, unified pool admission, and atomic assignment -/

/-- Maximum unsigned 64-bit counter (`u64::MAX`). -/
def u64Max : Nat := 2 ^ 64 - 1

/-- Checked two-component `(nodes, bytes)` addition against `u64::MAX`:
reports `LimitField.nodes` if the node sum overflows, otherwise
`LimitField.storageBytes` if the byte sum overflows. -/
def checkedAddStorage (a b : Storage) : ValueOutcome Storage :=
  let sum := storageAdd a b
  if u64Max < sum.nodes then .resourceLimit .nodes
  else if u64Max < sum.bytes then .resourceLimit .storageBytes
  else .value sum

/-- Unified storage pool admission check (`COL-R09`): checks `retained +
candidate` against `lim.maxNodes` and `lim.maxStorageBytes`, prioritizing
`LimitField.nodes` when both components exceed their limits. -/
def checkStorage (lim : Limits) (retained candidate : Storage) : ValueOutcome Unit :=
  let total := storageAdd retained candidate
  if lim.maxNodes < total.nodes then .resourceLimit .nodes
  else if lim.maxStorageBytes < total.bytes then .resourceLimit .storageBytes
  else .value ()

/-- Pre-allocation production (`COL-R09`): checks predicted storage against the
unified pool before building the value. -/
def produceChecked (lim : Limits) (retained predicted : Storage)
    (build : Unit -> Val A) : ValueOutcome (Val A) :=
  (checkStorage lim retained predicted).bind fun _ => .value (build ())

/-- Checked same-kind concatenation (`COL-R05`, `COL-R09`): checks operand
kinds first, then checks exact predicted result cost against the unified pool
before constructing the concatenated value. -/
def concatChecked (C : Costing A) (lim : Limits) (retained : Storage) :
    Val A -> Val A -> ValueOutcome (Val A)
  | .text xs, .text ys =>
    let predicted : Storage :=
      Storage.mk 1 (8 + (xs.map Char.utf8Size).sum + (ys.map Char.utf8Size).sum)
    produceChecked lim retained predicted fun _ => .text (xs ++ ys)
  | .list xs, .list ys =>
    let predicted := storageAdd containerOverhead (storageAdd (costList C xs) (costList C ys))
    produceChecked lim retained predicted fun _ => .list (xs ++ ys)
  | .tuple xs, .tuple ys =>
    let predicted := storageAdd containerOverhead (storageAdd (costList C xs) (costList C ys))
    produceChecked lim retained predicted fun _ => .tuple (xs ++ ys)
  | _, _ => .fault .unsupported

/-- A session environment: named bindings and a monotonic `u64` version
counter (`COL-R10`). -/
structure Env (A : Type) where
  bindings : List (Prod String (Val A))
  version : Nat

/-- Empty session environment at version 0. -/
def Env.empty : Env A := Env.mk [] 0

/-- Look up a binding name in the environment. -/
def Env.lookup (e : Env A) (name : String) : Option (Val A) :=
  findRecord name e.bindings

/-- Bindings of `e` with `name` removed (for replacement credit). -/
def Env.without (e : Env A) (name : String) : List (Prod String (Val A)) :=
  e.bindings.filter fun b => b.1 != name

/-- Aggregate storage cost of all bindings in `e`, counting each binding's
name UTF-8 bytes plus its value cost (at least 1 node + name bytes per
binding). -/
def Env.storage (C : Costing A) (e : Env A) : Storage :=
  costRecord C e.bindings

/-- Predicted aggregate storage after binding `name` to `v` with replacement
credit for any existing binding of `name`. -/
def Env.predictStorage (C : Costing A) (e : Env A) (name : String) (v : Val A) : Storage :=
  storageAdd (storageAdd (keyExtra name.utf8ByteSize) (cost C v)) (costRecord C (e.without name))

/-- Session assignment (`COL-R10`) using the unified `max_nodes` and
`max_storage_bytes` pool (shared directly with `activeFrames` without a
separate binding-count field or hidden proportional sub-caps). The checks of
the name and then those of the commit, in this order:
1. name UTF-8 byte length against `maxInputBytes`,
2. identifier syntax (`invalidBinding`),
3. the reserved names `pi`, `i`, and `undefined` (`unsupported`),
4. version counter bound `version < u64Max` (`internal`: no field of `Limits`
   governs the version),
5. unified pool check `activeFrames + predictStorage` against `maxNodes`, then
   `maxStorageBytes`.

The order covers these checks only. Evaluating `v`, which a request does before
the commit, is not modelled here; a limit reached there is reported before
checks 4 and 5. -/
def Env.assignChecked (C : Costing A) (lim : Limits) (activeFrames : Storage)
    (e : Env A) (name : String) (v : Val A) : ValueOutcome (Env A) :=
  if lim.maxInputBytes < name.utf8ByteSize then
    .resourceLimit .inputBytes
  else if !isIdentifier name then
    .fault .invalidBinding
  else if ["pi", "i", "undefined"].contains name then
    .fault .unsupported
  else if u64Max <= e.version then
    .fault .internal
  else
    (checkStorage lim activeFrames (e.predictStorage C name v)).bind fun _ =>
      .value (Env.mk ((name, v) :: e.without name) (e.version + 1))

/-- Atomic session definition (`COL-R10`): succeeds with the updated
environment or returns the error with the original environment unchanged. -/
def Env.defineAtomic (C : Costing A) (lim : Limits) (activeFrames : Storage)
    (e : Env A) (name : String) (v : Val A) : Prod (ValueOutcome Unit) (Env A) :=
  match e.assignChecked C lim activeFrames name v with
  | .value e' => (.value (), e')
  | .fault err => (.fault err, e)
  | .resourceLimit f => (.resourceLimit f, e)
  | .cancelled => (.cancelled, e)
  | .deadlineExceeded => (.deadlineExceeded, e)

end Kalyx.Spec.Value

end
