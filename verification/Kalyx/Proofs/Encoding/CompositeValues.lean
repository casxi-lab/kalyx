module

public import Kalyx.Spec.Encoding.CollectionCodec
public import Kalyx.Proofs.Encoding.Values
public import Kalyx.Proofs.Encoding.RoundTrip
import Kalyx.Proofs.Encoding.Primitives
import Kalyx.Proofs.Encoding.SyntaxTrees
import Kalyx.Proofs.Value.Collections
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: collection values and iterators, shared proof layer

What every proof about `DataValue` uses:
* `stageMap` and what of a tree of stages does not change under it, and with it an
  equation for each kind of value for `canonicalize`, `encodeBody`, `fields`, `cost` and
  `depth`. An iterator has three: for a leaf, for a `zip` and for an `apply`. The values
  inside an iterator are its `stageValues`, where a source counts as the list that it is and
  an applied function as the value that it is;
* `dataValue_induct`: a property passes from the values inside a value to the value;
* `Cond`: conditions on the keys, the stages, the syntax and the fields at every depth, with one
  equation for each kind. `Canonical`, `WellFormed` and `Spelled` are of this form, and so
  are `Plain`, `Good` and `Checks`: which values have an encoding of their own as they
  stand, which of them the decoder accepts, and which pass every limit but the budget
  and the depth;
* `Reads` and `ReadsPart`: the three ways in which reading an encoding ends, with
  combinators for the readers of `Kalyx.Spec.Encoding.CollectionCodec`.
-/

namespace Kalyx.Proofs.Encoding.CompositeValues

open Kalyx.Spec.Fields (Storage)
open Kalyx.Spec.Value
  (Limits MapKey containerOverhead keyExtra storageAdd storageZero stringLeDec)
open Kalyx.Spec.Encoding
open Kalyx.Proofs.Encoding.Primitives
open Kalyx.Proofs.Encoding.Values
open Kalyx.Proofs.Encoding.RoundTrip
open Kalyx.Proofs.Encoding.SyntaxTrees
open Kalyx.Proofs.Value.Collections (stringLt_irrefl mapKey_lt_irrefl)

/-! ## A function on the values inside a tree of stages -/

section Stages

variable {V W : Type}

/-- Apply a function to the values inside a tree of stages. -/
@[expose] public def stageMap (f : V -> W) : Stage V -> Stage W
  | .leaf s => .leaf (s.map f)
  | .zip left right pending => .zip (stageMap f left) (stageMap f right) (pending.map f)
  | .apply kind source g => .apply kind (stageMap f source) (g.map f)

private theorem axes_map (f : V -> W) (kind : EnumKind) (sources : List (List V)) (k : Nat) :
    (kind.axes (sources.map fun s => s.map f) k).map List.length =
      (kind.axes sources k).map List.length := by
  cases kind <;> cases sources <;> simp [EnumKind.axes]

private theorem maxChosen_map (f : V -> W) (kind : EnumKind) (sources : List (List V)) :
    kind.maxChosen (sources.map fun s => s.map f) = kind.maxChosen sources := by
  cases kind <;> cases sources <;> simp [EnumKind.maxChosen]

public theorem onward_map (f : V -> W) (kind : EnumKind) (sources : List (List V)) (k : Nat)
    (ps : List Nat) :
    kind.onward (sources.map fun s => s.map f) k ps = kind.onward sources k ps := by
  simp only [EnumKind.onward, axes_map]

public theorem leafMap_legal (f : V -> W) (s : LeafStage V) : (s.map f).legal = s.legal := by
  cases s <;>
    simp [LeafStage.map, LeafStage.legal, axes_map, maxChosen_map, onward_map]

public theorem leafMap_spelled (f : V -> W) (s : LeafStage V) : (s.map f).spelled = s.spelled := by
  cases s with
  | enumeration kind sources k ps done =>
    have h := congrArg List.length (axes_map f kind sources k)
    simp only [List.length_map] at h
    simp [LeafStage.map, LeafStage.spelled, h]
  | _ => rfl

private theorem leafMap_forecast (f : V -> W) (s : LeafStage V) :
    (s.map f).forecast = s.forecast := by
  cases s <;> simp [LeafStage.map, LeafStage.forecast, onward_map]

public theorem leafMap_held (f : V -> W) (g : List V -> V) (g' : List W -> W)
    (h : forall xs, f (g xs) = g' (xs.map f)) (s : LeafStage V) :
    (s.map f).held g' = (s.held g).map f := by
  cases s <;> simp [LeafStage.map, LeafStage.held, h]

private theorem stageMap_held (f : V -> W) (g : List V -> V) (g' : List W -> W)
    (h : forall xs, f (g xs) = g' (xs.map f)) (k : Func V -> V) (k' : Func W -> W)
    (hk : forall q, f (k q) = k' (q.map f)) (s : Stage V) :
    (stageMap f s).held g' k' = (s.held g k).map f := by
  cases s with
  | leaf s => exact leafMap_held f g g' h s
  | zip _ _ p => cases p <;> rfl
  | apply _ _ q => exact congrArg (. :: []) (hk q).symm

public theorem stageMap_numbers (f : V -> W) (s : Stage V) :
    (stageMap f s).numbers = s.numbers := by
  cases s with
  | leaf s => cases s <;> rfl
  | _ => rfl

private theorem stageMap_subtrees (f : V -> W) (s : Stage V) :
    (stageMap f s).subtrees = s.subtrees.map (stageMap f) := by
  induction s with
  | leaf => rfl
  | zip _ _ _ ihl ihr => simp [stageMap, Stage.subtrees, ihl, ihr]
  | apply _ _ _ ih => simp [stageMap, Stage.subtrees, ih]

private theorem stageMap_size (f : V -> W) (s : Stage V) : (stageMap f s).size = s.size := by
  simp [Stage.size, stageMap_subtrees]

private theorem stageMap_rows (f : V -> W) (s : Stage V) (base : Nat) :
    (stageMap f s).rows base = (s.rows base).map (StageRow.map f) := by
  induction s generalizing base with
  | leaf => rfl
  | zip _ _ _ ihl ihr => simp [stageMap, Stage.rows, ihl, ihr, stageMap_size, StageRow.map]
  | apply _ _ _ ih => simp [stageMap, Stage.rows, ih, stageMap_size, StageRow.map]

private theorem stageMap_forecast (f : V -> W) (s : Stage V) :
    (stageMap f s).forecast = s.forecast := by
  induction s with
  | leaf s => exact leafMap_forecast f s
  | zip _ _ p ihl ihr => cases p <;> simp [stageMap, Stage.forecast, ihl, ihr]
  | apply kind _ _ ih => cases kind <;> simp [stageMap, Stage.forecast, ih]

private theorem stageMap_own (f : V -> W) (s : Stage V) : (stageMap f s).own = s.own := by
  cases s with
  | leaf s =>
    have hn := stageMap_numbers f (.leaf s)
    have hs : (s.map f).slots = s.slots := by cases s <;> simp [LeafStage.map, LeafStage.slots]
    simp only [stageMap, Stage.numbers] at hn
    simp only [stageMap, Stage.own, leafMap_forecast, hn, hs]
  | zip l r p => exact congrArg (stageCost . 0 []) (stageMap_forecast f (.zip l r p))
  | apply kind s g => exact congrArg (stageCost . 0 []) (stageMap_forecast f (.apply kind s g))

/-- The number of positions and that each is below the length of its axis. -/
public theorem admits_bounds (kind : EnumKind) {lengths before ps : List Nat}
    (h : kind.admits lengths before ps = true) :
    ps.length = lengths.length /\ List.Forall₂ (fun p n => p < n) ps lengths := by
  induction lengths generalizing before ps with
  | nil => cases ps with
    | nil => exact ⟨rfl, .nil⟩
    | cons => cases h
  | cons n lengths ih => cases ps with
    | nil => cases h
    | cons p ps =>
      simp only [EnumKind.admits, Bool.and_eq_true, decide_eq_true_eq] at h
      have h' := ih h.2
      exact ⟨congrArg Nat.succ h'.1, .cons h.1.1 h'.2⟩

/-- A legal state has a spelling of its own. -/
private theorem spelled_of_legal {s : LeafStage V} (h : s.legal = true) : s.spelled = true := by
  cases s with
  | enumeration kind sources k ps done =>
    simp only [LeafStage.legal, Bool.and_eq_true] at h
    simpa [LeafStage.spelled] using (admits_bounds kind h.1.2).1
  | _ => rfl

end Stages

/-- All values that the stages of a tree hold, each source as the list that it is and each
applied function as a value. -/
@[expose] public def stageValues (root : Stage DataValue) : List DataValue :=
  root.subtrees.flatMap fun s => s.held .list .function

public theorem stageValues_leaf (s : LeafStage DataValue) :
    stageValues (.leaf s) = s.held .list := by
  simp [stageValues, Stage.subtrees, Stage.held]

public theorem stageValues_zip (l r : Stage DataValue) (p : Option DataValue) :
    stageValues (.zip l r p) = stageValues l ++ stageValues r ++ p.toList := by
  simp [stageValues, Stage.subtrees, Stage.held]

public theorem stageValues_apply (kind : ApplyKind) (s : Stage DataValue) (f : Func DataValue) :
    stageValues (.apply kind s f) = stageValues s ++ [.function f] := by
  simp [stageValues, Stage.subtrees, Stage.held]

/-- A function that keeps lists and the values of a leaf keeps the leaf. -/
public theorem leafMap_eq_self {f : DataValue -> DataValue}
    (hf : forall xs, f (.list xs) = .list (xs.map f)) (s : LeafStage DataValue)
    (h : forall v, v ∈ s.held .list -> f v = v) : s.map f = s := by
  have src (xs : List DataValue) (hx : f (.list xs) = .list xs) : xs.map f = xs := by
    rw [hf] at hx; exact DataValue.list.inj hx
  cases s with
  | cursor items _ => simp [LeafStage.map, src items (h _ (by simp [LeafStage.held]))]
  | enumeration kind sources =>
    have hs : (sources.map fun s => s.map f) = sources :=
      (List.map_congr_left fun s hs => src s (h _ (List.mem_map_of_mem hs))).trans (List.map_id _)
    simp [LeafStage.map, hs]
  | repeats v => simp [LeafStage.map, h v (by simp [LeafStage.held])]
  | _ => rfl

/-! ## Functions given by a `Measure` -/

section Fold

variable {R : Type} (m : Measure R)

private theorem foldList_eq (vs : List DataValue) : foldList m vs = vs.map (DataValue.fold m) := by
  induction vs with | nil => simp [foldList] | cons _ _ ih => simp [foldList, ih]

private theorem foldFields_eq (es : List (Prod Ident DataValue)) :
    foldFields m es = es.map fun e => (e.1, e.2.fold m) := by
  induction es with | nil => simp [foldFields] | cons _ _ ih => simp [foldFields, ih]

private theorem foldEntries_eq (es : List (Prod MapKey DataValue)) :
    foldEntries m es = es.map fun e => (e.1, e.2.fold m) := by
  induction es with | nil => simp [foldEntries] | cons _ _ ih => simp [foldEntries, ih]

private theorem foldSources_eq (ss : List (List DataValue)) :
    foldSources m ss = ss.map fun s => s.map (DataValue.fold m) := by
  induction ss with
  | nil => simp [foldSources]
  | cons _ _ ih => simp [foldSources, ih, foldList_eq]

private theorem foldFunc_eq (f : Func DataValue) : foldFunc m f = f.map (DataValue.fold m) := by
  cases f; simp [foldFunc, Func.map, foldFields_eq]

private theorem foldStage_eq (s : Stage DataValue) :
    foldStage m s = stageMap (DataValue.fold m) s := by
  induction s with
  | leaf s =>
    cases s <;> simp [foldStage, foldLeaf, stageMap, LeafStage.map, foldList_eq, foldSources_eq]
  | zip _ _ p ihl ihr => cases p <;> simp [foldStage, foldPending, stageMap, ihl, ihr]
  | apply _ _ _ ih => simp [foldStage, stageMap, ih, foldFunc_eq]

public theorem fold_list (vs : List DataValue) :
    (DataValue.list vs).fold m = m.list (vs.map (DataValue.fold m)) := by
  simp only [DataValue.fold, foldList_eq]

public theorem fold_tuple (vs : List DataValue) :
    (DataValue.tuple vs).fold m = m.tuple (vs.map (DataValue.fold m)) := by
  simp only [DataValue.fold, foldList_eq]

public theorem fold_record (es : List (Prod Ident DataValue)) :
    (DataValue.record es).fold m = m.record (es.map fun e => (e.1, e.2.fold m)) := by
  simp only [DataValue.fold, foldFields_eq]

public theorem fold_map (es : List (Prod MapKey DataValue)) :
    (DataValue.map es).fold m = m.map (es.map fun e => (e.1, e.2.fold m)) := by
  simp only [DataValue.fold, foldEntries_eq]

public theorem fold_iterator (root : Stage DataValue) :
    (DataValue.iterator root).fold m = m.iterator (stageMap (DataValue.fold m) root) := by
  simp only [DataValue.fold, foldStage_eq]

public theorem fold_function (f : Func DataValue) :
    (DataValue.function f).fold m = m.function (f.map (DataValue.fold m)) := by
  simp only [DataValue.fold, foldFunc_eq]

public theorem fold_program (t : SyntaxTree) : (DataValue.program t).fold m = m.program t := by
  simp only [DataValue.fold]

public theorem fold_stream (g : StreamState) : (DataValue.stream g).fold m = m.stream g := by
  simp only [DataValue.fold]

end Fold

/-! ## The equations of `canonicalize` and `encodeBody` -/

public theorem canonicalize_atom (a : Part1Value) :
    (DataValue.atom a).canonicalize = .atom a.canonicalize := by
  simp only [DataValue.canonicalize, DataValue.fold]

public theorem canonicalize_text (chars : List Char) :
    (DataValue.text chars).canonicalize = .text chars := by
  simp only [DataValue.canonicalize, DataValue.fold]

public theorem canonicalize_list (vs : List DataValue) :
    (DataValue.list vs).canonicalize = .list (vs.map DataValue.canonicalize) :=
  fold_list _ vs

public theorem canonicalize_tuple (vs : List DataValue) :
    (DataValue.tuple vs).canonicalize = .tuple (vs.map DataValue.canonicalize) :=
  fold_tuple _ vs

public theorem canonicalize_record (es : List (Prod Ident DataValue)) :
    (DataValue.record es).canonicalize = .record (sortKeyed (fun x y => stringLeDec x.name y.name)
      (es.map fun e => (e.1, e.2.canonicalize))) :=
  fold_record _ es

public theorem canonicalize_map (es : List (Prod MapKey DataValue)) :
    (DataValue.map es).canonicalize =
      .map (sortKeyed MapKey.leDec (es.map fun e => (e.1, e.2.canonicalize))) :=
  fold_map _ es

public theorem canonicalize_iterator (root : Stage DataValue) :
    (DataValue.iterator root).canonicalize =
      .iterator (stageMap DataValue.canonicalize root).sorted :=
  fold_iterator _ root

public theorem canonicalize_function (f : Func DataValue) :
    (DataValue.function f).canonicalize = .function (f.map DataValue.canonicalize).sorted :=
  fold_function _ f

public theorem canonicalize_program (t : SyntaxTree) :
    (DataValue.program t).canonicalize = .program t :=
  fold_program _ t

public theorem canonicalize_stream (g : StreamState) :
    (DataValue.stream g).canonicalize = .stream g :=
  fold_stream _ g

public theorem encodeBody_atom (a : Part1Value) :
    (DataValue.atom a).encodeBody = encodeBody a := by
  simp only [DataValue.encodeBody, DataValue.fold]

public theorem encodeBody_text (chars : List Char) :
    (DataValue.text chars).encodeBody = 0x44 :: encodeText chars := by
  simp only [DataValue.encodeBody, DataValue.fold]

public theorem encodeBody_list (vs : List DataValue) :
    (DataValue.list vs).encodeBody = encodeParts 0x45 (vs.map DataValue.encodeBody) :=
  fold_list _ vs

public theorem encodeBody_tuple (vs : List DataValue) :
    (DataValue.tuple vs).encodeBody = encodeParts 0x46 (vs.map DataValue.encodeBody) :=
  fold_tuple _ vs

public theorem encodeBody_record (es : List (Prod Ident DataValue)) :
    (DataValue.record es).encodeBody =
      encodeParts 0x47 (es.map fun e => encodeIdent e.1 ++ e.2.encodeBody) :=
  (fold_record _ es).trans (congrArg (encodeParts 0x47) List.map_map)

public theorem encodeBody_map (es : List (Prod MapKey DataValue)) :
    (DataValue.map es).encodeBody =
      encodeParts 0x48 (es.map fun e => encodeMapKey e.1 ++ e.2.encodeBody) :=
  (fold_map _ es).trans (congrArg (encodeParts 0x48) List.map_map)

/-- The definition of a function, written as the node of a local function. -/
public theorem encode_code (f : Func DataValue) :
    f.code.encode = 0x1D :: (f.head.encode ++ f.body.encode) := by
  simp [Func.code, encode_node, Shape.code, Shape.encode]

/-- Wire encoding of a function over values, without its tag. -/
@[expose] public def functionBytes (f : Func DataValue) : List Byte :=
  encodeFunction (f.map DataValue.encodeBody)

public theorem functionBytes_eq (f : Func DataValue) : functionBytes f =
    f.head.encode ++ f.body.encode ++ encodeNat f.captures.length ++
      f.captures.flatMap fun e => encodeIdent e.1 ++ e.2.encodeBody := by
  simp only [functionBytes, encodeFunction, Func.map, List.length_map, List.flatMap_map]

public theorem encodeBody_function (f : Func DataValue) :
    (DataValue.function f).encodeBody = 0x4A :: functionBytes f :=
  fold_function _ f

public theorem encodeBody_program (t : SyntaxTree) :
    (DataValue.program t).encodeBody = 0x4B :: t.encode :=
  fold_program _ t

public theorem encodeBody_stream (g : StreamState) :
    (DataValue.stream g).encodeBody = 0x4D :: g.encode :=
  fold_stream _ g

/-- Wire encoding of a row of a stage table over values. -/
@[expose] public def rowBytes (row : StageRow DataValue) : List Byte :=
  encodeRow (row.map DataValue.encodeBody)

public theorem encodeBody_iterator (root : Stage DataValue) :
    (DataValue.iterator root).encodeBody = encodeParts 0x49 ((root.rows 0).map rowBytes) := by
  refine (fold_iterator _ root).trans (congrArg (encodeParts 0x49) ?_)
  rw [stageMap_rows, List.map_map]
  rfl

/-- In a row, a source stands as the encoding of the list that it is. -/
public theorem rowBytes_leaf (s : LeafStage DataValue) :
    rowBytes (.leaf s) = s.tag :: match s with
      | .cursor items index => (DataValue.list items).encodeBody ++ encodeNat index
      | .range next stop step => encodeInt next ++ encodeInt stop ++ encodeInt step
      | .count next step => encodeInt next ++ encodeInt step
      | .enumeration kind sources k positions done =>
        kind.byte :: encodeNat sources.length ++
          (sources.map .list).flatMap DataValue.encodeBody ++ encodeNat k ++
            positions.flatMap encodeNat ++ [flagByte done]
      | .repeats v => v.encodeBody := by
  cases s <;>
    simp [rowBytes, StageRow.map, LeafStage.map, LeafStage.tag, encodeRow, encodeLeaf,
      encodeBody_list, List.flatMap_map]

public theorem rowBytes_zip (l r : Nat) (p : Option DataValue) :
    rowBytes (.zip l r p) = zipTag :: encodeNat l ++ encodeNat r ++
      match p with
      | none => [flagByte false]
      | some v => flagByte true :: v.encodeBody := by
  cases p <;> rfl

public theorem rowBytes_apply (kind : ApplyKind) (i : Nat) (f : Func DataValue) :
    rowBytes (.apply kind i f) = kind.tag :: encodeNat i ++ functionBytes f := rfl

/-! ## The equations of `fields`, `cost` and `depth` -/

private theorem fields_list (vs : List DataValue) :
    (DataValue.list vs).fields = vs.flatMap DataValue.fields :=
  (fold_list _ vs).trans List.flatMap_def.symm

private theorem fields_tuple (vs : List DataValue) :
    (DataValue.tuple vs).fields = vs.flatMap DataValue.fields :=
  (fold_tuple _ vs).trans List.flatMap_def.symm

private theorem fields_record (es : List (Prod Ident DataValue)) :
    (DataValue.record es).fields = es.flatMap fun e => .string e.1.bytes.length :: e.2.fields :=
  (fold_record _ es).trans (List.flatMap_map ..)

private theorem fields_map (es : List (Prod MapKey DataValue)) :
    (DataValue.map es).fields = es.flatMap fun e => MapKey.wireFields e.1 ++ e.2.fields :=
  (fold_map _ es).trans (List.flatMap_map ..)

private theorem fields_function (f : Func DataValue) : (DataValue.function f).fields =
    f.code.fields ++ f.captures.flatMap fun e => e.1.wireField :: e.2.fields :=
  (fold_function _ f).trans (congrArg (f.code.fields ++ .) (List.flatMap_map ..))

private theorem fields_program (t : SyntaxTree) : (DataValue.program t).fields = t.fields :=
  fold_program _ t

public theorem fields_stream (g : StreamState) : (DataValue.stream g).fields =
    .counter g.counter :: .labels g.path.length :: g.path.map .counter :=
  fold_stream _ g

private theorem fields_iterator (root : Stage DataValue) :
    (DataValue.iterator root).fields = root.subtrees.flatMap fun s =>
      s.numbers.map .integer ++ (s.held .list .function).flatMap DataValue.fields := by
  refine (fold_iterator _ root).trans ?_
  dsimp only
  rw [stageMap_subtrees, List.flatMap_map]
  refine congrArg (fun g => List.flatMap g root.subtrees) (funext fun s => ?_)
  rw [stageMap_numbers, stageMap_held _ DataValue.list List.flatten (fold_list _) .function _
    (fun f => (fold_function _ f : (DataValue.function f).fields = _)), List.flatMap_def]
  rfl

private theorem fields_leaf (s : LeafStage DataValue) :
    (DataValue.iterator (.leaf s)).fields =
      s.numbers.map .integer ++ (s.held .list).flatMap DataValue.fields := by
  simp [fields_iterator, Stage.subtrees, Stage.numbers, Stage.held]

private theorem fields_zip (l r : Stage DataValue) (p : Option DataValue) :
    (DataValue.iterator (.zip l r p)).fields = (DataValue.iterator l).fields ++
      (DataValue.iterator r).fields ++ p.toList.flatMap DataValue.fields := by
  simp [fields_iterator, Stage.subtrees, Stage.numbers, Stage.held]

private theorem fields_apply (kind : ApplyKind) (s : Stage DataValue) (f : Func DataValue) :
    (DataValue.iterator (.apply kind s f)).fields =
      (DataValue.iterator s).fields ++ (DataValue.function f).fields := by
  simp [fields_iterator, Stage.subtrees, Stage.numbers, Stage.held]

public theorem storageSum_cons (c : Storage) (cs : List Storage) :
    storageSum (c :: cs) = storageAdd c (storageSum cs) := rfl

private theorem storageSum_append (cs ds : List Storage) :
    storageSum (cs ++ ds) = storageAdd (storageSum cs) (storageSum ds) := by
  induction cs with
  | nil => exact (storageAdd_zero_left _).symm
  | cons c cs ih => simp only [List.cons_append, storageSum_cons, ih, storageAdd_assoc]

/-- A sum of costs of at least one node each counts as many nodes as it has parts. -/
public theorem length_le_storageSum {cs : List Storage} (h : forall c, c ∈ cs -> 1 <= c.nodes) :
    cs.length <= (storageSum cs).nodes := by
  induction cs with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    have h1 := h c List.mem_cons_self
    have h2 := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
    simp only [storageSum_cons, storageAdd, List.length_cons]
    omega

/-- The cost of the stages of a tree with the values inside them, without the envelope of
the iterator. -/
@[expose] public def treeCost (M : Reval) (root : Stage DataValue) : Storage :=
  storageSum (root.subtrees.map fun s =>
    storageAdd s.own (storageSum ((s.held .list .function).map (DataValue.cost M))))

section Costs

variable (M : Reval)

public theorem cost_list (vs : List DataValue) : (DataValue.list vs).cost M =
    storageAdd containerOverhead (storageSum (vs.map (DataValue.cost M))) :=
  fold_list _ vs

public theorem cost_tuple (vs : List DataValue) : (DataValue.tuple vs).cost M =
    storageAdd containerOverhead (storageSum (vs.map (DataValue.cost M))) :=
  fold_tuple _ vs

public theorem cost_record (es : List (Prod Ident DataValue)) : (DataValue.record es).cost M =
    storageAdd containerOverhead
      (storageSum (es.map fun e => storageAdd (keyExtra e.1.bytes.length) (e.2.cost M))) :=
  (fold_record _ es).trans
    (congrArg (fun cs => storageAdd containerOverhead (storageSum cs)) List.map_map)

public theorem cost_map (es : List (Prod MapKey DataValue)) : (DataValue.map es).cost M =
    storageAdd containerOverhead
      (storageSum (es.map fun e => storageAdd (keyExtra (MapKey.storedBytes e.1)) (e.2.cost M))) :=
  (fold_map _ es).trans
    (congrArg (fun cs => storageAdd containerOverhead (storageSum cs)) List.map_map)

public theorem cost_function (f : Func DataValue) : (DataValue.function f).cost M =
    storageAdd f.code.cost (storageSum (f.captures.map fun e =>
      storageAdd (keyExtra e.1.bytes.length) (e.2.cost M))) :=
  (fold_function _ f).trans
    (congrArg (fun cs => storageAdd f.code.cost (storageSum cs)) List.map_map)

public theorem cost_program (t : SyntaxTree) :
    (DataValue.program t).cost M = storageAdd containerOverhead t.cost :=
  fold_program _ t

public theorem cost_stream (g : StreamState) :
    (DataValue.stream g).cost M = Storage.mk 1 (48 + 8 * g.path.length) :=
  fold_stream _ g

public theorem cost_iterator (root : Stage DataValue) :
    (DataValue.iterator root).cost M = storageAdd containerOverhead (treeCost M root) := by
  refine (fold_iterator _ root).trans (congrArg (storageAdd containerOverhead) ?_)
  rw [stageMap_subtrees, List.map_map]
  refine congrArg (fun g => storageSum (root.subtrees.map g)) (funext fun s => ?_)
  rw [Function.comp_apply, stageMap_own, stageMap_held _ .list _ (cost_list M) .function _
    (fun f => (fold_function _ f : (DataValue.function f).cost M = _))]
  rfl

public theorem treeCost_leaf (s : LeafStage DataValue) : treeCost M (.leaf s) =
    storageAdd (Stage.leaf s).own (storageSum ((s.held .list).map (DataValue.cost M))) :=
  storageAdd_zero_right _

public theorem treeCost_zip (l r : Stage DataValue) (p : Option DataValue) :
    treeCost M (.zip l r p) = storageAdd (storageAdd (treeCost M l) (treeCost M r))
      (storageAdd (Stage.zip l r p).own (storageSum (p.toList.map (DataValue.cost M)))) := by
  simp only [treeCost, Stage.subtrees, List.map_append, storageSum_append]
  exact congrArg (storageAdd _) (storageAdd_zero_right _)

public theorem treeCost_apply (kind : ApplyKind) (s : Stage DataValue) (f : Func DataValue) :
    treeCost M (.apply kind s f) = storageAdd (treeCost M s)
      (storageAdd (Stage.apply kind s f).own ((DataValue.function f).cost M)) := by
  simp only [treeCost, Stage.subtrees, List.map_append, storageSum_append]
  refine congrArg (storageAdd _) ((storageAdd_zero_right _).trans (congrArg (storageAdd _) ?_))
  exact storageAdd_zero_right _

/-- Every value costs at least one node and one byte. -/
public theorem cost_pos (v : DataValue) : 1 <= (v.cost M).nodes /\ 1 <= (v.cost M).bytes := by
  have h (c : Storage) : 1 <= (storageAdd containerOverhead c).nodes /\
      1 <= (storageAdd containerOverhead c).bytes := by
    simp only [storageAdd, containerOverhead]; omega
  cases v with
  | atom a => exact part1Value_cost_pos M a
  | text chars =>
    exact ⟨Nat.le_refl 1, Nat.le_trans (by decide : 1 <= 8) (Nat.le_add_right 8 _)⟩
  | list vs => exact cost_list M vs ▸ h _
  | tuple vs => exact cost_tuple M vs ▸ h _
  | record es => exact cost_record M es ▸ h _
  | map es => exact cost_map M es ▸ h _
  | iterator root => exact cost_iterator M root ▸ h _
  | function f =>
    rw [cost_function, Func.code, cost_node]
    simp only [Shape.cost, FunctionHead.names, storageAdd, List.length_cons]; omega
  | program t => exact cost_program M t ▸ h _
  | stream g => rw [cost_stream]; exact ⟨Nat.le_refl 1, by dsimp only; omega⟩

private theorem deepest_lt (ds : List Nat) (d : Nat) :
    1 + deepest ds <= d <-> 1 <= d /\ forall x, x ∈ ds -> x + 1 <= d := by
  induction ds with
  | nil => simp [deepest]
  | cons c cs ih =>
    have h : 1 + max c (deepest cs) <= d <-> c + 1 <= d /\ 1 + deepest cs <= d := by omega
    rw [show deepest (c :: cs) = max c (deepest cs) from rfl, h, ih, List.forall_mem_cons]
    exact and_left_comm

private theorem container_lt (vs : List DataValue) (d : Nat) :
    1 + deepest (vs.map (DataValue.depth M)) <= d <->
      1 <= d /\ forall v, v ∈ vs -> v.depth M + 1 <= d := by
  rw [deepest_lt, List.forall_mem_map]

public theorem depth_list (vs : List DataValue) (d : Nat) : (DataValue.list vs).depth M <= d <->
    1 <= d /\ forall v, v ∈ vs -> v.depth M + 1 <= d :=
  (iff_of_eq (congrArg (. <= d) (fold_list _ vs))).trans (container_lt M vs d)

public theorem depth_tuple (vs : List DataValue) (d : Nat) : (DataValue.tuple vs).depth M <= d <->
    1 <= d /\ forall v, v ∈ vs -> v.depth M + 1 <= d :=
  (iff_of_eq (congrArg (. <= d) (fold_tuple _ vs))).trans (container_lt M vs d)

private theorem entries_lt {K : Type} (es : List (Prod K DataValue)) (d : Nat) :
    1 + deepest ((es.map fun e => (e.1, e.2.depth M)).map Prod.snd) <= d <->
      1 <= d /\ forall e, e ∈ es -> e.2.depth M + 1 <= d := by
  rw [deepest_lt, List.map_map, List.forall_mem_map]; rfl

public theorem depth_record (es : List (Prod Ident DataValue)) (d : Nat) :
    (DataValue.record es).depth M <= d <->
      1 <= d /\ forall e, e ∈ es -> e.2.depth M + 1 <= d :=
  (iff_of_eq (congrArg (. <= d) (fold_record _ es))).trans (entries_lt M es d)

public theorem depth_map (es : List (Prod MapKey DataValue)) (d : Nat) :
    (DataValue.map es).depth M <= d <->
      1 <= d /\ forall e, e ∈ es -> e.2.depth M + 1 <= d :=
  (iff_of_eq (congrArg (. <= d) (fold_map _ es))).trans (entries_lt M es d)

public theorem depth_leaf (s : LeafStage DataValue) (d : Nat) :
    (DataValue.iterator (.leaf s)).depth M <= d <->
      1 <= d /\ forall v, v ∈ s.held .list -> v.depth M + 1 <= d := by
  have h := container_lt M (s.held .list) d
  rw [<- leafMap_held (DataValue.depth M) .list _ (fold_list _)] at h
  exact (iff_of_eq (congrArg (. <= d) (fold_iterator _ (.leaf s)))).trans h

public theorem depth_zip (l r : Stage DataValue) (p : Option DataValue) (d : Nat) :
    (DataValue.iterator (.zip l r p)).depth M <= d <->
      1 <= d /\ (DataValue.iterator l).depth M + 1 <= d /\
        (DataValue.iterator r).depth M + 1 <= d /\
          forall v, v ∈ p.toList -> v.depth M + 1 <= d := by
  have hp : (p.map (DataValue.depth M)).toList = p.toList.map (DataValue.depth M) := by
    cases p <;> rfl
  have he : (DataValue.iterator (.zip l r p)).depth M =
      1 + max (max ((DataValue.iterator l).depth M) ((DataValue.iterator r).depth M))
        (deepest (p.map (DataValue.depth M)).toList) :=
    (fold_iterator _ (.zip l r p)).trans (by
      rw [show (DataValue.iterator l).depth M = _ from fold_iterator _ l,
        show (DataValue.iterator r).depth M = _ from fold_iterator _ r]; rfl)
  have h (m n k : Nat) : 1 + max (max m n) k <= d <->
      m + 1 <= d /\ n + 1 <= d /\ 1 + k <= d := by omega
  rw [he, h, hp, container_lt]
  exact ⟨fun h => ⟨h.2.2.1, h.1, h.2.1, h.2.2.2⟩, fun h => ⟨h.2.1, h.2.2.1, h.1, h.2.2.2⟩⟩

public theorem depth_code (f : Func DataValue) : f.code.depth = f.body.depth + 1 := by
  rw [Func.code, depth_node]; simp [Shape.layer, deepest, Nat.add_comm]

public theorem depth_function (f : Func DataValue) (d : Nat) :
    (DataValue.function f).depth M <= d <-> f.body.depth + 1 <= d /\ 1 <= d /\
      forall e, e ∈ f.captures -> e.2.depth M + 1 <= d := by
  have he : (DataValue.function f).depth M = max f.code.depth
      (1 + deepest ((f.captures.map fun e => (e.1, e.2.depth M)).map Prod.snd)) :=
    fold_function _ f
  rw [he, Nat.max_le, entries_lt, depth_code]

public theorem depth_program (t : SyntaxTree) : (DataValue.program t).depth M = t.depth :=
  fold_program _ t

public theorem depth_stream (g : StreamState) : (DataValue.stream g).depth M = 0 :=
  fold_stream _ g

public theorem depth_apply (kind : ApplyKind) (s : Stage DataValue) (f : Func DataValue)
    (d : Nat) : (DataValue.iterator (.apply kind s f)).depth M <= d <-> 1 <= d /\
      (DataValue.iterator s).depth M + 1 <= d /\ (DataValue.function f).depth M + 1 <= d := by
  have he : (DataValue.iterator (.apply kind s f)).depth M =
      1 + max ((DataValue.iterator s).depth M) ((DataValue.function f).depth M) :=
    (fold_iterator _ (.apply kind s f)).trans (by
      rw [show (DataValue.iterator s).depth M = _ from fold_iterator _ s,
        show (DataValue.function f).depth M = _ from fold_function _ f]; rfl)
  rw [he]; omega

end Costs

/-! ## Induction on values -/

private theorem depth_stageValues (M : Reval) (root : Stage DataValue) (v : DataValue)
    (hv : v ∈ stageValues root) : v.depth M + 1 <= (DataValue.iterator root).depth M := by
  induction root with
  | leaf s => exact ((depth_leaf M s _).mp (Nat.le_refl _)).2 v (stageValues_leaf s ▸ hv)
  | zip l r p ihl ihr =>
    have h := (depth_zip M l r p _).mp (Nat.le_refl _)
    simp only [stageValues_zip, List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ihl hv) h.2.1)
    · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ihr hv) h.2.2.1)
    · exact h.2.2.2 v hv
  | apply kind s f ih =>
    have h := (depth_apply M kind s f _).mp (Nat.le_refl _)
    simp only [stageValues_apply, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ih hv) h.2.1)
    · exact h.2.2

/-- Induction on values: a property holds of every value when it passes from the values
inside a value to the value. A source of a stage counts as the list that it is, and a function
that a stage applies as a value. -/
@[elab_as_elim]
public theorem dataValue_induct {motive : DataValue -> Prop}
    (atom : forall a, motive (.atom a)) (text : forall chars, motive (.text chars))
    (list : forall vs, (forall v, v ∈ vs -> motive v) -> motive (.list vs))
    (tuple : forall vs, (forall v, v ∈ vs -> motive v) -> motive (.tuple vs))
    (record : forall es, (forall e, e ∈ es -> motive e.2) -> motive (.record es))
    (map : forall es, (forall e, e ∈ es -> motive e.2) -> motive (.map es))
    (iterator : forall root, (forall v, v ∈ stageValues root -> motive v) ->
      motive (.iterator root))
    (function : forall f, (forall e, e ∈ f.captures -> motive e.2) -> motive (.function f))
    (program : forall t, motive (.program t)) (stream : forall g, motive (.stream g))
    (v : DataValue) : motive v := by
  generalize hn : v.depth .permissive = n
  induction n using Nat.strongRecOn generalizing v with
  | ind n ih =>
    subst hn
    have ih (w : DataValue) (h : w.depth .permissive + 1 <= v.depth .permissive) := ih _ h w rfl
    cases v with
    | atom a => exact atom a
    | text chars => exact text chars
    | list vs => exact list vs fun w hw => ih w (((depth_list _ vs _).mp (Nat.le_refl _)).2 w hw)
    | tuple vs =>
      exact tuple vs fun w hw => ih w (((depth_tuple _ vs _).mp (Nat.le_refl _)).2 w hw)
    | record es =>
      exact record es fun e he => ih e.2 (((depth_record _ es _).mp (Nat.le_refl _)).2 e he)
    | map es => exact map es fun e he => ih e.2 (((depth_map _ es _).mp (Nat.le_refl _)).2 e he)
    | iterator root => exact iterator root fun w hw => ih w (depth_stageValues _ root w hw)
    | function f =>
      exact function f fun e he =>
        ih e.2 (((depth_function _ f _).mp (Nat.le_refl _)).2.2 e he)
    | program t => exact program t
    | stream g => exact stream g

/-! ## Conditions on the parts of a value -/

/-- Conditions on the keys of each record, function and map, on the state of each leaf stage,
on the syntax of each function and program and on each field, which a value meets when all its
parts do. -/
public structure Cond where
  names : List Ident -> Bool := fun _ => true
  keys : List MapKey -> Bool := fun _ => true
  leaf : forall {V : Type}, LeafStage V -> Bool := fun _ => true
  leaf_map : forall {V W : Type} (f : V -> W) (s : LeafStage V), leaf (s.map f) = leaf s :=
    by intros; rfl
  code : Position -> SyntaxTree -> Bool := fun _ _ => true
  field : WireField -> Prop := fun _ => True

/-- A value meets a condition at every depth. -/
@[expose] public def Cond.On (C : Cond) (v : DataValue) : Prop :=
  v.everywhere C.names C.keys C.leaf C.code = true /\ forall f, f ∈ v.fields -> C.field f

section Conditions

variable (C : Cond)

/-- What holds everywhere in a value, as the test of every condition. -/
private abbrev Cond.test (v : DataValue) : Bool :=
  v.everywhere C.names C.keys C.leaf C.code

private theorem everywhere_record (es : List (Prod Ident DataValue)) :
    C.test (.record es) = (C.names (es.map Prod.fst) && es.all fun e => C.test e.2) := by
  refine (fold_record _ es).trans ?_
  dsimp only; rw [List.map_map, List.all_map]; rfl

private theorem everywhere_map (es : List (Prod MapKey DataValue)) :
    C.test (.map es) = (C.keys (es.map Prod.fst) && es.all fun e => C.test e.2) := by
  refine (fold_map _ es).trans ?_
  dsimp only; rw [List.map_map, List.all_map]; rfl

private theorem everywhere_function (f : Func DataValue) : C.test (.function f) =
    ((C.names (f.captures.map Prod.fst) && C.code (.statement false) f.code) &&
      f.captures.all fun e => C.test e.2) := by
  refine (fold_function _ f).trans ?_
  dsimp only [Func.map]; rw [List.map_map, List.all_map]; rfl

private theorem everywhere_iterator (root : Stage DataValue) :
    C.test (.iterator root) = root.subtrees.all fun s =>
      (match s with
        | .leaf l => C.leaf l
        | .zip .. | .apply .. => true) && (s.held .list .function).all C.test := by
  refine (fold_iterator _ root).trans ?_
  dsimp only
  rw [stageMap_subtrees, List.all_map]
  refine congrArg (fun g => List.all root.subtrees g) (funext fun s => ?_)
  rw [Function.comp_apply, stageMap_held _ DataValue.list (fun bs => bs.all id) (fold_list _)
    .function _ (fun f => (fold_function _ f : C.test (.function f) = _)), List.all_map]
  cases s <;> simp only [stageMap, C.leaf_map] <;> rfl

private theorem everywhere_leaf (s : LeafStage DataValue) :
    C.test (.iterator (.leaf s)) = (C.leaf s && (s.held .list).all C.test) := by
  rw [everywhere_iterator]; exact Bool.and_true _

private theorem everywhere_zip (l r : Stage DataValue) (p : Option DataValue) :
    C.test (.iterator (.zip l r p)) =
      (C.test (.iterator l) && C.test (.iterator r) && p.toList.all C.test) := by
  simp only [everywhere_iterator, Stage.subtrees, List.all_append]
  exact congrArg (_ && .) (Bool.and_true _)

private theorem everywhere_apply (kind : ApplyKind) (s : Stage DataValue) (f : Func DataValue) :
    C.test (.iterator (.apply kind s f)) = (C.test (.iterator s) && C.test (.function f)) := by
  simp only [everywhere_iterator, Stage.subtrees, List.all_append]
  exact congrArg (_ && .) ((Bool.and_true _).trans (Bool.and_true _))

/-- A value whose test is `own` with the tests of the values in its entries `xs`, and whose
fields are `pre` and then those of each entry, meets a condition when `own` holds and all these
parts do. -/
private theorem on_parts {X : Type} {v : DataValue} {own : Bool} {pre : List WireField}
    {xs : List X} {key : X -> List WireField} {val : X -> DataValue}
    (ht : C.test v = (own && xs.all fun x => C.test (val x)))
    (hf : v.fields = pre ++ xs.flatMap fun x => key x ++ (val x).fields) :
    C.On v <-> own = true /\ (forall f, f ∈ pre -> C.field f) /\
      forall x, x ∈ xs -> (forall f, f ∈ key x -> C.field f) /\ C.On (val x) := by
  unfold Cond.On
  rw [show v.everywhere C.names C.keys C.leaf C.code = _ from ht, hf, Bool.and_eq_true,
    List.all_eq_true, List.forall_mem_append, List.forall_mem_flatMap]
  simp only [List.forall_mem_append]
  exact ⟨fun h => ⟨h.1.1, h.2.1, fun x hx => ⟨(h.2.2 x hx).1, h.1.2 x hx, (h.2.2 x hx).2⟩⟩,
    fun h => ⟨⟨h.1, fun x hx => (h.2.2 x hx).2.1⟩, h.2.1,
      fun x hx => ⟨(h.2.2 x hx).1, (h.2.2 x hx).2.2⟩⟩⟩

public theorem on_atom (a : Part1Value) : C.On (.atom a) <-> C.field (.atom a) := by
  simp [Cond.On, DataValue.everywhere, DataValue.fields, DataValue.fold]

public theorem on_text (chars : List Char) :
    C.On (.text chars) <-> C.field (.string (utf8Size chars)) := by
  simp [Cond.On, DataValue.everywhere, DataValue.fields, DataValue.fold]

public theorem on_list (vs : List DataValue) : C.On (.list vs) <-> forall v, v ∈ vs -> C.On v := by
  simp only [Cond.On, fields_list, List.forall_mem_flatMap, forall_and]
  rw [DataValue.everywhere, fold_list]
  simp

public theorem on_tuple (vs : List DataValue) :
    C.On (.tuple vs) <-> forall v, v ∈ vs -> C.On v := by
  simp only [Cond.On, fields_tuple, List.forall_mem_flatMap, forall_and]
  rw [DataValue.everywhere, fold_tuple]
  simp

public theorem on_record (es : List (Prod Ident DataValue)) :
    C.On (.record es) <-> C.names (es.map Prod.fst) = true /\
      forall e, e ∈ es -> C.field (.string e.1.bytes.length) /\ C.On e.2 := by
  refine (on_parts C (pre := []) (key := fun e : Prod Ident DataValue =>
    [.string e.1.bytes.length]) (everywhere_record C es) (fields_record es)).trans ?_
  simp only [List.forall_mem_singleton, List.not_mem_nil, false_implies, implies_true, true_and]

public theorem on_map (es : List (Prod MapKey DataValue)) :
    C.On (.map es) <-> C.keys (es.map Prod.fst) = true /\ forall e, e ∈ es ->
      (forall f, f ∈ MapKey.wireFields e.1 -> C.field f) /\ C.On e.2 := by
  refine (on_parts C (pre := []) (everywhere_map C es) (fields_map es)).trans ?_
  simp only [List.not_mem_nil, false_implies, implies_true, true_and]

public theorem on_function (f : Func DataValue) :
    C.On (.function f) <-> C.names (f.captures.map Prod.fst) = true /\
      C.code (.statement false) f.code = true /\ (forall g, g ∈ f.code.fields -> C.field g) /\
        forall e, e ∈ f.captures -> C.field (.string e.1.bytes.length) /\ C.On e.2 := by
  refine (on_parts C (everywhere_function C f) (fields_function f)
    (key := fun e => [.string e.1.bytes.length])).trans ?_
  simp only [List.forall_mem_singleton, Bool.and_eq_true, and_assoc]

public theorem on_program (t : SyntaxTree) : C.On (.program t) <->
    C.code .block t = true /\ forall g, g ∈ t.fields -> C.field g := by
  rw [Cond.On, fields_program]
  exact and_congr_left' (iff_of_eq (congrArg (. = true) (fold_program _ t)))

public theorem on_stream (g : StreamState) : C.On (.stream g) <-> C.field (.counter g.counter) /\
    C.field (.labels g.path.length) /\ forall n, n ∈ g.path -> C.field (.counter n) := by
  rw [Cond.On, fields_stream, List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_map]
  exact and_iff_right (fold_stream _ g)

public theorem on_leaf (s : LeafStage DataValue) :
    C.On (.iterator (.leaf s)) <-> C.leaf s = true /\
      (forall z, z ∈ s.numbers -> C.field (.integer z)) /\
        forall v, v ∈ s.held .list -> C.On v := by
  refine (on_parts C (key := fun _ => []) (val := id) (everywhere_leaf C s)
    (fields_leaf s)).trans ?_
  simp only [List.forall_mem_map, List.not_mem_nil, false_implies, implies_true, true_and, id]

public theorem on_zip (l r : Stage DataValue) (p : Option DataValue) :
    C.On (.iterator (.zip l r p)) <-> C.On (.iterator l) /\ C.On (.iterator r) /\
      forall v, v ∈ p.toList -> C.On v := by
  unfold Cond.On
  rw [show DataValue.everywhere C.names C.keys C.leaf C.code _ = _ from everywhere_zip C l r p,
    fields_zip, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.forall_mem_append,
    List.forall_mem_append, List.forall_mem_flatMap]
  exact ⟨fun h => ⟨⟨h.1.1.1, h.2.1.1⟩, ⟨h.1.1.2, h.2.1.2⟩, fun v hv => ⟨h.1.2 v hv, h.2.2 v hv⟩⟩,
    fun h => ⟨⟨⟨h.1.1, h.2.1.1⟩, fun v hv => (h.2.2 v hv).1⟩, ⟨h.1.2, h.2.1.2⟩,
      fun v hv => (h.2.2 v hv).2⟩⟩

public theorem on_apply (kind : ApplyKind) (s : Stage DataValue) (f : Func DataValue) :
    C.On (.iterator (.apply kind s f)) <-> C.On (.iterator s) /\ C.On (.function f) := by
  unfold Cond.On
  rw [show DataValue.everywhere C.names C.keys C.leaf C.code _ = _ from
    everywhere_apply C kind s f, fields_apply, Bool.and_eq_true, List.forall_mem_append]
  exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩

variable {C}

public theorem on_stageValues {root : Stage DataValue} (h : C.On (.iterator root)) :
    forall v, v ∈ stageValues root -> C.On v := by
  induction root with
  | leaf s => rw [stageValues_leaf]; exact ((on_leaf C s).mp h).2.2
  | zip l r p ihl ihr =>
    have h := (on_zip C l r p).mp h
    simp only [stageValues_zip, List.mem_append]
    rintro v ((hv | hv) | hv)
    · exact ihl h.1 v hv
    · exact ihr h.2.1 v hv
    · exact h.2.2 v hv
  | apply kind s f ih =>
    have h := (on_apply C kind s f).mp h
    rw [stageValues_apply, List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨ih h.1, h.2⟩

/-- Conditions follow from others when they do for each part. -/
public theorem on_of {D E : Cond} {v : DataValue} (hc : C.On v) (hd : D.On v)
    (hn : forall ks, C.names ks = true -> D.names ks = true -> E.names ks = true)
    (hk : forall ks, C.keys ks = true -> D.keys ks = true -> E.keys ks = true)
    (hl : forall s : LeafStage DataValue, C.leaf s = true -> D.leaf s = true -> E.leaf s = true)
    (hs : forall p t, C.code p t = true -> D.code p t = true -> E.code p t = true)
    (hf : forall f, C.field f -> D.field f -> E.field f) : E.On v := by
  refine ⟨?_, fun f h => hf f (hc.2 f h) (hd.2 f h)⟩
  suffices h : Cond.On { E with field := fun _ => True } v from h.1
  induction v using dataValue_induct with
  | atom | text => simp [on_atom, on_text]
  | list vs ih =>
    rw [on_list] at hc hd ⊢; exact fun v hv => ih v hv (hc v hv) (hd v hv)
  | tuple vs ih =>
    rw [on_tuple] at hc hd ⊢; exact fun v hv => ih v hv (hc v hv) (hd v hv)
  | record es ih =>
    rw [on_record] at hc hd ⊢
    exact ⟨hn _ hc.1 hd.1, fun e he => ⟨trivial, ih e he (hc.2 e he).2 (hd.2 e he).2⟩⟩
  | map es ih =>
    rw [on_map] at hc hd ⊢
    exact ⟨hk _ hc.1 hd.1, fun e he => ⟨fun _ _ => trivial, ih e he (hc.2 e he).2 (hd.2 e he).2⟩⟩
  | iterator root ih =>
    induction root with
    | leaf s =>
      rw [stageValues_leaf] at ih
      rw [on_leaf] at hc hd ⊢
      exact ⟨hl s hc.1 hd.1, fun _ _ => trivial, fun v hv => ih v hv (hc.2.2 v hv) (hd.2.2 v hv)⟩
    | zip l r p ihl ihr =>
      simp only [stageValues_zip, List.mem_append] at ih
      rw [on_zip] at hc hd ⊢
      exact ⟨ihl (fun v hv => ih v (.inl (.inl hv))) hc.1 hd.1,
        ihr (fun v hv => ih v (.inl (.inr hv))) hc.2.1 hd.2.1,
        fun v hv => ih v (.inr hv) (hc.2.2 v hv) (hd.2.2 v hv)⟩
    | apply kind s f ihs =>
      simp only [stageValues_apply, List.mem_append, List.mem_singleton] at ih
      rw [on_apply] at hc hd ⊢
      exact ⟨ihs (fun v hv => ih v (.inl hv)) hc.1 hd.1, ih _ (.inr rfl) hc.2 hd.2⟩
  | function f ih =>
    rw [on_function] at hc hd ⊢
    exact ⟨hn _ hc.1 hd.1, hs _ _ hc.2.1 hd.2.1, fun _ _ => trivial,
      fun e he => ⟨trivial, ih e he (hc.2.2.2 e he).2 (hd.2.2.2 e he).2⟩⟩
  | program t =>
    rw [on_program] at hc hd ⊢; exact ⟨hs _ _ hc.1 hd.1, fun _ _ => trivial⟩
  | stream g => rw [on_stream]; exact ⟨trivial, trivial, fun _ _ => trivial⟩

end Conditions

/-- One field passes its limit, and an atom also what validating it again asks for. -/
@[expose] public def FieldFits (M : Reval) (W : WireLimits) : WireField -> Prop
  | .atom a => a.checkFields M W = none /\ a.checkRecheck M W.toLimits = none
  | .integer z => z.natAbs.size <= W.maxIntegerBits
  | .string n => n <= W.maxInputBytes
  | .counter n => n <= W.iterations
  | .labels n => n <= W.maxDepth

/-- A condition on the atoms alone. -/
@[expose] public def onAtoms (P : Part1Value -> Prop) : WireField -> Prop
  | .atom a => P a
  | .integer _ | .string _ | .counter _ | .labels _ => True

/-- The names of every record and function and the keys of every map ascend strictly, all stages
are legal, and all syntax fits where it stands. -/
@[expose] public def goodCond : Cond where
  names := ascending Ident.ltDec
  keys := ascending MapKey.ltDec
  leaf := LeafStage.legal
  leaf_map := leafMap_legal
  code := SyntaxTree.fits

/-- The atoms are canonical, every enumeration lists as many positions as it asks for, and all
syntax is spelled, with a block where one stands. -/
@[expose] public def plainCond : Cond where
  leaf := LeafStage.spelled
  leaf_map := leafMap_spelled
  code p t := t.spelled && t.isBlock == p.takesBlock
  field := onAtoms Part1Value.Canonical

/-- Every field passes its limit. -/
@[expose] public def checksCond (M : Reval) (W : WireLimits) : Cond where
  field := FieldFits M W

/-- `WellFormed` as a condition. -/
@[expose] public def wellFormedCond : Cond where
  names ks := decide ks.Nodup
  keys ks := decide ks.Nodup
  leaf := LeafStage.legal
  leaf_map := leafMap_legal
  code := SyntaxTree.fits

/-- `Canonical` as a condition. -/
@[expose] public def canonicalCond : Cond where
  names := ascending Ident.ltDec
  keys := ascending MapKey.ltDec
  field := onAtoms Part1Value.Canonical

/-- `Accepted` as a condition. -/
@[expose] public def acceptedCond (M : Reval) (T : CommandTable) : Cond where
  code _ t := t.accepted T
  field := onAtoms (Accepted M)

/-- A value with keys in strictly ascending order, legal stages and syntax that fits: what the
decoder asks of a value that reads back. -/
public abbrev Good : DataValue -> Prop := goodCond.On

/-- A value with an encoding of its own as it stands: canonical atoms, the positions of every
enumeration in their number, and spelled syntax. The keys and the state of the stages are
free. -/
public abbrev Plain : DataValue -> Prop := plainCond.On

/-- A value that passes all limits but the budget and the depth. -/
public abbrev Checks (M : Reval) (W : WireLimits) : DataValue -> Prop :=
  (checksCond M W).On

public theorem good_record (es : List (Prod Ident DataValue)) : Good (.record es) <->
    ascending Ident.ltDec (es.map Prod.fst) = true /\ forall e, e ∈ es -> Good e.2 :=
  (on_record goodCond es).trans
    (and_congr_right' (forall₂_congr fun _ _ => and_iff_right trivial))

public theorem good_map (es : List (Prod MapKey DataValue)) : Good (.map es) <->
    ascending MapKey.ltDec (es.map Prod.fst) = true /\ forall e, e ∈ es -> Good e.2 :=
  (on_map goodCond es).trans
    (and_congr_right' (forall₂_congr fun _ _ => and_iff_right fun _ _ => trivial))

public theorem good_leaf (s : LeafStage DataValue) : Good (.iterator (.leaf s)) <->
    s.legal = true /\ forall v, v ∈ s.held .list -> Good v :=
  (on_leaf goodCond s).trans (and_congr_right' (and_iff_right fun _ _ => trivial))

public theorem good_function (f : Func DataValue) : Good (.function f) <->
    ascending Ident.ltDec (f.captures.map Prod.fst) = true /\
      f.code.fits (.statement false) = true /\ forall e, e ∈ f.captures -> Good e.2 :=
  (on_function goodCond f).trans (and_congr_right' (and_congr_right'
    ((and_iff_right fun _ _ => trivial).trans (forall₂_congr fun _ _ => and_iff_right trivial))))

/-- Without conditions there is nothing to meet. -/
public theorem on_default (v : DataValue) : Cond.On {} v := by
  induction v using dataValue_induct with
  | atom | text => simp [on_atom, on_text]
  | list vs ih => exact (on_list _ vs).mpr ih
  | tuple vs ih => exact (on_tuple _ vs).mpr ih
  | record es ih => exact (on_record _ es).mpr ⟨rfl, fun e he => ⟨trivial, ih e he⟩⟩
  | map es ih => exact (on_map _ es).mpr ⟨rfl, fun e he => ⟨fun _ _ => trivial, ih e he⟩⟩
  | iterator root ih =>
    induction root with
    | leaf s =>
      rw [stageValues_leaf] at ih; exact (on_leaf _ s).mpr ⟨rfl, fun _ _ => trivial, ih⟩
    | zip l r p ihl ihr =>
      simp only [stageValues_zip, List.mem_append] at ih
      exact (on_zip _ l r p).mpr ⟨ihl fun v hv => ih v (.inl (.inl hv)),
        ihr fun v hv => ih v (.inl (.inr hv)), fun v hv => ih v (.inr hv)⟩
    | apply kind s f ihs =>
      simp only [stageValues_apply, List.mem_append, List.mem_singleton] at ih
      exact (on_apply _ kind s f).mpr ⟨ihs fun v hv => ih v (.inl hv), ih _ (.inr rfl)⟩
  | function f ih =>
    exact (on_function _ f).mpr ⟨rfl, rfl, fun _ _ => trivial, fun e he => ⟨trivial, ih e he⟩⟩
  | program t => exact (on_program _ t).mpr ⟨rfl, fun _ _ => trivial⟩
  | stream g => exact (on_stream _ g).mpr ⟨trivial, trivial, fun _ _ => trivial⟩

/-- What holds of all atoms holds of all fields as `onAtoms`. -/
public theorem forall_atoms (P : Part1Value -> Prop) (v : DataValue) :
    (forall a, List.Mem a v.atoms -> P a) <-> forall f, f ∈ v.fields -> onAtoms P f := by
  have hm (a : Part1Value) : a ∈ v.atoms <-> WireField.atom a ∈ v.fields := by
    unfold DataValue.atoms
    rw [List.mem_filterMap]
    constructor
    · intro ⟨f, hf, h⟩; cases f <;> cases h; exact hf
    · exact fun h => ⟨_, h, rfl⟩
  constructor
  · intro h f hf
    cases f with
    | atom a => exact h a ((hm a).mpr hf)
    | _ => trivial
  · exact fun h a ha => h (.atom a) ((hm a).mp ha)

public theorem wellFormed_iff (v : DataValue) : v.WellFormed <-> wellFormedCond.On v :=
  (and_iff_left fun _ _ => trivial).symm

public theorem canonical_iff (v : DataValue) : v.Canonical <-> canonicalCond.On v :=
  and_comm.trans (and_congr_right' (forall_atoms _ v))

public theorem accepted_iff (M : Reval) (T : CommandTable) (v : DataValue) :
    v.Accepted M T <-> (acceptedCond M T).On v :=
  and_comm.trans (and_congr_right' (forall_atoms _ v))

/-- Syntax holds no atom, so a condition on atoms says nothing about it. -/
public theorem onAtoms_syntax (P : Part1Value -> Prop) (t : SyntaxTree) :
    forall f, f ∈ t.fields -> onAtoms P f := by
  intro f hf
  cases f with
  | atom a => exact absurd hf (syntax_no_atom t a)
  | _ => trivial

public theorem plain_iff (v : DataValue) :
    Plain v <-> (forall a, List.Mem a v.atoms -> a.Canonical) /\ v.Spelled :=
  and_comm.trans (and_congr_left' (forall_atoms _ v).symm)

public theorem checks_iff (M : Reval) (W : WireLimits) (v : DataValue) :
    Checks M W v <-> v.checkFields M W = none /\ v.checkRecheck M W.toLimits = none := by
  have h (f : WireField) : FieldFits M W f <-> WireField.check M W f = none /\
      onAtoms (fun a => a.checkRecheck M W.toLimits = none) f := by
    cases f <;> simp [FieldFits, WireField.check, onAtoms, exceeds_eq_none_iff]
  refine (and_iff_right (on_default v).1).trans ?_
  simp only [DataValue.checkFields, DataValue.checkRecheck, firstLimitFailure_eq_none_iff,
    forall_atoms, checksCond, h, forall_and]
  rfl

private theorem spelledCode_of_fits {p : Position} {t : SyntaxTree} (h : t.fits p = true) :
    (t.spelled && t.isBlock == p.takesBlock) = true := by
  have h := spelled_of_fits h
  rw [h.1, h.2]; exact beq_self_eq_true _

public theorem plain_of_wellFormed {v : DataValue} (h : v.WellFormed)
    (ha : forall a, List.Mem a v.atoms -> a.Canonical) : Plain v :=
  have h := (wellFormed_iff v).mp h
  have hs : Cond.On { plainCond with field := fun _ => True } v :=
    on_of h h (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ h _ => spelled_of_legal h)
      (fun _ _ h _ => spelledCode_of_fits h) (fun _ _ _ => trivial)
  (plain_iff v).mpr ⟨ha, hs.1⟩

/-- `FitsBody` is `Checks` with the depth and the budget. -/
public theorem fitsBody_iff (M : Reval) (L : Limits) (v : DataValue) :
    v.FitsBody M L <-> Checks M (wireLimits L) v /\ v.depth M <= L.maxDepth /\
      BudgetLe (v.cost M) (Storage.mk L.maxNodes L.maxStorageBytes) := by
  rw [checks_iff]
  simp only [DataValue.FitsBody, DataValue.checkClassFits, firstExceeded_cons, firstExceeded_nil,
    exceeds_eq_none_iff, and_true, BudgetLe, and_assoc]
  exact ⟨fun h => ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩⟩

public theorem ident_ltDec_iff (x y : Ident) :
    Ident.ltDec x y = true <-> Kalyx.Spec.Value.stringLt x.name y.name := by
  simp [Ident.ltDec, Kalyx.Spec.Value.stringLt]

public theorem mapKey_ltDec_iff (j k : MapKey) : j.ltDec k = true <-> MapKey.lt j k := by
  simp [MapKey.ltDec, MapKey.lt]

private theorem nodup_of_ascending {K : Type} [DecidableEq K] {lt : K -> K -> Bool}
    (h : forall k, Not (lt k k = true)) {ks : List K} (ha : ascending lt ks = true) :
    decide ks.Nodup = true :=
  have hp : ks.Pairwise fun j k => lt j k = true := of_decide_eq_true ha
  decide_eq_true (hp.imp fun {j k} (hlt : lt j k = true) (he : j = k) => h k (by rwa [he] at hlt))

/-- A canonical and well-formed value is a plain and good one. -/
public theorem canonical_wellFormed_iff (v : DataValue) :
    v.Canonical /\ v.WellFormed <-> Plain v /\ Good v := by
  have hi (ks : List Ident) (h : ascending Ident.ltDec ks = true) : decide ks.Nodup = true :=
    nodup_of_ascending (fun x hx => stringLt_irrefl _ ((ident_ltDec_iff x x).mp hx)) h
  have hk (ks : List MapKey) (h : ascending MapKey.ltDec ks = true) : decide ks.Nodup = true :=
    nodup_of_ascending (fun k hx => mapKey_lt_irrefl _ ((mapKey_ltDec_iff k k).mp hx)) h
  rw [canonical_iff, wellFormed_iff]
  exact ⟨fun h => ⟨on_of h.1 h.2 (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ => spelled_of_legal) (fun _ _ _ => spelledCode_of_fits) (fun _ hf _ => hf),
      on_of h.1 h.2 (fun _ h _ => h) (fun _ h _ => h) (fun _ _ h => h) (fun _ _ _ h => h)
        (fun _ _ _ => trivial)⟩,
    fun h => ⟨on_of h.1 h.2 (fun _ _ h => h) (fun _ _ h => h) (fun _ _ _ => rfl)
        (fun _ _ _ _ => rfl) (fun _ hf _ => hf),
      on_of h.1 h.2 (fun ks _ h => hi ks h) (fun ks _ h => hk ks h) (fun _ _ h => h)
        (fun _ _ _ h => h) (fun _ _ _ => trivial)⟩⟩

public theorem utf8Size_eq (chars : List Char) : utf8Size chars = (utf8 chars).length := by
  have h : forall cs : List Char,
      (cs.map Char.utf8Size).sum = (cs.flatMap String.utf8EncodeChar).length := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, ih,
        String.length_utf8EncodeChar]
  rw [utf8Size, utf8, List.length_map, h]

/-! ## How reading an encoding ends -/

public theorem dec_bind_assoc {A B C : Type} (r : Dec A) (f : A -> Dec B) (g : B -> Dec C) :
    (r.bind f).bind g = r.bind fun a => (f a).bind g := by
  cases r <;> rfl

/-- The three ways in which a read of `x` from its encoding ends:
* with `x`, and then `good` holds and all limits do, `shallow` for the depth and `fits`
  for every other one;
* with `invalid`, and then `good` does not hold;
* with a resource limit, and then either it is the depth and `shallow` does not hold, or
  `fits` does not. When neither holds, any limit may be the one that is reported.

So the three conditions together are what success needs, and each error says which of
them fails. -/
@[expose] public def Reads {A : Type} (r : Dec A) (good fits shallow : Prop) (x : A) : Prop :=
  match r with
  | .ok y => y = x /\ good /\ fits /\ shallow
  | .error .invalid => Not good
  | .error (.resourceLimit f) => (f = .depth /\ Not shallow) \/ Not fits
  | .error .unsupported | .error .unverified => False

/-- `Reads` for a reader that charges: the part `a` costs exactly `c` of the budget `b`,
and `rest` is left. `checks` stands for the limits other than the budget and the depth. -/
@[expose] public def ReadsPart {A : Type} (r : Dec (Prod A (Prod Storage (List Byte))))
    (good checks shallow : Prop) (a : A) (c b : Storage) (rest : List Byte) : Prop :=
  Reads r good (checks /\ BudgetLe c b) shallow (a, storageSub b c, rest)

section Reads

variable {A B : Type} {r : Dec A} {good fits shallow good' fits' shallow' : Prop} {x : A} {y : B}

public theorem reads_ok (x : A) : Reads (.ok x) True True True x := ⟨rfl, trivial, trivial, trivial⟩

public theorem reads_congr (h : Reads r good fits shallow x) (hg : good <-> good')
    (hf : fits <-> fits') (hs : shallow <-> shallow') : Reads r good' fits' shallow' x := by
  rwa [propext hg, propext hf, propext hs] at h

public theorem reads_bind {k : A -> Dec B} (h : Reads r good fits shallow x)
    (hk : good -> fits -> shallow -> Reads (k x) good' fits' shallow' y) :
    Reads (r.bind k) (good /\ good') (fits /\ fits') (shallow /\ shallow') y := by
  match r, h with
  | .ok _, ⟨rfl, hg, hf, hs⟩ =>
    exact reads_congr (hk hg hf hs) (by simp [hg]) (by simp [hf]) (by simp [hs])
  | .error .invalid, h => exact fun hg => h hg.1
  | .error (.resourceLimit _), h => exact h.imp (And.imp_right (mt And.left)) (mt And.left)

public theorem reads_map (g : A -> B) (h : Reads r good fits shallow x) :
    Reads (r.map g) good fits shallow (g x) := by
  rcases r with (_ | _ | _ | _) | _ <;> simp_all [Reads, Except.map]

/-- What `Reads` says when the outcome is known, and the outcome when all but one of the
conditions are. -/
public theorem reads_of_eq_ok (h : Reads r good fits shallow x) {z : A} (hr : r = .ok z) :
    z = x /\ good /\ fits /\ shallow := by
  rw [hr] at h; exact h

public theorem reads_eq_ok (h : Reads r good fits shallow x) (hg : good) (hf : fits)
    (hs : shallow) : r = .ok x := by
  rcases r with (_ | _ | _ | _) | _ <;> simp_all [Reads]

public theorem reads_eq_invalid (h : Reads r good fits shallow x) (hg : Not good) (hf : fits)
    (hs : shallow) : r = .error .invalid := by
  rcases r with (_ | _ | _ | _) | _ <;> simp_all [Reads]

public theorem reads_eq_depth (h : Reads r good fits shallow x) (hg : good) (hf : fits)
    (hs : Not shallow) : r = .error (.resourceLimit .depth) := by
  rcases r with (_ | _ | _ | _) | _ <;> simp_all [Reads]

public theorem reads_limit (h : Reads r good fits shallow x) (hg : good)
    (hn : Not (fits /\ shallow)) : isResourceLimitDec r := by
  rcases r with (_ | f | _ | _) | _
  · exact absurd hg h
  · exact ⟨f, rfl⟩
  · exact h.elim
  · exact h.elim
  · exact absurd h.2.2 hn

public theorem reads_need (P : Prop) [Decidable P] : Reads (need P .invalid) P True True () := by
  by_cases h : P <;> simp [need, h, Reads]

public theorem reads_need_depth (P : Prop) [Decidable P] :
    Reads (need P (.resourceLimit .depth)) True True P () := by
  by_cases h : P <;> simp [need, h, Reads]

/-- The readers of the first part report some resource limit when `fits` fails. -/
public theorem reads_of_fitsOrLimit (h : DecFitsOrLimit r fits x) : Reads r True fits True x := by
  by_cases hf : fits
  · rw [h.1 hf]; exact ⟨rfl, trivial, hf, trivial⟩
  · obtain ⟨f, he⟩ := h.2 hf; rw [he]; exact Or.inr hf

public theorem reads_readField (limit n : Nat) (rest : List Byte) :
    Reads (readField .invalid limit (encodeNat n ++ rest)) (n <= limit) True True (n, rest) := by
  rw [readField_encodeNat]
  by_cases h : n <= limit <;> simp [h, Reads]

public theorem flagOfByte_eq_ok {t : Byte} {b : Bool} (h : flagOfByte t = .ok b) :
    t = flagByte b := by
  unfold flagOfByte at h
  split at h <;> cases h <;> rfl

public theorem enumKind_ofByte_eq_ok {t : Byte} {kind : EnumKind}
    (h : EnumKind.ofByte t = .ok kind) : t = kind.byte := by
  unfold EnumKind.ofByte at h
  split at h <;> cases h <;> rfl

public theorem reads_flag (b : Bool) (rest : List Byte) :
    Reads (readEnumByte flagOfByte (flagByte b :: rest)) True True True (b, rest) := by
  cases b <;> exact reads_ok _

public theorem reads_enumKind (kind : EnumKind) (rest : List Byte) :
    Reads (readEnumByte EnumKind.ofByte (kind.byte :: rest)) True True True (kind, rest) := by
  cases kind <;> exact reads_ok _

end Reads

section ReadsPart

variable {A B : Type} {good checks shallow good' checks' shallow' : Prop} {c c' b : Storage}
  {rest rest' : List Byte} {a : A} {y : B}

public theorem readsPart_congr {r : Dec (Prod A (Prod Storage (List Byte)))}
    (h : ReadsPart r good checks shallow a c b rest) (hg : good <-> good')
    (hf : checks <-> checks') (hs : shallow <-> shallow') (hc : c = c') :
    ReadsPart r good' checks' shallow' a c' b rest :=
  hc ▸ reads_congr h hg (and_congr_left' hf) hs

public theorem readsPart_ok (a : A) (b : Storage) (rest : List Byte) :
    ReadsPart (.ok (a, b, rest)) True True True a storageZero b rest := by
  refine ⟨?_, trivial, ⟨trivial, Nat.zero_le _, Nat.zero_le _⟩, trivial⟩
  rw [storageSub_zero]

private theorem budgetLe_add_iff (P : Prop) : BudgetLe c b /\ P /\ BudgetLe c' (storageSub b c) <->
    P /\ BudgetLe (storageAdd c c') b := by
  constructor
  · exact fun h => ⟨h.2.1, (budgetLe_sub_iff h.1).mp h.2.2⟩
  · intro h
    have hc := budgetLe_trans (budgetLe_add_left c c') h.2
    exact ⟨hc, h.1, (budgetLe_sub_iff hc).mpr h.2⟩

/-- One part after the other: the second one meets what the first one leaves. -/
public theorem readsPart_bind {r : Dec (Prod A (Prod Storage (List Byte)))}
    {k : Prod A (Prod Storage (List Byte)) -> Dec (Prod B (Prod Storage (List Byte)))}
    (h : ReadsPart r good checks shallow a c b rest)
    (hk : good -> checks -> shallow -> BudgetLe c b ->
      ReadsPart (k (a, storageSub b c, rest)) good' checks' shallow' y c' (storageSub b c) rest') :
    ReadsPart (r.bind k) (good /\ good') (checks /\ checks') (shallow /\ shallow') y
      (storageAdd c c') b rest' := by
  have h' := reads_bind h fun hg hf hs => hk hg hf.1 hs hf.2
  rw [ReadsPart, <- storageSub_sub]
  exact reads_congr h' Iff.rfl (by rw [and_assoc, and_assoc, budgetLe_add_iff]) Iff.rfl

/-- A reader that charges, and then one that does not. -/
public theorem readsPart_bind_end {r : Dec (Prod A (Prod Storage (List Byte)))} {fits : Prop}
    {k : Prod A (Prod Storage (List Byte)) -> Dec (Prod B (Prod Storage (List Byte)))}
    (h : ReadsPart r good checks shallow a c b rest)
    (hk : good -> checks -> shallow -> BudgetLe c b ->
      Reads (k (a, storageSub b c, rest)) good' fits shallow' (y, storageSub b c, rest')) :
    ReadsPart (r.bind k) (good /\ good') (checks /\ fits) (shallow /\ shallow') y c b rest' :=
  reads_congr (reads_bind h fun hg hf hs => hk hg hf.1 hs hf.2) Iff.rfl and_right_comm Iff.rfl

/-- A reader that charges nothing, as a part without a cost. -/
public theorem readsPart_free {r : Dec (Prod A (Prod Storage (List Byte)))}
    (h : Reads r good checks shallow (a, b, rest)) :
    ReadsPart r good checks shallow a storageZero b rest := by
  rw [ReadsPart, storageSub_zero]
  exact reads_congr h Iff.rfl (and_iff_left ⟨Nat.zero_le _, Nat.zero_le _⟩).symm Iff.rfl

/-- A reader that charges nothing, and then one that does. -/
public theorem readsPart_bind_free {r : Dec A} {fits : Prop}
    {k : A -> Dec (Prod B (Prod Storage (List Byte)))} (h : Reads r good fits shallow a)
    (hk : good -> fits -> shallow -> ReadsPart (k a) good' checks' shallow' y c b rest) :
    ReadsPart (r.bind k) (good /\ good') (fits /\ checks') (shallow /\ shallow') y c b rest :=
  reads_congr (reads_bind h hk) Iff.rfl and_assoc.symm Iff.rfl

/-- A charge, and then a reader. -/
public theorem readsPart_charge {k : Storage -> Dec (Prod B (Prod Storage (List Byte)))}
    (hk : BudgetLe c b -> ReadsPart (k (storageSub b c)) good' checks' shallow' y c'
      (storageSub b c) rest) :
    ReadsPart ((charge c b).bind k) good' checks' shallow' y (storageAdd c c') b rest := by
  have h := reads_bind (reads_of_fitsOrLimit (charge_fitsOrLimit c b)) fun _ hf _ => hk hf
  rw [ReadsPart, <- storageSub_sub]
  exact reads_congr h (by simp) (budgetLe_add_iff _) (by simp)

/-- A charge at the end. -/
public theorem readsPart_charge_end (a : A) (c b : Storage) (rest : List Byte) :
    ReadsPart ((charge c b).bind fun b1 => .ok (a, b1, rest)) True True True a c b rest :=
  reads_congr (reads_bind (reads_of_fitsOrLimit (charge_fitsOrLimit c b)) fun _ _ _ => reads_ok _)
    (and_iff_left trivial) and_comm (and_iff_left trivial)

public theorem readsPart_map (g : A -> B) {r : Dec (Prod A (Prod Storage (List Byte)))}
    (h : ReadsPart r good checks shallow a c b rest) :
    ReadsPart (r.map fun p => (g p.1, p.2)) good checks shallow (g a) c b rest :=
  reads_map (A := Prod A (Prod Storage (List Byte))) (fun p => (g p.1, p.2)) h

/-- Parts that read back one by one read back in a row. -/
public theorem readMany_reads {read : Reader A} {enc : A -> List Byte}
    {good checks shallow : A -> Prop} {cost : A -> Storage} (xs : List A)
    (h : forall x, x ∈ xs -> forall b rest, ReadsPart (read b (enc x ++ rest)) (good x) (checks x)
      (shallow x) x (cost x) b rest) (b : Storage) (rest : List Byte) :
    ReadsPart (readMany read xs.length b (xs.flatMap enc ++ rest)) (forall x, x ∈ xs -> good x)
      (forall x, x ∈ xs -> checks x) (forall x, x ∈ xs -> shallow x) xs
      (storageSum (xs.map cost)) b rest := by
  induction xs generalizing b with
  | nil =>
    exact reads_congr (readsPart_ok [] b rest) (by simp) (and_congr_left' (by simp)) (by simp)
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.length_cons, List.forall_mem_cons]
    exact readsPart_bind (h x List.mem_cons_self b _) fun _ _ _ _ =>
      readsPart_map (x :: .) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _)

end ReadsPart

end Kalyx.Proofs.Encoding.CompositeValues
