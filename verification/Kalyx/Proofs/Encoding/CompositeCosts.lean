module

public import Kalyx.Statements.Encoding.Collections
import Kalyx.Proofs.Encoding.Values
import Kalyx.Proofs.Encoding.CompositeValues
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: the costs of collection values and those of the value model

The first four conditions of `CompositeCostAgreement`, one theorem for each:
* `toVal_agrees`: a value that the value model has costs what this model says, and its
  depth and the order of its keys are the ones there. `Agrees` holds the four relations,
  and `agrees_parts` passes them from the parts of a container to the container;
* `exists_costing` and `exists_toVal`: such a costing exists, and every well-formed value
  of the value model is reached;
* `cost_kinds`: the cost of each kind.
-/

namespace Kalyx.Proofs.Encoding.CompositeCosts

open Kalyx.Spec.Fields (Storage)
open Kalyx.Spec.Value
  (AllWellFormed Costing MapEntriesWF MapKey RecordFieldsWF Val containerOverhead costList costMap
   costRecord isAsciiAlpha isAsciiAlphanum isIdentifier keyExtra listMaxDepth mapMaxDepth
   recordMaxDepth storageAdd stringCost stringLt)
open Kalyx.Spec.Encoding
open Kalyx.Statements.Encoding
open Kalyx.Proofs.Encoding.Values
open Kalyx.Proofs.Encoding.CompositeValues

/-! ## The functions of the value model on the parts of a container -/

section Model

variable {A : Type} (C : Costing A)

private theorem costList_eq (vs : List (Val A)) :
    costList C vs = storageSum (vs.map (Kalyx.Spec.Value.cost C)) := by
  induction vs with
  | nil => rw [costList]; rfl
  | cons v vs ih => rw [costList, ih]; rfl

private theorem costRecord_eq (es : List (Prod String (Val A))) :
    costRecord C es = storageSum (es.map fun e =>
      storageAdd (keyExtra e.1.utf8ByteSize) (Kalyx.Spec.Value.cost C e.2)) := by
  induction es with
  | nil => rw [costRecord]; rfl
  | cons e es ih => obtain ⟨x, v⟩ := e; rw [costRecord, ih]; rfl

private theorem costMap_eq (es : List (Prod MapKey (Val A))) :
    costMap C es = storageSum (es.map fun e =>
      storageAdd (keyExtra (C.mapKeyBytes e.1)) (Kalyx.Spec.Value.cost C e.2)) := by
  induction es with
  | nil => rw [costMap]; rfl
  | cons e es ih => obtain ⟨k, v⟩ := e; rw [costMap, ih]; rfl

private theorem listMaxDepth_eq (vs : List (Val A)) :
    listMaxDepth vs = deepest (vs.map Val.depth) := by
  induction vs with
  | nil => rw [listMaxDepth]; rfl
  | cons v vs ih => rw [listMaxDepth, ih]; rfl

private theorem recordMaxDepth_eq (es : List (Prod String (Val A))) :
    recordMaxDepth es = deepest (es.map fun e => e.2.depth) := by
  induction es with
  | nil => rw [recordMaxDepth]; rfl
  | cons e es ih => obtain ⟨x, v⟩ := e; rw [recordMaxDepth, ih]; rfl

private theorem mapMaxDepth_eq (es : List (Prod MapKey (Val A))) :
    mapMaxDepth es = deepest (es.map fun e => e.2.depth) := by
  induction es with
  | nil => rw [mapMaxDepth]; rfl
  | cons e es ih => obtain ⟨k, v⟩ := e; rw [mapMaxDepth, ih]; rfl

private theorem allWellFormed_iff (vs : List (Val A)) :
    AllWellFormed vs <-> forall v, v ∈ vs -> Kalyx.Spec.Value.WellFormed v := by
  induction vs with
  | nil => simp [AllWellFormed]
  | cons v vs ih => rw [AllWellFormed, ih, List.forall_mem_cons]

private theorem recordFieldsWF_iff (es : List (Prod String (Val A))) :
    RecordFieldsWF es <-> forall e, e ∈ es -> Kalyx.Spec.Value.WellFormed e.2 := by
  induction es with
  | nil => simp [RecordFieldsWF]
  | cons e es ih => obtain ⟨x, v⟩ := e; rw [RecordFieldsWF, ih, List.forall_mem_cons]

private theorem mapEntriesWF_iff (es : List (Prod MapKey (Val A))) :
    MapEntriesWF es <-> forall e, e ∈ es -> Kalyx.Spec.Value.WellFormed e.2 := by
  induction es with
  | nil => simp [MapEntriesWF]
  | cons e es ih => obtain ⟨k, v⟩ := e; rw [MapEntriesWF, ih, List.forall_mem_cons]

end Model

private theorem deepest_le {A : Type} {f g : A -> Nat} {xs : List A}
    (h : forall x, x ∈ xs -> f x <= g x) : deepest (xs.map f) <= deepest (xs.map g) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact max_le_max (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-! ## Names -/

private theorem utf8_length (s : String) : (utf8 s.toList).length = s.utf8ByteSize := by
  have h : (s.toList.flatMap String.utf8EncodeChar).toByteArray = s.toByteArray := by
    have h := String.toByteArray_ofList (l := s.toList)
    rw [String.ofList_toList] at h
    exact h.symm
  rw [utf8, List.length_map, <- List.size_toByteArray, h]
  rfl

private theorem bytes_length (x : Ident) : x.bytes.length = x.name.utf8ByteSize :=
  utf8_length x.name

private theorem validIdent_eq (s : String) : validIdent s = isIdentifier s := by
  have h (c : Char) : identChar c = (isAsciiAlphanum c || c == '_') := by
    simp only [identChar, identStart, isAsciiAlphanum, isAsciiAlpha, Kalyx.Spec.Value.isAsciiDigit]
    exact Bool.or_right_comm _ _ _
  simp only [validIdent, isIdentifier, funext h]
  rfl

/-! ## The value of the value model with the same structure -/

/-- The value that `toVal` gives, and the empty text when it gives none. -/
private def val (v : DataValue) : Val Part1Value :=
  v.toVal.getD (.text [])

private theorem mapM_parts {A B : Type} {f : A -> DataValue} {g : A -> Val Part1Value -> B}
    {xs : List A} {ys : List B} (h : (xs.mapM fun x => g x <$> (f x).toVal) = some ys) :
    ys = xs.map (fun x => g x (val (f x))) /\
      forall x, x ∈ xs -> (f x).toVal = some (val (f x)) := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ h => by cases h⟩
  | cons x xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.map_eq_map, Option.map_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, ⟨w, hw, rfl⟩, zs, hzs, rfl⟩ := h
    obtain ⟨rfl, hs⟩ := ih hzs
    have hv : (f x).toVal = some (val (f x)) := by rw [val, hw]; rfl
    have he : w = val (f x) := Option.some.inj (hw.symm.trans hv)
    exact ⟨by rw [he, List.map_cons], List.forall_mem_cons.mpr ⟨hv, hs⟩⟩

private theorem toVal_items (mk : List (Val Part1Value) -> Val Part1Value) {vs : List DataValue}
    {w : Val Part1Value} (h : mk <$> (vs.map DataValue.toVal).mapM id = some w) :
    w = mk (vs.map val) /\ forall v, v ∈ vs -> v.toVal = some (val v) := by
  obtain ⟨ws, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [List.mapM_map] at hs
  have h := mapM_parts (f := fun v => v) (g := fun _ w => w) (xs := vs) (ys := ws) (by
    simpa using hs)
  exact ⟨congrArg mk h.1, h.2⟩

private theorem toVal_entries {K K' : Type} (name : K -> K')
    (mk : List (Prod K' (Val Part1Value)) -> Val Part1Value) {es : List (Prod K DataValue)}
    {w : Val Part1Value} (h : mk <$> ((es.map fun e => (e.1, e.2.toVal)).mapM fun e =>
      Prod.mk (name e.1) <$> e.2) = some w) :
    w = mk (es.map fun e => (name e.1, val e.2)) /\
      forall e, e ∈ es -> e.2.toVal = some (val e.2) := by
  obtain ⟨fs, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [List.mapM_map] at hs
  have h := mapM_parts (f := Prod.snd) (g := fun e w => (name e.1, w)) hs
  exact ⟨congrArg mk h.1, h.2⟩

/-! ## Agreement -/

/-- Every atom has depth 0. -/
private def flatCond (M : Reval) : Cond where
  field := onAtoms fun a => a.depth M = 0

/-- What `keysAscend` asks of names and map keys. -/
private def ascendCond : Cond where
  names := ascending Ident.ltDec
  keys := ascending MapKey.ltDec

/-- What the value model says of `w` and the encoding of `v`. -/
private structure Agrees (M : Reval) (C : Costing Part1Value) (v : DataValue)
    (w : Val Part1Value) : Prop where
  cost : Kalyx.Spec.Value.cost C w = v.cost M
  depth_le : w.depth <= v.depth M
  depth_eq : (flatCond M).On v -> w.depth = v.depth M
  wellFormed : Kalyx.Spec.Value.WellFormed w <-> ascendCond.On v

/-- A container agrees when its parts do. `child` is the value of a part, `charged` adds
the cost of its key, and `keys` is the condition on the keys. -/
private theorem agrees_parts {M : Reval} {C : Costing Part1Value} {v : DataValue}
    {w : Val Part1Value} {A : Type} (parts : List A) (child : A -> DataValue)
    (charged : A -> Storage -> Storage) (keys : Prop)
    (hcv : v.cost M = storageAdd containerOverhead
      (storageSum (parts.map fun x => charged x ((child x).cost M))))
    (hcw : Kalyx.Spec.Value.cost C w = storageAdd containerOverhead
      (storageSum (parts.map fun x => charged x (Kalyx.Spec.Value.cost C (val (child x))))))
    (hdv : v.depth M = 1 + deepest (parts.map fun x => (child x).depth M))
    (hdw : w.depth = 1 + deepest (parts.map fun x => (val (child x)).depth))
    (hf : (flatCond M).On v -> forall x, x ∈ parts -> (flatCond M).On (child x))
    (hw : Kalyx.Spec.Value.WellFormed w <->
      keys /\ forall x, x ∈ parts -> Kalyx.Spec.Value.WellFormed (val (child x)))
    (hv : ascendCond.On v <-> keys /\ forall x, x ∈ parts -> ascendCond.On (child x))
    (ih : forall x, x ∈ parts -> Agrees M C (child x) (val (child x))) : Agrees M C v w where
  cost := by rw [hcw, hcv, List.map_congr_left fun x hx => by rw [(ih x hx).cost]]
  depth_le := by
    rw [hdw, hdv]; exact Nat.add_le_add_left (deepest_le fun x hx => (ih x hx).depth_le) 1
  depth_eq h := by
    rw [hdw, hdv, List.map_congr_left fun x hx => (ih x hx).depth_eq (hf h x hx)]
  wellFormed := by
    rw [hw, hv]; exact and_congr_right fun _ => forall₂_congr fun x hx => (ih x hx).wellFormed

private theorem agrees {M : Reval} {C : Costing Part1Value}
    (ha : forall a, C.atomCost a = a.cost M)
    (hk : forall k, C.mapKeyBytes k = MapKey.storedBytes k) (v : DataValue) :
    forall w, v.toVal = some w -> Agrees M C v w := by
  induction v using dataValue_induct with
  | atom a =>
    intro w h
    cases (show some (Val.atom a) = some w from h)
    exact ⟨ha a, Nat.zero_le _, fun h => ((on_atom _ a).mp h).symm,
      iff_of_true trivial ((on_atom _ a).mpr trivial)⟩
  | text chars =>
    intro w h
    cases (show some (Val.text chars) = some w from h)
    exact ⟨rfl, Nat.zero_le _, fun _ => rfl, iff_of_true trivial ((on_text _ chars).mpr trivial)⟩
  | list vs ih =>
    intro w h
    obtain ⟨rfl, hs⟩ := toVal_items .list ((fold_list _ vs).symm.trans h)
    exact agrees_parts vs (fun v => v) (fun _ c => c) True (cost_list M vs)
      (by rw [Kalyx.Spec.Value.cost, costList_eq, List.map_map]; rfl) (fold_list _ vs)
      (by rw [Val.depth, listMaxDepth_eq, List.map_map]; rfl) (on_list _ vs).mp
      (by rw [Kalyx.Spec.Value.WellFormed, allWellFormed_iff, List.forall_mem_map, true_and])
      ((on_list _ vs).trans (by rw [true_and])) fun v hv => ih v hv _ (hs v hv)
  | tuple vs ih =>
    intro w h
    obtain ⟨rfl, hs⟩ := toVal_items .tuple ((fold_tuple _ vs).symm.trans h)
    exact agrees_parts vs (fun v => v) (fun _ c => c) True (cost_tuple M vs)
      (by rw [Kalyx.Spec.Value.cost, costList_eq, List.map_map]; rfl) (fold_tuple _ vs)
      (by rw [Val.depth, listMaxDepth_eq, List.map_map]; rfl) (on_tuple _ vs).mp
      (by rw [Kalyx.Spec.Value.WellFormed, allWellFormed_iff, List.forall_mem_map, true_and])
      ((on_tuple _ vs).trans (by rw [true_and])) fun v hv => ih v hv _ (hs v hv)
  | record es ih =>
    intro w h
    obtain ⟨rfl, hs⟩ := toVal_entries Ident.name .record ((fold_record _ es).symm.trans h)
    refine agrees_parts es Prod.snd (fun e => storageAdd (keyExtra e.1.bytes.length))
      (ascending Ident.ltDec (es.map Prod.fst) = true) (cost_record M es) ?_
      ((fold_record _ es).trans (congrArg (fun ds => 1 + deepest ds) List.map_map))
      (by rw [Val.depth, recordMaxDepth_eq, List.map_map]; rfl)
      (fun h e he => (((on_record _ es).mp h).2 e he).2) ?_
      ((on_record _ es).trans (and_congr_right' (forall₂_congr fun _ _ => and_iff_right trivial)))
      fun e he => ih e he _ (hs e he)
    · rw [Kalyx.Spec.Value.cost, costRecord_eq, List.map_map]
      simp only [bytes_length]
      rfl
    · rw [Kalyx.Spec.Value.WellFormed]
      refine and_congr ?_ ((and_iff_right (List.forall_mem_map.mpr fun e _ =>
        (validIdent_eq e.1.name).symm.trans e.1.valid)).trans
          ((recordFieldsWF_iff _).trans List.forall_mem_map))
      rw [ascending, decide_eq_true_iff, List.map_map, List.pairwise_map, List.pairwise_map]
      simp only [ident_ltDec_iff]
      rfl
  | map es ih =>
    intro w h
    obtain ⟨rfl, hs⟩ := toVal_entries (fun k => k) .map ((fold_map _ es).symm.trans h)
    refine agrees_parts es Prod.snd (fun e => storageAdd (keyExtra (MapKey.storedBytes e.1)))
      (ascending MapKey.ltDec (es.map Prod.fst) = true) (cost_map M es) ?_
      ((fold_map _ es).trans (congrArg (fun ds => 1 + deepest ds) List.map_map))
      (by rw [Val.depth, mapMaxDepth_eq, List.map_map]; rfl)
      (fun h e he => (((on_map _ es).mp h).2 e he).2) ?_
      ((on_map _ es).trans (and_congr_right' (forall₂_congr fun _ _ =>
        and_iff_right fun _ _ => trivial))) fun e he => ih e he _ (hs e he)
    · rw [Kalyx.Spec.Value.cost, costMap_eq, List.map_map]
      simp only [hk]
      rfl
    · rw [Kalyx.Spec.Value.WellFormed]
      refine and_congr ?_ ((mapEntriesWF_iff _).trans List.forall_mem_map)
      rw [ascending, decide_eq_true_iff, List.map_map, List.pairwise_map, List.pairwise_map]
      simp only [mapKey_ltDec_iff]
      rfl
  | iterator root => intro w h; cases (fold_iterator _ root).symm.trans h
  | function f => intro w h; cases (fold_function _ f).symm.trans h
  | program t => intro w h; cases (fold_program _ t).symm.trans h
  | stream g => intro w h; cases (fold_stream _ g).symm.trans h

/-- The first condition of `CompositeCostAgreement`. -/
public theorem toVal_agrees (M : Reval) (C : Costing Part1Value) (v : DataValue)
    (w : Val Part1Value) (ha : forall a, C.atomCost a = a.cost M)
    (hk : forall k, C.mapKeyBytes k = MapKey.storedBytes k) (h : v.toVal = some w) :
    Kalyx.Spec.Value.cost C w = v.cost M /\ w.depth <= v.depth M /\
      ((forall a, List.Mem a v.atoms -> a.depth M = 0) -> w.depth = v.depth M) /\
      (Kalyx.Spec.Value.WellFormed w <-> v.keysAscend = true) :=
  have g := agrees ha hk v w h
  ⟨g.cost, g.depth_le, fun hf => g.depth_eq ⟨(on_default v).1, (forall_atoms _ v).mp hf⟩,
    g.wellFormed.trans (and_iff_left fun _ _ => trivial)⟩

/-- The second condition of `CompositeCostAgreement`. -/
public theorem exists_costing (M : Reval) : exists C : Costing Part1Value,
    (forall a, C.atomCost a = a.cost M) /\ forall k, C.mapKeyBytes k = MapKey.storedBytes k :=
  ⟨{ atomCost := fun a => a.cost M
     nodes_pos := fun a => (part1Value_cost_pos M a).1
     mapKeyBytes := MapKey.storedBytes
     text_key_bytes := fun s => (utf8Size_eq _).trans (utf8_length s) },
    fun _ => rfl, fun _ => rfl⟩

/-! ## Every well-formed value of the value model -/

mutual

/-- The third condition of `CompositeCostAgreement`. -/
public theorem exists_toVal : forall w : Val Part1Value,
    Kalyx.Spec.Value.WellFormed w -> exists v : DataValue, v.toVal = some w
  | .atom a, _ => ⟨.atom a, rfl⟩
  | .text chars, _ => ⟨.text chars, rfl⟩
  | .list ws, h => by
    rw [Kalyx.Spec.Value.WellFormed] at h
    obtain ⟨vs, hs⟩ := exists_items ws h
    exact ⟨.list vs, (fold_list _ vs).trans (congrArg (Val.list <$> .) hs)⟩
  | .tuple ws, h => by
    rw [Kalyx.Spec.Value.WellFormed] at h
    obtain ⟨vs, hs⟩ := exists_items ws h
    exact ⟨.tuple vs, (fold_tuple _ vs).trans (congrArg (Val.tuple <$> .) hs)⟩
  | .record fs, h => by
    rw [Kalyx.Spec.Value.WellFormed] at h
    obtain ⟨es, hs⟩ := exists_fields fs h.2.1 h.2.2
    exact ⟨.record es, (fold_record _ es).trans (congrArg (Val.record <$> .) hs)⟩
  | .map fs, h => by
    rw [Kalyx.Spec.Value.WellFormed] at h
    obtain ⟨es, hs⟩ := exists_entries fs h.2
    exact ⟨.map es, (fold_map _ es).trans (congrArg (Val.map <$> .) hs)⟩

private theorem exists_items : forall ws : List (Val Part1Value), AllWellFormed ws ->
    exists vs : List DataValue, (vs.map DataValue.toVal).mapM id = some ws
  | [], _ => ⟨[], rfl⟩
  | w :: ws, h => by
    rw [AllWellFormed] at h
    obtain ⟨v, hv⟩ := exists_toVal w h.1
    obtain ⟨vs, hs⟩ := exists_items ws h.2
    exact ⟨v :: vs, by rw [List.map_cons, List.mapM_cons, hs, id, hv]; rfl⟩

private theorem exists_fields : forall fs : List (Prod String (Val Part1Value)),
    (forall f, List.Mem f fs -> isIdentifier f.1 = true) -> RecordFieldsWF fs ->
      exists es : List (Prod Ident DataValue), ((es.map fun e => (e.1, e.2.toVal)).mapM fun e =>
        Prod.mk e.1.name <$> e.2) = some fs
  | [], _, _ => ⟨[], rfl⟩
  | (x, w) :: fs, hx, h => by
    rw [RecordFieldsWF] at h
    obtain ⟨v, hv⟩ := exists_toVal w h.1
    obtain ⟨es, hs⟩ := exists_fields fs (fun f hf => hx f (.tail _ hf)) h.2
    have hi := (validIdent_eq x).trans (hx (x, w) (.head _))
    exact ⟨(⟨x, hi⟩, v) :: es, by rw [List.map_cons, List.mapM_cons, hs, hv]; rfl⟩

private theorem exists_entries : forall fs : List (Prod MapKey (Val Part1Value)),
    MapEntriesWF fs -> exists es : List (Prod MapKey DataValue),
      ((es.map fun e => (e.1, e.2.toVal)).mapM fun e => Prod.mk e.1 <$> e.2) = some fs
  | [], _ => ⟨[], rfl⟩
  | (k, w) :: fs, h => by
    rw [MapEntriesWF] at h
    obtain ⟨v, hv⟩ := exists_toVal w h.1
    obtain ⟨es, hs⟩ := exists_entries fs h.2
    exact ⟨(k, v) :: es, by rw [List.map_cons, List.mapM_cons, hs, hv]; rfl⟩

end

/-! ## The cost of each kind -/

/-- The fourth condition of `CompositeCostAgreement`. -/
public theorem cost_kinds (M : Reval) :
    let container (cs : List Storage) := storageAdd containerOverhead (storageSum cs)
    let entry (key : Nat) (v : DataValue) := storageAdd (keyExtra key) (v.cost M)
    (forall chars, (DataValue.text chars).cost M = stringCost chars) /\
    (forall vs, (DataValue.list vs).cost M = container (vs.map fun v => v.cost M)) /\
    (forall vs, (DataValue.tuple vs).cost M = container (vs.map fun v => v.cost M)) /\
    (forall es, (DataValue.record es).cost M =
      container (es.map fun e => entry e.1.bytes.length e.2)) /\
    (forall es, (DataValue.map es).cost M =
      container (es.map fun e => entry (MapKey.storedBytes e.1) e.2)) /\
    (forall s, (DataValue.iterator (.leaf s)).cost M =
      container ((Stage.leaf s).own :: (s.held .list).map fun v => v.cost M)) /\
    (forall l r p, storageAdd containerOverhead ((DataValue.iterator (.zip l r p)).cost M) =
      storageAdd (storageAdd ((DataValue.iterator l).cost M) ((DataValue.iterator r).cost M))
        (storageSum ((Stage.zip l r p).own :: p.toList.map fun v => v.cost M))) /\
    (forall k s f, (DataValue.iterator (.apply k s f)).cost M =
      storageAdd ((DataValue.iterator s).cost M)
        (storageAdd (Stage.apply k s f).own ((DataValue.function f).cost M))) /\
    (forall t, (DataValue.program t).cost M = storageAdd containerOverhead t.cost) /\
    Forecast.never.bytes = 0 /\ Forecast.unknown.bytes = 0 := by
  dsimp only
  refine ⟨fun _ => rfl, cost_list M, cost_tuple M, cost_record M, cost_map M,
    fun s => (cost_iterator M _).trans (congrArg _ (treeCost_leaf M s)), fun l r p => ?_,
    fun k s f => ?_, cost_program M, rfl, rfl⟩
  · rw [cost_iterator, cost_iterator, cost_iterator, treeCost_zip, storageSum_cons,
      show (p.toList.map fun v => v.cost M) = p.toList.map (DataValue.cost M) from rfl]
    simp only [storageAdd]
    congr 1 <;> omega
  · rw [cost_iterator, cost_iterator, treeCost_apply]
    simp only [storageAdd, Nat.add_assoc]

end Kalyx.Proofs.Encoding.CompositeCosts
