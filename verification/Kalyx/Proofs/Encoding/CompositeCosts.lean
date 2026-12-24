module

public import Kalyx.Statements.Encoding.Collections
import Kalyx.Proofs.Encoding.Values
import Kalyx.Proofs.Encoding.CompositeValues
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: the costs of collection values and those of the value model

* The sums, depths and conditions that the value model defines by recursion on the parts of a
  container, each as one over the list of its parts.
* A name has the same length in bytes on both sides, and `validIdent` and `isIdentifier` hold
  of the same names.
* `val`: when `toVal` gives a value for a container, it gives one for each part, and the first
  is made of these.
* `exists_costing` and `exists_toVal`: the second and the third condition of
  `CompositeCostAgreement`.

What the planned proofs still need belongs here.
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

/-- What `keysAscend` asks of names and map keys. -/
private def ascendCond : Cond where
  names := ascending Ident.ltDec
  keys := ascending MapKey.ltDec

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

end Kalyx.Proofs.Encoding.CompositeCosts
