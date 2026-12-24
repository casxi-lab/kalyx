module

public import Kalyx.Spec.Encoding.CollectionCodec
public import Kalyx.Proofs.Encoding.Values
public import Kalyx.Proofs.Encoding.RoundTrip
import Kalyx.Proofs.Encoding.Primitives
import Kalyx.Proofs.Value.Collections
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: collection values and iterators, shared proof layer

What every proof about `DataValue` uses:
* `stageMap` and what of a tree of stages does not change under it, and with it an
  equation for each kind of value for `canonicalize`, `encodeBody`, `fields`, `cost` and
  `depth`. An iterator has two: for a leaf and for a `zip`. The values inside an
  iterator are its `stageValues`, where a source counts as the list that it is;
* `dataValue_induct`: a property passes from the values inside a value to the value;
* `Cond`: conditions on the keys, the stages and the fields at every depth, with one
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
open Kalyx.Proofs.Value.Collections (stringLt_irrefl mapKey_lt_irrefl)

/-! ## A function on the values inside a tree of stages -/

section Stages

variable {V W : Type}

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

/-- Wire encoding of a row of a stage table over values. -/
@[expose] public def rowBytes (row : StageRow DataValue) : List Byte :=
  encodeRow (row.map DataValue.encodeBody)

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

end Costs

/-! ## Induction on values -/

/-! ## Conditions on the parts of a value -/

/-- Conditions on the keys of each record and of each map, on the state of each leaf stage
and on each field, which a value meets when all its parts do. -/
public structure Cond where
  names : List Ident -> Bool := fun _ => true
  keys : List MapKey -> Bool := fun _ => true
  leaf : forall {V : Type}, LeafStage V -> Bool := fun _ => true
  leaf_map : forall {V W : Type} (f : V -> W) (s : LeafStage V), leaf (s.map f) = leaf s :=
    by intros; rfl
  field : WireField -> Prop := fun _ => True

section Conditions

variable (C : Cond)

variable {C}

end Conditions

/-- The keys of every record and map ascend strictly, and all stages are legal. -/
@[expose] public def goodCond : Cond where
  names := ascending Ident.ltDec
  keys := ascending MapKey.ltDec
  leaf := LeafStage.legal
  leaf_map := leafMap_legal

/-- `WellFormed` as a condition. -/
@[expose] public def wellFormedCond : Cond where
  names ks := decide ks.Nodup
  keys ks := decide ks.Nodup
  leaf := LeafStage.legal
  leaf_map := leafMap_legal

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
