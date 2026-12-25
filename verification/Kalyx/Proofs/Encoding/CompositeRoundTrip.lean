module

public import Kalyx.Statements.Encoding.Collections
public import Kalyx.Proofs.Encoding.CompositeValues
import Kalyx.Proofs.Encoding.Primitives
import Kalyx.Proofs.Encoding.Fields
import Kalyx.Proofs.Encoding.KeyOrder
import Kalyx.Proofs.Encoding.StageTables
import Kalyx.Proofs.Encoding.SyntaxCodec
import Kalyx.Proofs.Encoding.SyntaxTrees
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: round trip and unique spelling of composite values

* `decodeAt_encodeBody`: how `DataValue.decodeAt` reads the encoding of any plain value in
  front of any bytes;
* `decodeAt_spelling`: whatever `DataValue.decodeAt` reads is the encoding of what it
  gives. What it charges and which limits hold follow from the round trip;
* `decode_encodeBody`: the round trip of a whole input, with `decode_good` and
  `decode_refused` for one within the limits, and `decode_spelling` for the way back;
* `encodeBody_injective`: no two values share an encoding, by limits that are wide enough to
  read it back (`exists_wide`);
* the proofs of `CompositeRoundTripAndSoundness`, `CompositeInjectivityAndDigests` and
  `CompositeDepthBoundary`, and of what `MapKeyTagAndCanonicalOrder` says of decoding.
-/

namespace Kalyx.Proofs.Encoding.CompositeRoundTrip

open Kalyx.Spec.Fields (Storage)
open Kalyx.Spec.Value
  (Limits MapKey ValueKind compareString containerOverhead keyExtra storageAdd stringCost)
open Kalyx.Spec.Encoding
open Kalyx.Statements.Encoding
open Kalyx.Proofs.Encoding.Primitives
open Kalyx.Proofs.Encoding.Values
open Kalyx.Proofs.Encoding.RoundTrip
open Kalyx.Proofs.Encoding.Fields
open Kalyx.Proofs.Encoding.KeyOrder
open Kalyx.Proofs.Encoding.StageTables
open Kalyx.Proofs.Encoding.SyntaxTrees
open Kalyx.Proofs.Encoding.SyntaxCodec
open Kalyx.Proofs.Encoding.CompositeValues

-- See `Kalyx.Proofs.Encoding.SyntaxCodec`.
attribute [local irreducible] readCapped

/-! ## Tags and heads -/

private theorem isDataTag_not_reserved {tag : Byte} (h : isDataTag tag = true) :
    ReservedSlot.ofTag? tag = none := by
  dsimp only [Byte] at tag h ⊢
  unfold ReservedSlot.ofTag?
  split <;> first | rfl | exact absurd h (by decide)

private theorem isNestingTag_not_reserved {tag : Byte} (h : isNestingTag tag = true) :
    ReservedSlot.ofTag? tag = none := by
  dsimp only [Byte] at tag h ⊢
  unfold ReservedSlot.ofTag?
  split <;> first | rfl | exact absurd h (by decide)

/-- The tags of atoms are none of the nine kinds here. -/
private theorem atom_tag (a : Part1Value) : Ne a.tag 0x44 /\ isNestingTag a.tag = false /\
    Ne a.tag 0x4A /\ Ne a.tag 0x4B /\ Ne a.tag 0x4D := by
  have h : forall k : ValueKind, encodingPartOf k = .part1 -> Ne k.descriptor.tag 0x44 /\
      isNestingTag k.descriptor.tag = false /\ Ne k.descriptor.tag 0x4A /\
        Ne k.descriptor.tag 0x4B /\ Ne k.descriptor.tag 0x4D := by
    intro k; cases k <;> decide
  exact h a.kind (part1Value_part_and_tag a).1

public theorem encodeBody_eq_cons (v : DataValue) : exists bs, v.encodeBody = v.tag :: bs := by
  cases v with
  | atom a => exact ⟨(encodeBody a).tail, by simp only [encodeBody_atom]; rfl⟩
  | text chars => exact ⟨_, encodeBody_text chars⟩
  | list vs => exact ⟨_, encodeBody_list vs⟩
  | tuple vs => exact ⟨_, encodeBody_tuple vs⟩
  | record es => exact ⟨_, encodeBody_record es⟩
  | map es => exact ⟨_, encodeBody_map es⟩
  | iterator root => exact ⟨_, encodeBody_iterator root⟩
  | function f => exact ⟨_, encodeBody_function f⟩
  | program t => exact ⟨_, encodeBody_program t⟩
  | stream g => exact ⟨_, encodeBody_stream g⟩

public theorem tag_isDataTag (v : DataValue) : isDataTag v.tag = true := by
  have h (k : ValueKind) : isDataTag k.descriptor.tag = true := by cases k <;> decide
  exact h v.kind

/-- The head of a container or an iterator: its own cost, then the number of its parts. -/
public theorem decodeAt_parts (M : Reval) (W : WireLimits) (d : Nat) (b : Storage) {tag : Byte}
    (ht : isNestingTag tag = true) (parts : List (List Byte)) (rest : List Byte) :
    DataValue.decodeAt M W (d + 1) b (encodeParts tag parts ++ rest) =
      (charge containerOverhead b).bind fun b0 =>
        (readSize .nodes b0.nodes (encodeNat parts.length ++ (parts.flatten ++ rest))).bind
          fun pn => readParts M W (DataValue.decodeAt M W d) (d + 1) tag pn.1 b0 pn.2 := by
  have h4 : Ne tag 0x44 := fun h => by rw [h] at ht; exact absurd ht (by decide)
  simp only [encodeParts, List.cons_append, List.append_assoc]
  rw [DataValue.decodeAt.eq_def]
  simp only [isNestingTag_not_reserved ht, h4, ht, ite_true, ite_false]

/-- Without depth left, a container fails whatever follows its tag. -/
private theorem decodeAt_nesting_zero (M : Reval) (W : WireLimits) (b : Storage) {tag : Byte}
    (ht : isNestingTag tag = true) (bs : List Byte) :
    DataValue.decodeAt M W 0 b (tag :: bs) = .error (.resourceLimit .depth) := by
  have h4 : Ne tag 0x44 := fun h => by rw [h] at ht; exact absurd ht (by decide)
  rw [DataValue.decodeAt.eq_def]
  simp only [isNestingTag_not_reserved ht, h4, ht, ite_true, ite_false]

/-- The values inside a row of a tree are values inside the tree. -/
private theorem mem_stageValues (root : Stage DataValue) (base : Nat) (row : StageRow DataValue)
    (h : row ∈ root.rows base) :
    forall v, v ∈ row.held .list .function -> v ∈ stageValues root := by
  induction root generalizing base with
  | leaf s => rw [stageValues_leaf]; cases List.mem_singleton.mp h; exact fun _ hv => hv
  | zip l r p ihl ihr =>
    intro v hv
    simp only [Stage.rows, List.mem_append, List.mem_singleton] at h
    simp only [stageValues_zip, List.mem_append]
    rcases h with (h | h) | rfl
    · exact .inl (.inl (ihl _ h v hv))
    · exact .inl (.inr (ihr _ h v hv))
    · exact .inr hv
  | apply k s f ih =>
    intro v hv
    simp only [Stage.rows, List.mem_append, List.mem_singleton] at h
    rw [stageValues_apply, List.mem_append]
    rcases h with h | rfl
    · exact .inl (ih _ h v hv)
    · exact .inr hv

/-- What `decode` checks before the body. -/
public theorem decode_cons (M : Reval) (T : CommandTable) (L : Limits) {tag : Byte}
    (h : isDataTag tag = true) (rest : List Byte) :
    DataValue.decode M T L (version :: tag :: rest) =
      (need (rest.length + 2 <= L.maxInputBytes) (.resourceLimit .inputBytes)).bind fun _ =>
        DataValue.decodeBody M T L (tag :: rest) := by
  rw [DataValue.decode, need_pos rfl, ok_bind]
  simp only [isDataTag_not_reserved h, need_pos h, ok_bind]

/-- Rows are read one after the other. -/
public theorem readStages_add (M : Reval) (W : WireLimits) (read : Reader DataValue)
    (depth m n : Nat) (stack : List (Stage DataValue)) (b : Storage) (bs : List Byte) :
    readStages M W read depth (m + n) stack b bs =
      (readStages M W read depth m stack b bs).bind fun p =>
        readStages M W read depth n p.1 p.2.1 p.2.2 := by
  induction m generalizing stack b bs with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add, readStages, readStages, dec_bind_assoc]
    refine congrArg _ (funext fun p => ?_)
    split
    · rfl
    · rfl
    · simp only [dec_bind_assoc, ih]

/-! ## Reading an encoding back -/

/-- How the encoding of a plain value reads back in front of any bytes, within any depth
that the limits allow. -/
@[expose] public def ReadsBack (M : Reval) (W : WireLimits) (v : DataValue) : Prop :=
  forall d, d <= W.maxDepth -> forall (b : Storage) (rest : List Byte),
    ReadsPart (DataValue.decodeAt M W d b (v.encodeBody ++ rest)) (Good v) (Checks M W v)
      (v.depth M <= d) v (v.cost M) b rest

section Kinds

variable {M : Reval} {W : WireLimits}

private theorem readsBack_atom (a : Part1Value) (hcan : a.Canonical) :
    ReadsBack M W (.atom a) := by
  intro d hd b rest
  have he : DataValue.decodeAt M W d b (encodeBody a ++ rest) =
      (decodeValue M W b (encodeBody a ++ rest)).bind fun p =>
        (need (p.1.depth M <= d) (.resourceLimit .depth)).map fun _ => (.atom p.1, p.2) := by
    change DataValue.decodeAt M W d b (a.tag :: ((encodeBody a).tail ++ rest)) = _
    rw [DataValue.decodeAt.eq_def]
    simp only [part1Value_tag_not_reserved a, atom_tag a, ite_false]
    rfl
  refine readsPart_congr (good := True) (checks := FieldFits M W (.atom a))
    (shallow := a.depth M <= d) (c := a.cost M) ?_
      (iff_of_true trivial ((on_atom goodCond a).mpr trivial)) (on_atom (checksCond M W) a).symm
        Iff.rfl rfl
  rw [encodeBody_atom, he]
  have h := decodeValue_fitsOrLimit M W b a hcan rest
  rw [classFits_eq_true_iff, checkClassFits_eq_none_iff] at h
  by_cases hf : FieldFits M W (.atom a) /\ BudgetLe (a.cost M) b
  · by_cases hw : a.depth M <= W.maxDepth
    · rw [h.1 ⟨⟨hf.1.1, hw⟩, hf.1.2, hf.2⟩, ok_bind]
      by_cases hs : a.depth M <= d
      · rw [need_pos hs]; exact ⟨rfl, trivial, hf, hs⟩
      · rw [need_neg hs]; exact Or.inl ⟨rfl, hs⟩
    · rw [decodeValue_depth M W b a hcan rest hf.1.1 hf.2.1 (Nat.lt_of_not_le hw)]
      exact Or.inl ⟨rfl, fun h => hw (Nat.le_trans h hd)⟩
  · obtain ⟨f, hr⟩ := h.2 fun h => hf ⟨⟨h.1.1, h.2.1⟩, h.2.2⟩
    rw [hr]; exact Or.inr hf

private theorem readsBack_text (chars : List Char) : ReadsBack M W (.text chars) := by
  intro d _ b rest
  have he : DataValue.decodeAt M W d b ((DataValue.text chars).encodeBody ++ rest) =
      (decodeText W.maxInputBytes (encodeText chars ++ rest)).bind fun p =>
        (charge (stringCost p.1) b).map fun b1 => (.text p.1, b1, p.2) := by
    rw [encodeBody_text, List.cons_append, DataValue.decodeAt.eq_def]; rfl
  rw [he]
  refine reads_congr (reads_bind (reads_of_fitsOrLimit
      (decodeText_fitsOrLimit W.maxInputBytes chars rest)) fun _ _ _ =>
    reads_map (fun b1 => (DataValue.text chars, b1, rest))
      (reads_of_fitsOrLimit (charge_fitsOrLimit (stringCost chars) b)))
    (iff_of_true ⟨trivial, trivial⟩ ((on_text goodCond chars).mpr trivial))
    (and_congr_left' ?_) (iff_of_true ⟨trivial, trivial⟩ (Nat.zero_le d))
  rw [<- utf8Size_eq]
  exact (on_text (checksCond M W) chars).symm

/-- A number of parts reads back when the parts that follow it cost a node each. -/
private theorem readsPart_count {A : Type} {n : Nat} {bs : List Byte} {c b : Storage}
    {k : Prod Nat (List Byte) -> Dec (Prod A (Prod Storage (List Byte)))} {a : A}
    {good checks shallow : Prop} {rest : List Byte} (hn : n <= c.nodes)
    (h : ReadsPart (k (n, bs)) good checks shallow a c b rest) :
    ReadsPart ((readSize .nodes b.nodes (encodeNat n ++ bs)).bind k) good checks shallow a c b
      rest :=
  reads_congr (readsPart_bind_free (reads_of_fitsOrLimit (readSize_fitsOrLimit .nodes _ n bs))
    fun _ _ _ => h) (iff_of_eq (true_and _))
    ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨Nat.le_trans hn h.2.1, h.1⟩, h.2⟩⟩ (iff_of_eq (true_and _))

/-- A container or an iterator reads back when its parts do in the budget behind its own
cost. -/
private theorem readsBack_parts {tag : Byte} (ht : isNestingTag tag = true) {v : DataValue}
    {parts : List (List Byte)} {c : Storage} {shallow : Nat -> Prop}
    (hb : v.encodeBody = encodeParts tag parts) (hc : v.cost M = storageAdd containerOverhead c)
    (hn : parts.length <= c.nodes) (hs : forall d, v.depth M <= d <-> 1 <= d /\ shallow (d - 1))
    (h : forall d, d <= W.maxDepth -> forall (b : Storage) (rest : List Byte),
      ReadsPart (readParts M W (DataValue.decodeAt M W d) (d + 1) tag parts.length b
        (parts.flatten ++ rest)) (Good v) (Checks M W v) (shallow d) v c b rest) :
    ReadsBack M W v := by
  intro d hd b rest
  rw [hb, hc]
  cases d with
  | zero =>
    simp only [encodeParts, List.cons_append]
    rw [decodeAt_nesting_zero M W b ht]
    exact Or.inl ⟨rfl, fun h => absurd ((hs 0).mp h).1 (by decide)⟩
  | succ d =>
    rw [decodeAt_parts M W d b ht]
    refine readsPart_charge fun _ => readsPart_count hn (reads_congr
      (h d (Nat.le_of_succ_le hd) _ rest) Iff.rfl Iff.rfl ?_)
    rw [hs]; simp

/-- Lists and tuples. -/
private theorem readsBack_items {tag : Byte} (ht : isNestingTag tag = true)
    {mk : List DataValue -> DataValue} {vs : List DataValue}
    (hr : forall read depth n b bs, readParts M W read depth tag n b bs =
      (readMany read n b bs).map fun p => (mk p.1, p.2))
    (hb : (mk vs).encodeBody = encodeParts tag (vs.map DataValue.encodeBody))
    (hc : (mk vs).cost M =
      storageAdd containerOverhead (storageSum (vs.map (DataValue.cost M))))
    (hs : forall d, (mk vs).depth M <= d <-> 1 <= d /\ forall v, v ∈ vs -> v.depth M + 1 <= d)
    (hg : Good (mk vs) <-> forall v, v ∈ vs -> Good v)
    (hf : Checks M W (mk vs) <-> forall v, v ∈ vs -> Checks M W v)
    (ih : forall v, v ∈ vs -> ReadsBack M W v) : ReadsBack M W (mk vs) := by
  refine readsBack_parts (shallow := fun d => forall v, v ∈ vs -> v.depth M <= d) ht hb hc ?_ ?_ ?_
  · rw [List.length_map, <- List.length_map (DataValue.cost M)]
    exact length_le_storageSum (List.forall_mem_map.mpr fun v _ => (cost_pos M v).1)
  · intro d
    rw [hs]
    exact and_congr_right fun h1 => forall₂_congr fun v _ => by omega
  · intro d hd b rest
    rw [hr, List.length_map, <- List.flatMap_def]
    exact reads_congr (readsPart_map mk (readMany_reads vs (fun v hv => ih v hv d hd) b rest))
      hg.symm (and_congr_left' hf.symm) Iff.rfl

/-- Whether keys go on in strictly ascending order behind the one before them, if any. -/
public def goesOn {K : Type} (lt : K -> K -> Bool) : Option K -> List K -> Prop
  | _, [] => True
  | before, k :: ks => before.all (fun j => lt j k) = true /\ goesOn lt (some k) ks

public theorem goesOn_iff {K : Type} {lt : K -> K -> Bool}
    (htrans : forall i j k, lt i j = true -> lt j k = true -> lt i k = true) (ks : List K)
    (before : Option K) : goesOn lt before ks <->
      (forall j, before = some j -> forall k, k ∈ ks -> lt j k = true) /\
        ascending lt ks = true := by
  induction ks generalizing before with
  | nil => simp [goesOn, ascending]
  | cons k ks ih =>
    rw [goesOn, ih, ascending, ascending, decide_eq_true_iff, decide_eq_true_iff,
      List.pairwise_cons]
    cases before with
    | none => simp
    | some j =>
      simp only [Option.all_some, Option.some.injEq, forall_eq', List.forall_mem_cons]
      exact ⟨fun h => ⟨⟨h.1, fun i hi => htrans _ _ _ h.1 (h.2.1 i hi)⟩, h.2⟩,
        fun h => ⟨h.1.1, h.2⟩⟩

public theorem readEntries_reads {K : Type} {readKey : List Byte -> Dec (Prod K (List Byte))}
    {encKey : K -> List Byte} {keyChecks : K -> Prop} {lt : K -> K -> Bool} {bytes : K -> Nat}
    {read : Reader DataValue} {d : Nat}
    (hkey : forall k rest, Reads (readKey (encKey k ++ rest)) True (keyChecks k) True (k, rest))
    (es : List (Prod K DataValue)) (h : forall e, e ∈ es -> forall b rest,
      ReadsPart (read b (e.2.encodeBody ++ rest)) (Good e.2) (Checks M W e.2) (e.2.depth M <= d)
        e.2 (e.2.cost M) b rest) (before : Option K) (b : Storage) (rest : List Byte) :
    ReadsPart (readEntries readKey lt bytes read before es.length b
        ((es.flatMap fun e => encKey e.1 ++ e.2.encodeBody) ++ rest))
      (goesOn lt before (es.map Prod.fst) /\ forall e, e ∈ es -> Good e.2)
      (forall e, e ∈ es -> keyChecks e.1 /\ Checks M W e.2)
      (forall e, e ∈ es -> e.2.depth M <= d) es
      (storageSum (es.map fun e => storageAdd (keyExtra (bytes e.1)) (e.2.cost M))) b rest := by
  induction es generalizing before b with
  | nil =>
    exact reads_congr (readsPart_ok [] b rest) (by simp [goesOn]) (and_congr_left' (by simp))
      (by simp)
  | cons e es ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.length_cons, List.forall_mem_cons,
      List.map_cons, goesOn, storageSum_cons, storageAdd_assoc]
    refine reads_congr (readsPart_bind_free (hkey e.1 _) fun _ _ _ =>
      readsPart_bind_free (reads_need _) fun _ _ _ => readsPart_charge fun _ =>
        readsPart_bind (h e List.mem_cons_self _ _) fun _ _ _ _ => readsPart_map (e :: .)
          (ih (fun e he => h e (List.mem_cons_of_mem _ he)) _ _)) ?_ (and_congr_left' ?_) ?_
    · exact ⟨fun h => ⟨⟨h.2.1, h.2.2.2.1⟩, h.2.2.1, h.2.2.2.2⟩,
        fun h => ⟨trivial, h.1.1, h.2.1, h.1.2, h.2.2⟩⟩
    · exact ⟨fun h => ⟨⟨h.1, h.2.2.1⟩, h.2.2.2⟩, fun h => ⟨h.1.1, trivial, h.1.2, h.2⟩⟩
    · exact ⟨fun h => h.2.2, fun h => ⟨trivial, trivial, h⟩⟩

/-- Records and maps. -/
private theorem readsBack_entries {K : Type} {tag : Byte} (ht : isNestingTag tag = true)
    {mk : List (Prod K DataValue) -> DataValue} {es : List (Prod K DataValue)}
    {readKey : List Byte -> Dec (Prod K (List Byte))} {encKey : K -> List Byte}
    {keyChecks : K -> Prop} {lt : K -> K -> Bool} {bytes : K -> Nat}
    (hr : forall read depth n b bs, readParts M W read depth tag n b bs =
      (readEntries readKey lt bytes read none n b bs).map fun p => (mk p.1, p.2))
    (hkey : forall k rest, Reads (readKey (encKey k ++ rest)) True (keyChecks k) True (k, rest))
    (htrans : forall i j k, lt i j = true -> lt j k = true -> lt i k = true)
    (hb : (mk es).encodeBody = encodeParts tag (es.map fun e => encKey e.1 ++ e.2.encodeBody))
    (hc : (mk es).cost M = storageAdd containerOverhead
      (storageSum (es.map fun e => storageAdd (keyExtra (bytes e.1)) (e.2.cost M))))
    (hs : forall d, (mk es).depth M <= d <-> 1 <= d /\ forall e, e ∈ es -> e.2.depth M + 1 <= d)
    (hg : Good (mk es) <-> ascending lt (es.map Prod.fst) = true /\ forall e, e ∈ es -> Good e.2)
    (hf : Checks M W (mk es) <-> forall e, e ∈ es -> keyChecks e.1 /\ Checks M W e.2)
    (ih : forall e, e ∈ es -> ReadsBack M W e.2) : ReadsBack M W (mk es) := by
  refine readsBack_parts (shallow := fun d => forall e, e ∈ es -> e.2.depth M <= d) ht hb hc
    ?_ ?_ ?_
  · rw [List.length_map, <- List.length_map (as := es)]
    exact length_le_storageSum (List.forall_mem_map.mpr fun e _ =>
      Nat.le_trans (cost_pos M e.2).1 (Nat.le_add_left _ _))
  · intro d
    rw [hs]
    exact and_congr_right fun h1 => forall₂_congr fun v _ => by omega
  · intro d hd b rest
    rw [hr, List.length_map, <- List.flatMap_def]
    refine reads_congr (readsPart_map mk (readEntries_reads hkey es (fun e he => ih e he d hd)
      none b rest)) (.trans ?_ hg.symm) (and_congr_left' hf.symm) Iff.rfl
    rw [goesOn_iff htrans]
    simp

end Kinds

/-! ### Rows of a stage table -/

/-- The values inside a row are plain, and an enumeration in it spells its positions. -/
@[expose] public def PlainRow (row : StageRow DataValue) : Prop :=
  (match row with
    | .leaf s => s.spelled = true
    | .zip .. | .apply .. => True) /\ forall v, v ∈ row.held .list .function -> Plain v

/-- The integers of a row and the values inside it pass their limits. -/
@[expose] public def ChecksRow (M : Reval) (W : WireLimits) (row : StageRow DataValue) : Prop :=
  (match row with
    | .leaf s => forall z, z ∈ s.numbers -> z.natAbs.size <= W.maxIntegerBits
    | .zip .. | .apply .. => True) /\ forall v, v ∈ row.held .list .function -> Checks M W v

/-- The cost of the values inside a row. -/
@[expose] public def heldCost (M : Reval) (row : StageRow DataValue) : Storage :=
  storageSum ((row.held .list .function).map (DataValue.cost M))

/-- What reading a row behind `before` others checks itself, which is less than that the
stage is legal. -/
private def RowBounds (before : Nat) : StageRow DataValue -> Prop
  | .leaf (.cursor items index) => index <= items.length
  | .leaf (.enumeration kind sources k ps _) => k <= kind.maxChosen sources /\
      List.Forall₂ (fun p n => p <= n) ps ((kind.axes sources k).map List.length)
  | .zip l r _ => l <= before /\ r <= before
  | .apply _ i _ => i <= before
  | _ => True

section Rows

variable {M : Reval} {W : WireLimits}

private theorem readSource_reads {read : Reader DataValue} {xs : List DataValue}
    {good checks shallow : Prop} {c b : Storage} {rest : List Byte}
    (h : ReadsPart (read b ((DataValue.list xs).encodeBody ++ rest)) good checks shallow
      (.list xs) c b rest) :
    ReadsPart (readSource read b ((DataValue.list xs).encodeBody ++ rest)) good checks shallow
      xs c b rest := by
  have he : readSource read b ((DataValue.list xs).encodeBody ++ rest) =
      (read b ((DataValue.list xs).encodeBody ++ rest)).bind fun p =>
        match p.1 with
        | .list items => .ok (items, p.2)
        | _ => .error .invalid := by
    rw [encodeBody_list]; rfl
  rw [he]
  exact reads_congr (readsPart_bind_end h fun _ _ _ _ => reads_ok _) (and_iff_left trivial)
    (and_congr_left' (and_iff_left trivial)) (and_iff_left trivial)

private theorem readPositions_reads (lengths ps : List Nat) (h : ps.length = lengths.length)
    (rest : List Byte) : Reads (readPositions lengths (ps.flatMap encodeNat ++ rest))
      (List.Forall₂ (fun p n => p <= n) ps lengths) True True (ps, rest) := by
  induction lengths generalizing ps with
  | nil =>
    cases List.length_eq_zero_iff.mp h
    exact reads_congr (reads_ok _) (iff_of_true trivial .nil) Iff.rfl Iff.rfl
  | cons n lengths ih => cases ps with
    | nil => cases h
    | cons p ps =>
      rw [List.flatMap_cons, List.append_assoc, readPositions]
      refine reads_congr (reads_bind (reads_readField n p _) fun _ _ _ =>
        reads_map (fun q : Prod (List Nat) (List Byte) => (p :: q.1, q.2))
          (ih ps (Nat.succ.inj h))) ?_ (by simp) (by simp)
      exact ⟨fun h => .cons h.1 h.2, fun h => by cases h with | cons h1 h2 => exact ⟨h1, h2⟩⟩

private theorem readEnumeration_reads (kind : EnumKind) (sources : List (List DataValue))
    (k : Nat) (ps : List Nat) (done : Bool) (hp : ps.length = (kind.axes sources k).length)
    (hs : forall s, s ∈ sources -> ReadsBack M W (.list s)) (d : Nat) (hd : d <= W.maxDepth)
    (b : Storage) (rest : List Byte) :
    ReadsPart (readEnumeration (DataValue.decodeAt M W d) b (kind.byte ::
        (encodeNat sources.length ++ ((sources.flatMap fun s => (DataValue.list s).encodeBody) ++
          (encodeNat k ++ (ps.flatMap encodeNat ++ flagByte done :: rest))))))
      ((k <= kind.maxChosen sources /\
          List.Forall₂ (fun p n => p <= n) ps ((kind.axes sources k).map List.length)) /\
        forall s, s ∈ sources -> Good (.list s))
      (forall s, s ∈ sources -> Checks M W (.list s))
      (forall s, s ∈ sources -> (DataValue.list s).depth M <= d)
      (.enumeration kind sources k ps done)
      (storageSum (sources.map fun s => (DataValue.list s).cost M)) b rest := by
  refine reads_congr (readsPart_bind_free (reads_enumKind kind _) fun _ _ _ =>
    readsPart_bind_free (reads_of_fitsOrLimit
        (readSize_fitsOrLimit .nodes b.nodes sources.length _)) fun _ _ _ =>
      readsPart_bind_end (readMany_reads sources (fun s h b rest =>
          readSource_reads (hs s h d hd b rest)) b _) fun _ _ _ _ =>
        reads_bind (reads_readField _ k _) fun _ _ _ =>
          reads_bind (readPositions_reads _ ps (by rw [hp, List.length_map]) _) fun _ _ _ =>
            reads_map (fun p : Prod Bool (List Byte) =>
                (LeafStage.enumeration kind sources k ps p.1,
                  storageSub b (storageSum (sources.map fun s => (DataValue.list s).cost M)), p.2))
              (reads_flag done rest)) ?_ ?_ ?_
  · exact ⟨fun h => ⟨⟨h.2.2.2.1, h.2.2.2.2.1⟩, h.2.2.1⟩,
      fun h => ⟨trivial, trivial, h.2, h.1.1, h.1.2, trivial⟩⟩
  · refine ⟨fun h => ⟨h.1.2.2.1, h.2⟩,
      fun h => ⟨⟨trivial, ?_, h.1, trivial, trivial, trivial⟩, h.2⟩⟩
    refine Nat.le_trans ?_ h.2.1
    rw [<- List.length_map (as := sources)]
    exact length_le_storageSum (List.forall_mem_map.mpr fun s _ => (cost_pos M (.list s)).1)
  · exact ⟨fun h => h.2.2.1, fun h => ⟨trivial, trivial, h, trivial, trivial, trivial⟩⟩

private theorem readApply_reads {read : Reader DataValue} (kind : ApplyKind) (before i : Nat)
    {f : Func DataValue} {good checks shallow : Prop} {c b : Storage} {rest : List Byte}
    (h : ReadsPart (read b ((DataValue.function f).encodeBody ++ rest)) good checks shallow
      (.function f) c b rest) :
    ReadsPart (readApply read kind before b (encodeNat i ++ (functionBytes f ++ rest)))
      (i <= before /\ good) checks shallow (.apply kind i f) c b rest := by
  rw [encodeBody_function, List.cons_append] at h
  exact reads_congr (readsPart_bind_free (reads_readField before i _) fun _ _ _ =>
    readsPart_bind_end h fun _ _ _ _ => reads_ok _) (by simp) (by simp) (by simp)

private theorem readRow_reads (before : Nat) (row : StageRow DataValue) (hrow : PlainRow row)
    (hv : forall v, v ∈ row.held .list .function -> ReadsBack M W v) (d : Nat)
    (hd : d <= W.maxDepth) (b : Storage) (rest : List Byte) :
    ReadsPart (readRow W (DataValue.decodeAt M W d) before b (rowBytes row ++ rest))
      (RowBounds before row /\ forall v, v ∈ row.held .list .function -> Good v) (ChecksRow M W row)
      (forall v, v ∈ row.held .list .function -> v.depth M <= d) row (heldCost M row) b rest := by
  have int (z : Int) (rest : List Byte) := reads_of_fitsOrLimit
    (decodeInt_fitsOrLimit W.maxIntegerBits false z (fun h => by cases h) rest)
  have one (v : DataValue) : storageSum ([v].map (DataValue.cost M)) = v.cost M :=
    storageAdd_zero_right _
  cases row with
  | leaf s =>
    rw [rowBytes_leaf]
    cases s with
    | cursor items index =>
      have h := hv (.list items) List.mem_cons_self d hd b (encodeNat index ++ rest)
      simp only [List.cons_append, List.append_assoc]
      refine reads_congr (readsPart_bind_end (readSource_reads h) fun _ _ _ _ =>
        reads_map (fun p : Prod Nat (List Byte) =>
          (StageRow.leaf (LeafStage.cursor items p.1), storageSub b (heldCost M _), p.2))
            (reads_readField items.length index rest)) ?_ ?_ ?_
      · simp [RowBounds, StageRow.held, LeafStage.held, and_comm]
      · simp [ChecksRow, StageRow.held, LeafStage.held, LeafStage.numbers, heldCost]
      · simp [StageRow.held, LeafStage.held]
    | range next stop step =>
      simp only [List.cons_append, List.append_assoc]
      refine readsPart_free (reads_congr (reads_bind (int next _) fun _ _ _ =>
        reads_bind (int stop _) fun _ _ _ => reads_map (fun p : Prod Int (List Byte) =>
          (StageRow.leaf (LeafStage.range next stop p.1), b, p.2)) (int step rest)) ?_ ?_ ?_)
      · simp [RowBounds, StageRow.held, LeafStage.held]
      · simp [ChecksRow, StageRow.held, LeafStage.held, LeafStage.numbers]
      · simp [StageRow.held, LeafStage.held]
    | count next step =>
      simp only [List.cons_append, List.append_assoc]
      refine readsPart_free (reads_congr (reads_bind (int next _) fun _ _ _ =>
        reads_map (fun p : Prod Int (List Byte) =>
          (StageRow.leaf (LeafStage.count next p.1), b, p.2)) (int step rest)) ?_ ?_ ?_)
      · simp [RowBounds, StageRow.held, LeafStage.held]
      · simp [ChecksRow, StageRow.held, LeafStage.held, LeafStage.numbers]
      · simp [StageRow.held, LeafStage.held]
    | enumeration kind sources k ps done =>
      have h := readsPart_map StageRow.leaf (readEnumeration_reads kind sources k ps done
        (beq_iff_eq.mp hrow.1) (fun s hs => hv _ (List.mem_map_of_mem hs)) d hd b rest)
      simp only [List.cons_append, List.append_assoc, List.flatMap_map, List.nil_append]
      rw [show heldCost M _ = storageSum (sources.map fun s => (DataValue.list s).cost M) from
        congrArg storageSum List.map_map]
      refine reads_congr h ?_ (and_congr_left' ?_) ?_
      · simp [RowBounds, StageRow.held, LeafStage.held]
      · simp [ChecksRow, StageRow.held, LeafStage.held, LeafStage.numbers]
      · simp [StageRow.held, LeafStage.held]
    | repeats v =>
      have h := readsPart_map (fun v => StageRow.leaf (LeafStage.repeats v))
        (hv v List.mem_cons_self d hd b rest)
      rw [show heldCost M (.leaf (.repeats v)) = v.cost M from one v]
      refine reads_congr h ?_ (and_congr_left' ?_) ?_
      · simp [RowBounds, StageRow.held, LeafStage.held]
      · simp [ChecksRow, StageRow.held, LeafStage.held, LeafStage.numbers]
      · simp [StageRow.held, LeafStage.held]
  | zip l r p =>
    rw [rowBytes_zip]
    cases p with
    | none =>
      simp only [List.cons_append, List.append_assoc, List.nil_append]
      refine readsPart_free (reads_congr (reads_bind (reads_readField before l _) fun _ _ _ =>
        reads_bind (reads_readField before r _) fun _ _ _ =>
          reads_bind (reads_flag false rest) fun _ _ _ =>
            reads_ok (StageRow.zip l r none, b, rest)) ?_ ?_ ?_)
      · simp [RowBounds, StageRow.held]
      · simp [ChecksRow, StageRow.held]
      · simp [StageRow.held]
    | some v =>
      simp only [List.cons_append, List.append_assoc]
      rw [show heldCost M (.zip l r (some v)) = v.cost M from one v]
      refine reads_congr (readsPart_bind_free (reads_readField before l _) fun _ _ _ =>
        readsPart_bind_free (reads_readField before r _) fun _ _ _ =>
          readsPart_bind_free (reads_flag true _) fun _ _ _ =>
            readsPart_map (fun v => StageRow.zip l r (some v))
              (hv v List.mem_cons_self d hd b rest)) ?_ (and_congr_left' ?_) ?_
      · simp [RowBounds, StageRow.held, and_assoc]
      · simp [ChecksRow, StageRow.held]
      · simp [StageRow.held]
  | apply kind i f =>
    have h := readApply_reads kind before i (hv (.function f) List.mem_cons_self d hd b rest)
    rw [rowBytes_apply, show heldCost M (.apply kind i f) = _ from one (.function f),
      List.cons_append, List.cons_append, List.append_assoc]
    refine readsPart_congr (r := readRow W _ before b _) (by cases kind <;> exact h) ?_ ?_ ?_ rfl
    · simp [RowBounds, StageRow.held]
    · simp [ChecksRow, StageRow.held]
    · simp [StageRow.held]

/-- A row that completes a legal tree passes what reading it checks. -/
private theorem rowBounds_of_legal {stack below : List (Stage DataValue)}
    {row : StageRow DataValue} {root : Stage DataValue}
    (h : pushRow stack row = some (root :: below)) (hl : root.rootLegal = true) :
    RowBounds (rowsOf stack) row := by
  cases row with
  | leaf s =>
    cases h
    cases s with
    | cursor items index =>
      have h : index <= items.length := of_decide_eq_true hl
      exact h
    | enumeration kind sources k ps done =>
      simp only [Stage.rootLegal, LeafStage.legal, Bool.and_eq_true, decide_eq_true_eq] at hl
      exact ⟨hl.1.1.2, (admits_bounds kind hl.1.2).2.imp fun _ _ => Nat.le_of_lt⟩
    | _ => trivial
  | zip l r p =>
    match stack, h with
    | [], h => cases h
    | [_], h => cases h
    | right :: left :: stack, h =>
      simp only [pushRow] at h
      split at h
      · next hc =>
        have hle : rowsOf (left :: stack) <= rowsOf (right :: left :: stack) := by simp [rowsOf]
        exact ⟨by omega, by omega⟩
      · cases h
  | apply k i f =>
    match stack, h with
    | [], h => cases h
    | _ :: _, h =>
      simp only [pushRow] at h
      split at h
      · next hc => exact Nat.le_of_succ_le (Nat.le_of_eq hc)
      · cases h

/-- The tree that a row completes has the values of the row at its root. -/
private theorem depth_of_pushRow {stack below : List (Stage DataValue)}
    {row : StageRow DataValue} {root : Stage DataValue} {d : Nat}
    (h : pushRow stack row = some (root :: below))
    (hd : (DataValue.iterator root).depth M <= d + 1) :
    forall v, v ∈ row.held .list .function -> v.depth M <= d := by
  cases row with
  | leaf s =>
    cases h
    exact fun v hv => Nat.le_of_succ_le_succ (((depth_leaf M s _).mp hd).2 v hv)
  | zip l r p =>
    match stack, h with
    | [], h => cases h
    | [_], h => cases h
    | right :: left :: stack, h =>
      simp only [pushRow] at h
      split at h
      · cases h
        exact fun v hv => Nat.le_of_succ_le_succ (((depth_zip M left right p _).mp hd).2.2.2 v hv)
      · cases h
  | apply k i f =>
    match stack, h with
    | [], h => cases h
    | s :: _, h =>
      simp only [pushRow] at h
      split at h
      · cases h
        exact List.forall_mem_singleton.mpr
          (Nat.le_of_succ_le_succ ((depth_apply M k s f _).mp hd).2.2)
      · cases h

/-- How one row reads back onto any stack. When it completes a tree, that tree must be
legal; when it completes none, the row fails, with `invalid` as soon as the limits leave
room for the values inside it. -/
private theorem readStages_row_reads (stack : List (Stage DataValue)) (row : StageRow DataValue)
    (hrow : PlainRow row) (hv : forall v, v ∈ row.held .list .function -> ReadsBack M W v) (d : Nat)
    (hd : d <= W.maxDepth) (b : Storage) (rest : List Byte) :
    let r := readStages M W (DataValue.decodeAt M W d) (d + 1) 1 stack b (rowBytes row ++ rest)
    match pushRow stack row with
    | some (root :: below) =>
      ReadsPart r (root.rootLegal = true /\ forall v, v ∈ row.held .list .function -> Good v)
        (ChecksRow M W row) ((DataValue.iterator root).depth M <= d + 1) (root :: below)
        (storageAdd (heldCost M row) root.own) b rest
    | _ => forall x, Reads r False (ChecksRow M W row /\ BudgetLe (heldCost M row) b)
        (forall v, v ∈ row.held .list .function -> v.depth M <= d) x := by
  intro r
  have hr := readRow_reads (rowsOf stack) row hrow hv d hd b rest
  have failed (h : pushRow stack row = none \/ pushRow stack row = some []) x :
      Reads r False (ChecksRow M W row /\ BudgetLe (heldCost M row) b)
        (forall v, v ∈ row.held .list .function -> v.depth M <= d) x := by
    refine reads_congr (reads_bind (good' := False) (fits' := True) (shallow' := True) (y := x) hr
      fun _ _ _ => ?_) (iff_of_false And.right id) (and_iff_left trivial) (and_iff_left trivial)
    dsimp only
    rcases h with h | h <;> rw [h] <;> exact id
  split
  · next root below h =>
    refine reads_congr (readsPart_bind (c' := root.own) (good' := root.rootLegal = true)
      (checks' := True) (shallow' := (DataValue.iterator root).depth M <= d + 1)
      (y := root :: below) (rest' := rest) hr fun _ _ _ _ => ?_) ?_ ?_ ?_
    · dsimp only
      rw [h]
      exact readsPart_congr (readsPart_bind_free (reads_need _) fun _ _ _ =>
        readsPart_bind_free (reads_need_depth _) fun _ _ _ =>
          readsPart_charge_end (root :: below) root.own _ rest) (and_iff_left ⟨trivial, trivial⟩)
        (iff_of_true ⟨trivial, trivial, trivial⟩ trivial)
        ⟨fun h => h.2.1, fun h => ⟨trivial, h, trivial⟩⟩ rfl
    · exact ⟨fun h => ⟨h.2, h.1.2⟩, fun hl => ⟨⟨rowBounds_of_legal h hl.1, hl.2⟩, hl.1⟩⟩
    · exact and_congr_left' (and_iff_left trivial)
    · exact and_iff_right_of_imp (depth_of_pushRow h)
  · next h =>
    refine failed ?_
    cases hp : pushRow stack row with
    | none => exact .inl rfl
    | some out => cases out with
      | nil => exact .inr rfl
      | cons root below => exact absurd hp (h root below)

/-- The rows of a tree, onto the stack that they are made for. -/
private theorem readStages_tree (root : Stage DataValue) (hp : Plain (.iterator root))
    (hv : forall v, v ∈ stageValues root -> ReadsBack M W v) (d : Nat) (hd : d <= W.maxDepth)
    (stack : List (Stage DataValue)) (b : Storage) (rest : List Byte) :
    ReadsPart (readStages M W (DataValue.decodeAt M W d) (d + 1) root.size stack b
        ((root.rows (rowsOf stack)).flatMap rowBytes ++ rest)) (Good (.iterator root))
      (Checks M W (.iterator root)) ((DataValue.iterator root).depth M <= d + 1) (root :: stack)
      (treeCost M root) b rest := by
  induction root generalizing stack b rest with
  | leaf s =>
    rw [stageValues_leaf] at hv
    have hp := (on_leaf _ s).mp hp
    have h := readStages_row_reads stack (.leaf s) ⟨hp.1, hp.2.2⟩ hv d hd b rest
    rw [treeCost_leaf, storageAdd_comm, Stage.rows, List.flatMap_singleton]
    exact readsPart_congr h (good_leaf s).symm
      ((on_leaf (checksCond M W) s).trans (and_iff_right rfl)).symm Iff.rfl rfl
  | zip l r p ihl ihr =>
    simp only [stageValues_zip, List.mem_append] at hv
    have hp := (on_zip _ l r p).mp hp
    have h := readStages_row_reads (r :: l :: stack)
      (.zip (rowsOf (l :: stack) - 1) (rowsOf (l :: stack) + r.size - 1) p)
      ⟨trivial, hp.2.2⟩ (fun v h => hv v (.inr h)) d hd
    have hs : pushRow (r :: l :: stack)
        (.zip (rowsOf (l :: stack) - 1) (rowsOf (l :: stack) + r.size - 1) p) =
          some (.zip l r p :: stack) := by
      have h1 := size_pos l
      rw [pushRow, rowsOf_cons r]
      exact ite_eq_left ⟨by rw [rowsOf_cons]; omega, by rw [rowsOf_cons]; omega⟩
    simp only [hs] at h
    rw [size_zip, readStages_add, readStages_add, dec_bind_assoc, Stage.rows, List.flatMap_append,
      List.flatMap_append, List.append_assoc, List.append_assoc, List.flatMap_singleton,
      <- rowsOf_cons]
    refine readsPart_congr (readsPart_bind (ihl hp.1 (fun v h => hv v (.inl (.inl h))) stack b _)
      fun _ _ _ _ => readsPart_bind (ihr hp.2.1 (fun v h => hv v (.inl (.inr h))) (l :: stack) _ _)
        fun _ _ _ _ => h _ rest) ?_ ?_ ?_ ?_
    · refine .trans ?_ (on_zip goodCond l r p).symm
      exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2.1, rfl, h.2.2⟩⟩
    · refine .trans ?_ (on_zip (checksCond M W) l r p).symm
      exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2.1, trivial, h.2.2⟩⟩
    · refine ⟨fun h => h.2.2, fun h => ⟨?_, ?_, h⟩⟩ <;>
        exact Nat.le_of_succ_le (by first
          | exact ((depth_zip M l r p _).mp h).2.1
          | exact ((depth_zip M l r p _).mp h).2.2.1)
    · rw [treeCost_zip, storageAdd_assoc, storageAdd_comm (heldCost M _)]
      rfl
  | apply k s f ih =>
    simp only [stageValues_apply, List.mem_append] at hv
    have hp := (on_apply _ k s f).mp hp
    have h := readStages_row_reads (s :: stack) (.apply k (rowsOf (s :: stack) - 1) f)
      ⟨trivial, List.forall_mem_singleton.mpr hp.2⟩ (fun v h => hv v (.inr h)) d hd
    have hs : pushRow (s :: stack) (.apply k (rowsOf (s :: stack) - 1) f) =
        some (.apply k s f :: stack) := by
      have h1 := size_pos s
      rw [pushRow, rowsOf_cons]
      exact ite_eq_left (by omega)
    simp only [hs] at h
    rw [size_apply, readStages_add, Stage.rows, List.flatMap_append, List.append_assoc,
      List.flatMap_singleton, <- rowsOf_cons]
    refine readsPart_congr (readsPart_bind (ih hp.1 (fun v h => hv v (.inl h)) stack b _)
      fun _ _ _ _ => h _ rest) ?_ ?_ ?_ ?_
    · refine .trans ?_ (on_apply goodCond k s f).symm
      exact ⟨fun h => ⟨h.1, h.2.2 _ List.mem_cons_self⟩,
        fun h => ⟨h.1, rfl, List.forall_mem_singleton.mpr h.2⟩⟩
    · refine .trans ?_ (on_apply (checksCond M W) k s f).symm
      exact ⟨fun h => ⟨h.1, h.2.2 _ List.mem_cons_self⟩,
        fun h => ⟨h.1, trivial, List.forall_mem_singleton.mpr h.2⟩⟩
    · exact and_iff_right_of_imp fun h => Nat.le_of_succ_le ((depth_apply M k s f _).mp h).2.1
    · rw [treeCost_apply, storageAdd_comm (heldCost M _)]
      exact congrArg (fun c => storageAdd _ (storageAdd _ c)) (storageAdd_zero_right _)

private theorem readsBack_iterator (root : Stage DataValue) (hp : Plain (.iterator root))
    (hv : forall v, v ∈ stageValues root -> ReadsBack M W v) :
    ReadsBack M W (.iterator root) := by
  refine readsBack_parts (tag := 0x49)
    (shallow := fun d => (DataValue.iterator root).depth M <= d + 1) rfl
    (encodeBody_iterator root) (cost_iterator M root) ?_ ?_ ?_
  · rw [List.length_map, rows_length, Stage.size, <- List.length_map (as := root.subtrees)]
    refine length_le_storageSum (List.forall_mem_map.mpr fun s _ => ?_)
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    cases s <;> exact Nat.le_add_right 1 _
  · intro d
    have h1 : 1 <= (DataValue.iterator root).depth M := by
      cases root with
      | leaf s => exact ((depth_leaf M s _).mp (Nat.le_refl _)).1
      | zip l r p => exact ((depth_zip M l r p _).mp (Nat.le_refl _)).1
      | apply k s f => exact ((depth_apply M k s f _).mp (Nat.le_refl _)).1
    constructor
    · intro h; exact ⟨by omega, by omega⟩
    · rintro ⟨h, h'⟩; omega
  · intro d hd b rest
    rw [List.length_map, rows_length, <- List.flatMap_def]
    have h := readStages_tree root hp hv d hd [] b rest
    exact reads_congr (readsPart_bind_end h fun _ _ _ _ =>
      reads_ok (DataValue.iterator root, _, rest)) (and_iff_left trivial)
        (and_congr_left' (and_iff_left trivial)) (and_iff_left trivial)

/-! ### Functions, programs and streams -/

/-- What `Plain` says of the syntax of a function and of a program. -/
private theorem plain_code {p : Position} {t : SyntaxTree} (h : plainCond.code p t = true) :
    t.spelled = true /\ t.isBlock = p.takesBlock :=
  (Bool.and_eq_true_iff.mp h).imp_right eq_of_beq

private theorem readsBack_function (f : Func DataValue) (hp : Plain (.function f))
    (ih : forall e, e ∈ f.captures -> ReadsBack M W e.2) : ReadsBack M W (.function f) := by
  have hc := plain_code ((on_function _ f).mp hp).2.1
  intro d hd b rest
  rw [encodeBody_function, functionBytes_eq, cost_function]
  cases d with
  | zero => exact Or.inl ⟨rfl, fun h => absurd ((depth_function M f 0).mp h).2.1 (by decide)⟩
  | succ d =>
    have h := (readSyntax_reads M W (d + 1)).2.2 false f.code hc.1 hc.2 b
      (encodeNat f.captures.length ++
        ((f.captures.flatMap fun e => encodeIdent e.1 ++ e.2.encodeBody) ++ rest))
    rw [encode_code] at h
    simp only [List.cons_append, List.append_assoc] at h ⊢
    refine readsPart_congr (readsPart_bind h fun _ _ _ _ => readsPart_count ?_ (readsPart_map
      (fun es => DataValue.function (.mk f.head f.body es)) (readEntries_reads (M := M) (W := W)
        (d := d) (fun x rest => reads_of_fitsOrLimit (decodeIdent_fitsOrLimit .inputBytes _ x rest))
        f.captures (fun e he => ih e he d (Nat.le_of_succ_le hd)) none _ rest))) ?_ ?_ ?_ rfl
    · rw [<- List.length_map (as := f.captures)]
      exact length_le_storageSum (List.forall_mem_map.mpr fun e _ =>
        Nat.le_trans (cost_pos M e.2).1 (Nat.le_add_left _ _))
    · rw [good_function, goesOn_iff ident_ltDec_trans]
      simp only [reduceCtorEq, false_implies, implies_true, true_and]
      exact and_left_comm
    · exact ((on_function (checksCond M W) f).trans ((and_iff_right rfl).trans
        (and_iff_right rfl))).symm
    · rw [depth_code, depth_function]
      simp only [Nat.le_add_left, true_and, Nat.add_le_add_iff_right]

private theorem readsBack_program (t : SyntaxTree) (hp : Plain (.program t)) :
    ReadsBack M W (.program t) := by
  have hc := plain_code ((on_program _ t).mp hp).1
  intro d hd b rest
  rw [encodeBody_program, cost_program, depth_program]
  cases d with
  | zero =>
    refine Or.inl ⟨rfl, fun h => ?_⟩
    obtain ⟨s, ts⟩ := t
    rw [depth_node] at h
    cases s <;> first | (cases hc.2; done) | (simp [Shape.layer] at h)
  | succ d =>
    exact readsPart_congr (readsPart_charge fun _ => readsPart_map DataValue.program
      ((readSyntax_reads M W (d + 1)).1 .block t (by simp) (by simp) hc.1 hc.2 _ rest))
      ((on_program goodCond t).trans (and_iff_left fun _ _ => trivial)).symm
      ((on_program (checksCond M W) t).trans (and_iff_right rfl)).symm Iff.rfl rfl

private theorem readsBack_stream (g : StreamState) : ReadsBack M W (.stream g) := by
  intro d _ b rest
  rw [encodeBody_stream, cost_stream, depth_stream, List.cons_append, DataValue.decodeAt.eq_def]
  exact readsPart_congr (readsPart_map DataValue.stream (readStream_reads M W g b rest))
    (iff_of_true trivial ((on_stream goodCond g).mpr ⟨trivial, trivial, fun _ _ => trivial⟩))
    (and_iff_right (fold_stream _ g)).symm (iff_of_true trivial (Nat.zero_le d)) rfl

end Rows

/-- The main lemma: how a plain value reads back in front of any bytes. -/
public theorem decodeAt_encodeBody (M : Reval) (W : WireLimits) (v : DataValue) (hv : Plain v)
    (d : Nat) (hd : d <= W.maxDepth) (b : Storage) (rest : List Byte) :
    ReadsPart (DataValue.decodeAt M W d b (v.encodeBody ++ rest)) (Good v) (Checks M W v)
      (v.depth M <= d) v (v.cost M) b rest := by
  suffices h : ReadsBack M W v from h d hd b rest
  induction v using dataValue_induct with
  | atom a => exact readsBack_atom a ((on_atom _ a).mp hv)
  | text chars => exact readsBack_text chars
  | list vs ih =>
    exact readsBack_items (tag := 0x45) rfl (fun _ _ _ _ _ => rfl) (encodeBody_list vs)
      (cost_list M vs) (depth_list M vs) (on_list _ vs) (on_list _ vs)
        fun v h => ih v h ((on_list _ vs).mp hv v h)
  | tuple vs ih =>
    exact readsBack_items (tag := 0x46) rfl (fun _ _ _ _ _ => rfl) (encodeBody_tuple vs)
      (cost_tuple M vs) (depth_tuple M vs) (on_tuple _ vs) (on_tuple _ vs)
        fun v h => ih v h ((on_tuple _ vs).mp hv v h)
  | record es ih =>
    have hv := (on_record _ es).mp hv
    exact readsBack_entries (tag := 0x47) rfl (fun _ _ _ _ _ => rfl)
      (fun x rest => reads_of_fitsOrLimit (decodeIdent_fitsOrLimit .inputBytes _ x rest))
      ident_ltDec_trans (encodeBody_record es) (cost_record M es) (depth_record M es)
      (good_record es) ((on_record (checksCond M W) es).trans (and_iff_right rfl))
      fun e he => ih e he (hv.2 e he).2
  | map es ih =>
    have hv := (on_map _ es).mp hv
    exact readsBack_entries (tag := 0x48) rfl (fun _ _ _ _ _ => rfl) (reads_mapKey M W)
      mapKey_ltDec_trans (encodeBody_map es) (cost_map M es) (depth_map M es)
      (good_map es) ((on_map (checksCond M W) es).trans (and_iff_right rfl))
      fun e he => ih e he (hv.2 e he).2
  | iterator root ih =>
    exact readsBack_iterator root hv fun v h => ih v h (on_stageValues hv v h)
  | function f ih =>
    exact readsBack_function f hv fun e he => ih e he (((on_function _ f).mp hv).2.2.2 e he).2
  | program t => exact readsBack_program t hv
  | stream g => exact readsBack_stream g

/-- `readStages_row_reads` with the round trip of the values inside the row. -/
public theorem readStages_row (M : Reval) (W : WireLimits) (stack : List (Stage DataValue))
    (row : StageRow DataValue) (hrow : PlainRow row) (d : Nat) (hd : d <= W.maxDepth)
    (b : Storage) (rest : List Byte) :
    let r := readStages M W (DataValue.decodeAt M W d) (d + 1) 1 stack b (rowBytes row ++ rest)
    match pushRow stack row with
    | some (root :: below) =>
      ReadsPart r (root.rootLegal = true /\ forall v, v ∈ row.held .list .function -> Good v)
        (ChecksRow M W row) ((DataValue.iterator root).depth M <= d + 1) (root :: below)
        (storageAdd (heldCost M row) root.own) b rest
    | _ => forall x, Reads r False (ChecksRow M W row /\ BudgetLe (heldCost M row) b)
        (forall v, v ∈ row.held .list .function -> v.depth M <= d) x :=
  readStages_row_reads stack row hrow
    (fun v h d hd b rest => decodeAt_encodeBody M W v (hrow.2 v h) d hd b rest) d hd b rest

/-! ## One spelling -/

/-- Whatever `read` reads meets `good` and stands in front of what is left as the encoding of
what it gives. -/
private def Spells {A : Type} (read : Reader A) (good : A -> Prop) (enc : A -> List Byte) : Prop :=
  forall {b : Storage} {bs : List Byte} {x : A} {b' : Storage} {rest : List Byte},
    read b bs = .ok (x, b', rest) -> good x /\ bs = enc x ++ rest

private theorem readMany_spells {A : Type} {read : Reader A} {good : A -> Prop}
    {enc : A -> List Byte} (h : Spells read good enc) (n : Nat) :
    Spells (readMany read n) (fun xs => xs.length = n /\ forall x, x ∈ xs -> good x)
      (List.flatMap enc) := by
  induction n with
  | zero => intro b bs xs b' rest hr; cases hr; exact ⟨⟨rfl, fun _ h => by cases h⟩, rfl⟩
  | succ n ih =>
    intro b bs xs b' rest hr
    obtain ⟨⟨x, b1, bs1⟩, hx, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
    obtain ⟨⟨ys, b2, bs2⟩, hy, he⟩ := (map_eq_ok_iff _ _ _).mp hr
    cases he
    obtain ⟨hg, rfl⟩ := h hx
    obtain ⟨⟨hl, hgs⟩, rfl⟩ := ih hy
    exact ⟨⟨congrArg Nat.succ hl, List.forall_mem_cons.mpr ⟨hg, hgs⟩⟩,
      by rw [List.flatMap_cons, List.append_assoc]⟩

section Spelling

variable {read : Reader DataValue}

private theorem readEntries_spells {K : Type} {readKey : List Byte -> Dec (Prod K (List Byte))}
    {encKey : K -> List Byte} {lt : K -> K -> Bool} {bytes : K -> Nat}
    (hkey : forall {bs k rest}, readKey bs = .ok (k, rest) -> bs = encKey k ++ rest)
    (h : Spells read Plain DataValue.encodeBody) (n : Nat) (before : Option K) :
    Spells (readEntries readKey lt bytes read before n)
      (fun es => es.length = n /\ forall e, e ∈ es -> Plain e.2)
      (List.flatMap fun e => encKey e.1 ++ e.2.encodeBody) := by
  induction n generalizing before with
  | zero => intro b bs es b' rest hr; cases hr; exact ⟨⟨rfl, fun _ h => by cases h⟩, rfl⟩
  | succ n ih =>
    intro b bs es b' rest hr
    obtain ⟨⟨k, bs1⟩, hk, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
    obtain ⟨_, _, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
    obtain ⟨b1, _, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
    obtain ⟨⟨v, b2, bs2⟩, hv, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
    obtain ⟨⟨fs, b3, bs3⟩, hf, he⟩ := (map_eq_ok_iff _ _ _).mp hr
    cases he
    obtain rfl := hkey hk
    obtain ⟨hp, rfl⟩ := h hv
    obtain ⟨⟨hl, hps⟩, rfl⟩ := ih _ hf
    exact ⟨⟨congrArg Nat.succ hl, List.forall_mem_cons.mpr ⟨hp, hps⟩⟩,
      by simp only [List.flatMap_cons, List.append_assoc]⟩

private theorem readSource_spells (h : Spells read Plain DataValue.encodeBody) :
    Spells (readSource read) (fun xs => Plain (.list xs))
      fun xs => (DataValue.list xs).encodeBody := by
  intro b bs xs b' rest hr
  cases bs with
  | nil => cases hr
  | cons tag bs =>
    simp only [readSource] at hr
    split at hr
    · cases hr
    · obtain ⟨_, _, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
      obtain ⟨⟨v, b1, bs1⟩, hv, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
      cases v with
      | list vs => cases hr; exact h hv
      | _ => cases hr

private theorem readPositions_spells (lengths : List Nat) {bs rest : List Byte} {ps : List Nat}
    (h : readPositions lengths bs = .ok (ps, rest)) :
    ps.length = lengths.length /\ bs = ps.flatMap encodeNat ++ rest := by
  induction lengths generalizing bs ps with
  | nil => cases h; exact ⟨rfl, rfl⟩
  | cons n lengths ih =>
    obtain ⟨⟨p, bs1⟩, hp, h⟩ := (bind_eq_ok_iff _ _ _).mp h
    obtain ⟨⟨qs, bs2⟩, hq, he⟩ := (map_eq_ok_iff _ _ _).mp h
    cases he
    obtain ⟨_, rfl⟩ := readField_sound _ _ _ _ _ hp
    obtain ⟨hl, rfl⟩ := ih hq
    exact ⟨congrArg Nat.succ hl, by rw [List.flatMap_cons, List.append_assoc]⟩

private theorem readEnumeration_spells (h : Spells read Plain DataValue.encodeBody)
    {b b' : Storage} {bs rest : List Byte} {s : LeafStage DataValue}
    (hr : readEnumeration read b bs = .ok (s, b', rest)) :
    PlainRow (.leaf s) /\ 0x04 :: bs = rowBytes (.leaf s) ++ rest := by
  obtain ⟨⟨kind, bs1⟩, hc, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
  obtain ⟨⟨n, bs2⟩, hn, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
  obtain ⟨⟨sources, b1, bs3⟩, hs, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
  obtain ⟨⟨k, bs4⟩, hk, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
  obtain ⟨⟨ps, bs5⟩, hp, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
  obtain ⟨⟨done, bs6⟩, hd, he⟩ := (map_eq_ok_iff _ _ _).mp hr
  cases he
  obtain ⟨_, rfl, hc'⟩ := readEnumByte_eq_ok _ _ _ _ hc
  obtain rfl := enumKind_ofByte_eq_ok hc'
  obtain ⟨_, rfl⟩ := readSize_sound _ _ _ _ _ hn
  obtain ⟨⟨rfl, hg⟩, rfl⟩ := readMany_spells (readSource_spells h) _ hs
  obtain ⟨_, rfl⟩ := readField_sound _ _ _ _ _ hk
  obtain ⟨hl, rfl⟩ := readPositions_spells _ hp
  obtain ⟨_, rfl, hd'⟩ := readEnumByte_eq_ok _ _ _ _ hd
  obtain rfl := flagOfByte_eq_ok hd'
  refine ⟨⟨beq_iff_eq.mpr (hl.trans (List.length_map _)), List.forall_mem_map.mpr hg⟩, ?_⟩
  rw [rowBytes_leaf]
  simp [LeafStage.tag, List.flatMap_map]

private theorem readApply_spells (h : Spells read Plain DataValue.encodeBody) (kind : ApplyKind)
    (before : Nat) {b b' : Storage} {bs rest : List Byte} {row : StageRow DataValue}
    (hr : readApply read kind before b bs = .ok (row, b', rest)) :
    PlainRow row /\ kind.tag :: bs = rowBytes row ++ rest := by
  obtain ⟨⟨i, bs1⟩, hi, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
  obtain ⟨⟨v, b1, bs2⟩, hv, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
  cases v with
  | function f =>
    cases hr
    obtain ⟨hp, hb⟩ := h hv
    rw [encodeBody_function, List.cons_append] at hb
    have hb := (List.cons.inj hb).2
    dsimp only at hb ⊢
    exact ⟨⟨trivial, List.forall_mem_singleton.mpr hp⟩, by
      rw [rowBytes_apply, (readField_sound _ _ _ _ _ hi).2, hb, List.cons_append, List.cons_append,
        List.append_assoc]⟩
  | _ => cases hr

private theorem readRow_spells (W : WireLimits) (before : Nat)
    (h : Spells read Plain DataValue.encodeBody) :
    Spells (readRow W read before) PlainRow rowBytes := by
  intro b bs row b' rest hr
  have int {bs rest : List Byte} {z : Int}
      (hz : decodeInt W.maxIntegerBits false bs = .ok (z, rest)) : bs = encodeInt z ++ rest :=
    (decodeInt_sound _ _ _ _ _ hz).2.2
  cases bs with
  | nil => cases hr
  | cons tag bs =>
    simp only [readRow] at hr
    split at hr
    · next ht =>
      obtain ⟨⟨items, b1, bs1⟩, hi, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
      obtain ⟨⟨index, bs2⟩, hx, he⟩ := (map_eq_ok_iff _ _ _).mp hr
      cases he
      obtain ⟨hp, rfl⟩ := readSource_spells h hi
      obtain ⟨_, rfl⟩ := readField_sound _ _ _ _ _ hx
      exact ⟨⟨rfl, List.forall_mem_singleton.mpr hp⟩,
        by rw [rowBytes_leaf, ht]; simp [LeafStage.tag]⟩
    split at hr
    · next ht =>
      obtain ⟨⟨next, bs1⟩, hn, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
      obtain ⟨⟨stop, bs2⟩, he, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
      obtain ⟨⟨step, bs3⟩, hs, hr⟩ := (map_eq_ok_iff _ _ _).mp hr
      cases hr
      obtain rfl := int hn
      obtain rfl := int he
      obtain rfl := int hs
      exact ⟨⟨rfl, fun _ h => by cases h⟩, by rw [rowBytes_leaf, ht]; simp [LeafStage.tag]⟩
    split at hr
    · next ht =>
      obtain ⟨⟨next, bs1⟩, hn, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
      obtain ⟨⟨step, bs2⟩, hs, hr⟩ := (map_eq_ok_iff _ _ _).mp hr
      cases hr
      obtain rfl := int hn
      obtain rfl := int hs
      exact ⟨⟨rfl, fun _ h => by cases h⟩, by rw [rowBytes_leaf, ht]; simp [LeafStage.tag]⟩
    split at hr
    · next ht =>
      obtain ⟨⟨l, bs1⟩, hl, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
      obtain ⟨⟨r, bs2⟩, hx, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
      obtain ⟨⟨flag, bs3⟩, hf, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
      obtain ⟨_, h1⟩ := readField_sound _ _ _ _ _ hl
      obtain ⟨_, h2⟩ := readField_sound _ _ _ _ _ hx
      obtain ⟨_, h3, hf⟩ := readEnumByte_eq_ok _ _ _ _ hf
      dsimp only at h2 h3
      rw [ht, h1, h2, h3, flagOfByte_eq_ok hf]
      cases flag with
      | true =>
        obtain ⟨⟨v, b1, bs4⟩, hv, he⟩ := (map_eq_ok_iff _ _ _).mp hr
        cases he
        obtain ⟨hp, rfl⟩ := h hv
        exact ⟨⟨trivial, List.forall_mem_singleton.mpr hp⟩, by rw [rowBytes_zip]; simp⟩
      | false =>
        cases hr
        exact ⟨⟨trivial, fun _ h => by cases h⟩, by rw [rowBytes_zip]; simp⟩
    split at hr
    · next ht =>
      obtain ⟨⟨s, b1, bs1⟩, hs, he⟩ := (map_eq_ok_iff _ _ _).mp hr
      cases he
      rw [ht]
      exact readEnumeration_spells h hs
    split at hr
    · next ht => rw [ht]; exact readApply_spells h .map before hr
    split at hr
    · next ht => rw [ht]; exact readApply_spells h .filter before hr
    split at hr
    · next ht =>
      obtain ⟨⟨v, b1, bs1⟩, hv, he⟩ := (map_eq_ok_iff _ _ _).mp hr
      cases he
      obtain ⟨hp, rfl⟩ := h hv
      exact ⟨⟨rfl, List.forall_mem_singleton.mpr hp⟩, by rw [rowBytes_leaf, ht]; rfl⟩
    · cases hr

private theorem readStages_spells (M : Reval) (W : WireLimits) (depth n : Nat)
    (h : Spells read Plain DataValue.encodeBody) (stack : List (Stage DataValue)) {b b' : Storage}
    {bs rest : List Byte} {out : List (Stage DataValue)}
    (hr : readStages M W read depth n stack b bs = .ok (out, b', rest)) :
    exists rows, rows.length = n /\ (forall row, row ∈ rows -> PlainRow row) /\
      stackRows out = stackRows stack ++ rows /\ bs = rows.flatMap rowBytes ++ rest := by
  induction n generalizing stack b bs with
  | zero => cases hr; exact ⟨[], rfl, (fun _ h => by cases h), (List.append_nil _).symm, rfl⟩
  | succ n ih =>
    obtain ⟨⟨row, b1, bs1⟩, hrow, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
    dsimp only at hr
    split at hr
    · cases hr
    · cases hr
    · next hpush =>
      obtain ⟨_, _, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
      obtain ⟨_, _, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
      obtain ⟨b2, _, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
      obtain ⟨rows, hl, hp, hs, rfl⟩ := ih _ hr
      obtain ⟨hg, rfl⟩ := readRow_spells W _ h hrow
      refine ⟨row :: rows, congrArg Nat.succ hl, List.forall_mem_cons.mpr ⟨hg, hp⟩, ?_, ?_⟩
      · rw [hs, (stackRows_pushRow hpush).2, List.append_assoc]; rfl
      · rw [List.flatMap_cons, List.append_assoc]

/-- An iterator is plain when every row of its table is. -/
private theorem plain_of_rows (root : Stage DataValue) (base : Nat)
    (h : forall row, row ∈ root.rows base -> PlainRow row) : Plain (.iterator root) := by
  induction root generalizing base with
  | leaf s =>
    have h := h _ List.mem_cons_self
    exact (on_leaf _ s).mpr ⟨h.1, fun _ _ => trivial, h.2⟩
  | zip l r p ihl ihr =>
    simp only [Stage.rows, List.mem_append, List.mem_singleton] at h
    exact (on_zip _ l r p).mpr ⟨ihl _ fun row hr => h row (.inl (.inl hr)),
      ihr _ fun row hr => h row (.inl (.inr hr)), (h _ (.inr rfl)).2⟩
  | apply k s f ih =>
    simp only [Stage.rows, List.mem_append, List.mem_singleton] at h
    exact (on_apply _ k s f).mpr ⟨ih _ fun row hr => h row (.inl hr),
      (h _ (.inr rfl)).2 _ List.mem_cons_self⟩

private theorem encodeParts_map {A : Type} (tag : Byte) (xs : List A) (enc : A -> List Byte)
    (rest : List Byte) : tag :: (encodeNat xs.length ++ (xs.flatMap enc ++ rest)) =
      encodeParts tag (xs.map enc) ++ rest := by
  simp only [encodeParts, List.length_map, <- List.flatMap_def, List.cons_append,
    List.append_assoc]

private theorem readParts_spells (M : Reval) (W : WireLimits) (depth : Nat)
    (h : Spells read Plain DataValue.encodeBody) {tag : Byte} (ht : isNestingTag tag = true)
    {n : Nat} {b b' : Storage} {bs rest : List Byte} {v : DataValue}
    (hr : readParts M W read depth tag n b bs = .ok (v, b', rest)) :
    Plain v /\ tag :: (encodeNat n ++ bs) = v.encodeBody ++ rest := by
  unfold readParts at hr
  split at hr
  · next h1 =>
    obtain ⟨⟨vs, b1, bs1⟩, hv, he⟩ := (map_eq_ok_iff _ _ _).mp hr
    cases he
    obtain ⟨⟨rfl, hp⟩, rfl⟩ := readMany_spells h _ hv
    exact ⟨(on_list _ vs).mpr hp, by rw [h1, encodeBody_list]; exact encodeParts_map 0x45 vs _ _⟩
  split at hr
  · next h1 =>
    obtain ⟨⟨vs, b1, bs1⟩, hv, he⟩ := (map_eq_ok_iff _ _ _).mp hr
    cases he
    obtain ⟨⟨rfl, hp⟩, rfl⟩ := readMany_spells h _ hv
    exact ⟨(on_tuple _ vs).mpr hp, by rw [h1, encodeBody_tuple]; exact encodeParts_map 0x46 vs _ _⟩
  split at hr
  · next h1 =>
    obtain ⟨⟨es, b1, bs1⟩, hv, he⟩ := (map_eq_ok_iff _ _ _).mp hr
    cases he
    obtain ⟨⟨rfl, hp⟩, rfl⟩ := readEntries_spells (encKey := encodeIdent)
      (fun hk => (decodeIdent_sound _ _ _ _ _ hk).2) h _ _ hv
    exact ⟨(on_record _ es).mpr ⟨rfl, fun e he => ⟨trivial, hp e he⟩⟩,
      by rw [h1, encodeBody_record]; exact encodeParts_map 0x47 es _ _⟩
  split at hr
  · next h1 =>
    obtain ⟨⟨es, b1, bs1⟩, hv, he⟩ := (map_eq_ok_iff _ _ _).mp hr
    cases he
    obtain ⟨⟨rfl, hp⟩, rfl⟩ := readEntries_spells (encKey := encodeMapKey)
      (fun hk => decodeMapKey_sound W _ _ _ hk) h _ _ hv
    have hk (k : MapKey) (f : WireField) (hf : f ∈ MapKey.wireFields k) :
        onAtoms Part1Value.Canonical f := by
      cases k with
      | bool => cases hf
      | _ => cases List.mem_singleton.mp hf; trivial
    exact ⟨(on_map _ es).mpr ⟨rfl, fun e he => ⟨hk e.1, hp e he⟩⟩,
      by rw [h1, encodeBody_map]; exact encodeParts_map 0x48 es _ _⟩
  · obtain ⟨⟨out, b1, bs1⟩, hs, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
    match out, hs, hr with
    | [], _, hr => cases hr
    | _ :: _ :: _, _, hr => cases hr
    | [root], hs, hr =>
      cases hr
      obtain ⟨rows, rfl, hp, hrows, rfl⟩ := readStages_spells M W depth n h [] hs
      cases (show root.rows 0 = rows from hrows)
      have h9 : tag = 0x49 := by
        simp only [isNestingTag, Bool.and_eq_true, decide_eq_true_eq] at ht
        dsimp only [Byte] at *
        omega
      exact ⟨plain_of_rows root 0 hp,
        by rw [h9, encodeBody_iterator]; exact encodeParts_map 0x49 _ rowBytes _⟩

/-- What `Spells` gives of syntax is what `Plain` asks of it. -/
private theorem plain_code_of_fits {p : Position} {t : SyntaxTree} (h : t.fits p = true) :
    plainCond.code p t = true :=
  Bool.and_eq_true_iff.mpr ((spelled_of_fits h).imp_right beq_iff_eq.mpr)

private theorem readFunction_spells (W : WireLimits) (depth : Nat)
    (h : Spells read Plain DataValue.encodeBody) {b b' : Storage} {bs rest : List Byte}
    {v : DataValue} (hr : readFunction W read depth b bs = .ok (v, b', rest)) :
    Plain v /\ 0x4A :: bs = v.encodeBody ++ rest := by
  obtain ⟨⟨t, b1, bs1⟩, ht, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
  obtain ⟨hf, hb⟩ := readSyntax_spells W (depth + 1) (.statement false) ht
  dsimp only at hr
  split at hr
  · next head body =>
    obtain ⟨⟨n, bs2⟩, hn, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
    obtain ⟨⟨es, b2, bs3⟩, hv, he⟩ := (map_eq_ok_iff _ _ _).mp hr
    cases he
    obtain ⟨⟨hl, hp⟩, hc⟩ := readEntries_spells (encKey := encodeIdent)
      (fun hk => (decodeIdent_sound _ _ _ _ _ hk).2) h _ _ hv
    change 0x1D :: bs = (Func.code (.mk head body es)).encode ++ bs1 at hb
    rw [encode_code, (readSize_sound _ _ _ _ _ hn).2, List.cons_append] at hb
    dsimp only at hl hc hb ⊢
    subst hl
    refine ⟨(on_function _ _).mpr ⟨rfl, plain_code_of_fits hf, onAtoms_syntax _ _,
      fun e he => ⟨trivial, hp e he⟩⟩, ?_⟩
    rw [encodeBody_function, functionBytes_eq, (List.cons.inj hb).2, hc]
    simp only [List.append_assoc, List.cons_append]
  · cases hr

end Spelling

private theorem decodeAt_spells (M : Reval) (W : WireLimits) (d : Nat) :
    Spells (DataValue.decodeAt M W d) Plain DataValue.encodeBody := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro b bs v b' rest hr
    rw [DataValue.decodeAt.eq_def] at hr
    cases bs with
    | nil => cases hr
    | cons tag bs =>
      dsimp only at hr
      split at hr
      · cases hr
      split at hr
      · next h4 =>
        obtain ⟨⟨chars, bs1⟩, hc, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
        obtain ⟨b1, _, he⟩ := (map_eq_ok_iff _ _ _).mp hr
        cases he
        rw [h4, decodeText_sound _ _ _ _ hc, encodeBody_text]
        exact ⟨(on_text _ chars).mpr trivial, rfl⟩
      split at hr
      · next hn =>
        cases d with
        | zero => cases hr
        | succ d =>
          obtain ⟨b0, _, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
          obtain ⟨⟨n, bs1⟩, hc, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
          rw [(readSize_sound _ _ _ _ _ hc).2]
          exact readParts_spells M W (d + 1) (ih d (Nat.lt_succ_self d)) hn hr
      split at hr
      · next hf =>
        cases d with
        | zero => cases hr
        | succ d => rw [hf]; exact readFunction_spells W (d + 1) (ih d (Nat.lt_succ_self d)) hr
      split at hr
      · next hp =>
        cases d with
        | zero => cases hr
        | succ d =>
          obtain ⟨b0, _, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
          obtain ⟨⟨t, b1, bs1⟩, ht, he⟩ := (map_eq_ok_iff _ _ _).mp hr
          cases he
          obtain ⟨hf, rfl⟩ := readSyntax_spells W (d + 1) .block ht
          rw [hp, encodeBody_program]
          exact ⟨(on_program _ t).mpr ⟨plain_code_of_fits hf, onAtoms_syntax _ t⟩, rfl⟩
      split at hr
      · next hg =>
        obtain ⟨⟨g, b1, bs1⟩, hs, he⟩ := (map_eq_ok_iff _ _ _).mp hr
        cases he
        rw [hg, readStream_spells W hs, encodeBody_stream]
        exact ⟨(on_stream _ g).mpr ⟨trivial, trivial, fun _ _ => trivial⟩, rfl⟩
      · obtain ⟨⟨a, b1, bs1⟩, ha, hr⟩ := (bind_eq_ok_iff _ _ _).mp hr
        obtain ⟨_, _, he⟩ := (map_eq_ok_iff _ _ _).mp hr
        cases he
        have h := decodeValue_sound _ _ _ _ _ _ _ ha
        exact ⟨(on_atom _ a).mpr h.1, by rw [encodeBody_atom]; exact h.2.2.2.2.2⟩

/-- Whatever is read is plain and stands in front of what is left as its encoding. -/
private theorem decodeAt_spelling (M : Reval) (W : WireLimits) (d : Nat) (b b' : Storage)
    (bs rest : List Byte) (v : DataValue)
    (h : DataValue.decodeAt M W d b bs = .ok (v, b', rest)) :
    Plain v /\ bs = v.encodeBody ++ rest :=
  decodeAt_spells M W d h

/-- Everything that success says: `decodeAt_spelling` with `decodeAt_encodeBody`. -/
private theorem decodeAt_sound (M : Reval) (W : WireLimits) (d : Nat) (hd : d <= W.maxDepth)
    (b b' : Storage) (bs rest : List Byte) (v : DataValue)
    (h : DataValue.decodeAt M W d b bs = .ok (v, b', rest)) :
    Plain v /\ Good v /\ Checks M W v /\ v.depth M <= d /\ BudgetLe (v.cost M) b /\
      b' = storageSub b (v.cost M) /\ bs = v.encodeBody ++ rest := by
  obtain ⟨hp, rfl⟩ := decodeAt_spelling M W d b b' bs rest v h
  obtain ⟨he, hg, hf, hs⟩ := reads_of_eq_ok (decodeAt_encodeBody M W v hp d hd b rest) h
  cases he
  exact ⟨hp, hg, hf.1, hs, hf.2, rfl, rfl⟩

/-! ## Whole inputs -/

/-- How `decode` ends on the encoding of a plain value as it stands, not canonicalized:
first the read `r` with all limits, and only then whether the library can hold the
value. -/
public theorem decode_encodeBody (M : Reval) (T : CommandTable) (L : Limits) (v : DataValue)
    (hv : Plain v) :
    exists r : Dec DataValue,
      Reads r (Good v)
        (Checks M (wireLimits L) v /\
          BudgetLe (v.cost M) (Storage.mk L.maxNodes L.maxStorageBytes) /\
            v.encodeBody.length + 1 <= L.maxInputBytes) (v.depth M <= L.maxDepth) v /\
      DataValue.decode M T L (version :: v.encodeBody) =
        r.bind fun w => (need (w.Accepted M T) .invalid).map fun _ => w := by
  refine ⟨(need (v.encodeBody.length + 1 <= L.maxInputBytes) (.resourceLimit .inputBytes)).bind
    fun _ => (DataValue.decodeAt M (wireLimits L) L.maxDepth
      (Storage.mk L.maxNodes L.maxStorageBytes) v.encodeBody).bind fun p =>
        (need (p.2.2 = []) .invalid).map fun _ => p.1, ?_, ?_⟩
  · have hn : DecFitsOrLimit
        (need (v.encodeBody.length + 1 <= L.maxInputBytes) (.resourceLimit .inputBytes))
        (v.encodeBody.length + 1 <= L.maxInputBytes) () :=
      ⟨fun h => need_pos h _, fun h => ⟨.inputBytes, need_neg h _⟩⟩
    have h := decodeAt_encodeBody M (wireLimits L) v hv L.maxDepth (Nat.le_refl _)
      (Storage.mk L.maxNodes L.maxStorageBytes) []
    rw [List.append_nil] at h
    refine reads_congr (reads_bind (reads_of_fitsOrLimit hn) fun _ _ _ => reads_bind h
      fun _ _ _ => reads_map (fun _ => v) (reads_need _)) (by simp) ?_ (by simp)
    exact ⟨fun h => ⟨h.2.1.1, h.2.1.2, h.1⟩, fun h => ⟨h.2.2, ⟨h.1, h.2.1⟩, trivial⟩⟩
  · obtain ⟨bs, hb⟩ := encodeBody_eq_cons v
    rw [hb, decode_cons M T L (tag_isDataTag v), dec_bind_assoc]
    refine congrArg _ (funext fun _ => ?_)
    rw [DataValue.decodeBody, dec_bind_assoc]
    refine congrArg _ (funext fun p => ?_)
    by_cases h : p.2.2 = []
    · rw [need_pos h]
      change (need (p.1.Accepted M T) .invalid).bind (fun _ => .ok p.1) =
        (need (p.1.Accepted M T) .invalid).map fun _ => p.1
      cases need (p.1.Accepted M T) .invalid <;> rfl
    · rw [need_neg h]; rfl

/-- `Fits` in the terms of `decode_encodeBody`. -/
private theorem fits_iff (M : Reval) (L : Limits) (v : DataValue) :
    v.Fits M L <-> (Checks M (wireLimits L) v /\
      BudgetLe (v.cost M) (Storage.mk L.maxNodes L.maxStorageBytes) /\
        v.encodeBody.length + 1 <= L.maxInputBytes) /\ v.depth M <= L.maxDepth := by
  rw [DataValue.Fits, fitsBody_iff]
  exact ⟨fun h => ⟨⟨h.1.1, h.1.2.2, h.2⟩, h.1.2.1⟩, fun h => ⟨⟨h.1.1, h.2, h.1.2.1⟩, h.1.2.2⟩⟩

/-- A plain and good value within the limits is accepted exactly when the library can hold
it. -/
private theorem decode_good (M : Reval) (T : CommandTable) (L : Limits) {v : DataValue}
    (hv : Plain v) (hg : Good v) (hf : v.Fits M L) :
    DataValue.decode M T L (version :: v.encodeBody) =
      (need (v.Accepted M T) .invalid).map fun _ => v := by
  obtain ⟨r, hr, he⟩ := decode_encodeBody M T L v hv
  have hf := (fits_iff M L v).mp hf
  rw [he, reads_eq_ok hr hg hf.1 hf.2, ok_bind]

/-- What is not in canonical form or not well formed fails with `invalid` within the limits,
as long as it has an encoding of its own. -/
public theorem decode_refused (M : Reval) (T : CommandTable) (L : Limits) {v : DataValue}
    (ha : forall a, List.Mem a v.atoms -> a.Canonical) (hs : v.Spelled) (hf : v.Fits M L)
    (hn : Not (v.Canonical /\ v.WellFormed)) :
    DataValue.decode M T L (version :: v.encodeBody) = .error .invalid := by
  have hv := (plain_iff v).mpr ⟨ha, hs⟩
  obtain ⟨r, hr, he⟩ := decode_encodeBody M T L v hv
  have hf := (fits_iff M L v).mp hf
  have hg : Not (Good v) := fun hg => hn ((canonical_wellFormed_iff v).mpr ⟨hv, hg⟩)
  rw [he, reads_eq_invalid hr hg hf.1 hf.2]
  rfl

/-- Everything that success of `decode` says. -/
private theorem decode_spelling (M : Reval) (T : CommandTable) (L : Limits) {bs : List Byte}
    {v : DataValue} (h : DataValue.decode M T L bs = .ok v) :
    Plain v /\ Good v /\ v.Accepted M T /\ v.Fits M L /\ bs = version :: v.encodeBody := by
  match bs, h with
  | ver :: tag :: rest, h =>
    simp only [DataValue.decode, bind_eq_ok_iff, need_eq_ok_iff, exists_const] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · cases h
    simp only [DataValue.decodeBody, bind_eq_ok_iff, need_eq_ok_iff, exists_const,
      Except.ok.injEq] at h
    obtain ⟨_, hl, ⟨w, b, r⟩, hd, hr, ha, rfl⟩ := h
    simp only at hr
    subst hr
    obtain ⟨hp, hg, hf, hs, hc, _, he⟩ := decodeAt_sound M _ _ (Nat.le_refl _) _ _ _ _ _ hd
    rw [List.append_nil] at he
    exact ⟨hp, hg, ha, (fits_iff M L w).mpr ⟨⟨hf, hc, he ▸ hl⟩, hs⟩, congrArg _ he⟩

/-- Every byte of an encoding is one. -/
private theorem encodeBody_bytes (v : DataValue) :
    forall b, List.Mem b v.encodeBody -> b < 256 := by
  let byte (b : Byte) : Bool := decide (b < 256)
  have all {bs : List Byte} (h : forall b, List.Mem b bs -> b < 256) : bs.all byte = true :=
    List.all_eq_true.mpr fun b hb => decide_eq_true (h b hb)
  have nat (n : Nat) := all (encodeNat_lt_256 n)
  have int (z : Int) := all (encodeInt_lt_256 z)
  have name (x : Ident) := all (encodeIdent_lt_256 x)
  have text (chars : List Char) : (encodeText chars).all byte = true :=
    all (mem_append_lt (encodeNat_lt_256 _) (utf8_lt_256 chars))
  have flag (b : Bool) : byte (flagByte b) = true := by cases b <;> rfl
  have code {E : Type} [BEq E] [LawfulBEq E] (table : List E) (h : table.length < 256) (x : E) :
      byte (codeIn table x) = true := decide_eq_true (Nat.lt_of_le_of_lt List.idxOf_le_length h)
  have key (k : MapKey) : (encodeMapKey k).all byte = true := by
    cases k with
    | bool b => cases b <;> rfl
    | integer z => exact int z
    | text s => exact text s.toList
  have head (h : FunctionHead) : h.encode.all byte = true := by
    simp [FunctionHead.encode, nat, name, code modes (by decide)]
  have tree (t : SyntaxTree) : t.encode.all byte = true := by
    induction t using syntaxTree_induct with
    | node s ts ih =>
      have hc : s.code.toList.all byte = true := by cases s <;> rfl
      have hs : s.encode.all byte = true := by
        cases s with
        | constant c => cases c <;> rfl
        | commandcall c operands =>
          have h (o : Operand) : o.encode.all byte = true := by
            cases o with
            | value => rfl
            | word w => exact name w
          have hb : c.bytes.all byte = true := all (utf8_lt_256 _)
          simp [Shape.encode, nat, hb, h]
        | _ =>
          simp [Shape.encode, nat, name, text, flag, key, head, code sumOps (by decide),
            code productOps (by decide), code relations (by decide), code properties (by decide)]
      rw [encode_node]
      simp only [List.all_append, List.all_flatMap, hc, hs, Bool.true_and]
      exact List.all_eq_true.mpr ih
  suffices h : v.encodeBody.all byte = true from
    fun b hb => of_decide_eq_true (List.all_eq_true.mp h b hb)
  have parts {A : Type} {tag : Byte} (ht : byte tag = true) {xs : List A} {f : A -> List Byte}
      (h : forall x, x ∈ xs -> (f x).all byte = true) :
      (encodeParts tag (xs.map f)).all byte = true := by
    simpa [encodeParts, ht, nat] using h
  induction v using dataValue_induct with
  | atom a => rw [encodeBody_atom]; exact all (encodeBody_lt_256 a)
  | text chars => rw [encodeBody_text]; exact text chars
  | list vs ih => rw [encodeBody_list]; exact parts rfl ih
  | tuple vs ih => rw [encodeBody_tuple]; exact parts rfl ih
  | record es ih =>
    rw [encodeBody_record]; exact parts rfl fun e he => by simp [name, ih e he]
  | map es ih => rw [encodeBody_map]; exact parts rfl fun e he => by simp [key, ih e he]
  | function f ih =>
    rw [encodeBody_function, functionBytes_eq]
    simpa [byte, head, tree, nat, name] using ih
  | program t => rw [encodeBody_program]; exact tree t
  | stream g =>
    have h (x : UInt8) : byte x.toNat = true := decide_eq_true x.toNat_lt
    simp [encodeBody_stream, StreamState.encode, nat, h, byte, streamAlgorithm]
  | iterator root ih =>
    rw [encodeBody_iterator]
    refine parts rfl fun row hrow => ?_
    have h (v : DataValue) (hv : v ∈ row.held .list .function) :=
      ih v (mem_stageValues root 0 row hrow v hv)
    cases row with
    | leaf s =>
      rw [rowBytes_leaf]
      cases s with
      | cursor items index =>
        simp [LeafStage.tag, byte, nat, h (.list items) (by simp [StageRow.held, LeafStage.held])]
      | enumeration kind sources k ps done =>
        have hk : byte kind.byte = true := by cases kind <;> rfl
        have hs : forall s, s ∈ sources -> (DataValue.list s).encodeBody.all byte = true :=
          fun s hs => h _ (List.mem_map_of_mem hs)
        simpa [LeafStage.tag, byte, nat, hk, flag, List.flatMap_map] using hs
      | repeats v => simp [LeafStage.tag, byte, h v (by simp [StageRow.held, LeafStage.held])]
      | _ => simp [LeafStage.tag, byte, int]
    | zip l r p =>
      rw [rowBytes_zip]
      cases p with
      | none => simp [zipTag, byte, nat, flag]
      | some v => simp [zipTag, byte, nat, flag, h v List.mem_cons_self]
    | apply k i f =>
      have hf := h (.function f) List.mem_cons_self
      rw [encodeBody_function, List.all_cons, Bool.and_eq_true] at hf
      rw [rowBytes_apply]
      cases k <;> simp [ApplyKind.tag, byte, nat, hf.2]

/-! ## Limits wide enough, and injectivity -/

private theorem checkClassFits_eventual (v : DataValue) :
    Eventual (fun n => v.checkClassFits .permissive (wireGenerous n)) := by
  refine eventual_cons (eventual_list _ _ fun f _ => ?_)
    (eventual_cons (checks := fun _ => []) (eventual_exceeds .depth _) eventual_none)
  cases f with
  | atom a => exact part1Value_eventual a
  | integer z => exact eventual_exceeds .integerBits _
  | string n => exact eventual_exceeds .inputBytes n
  | counter n => exact eventual_exceeds .integerBits n
  | labels n => exact eventual_exceeds .depth n

/-- Some limits are wide enough for all the given values under the permissive parameter.
These are any `WireLimits`, since the fixed widths of `wireLimits` leave some values
out. -/
private theorem exists_wide (vs : List DataValue) :
    exists W : WireLimits, forall v, v ∈ vs ->
      Checks .permissive W v /\ v.depth .permissive <= W.maxDepth := by
  obtain ⟨n, h⟩ := eventual_list
    (fun n v => DataValue.checkClassFits .permissive (wireGenerous n) v) vs
      fun v _ => checkClassFits_eventual v
  refine ⟨wireGenerous n, fun v hv => ?_⟩
  have h := (firstLimitFailure_eq_none_iff _ _).mp (h n (Nat.le_refl n)) v hv
  simp only [DataValue.checkClassFits, firstExceeded_cons, firstExceeded_nil, exceeds_eq_none_iff,
    and_true] at h
  refine ⟨(checks_iff _ _ v).mpr ⟨h.1, (firstLimitFailure_eq_none_iff _ _).mpr fun a _ => ?_⟩, h.2⟩
  unfold Part1Value.checkRecheck
  cases a.revalItem <;> rfl

/-- A plain and good value shares its encoding with no other plain value: limits that are wide
enough read it back. Reading stops at `decodeAt`, since under `decode` neither a value beyond
the fixed widths nor one that the library cannot hold reads back. -/
public theorem encodeBody_injective {v w : DataValue} (hv : Plain v) (hg : Good v) (hw : Plain w)
    (h : v.encodeBody = w.encodeBody) : v = w := by
  obtain ⟨W, hW⟩ := exists_wide [v]
  have hW := hW v List.mem_cons_self
  have h1 := decodeAt_encodeBody .permissive W v hv W.maxDepth (Nat.le_refl _) (v.cost .permissive)
  have h2 := decodeAt_encodeBody .permissive W w hw W.maxDepth (Nat.le_refl _) (v.cost .permissive)
  have he := (reads_of_eq_ok (h2 [])
    (h ▸ reads_eq_ok (h1 []) hg ⟨hW.1, budgetLe_refl _⟩ hW.2)).1
  exact congrArg Prod.fst he

/-! ## Registered statements -/

/-- Proves `CompositeRoundTripAndSoundness`. -/
public theorem compositeRoundTripAndSoundness : CompositeRoundTripAndSoundness := by
  have canon (M : Reval) (T : CommandTable) (L : Limits) (v : DataValue) (hc : v.Canonical)
      (hw : v.WellFormed) (ha : v.Accepted M T) (hf : v.Fits M L) :
      DataValue.decode M T L v.encode = .ok v := by
    have h := (canonical_wellFormed_iff v).mp ⟨hc, hw⟩
    rw [encode_of_canonical hc, decode_good M T L h.1 h.2 hf, need_pos ha]
    rfl
  refine ⟨fun v => cons_lt_256 (by decide) (encodeBody_bytes v.canonicalize), canon,
    fun M T L v hw ha hf => ?_, fun M T L v hw hf => ?_, fun M T L v hw hf ha => ?_,
    fun M T L bs v => ⟨fun h => ?_, ?_⟩⟩
  · rw [DataValue.encode, decode_good M T L (canonicalize_plain hw) (canonicalize_good hw) hf,
      need_pos ha]
    rfl
  · obtain ⟨r, hr, he⟩ := decode_encodeBody M T L _ (canonicalize_plain hw)
    obtain ⟨f, hl⟩ := reads_limit hr (canonicalize_good hw) (mt (fits_iff M L _).mpr hf)
    exact ⟨f, by rw [DataValue.encode, he, hl]; rfl⟩
  · rw [DataValue.encode, decode_good M T L (canonicalize_plain hw) (canonicalize_good hw) hf,
      need_neg ha]
    rfl
  · obtain ⟨hp, hg, ha, hf, rfl⟩ := decode_spelling M T L h
    have hc := (canonical_wellFormed_iff v).mpr ⟨hp, hg⟩
    exact ⟨hc.1, hc.2, ha, hf, (encode_of_canonical hc.1).symm⟩
  · rintro ⟨hc, hw, ha, hf, rfl⟩
    exact canon M T L v hc hw ha hf

/-- Proves `CompositeInjectivityAndDigests`. -/
public theorem compositeInjectivityAndDigests : CompositeInjectivityAndDigests := by
  have inj (v w : DataValue) (hv : v.WellFormed) (hw : w.WellFormed) (h : v.encode = w.encode) :
      v.Same w :=
    encodeBody_injective (canonicalize_plain hv) (canonicalize_good hv) (canonicalize_plain hw)
      (List.cons.inj h).2
  have same (v w : DataValue) (h : v.Same w) : v.encode = w.encode :=
    congrArg (fun u : DataValue => version :: u.encodeBody) h
  refine ⟨fun v w hv hw => ⟨inj v w hv hw, same v w⟩, fun v w hcv hv hcw hw h => ?_,
    fun D hash v w h => congrArg hash (same v w h), fun D hash M T L bs v h => ?_⟩
  · have h := inj v w hv hw h
    rwa [DataValue.Same, canonicalize_eq_self hcv, canonicalize_eq_self hcw] at h
  · exact congrArg hash (((compositeRoundTripAndSoundness.2.2.2.2.2 M T L bs v).mp h).2.2.2.2).symm

/-- Proves `CompositeDepthBoundary`. -/
public theorem compositeDepthBoundary : CompositeDepthBoundary := by
  refine ⟨fun M d => ?_, fun M T L v hc hw ha hf hr hn hb hl => ?_, fun M L v hf => ?_⟩
  · have cons (a : DataValue) (vs : List DataValue) :
        (a.depth M + 1 <= d /\ forall v, v ∈ vs -> v.depth M + 1 <= d) <->
          forall v, v ∈ a :: vs -> v.depth M + 1 <= d := by rw [List.forall_mem_cons]
    have snd {K : Type} (es : List (Prod K DataValue)) :
        (1 <= d /\ forall e, e ∈ es -> e.2.depth M + 1 <= d) <->
          1 <= d /\ forall v, v ∈ es.map Prod.snd -> v.depth M + 1 <= d := by
      rw [List.forall_mem_map]
    exact ⟨fun _ => rfl, fun vs => depth_list M vs d, fun vs => depth_tuple M vs d,
      fun es => (depth_record M es d).trans (snd es), fun es => (depth_map M es d).trans (snd es),
      fun s => depth_leaf M s d, fun l r p => (depth_zip M l r p d).trans
        (and_congr_right fun _ => (and_congr_right fun _ => cons _ _).trans (cons _ _)),
      fun k s f => (depth_apply M k s f d).trans (and_congr_right fun _ =>
        (and_congr_right' (List.forall_mem_singleton
          (p := fun v => DataValue.depth M v + 1 <= d)).symm).trans (cons _ _)),
      fun f => (depth_function M f d).trans (and_congr_right' (snd _)), depth_program M,
      depth_stream M⟩
  · have h := (canonical_wellFormed_iff v).mp ⟨hc, hw⟩
    obtain ⟨r, hr', he⟩ := decode_encodeBody M T L v h.1
    rw [encode_of_canonical hc] at hl ⊢
    have hf : Checks M (wireLimits L) v /\
        BudgetLe (v.cost M) (Storage.mk L.maxNodes L.maxStorageBytes) /\
          v.encodeBody.length + 1 <= L.maxInputBytes :=
      ⟨(checks_iff M (wireLimits L) v).mpr ⟨hf, hr⟩, ⟨hn, hb⟩, hl⟩
    rw [he]
    by_cases hd : v.depth M <= L.maxDepth
    · rw [reads_eq_ok hr' h.2 hf hd, ok_bind, need_pos ha, ite_eq_left hd]; rfl
    · rw [reads_eq_depth hr' h.2 hf hd, ite_eq_right hd]; rfl
  · rw [DataValue.checkClassFits, hf]
    by_cases hd : v.depth M <= L.maxDepth
    · have h : exceeds .depth (wireLimits L).maxDepth (v.depth M) = none :=
        (exceeds_eq_none_iff _ _ _).mpr hd
      rw [h, ite_eq_left hd]; rfl
    · have h : exceeds .depth (wireLimits L).maxDepth (v.depth M) = some .depth :=
        ite_eq_left (Nat.lt_of_not_le hd)
      rw [h, ite_eq_right hd]; rfl

/-! The last three claims of `MapKeyTagAndCanonicalOrder`. -/

public theorem decode_map_ascends (M : Reval) (T : CommandTable) (L : Limits) (bs : List Byte)
    (es : List (Prod MapKey DataValue)) (h : DataValue.decode M T L bs = .ok (.map es)) :
    es.Pairwise fun a b => a.1.ltDec b.1 = true :=
  List.pairwise_map.mp (of_decide_eq_true ((good_map es).mp (decode_spelling M T L h).2.1).1)

public theorem decode_record_ascends (M : Reval) (T : CommandTable) (L : Limits) (bs : List Byte)
    (es : List (Prod Ident DataValue)) (h : DataValue.decode M T L bs = .ok (.record es)) :
    es.Pairwise fun a b => compareString a.1.name b.1.name = .lt :=
  have h := ((good_record es).mp (decode_spelling M T L h).2.1).1
  (List.pairwise_map.mp (of_decide_eq_true h)).imp fun h => (ident_ltDec_iff _ _).mp h

public theorem decode_unordered (M : Reval) (T : CommandTable) (L : Limits) (v : DataValue)
    (ha : forall a, List.Mem a v.atoms -> a.Canonical) (hs : v.Spelled) (hf : v.Fits M L)
    (hk : v.keysAscend = false) :
    DataValue.decode M T L (version :: v.encodeBody) = .error .invalid :=
  decode_refused M T L ha hs hf fun h => Bool.false_ne_true (hk.symm.trans h.1.2)

end Kalyx.Proofs.Encoding.CompositeRoundTrip
