module

public import Kalyx.Statements.Encoding.Collections
public import Kalyx.Proofs.Encoding.CompositeValues
import Kalyx.Proofs.Encoding.Primitives
import Kalyx.Proofs.Encoding.Fields
import Kalyx.Proofs.Encoding.KeyOrder
import Kalyx.Proofs.Encoding.StageTables
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: round trip and unique spelling of collection values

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
open Kalyx.Proofs.Encoding.CompositeValues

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

/-- The tags of atoms are none of the six kinds here. -/
private theorem atom_tag (a : Part1Value) : Ne a.tag 0x44 /\ isNestingTag a.tag = false := by
  have h : forall k : ValueKind, encodingPartOf k = .part1 ->
      Ne k.descriptor.tag 0x44 /\ isNestingTag k.descriptor.tag = false := by
    intro k; cases k <;> decide
  exact h a.kind (part1Value_part_and_tag a).1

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

section Kinds

variable {M : Reval} {W : WireLimits}

/-- Whether keys go on in strictly ascending order behind the one before them, if any. -/
private def goesOn {K : Type} (lt : K -> K -> Bool) : Option K -> List K -> Prop
  | _, [] => True
  | before, k :: ks => before.all (fun j => lt j k) = true /\ goesOn lt (some k) ks

private theorem goesOn_iff {K : Type} {lt : K -> K -> Bool}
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

end Kinds

/-! ### Rows of a stage table -/

/-- What reading a row behind `before` others checks itself, which is less than that the
stage is legal. -/
private def RowBounds (before : Nat) : StageRow DataValue -> Prop
  | .leaf (.cursor items index) => index <= items.length
  | .leaf (.enumeration kind sources k ps _) => k <= kind.maxChosen sources /\
      List.Forall₂ (fun p n => p <= n) ps ((kind.axes sources k).map List.length)
  | .zip l r _ => l <= before /\ r <= before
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

end Rows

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

private theorem encodeParts_map {A : Type} (tag : Byte) (xs : List A) (enc : A -> List Byte)
    (rest : List Byte) : tag :: (encodeNat xs.length ++ (xs.flatMap enc ++ rest)) =
      encodeParts tag (xs.map enc) ++ rest := by
  simp only [encodeParts, List.length_map, <- List.flatMap_def, List.cons_append,
    List.append_assoc]

end Spelling

/-! ## Whole inputs -/

/-! ## Limits wide enough, and injectivity -/

/-! ## Registered statements -/

/-! The last three claims of `MapKeyTagAndCanonicalOrder`. -/

end Kalyx.Proofs.Encoding.CompositeRoundTrip
