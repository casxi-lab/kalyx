module

public import Kalyx.Statements.Encoding.Iterators
import Kalyx.Proofs.Encoding.Primitives
import Kalyx.Proofs.Encoding.Values
import Kalyx.Proofs.Encoding.RoundTrip
import Kalyx.Proofs.Encoding.Monotonicity
import Kalyx.Proofs.Encoding.CompositeValues
import Kalyx.Proofs.Encoding.KeyOrder
import Kalyx.Proofs.Encoding.StageTables
import Kalyx.Proofs.Encoding.Stepping
import Kalyx.Proofs.Encoding.CompositeRoundTrip
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: iterators

One theorem for each registered statement of `Kalyx.Statements.Encoding.Iterators`.

* The stage table: the facts about tables and positions come from `StageTables`. A table
  that is not one of a tree is read with limits that leave room for all its rows
  (`readStages_ends`), so that either a row fails with `invalid` or the rows end with a
  stack of other than one tree.
* Going on after decoding: the round trip gives the same state back, or its canonical form,
  and `Stepping` says what this one does.
-/

namespace Kalyx.Proofs.Encoding.Iterators

open Kalyx.Spec.Fields (Storage)
open Kalyx.Spec.Value (Limits containerOverhead storageAdd storageZero)
open Kalyx.Spec.Encoding
open Kalyx.Statements.Encoding
open Kalyx.Proofs.Encoding.Primitives
open Kalyx.Proofs.Encoding.Values
open Kalyx.Proofs.Encoding.RoundTrip
open Kalyx.Proofs.Encoding.Monotonicity
open Kalyx.Proofs.Encoding.CompositeValues
open Kalyx.Proofs.Encoding.KeyOrder
open Kalyx.Proofs.Encoding.StageTables
open Kalyx.Proofs.Encoding.Stepping
open Kalyx.Proofs.Encoding.CompositeRoundTrip

/-! ## The rows of a whole input -/

/-- An input of `n` rows fails as these do, when the limits leave room for its head. -/
private theorem decode_rows (M : Reval) (T : CommandTable) (L : Limits) {n d : Nat}
    (bs : List Byte) {e : Rejection}
    (hn : n + 1 <= L.maxNodes) (hb : 8 <= L.maxStorageBytes) (hd : L.maxDepth = d + 1)
    (hl : (version :: 0x49 :: encodeNat n ++ bs).length <= L.maxInputBytes)
    (h : (readStages M (wireLimits L) (DataValue.decodeAt M (wireLimits L) d) (d + 1) n []
        (storageSub (Storage.mk L.maxNodes L.maxStorageBytes) containerOverhead) bs).bind (fun p =>
          match p.1 with
          | [root] => .ok (DataValue.iterator root, p.2)
          | _ => .error .invalid) = .error e) :
    DataValue.decode M T L (version :: 0x49 :: encodeNat n ++ bs) = .error e := by
  have hc : n <= (storageSub (Storage.mk L.maxNodes L.maxStorageBytes) containerOverhead).nodes :=
    Nat.le_sub_of_add_le hn
  have hp := decodeAt_parts M (wireLimits L) d (Storage.mk L.maxNodes L.maxStorageBytes)
    (tag := 0x49) rfl (List.replicate n []) bs
  rw [show encodeParts 0x49 (List.replicate n []) ++ bs = 0x49 :: (encodeNat n ++ bs) by
      simp [encodeParts], charge_of_le ⟨Nat.le_trans (Nat.le_add_left 1 n) hn, hb⟩, ok_bind,
    readSize_encodeNat, List.length_replicate, ite_eq_left hc, ok_bind,
    List.flatten_replicate_nil, List.nil_append] at hp
  change DataValue.decode M T L (version :: 0x49 :: (encodeNat n ++ bs)) = _
  rw [decode_cons M T L rfl, need_pos (show (encodeNat n ++ bs).length + 2 <= _ from hl), ok_bind,
    DataValue.decodeBody, hd, hp.trans h]
  rfl

/-- An input fails as its first row does. -/
private theorem decode_firstRow (M : Reval) (T : CommandTable) (L : Limits) {n : Nat}
    {bs : List Byte} {e : Rejection}
    (hn : n + 2 <= L.maxNodes) (hb : 8 <= L.maxStorageBytes) (hd : 1 <= L.maxDepth)
    (hl : (version :: 0x49 :: encodeNat (n + 1) ++ bs).length <= L.maxInputBytes)
    (h : forall (read : Reader DataValue) (b : Storage), b.nodes + 1 = L.maxNodes ->
      readRow (wireLimits L) read 0 b bs = .error e) :
    DataValue.decode M T L (version :: 0x49 :: encodeNat (n + 1) ++ bs) = .error e := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hd
  refine decode_rows M T L bs hn hb hd hl ?_
  rw [readStages, show rowsOf ([] : List (Stage DataValue)) = 0 from rfl,
    h _ _ (Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left 1 (n + 1)) hn))]
  rfl

private theorem readSource_tag (read : Reader DataValue) (b : Storage) {t : Byte} (ht : Ne t 0x45)
    (rest : List Byte) : readSource read b (t :: rest) =
      .error (if (ReservedSlot.ofTag? t).isSome then .unsupported else .invalid) := by
  rw [readSource]
  cases ReservedSlot.ofTag? t with
  | some _ => rfl
  | none => rw [need_neg ht]; rfl

private theorem readRow_enumeration (W : WireLimits) (read : Reader DataValue) (b : Storage)
    {t : Byte} (ht : Ne t 0x45) (kind : EnumKind) {m : Nat} (hm : m + 1 <= b.nodes)
    (rest : List Byte) :
    readRow W read 0 b (0x04 :: kind.byte :: encodeNat (m + 1) ++ t :: rest) =
      .error (if (ReservedSlot.ofTag? t).isSome then .unsupported else .invalid) := by
  have hk (bs : List Byte) : readEnumByte EnumKind.ofByte (kind.byte :: bs) = .ok (kind, bs) := by
    cases kind <;> rfl
  have he : readEnumeration read b (kind.byte :: (encodeNat (m + 1) ++ t :: rest)) =
      .error (if (ReservedSlot.ofTag? t).isSome then .unsupported else .invalid) := by
    simp only [readEnumeration, hk, ok_bind, readSize_encodeNat, ite_eq_left hm, readMany,
      readSource_tag read b ht]
    rfl
  change (readEnumeration read b (kind.byte :: (encodeNat (m + 1) ++ t :: rest))).map _ = _
  rw [he]
  rfl

/-! ## Tables that are not those of a tree -/

/-- Reading `rows` onto `stack`, with the budget `c` and the depth `D` at least, fails with
`invalid` or ends with the stack that they make. -/
private def Ends (M : Reval) (rows : List (StageRow DataValue)) (stack : List (Stage DataValue))
    (c : Storage) (D : Nat) : Prop :=
  forall (W : WireLimits) (d : Nat) (b : Storage) (rest : List Byte),
    (forall row, row ∈ rows -> ChecksRow M W row) -> d <= W.maxDepth -> D <= d -> BudgetLe c b ->
    readStages M W (DataValue.decodeAt M W d) (d + 1) rows.length stack b
        (rows.flatMap rowBytes ++ rest) = .error .invalid \/
      exists out b', rows.foldlM pushRow stack = some out /\
        readStages M W (DataValue.decodeAt M W d) (d + 1) rows.length stack b
          (rows.flatMap rowBytes ++ rest) = .ok (out, b', rest)

private theorem readStages_row_ends (M : Reval) (stack : List (Stage DataValue))
    (row : StageRow DataValue) (hr : PlainRow row)
    (hg : forall v, v ∈ row.held .list .function -> Good v) :
    exists (c : Storage) (D : Nat), forall (W : WireLimits) (d : Nat) (b : Storage)
      (rest : List Byte), ChecksRow M W row -> d <= W.maxDepth -> D <= d -> BudgetLe c b ->
      let r := readStages M W (DataValue.decodeAt M W d) (d + 1) 1 stack b (rowBytes row ++ rest)
      r = .error .invalid \/
        exists out, pushRow stack row = some out /\ r = .ok (out, storageSub b c, rest) := by
  by_cases ht : exists root below, pushRow stack row = some (root :: below)
  · obtain ⟨root, below, hp⟩ := ht
    refine ⟨storageAdd (heldCost M row) root.own, (DataValue.iterator root).depth M,
      fun W d b rest hc hd hD hb => ?_⟩
    have h := readStages_row M W stack row hr d hd b rest
    simp only [hp] at h
    by_cases hl : root.rootLegal = true
    · exact .inr ⟨_, hp, reads_eq_ok h ⟨hl, hg⟩ ⟨hc, hb⟩ (Nat.le_succ_of_le hD)⟩
    · exact .inl (reads_eq_invalid h (fun h => hl h.1) ⟨hc, hb⟩ (Nat.le_succ_of_le hD))
  · refine ⟨heldCost M row, (DataValue.list (row.held .list .function)).depth M,
      fun W d b rest hc hd hD hb => .inl ?_⟩
    have h := readStages_row M W stack row hr d hd b rest
    dsimp only at h
    split at h
    · next root below hp => exact absurd ⟨root, below, hp⟩ ht
    · exact reads_eq_invalid (h ([], b, [])) id ⟨hc, hb⟩
        fun v hv => Nat.le_of_succ_le (((depth_list M _ _).mp hD).2 v hv)

private theorem readStages_ends (M : Reval) (rows : List (StageRow DataValue))
    (h : forall row, row ∈ rows ->
      PlainRow row /\ forall v, v ∈ row.held .list .function -> Good v)
    (stack : List (Stage DataValue)) : exists c D, Ends M rows stack c D := by
  induction rows generalizing stack with
  | nil => exact ⟨storageZero, 0, fun _ _ b _ _ _ _ _ => .inr ⟨stack, b, rfl, rfl⟩⟩
  | cons row rows ih =>
    obtain ⟨hr, h⟩ := List.forall_mem_cons.mp h
    obtain ⟨c, D, h1⟩ := readStages_row_ends M stack row hr.1 hr.2
    obtain ⟨c', D', h2⟩ : exists c D, forall out, pushRow stack row = some out ->
        Ends M rows out c D := by
      cases pushRow stack row with
      | none => exact ⟨storageZero, 0, fun _ h => by cases h⟩
      | some out =>
        obtain ⟨c, D, h⟩ := ih h out
        exact ⟨c, D, fun _ he => by cases he; exact h⟩
    refine ⟨storageAdd c c', max D D', fun W d b rest hc hd hD hb => ?_⟩
    obtain ⟨hc, hc'⟩ := List.forall_mem_cons.mp hc
    have hb1 := budgetLe_trans (budgetLe_add_left c c') hb
    rw [List.length_cons, Nat.add_comm rows.length 1, readStages_add, List.flatMap_cons,
      List.append_assoc, List.foldlM_cons]
    rcases h1 W d b (rows.flatMap rowBytes ++ rest) hc hd (by omega) hb1 with he | ⟨out, hp, he⟩
    · exact .inl (by rw [he]; rfl)
    · rw [he, ok_bind, hp]
      exact h2 out hp W d _ rest hc' hd (by omega) ((budgetLe_sub_iff hb1).mpr hb)

private theorem exists_bound {A : Type} (f : A -> Nat) (xs : List A) :
    exists n, forall x, x ∈ xs -> f x <= n := by
  induction xs with
  | nil => exact ⟨0, fun _ h => by cases h⟩
  | cons x xs ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨max (f x) n, List.forall_mem_cons.mpr
      ⟨Nat.le_max_left _ _, fun y hy => Nat.le_trans (h y hy) (Nat.le_max_right _ _)⟩⟩

private theorem exists_larger (L : Limits) (n : Nat) : exists L' : Limits, LimitsLe L L' /\
    n <= L'.maxInputBytes /\ n <= L'.maxNodes /\ n <= L'.maxStorageBytes /\
      n <= L'.maxIntegerBits /\ exists d, L'.maxDepth = d + 1 /\ n <= d :=
  ⟨{ maxWork := L.maxWork
     maxInputBytes := L.maxInputBytes + n
     maxOutputBytes := L.maxOutputBytes
     maxDepth := L.maxDepth + n + 1
     maxNodes := L.maxNodes + n
     maxStorageBytes := L.maxStorageBytes + n
     maxIntegerBits := L.maxIntegerBits + n
     maxExponent := L.maxExponent
     maxFrames := L.maxFrames },
    ⟨Nat.le_add_right _ _, Nat.le_refl _, Nat.le_add_right _ (n + 1), Nat.le_add_right _ _,
      Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_refl _, Nat.le_refl _⟩,
    Nat.le_add_left _ _, Nat.le_add_left _ _, Nat.le_add_left _ _, Nat.le_add_left _ _,
    _, rfl, Nat.le_add_left _ _⟩

private theorem checks_mono {M : Reval} {L L' : Limits} (hL : LimitsLe L L') {v : DataValue}
    (h : Checks M (wireLimits L) v) : Checks M (wireLimits L') v := by
  refine ⟨h.1, fun f hf => ?_⟩
  have h := h.2 f hf
  cases f with
  | atom a =>
    exact ⟨checkFields_mono M (wireLimits_mono hL) a h.1, checkRecheck_mono M hL a h.2⟩
  | integer z => exact Nat.le_trans h hL.integerBits
  | string n => exact Nat.le_trans h hL.inputBytes
  | counter n => exact Nat.le_trans h (wireLimits_mono hL).iterations
  | labels n => exact Nat.le_trans h hL.depth

private theorem decode_otherTable (M : Reval) (T : CommandTable) (L : Limits)
    (rows : List (StageRow DataValue))
    (h : forall row, row ∈ rows ->
      (match row with
        | .leaf s => s.spelled = true
        | .zip .. | .apply .. => True) /\
      forall v, v ∈ row.held .list .function -> v.Canonical /\ v.WellFormed /\ v.FitsBody M L)
    (hs : stageOfRows rows = none) :
    exists L', LimitsLe L L' /\ DataValue.decode M T L' (encodeTable rows) = .error .invalid := by
  have hr (row : StageRow DataValue) (hm : row ∈ rows) :
      PlainRow row /\ forall v, v ∈ row.held .list .function -> Good v := by
    obtain ⟨h1, h2⟩ := h row hm
    have hv (v : DataValue) (hv : v ∈ row.held .list .function) :=
      (canonical_wellFormed_iff v).mp ⟨(h2 v hv).1, (h2 v hv).2.1⟩
    exact ⟨⟨by cases row <;> exact h1, fun v h => (hv v h).1⟩, fun v h => (hv v h).2⟩
  obtain ⟨c, D, he⟩ := readStages_ends M rows hr []
  obtain ⟨B, hB⟩ := exists_bound (fun z : Int => z.natAbs.size) (rows.flatMap fun
    | .leaf s => s.numbers
    | .zip .. | .apply .. => [])
  obtain ⟨n, hn⟩ : exists n, n =
    (encodeTable rows).length + rows.length + c.nodes + c.bytes + D + B + 8 := ⟨_, rfl⟩
  obtain ⟨L', hL, hi, ho, hb, hz, d, hd, hdn⟩ := exists_larger L n
  refine ⟨L', hL, ?_⟩
  have ht : encodeTable rows =
      version :: 0x49 :: encodeNat rows.length ++ (rows.flatMap rowBytes ++ []) := by
    change version :: encodeParts 0x49 (rows.map rowBytes) = _
    rw [encodeParts, List.length_map, List.append_nil, List.flatMap_def]
    rfl
  have he := he (wireLimits L') d (storageSub (Storage.mk L'.maxNodes L'.maxStorageBytes)
    containerOverhead) [] (fun row hm => ⟨?_, fun v hv =>
      checks_mono hL ((fitsBody_iff M L v).mp ((h row hm).2 v hv).2.2).1⟩)
    (Nat.le_trans (Nat.le_succ d) (Nat.le_of_eq hd.symm)) (by omega)
    ⟨Nat.le_sub_of_add_le (by simp only [containerOverhead]; omega),
      Nat.le_sub_of_add_le (by simp only [containerOverhead]; omega)⟩
  · rw [ht]
    refine decode_rows M T L' _ (by omega) (by omega) hd (by rw [<- ht]; omega) ?_
    rcases he with he | ⟨out, b, ho, he⟩
    · rw [he]; rfl
    · rw [he, ok_bind]
      match out, ho with
      | [], _ => rfl
      | [root], ho => rw [stageOfRows, ho] at hs; cases hs
      | _ :: _ :: _, _ => rfl
  · cases row with
    | leaf s =>
      exact fun z hs => Nat.le_trans (hB z (List.mem_flatMap.mpr ⟨_, hm, hs⟩))
        (Nat.le_trans (by omega) hz)
    | zip | apply => trivial

/-- Proves `IteratorCanonicalStages`. -/
public theorem iteratorCanonicalStages : IteratorCanonicalStages := by
  refine ⟨fun _ => stageOfRows_rows, fun _ _ _ => rows_of_stageOfRows, fun _ s =>
    ⟨rows_length s 0, fun i l r p h => ?_, fun i j k f h => ?_,
      fun i hi => ?_⟩, fun kind lengths =>
      ⟨fun ps => (mem_tuples kind lengths [] ps).symm, tuples_pairwise kind lengths []⟩,
    decode_otherTable,
    fun M T L _ ha hs hf hw => decode_refused M T L ha hs hf fun h => hw h.2,
    fun M T L n t rest => ?_⟩
  · have h := rows_zip h
    exact ⟨h.1, by omega⟩
  · exact (rows_apply h).trans (Nat.zero_add i)
  · rw [countP_names, ite_eq_left ⟨Nat.zero_le i, by omega⟩]
  · dsimp only
    intro hn hb hd
    refine ⟨fun ht hl => decode_firstRow M T L hn hb hd hl fun read b _ => ?_, fun ht =>
      ⟨fun hl => decode_firstRow M T L hn hb hd hl fun read b _ => ?_, fun kind m hm hl =>
        decode_firstRow M T L hn hb hd hl fun read b hb =>
          readRow_enumeration _ read b ht kind (by omega) rest⟩⟩
    · have ht : Not (t ∈ [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07]) := ht
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
      simp only [readRow, zipTag, ht, ite_false]
    · change (readSource read b (t :: rest)).bind _ = _
      rw [readSource_tag read b ht]
      rfl

/-! ## Going on after decoding -/

/-- Proves `IteratorResumption`. -/
public theorem iteratorResumption : IteratorResumption := by
  refine ⟨fun M T apply ha => ⟨fun hM L s n hc hw hs hf => ⟨s.after apply n, ?_, fun m =>
    ⟨(outcomes_drop s n m).symm, (after_add s n m).symm⟩⟩, fun L s n w hw h => ?_, fun s =>
      ⟨keeps_wellFormed ha.wellFormed s, keeps_canonical ha.canonical s,
        fun hM => keeps_accepted hM ha.accepted s⟩⟩, fun _ _ => advance_ended⟩
  · exact compositeRoundTripAndSoundness.2.1 M T L _
      (keeps_after (keeps_canonical ha.canonical) hc n)
      (keeps_after (keeps_wellFormed ha.wellFormed) hw n)
      (keeps_after (keeps_accepted hM ha.accepted) hs n) hf
  · refine ⟨(stageMap DataValue.canonicalize (s.after apply n)).sorted, ?_, fun m => by
      rw [outcomes_canonicalize ha.canonicalize, outcomes_drop]⟩
    obtain ⟨r, hr, he⟩ := decode_encodeBody M T L _
      (canonicalize_plain (keeps_after (keeps_wellFormed ha.wellFormed) hw n))
    rw [DataValue.encode, he] at h
    obtain ⟨u, hu, h⟩ := (bind_eq_ok_iff _ _ _).mp h
    obtain ⟨_, _, h⟩ := (map_eq_ok_iff _ _ _).mp h
    rw [<- h, (reads_of_eq_ok hr hu).1, canonicalize_iterator]

end Kalyx.Proofs.Encoding.Iterators
