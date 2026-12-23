module

public import Kalyx.Statements.Encoding.Collections
import Kalyx.Proofs.Encoding.Values
import Kalyx.Proofs.Encoding.Monotonicity
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: collection values under larger limits

Proves `CompositeLimitMonotonicity`: each reader of
`Kalyx.Spec.Encoding.CollectionCodec` keeps every outcome but a resource limit under
larger limits, a larger budget and more depth, with the combinators of
`Kalyx.Proofs.Encoding.Monotonicity`.
-/

namespace Kalyx.Proofs.Encoding.CompositeMonotonicity

open Kalyx.Spec.Fields (Storage)
open Kalyx.Spec.Value (Limits)
open Kalyx.Spec.Encoding
open Kalyx.Statements.Encoding
open Kalyx.Proofs.Encoding.Values
open Kalyx.Proofs.Encoding.Monotonicity

/-! ## Texts and keys -/

private theorem decodeText_mono {l l' : Nat} (hl : l <= l') (bs : List Byte) :
    DecMono (decodeText l bs) (decodeText l' bs) :=
  decMono_bind (readSize_decMono .inputBytes hl bs) fun _ => decMono_refl _

private theorem decodeMapKey_mono {W W' : WireLimits} (hW : WireLe W W') :
    forall bs, DecMono (decodeMapKey W bs) (decodeMapKey W' bs)
  | 0x01 :: bs => decMono_map _ (decodeInt_decMono hW.limits.integerBits false bs)
  | 0x02 :: bs => decMono_map _ (decodeText_mono hW.limits.inputBytes bs)
  | [] | 0x00 :: _ | (_ + 3) :: _ => decMono_refl _

/-! ## Parts, one after the other -/

/-- Two readers of the same parts, of which the second one has the larger limits. -/
private def ReaderMono {A : Type} (read read' : Reader A) : Prop :=
  forall b b', BudgetLe b b' -> forall bs, StateDecMono (read b bs) (read' b' bs)

/-- A reader that charges nothing, at the end of one that does. -/
private theorem decMono_map_state {A B : Type} {r r' : Dec A} (h : DecMono r r')
    {g g' : A -> Prod B (Prod Storage (List Byte))}
    (hg : forall a, StateDecMono (.ok (g a)) (.ok (g' a))) :
    StateDecMono (r.map g) (r'.map g') := by
  have he (s : Dec A) (g : A -> Prod B (Prod Storage (List Byte))) :
      s.map g = s.bind fun x => .ok (g x) := by cases s <;> rfl
  rw [he, he]; exact decMono_bind_state h hg

private theorem readMany_mono {A : Type} {read read' : Reader A} (h : ReaderMono read read')
    (n : Nat) : ReaderMono (readMany read n) (readMany read' n) := by
  induction n with
  | zero => exact fun _ _ hb bs => stateDecMono_ok [] hb bs
  | succ n ih =>
    exact fun b b' hb bs => stateDecMono_bind (h b b' hb bs) fun x b1 b1' rest hb1 =>
      stateDecMono_map (x :: .) (ih b1 b1' hb1 rest)

section Parts

variable {read read' : Reader DataValue} (h : ReaderMono read read')

include h

private theorem readEntries_mono {K : Type}
    {readKey readKey' : List Byte -> Dec (Prod K (List Byte))}
    (hk : forall bs, DecMono (readKey bs) (readKey' bs)) (lt : K -> K -> Bool) (bytes : K -> Nat)
    (before : Option K) (n : Nat) :
    ReaderMono (readEntries readKey lt bytes read before n)
      (readEntries readKey' lt bytes read' before n) := by
  induction n generalizing before with
  | zero => exact fun _ _ hb bs => stateDecMono_ok [] hb bs
  | succ n ih =>
    exact fun b b' hb bs => decMono_bind_state (hk bs) fun pk =>
      decMono_bind_state (decMono_refl _) fun _ => charge_bind_state_mono _ hb fun b1 b1' hb1 =>
        stateDecMono_bind (h b1 b1' hb1 pk.2) fun v b2 b2' rest hb2 =>
          stateDecMono_map ((pk.1, v) :: .) (ih (some pk.1) b2 b2' hb2 rest)

private theorem readSource_mono : ReaderMono (readSource read) (readSource read') := by
  intro b b' hb bs
  cases bs with
  | nil => exact stateDecMono_refl _
  | cons tag bs =>
    dsimp only [readSource]
    cases ReservedSlot.ofTag? tag with
    | some _ => exact stateDecMono_refl _
    | none =>
      refine decMono_bind_state (decMono_refl _) fun _ =>
        stateDecMono_bind (h b b' hb (tag :: bs)) fun v b1 b1' rest hb1 => ?_
      cases v with
      | list items => exact stateDecMono_ok items hb1 rest
      | _ => exact stateDecMono_refl _

private theorem readEnumeration_mono : ReaderMono (readEnumeration read) (readEnumeration read') :=
  fun b b' hb _ => decMono_bind_state (decMono_refl _) fun pe =>
    decMono_bind_state (readSize_decMono .nodes hb.1 pe.2) fun pn =>
      stateDecMono_bind (readMany_mono (readSource_mono h) pn.1 b b' hb pn.2) fun _ _ _ _ hb1 =>
        decMono_bind_state (decMono_refl _) fun _ => decMono_bind_state (decMono_refl _) fun _ =>
          decMono_map_state (decMono_refl _) fun _ => stateDecMono_ok _ hb1 _

private theorem readRow_mono {W W' : WireLimits} (hW : WireLe W W') (before : Nat) :
    ReaderMono (readRow W read before) (readRow W' read' before) := by
  intro b b' hb bs
  cases bs with
  | nil => exact stateDecMono_refl _
  | cons tag bs =>
    have int := decodeInt_decMono hW.limits.integerBits false
    dsimp only [readRow]
    split
    · exact stateDecMono_bind (readSource_mono h b b' hb bs) fun _ _ _ _ hb1 =>
        decMono_map_state (decMono_refl _) fun _ => stateDecMono_ok _ hb1 _
    split
    · exact decMono_bind_state (int bs) fun pn => decMono_bind_state (int pn.2) fun pe =>
        decMono_map_state (int pe.2) fun _ => stateDecMono_ok _ hb _
    split
    · exact decMono_bind_state (int bs) fun pn =>
        decMono_map_state (int pn.2) fun _ => stateDecMono_ok _ hb _
    split
    · refine decMono_bind_state (decMono_refl _) fun pl => decMono_bind_state (decMono_refl _)
        fun pr => decMono_bind_state (decMono_refl _) fun pf => ?_
      split
      · exact stateDecMono_map (fun v => StageRow.zip pl.1 pr.1 (some v)) (h b b' hb pf.2)
      · exact stateDecMono_ok _ hb pf.2
    split
    · exact stateDecMono_map StageRow.leaf (readEnumeration_mono h b b' hb bs)
    split
    · exact stateDecMono_map (fun v => StageRow.leaf (.repeats v)) (h b b' hb bs)
    · exact stateDecMono_refl _

variable (M : Reval) {W W' : WireLimits} (hW : WireLe W W') {depth depth' : Nat}
  (hd : depth <= depth')

include hW hd

private theorem readStages_mono (n : Nat) (stack : List (Stage DataValue)) :
    ReaderMono (readStages M W read depth n stack) (readStages M W' read' depth' n stack) := by
  induction n generalizing stack with
  | zero => exact fun _ _ hb bs => stateDecMono_ok stack hb bs
  | succ n ih =>
    refine fun b b' hb bs => stateDecMono_bind (readRow_mono h hW (rowsOf stack) b b' hb bs)
      fun row b1 b1' rest hb1 => ?_
    dsimp only
    match pushRow stack row with
    | none | some [] => exact stateDecMono_refl _
    | some (root :: below) =>
      exact decMono_bind_state (decMono_refl _) fun _ =>
        decMono_bind_state (need_resourceLimit_mono (Nat.le_trans . hd) .depth) fun _ =>
          charge_bind_state_mono _ hb1 fun b2 b2' hb2 => ih (root :: below) b2 b2' hb2 rest

private theorem readParts_mono (tag n : Nat) :
    ReaderMono (readParts M W read depth tag n) (readParts M W' read' depth' tag n) := by
  intro b b' hb bs
  unfold readParts
  split
  · exact stateDecMono_map DataValue.list (readMany_mono h n b b' hb bs)
  split
  · exact stateDecMono_map DataValue.tuple (readMany_mono h n b b' hb bs)
  split
  · exact stateDecMono_map DataValue.record
      (readEntries_mono h (decodeIdent_decMono .inputBytes hW.limits.inputBytes) _ _ none n b b' hb
        bs)
  split
  · exact stateDecMono_map DataValue.map
      (readEntries_mono h (decodeMapKey_mono hW) _ _ none n b b' hb bs)
  · exact stateDecMono_bind (readStages_mono h M hW hd n [] b b' hb bs) fun trees _ _ rest hb1 =>
      match trees with
      | [_] => stateDecMono_ok _ hb1 rest
      | [] | _ :: _ :: _ => stateDecMono_refl _

end Parts

/-! ## Values and whole inputs -/

private theorem decodeAt_mono (M : Reval) {W W' : WireLimits} (hW : WireLe W W') (d d' : Nat)
    (hd : d <= d') : ReaderMono (DataValue.decodeAt M W d) (DataValue.decodeAt M W' d') := by
  induction d using Nat.strongRecOn generalizing d' with
  | ind d ih =>
    intro b b' hb bs
    rw [DataValue.decodeAt.eq_def M W d, DataValue.decodeAt.eq_def M W' d']
    cases bs with
    | nil => exact stateDecMono_refl _
    | cons tag bs =>
      dsimp only
      cases ReservedSlot.ofTag? tag with
      | some _ => exact stateDecMono_refl _
      | none =>
        dsimp only
        split
        · exact decMono_bind_state (decodeText_mono hW.limits.inputBytes bs) fun p =>
            charge_map_state_mono _ _ p.2 hb
        split
        · cases d with
          | zero => exact stateDecMono_rl
          | succ d => cases d' with
            | zero => cases hd
            | succ d' =>
              have ih := ih d (Nat.lt_succ_self d) d' (Nat.le_of_succ_le_succ hd)
              exact charge_bind_state_mono _ hb fun b1 b1' hb1 =>
                decMono_bind_state (readSize_decMono .nodes hb1.1 bs) fun pn =>
                  readParts_mono ih M hW hd tag pn.1 b1 b1' hb1 pn.2
        · exact stateDecMono_bind (decodeValue_mono M hW hb (tag :: bs)) fun _ _ _ _ hb1 =>
            decMono_map_state (need_resourceLimit_mono (Nat.le_trans . hd) .depth) fun _ =>
              stateDecMono_ok _ hb1 _

private theorem decodeBody_mono (M : Reval) {L L' : Limits} (hL : LimitsLe L L') (bs : List Byte) :
    DecMono (DataValue.decodeBody M L bs) (DataValue.decodeBody M L' bs) := by
  have h := decodeAt_mono M (wireLimits_mono hL) _ _ hL.depth
    (Storage.mk L.maxNodes L.maxStorageBytes) (Storage.mk L'.maxNodes L'.maxStorageBytes)
      ⟨hL.nodes, hL.storageBytes⟩ bs
  unfold DataValue.decodeBody
  cases hr : DataValue.decodeAt M (wireLimits L) L.maxDepth
      (Storage.mk L.maxNodes L.maxStorageBytes) bs with
  | ok p => obtain ⟨_, h', _⟩ := h.1 p.1 p.2.1 p.2.2 hr; rw [h']; exact decMono_refl _
  | error e =>
    cases e with
    | invalid => rw [h.2.1 hr]; exact decMono_refl _
    | unverified => rw [h.2.2.1 hr]; exact decMono_refl _
    | unsupported => rw [h.2.2.2 hr]; exact decMono_refl _
    | resourceLimit _ => exact decMono_rl

private theorem decode_mono (M : Reval) {L L' : Limits} (hL : LimitsLe L L') (bs : List Byte) :
    DecMono (DataValue.decode M L bs) (DataValue.decode M L' bs) := by
  match bs with
  | [] | [_] => exact decMono_refl _
  | _ :: tag :: rest =>
    refine decMono_bind (decMono_refl _) fun _ => ?_
    cases ReservedSlot.ofTag? tag with
    | some _ => exact decMono_refl _
    | none =>
      exact decMono_bind (decMono_refl _) fun _ =>
        decMono_bind (need_resourceLimit_mono (Nat.le_trans . hL.inputBytes) .inputBytes) fun _ =>
          decodeBody_mono M hL (tag :: rest)

/-- Proves `CompositeLimitMonotonicity`. -/
public theorem compositeLimitMonotonicity : CompositeLimitMonotonicity := fun M _ _ hL bs =>
  have h := decode_mono M hL bs
  ⟨h.1, h.2.1, h.2.2.2, decMono_resourceLimit h⟩

end Kalyx.Proofs.Encoding.CompositeMonotonicity
