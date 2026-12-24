module

public import Kalyx.Statements.Encoding.Collections
import Kalyx.Proofs.Encoding.Values
import Kalyx.Proofs.Encoding.Monotonicity
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding: collection values under larger limits

The readers of texts, map keys, values in a row, entries, sources and enumerations keep every
outcome but a resource limit under larger limits and a larger budget, with the combinators of
`Kalyx.Proofs.Encoding.Monotonicity`. Those that read values inside do so when the reader of
these does (`ReaderMono`).

What the planned proofs still need belongs here.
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

variable (M : Reval) {W W' : WireLimits} (hW : WireLe W W') {depth depth' : Nat}
  (hd : depth <= depth')

include hW hd

end Parts

end Kalyx.Proofs.Encoding.CompositeMonotonicity
