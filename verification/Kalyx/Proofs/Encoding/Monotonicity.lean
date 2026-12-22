module

public import Kalyx.Spec.Encoding.Codec
import Kalyx.Proofs.Encoding.Primitives
public import Kalyx.Proofs.Encoding.Values
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding Part 1: receiving-limit monotonicity proofs

Proves `DecMono` / `StateDecMono` combinators and receiving-limit monotonicity
under `LimitsLe L L'` for every Part 1 sub-decoder, `decodeValue`,
`decodeBody`, `decode`, and `decodeStored`.
-/

namespace Kalyx.Proofs.Encoding.Monotonicity

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Value (Limits storageAdd storageZero)
open Kalyx.Spec.Encoding
open Kalyx.Proofs.Encoding.Primitives
open Kalyx.Proofs.Encoding.Values

/-! ## Monotonicity predicates and combinators -/

@[expose] public def DecMono {A : Type} (r r' : Dec A) : Prop :=
  (forall a, r = .ok a -> r' = .ok a) /\
  (r = .error .invalid -> r' = .error .invalid) /\
  (r = .error .unverified -> r' = .error .unverified) /\
  (r = .error .unsupported -> r' = .error .unsupported)

@[expose] public def StateDecMono {A : Type}
    (r r' : Dec (Prod A (Prod Storage (List Byte)))) : Prop :=
  (forall a b rem, r = .ok (a, b, rem) ->
    exists b', r' = .ok (a, b', rem) /\ BudgetLe b b') /\
  (r = .error .invalid -> r' = .error .invalid) /\
  (r = .error .unverified -> r' = .error .unverified) /\
  (r = .error .unsupported -> r' = .error .unsupported)

public theorem decMono_refl {A : Type} (r : Dec A) : DecMono r r :=
  And.intro (fun _ h => h) (And.intro id (And.intro id id))

public theorem stateDecMono_refl {A : Type}
    (r : Dec (Prod A (Prod Storage (List Byte)))) : StateDecMono r r :=
  And.intro (fun _ b _ h => Exists.intro b (And.intro h (budgetLe_refl b)))
    (And.intro id (And.intro id id))

private theorem decMono_rl {A : Type} {f : LimitField} {r' : Dec A} :
    DecMono (.error (.resourceLimit f)) r' :=
  And.intro (fun _ h => by cases h) (And.intro (fun h => by cases h)
    (And.intro (fun h => by cases h) (fun h => by cases h)))

private theorem stateDecMono_rl {A : Type} {f : LimitField}
    {r' : Dec (Prod A (Prod Storage (List Byte)))} :
    StateDecMono (.error (.resourceLimit f)) r' :=
  And.intro (fun _ _ _ h => by cases h) (And.intro (fun h => by cases h)
    (And.intro (fun h => by cases h) (fun h => by cases h)))

private theorem stateDecMono_ok {A : Type} (a : A) {b b' : Storage} (hb : BudgetLe b b')
    (rem : List Byte) : StateDecMono (.ok (a, b, rem)) (.ok (a, b', rem)) :=
  And.intro (fun _ _ _ h => by
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [<- h.1, <- h.2.1, <- h.2.2]; exact Exists.intro b' (And.intro rfl hb))
    (And.intro (fun h => by cases h) (And.intro (fun h => by cases h) (fun h => by cases h)))

private theorem stateDecMono_map_budget {A B : Type} (r : Dec A) (f : A -> Prod B (List Byte))
    {b b' : Storage} (hb : BudgetLe b b') :
    StateDecMono (r.map fun x => ((f x).1, b, (f x).2)) (r.map fun x => ((f x).1, b', (f x).2)) := by
  cases r with
  | error _ => exact stateDecMono_refl _
  | ok x => exact stateDecMono_ok (f x).1 hb (f x).2

public theorem decMono_resourceLimit {A : Type} {r r' : Dec A} (hm : DecMono r r')
    (h : isResourceLimitDec r') : isResourceLimitDec r := by
  cases h with | intro f hf =>
  cases hr : r with
  | ok a => have h1 := hm.1 a hr; rw [hf] at h1; cases h1
  | error e =>
    cases e with
    | invalid => have h1 := hm.2.1 hr; rw [hf] at h1; cases h1
    | unverified => have h1 := hm.2.2.1 hr; rw [hf] at h1; cases h1
    | unsupported => have h1 := hm.2.2.2 hr; rw [hf] at h1; cases h1
    | resourceLimit g => exact Exists.intro g rfl

public theorem decMono_bind {A B : Type} {r r' : Dec A} {f f' : A -> Dec B}
    (hr : DecMono r r') (hf : forall a, DecMono (f a) (f' a)) :
    DecMono (r.bind f) (r'.bind f') := by
  cases h : r with
  | ok a => rw [hr.1 a h]; exact hf a
  | error e =>
    cases e with
    | invalid => rw [hr.2.1 h]; exact decMono_refl _
    | unverified => rw [hr.2.2.1 h]; exact decMono_refl _
    | unsupported => rw [hr.2.2.2 h]; exact decMono_refl _
    | resourceLimit _ => exact decMono_rl

public theorem decMono_map {A B : Type} (g : A -> B) {r r' : Dec A} (hr : DecMono r r') :
    DecMono (r.map g) (r'.map g) := by
  cases h : r with
  | ok a => rw [hr.1 a h]; exact decMono_refl _
  | error e =>
    cases e with
    | invalid => rw [hr.2.1 h]; exact decMono_refl _
    | unverified => rw [hr.2.2.1 h]; exact decMono_refl _
    | unsupported => rw [hr.2.2.2 h]; exact decMono_refl _
    | resourceLimit _ => exact decMono_rl

public theorem decMono_bind_state {A B : Type} {r r' : Dec A}
    {f f' : A -> Dec (Prod B (Prod Storage (List Byte)))}
    (hr : DecMono r r') (hf : forall a, StateDecMono (f a) (f' a)) :
    StateDecMono (r.bind f) (r'.bind f') := by
  cases h : r with
  | ok a => rw [hr.1 a h]; exact hf a
  | error e =>
    cases e with
    | invalid => rw [hr.2.1 h]; exact stateDecMono_refl _
    | unverified => rw [hr.2.2.1 h]; exact stateDecMono_refl _
    | unsupported => rw [hr.2.2.2 h]; exact stateDecMono_refl _
    | resourceLimit _ => exact stateDecMono_rl

public theorem stateDecMono_bind {A B : Type}
    {r r' : Dec (Prod A (Prod Storage (List Byte)))}
    {f f' : Prod A (Prod Storage (List Byte)) -> Dec (Prod B (Prod Storage (List Byte)))}
    (hr : StateDecMono r r')
    (hf : forall a b b' rem, BudgetLe b b' -> StateDecMono (f (a, b, rem)) (f' (a, b', rem))) :
    StateDecMono (r.bind f) (r'.bind f') := by
  cases h : r with
  | ok p =>
    cases hr.1 p.1 p.2.1 p.2.2 h with | intro b' hb' =>
    rw [hb'.1]; exact hf p.1 p.2.1 b' p.2.2 hb'.2
  | error e =>
    cases e with
    | invalid => rw [hr.2.1 h]; exact stateDecMono_refl _
    | unverified => rw [hr.2.2.1 h]; exact stateDecMono_refl _
    | unsupported => rw [hr.2.2.2 h]; exact stateDecMono_refl _
    | resourceLimit _ => exact stateDecMono_rl

public theorem stateDecMono_map {A B : Type} (g : A -> B)
    {r r' : Dec (Prod A (Prod Storage (List Byte)))} (hr : StateDecMono r r') :
    StateDecMono (r.map fun q => (g q.1, q.2)) (r'.map fun q => (g q.1, q.2)) := by
  cases h : r with
  | ok p =>
    cases hr.1 p.1 p.2.1 p.2.2 h with | intro b' hb' =>
    rw [hb'.1]; exact stateDecMono_ok (g p.1) hb'.2 p.2.2
  | error e =>
    cases e with
    | invalid => rw [hr.2.1 h]; exact stateDecMono_refl _
    | unverified => rw [hr.2.2.1 h]; exact stateDecMono_refl _
    | unsupported => rw [hr.2.2.2 h]; exact stateDecMono_refl _
    | resourceLimit _ => exact stateDecMono_rl

public theorem charge_bind_state_mono {A : Type} (c : Storage) {b b' : Storage}
    (hb : BudgetLe b b')
    {f f' : Storage -> Dec (Prod A (Prod Storage (List Byte)))}
    (hf : forall b1 b1', BudgetLe b1 b1' -> StateDecMono (f b1) (f' b1')) :
    StateDecMono ((charge c b).bind f) ((charge c b').bind f') := by
  by_cases hle : BudgetLe c b
  { rw [charge_of_le hle, charge_of_le (budgetLe_trans hle hb)]
    have hsub : BudgetLe (storageSub b c) (storageSub b' c) :=
      And.intro (Nat.sub_le_sub_right hb.1 c.nodes) (Nat.sub_le_sub_right hb.2 c.bytes)
    exact hf (storageSub b c) (storageSub b' c) hsub }
  { cases charge_of_not_le hle with | intro _ hfail => rw [hfail]; exact stateDecMono_rl }

public theorem charge_map_state_mono {A : Type} (c : Storage) (a : A) (rem : List Byte)
    {b b' : Storage} (hb : BudgetLe b b') :
    StateDecMono ((charge c b).map fun b1 => (a, b1, rem))
      ((charge c b').map fun b1 => (a, b1, rem)) := by
  by_cases hle : BudgetLe c b
  { rw [charge_of_le hle, charge_of_le (budgetLe_trans hle hb)]
    have hsub : BudgetLe (storageSub b c) (storageSub b' c) :=
      And.intro (Nat.sub_le_sub_right hb.1 c.nodes) (Nat.sub_le_sub_right hb.2 c.bytes)
    exact stateDecMono_ok a hsub rem }
  { cases charge_of_not_le hle with | intro _ hfail => rw [hfail]; exact stateDecMono_rl }

private theorem need_resourceLimit_mono {P Q : Prop} [Decidable P] [Decidable Q]
    (h : P -> Q) (field : LimitField) :
    DecMono (need P (.resourceLimit field)) (need Q (.resourceLimit field)) := by
  by_cases hp : P
  { rw [need_pos hp, need_pos (h hp)]; exact decMono_refl _ }
  { rw [need_neg hp]; exact decMono_rl }

/-! ## Primitive decoder monotonicity wrappers -/

private theorem readDigits_never_unv_uns (field : LimitField) :
    forall (cap : Nat) (bs : List Byte),
      Ne (readDigits (.resourceLimit field) cap bs) (.error .unverified) /\
      Ne (readDigits (.resourceLimit field) cap bs) (.error .unsupported)
  | cap, [] => by
      cases cap <;> exact And.intro (by intro h; cases h) (by intro h; cases h)
  | cap, b :: rest => by
    unfold readDigits
    by_cases hs : b = sentinel
    { simp [hs] }
    { by_cases hb : b < digitBase
      { cases cap with
        | zero => simp [hs, hb]
        | succ c =>
          simp only [hs, ite_false, hb, ite_true]
          have ih := readDigits_never_unv_uns field c rest
          cases hr : readDigits (.resourceLimit field) c rest with
          | ok _ => simp [Except.map]
          | error e =>
            rw [hr] at ih
            cases e with
            | unverified => exact absurd rfl ih.1
            | unsupported => exact absurd rfl ih.2
            | _ => simp [Except.map] }
      { simp [hs, hb] } }

private theorem readCapped_never_unv_uns (field : LimitField) (cap : Nat) (bs : List Byte) :
    Ne (readCapped (.resourceLimit field) cap bs) (.error .unverified) /\
    Ne (readCapped (.resourceLimit field) cap bs) (.error .unsupported) := by
  have hd := readDigits_never_unv_uns field cap bs
  unfold readCapped
  cases hr : readDigits (.resourceLimit field) cap bs with
  | ok _ => simp only [Except.bind]; split <;> simp
  | error e =>
    rw [hr] at hd
    cases e with
    | unverified => exact absurd rfl hd.1
    | unsupported => exact absurd rfl hd.2
    | _ => simp [Except.bind]

private theorem decMono_of_bind_need {A : Type} {r r' : Dec A} {P Q : A -> Prop}
    [forall a, Decidable (P a)] [forall a, Decidable (Q a)] {f : LimitField}
    (hm : (forall p, (r.bind fun q => (need (P q) (.resourceLimit f)).bind fun _ => .ok q) = .ok p ->
        (r'.bind fun q => (need (Q q) (.resourceLimit f)).bind fun _ => .ok q) = .ok p) /\
      ((r.bind fun q => (need (P q) (.resourceLimit f)).bind fun _ => .ok q) = .error .invalid ->
        (r'.bind fun q => (need (Q q) (.resourceLimit f)).bind fun _ => .ok q) = .error .invalid))
    (hnu : Ne r (.error .unverified) /\ Ne r (.error .unsupported)) :
    DecMono (r.bind fun q => (need (P q) (.resourceLimit f)).bind fun _ => .ok q)
      (r'.bind fun q => (need (Q q) (.resourceLimit f)).bind fun _ => .ok q) := by
  refine And.intro hm.1 (And.intro hm.2 (And.intro ?_ ?_))
  { intro h; cases hr : r with
    | error _ => rw [hr] at h hnu; simp only [Except.bind, Except.error.injEq] at h; rw [h] at hnu; exact absurd rfl hnu.1
    | ok a => rw [hr] at h; simp only [Except.bind] at h; by_cases hp : P a <;> simp [hp, need] at h }
  { intro h; cases hr : r with
    | error _ => rw [hr] at h hnu; simp only [Except.bind, Except.error.injEq] at h; rw [h] at hnu; exact absurd rfl hnu.2
    | ok a => rw [hr] at h; simp only [Except.bind] at h; by_cases hp : P a <;> simp [hp, need] at h }

public theorem readSize_decMono (field : LimitField) {l1 l2 : Nat} (hl : l1 <= l2) (bs : List Byte) :
    DecMono (readSize field l1 bs) (readSize field l2 bs) :=
  decMono_of_bind_need (readSize_mono field hl bs) (readCapped_never_unv_uns field (digitCount l1) bs)

public theorem readNatBits_decMono {B1 B2 : Nat} (hB : B1 <= B2) (bs : List Byte) :
    DecMono (readNatBits B1 bs) (readNatBits B2 bs) :=
  decMono_of_bind_need (readNatBits_mono hB bs) (readCapped_never_unv_uns .integerBits (bitCap B1) bs)

public theorem decodeInt_decMono {B1 B2 : Nat} (hB : B1 <= B2) (nz : Bool) (bs : List Byte) :
    DecMono (decodeInt B1 nz bs) (decodeInt B2 nz bs) := by
  cases bs with
  | nil => exact decMono_refl _
  | cons _ tail =>
    exact decMono_bind (decMono_refl _) (fun _ => decMono_bind (readNatBits_decMono hB tail) (fun _ => decMono_refl _))

public theorem decodeFraction_decMono {B1 B2 : Nat} (hB : B1 <= B2) (nz : Bool) (bs : List Byte) :
    DecMono (decodeFraction B1 nz bs) (decodeFraction B2 nz bs) :=
  decMono_bind (decodeInt_decMono hB nz bs) (fun pn => decMono_bind (readNatBits_decMono hB pn.2) (fun _ => decMono_refl _))

public theorem decodeByteSeq_decMono (field : LimitField) {l1 l2 : Nat} (hl : l1 <= l2) (bs : List Byte) :
    DecMono (decodeByteSeq field l1 bs) (decodeByteSeq field l2 bs) :=
  decMono_bind (readSize_decMono field hl bs) (fun _ => decMono_refl _)

public theorem decodeIdent_decMono (field : LimitField) {l1 l2 : Nat} (hl : l1 <= l2) (bs : List Byte) :
    DecMono (decodeIdent field l1 bs) (decodeIdent field l2 bs) :=
  decMono_bind (readSize_decMono field hl bs) (fun _ => decMono_refl _)

/-! ## Sub-decoder monotonicity -/

private theorem decodePolyTerms_mono {C : Type} {L L' : Limits} (hL : LimitsLe L L') (len : Nat)
    (decC decC' : Nat -> List Byte -> Dec (Prod C (List Byte)))
    (hdec : forall n1 n2 rest, n1 <= n2 -> DecMono (decC n1 rest) (decC' n2 rest))
    (costC : C -> Storage) :
    forall (prev : Option Nat) (n : Nat) (b b' : Storage) (bs : List Byte), BudgetLe b b' ->
      StateDecMono (decodePolyTerms L len decC costC prev n b bs)
        (decodePolyTerms L' len decC' costC prev n b' bs)
  | _, 0, _, _, _, hb => stateDecMono_ok [] hb _
  | _, n + 1, b, b', bs, hb =>
    decMono_bind_state (readSize_decMono .exponent hL.exponent bs) (fun pd =>
      decMono_bind_state (decMono_refl _) (fun _ =>
        decMono_bind_state (hdec b.nodes b'.nodes pd.2 hb.1) (fun pc =>
          charge_bind_state_mono _ hb (fun b1 b1' hb1 =>
            stateDecMono_map (fun l => (pd.1, pc.1) :: l)
              (decodePolyTerms_mono hL len decC decC' hdec costC (some pd.1) n b1 b1' pc.2 hb1)))))

private theorem decodeAlgLower_mono {L L' : Limits} (hL : LimitsLe L L') (deg : Nat) :
    forall (prev : Option Nat) (k : Nat) (b b' : Storage) (bs : List Byte), BudgetLe b b' ->
      StateDecMono (decodeAlgLower L deg prev k b bs) (decodeAlgLower L' deg prev k b' bs)
  | _, 0, _, _, _, hb => stateDecMono_ok [] hb _
  | _, k + 1, _, _, bs, hb =>
    decMono_bind_state (readSize_decMono .exponent hL.exponent bs) (fun pd =>
      decMono_bind_state (decMono_refl _) (fun _ =>
        decMono_bind_state (decodeFraction_decMono hL.integerBits true pd.2) (fun pf =>
          charge_bind_state_mono _ hb (fun b1 b1' hb1 =>
            stateDecMono_map (fun l => (pd.1, pf.1) :: l)
              (decodeAlgLower_mono hL deg (some pd.1) k b1 b1' pf.2 hb1)))))

private theorem decodeAlgMinPoly_mono {L L' : Limits} (hL : LimitsLe L L')
    {b b' : Storage} (hb : BudgetLe b b') (bs : List Byte) :
    StateDecMono (decodeAlgMinPoly L b bs) (decodeAlgMinPoly L' b' bs) :=
  decMono_bind_state (readSize_decMono .exponent hL.exponent bs) (fun pdeg => by
    by_cases hpos : 1 <= pdeg.1
    { simp only [hpos, dite_true]
      exact charge_bind_state_mono _ hb (fun b0 b0' hb0 =>
        decMono_bind_state (readSize_decMono .nodes hb0.1 pdeg.2) (fun pn =>
          stateDecMono_bind (decodeAlgLower_mono hL pdeg.1 none pn.1 b0 b0' pn.2 hb0) (fun q b1 b1' rem hb1 => by
            split
            { split
              { exact stateDecMono_ok _ hb1 rem }
              { exact stateDecMono_refl _ } }
            { exact stateDecMono_refl _ }))) }
    { simp [hpos]; exact stateDecMono_refl _ })

private theorem decodeNfTerms_mono {L L' : Limits} (hL : LimitsLe L L') (deg : Nat) :
    forall (prev : Option Nat) (k : Nat) (bs : List Byte),
      DecMono (decodeNfTerms L deg prev k bs) (decodeNfTerms L' deg prev k bs)
  | _, 0, _ => decMono_refl _
  | _, k + 1, bs =>
    decMono_bind (readSize_decMono .exponent hL.exponent bs) (fun pd =>
      decMono_bind (decMono_refl _) (fun _ =>
        decMono_bind (decodeFraction_decMono hL.integerBits true pd.2) (fun pf =>
          decMono_map _ (decodeNfTerms_mono hL deg (some pd.1) k pf.2))))

private theorem decodeNfCoeff_mono {L L' : Limits} (hL : LimitsLe L L')
    {n1 n2 : Nat} (hn : n1 <= n2) (deg : Nat) (bs : List Byte) :
    DecMono (decodeNfCoeff L n1 deg bs) (decodeNfCoeff L' n2 deg bs) :=
  decMono_bind (readSize_decMono .nodes hn bs) (fun pn =>
    decMono_bind (decMono_refl _) (fun _ =>
      decMono_bind (decodeNfTerms_mono hL deg none pn.1 pn.2) (fun _ => decMono_refl _)))

private theorem decodePolyTail_mono {C : Type} {L L' : Limits} (hL : LimitsLe L L')
    (decC decC' : Nat -> List Byte -> Dec (Prod C (List Byte)))
    (hdec : forall n1 n2 rest, n1 <= n2 -> DecMono (decC n1 rest) (decC' n2 rest))
    (costC : C -> Storage) {b b' : Storage} (hb : BudgetLe b b') (bs : List Byte) :
    StateDecMono (decodePolyTail L decC costC b bs) (decodePolyTail L' decC' costC b' bs) :=
  decMono_bind_state (decodeIdent_decMono .inputBytes hL.inputBytes bs) (fun pv =>
    decMono_bind_state (readSize_decMono .nodes hb.1 pv.2) (fun pn =>
      charge_bind_state_mono _ hb (fun b0 b0' hb0 =>
        stateDecMono_bind
          (decodePolyTerms_mono hL pv.1.bytes.length decC decC' hdec costC none pn.1 b0 b0' pn.2 hb0)
          (fun ts _ _ rem hb1 =>
            charge_bind_state_mono _ hb1 (fun _ _ hb2 =>
              stateDecMono_map_budget (checkSortedTerms ts) (fun st => ((pv.1, st), rem)) hb2)))))

private theorem decodeModCoeff_mono {B1 B2 : Nat} (hB : B1 <= B2) (m : Nat) (bs : List Byte) :
    DecMono (decodeModCoeff B1 m bs) (decodeModCoeff B2 m bs) :=
  decMono_bind (readNatBits_decMono hB bs) (fun _ => decMono_refl _)

private theorem decodeErasedPoly_mono {L L' : Limits} (hL : LimitsLe L L')
    {b b' : Storage} (hb : BudgetLe b b') (bs : List Byte) :
    StateDecMono (decodeErasedPoly L b bs) (decodeErasedPoly L' b' bs) :=
  decMono_bind_state (decMono_refl _) (fun pr => by
    cases pr.1 with
    | rationals =>
      exact charge_bind_state_mono _ hb (fun b0 b0' hb0 =>
        stateDecMono_map (fun x => ErasedPoly.rationals x.1 x.2.1 x.2.2)
          (decodePolyTail_mono hL _ _ (fun _ _ r _ => decodeFraction_decMono hL.integerBits true r) ratCost hb0 pr.2))
    | primeField =>
      exact decMono_bind_state (readNatBits_decMono hL.integerBits pr.2) (fun pm => by
        by_cases hm : 2 <= pm.1
        { simp only [hm, dite_true]; exact charge_bind_state_mono _ hb (fun b0 b0' hb0 =>
            stateDecMono_map (fun x => ErasedPoly.primeField pm.1 hm x.1 x.2.1 x.2.2)
              (decodePolyTail_mono hL _ _ (fun _ _ r _ => decodeModCoeff_mono hL.integerBits pm.1 r) (fun r => Storage.mk 1 (natBytes r)) hb0 pm.2)) }
        { simp [hm]; exact stateDecMono_refl _ })
    | numberField =>
      exact decMono_bind_state (decodeIdent_decMono .inputBytes hL.inputBytes pr.2) (fun pg =>
        stateDecMono_bind (decodeAlgMinPoly_mono hL hb pg.2) (fun mp _ _ rem hb0 =>
          decMono_bind_state (readSize_decMono .exponent hL.exponent rem) (fun pri =>
            charge_bind_state_mono _ hb0 (fun b1 b1' hb1 =>
              stateDecMono_map (fun x => ErasedPoly.numberField pg.1 mp pri.1 x.1 x.2.1 x.2.2)
                (decodePolyTail_mono hL _ _ (fun n1 n2 r hn => decodeNfCoeff_mono hL hn mp.deg r) nfCoeffCost hb1 pri.2)))))
    | integers =>
      exact charge_bind_state_mono _ hb (fun b0 b0' hb0 =>
        stateDecMono_map (fun x => ErasedPoly.integers x.1 x.2.1 x.2.2)
          (decodePolyTail_mono hL _ _ (fun _ _ r _ => decodeInt_decMono hL.integerBits true r) (fun z => Storage.mk 1 (intBytes z)) hb0 pr.2))
    | residueRing =>
      exact decMono_bind_state (readNatBits_decMono hL.integerBits pr.2) (fun pm => by
        by_cases hm : 2 <= pm.1
        { simp only [hm, dite_true]; exact charge_bind_state_mono _ hb (fun b0 b0' hb0 =>
            stateDecMono_map (fun x => ErasedPoly.residueRing pm.1 hm x.1 x.2.1 x.2.2)
              (decodePolyTail_mono hL _ _ (fun _ _ r _ => decodeModCoeff_mono hL.integerBits pm.1 r) (fun r => Storage.mk 1 (natBytes r)) hb0 pm.2)) }
        { simp [hm]; exact stateDecMono_refl _ }))

private theorem decodeScopeEntries_mono {L L' : Limits} (hL : LimitsLe L L') :
    forall (prev : Option Ident) (n : Nat) (b b' : Storage) (bs : List Byte), BudgetLe b b' ->
      StateDecMono (decodeScopeEntries L prev n b bs) (decodeScopeEntries L' prev n b' bs)
  | _, 0, _, _, _, hb => stateDecMono_ok [] hb _
  | _, n + 1, _, _, bs, hb =>
    decMono_bind_state (decodeIdent_decMono .inputBytes hL.inputBytes bs) (fun px =>
      decMono_bind_state (decMono_refl _) (fun _ =>
        decMono_bind_state (decodeByteSeq_decMono .inputBytes hL.inputBytes px.2) (fun pb =>
          charge_bind_state_mono _ hb (fun b1 b1' hb1 =>
            stateDecMono_map (fun l => (px.1, pb.1) :: l)
              (decodeScopeEntries_mono hL (some px.1) n b1 b1' pb.2 hb1)))))

/-! ## Top-level `decodeValue`, `decodeBody`, `decode`, and `decodeStored` monotonicity -/

public theorem decodeValue_mono {L L' : Limits} (hL : LimitsLe L L')
    {b b' : Storage} (hb : BudgetLe b b') (bs : List Byte) :
    StateDecMono (decodeValue L b bs) (decodeValue L' b' bs) := by
  cases bs with
  | nil => exact stateDecMono_refl _
  | cons tag rest =>
    dsimp only [decodeValue]
    cases ReservedSlot.ofTag? tag with
    | some _ => exact stateDecMono_refl _
    | none =>
      by_cases h17 : tag = 0x17
      { simp only [h17, ite_true]; exact decMono_bind_state (decodeFraction_decMono hL.integerBits false rest) (fun _ => charge_map_state_mono _ _ _ hb) }
      simp only [h17, ite_false]; by_cases h4E : tag = 0x4E
      { simp only [h4E, ite_true]; exact stateDecMono_map Part1Value.polynomial (decodeErasedPoly_mono hL hb rest) }
      simp only [h4E, ite_false]; by_cases h4C : tag = 0x4C
      { simp only [h4C, ite_true]; exact decMono_bind_state (decMono_refl _) (fun pu => by by_cases hf : Kalyx.Spec.Value.isFiniteBinary64Bits pu.1 = true <;> [simp only [hf, dite_true]; simp only [hf]] <;> [exact charge_map_state_mono _ _ _ hb; exact stateDecMono_refl _]) }
      simp only [h4C, ite_false]; by_cases h1B : tag = 0x1B
      { simp only [h1B, ite_true]; exact decMono_bind_state (decodeIdent_decMono .inputBytes hL.inputBytes rest) (fun _ => charge_map_state_mono _ _ _ hb) }
      simp only [h1B, ite_false]; by_cases h18 : tag = 0x18
      { simp only [h18, ite_true]; exact charge_bind_state_mono _ hb (fun _ _ hb1 => stateDecMono_map_budget (readEnumByte NamedConstant.ofByte rest) (fun p => (Part1Value.constant p.1, p.2)) hb1) }
      simp only [h18, ite_false]; by_cases h23 : tag = 0x23
      { simp only [h23, ite_true]; exact charge_bind_state_mono _ hb (fun _ _ hb1 => stateDecMono_map_budget (readEnumByte decodeTruthByte rest) (fun p => (Part1Value.truth p.1, p.2)) hb1) }
      simp only [h23, ite_false]; by_cases h24 : tag = 0x24
      { simp only [h24, ite_true]; exact charge_bind_state_mono _ hb (fun _ _ hb1 => stateDecMono_map_budget (readEnumByte decodeEvidenceByte rest) (fun p => (Part1Value.evidence p.1, p.2)) hb1) }
      simp only [h24, ite_false]; by_cases h0A : tag = 0x0A
      { simp only [h0A, ite_true]; exact decMono_bind_state (decMono_refl _) (fun pt => decMono_bind_state (decMono_refl _) (fun pe => decMono_bind_state (decodeByteSeq_decMono .inputBytes hL.inputBytes pe.2) (fun _ => charge_map_state_mono _ _ _ hb))) }
      simp only [h0A, ite_false]; by_cases h14 : tag = 0x14
      { simp only [h14, ite_true]; exact decMono_bind_state (decMono_refl _) (fun pc => decMono_bind_state (decodeByteSeq_decMono .inputBytes hL.inputBytes pc.2) (fun _ => charge_map_state_mono _ _ _ hb)) }
      simp only [h14, ite_false]; by_cases h40 : tag = 0x40
      { simp only [h40, ite_true]; exact decMono_bind_state (readSize_decMono .exponent hL.exponent rest) (fun pbits => by
        by_cases hpos : 1 <= pbits.1
        { simp only [hpos, dite_true]; exact decMono_bind_state (decMono_refl _) (fun pm => decMono_bind_state (readSize_decMono .exponent hL.exponent pm.2) (fun _ => charge_map_state_mono _ _ _ hb)) }
        { simp [hpos]; exact stateDecMono_refl _ }) }
      simp only [h40, ite_false]; by_cases h41 : tag = 0x41
      { simp only [h41, ite_true]; exact decMono_bind_state (decodeFraction_decMono hL.integerBits false rest) (fun plo =>
        decMono_bind_state (decodeFraction_decMono hL.integerBits false plo.2) (fun phi => by
          by_cases hle : plo.1.toRat <= phi.1.toRat
          { simp only [hle, dite_true]; exact decMono_bind_state (decMono_refl _) (fun pg => decMono_bind_state (readSize_decMono .exponent hL.exponent pg.2) (fun pbits => by
              by_cases hpos : 1 <= pbits.1
              { simp only [hpos, dite_true]; exact decMono_bind_state (readSize_decMono .exponent hL.exponent pbits.2) (fun pwb => by
                  by_cases hwb : pbits.1 <= pwb.1 <;> [simp only [hwb, dite_true]; simp only [hwb]] <;> [exact charge_map_state_mono _ _ _ hb; exact stateDecMono_refl _]) }
              { simp [hpos]; exact stateDecMono_refl _ })) }
          { simp [hle]; exact stateDecMono_refl _ })) }
      simp only [h41, ite_false]; by_cases h42 : tag = 0x42
      { simp only [h42, ite_true]; exact decMono_bind_state (decodeFraction_decMono hL.integerBits false rest) (fun prlo =>
        decMono_bind_state (decodeFraction_decMono hL.integerBits false prlo.2) (fun prhi => by
          by_cases hre : prlo.1.toRat <= prhi.1.toRat
          { simp only [hre, dite_true]; exact decMono_bind_state (decodeFraction_decMono hL.integerBits false prhi.2) (fun pilo =>
              decMono_bind_state (decodeFraction_decMono hL.integerBits false pilo.2) (fun pihi => by
                by_cases him : pilo.1.toRat <= pihi.1.toRat
                { simp only [him, dite_true]; exact decMono_bind_state (decMono_refl _) (fun pg => decMono_bind_state (readSize_decMono .exponent hL.exponent pg.2) (fun pbits => by
                    by_cases hpos : 1 <= pbits.1
                    { simp only [hpos, dite_true]; exact decMono_bind_state (readSize_decMono .exponent hL.exponent pbits.2) (fun pwb => by
                        by_cases hwb : pbits.1 <= pwb.1 <;> [simp only [hwb, dite_true]; simp only [hwb]] <;> [exact charge_map_state_mono _ _ _ hb; exact stateDecMono_refl _]) }
                    { simp [hpos]; exact stateDecMono_refl _ })) }
                { simp [him]; exact stateDecMono_refl _ })) }
          { simp [hre]; exact stateDecMono_refl _ })) }
      simp only [h42, ite_false]
      by_cases h43 : tag = 0x43
      { simp only [h43, ite_true]; exact decMono_bind_state (decodeFraction_decMono hL.integerBits false rest) (fun pval =>
        decMono_bind_state (decMono_refl _) (fun pm =>
          decMono_bind_state (readSize_decMono .exponent hL.exponent pm.2) (fun pbits => by
            by_cases hpos : 1 <= pbits.1
            { simp only [hpos, dite_true]; exact charge_map_state_mono _ _ _ hb }
            { simp [hpos]; exact stateDecMono_refl _ }))) }
      simp only [h43, ite_false]
      by_cases h4F : tag = 0x4F
      { simp only [h4F, ite_true]; exact charge_bind_state_mono _ hb (fun b0 b0' hb0 =>
        decMono_bind_state (readSize_decMono .nodes hb0.1 rest) (fun pn =>
          stateDecMono_bind (decodeScopeEntries_mono hL none pn.1 b0 b0' pn.2 hb0) (fun _ _ _ rem hb1 => by
            split
            { exact stateDecMono_ok _ hb1 rem }
            { exact stateDecMono_refl _ }))) }
      simp only [h4F, ite_false]
      cases AlgFlavor.ofTag? tag with
      | some _ =>
        exact stateDecMono_bind (decodeAlgMinPoly_mono hL hb rest) (fun _ _ _ rem hb0 =>
          decMono_bind_state (readSize_decMono .exponent hL.exponent rem) (fun _ => charge_map_state_mono _ _ _ hb0))
      | none =>
        cases StructuredKind.ofTag? tag with
        | none => exact stateDecMono_refl _
        | some _ => exact decMono_bind_state (decodeByteSeq_decMono .inputBytes hL.inputBytes rest) (fun _ => charge_map_state_mono _ _ _ hb)

public theorem decodeBody_mono {L L' : Limits} (hL : LimitsLe L L') (bs : List Byte) :
    DecMono (decodeBody L bs) (decodeBody L' bs) := by
  unfold decodeBody
  have hbud : BudgetLe (Storage.mk L.maxNodes L.maxStorageBytes) (Storage.mk L'.maxNodes L'.maxStorageBytes) :=
    And.intro hL.nodes hL.storageBytes
  have hv := decodeValue_mono hL hbud bs
  cases h : decodeValue L (Storage.mk L.maxNodes L.maxStorageBytes) bs with
  | ok p => cases hv.1 p.1 p.2.1 p.2.2 h with | intro _ h1 => rw [h1.1]; exact decMono_refl _
  | error e =>
    cases e with
    | invalid => rw [hv.2.1 h]; exact decMono_refl _
    | unverified => rw [hv.2.2.1 h]; exact decMono_refl _
    | unsupported => rw [hv.2.2.2 h]; exact decMono_refl _
    | resourceLimit _ => exact decMono_rl

public theorem decode_mono {L L' : Limits} (hL : LimitsLe L L') (bs : List Byte) :
    DecMono (decode L bs) (decode L' bs) := by
  cases bs with
  | nil => exact decMono_refl _
  | cons _ tail =>
    cases tail with
    | nil => exact decMono_refl _
    | cons tag rest =>
      unfold decode
      refine decMono_bind (decMono_refl _) (fun _ => ?_)
      cases ReservedSlot.ofTag? tag with
      | some _ => exact decMono_refl _
      | none =>
        exact decMono_bind (decMono_refl _) (fun _ =>
          decMono_bind (need_resourceLimit_mono (fun h => Nat.le_trans h hL.inputBytes) .inputBytes) (fun _ =>
            decodeBody_mono hL (tag :: rest)))

public theorem decodeStored_mono {L L' : Limits} (hL : LimitsLe L L')
    (verify : Part1Value -> Bool) (bs : List Byte) :
    DecMono (decodeStored L verify bs) (decodeStored L' verify bs) := by
  cases bs with
  | nil => exact decMono_refl _
  | cons _ t1 =>
    cases t1 with
    | nil => exact decMono_refl _
    | cons k t2 =>
      cases t2 with
      | nil => exact decMono_refl _
      | cons tag rest =>
        unfold decodeStored
        refine decMono_bind (decMono_refl _) (fun _ => ?_)
        cases StoredKind.ofByte k with
        | none => exact decMono_refl _
        | some _ =>
          cases ReservedSlot.ofTag? tag with
          | some _ => exact decMono_refl _
          | none =>
            exact decMono_bind (decMono_refl _) (fun _ =>
              decMono_bind (need_resourceLimit_mono (fun h => Nat.le_trans h hL.inputBytes) .inputBytes) (fun _ =>
                decMono_bind (decodeBody_mono hL (tag :: rest)) (fun _ => decMono_refl _)))

end Kalyx.Proofs.Encoding.Monotonicity
