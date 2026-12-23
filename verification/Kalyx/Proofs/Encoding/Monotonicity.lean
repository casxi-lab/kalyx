module

public import Kalyx.Spec.Encoding.Codec
import Kalyx.Proofs.Encoding.Primitives
public import Kalyx.Proofs.Encoding.Values
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding Part 1: receiving-limit monotonicity proofs

Proves `DecMono` / `StateDecMono` combinators and receiving-limit monotonicity
under `LimitsLe L L'`, or `WireLe W W'` where a reader takes the fixed widths, for
the primitive readers, the readers of every kind, `decodeValue`, `decodeBody`,
`decode`, and `decodeStored`.
-/

namespace Kalyx.Proofs.Encoding.Monotonicity

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Value (Limits)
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

public theorem decMono_rl {A : Type} {f : LimitField} {r' : Dec A} :
    DecMono (.error (.resourceLimit f)) r' :=
  And.intro (fun _ h => by cases h) (And.intro (fun h => by cases h)
    (And.intro (fun h => by cases h) (fun h => by cases h)))

public theorem stateDecMono_rl {A : Type} {f : LimitField}
    {r' : Dec (Prod A (Prod Storage (List Byte)))} :
    StateDecMono (.error (.resourceLimit f)) r' :=
  And.intro (fun _ _ _ h => by cases h) (And.intro (fun h => by cases h)
    (And.intro (fun h => by cases h) (fun h => by cases h)))

public theorem stateDecMono_ok {A : Type} (a : A) {b b' : Storage} (hb : BudgetLe b b')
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

public theorem need_resourceLimit_mono {P Q : Prop} [Decidable P] [Decidable Q]
    (h : P -> Q) (field : LimitField) :
    DecMono (need P (.resourceLimit field)) (need Q (.resourceLimit field)) := by
  by_cases hp : P
  { rw [need_pos hp, need_pos (h hp)]; exact decMono_refl _ }
  { rw [need_neg hp]; exact decMono_rl }

private theorem decMono_ite {A : Type} (P : Prop) [Decidable P] {a a' b b' : Dec A}
    (ha : DecMono a a') (hb : DecMono b b') :
    DecMono (if P then a else b) (if P then a' else b') := by
  split <;> assumption

private theorem decMono_dite {A : Type} (P : Prop) [Decidable P] {f f' : P -> Dec A}
    {g : Not P -> Dec A} (hf : forall h, DecMono (f h) (f' h)) :
    DecMono (if h : P then f h else g h) (if h : P then f' h else g h) := by
  split; exact hf _; exact decMono_refl _

private theorem stateDecMono_dite {A : Type} (P : Prop) [Decidable P]
    {f f' : P -> Dec (Prod A (Prod Storage (List Byte)))}
    {g : Not P -> Dec (Prod A (Prod Storage (List Byte)))}
    (hf : forall h, StateDecMono (f h) (f' h)) :
    StateDecMono (if h : P then f h else g h) (if h : P then f' h else g h) := by
  split; exact hf _; exact stateDecMono_refl _

private theorem within_mono {o o' : Option LimitField} (h : o = none -> o' = none) :
    DecMono (within o) (within o') := by
  cases o with
  | some _ => exact decMono_rl
  | none => rw [h rfl]; exact decMono_refl _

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

private theorem decodeAlgMinPoly_mono {L L' : Limits} (hL : LimitsLe L L') (field : LimitField)
    {n1 n2 : Nat} (hn : n1 <= n2) (bs : List Byte) :
    DecMono (decodeAlgMinPoly L field n1 bs) (decodeAlgMinPoly L' field n2 bs) :=
  decMono_bind (readSize_decMono .exponent hL.exponent bs) (fun pdeg =>
    decMono_dite _ (fun _ =>
      decMono_bind (readSize_decMono field hn pdeg.2) (fun pn =>
        decMono_bind (decodeNfTerms_mono hL pdeg.1 none pn.1 pn.2) (fun _ => decMono_refl _))))

private theorem decodeEmbedding_mono {L L' : Limits} (hL : LimitsLe L L') :
    forall bs, DecMono (decodeEmbedding L bs) (decodeEmbedding L' bs)
  | 0x01 :: rest => decMono_map _ (readSize_decMono .exponent hL.exponent rest)
  | [] | 0x00 :: _ | (_ + 2) :: _ => decMono_refl _

private theorem decodeScopeEntries_mono {L L' : Limits} (hL : LimitsLe L L') :
    forall (prev : Option Ident) (n : Nat) (bs : List Byte),
      DecMono (decodeScopeEntries L prev n bs) (decodeScopeEntries L' prev n bs)
  | _, 0, _ => decMono_refl _
  | _, n + 1, bs =>
    decMono_bind (decodeIdent_decMono .inputBytes hL.inputBytes bs) (fun px =>
      decMono_bind (decMono_refl _) (fun _ =>
        decMono_bind (decMono_refl _) (fun pm =>
          decMono_map _ (decodeScopeEntries_mono hL (some px.1) n pm.2))))

/-! ## Wire limits -/

/-- Componentwise order on `WireLimits`: `LimitsLe` and the five fixed widths. -/
public structure WireLe (W W' : WireLimits) : Prop where
  limits : LimitsLe W.toLimits W'.toLimits
  degree : W.degree <= W'.degree
  bitCount : W.bitCount <= W'.bitCount
  primeBits : W.primeBits <= W'.primeBits
  guardBits : W.guardBits <= W'.guardBits
  iterations : W.iterations <= W'.iterations

public theorem wireLimits_mono {L L' : Limits} (hL : LimitsLe L L') :
    WireLe (wireLimits L) (wireLimits L') := by
  have he := hL.exponent
  have hi := hL.integerBits
  refine WireLe.mk hL ?_ ?_ ?_ (Nat.le_refl _) (Nat.le_refl _) <;>
    (simp only [wireLimits]; omega)

private theorem fields_mono {W W' : WireLimits} (hW : WireLe W W') :
    LimitsLe W.fields W'.fields :=
  { hW.limits with exponent := hW.degree }

/-! ## Monotonicity of the class checks

Each lemma says that a check which passes under smaller limits passes under larger
ones. -/

private theorem exceeds_mono (f : LimitField) {l1 l2 : Nat} (hl : l1 <= l2) (n : Nat) :
    exceeds f l1 n = none -> exceeds f l2 n = none := by
  simp only [exceeds_eq_none_iff]; exact fun h => Nat.le_trans h hl

private theorem firstExceeded_cons_mono {c c' : Option LimitField}
    {cs cs' : List (Option LimitField)} (h : c = none -> c' = none)
    (hs : firstExceeded cs = none -> firstExceeded cs' = none) :
    firstExceeded (c :: cs) = none -> firstExceeded (c' :: cs') = none := by
  simp only [firstExceeded_cons]; exact And.imp h hs

private theorem firstLimitFailure_mono {A : Type} {check check' : A -> Option LimitField}
    (h : forall x, check x = none -> check' x = none) (xs : List A) :
    firstLimitFailure check xs = none -> firstLimitFailure check' xs = none := by
  simp only [firstLimitFailure_eq_none_iff]; exact fun hc x hx => h x (hc x hx)

private theorem checkFracFits_mono {L L' : Limits} (hL : LimitsLe L L') (f : RawFraction) :
    checkFracFits L f = none -> checkFracFits L' f = none := by
  simp only [checkFracFits_eq_none_iff, FractionFits]
  exact And.imp (Nat.le_trans . hL.integerBits) (Nat.le_trans . hL.integerBits)

private theorem checkAlgMinPolyFits_mono {L L' : Limits} (hL : LimitsLe L L') (p : AlgMinPoly) :
    checkAlgMinPolyFits L p = none -> checkAlgMinPolyFits L' p = none := by
  simp only [checkAlgMinPolyFits_eq_none_iff, <- checkFracFits_eq_none_iff]
  exact fun h => And.intro (Nat.le_trans h.1 hL.exponent) (fun t ht =>
    And.intro (Nat.le_trans (h.2 t ht).1 hL.exponent) (checkFracFits_mono hL t.2 (h.2 t ht).2))

/-- Splits a check into its parts and closes each with the lemmas above, from
`hW : WireLe W W'` and `hF : LimitsLe W.fields W'.fields`. -/
local macro "check_mono" hW:ident hF:ident : tactic => `(tactic| repeat' with_reducible first
  | exact id
  | refine firstExceeded_cons_mono ?_ ?_
  | refine firstLimitFailure_mono (fun _ => ?_) _
  | exact checkFracFits_mono $hF _
  | exact checkAlgMinPolyFits_mono $hF _
  | exact exceeds_mono _ (LimitsLe.inputBytes $hF) _
  | exact exceeds_mono _ (LimitsLe.integerBits $hF) _
  | exact exceeds_mono _ (LimitsLe.exponent $hF) _
  | exact exceeds_mono _ (WireLe.bitCount $hW) _
  | exact exceeds_mono _ (WireLe.primeBits $hW) _
  | exact exceeds_mono _ (WireLe.guardBits $hW) _
  | exact exceeds_mono _ (WireLe.iterations $hW) _
  | exact Reval.over_mono _ _ _ _ _ (WireLe.limits $hW))

private theorem erasedPoly_checkClassFits_mono {W W' : WireLimits} (hW : WireLe W W')
    (p : ErasedPoly) : p.checkClassFits W = none -> p.checkClassFits W' = none := by
  have hF := fields_mono hW
  cases p with
  | numberField mp emb =>
    cases emb <;> (dsimp only [ErasedPoly.checkClassFits, Option.bind]; check_mono hW hF)
  | _ => dsimp only [ErasedPoly.checkClassFits]; check_mono hW hF

public theorem checkFields_mono (M : Reval) {W W' : WireLimits} (hW : WireLe W W')
    (v : Part1Value) : v.checkFields M W = none -> v.checkFields M W' = none := by
  have hF := fields_mono hW
  cases v with
  | polynomial p => exact erasedPoly_checkClassFits_mono hW p
  | algebraic fl _ => cases fl <;> (dsimp only [Part1Value.checkFields]; check_mono hW hF)
  | _ => dsimp only [Part1Value.checkFields]; check_mono hW hF

private theorem checkClassFits_mono (M : Reval) {W W' : WireLimits} (hW : WireLe W W')
    (v : Part1Value) : v.checkClassFits M W = none -> v.checkClassFits M W' = none :=
  firstExceeded_cons_mono (checkFields_mono M hW v)
    (firstExceeded_cons_mono (exceeds_mono _ hW.limits.depth _) id)

public theorem checkRecheck_mono (M : Reval) {L L' : Limits} (hL : LimitsLe L L')
    (v : Part1Value) : v.checkRecheck M L = none -> v.checkRecheck M L' = none := by
  unfold Part1Value.checkRecheck
  cases v.revalItem with
  | none => exact id
  | some x => exact M.recheck_mono L L' x hL

/-! ## Whole-value monotonicity -/

private theorem decodeErasedPoly_mono (M : Reval) {W W' : WireLimits} (hW : WireLe W W')
    {b b' : Storage} (hb : BudgetLe b b') (bs : List Byte) :
    StateDecMono (decodeErasedPoly M W b bs) (decodeErasedPoly M W' b' bs) := by
  have hF := fields_mono hW
  refine decMono_bind_state (decMono_refl _) (fun pr => ?_)
  cases pr.1 with
  | rationals =>
    exact stateDecMono_map (fun x => ErasedPoly.rationals x.1 x.2.1 x.2.2)
      (decodePolyTail_mono hF _ _ (fun _ _ r _ => decodeFraction_decMono hF.integerBits true r)
        ratCost hb pr.2)
  | primeField =>
    exact decMono_bind_state (readNatBits_decMono hW.primeBits pr.2) (fun pm =>
      stateDecMono_dite _ (fun hm =>
        decMono_bind_state (within_mono (M.recheck_mono _ _ _ hW.limits)) (fun _ =>
          charge_bind_state_mono _ hb (fun _ _ hb0 =>
            stateDecMono_map (fun x => ErasedPoly.primeField pm.1 hm x.1 x.2.1 x.2.2)
              (decodePolyTail_mono hF _ _
                (fun _ _ r _ => decodeModCoeff_mono hF.integerBits pm.1 r) _ hb0 pm.2)))))
  | numberField =>
    exact decMono_bind_state (decodeAlgMinPoly_mono hF .nodes hb.1 pr.2) (fun pmp =>
      decMono_bind_state (decodeEmbedding_mono hF pmp.2) (fun pe =>
        decMono_bind_state (within_mono (M.recheck_mono _ _ _ hW.limits)) (fun _ =>
          charge_bind_state_mono _ hb (fun _ _ hb0 =>
            stateDecMono_map (fun x => ErasedPoly.numberField pmp.1 pe.1 x.1 x.2.1 x.2.2)
              (decodePolyTail_mono hF _ _ (fun _ _ r hn => decodeNfCoeff_mono hF hn pmp.1.deg r)
                nfCoeffCost hb0 pe.2)))))
  | integers =>
    exact stateDecMono_map (fun x => ErasedPoly.integers x.1 x.2.1 x.2.2)
      (decodePolyTail_mono hF _ _ (fun _ _ r _ => decodeInt_decMono hF.integerBits true r)
        _ hb pr.2)
  | residueRing =>
    exact decMono_bind_state (readNatBits_decMono hF.integerBits pr.2) (fun pm =>
      stateDecMono_dite _ (fun hm =>
        charge_bind_state_mono _ hb (fun _ _ hb0 =>
          stateDecMono_map (fun x => ErasedPoly.residueRing pm.1 hm x.1 x.2.1 x.2.2)
            (decodePolyTail_mono hF _ _
              (fun _ _ r _ => decodeModCoeff_mono hF.integerBits pm.1 r) _ hb0 pm.2))))

private theorem readAlgebraic_mono {W W' : WireLimits} (hW : WireLe W W') {n1 n2 : Nat}
    (hn : n1 <= n2) (fl : AlgFlavor) (bs : List Byte) :
    DecMono (readAlgebraic W n1 fl bs) (readAlgebraic W' n2 fl bs) := by
  have hF := fields_mono hW
  refine decMono_bind ?_ (fun pmp => decMono_map _ (readSize_decMono .exponent hF.exponent pmp.2))
  cases fl
  { exact decodeAlgMinPoly_mono hF .nodes hn bs }
  { exact decodeAlgMinPoly_mono hF .nodes hn bs }
  { exact decodeAlgMinPoly_mono hF .inputBytes hF.inputBytes bs }
  { exact decodeAlgMinPoly_mono hF .inputBytes hF.inputBytes bs }

private theorem readBits_mono {W W' : WireLimits} (hW : WireLe W W') (bs : List Byte) :
    DecMono (readBits W bs) (readBits W' bs) :=
  decMono_bind (readSize_decMono .integerBits hW.bitCount bs) (fun _ => decMono_refl _)

private theorem readPrecision_mono {W W' : WireLimits} (hW : WireLe W W') (bs : List Byte) :
    DecMono (readPrecision W bs) (readPrecision W' bs) :=
  have hB := hW.limits.integerBits
  decMono_bind (readBits_mono hW bs) (fun pb =>
    decMono_bind (decMono_refl _) (fun pm =>
      decMono_bind (decodeFraction_decMono hB false pm.2) (fun pa =>
        decMono_bind (decodeFraction_decMono hB false pa.2) (fun pr =>
          decMono_bind (readSize_decMono .integerBits hW.guardBits pr.2) (fun pig =>
            decMono_bind (readSize_decMono .integerBits
              (Nat.sub_le_sub_right hW.bitCount pb.1.1) pig.2) (fun pmg =>
                decMono_map _ (readSize_decMono .integerBits hW.iterations pmg.2)))))))

private theorem readRealBall_mono {W W' : WireLimits} (hW : WireLe W W') (bs : List Byte) :
    DecMono (readRealBall W bs) (readRealBall W' bs) :=
  have hB := hW.limits.integerBits
  decMono_bind (decodeFraction_decMono hB false bs) (fun plo =>
    decMono_bind (decodeFraction_decMono hB false plo.2) (fun _ =>
      decMono_dite _ (fun _ =>
        decMono_bind (decMono_refl _) (fun pg =>
          decMono_bind (readBits_mono hW pg.2) (fun pb =>
            decMono_bind (readSize_decMono .integerBits hW.bitCount pb.2) (fun pw =>
              decMono_dite _ (fun _ =>
                decMono_bind (readSize_decMono .integerBits hW.bitCount pw.2) (fun _ =>
                  decMono_refl _))))))))

private theorem readComplexBall_mono {W W' : WireLimits} (hW : WireLe W W') (bs : List Byte) :
    DecMono (readComplexBall W bs) (readComplexBall W' bs) :=
  have hB := hW.limits.integerBits
  decMono_bind (decodeFraction_decMono hB false bs) (fun prlo =>
    decMono_bind (decodeFraction_decMono hB false prlo.2) (fun prhi =>
      decMono_bind (decodeFraction_decMono hB false prhi.2) (fun pilo =>
        decMono_bind (decodeFraction_decMono hB false pilo.2) (fun _ =>
          decMono_dite _ (fun _ =>
            decMono_bind (decMono_refl _) (fun pg =>
              decMono_bind (readBits_mono hW pg.2) (fun pb =>
                decMono_bind (readSize_decMono .integerBits hW.bitCount pb.2) (fun pw =>
                  decMono_dite _ (fun _ =>
                    decMono_bind (readSize_decMono .integerBits hW.bitCount pw.2) (fun prb =>
                      decMono_bind (readSize_decMono .integerBits hW.bitCount prb.2) (fun _ =>
                        decMono_refl _)))))))))))

private theorem readRoundedReal_mono {W W' : WireLimits} (hW : WireLe W W') (bs : List Byte) :
    DecMono (readRoundedReal W bs) (readRoundedReal W' bs) :=
  decMono_bind (decodeFraction_decMono hW.limits.integerBits false bs) (fun _ =>
    decMono_bind (decMono_refl _) (fun pm =>
      decMono_bind (readBits_mono hW pm.2) (fun _ => decMono_refl _)))

private theorem readScope_mono {W W' : WireLimits} (hW : WireLe W W') {n1 n2 : Nat}
    (hn : n1 <= n2) (bs : List Byte) :
    DecMono (readScope W n1 bs) (readScope W' n2 bs) :=
  decMono_bind (readSize_decMono .nodes hn bs) (fun pn =>
    decMono_bind (decodeScopeEntries_mono (fields_mono hW) none pn.1 pn.2) (fun _ =>
      decMono_refl _))

private theorem readFields_mono {W W' : WireLimits} (hW : WireLe W W') {n1 n2 : Nat}
    (hn : n1 <= n2) (tag : Byte) (bs : List Byte) :
    DecMono (readFields W n1 tag bs) (readFields W' n2 tag bs) := by
  have hin := decodeByteSeq_decMono .inputBytes hW.limits.inputBytes
  refine decMono_ite _ (decMono_map _ (decodeFraction_decMono hW.limits.integerBits false bs)) <|
    decMono_ite _ (decMono_refl _) <|
    decMono_ite _ (decMono_map _ (decodeIdent_decMono .inputBytes hW.limits.inputBytes bs)) <|
    decMono_ite _ (decMono_refl _) <| decMono_ite _ (decMono_refl _) <|
    decMono_ite _ (decMono_refl _) <|
    decMono_ite _ (decMono_bind (decMono_refl _) (fun _ =>
      decMono_bind (decMono_refl _) (fun pe => decMono_map _ (hin pe.2)))) <|
    decMono_ite _ (decMono_bind (decMono_refl _) (fun pc => decMono_map _ (hin pc.2))) <|
    decMono_ite _ (readPrecision_mono hW bs) <| decMono_ite _ (readRealBall_mono hW bs) <|
    decMono_ite _ (readComplexBall_mono hW bs) <| decMono_ite _ (readRoundedReal_mono hW bs) <|
    decMono_ite _ (readScope_mono hW hn bs) ?_
  cases AlgFlavor.ofTag? tag with
  | some fl => exact readAlgebraic_mono hW hn fl bs
  | none =>
    cases StructuredKind.ofTag? tag with
    | some _ => exact decMono_map _ (hin bs)
    | none => exact decMono_refl _

private theorem admit_mono (M : Reval) {W W' : WireLimits} (hW : WireLe W W')
    {b b' : Storage} (hb : BudgetLe b b') (v : Part1Value) (rem : List Byte) :
    StateDecMono ((admit M W b v).map fun b1 => (v, b1, rem))
      ((admit M W' b' v).map fun b1 => (v, b1, rem)) := by
  unfold admit
  cases hc : v.checkClassFits M W with
  | some _ => exact stateDecMono_rl
  | none =>
    cases hr : v.checkRecheck M W.toLimits with
    | some _ => exact stateDecMono_rl
    | none =>
      rw [checkClassFits_mono M hW v hc, checkRecheck_mono M hW.limits v hr]
      exact charge_map_state_mono _ v rem hb

public theorem decodeValue_mono (M : Reval) {W W' : WireLimits} (hW : WireLe W W')
    {b b' : Storage} (hb : BudgetLe b b') (bs : List Byte) :
    StateDecMono (decodeValue M W b bs) (decodeValue M W' b' bs) := by
  cases bs with
  | nil => exact stateDecMono_refl _
  | cons tag rest =>
    dsimp only [decodeValue]
    cases ReservedSlot.ofTag? tag with
    | some _ => exact stateDecMono_refl _
    | none =>
      dsimp only
      split
      { exact stateDecMono_map Part1Value.polynomial (decodeErasedPoly_mono M hW hb rest) }
      { exact decMono_bind_state (readFields_mono hW hb.1 tag rest)
          (fun p => admit_mono M hW hb p.1 p.2) }

public theorem decodeBody_mono (M : Reval) {L L' : Limits} (hL : LimitsLe L L')
    (bs : List Byte) : DecMono (decodeBody M L bs) (decodeBody M L' bs) := by
  unfold decodeBody
  have hbud : BudgetLe (Storage.mk L.maxNodes L.maxStorageBytes)
      (Storage.mk L'.maxNodes L'.maxStorageBytes) := And.intro hL.nodes hL.storageBytes
  have hv := decodeValue_mono M (wireLimits_mono hL) hbud bs
  cases h : decodeValue M (wireLimits L) (Storage.mk L.maxNodes L.maxStorageBytes) bs with
  | ok p => cases hv.1 p.1 p.2.1 p.2.2 h with | intro _ h1 => rw [h1.1]; exact decMono_refl _
  | error e =>
    cases e with
    | invalid => rw [hv.2.1 h]; exact decMono_refl _
    | unverified => rw [hv.2.2.1 h]; exact decMono_refl _
    | unsupported => rw [hv.2.2.2 h]; exact decMono_refl _
    | resourceLimit _ => exact decMono_rl

public theorem decode_mono (M : Reval) {L L' : Limits} (hL : LimitsLe L L') (bs : List Byte) :
    DecMono (decode M L bs) (decode M L' bs) := by
  match bs with
  | [] | [_] => exact decMono_refl _
  | _ :: tag :: rest =>
    refine decMono_bind (decMono_refl _) (fun _ => ?_)
    cases ReservedSlot.ofTag? tag with
    | some _ => exact decMono_refl _
    | none =>
      exact decMono_bind (decMono_refl _) (fun _ =>
        decMono_bind (need_resourceLimit_mono (Nat.le_trans . hL.inputBytes) .inputBytes)
          (fun _ => decodeBody_mono M hL (tag :: rest)))

public theorem decodeStored_mono (M : Reval) {L L' : Limits} (hL : LimitsLe L L')
    (verify : Part1Value -> Bool) (bs : List Byte) :
    DecMono (decodeStored M L verify bs) (decodeStored M L' verify bs) := by
  match bs with
  | [] | [_] | [_, _] => exact decMono_refl _
  | _ :: k :: tag :: rest =>
    refine decMono_bind (decMono_refl _) (fun _ => ?_)
    cases StoredKind.ofByte k with
    | none => exact decMono_refl _
    | some _ =>
      cases ReservedSlot.ofTag? tag with
      | some _ => exact decMono_refl _
      | none =>
        exact decMono_bind (decMono_refl _) (fun _ =>
          decMono_bind (need_resourceLimit_mono (Nat.le_trans . hL.inputBytes) .inputBytes)
            (fun _ => decMono_bind (decodeBody_mono M hL (tag :: rest)) (fun _ => decMono_refl _)))

end Kalyx.Proofs.Encoding.Monotonicity
