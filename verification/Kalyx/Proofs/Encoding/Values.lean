module

public import Kalyx.Spec.Encoding.Codec
import Kalyx.Proofs.Encoding.Primitives
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding Part 1: canonicalization, costs, budgets, and limits helpers

Exports reusable proofs for:
* `Storage` algebra and `charge` budget accounting;
* canonicalization completeness, idempotence, and fixed points across
  `AlgMinPoly`, `NfCoeff`, `ErasedPoly`, and `Part1Value`;
* cost positivity, `foldl` cost shift laws, and `0x4E` `ErasedPoly`
  variable-name costing for zero and constant polynomials;
* `firstLimitFailure` / `classFits` equivalence lemmas and generous-limit
  existence (`exists_fits`).
-/

namespace Kalyx.Proofs.Encoding.Values

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Value (BaseScalarRing Limits MathState Truth ValueKind storageAdd storageZero)
open Kalyx.Spec.Encoding
open Kalyx.Proofs.Encoding.Primitives

/-! ## Tag and enum helpers -/

public theorem part1Value_part_and_tag (v : Part1Value) :
    encodingPartOf v.kind = .part1 /\ isPart1DataTag v.tag = true := by
  cases v with
  | algebraic fl _ => cases fl <;> (dsimp only [Part1Value.tag, Part1Value.kind, AlgFlavor.valueKind]; decide)
  | structured sk _ => cases sk <;> (dsimp only [Part1Value.tag, Part1Value.kind, StructuredKind.valueKind]; decide)
  | _ => dsimp only [Part1Value.tag, Part1Value.kind]; decide

public theorem part1Value_tag_lt_256 (v : Part1Value) : v.tag < 256 := by
  cases v with
  | algebraic fl _ => cases fl <;> (dsimp only [Part1Value.tag, Part1Value.kind, AlgFlavor.valueKind]; decide)
  | structured sk _ => cases sk <;> (dsimp only [Part1Value.tag, Part1Value.kind, StructuredKind.valueKind]; decide)
  | _ => dsimp only [Part1Value.tag, Part1Value.kind]; decide

public theorem part1Value_tag_not_reserved (v : Part1Value) :
    ReservedSlot.ofTag? v.tag = none := by
  cases v with
  | algebraic fl _ => cases fl <;> (dsimp only [Part1Value.tag, Part1Value.kind, AlgFlavor.valueKind]; decide)
  | structured sk _ => cases sk <;> (dsimp only [Part1Value.tag, Part1Value.kind, StructuredKind.valueKind]; decide)
  | _ => dsimp only [Part1Value.tag, Part1Value.kind]; decide

public theorem part1Value_tag_not_stored (v : Part1Value) :
    StoredKind.ofByte v.tag = none := by
  cases v with
  | algebraic fl _ => cases fl <;> (dsimp only [Part1Value.tag, Part1Value.kind, AlgFlavor.valueKind]; decide)
  | structured sk _ => cases sk <;> (dsimp only [Part1Value.tag, Part1Value.kind, StructuredKind.valueKind]; decide)
  | _ => dsimp only [Part1Value.tag, Part1Value.kind]; decide

public theorem structuredKind_ofTag?_tag (sk : StructuredKind) :
    StructuredKind.ofTag? sk.tag = some sk := by cases sk <;> rfl

public theorem algFlavor_ofTag?_tag (fl : AlgFlavor) :
    AlgFlavor.ofTag? fl.tag = some fl := by cases fl <;> rfl

public theorem structuredKind_ofTag?_sound (b : Byte) (sk : StructuredKind)
    (h : StructuredKind.ofTag? b = some sk) : b = sk.tag := by
  unfold StructuredKind.ofTag? at h
  have hs := List.find?_some h
  exact (beq_iff_eq.mp hs).symm

public theorem algFlavor_ofTag?_sound (b : Byte) (fl : AlgFlavor)
    (h : AlgFlavor.ofTag? b = some fl) : b = fl.tag := by
  unfold AlgFlavor.ofTag? at h; split at h <;> simp at h <;> (rw [<- h]; rfl)

public theorem decodeMathStateByte_sound (b : Byte) (s : MathState)
    (h : decodeMathStateByte b = .ok s) : b = encodeMathState s := by
  unfold decodeMathStateByte at h; split at h <;> simp at h <;> (rw [<- h]; rfl)

public theorem decodeTruthByte_sound (b : Byte) (t : Truth)
    (h : decodeTruthByte b = .ok t) : b = encodeTruth t := by
  unfold decodeTruthByte at h; split at h <;> simp at h <;> (rw [<- h]; rfl)

public theorem decodeEvidenceByte_sound (b : Byte) (e : Evidence)
    (h : decodeEvidenceByte b = .ok e) : b = encodeEvidence e := by
  unfold decodeEvidenceByte at h; split at h <;> simp at h <;> (rw [<- h]; rfl)

public theorem decodeCompletenessByte_sound (b : Byte) (c : Completeness)
    (h : decodeCompletenessByte b = .ok c) : b = encodeCompleteness c := by
  unfold decodeCompletenessByte at h; split at h <;> simp at h <;> (rw [<- h]; rfl)

public theorem decodeGuaranteeByte_sound (b : Byte) (g : Guarantee)
    (h : decodeGuaranteeByte b = .ok g) : b = encodeGuarantee g := by
  unfold decodeGuaranteeByte at h; split at h <;> simp at h <;> (rw [<- h]; rfl)

public theorem namedConstant_ofByte_sound (b : Byte) (c : NamedConstant)
    (h : NamedConstant.ofByte b = .ok c) : b = c.byte := by
  unfold NamedConstant.ofByte at h; split at h <;> simp at h <;> (rw [<- h]; rfl)

public theorem roundingMode_ofByte_sound (b : Byte) (m : RoundingMode)
    (h : RoundingMode.ofByte b = .ok m) : b = m.byte := by
  unfold RoundingMode.ofByte at h; split at h <;> simp at h <;> (rw [<- h]; rfl)

public theorem decodeBaseRingByte_sound (b : Byte) (r : BaseScalarRing)
    (h : decodeBaseRingByte b = .ok r) : b = baseRingByte r := by
  unfold decodeBaseRingByte at h; split at h <;> simp at h <;> (rw [<- h]; rfl)

public theorem match_check_none (o f : Option LimitField) :
    (match o with | some x => some x | none => f) = none <-> o = none /\ f = none := by
  cases o <;> simp

/-! ## Storage algebra and charge budget accounting -/

@[expose] public def BudgetLe (c b : Storage) : Prop :=
  c.nodes <= b.nodes /\ c.bytes <= b.bytes

@[expose] public def storageSub (b c : Storage) : Storage :=
  Storage.mk (b.nodes - c.nodes) (b.bytes - c.bytes)

public theorem storageAdd_zero_left (a : Storage) : storageAdd storageZero a = a := by
  cases a; simp [storageAdd, storageZero]

public theorem storageAdd_zero_right (a : Storage) : storageAdd a storageZero = a := by
  cases a; simp [storageAdd, storageZero]

public theorem storageAdd_comm (a b : Storage) : storageAdd a b = storageAdd b a := by
  cases a; cases b; simp [storageAdd, Nat.add_comm]

public theorem storageAdd_assoc (a b c : Storage) :
    storageAdd (storageAdd a b) c = storageAdd a (storageAdd b c) := by
  cases a; cases b; cases c; simp [storageAdd, Nat.add_assoc]

public theorem budgetLe_refl (a : Storage) : BudgetLe a a :=
  And.intro (Nat.le_refl _) (Nat.le_refl _)

public theorem budgetLe_trans {a b c : Storage} (h1 : BudgetLe a b) (h2 : BudgetLe b c) :
    BudgetLe a c :=
  And.intro (Nat.le_trans h1.1 h2.1) (Nat.le_trans h1.2 h2.2)

public theorem budgetLe_add_left (a b : Storage) : BudgetLe a (storageAdd a b) :=
  And.intro (Nat.le_add_right _ _) (Nat.le_add_right _ _)

public theorem budgetLe_add_right (a b : Storage) : BudgetLe b (storageAdd a b) :=
  And.intro (Nat.le_add_left _ _) (Nat.le_add_left _ _)

public theorem budgetLe_sub_iff {c1 c2 b : Storage} (h1 : BudgetLe c1 b) :
    BudgetLe c2 (storageSub b c1) <-> BudgetLe (storageAdd c1 c2) b := by
  unfold BudgetLe storageSub storageAdd
  simp only
  have hn := h1.1
  have hb := h1.2
  constructor <;> intro h <;> exact And.intro (by omega) (by omega)

public theorem storageSub_sub (b c1 c2 : Storage) :
    storageSub (storageSub b c1) c2 = storageSub b (storageAdd c1 c2) := by
  unfold storageSub storageAdd
  simp only [Nat.sub_sub]

public theorem storageSub_zero (b : Storage) : storageSub b storageZero = b := by
  cases b; simp [storageSub, storageZero]

public theorem charge_of_le {c b : Storage} (h : BudgetLe c b) :
    charge c b = .ok (storageSub b c) := by
  have hn : Not (b.nodes < c.nodes) := Nat.not_lt.mpr h.1
  have hb : Not (b.bytes < c.bytes) := Nat.not_lt.mpr h.2
  simp [charge, hn, hb, storageSub]

public theorem charge_of_not_le {c b : Storage} (h : Not (BudgetLe c b)) :
    isResourceLimitDec (charge c b) := by
  unfold charge
  by_cases hn : b.nodes < c.nodes
  { simp only [hn, ite_true]; exact Exists.intro .nodes rfl }
  { by_cases hb : b.bytes < c.bytes
    { simp only [hn, ite_false, hb, ite_true]; exact Exists.intro .storageBytes rfl }
    { exfalso
      apply h
      exact And.intro (Nat.not_lt.mp hn) (Nat.not_lt.mp hb) } }

public theorem charge_ok_iff (c b b' : Storage) :
    charge c b = .ok b' <-> BudgetLe c b /\ b' = storageSub b c := by
  constructor
  { intro h
    unfold charge at h
    by_cases hn : b.nodes < c.nodes
    { simp [hn] at h }
    { by_cases hb : b.bytes < c.bytes
      { simp [hn, hb] at h }
      { simp only [hn, hb, ite_false, Except.ok.injEq] at h
        exact And.intro (And.intro (Nat.not_lt.mp hn) (Nat.not_lt.mp hb)) h.symm } } }
  { intro h
    rw [charge_of_le h.1, h.2] }

public theorem charge_never_invalid (c b : Storage) : Ne (charge c b) (.error .invalid) := by
  unfold charge; split; (intro h; cases h); split <;> (intro h; cases h)

public theorem charge_never_unverified (c b : Storage) : Ne (charge c b) (.error .unverified) := by
  unfold charge; split; (intro h; cases h); split <;> (intro h; cases h)

public theorem charge_never_unsupported (c b : Storage) : Ne (charge c b) (.error .unsupported) := by
  unfold charge; split; (intro h; cases h); split <;> (intro h; cases h)

public theorem foldl_storageAdd_shift {A : Type} (f : A -> Storage) :
    forall (ts : List A) (init : Storage),
      ts.foldl (fun acc u => storageAdd acc (f u)) init =
        storageAdd init (ts.foldl (fun acc u => storageAdd acc (f u)) storageZero)
  | [], init => by simp [storageAdd_zero_right]
  | u :: us, init => by
    simp only [List.foldl_cons]
    rw [foldl_storageAdd_shift f us (storageAdd init (f u))]
    rw [foldl_storageAdd_shift f us (storageAdd storageZero (f u))]
    rw [storageAdd_zero_left, storageAdd_assoc]

/-! ## Canonicalization laws -/

public theorem canonRatTerms_canonical (ts : List (Prod Nat RawFraction)) :
    forall t, List.Mem t (canonRatTerms ts) -> Ne t.2.num 0 /\ t.2.Reduced := by
  intro t ht
  have ht' : Membership.mem (canonRatTerms ts) t := ht
  unfold canonRatTerms at ht'
  rw [List.mem_filter, List.mem_map] at ht'
  match ht' with
  | And.intro (Exists.intro u (And.intro _ heq)) hnz =>
    rw [<- heq] at hnz
    rw [<- heq]
    exact And.intro (bne_iff_ne.mp hnz) u.2.reduced_reduce

public theorem canonRatTerms_of_canonical (ts : List (Prod Nat RawFraction))
    (h : forall t, List.Mem t ts -> Ne t.2.num 0 /\ t.2.Reduced) :
    canonRatTerms ts = ts := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    have ht := h t (List.Mem.head _)
    have hred : t.2.reduce = t.2 := RawFraction.reduce_eq_self t.2 ht.2
    have hnz : (t.2.num != 0) = true := bne_iff_ne.mpr ht.1
    have hih := ih (fun u hu => h u (List.Mem.tail _ hu))
    unfold canonRatTerms at hih; unfold canonRatTerms
    simp [hred, hnz, hih]

public theorem algMinPoly_canonical_canonicalize (p : AlgMinPoly) : p.canonicalize.Canonical :=
  canonRatTerms_canonical p.lower

public theorem algMinPoly_canonicalize_eq_self (p : AlgMinPoly) (h : p.Canonical) :
    p.canonicalize = p := by
  cases p with
  | mk deg hpos lower hsorted hbd =>
    unfold AlgMinPoly.canonicalize
    have hl : canonRatTerms lower = lower := canonRatTerms_of_canonical lower h
    congr

public theorem nfCoeff_canonical_canonicalize {deg : Nat} (c : NfCoeff deg) :
    c.canonicalize.Canonical :=
  canonRatTerms_canonical c.terms

public theorem nfCoeff_canonicalize_eq_self {deg : Nat} (c : NfCoeff deg) (h : c.Canonical) :
    c.canonicalize = c := by
  cases c with
  | mk terms hsorted hbd =>
    unfold NfCoeff.canonicalize
    have hl : canonRatTerms terms = terms := canonRatTerms_of_canonical terms h
    congr

private theorem canonModTerms_canonical (m : Nat) (hm : 2 <= m) (ts : List (Prod Nat Nat)) :
    forall t, List.Mem t (canonModTerms m ts) -> 0 < t.2 /\ t.2 < m := by
  intro t ht
  have ht' : Membership.mem (canonModTerms m ts) t := ht
  unfold canonModTerms at ht'
  rw [List.mem_filter, List.mem_map] at ht'
  match ht' with
  | And.intro (Exists.intro u (And.intro _ heq)) hnz =>
    rw [<- heq] at hnz
    rw [<- heq]
    have hne : Ne (u.2 % m) 0 := bne_iff_ne.mp hnz
    have hlt : u.2 % m < m := Nat.mod_lt u.2 (by omega)
    exact And.intro (Nat.pos_of_ne_zero hne) hlt

private theorem canonModTerms_of_canonical (m : Nat) (ts : List (Prod Nat Nat))
    (h : forall t, List.Mem t ts -> 0 < t.2 /\ t.2 < m) :
    canonModTerms m ts = ts := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    have ht := h t (List.Mem.head _)
    have hmod : t.2 % m = t.2 := Nat.mod_eq_of_lt ht.2
    have hnz : (t.2 != 0) = true := bne_iff_ne.mpr (Nat.ne_of_gt ht.1)
    have hih := ih (fun u hu => h u (List.Mem.tail _ hu))
    unfold canonModTerms at hih; unfold canonModTerms
    simp [hmod, hnz, hih]

private theorem canonIntTerms_canonical (ts : List (Prod Nat Int)) :
    forall t, List.Mem t (canonIntTerms ts) -> Ne t.2 0 := by
  intro t ht
  have ht' : Membership.mem (canonIntTerms ts) t := ht
  unfold canonIntTerms at ht'
  rw [List.mem_filter] at ht'
  exact bne_iff_ne.mp ht'.2

private theorem canonIntTerms_of_canonical (ts : List (Prod Nat Int))
    (h : forall t, List.Mem t ts -> Ne t.2 0) :
    canonIntTerms ts = ts := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    have ht := h t (List.Mem.head _)
    have hnz : (t.2 != 0) = true := bne_iff_ne.mpr ht
    have hih := ih (fun u hu => h u (List.Mem.tail _ hu))
    unfold canonIntTerms at hih; unfold canonIntTerms
    simp [hnz, hih]

private theorem canonNfTerms_canonical {deg : Nat} (ts : List (Prod Nat (NfCoeff deg))) :
    forall t, List.Mem t (canonNfTerms ts) -> t.2.Canonical /\ Ne t.2.terms [] := by
  intro t ht
  have ht' : Membership.mem (canonNfTerms ts) t := ht
  unfold canonNfTerms at ht'
  rw [List.mem_filter, List.mem_map] at ht'
  match ht' with
  | And.intro (Exists.intro u (And.intro _ heq)) hne =>
    rw [<- heq] at hne
    rw [<- heq]
    refine And.intro (nfCoeff_canonical_canonicalize u.2) ?_
    intro hnil
    rw [hnil] at hne
    cases hne

private theorem canonNfTerms_of_canonical {deg : Nat} (ts : List (Prod Nat (NfCoeff deg)))
    (h : forall t, List.Mem t ts -> t.2.Canonical /\ Ne t.2.terms []) :
    canonNfTerms ts = ts := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    have ht := h t (List.Mem.head _)
    have hcan : t.2.canonicalize = t.2 := nfCoeff_canonicalize_eq_self t.2 ht.1
    have hne : (!t.2.terms.isEmpty) = true := by
      cases hl : t.2.terms with
      | nil => exact absurd hl ht.2
      | cons _ _ => rfl
    have hih := ih (fun u hu => h u (List.Mem.tail _ hu))
    unfold canonNfTerms at hih; unfold canonNfTerms
    simp [hcan, hne, hih]

public theorem erasedPoly_canonical_canonicalize (p : ErasedPoly) : p.canonicalize.Canonical := by
  cases p with
  | rationals v ts hs => exact canonRatTerms_canonical ts
  | primeField m hm v ts hs => exact canonModTerms_canonical m hm ts
  | numberField g mp ri v ts hs =>
    exact And.intro (algMinPoly_canonical_canonicalize mp) (canonNfTerms_canonical ts)
  | integers v ts hs => exact canonIntTerms_canonical ts
  | residueRing m hm v ts hs => exact canonModTerms_canonical m hm ts

public theorem erasedPoly_canonicalize_eq_self (p : ErasedPoly) (h : p.Canonical) :
    p.canonicalize = p := by
  cases p with
  | rationals v ts hs =>
    dsimp only [ErasedPoly.canonicalize]
    have ht := canonRatTerms_of_canonical ts h
    congr
  | primeField m hm v ts hs =>
    dsimp only [ErasedPoly.canonicalize]
    have ht := canonModTerms_of_canonical m ts h
    congr
  | numberField g mp ri v ts hs =>
    cases mp with
    | mk deg hpos lower hsorted hbd =>
      dsimp only [ErasedPoly.canonicalize, AlgMinPoly.canonicalize]
      have hlow : canonRatTerms lower = lower := canonRatTerms_of_canonical lower h.1
      have ht : canonNfTerms ts = ts := canonNfTerms_of_canonical ts h.2
      have hfn : forall (l1 l2 : List (Prod Nat RawFraction)) (hl : l1 = l2) (s1 s2) (b1 b2)
          (t1 t2 : List (Prod Nat (NfCoeff deg))) (ht' : t1 = t2) (st1 st2),
          ErasedPoly.numberField g (AlgMinPoly.mk deg hpos l1 s1 b1) ri v t1 st1 =
          ErasedPoly.numberField g (AlgMinPoly.mk deg hpos l2 s2 b2) ri v t2 st2 := by
        intro _ _ hl; subst hl; intro _ _ _ _ _ _ ht'; subst ht'; intro _ _; rfl
      exact hfn _ _ hlow _ _ _ _ _ _ ht _ _
  | integers v ts hs =>
    dsimp only [ErasedPoly.canonicalize]
    have ht := canonIntTerms_of_canonical ts h
    congr
  | residueRing m hm v ts hs =>
    dsimp only [ErasedPoly.canonicalize]
    have ht := canonModTerms_of_canonical m ts h
    congr

public theorem part1Value_canonical_canonicalize (v : Part1Value) : v.canonicalize.Canonical := by
  cases v with
  | number f => exact f.reduced_reduce
  | polynomial p => exact erasedPoly_canonical_canonicalize p
  | algebraic fl a => exact And.intro (algMinPoly_canonical_canonicalize a.minPoly) rfl
  | realBall lo hi _ _ _ _ _ _ => exact And.intro lo.reduced_reduce hi.reduced_reduce
  | complexBall rlo rhi ilo ihi _ _ _ _ _ _ _ =>
    exact And.intro rlo.reduced_reduce (And.intro rhi.reduced_reduce
      (And.intro ilo.reduced_reduce ihi.reduced_reduce))
  | roundedReal val _ _ _ => exact val.reduced_reduce
  | _ => trivial

public theorem part1Value_canonicalize_eq_self (v : Part1Value) (h : v.Canonical) :
    v.canonicalize = v := by
  cases v with
  | number f =>
    dsimp only [Part1Value.canonicalize]
    rw [RawFraction.reduce_eq_self f h]
  | polynomial p =>
    dsimp only [Part1Value.canonicalize]
    rw [erasedPoly_canonicalize_eq_self p h]
  | algebraic fl a =>
    cases a with
    | mk mp ri hint =>
      dsimp only [Part1Value.canonicalize, AlgNumber.canonicalize]
      have hmp := algMinPoly_canonicalize_eq_self mp h.1
      have hhi : hint = none := h.2
      rw [hmp, hhi]
  | realBall lo hi _ _ _ _ _ _ =>
    dsimp only [Part1Value.canonicalize]
    have h1 := RawFraction.reduce_eq_self lo h.1
    have h2 := RawFraction.reduce_eq_self hi h.2
    congr
  | complexBall rlo rhi ilo ihi _ _ _ _ _ _ _ =>
    dsimp only [Part1Value.canonicalize]
    have h1 := RawFraction.reduce_eq_self rlo h.1
    have h2 := RawFraction.reduce_eq_self rhi h.2.1
    have h3 := RawFraction.reduce_eq_self ilo h.2.2.1
    have h4 := RawFraction.reduce_eq_self ihi h.2.2.2
    congr
  | roundedReal val _ _ _ =>
    dsimp only [Part1Value.canonicalize]
    rw [RawFraction.reduce_eq_self val h]
  | _ => rfl

public theorem part1Value_canonicalize_idem (v : Part1Value) :
    v.canonicalize.canonicalize = v.canonicalize :=
  part1Value_canonicalize_eq_self v.canonicalize (part1Value_canonical_canonicalize v)

public theorem part1Value_kind_canonicalize (v : Part1Value) :
    v.canonicalize.kind = v.kind := by
  cases v <;> rfl

public theorem part1Value_tag_canonicalize (v : Part1Value) :
    v.canonicalize.tag = v.tag := by
  unfold Part1Value.tag
  rw [part1Value_kind_canonicalize]

/-! ## Cost positivity and ErasedPoly variable-name costing -/

public theorem ratBytes_ge_four (f : RawFraction) : 4 <= ratBytes f := by
  unfold ratBytes
  have hden : 1 <= f.den.size := by
    cases hs : f.den.size with
    | zero =>
      have h0 : f.den = 0 := Nat.size_eq_zero.mp hs
      have hpos := f.den_pos
      omega
    | succ _ => omega
  omega

public theorem polyTermsCost_cons_cons {C : Type} (len : Nat) (costC : C -> Storage)
    (t1 t2 : Prod Nat C) (ts : List (Prod Nat C)) :
    polyTermsCost len costC (t1 :: t2 :: ts) =
      storageAdd (polyTermCost len (costC t1.2) t1.1)
        (storageAdd (storageAdd (polyTermCost len (costC t2.2) t2.1) (Storage.mk 1 4))
          (ts.foldl (fun acc u =>
            storageAdd acc (storageAdd (polyTermCost len (costC u.2) u.1) (Storage.mk 1 4)))
            storageZero)) := by
  unfold polyTermsCost
  simp only [List.foldl_cons, storageAdd_zero_left]
  rw [foldl_storageAdd_shift]

public theorem polyTermsCost_tail_eq {C : Type} (len : Nat) (costC : C -> Storage)
    (t : Prod Nat C) (ts : List (Prod Nat C)) :
    storageAdd (storageAdd (polyTermCost len (costC t.2) t.1) (Storage.mk 1 4))
      (ts.foldl (fun acc u =>
        storageAdd acc (storageAdd (polyTermCost len (costC u.2) u.1) (Storage.mk 1 4)))
        storageZero) =
    storageAdd (Storage.mk 1 4) (polyTermsCost len costC (t :: ts)) := by
  unfold polyTermsCost
  rw [storageAdd_comm (polyTermCost len (costC t.2) t.1) (Storage.mk 1 4), storageAdd_assoc]

public theorem polyTermsCost_bounds {C : Type} (len : Nat) (costC : C -> Storage)
    (hC : forall c, 1 <= (costC c).nodes /\ 4 <= (costC c).bytes)
    (ts : List (Prod Nat C)) :
    1 <= (polyTermsCost len costC ts).nodes /\
    4 <= (polyTermsCost len costC ts).bytes /\
    ts.length <= (polyTermsCost len costC ts).nodes := by
  cases ts with
  | nil => simp [polyTermsCost]
  | cons t rest =>
    induction rest generalizing t with
    | nil =>
      have hc := hC t.2
      simp only [polyTermsCost, List.foldl_nil, polyTermCost, storageAdd, List.length_singleton]
      exact And.intro (by omega) (And.intro (by omega) (by omega))
    | cons t2 us ih =>
      have h1 := ih t2
      have hc := hC t.2
      rw [polyTermsCost_cons_cons, polyTermsCost_tail_eq]
      simp only [List.length_cons] at h1
      simp only [storageAdd, polyTermCost, List.length_cons]
      exact And.intro (by omega) (And.intro (by omega) (by omega))

public theorem nfCoeffCost_bounds {deg : Nat} (c : NfCoeff deg) :
    1 <= (nfCoeffCost c).nodes /\
    4 <= (nfCoeffCost c).bytes /\
    c.terms.length <= (nfCoeffCost c).nodes :=
  polyTermsCost_bounds 1 ratCost (fun f => And.intro (Nat.le_refl 1) (ratBytes_ge_four f)) c.terms

private theorem storageAdd_nodes (a b : Storage) : (storageAdd a b).nodes = a.nodes + b.nodes := rfl
private theorem storageAdd_bytes (a b : Storage) : (storageAdd a b).bytes = a.bytes + b.bytes := rfl

private theorem opCost_bytes_ge_len (len d : Nat) (hne : Ne d 0) : len <= (opCost len d).bytes := by
  unfold opCost
  by_cases h0 : d = 0; { exact absurd h0 hne }
  by_cases h1 : d = 1; { simp [h1] }; simp [h0, h1]; omega

private theorem foldl_term_bytes_ge_len {C : Type} (len : Nat) (costC : C -> Storage) :
    forall (ts : List (Prod Nat C)),
      (exists u, List.Mem u ts /\ Ne u.1 0) ->
      len <= (ts.foldl (fun acc u =>
        storageAdd acc (storageAdd (polyTermCost len (costC u.2) u.1) (Storage.mk 1 4)))
        storageZero).bytes
  | [], Exists.intro _ (And.intro hm _) => by cases hm
  | t :: ts, Exists.intro u (And.intro hu hne) => by
    simp only [List.foldl_cons, storageAdd_zero_left]
    rw [foldl_storageAdd_shift, storageAdd_bytes, storageAdd_bytes]
    cases hu with
    | head =>
      have hop := opCost_bytes_ge_len len t.1 hne
      have hpt : (polyTermCost len (costC t.2) t.1).bytes = (opCost len t.1).bytes + (costC t.2).bytes := rfl
      omega
    | tail _ htl =>
      have ih := foldl_term_bytes_ge_len len costC ts (Exists.intro u (And.intro htl hne))
      omega

public theorem len_le_polyTermsCost_add_nameCost {C : Type} (len : Nat) (costC : C -> Storage)
    (ts : List (Prod Nat C)) :
    len <= (storageAdd (polyTermsCost len costC ts) (nameCost len ts)).bytes := by
  by_cases hall : ts.all (fun t => t.1 == 0) = true
  { unfold nameCost; simp [hall, storageAdd] }
  { have hex : exists u, List.Mem u ts /\ Ne u.1 0 := by
      have hf : ts.all (fun t => t.1 == 0) = false := by cases h : ts.all (fun t => t.1 == 0) <;> [rfl; exact absurd h hall]
      rw [List.all_eq_false] at hf
      cases hf with | intro u hu => exact Exists.intro u (And.intro hu.1 (beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hu.2)))
    cases ts with
    | nil => cases hex with | intro _ h => cases h.1
    | cons t rest =>
      dsimp only [polyTermsCost]
      rw [foldl_storageAdd_shift, storageAdd_bytes, storageAdd_bytes, storageAdd_zero_left]
      cases hex with | intro u hu =>
      cases hu.1 with
      | head =>
        have hop := opCost_bytes_ge_len len t.1 hu.2
        have hpt : (polyTermCost len (costC t.2) t.1).bytes = (opCost len t.1).bytes + (costC t.2).bytes := rfl
        omega
      | tail _ htl =>
        have htail := foldl_term_bytes_ge_len len costC rest (Exists.intro u (And.intro htl hu.2))
        omega }

public theorem algMinPolyCost_bounds (p : AlgMinPoly) :
    1 <= (algMinPolyCost p).nodes /\
    4 <= (algMinPolyCost p).bytes /\
    p.lower.length <= (algMinPolyCost p).nodes - (polyTermCost 1 (Storage.mk 1 5) p.deg).nodes := by
  have hlower : forall (ts : List (Prod Nat RawFraction)),
      ts.length <= (ts.foldl (fun acc t =>
        storageAdd acc (storageAdd (polyTermCost 1 (ratCost t.2) t.1) (Storage.mk 1 4)))
        storageZero).nodes := by
    intro ts
    induction ts with
    | nil => simp [storageZero]
    | cons t rest ih =>
      simp only [List.foldl_cons, storageAdd_zero_left, List.length_cons]
      rw [foldl_storageAdd_shift, storageAdd_nodes, storageAdd_nodes]
      have h1 : (Storage.mk 1 4).nodes = 1 := rfl
      omega
  unfold algMinPolyCost
  rw [foldl_storageAdd_shift, storageAdd_nodes, storageAdd_bytes, storageAdd_zero_left]
  have hl := hlower p.lower
  have h1 : 1 <= (polyTermCost 1 (Storage.mk 1 5) p.deg).nodes := by
    simp [polyTermCost, storageAdd]
  have h2 : 4 <= (polyTermCost 1 (Storage.mk 1 5) p.deg).bytes := by
    simp [polyTermCost, storageAdd]
  exact And.intro (by omega) (And.intro (by omega) (by omega))

public theorem ringHeaderCost_nodes_pos (p : ErasedPoly) :
    1 <= (ringHeaderCost p).nodes /\ 4 <= (ringHeaderCost p).bytes := by
  cases p with
  | rationals _ _ _ => dsimp only [ringHeaderCost]; decide
  | primeField m _ _ _ _ => simp [ringHeaderCost, natBytes]
  | numberField g mp ri _ _ _ =>
    have hmp := algMinPolyCost_bounds mp
    simp only [ringHeaderCost, storageAdd]
    exact And.intro (by omega) (by omega)
  | integers _ _ _ => dsimp only [ringHeaderCost]; decide
  | residueRing m _ _ _ _ => simp [ringHeaderCost, natBytes]

private theorem poly_cost_from_parts {C : Type} (hdr : Storage) (len : Nat)
    (costC : C -> Storage) (ts : List (Prod Nat C))
    (hh : 1 <= hdr.nodes /\ 4 <= hdr.bytes)
    (hC : forall c, 1 <= (costC c).nodes /\ 4 <= (costC c).bytes) :
    let tot := storageAdd hdr (storageAdd (polyTermsCost len costC ts) (nameCost len ts))
    2 <= tot.nodes /\ len <= tot.bytes /\ 4 <= tot.bytes := by
  have hpt := polyTermsCost_bounds len costC hC ts
  have hln := len_le_polyTermsCost_add_nameCost len costC ts
  simp only [storageAdd] at hln
  simp only [storageAdd]
  exact And.intro (by omega) (And.intro (by omega) (by omega))

public theorem erasedPoly_cost_bounds (p : ErasedPoly) :
    2 <= p.cost.nodes /\ p.var.bytes.length <= p.cost.bytes /\ 4 <= p.cost.bytes := by
  have hh := ringHeaderCost_nodes_pos p
  cases p with
  | rationals v ts _ => exact poly_cost_from_parts _ v.bytes.length ratCost ts hh (fun f => And.intro (Nat.le_refl 1) (ratBytes_ge_four f))
  | primeField m _ v ts _ => exact poly_cost_from_parts _ v.bytes.length (fun r => Storage.mk 1 (natBytes r)) ts hh (fun r => And.intro (Nat.le_refl 1) (by simp [natBytes]))
  | numberField g mp ri v ts _ => exact poly_cost_from_parts _ v.bytes.length nfCoeffCost ts hh (fun c => And.intro (nfCoeffCost_bounds c).1 (nfCoeffCost_bounds c).2.1)
  | integers v ts _ => exact poly_cost_from_parts _ v.bytes.length (fun z => Storage.mk 1 (intBytes z)) ts hh (fun z => And.intro (Nat.le_refl 1) (by simp [intBytes]))
  | residueRing m _ v ts _ => exact poly_cost_from_parts _ v.bytes.length (fun r => Storage.mk 1 (natBytes r)) ts hh (fun r => And.intro (Nat.le_refl 1) (by simp [natBytes]))

public theorem scopeCost_bounds (es : List (Prod Ident (List UInt8))) :
    1 <= (scopeCost es).nodes /\ 8 <= (scopeCost es).bytes /\
    es.length + 1 = (scopeCost es).nodes := by
  unfold scopeCost
  rw [foldl_storageAdd_shift, storageAdd_nodes, storageAdd_bytes]
  have hlen : forall xs : List (Prod Ident (List UInt8)),
      (xs.foldl (fun acc e => storageAdd acc (Storage.mk 1 (8 + e.1.bytes.length + e.2.length)))
        storageZero).nodes = xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons e rest ih =>
      simp only [List.foldl_cons, storageAdd_zero_left, List.length_cons]
      rw [foldl_storageAdd_shift, storageAdd_nodes, ih]
      change 1 + rest.length = rest.length + 1
      omega
  rw [hlen]
  dsimp only
  exact And.intro (by omega) (And.intro (by omega) (by omega))

public theorem part1Value_cost_pos (v : Part1Value) :
    1 <= v.cost.nodes /\ 4 <= v.cost.bytes := by
  cases v with
  | number f => exact And.intro (Nat.le_refl 1) (ratBytes_ge_four f)
  | polynomial p =>
    have hp := erasedPoly_cost_bounds p
    dsimp only [Part1Value.cost]
    exact And.intro (by omega) hp.2.2
  | binary64 _ => dsimp only [Part1Value.cost]; decide
  | algebraic _ a =>
    have hmp := algMinPolyCost_bounds a.minPoly
    simp only [Part1Value.cost, storageAdd]
    exact And.intro (by omega) (by omega)
  | symbol x => simp [Part1Value.cost]; omega
  | constant _ => dsimp only [Part1Value.cost]; decide
  | truth _ => dsimp only [Part1Value.cost]; decide
  | evidence _ => dsimp only [Part1Value.cost]; decide
  | query _ _ bs => simp [Part1Value.cost]; omega
  | relation _ bs => simp [Part1Value.cost]; omega
  | precision bits _ _ gb => simp [Part1Value.cost]; omega
  | realBall lo hi _ _ _ _ _ _ => simp [Part1Value.cost, storageAdd]; omega
  | complexBall rlo rhi ilo ihi _ _ _ _ _ _ _ => simp [Part1Value.cost, storageAdd]; omega
  | roundedReal val _ _ _ => simp [Part1Value.cost, storageAdd]; omega
  | assumptionScope es _ =>
    have hs := scopeCost_bounds es
    dsimp only [Part1Value.cost]
    exact And.intro hs.1 (by omega)
  | structured _ bs => simp [Part1Value.cost]; omega

/-! ## Per-field `classFits` characterization and generous limits -/

public theorem firstLimitFailure_eq_none_iff {A : Type} (check : A -> Option LimitField)
    (xs : List A) :
    firstLimitFailure check xs = none <-> forall x, List.Mem x xs -> check x = none := by
  induction xs with
  | nil =>
    constructor
    { intro _ _ hm; cases hm }
    { intro _; rfl }
  | cons x rest ih =>
    unfold firstLimitFailure
    cases hx : check x with
    | some f =>
      constructor
      { intro h; cases h }
      { intro ha
        have hnone := ha x (List.Mem.head _)
        rw [hx] at hnone
        cases hnone }
    | none =>
      constructor
      { intro h u hu
        cases hu with
        | head => exact hx
        | tail _ ht => exact ih.mp h u ht }
      { intro ha
        exact ih.mpr (fun u hu => ha u (List.Mem.tail _ hu)) }

public theorem checkFracFits_eq_none_iff (L : Limits) (f : RawFraction) :
    checkFracFits L f = none <-> FractionFits L.maxIntegerBits f := by
  unfold checkFracFits fracFitsBool FractionFits
  by_cases h1 : f.num.natAbs.size <= L.maxIntegerBits
  { by_cases h2 : f.den.size <= L.maxIntegerBits
    { simp [h1, h2] }
    { simp [h1, h2] } }
  { simp [h1] }

public theorem checkAlgMinPolyFits_eq_none_iff (L : Limits) (p : AlgMinPoly) :
    checkAlgMinPolyFits L p = none <->
      p.deg <= L.maxExponent /\
      forall t, List.Mem t p.lower ->
        t.1 <= L.maxExponent /\ FractionFits L.maxIntegerBits t.2 := by
  unfold checkAlgMinPolyFits
  by_cases hdeg : L.maxExponent < p.deg
  { simp only [hdeg, ite_true, reduceCtorEq, false_iff]
    intro h; omega }
  { simp only [hdeg, ite_false, firstLimitFailure_eq_none_iff]
    have hle : p.deg <= L.maxExponent := Nat.not_lt.mp hdeg
    constructor
    { intro ha
      refine And.intro hle (fun t ht => ?_)
      have h1 := ha t ht
      by_cases hd : L.maxExponent < t.1
      { simp [hd] at h1 }
      { simp only [hd, ite_false] at h1
        exact And.intro (Nat.not_lt.mp hd) ((checkFracFits_eq_none_iff L t.2).mp h1) } }
    { intro h t ht
      have h1 := h.2 t ht
      have hnd : Not (L.maxExponent < t.1) := Nat.not_lt.mpr h1.1
      simp only [hnd, ite_false]
      exact (checkFracFits_eq_none_iff L t.2).mpr h1.2 } }

private def listMax {A : Type} (f : A -> Nat) : List A -> Nat
  | [] => 0
  | x :: xs => max (f x) (listMax f xs)

private theorem le_listMax {A : Type} (f : A -> Nat) (xs : List A) (x : A) (hx : List.Mem x xs) :
    f x <= listMax f xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    cases hx with
    | head => exact Nat.le_max_left _ _
    | tail _ ht => exact Nat.le_trans (ih ht) (Nat.le_max_right _ _)

private def fracBound (f : RawFraction) : Nat :=
  max f.num.natAbs.size f.den.size

private theorem checkFracFits_generous (f : RawFraction) (n : Nat) (h : fracBound f <= n) :
    checkFracFits (limitsGenerous n) f = none := by
  rw [checkFracFits_eq_none_iff]
  unfold fracBound at h
  exact And.intro (by simp [limitsGenerous]; omega) (by simp [limitsGenerous]; omega)

private def algMinPolyBound (p : AlgMinPoly) : Nat :=
  max p.deg (listMax (fun t => max t.1 (fracBound t.2)) p.lower)

private theorem checkAlgMinPolyFits_generous (p : AlgMinPoly) (n : Nat)
    (h : algMinPolyBound p <= n) :
    checkAlgMinPolyFits (limitsGenerous n) p = none := by
  rw [checkAlgMinPolyFits_eq_none_iff]
  unfold algMinPolyBound at h
  refine And.intro (by simp [limitsGenerous]; omega) (fun t ht => ?_)
  have hm := le_listMax (fun u => max u.1 (fracBound u.2)) p.lower t ht
  have hf : fracBound t.2 <= n := by omega
  have hcf := (checkFracFits_eq_none_iff (limitsGenerous n) t.2).mp (checkFracFits_generous t.2 n hf)
  exact And.intro (by simp [limitsGenerous]; omega) hcf

private def erasedPolyBound : ErasedPoly -> Nat
  | .rationals v ts _ =>
    max v.bytes.length (listMax (fun t => max t.1 (fracBound t.2)) ts)
  | .primeField p _ v ts _ =>
    max p.size (max v.bytes.length (listMax (fun t => max t.1 t.2.size) ts))
  | .numberField g mp ri v ts _ =>
    max g.bytes.length (max (algMinPolyBound mp) (max ri (max v.bytes.length
      (listMax (fun t => max t.1 (listMax (fun u => max u.1 (fracBound u.2)) t.2.terms)) ts))))
  | .integers v ts _ =>
    max v.bytes.length (listMax (fun t => max t.1 t.2.natAbs.size) ts)
  | .residueRing m _ v ts _ =>
    max m.size (max v.bytes.length (listMax (fun t => max t.1 t.2.size) ts))

private theorem erasedPoly_checkClassFits_generous (p : ErasedPoly) (n : Nat)
    (h : erasedPolyBound p <= n) :
    p.checkClassFits (limitsGenerous n) = none := by
  cases p with
  | rationals v ts _ =>
    dsimp only [erasedPolyBound] at h
    dsimp only [ErasedPoly.checkClassFits, limitsGenerous]
    simp only [Nat.not_lt.mpr (by omega : v.bytes.length <= n), ite_false, firstLimitFailure_eq_none_iff]
    intro t ht; have hm := le_listMax (fun u => max u.1 (fracBound u.2)) ts t ht
    simp only [Nat.not_lt.mpr (by omega : t.1 <= n), ite_false]
    exact checkFracFits_generous t.2 n (by omega)
  | primeField m _ v ts _ =>
    dsimp only [erasedPolyBound] at h
    dsimp only [ErasedPoly.checkClassFits, limitsGenerous]
    simp only [Nat.not_lt.mpr (by omega : m.size <= n), Nat.not_lt.mpr (by omega : v.bytes.length <= n),
      ite_false, firstLimitFailure_eq_none_iff]
    intro t ht; have hm := le_listMax (fun u => max u.1 u.2.size) ts t ht
    simp [Nat.not_lt.mpr (by omega : t.1 <= n), Nat.not_lt.mpr (by omega : t.2.size <= n)]
  | numberField g mp ri v ts _ =>
    dsimp only [erasedPolyBound] at h
    dsimp only [ErasedPoly.checkClassFits]
    rw [checkAlgMinPolyFits_generous mp n (by omega)]
    dsimp only [limitsGenerous]
    simp only [Nat.not_lt.mpr (by omega : g.bytes.length <= n), Nat.not_lt.mpr (by omega : ri <= n),
      Nat.not_lt.mpr (by omega : v.bytes.length <= n), ite_false, firstLimitFailure_eq_none_iff]
    intro t ht
    have hm1 := le_listMax (fun x => max x.1 (listMax (fun u => max u.1 (fracBound u.2)) x.2.terms)) ts t ht
    simp only [Nat.not_lt.mpr (by omega : t.1 <= n), ite_false, firstLimitFailure_eq_none_iff]
    intro u hu; have hm2 := le_listMax (fun x => max x.1 (fracBound x.2)) t.2.terms u hu
    simp only [Nat.not_lt.mpr (by omega : u.1 <= n), ite_false]
    exact checkFracFits_generous u.2 n (by omega)
  | integers v ts _ =>
    dsimp only [erasedPolyBound] at h
    dsimp only [ErasedPoly.checkClassFits, limitsGenerous]
    simp only [Nat.not_lt.mpr (by omega : v.bytes.length <= n), ite_false, firstLimitFailure_eq_none_iff]
    intro t ht; have hm := le_listMax (fun u => max u.1 u.2.natAbs.size) ts t ht
    simp [Nat.not_lt.mpr (by omega : t.1 <= n), Nat.not_lt.mpr (by omega : t.2.natAbs.size <= n)]
  | residueRing m _ v ts _ =>
    dsimp only [erasedPolyBound] at h
    dsimp only [ErasedPoly.checkClassFits, limitsGenerous]
    simp only [Nat.not_lt.mpr (by omega : m.size <= n), Nat.not_lt.mpr (by omega : v.bytes.length <= n),
      ite_false, firstLimitFailure_eq_none_iff]
    intro t ht; have hm := le_listMax (fun u => max u.1 u.2.size) ts t ht
    simp [Nat.not_lt.mpr (by omega : t.1 <= n), Nat.not_lt.mpr (by omega : t.2.size <= n)]

private def part1ValueBound : Part1Value -> Nat
  | .number f => fracBound f
  | .polynomial p => erasedPolyBound p
  | .binary64 _ => 0
  | .algebraic _ a => max (algMinPolyBound a.minPoly) a.rootIndex
  | .symbol x => x.bytes.length
  | .constant _ => 0
  | .truth _ => 0
  | .evidence _ => 0
  | .query _ _ bs => bs.length
  | .relation _ bs => bs.length
  | .precision bits _ _ gb => max bits gb
  | .realBall lo hi _ _ bits wb _ _ => max (fracBound lo) (max (fracBound hi) (max bits wb))
  | .complexBall rlo rhi ilo ihi _ _ _ bits wb _ _ =>
    max (fracBound rlo) (max (fracBound rhi) (max (fracBound ilo) (max (fracBound ihi) (max bits wb))))
  | .roundedReal val _ bits _ => max (fracBound val) bits
  | .assumptionScope es _ => listMax (fun e => max e.1.bytes.length e.2.length) es
  | .structured _ bs => bs.length

public theorem exists_fits (v : Part1Value) : exists L : Limits, Fits L v := by
  let n := max (part1ValueBound v) (max v.cost.nodes (max v.cost.bytes ((encodeBody v).length + 1)))
  refine Exists.intro (limitsGenerous n) (And.intro (And.intro ?_ (And.intro ?_ ?_)) ?_)
  { unfold Part1Value.classFits
    have hnone : v.checkClassFits (limitsGenerous n) = none := by
      have hb : part1ValueBound v <= n := Nat.le_max_left _ _
      cases v with
      | number f => exact checkFracFits_generous f n hb
      | polynomial p => exact erasedPoly_checkClassFits_generous p n hb
      | binary64 _ | constant _ | truth _ | evidence _ => rfl
      | algebraic _ a =>
        dsimp only [part1ValueBound] at hb; dsimp only [Part1Value.checkClassFits]
        rw [checkAlgMinPolyFits_generous a.minPoly n (by omega)]
        dsimp only [limitsGenerous]; simp [Nat.not_lt.mpr (by omega : a.rootIndex <= n)]
      | symbol x =>
        dsimp only [part1ValueBound] at hb; dsimp only [Part1Value.checkClassFits, limitsGenerous]
        simp [Nat.not_lt.mpr (by omega : x.bytes.length <= n)]
      | query _ _ bs | relation _ bs | structured _ bs =>
        dsimp only [part1ValueBound] at hb; dsimp only [Part1Value.checkClassFits, limitsGenerous]
        simp [Nat.not_lt.mpr (by omega : bs.length <= n)]
      | precision bits _ _ gb =>
        dsimp only [part1ValueBound] at hb; dsimp only [Part1Value.checkClassFits, limitsGenerous]
        simp [Nat.not_lt.mpr (by omega : bits <= n), Nat.not_lt.mpr (by omega : gb <= n)]
      | realBall lo hi _ _ bits wb _ _ =>
        dsimp only [part1ValueBound] at hb; dsimp only [Part1Value.checkClassFits]
        rw [checkFracFits_generous lo n (by omega), checkFracFits_generous hi n (by omega)]
        dsimp only [limitsGenerous]; simp [Nat.not_lt.mpr (by omega : bits <= n), Nat.not_lt.mpr (by omega : wb <= n)]
      | complexBall rlo rhi ilo ihi _ _ _ bits wb _ _ =>
        dsimp only [part1ValueBound] at hb; dsimp only [Part1Value.checkClassFits]
        rw [checkFracFits_generous rlo n (by omega), checkFracFits_generous rhi n (by omega),
          checkFracFits_generous ilo n (by omega), checkFracFits_generous ihi n (by omega)]
        dsimp only [limitsGenerous]; simp [Nat.not_lt.mpr (by omega : bits <= n), Nat.not_lt.mpr (by omega : wb <= n)]
      | roundedReal val _ bits _ =>
        dsimp only [part1ValueBound] at hb; dsimp only [Part1Value.checkClassFits]
        rw [checkFracFits_generous val n (by omega)]
        dsimp only [limitsGenerous]; simp [Nat.not_lt.mpr (by omega : bits <= n)]
      | assumptionScope es _ =>
        dsimp only [part1ValueBound] at hb; dsimp only [Part1Value.checkClassFits, limitsGenerous]
        rw [firstLimitFailure_eq_none_iff]; intro e he
        have hm := le_listMax (fun x => max x.1.bytes.length x.2.length) es e he
        simp [Nat.not_lt.mpr (by omega : e.1.bytes.length <= n), Nat.not_lt.mpr (by omega : e.2.length <= n)]
    rw [hnone]; rfl }
  { simp [limitsGenerous, n] }
  { simp [limitsGenerous, n] }
  { simp [limitsGenerous, n] }

end Kalyx.Proofs.Encoding.Values
