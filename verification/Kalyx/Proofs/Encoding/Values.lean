module

public import Kalyx.Spec.Encoding.Codec
import Kalyx.Proofs.Encoding.Primitives
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding Part 1: canonicalization, costs, budgets, and limits helpers

Exports reusable proofs for:
* `Storage` algebra and `charge` budget accounting;
* canonicalization completeness and fixed points across `AlgMinPoly`, `NfCoeff`
  and the term lists of `ErasedPoly`;
* bounds and `foldl` cost shift laws of polynomial term lists with their
  variable name;
* `firstLimitFailure` equivalence lemmas and generous limits for fractions and
  minimal polynomials.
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

public theorem part1Value_kind_canonicalize (v : Part1Value) :
    v.canonicalize.kind = v.kind := by
  cases v <;> rfl

public theorem part1Value_tag_canonicalize (v : Part1Value) :
    v.canonicalize.tag = v.tag := by
  unfold Part1Value.tag
  rw [part1Value_kind_canonicalize]

/-! ## Cost positivity and variable-name costing of term lists -/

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

end Kalyx.Proofs.Encoding.Values
