module

public import Kalyx.Spec.Encoding.Codec
import Kalyx.Proofs.Encoding.Primitives
public import Kalyx.Proofs.Encoding.Values
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding Part 1: round-trip, over-limit, and soundness proofs

Proves, for the readers below `decodeErasedPoly` and `readFields`:
* `< 256` byte bounds of polynomial terms and minimal polynomials;
* `DecFitsOrLimit` combinators and exact round-trip / over-limit laws;
* unique-spelling soundness;
* that none of them reports `unverified`.
-/

namespace Kalyx.Proofs.Encoding.RoundTrip

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Value (BaseScalarRing Limits MathState Truth ValueKind isFiniteBinary64Bits
  storageAdd storageZero stringLt compareString)
open Kalyx.Spec.Encoding
open Kalyx.Proofs.Encoding.Primitives
open Kalyx.Proofs.Encoding.Values

/-! ## `DecFitsOrLimit` combinators -/

@[expose] public def DecFitsOrLimit {A : Type} (r : Dec A) (P : Prop) (a : A) : Prop :=
  (P -> r = .ok a) /\ (Not P -> isResourceLimitDec r)

public theorem decFitsOrLimit_ok {A : Type} (a : A) : DecFitsOrLimit (.ok a) True a :=
  And.intro (fun _ => rfl) (fun h => absurd trivial h)

public theorem decFitsOrLimit_congr {A : Type} {r : Dec A} {P Q : Prop} {a : A}
    (hiff : P <-> Q) (h : DecFitsOrLimit r P a) : DecFitsOrLimit r Q a :=
  And.intro (fun hq => h.1 (hiff.mpr hq)) (fun hnq => h.2 (fun hp => hnq (hiff.mp hp)))

public theorem decFitsOrLimit_map {A B : Type} (g : A -> B) {r : Dec A} {P : Prop} {a : A}
    (h : DecFitsOrLimit r P a) : DecFitsOrLimit (r.map g) P (g a) := by
  refine And.intro (fun hp => by rw [h.1 hp]; rfl) (fun hnp => ?_)
  cases h.2 hnp with | intro f hf => rw [hf]; exact Exists.intro f rfl

public theorem decFitsOrLimit_bind {A B : Type} {r : Dec A} {f : A -> Dec B}
    {P Q : Prop} {a : A} {b : B}
    (hr : DecFitsOrLimit r P a) (hf : P -> DecFitsOrLimit (f a) Q b) :
    DecFitsOrLimit (r.bind f) (P /\ Q) b := by
  refine And.intro (fun hpq => by rw [hr.1 hpq.1]; exact (hf hpq.1).1 hpq.2) (fun hnpq => ?_)
  by_cases hp : P
  { rw [hr.1 hp]; exact (hf hp).2 (fun hq => hnpq (And.intro hp hq)) }
  { cases hr.2 hp with | intro field hfail => rw [hfail]; exact Exists.intro field rfl }

public theorem decFitsOrLimit_bind_true {A B : Type} {r : Dec A} {f : A -> Dec B}
    {Q : Prop} {a : A} {b : B}
    (hr : r = .ok a) (hf : DecFitsOrLimit (f a) Q b) :
    DecFitsOrLimit (r.bind f) Q b := by
  rw [hr]; exact hf

public theorem readSize_fitsOrLimit (field : LimitField) (limit n : Nat) (rest : List Byte) :
    DecFitsOrLimit (readSize field limit (encodeNat n ++ rest)) (n <= limit) (n, rest) := by
  refine And.intro (fun h => by rw [readSize_encodeNat]; simp [h]) (fun h => ?_)
  rw [readSize_encodeNat]; simp only [h, ite_false]; exact Exists.intro field rfl

public theorem readNatBits_fitsOrLimit (B n : Nat) (rest : List Byte) :
    DecFitsOrLimit (readNatBits B (encodeNat n ++ rest)) (n.size <= B) (n, rest) := by
  refine And.intro (fun h => by rw [readNatBits_encode]; simp [h]) (fun h => ?_)
  rw [readNatBits_encode]; simp only [h, ite_false]; exact Exists.intro .integerBits rfl

public theorem decodeInt_fitsOrLimit (B : Nat) (nz : Bool) (z : Int) (hz : nz = true -> Ne z 0)
    (rest : List Byte) :
    DecFitsOrLimit (decodeInt B nz (encodeInt z ++ rest)) (z.natAbs.size <= B) (z, rest) := by
  refine And.intro (fun h => by rw [decodeInt_encode B nz z hz]; simp [h]) (fun h => ?_)
  rw [decodeInt_encode B nz z hz]; simp only [h, ite_false]; exact Exists.intro .integerBits rfl

public theorem decodeFraction_fitsOrLimit (B : Nat) (nz : Bool) (f : RawFraction)
    (hred : f.Reduced) (hz : nz = true -> Ne f.num 0) (rest : List Byte) :
    DecFitsOrLimit (decodeFraction B nz (encodeFraction f ++ rest)) (FractionFits B f) (f, rest) :=
  let h := decodeFraction_encode B nz f hred hz rest
  And.intro h.1 (fun hnf => Exists.intro .integerBits (h.2 hnf))

public theorem decodeByteSeq_fitsOrLimit (field : LimitField) (limit : Nat) (xs : List UInt8)
    (rest : List Byte) :
    DecFitsOrLimit (decodeByteSeq field limit (encodeByteSeq xs ++ rest))
      (xs.length <= limit) (xs, rest) := by
  refine And.intro (fun h => by rw [decodeByteSeq_encode]; simp [h]) (fun h => ?_)
  rw [decodeByteSeq_encode]; simp only [h, ite_false]; exact Exists.intro field rfl

public theorem decodeIdent_fitsOrLimit (field : LimitField) (limit : Nat) (x : Ident)
    (rest : List Byte) :
    DecFitsOrLimit (decodeIdent field limit (encodeIdent x ++ rest))
      (x.bytes.length <= limit) (x, rest) := by
  refine And.intro (fun h => by rw [decodeIdent_encode]; simp [h]) (fun h => ?_)
  rw [decodeIdent_encode]; simp only [h, ite_false]; exact Exists.intro field rfl

public theorem charge_fitsOrLimit (c b : Storage) :
    DecFitsOrLimit (charge c b) (BudgetLe c b) (storageSub b c) :=
  And.intro charge_of_le charge_of_not_le

/-! ## Byte bounds `< 256` -/

private theorem mem_append_lt {xs ys : List Byte}
    (hx : forall c, List.Mem c xs -> c < 256) (hy : forall c, List.Mem c ys -> c < 256)
    (b : Byte) (hb : List.Mem b (xs ++ ys)) : b < 256 := by
  have hb' : Membership.mem (xs ++ ys) b := hb
  rw [List.mem_append] at hb'
  cases hb' with | inl h1 => exact hx b h1 | inr h2 => exact hy b h2

private theorem encodePolyTerms_lt_256 {C : Type} (encC : C -> List Byte)
    (hC : forall c b, List.Mem b (encC c) -> b < 256)
    (ts : List (Prod Nat C)) (b : Byte) (hb : List.Mem b (encodePolyTerms encC ts)) : b < 256 := by
  refine mem_append_lt (encodeNat_lt_256 ts.length) (fun c hc => ?_) b hb
  have hc' : Membership.mem (ts.flatMap fun t => encodeNat t.1 ++ encC t.2) c := hc
  rw [List.mem_flatMap] at hc'
  cases hc' with
  | intro t ht => exact mem_append_lt (encodeNat_lt_256 t.1) (hC t.2) c ht.2

private theorem encodeAlgMinPoly_lt_256 (p : AlgMinPoly) (b : Byte)
    (hb : List.Mem b (encodeAlgMinPoly p)) : b < 256 :=
  mem_append_lt (encodeNat_lt_256 p.deg)
    (encodePolyTerms_lt_256 encodeFraction encodeFraction_lt_256 p.lower) b hb

private theorem singleton_lt_256 {x : Byte} (hx : x < 256) (c : Byte) (hc : List.Mem c [x]) :
    c < 256 := by
  cases hc with | head => exact hx | tail _ h => cases h

/-! ## Sub-decoder step-cost helpers -/

private def polyTermsStepCost {C : Type} (len : Nat) (costC : C -> Storage) :
    Option Nat -> List (Prod Nat C) -> Storage
  | _, [] => storageZero
  | prev, t :: ts =>
    storageAdd (storageAdd (polyTermCost len (costC t.2) t.1) (joinCost prev))
      (polyTermsStepCost len costC (some t.1) ts)

private theorem polyTermsStepCost_some_eq {C : Type} (len : Nat) (costC : C -> Storage) :
    forall (d : Nat) (ts : List (Prod Nat C)),
      polyTermsStepCost len costC (some d) ts =
        ts.foldl (fun acc u =>
          storageAdd acc (storageAdd (polyTermCost len (costC u.2) u.1) (Storage.mk 1 4)))
          storageZero
  | _, [] => rfl
  | d, t :: ts => by
    simp only [polyTermsStepCost, joinCost, List.foldl_cons, storageAdd_zero_left]
    rw [foldl_storageAdd_shift, polyTermsStepCost_some_eq len costC t.1 ts]

private theorem polyTermsStepCost_none_eq {C : Type} (len : Nat) (costC : C -> Storage)
    (ts : List (Prod Nat C)) :
    storageAdd (emptyPolyCost ts.length) (polyTermsStepCost len costC none ts) =
      polyTermsCost len costC ts := by
  cases ts with
  | nil => simp [emptyPolyCost, polyTermsStepCost, polyTermsCost, storageAdd_zero_right]
  | cons t rest =>
    simp only [List.length_cons, emptyPolyCost, Nat.succ_ne_zero, ite_false, storageAdd_zero_left,
      polyTermsStepCost, joinCost, storageAdd_zero_right, polyTermsCost]
    rw [polyTermsStepCost_some_eq len costC t.1 rest]

private def algLowerStepCost : List (Prod Nat RawFraction) -> Storage
  | [] => storageZero
  | t :: ts =>
    storageAdd (storageAdd (polyTermCost 1 (ratCost t.2) t.1) (Storage.mk 1 4))
      (algLowerStepCost ts)

private theorem algLowerStepCost_eq (ts : List (Prod Nat RawFraction)) :
    algLowerStepCost ts =
      ts.foldl (fun acc t =>
        storageAdd acc (storageAdd (polyTermCost 1 (ratCost t.2) t.1) (Storage.mk 1 4)))
        storageZero := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    simp only [algLowerStepCost, List.foldl_cons, storageAdd_zero_left]
    rw [foldl_storageAdd_shift, ih]

private def scopeEntriesStepCost : List (Prod Ident (List UInt8)) -> Storage
  | [] => storageZero
  | e :: es =>
    storageAdd (Storage.mk 1 (8 + e.1.bytes.length + e.2.length)) (scopeEntriesStepCost es)

private theorem degreeAbove_of_prev {C : Type} {prev : Option Nat} {t : Prod Nat C}
    (h : forall p, prev = some p -> p < t.1) : degreeAbove prev t.1 = true := by
  cases prev with | none => rfl | some p => simp [degreeAbove, h p rfl]

private theorem identAbove_of_prev {prev : Option Ident} {x : Ident}
    (h : forall p, prev = some p -> stringLt p.name x.name) : identAbove prev x = true := by
  cases prev with
  | none => rfl
  | some p => simp [identAbove, show compareString p.name x.name = .lt from h p rfl]

/-! ## Sub-decoder `DecFitsOrLimit` and soundness theorems -/

private theorem decodePolyTerms_fitsOrLimit {C : Type} (L : Limits) (len : Nat)
    (encC : C -> List Byte) (decC : Nat -> List Byte -> Dec (Prod C (List Byte)))
    (costC : C -> Storage) (fitsC okC : C -> Prop) (needNodes : C -> Nat)
    (hneed : forall c, needNodes c <= (costC c).nodes)
    (hdecC : forall c n rem, okC c ->
      DecFitsOrLimit (decC n (encC c ++ rem)) (fitsC c /\ needNodes c <= n) (c, rem)) :
    forall (prev : Option Nat) (ts : List (Prod Nat C)) (b : Storage) (rest : List Byte),
      ts.Pairwise (fun a b => a.1 < b.1) ->
      (forall p, prev = some p -> forall t, List.Mem t ts -> p < t.1) ->
      (forall t, List.Mem t ts -> okC t.2) ->
      DecFitsOrLimit
        (decodePolyTerms L len decC costC prev ts.length b
          ((ts.flatMap fun t => encodeNat t.1 ++ encC t.2) ++ rest))
        ((forall t, List.Mem t ts -> t.1 <= L.maxExponent /\ fitsC t.2) /\
          BudgetLe (polyTermsStepCost len costC prev ts) b)
        (ts, storageSub b (polyTermsStepCost len costC prev ts), rest)
  | _, [], b, rest, _, _, _ => by
    unfold decodePolyTerms polyTermsStepCost; rw [storageSub_zero]
    exact decFitsOrLimit_congr
      (Iff.intro (fun _ => And.intro (fun _ hm => by cases hm) (And.intro (Nat.zero_le _) (Nat.zero_le _)))
        (fun _ => trivial))
      (decFitsOrLimit_ok ([], b, rest))
  | prev, t :: ts, b, rest, hpw, hprev, hok => by
    unfold decodePolyTerms; simp only [List.length_cons, List.flatMap_cons, List.append_assoc]
    have hab := degreeAbove_of_prev (fun p hp => hprev p hp t (List.Mem.head _))
    let step := storageAdd (polyTermCost len (costC t.2) t.1) (joinCost prev)
    let tailCost := polyTermsStepCost len costC (some t.1) ts
    change DecFitsOrLimit _ _ (t :: ts, storageSub b (storageAdd step tailCost), rest)
    rw [<- storageSub_sub]
    refine decFitsOrLimit_congr ?_
      (decFitsOrLimit_bind (readSize_fitsOrLimit .exponent L.maxExponent t.1 _) (fun _ =>
        decFitsOrLimit_bind_true (need_pos hab .invalid)
          (decFitsOrLimit_bind (hdecC t.2 b.nodes _ (hok t (List.Mem.head _))) (fun _ =>
            decFitsOrLimit_bind (charge_fitsOrLimit step b) (fun _ =>
              decFitsOrLimit_map (fun q => (t :: q.1, q.2))
                (decodePolyTerms_fitsOrLimit L len encC decC costC fitsC okC needNodes hneed hdecC
                  (some t.1) ts (storageSub b step) rest (List.pairwise_cons.mp hpw).2
                  (fun p hp u hu => by injection hp with heq; rw [<- heq]; exact (List.pairwise_cons.mp hpw).1 u hu)
                  (fun u hu => hok u (List.Mem.tail _ hu))))))))
    constructor
    { intro h
      refine And.intro (fun u hu => ?_) ((budgetLe_sub_iff h.2.2.1).mp h.2.2.2.2)
      cases hu with | head => exact And.intro h.1 h.2.1.1 | tail _ htl => exact h.2.2.2.1 u htl }
    { intro h
      have hstep := budgetLe_trans (budgetLe_add_left step tailCost) h.2
      have htail := (budgetLe_sub_iff hstep).mpr h.2
      have hnn : needNodes t.2 <= b.nodes := by
        have h1 := hneed t.2; have h2 := hstep.1
        simp only [step, polyTermCost, storageAdd] at h2; omega
      have ht := h.1 t (List.Mem.head _)
      exact And.intro ht.1 (And.intro (And.intro ht.2 hnn)
        (And.intro hstep (And.intro (fun u hu => h.1 u (List.Mem.tail _ hu)) htail))) }

private theorem decodePolyTerms_sound {C : Type} (L : Limits) (len : Nat)
    (encC : C -> List Byte) (decC : Nat -> List Byte -> Dec (Prod C (List Byte)))
    (costC : C -> Storage) (okC fitsC : C -> Prop)
    (hdecS : forall n c bs rem, decC n bs = .ok (c, rem) -> okC c /\ fitsC c /\ bs = encC c ++ rem) :
    forall (prev : Option Nat) (n : Nat) (b : Storage) (bs : List Byte)
      (ts : List (Prod Nat C)) (b' : Storage) (rest : List Byte),
      decodePolyTerms L len decC costC prev n b bs = .ok (ts, b', rest) ->
      ts.length = n /\ ts.Pairwise (fun a b => a.1 < b.1) /\
      (forall p, prev = some p -> forall t, List.Mem t ts -> p < t.1) /\
      (forall t, List.Mem t ts -> t.1 <= L.maxExponent /\ okC t.2 /\ fitsC t.2) /\
      BudgetLe (polyTermsStepCost len costC prev ts) b /\
      b' = storageSub b (polyTermsStepCost len costC prev ts) /\
      bs = (ts.flatMap fun t => encodeNat t.1 ++ encC t.2) ++ rest
  | _, 0, b, bs, ts, b', rest, h => by
    simp only [decodePolyTerms, Except.ok.injEq, Prod.mk.injEq] at h
    rw [<- h.1, <- h.2.1, <- h.2.2]
    exact And.intro rfl (And.intro List.Pairwise.nil
      (And.intro (fun _ _ _ hm => by cases hm) (And.intro (fun _ hm => by cases hm)
        (And.intro (And.intro (Nat.zero_le _) (Nat.zero_le _)) (And.intro (storageSub_zero b).symm rfl)))))
  | prev, n + 1, b, bs, ts, b', rest, h => by
    unfold decodePolyTerms at h
    cases (bind_eq_ok_iff _ _ _).mp h with | intro pd h1 =>
    cases (bind_eq_ok_iff _ _ _).mp h1.2 with | intro _ h2 =>
    cases (bind_eq_ok_iff _ _ _).mp h2.2 with | intro pc h3 =>
    cases (bind_eq_ok_iff _ _ _).mp h3.2 with | intro b1 h4 =>
    cases (map_eq_ok_iff _ _ _).mp h4.2 with | intro q h5 =>
    cases q with | mk ql q2 => cases q2 with | mk qb qr =>
    have hneed := (need_eq_ok_iff _ _ _).mp h2.1
    have hpds := readSize_sound .exponent L.maxExponent pd.1 bs pd.2 h1.1
    have hpcs := hdecS b.nodes pc.1 pd.2 pc.2 h3.1
    have hchs := (charge_ok_iff _ b b1).mp h4.1
    have ih := decodePolyTerms_sound L len encC decC costC okC fitsC hdecS (some pd.1) n b1 pc.2 ql qb qr h5.1
    have hq := h5.2; simp only [Prod.mk.injEq] at hq
    rw [<- hq.1, <- hq.2.1, <- hq.2.2]
    have hlt : forall p, prev = some p -> p < pd.1 := fun p hp => by rw [hp] at hneed; exact of_decide_eq_true hneed
    refine And.intro (by simp [ih.1]) (And.intro (List.pairwise_cons.mpr (And.intro (ih.2.2.1 pd.1 rfl) ih.2.1))
      (And.intro (fun p hp u hu => by cases hu with | head => exact hlt p hp | tail _ htl => exact Nat.lt_trans (hlt p hp) (ih.2.2.1 pd.1 rfl u htl))
        (And.intro (fun u hu => by cases hu with | head => exact And.intro hpds.1 (And.intro hpcs.1 hpcs.2.1) | tail _ htl => exact ih.2.2.2.1 u htl)
          (And.intro ?_ (And.intro ?_ ?_)))))
    { unfold polyTermsStepCost; rw [hchs.2] at ih; exact (budgetLe_sub_iff hchs.1).mp ih.2.2.2.2.1 }
    { unfold polyTermsStepCost; rw [ih.2.2.2.2.2.1, hchs.2, storageSub_sub] }
    { simp only [List.flatMap_cons, List.append_assoc]; rw [<- ih.2.2.2.2.2.2, <- hpcs.2.2]; exact hpds.2 }

private theorem decodeNfTerms_fitsOrLimit (L : Limits) (deg : Nat) :
    forall (prev : Option Nat) (ts : List (Prod Nat RawFraction)) (rest : List Byte),
      ts.Pairwise (fun a b => a.1 < b.1) ->
      (forall p, prev = some p -> forall t, List.Mem t ts -> p < t.1) ->
      (forall t, List.Mem t ts -> t.1 < deg) ->
      (forall t, List.Mem t ts -> Ne t.2.num 0 /\ t.2.Reduced) ->
      DecFitsOrLimit
        (decodeNfTerms L deg prev ts.length
          ((ts.flatMap fun t => encodeNat t.1 ++ encodeFraction t.2) ++ rest))
        (forall t, List.Mem t ts -> t.1 <= L.maxExponent /\ FractionFits L.maxIntegerBits t.2)
        (ts, rest)
  | _, [], rest, _, _, _, _ => by
    unfold decodeNfTerms
    exact decFitsOrLimit_congr (Iff.intro (fun _ _ hm => by cases hm) (fun _ => trivial))
      (decFitsOrLimit_ok ([], rest))
  | prev, t :: ts, rest, hpw, hprev, hbd, hcan => by
    unfold decodeNfTerms; simp only [List.length_cons, List.flatMap_cons, List.append_assoc]
    have hab : degreeAbove prev t.1 = true /\ t.1 < deg :=
      And.intro (degreeAbove_of_prev (fun p hp => hprev p hp t (List.Mem.head _))) (hbd t (List.Mem.head _))
    have htcan := hcan t (List.Mem.head _)
    refine decFitsOrLimit_congr ?_
      (decFitsOrLimit_bind (readSize_fitsOrLimit .exponent L.maxExponent t.1 _) (fun _ =>
        decFitsOrLimit_bind_true (need_pos hab .invalid)
          (decFitsOrLimit_bind (decodeFraction_fitsOrLimit L.maxIntegerBits true t.2 htcan.2 (fun _ => htcan.1) _) (fun _ =>
            decFitsOrLimit_map (fun q => (t :: q.1, q.2))
              (decodeNfTerms_fitsOrLimit L deg (some t.1) ts rest (List.pairwise_cons.mp hpw).2
                (fun p hp u hu => by injection hp with heq; rw [<- heq]; exact (List.pairwise_cons.mp hpw).1 u hu)
                (fun u hu => hbd u (List.Mem.tail _ hu)) (fun u hu => hcan u (List.Mem.tail _ hu)))))))
    constructor
    { intro h u hu; cases hu with | head => exact And.intro h.1 h.2.1 | tail _ htl => exact h.2.2 u htl }
    { intro h; have ht := h t (List.Mem.head _); exact And.intro ht.1 (And.intro ht.2 (fun u hu => h u (List.Mem.tail _ hu))) }

private theorem decodeNfTerms_sound (L : Limits) (deg : Nat) :
    forall (prev : Option Nat) (k : Nat) (bs : List Byte)
      (ts : List (Prod Nat RawFraction)) (rest : List Byte),
      decodeNfTerms L deg prev k bs = .ok (ts, rest) ->
      ts.length = k /\
      (forall t, List.Mem t ts -> t.1 <= L.maxExponent /\ t.1 < deg /\
        Ne t.2.num 0 /\ t.2.Reduced /\ FractionFits L.maxIntegerBits t.2) /\
      bs = (ts.flatMap fun t => encodeNat t.1 ++ encodeFraction t.2) ++ rest
  | _, 0, bs, ts, rest, h => by
    simp only [decodeNfTerms, Except.ok.injEq, Prod.mk.injEq] at h
    rw [<- h.1, <- h.2]; exact And.intro rfl (And.intro (fun _ hm => by cases hm) rfl)
  | prev, k + 1, bs, ts, rest, h => by
    unfold decodeNfTerms at h
    cases (bind_eq_ok_iff _ _ _).mp h with | intro pd h1 =>
    cases (bind_eq_ok_iff _ _ _).mp h1.2 with | intro _ h2 =>
    cases (bind_eq_ok_iff _ _ _).mp h2.2 with | intro pf h3 =>
    cases (map_eq_ok_iff _ _ _).mp h3.2 with | intro q h4 =>
    have hneed := (need_eq_ok_iff _ _ _).mp h2.1
    have hpds := readSize_sound .exponent L.maxExponent pd.1 bs pd.2 h1.1
    have hpfs := decodeFraction_sound L.maxIntegerBits true pf.1 pd.2 pf.2 h3.1
    have ih := decodeNfTerms_sound L deg (some pd.1) k pf.2 q.1 q.2 h4.1
    have hq := h4.2; simp only [Prod.mk.injEq] at hq
    rw [<- hq.1, <- hq.2]
    refine And.intro (by simp [ih.1]) (And.intro (fun u hu => by
      cases hu with
      | head => exact And.intro hpds.1 (And.intro hneed.2 (And.intro (hpfs.2.2.1 rfl) (And.intro hpfs.1 hpfs.2.1)))
      | tail _ htl => exact ih.2.1 u htl) ?_)
    simp only [List.flatMap_cons, List.append_assoc]; rw [<- ih.2.2, <- hpfs.2.2.2]; exact hpds.2

private theorem decodeNfCoeff_fitsOrLimit (L : Limits) (nodeLimit deg : Nat) (c : NfCoeff deg)
    (hcan : c.Canonical) (hne : Ne c.terms []) (rest : List Byte) :
    DecFitsOrLimit (decodeNfCoeff L nodeLimit deg (encodeNfCoeff c ++ rest))
      ((forall u, List.Mem u c.terms -> u.1 <= L.maxExponent /\ FractionFits L.maxIntegerBits u.2) /\
        c.terms.length <= nodeLimit)
      (c, rest) := by
  unfold decodeNfCoeff encodeNfCoeff encodePolyTerms; rw [List.append_assoc]
  have hlen_ne : (c.terms.length != 0) = true := by
    cases hl : c.terms with | nil => exact absurd hl hne | cons _ _ => rfl
  refine decFitsOrLimit_congr
    (Iff.intro (fun h => And.intro h.2.1 h.1) (fun h => And.intro h.2 (And.intro h.1 trivial)))
    (decFitsOrLimit_bind (readSize_fitsOrLimit .nodes nodeLimit c.terms.length _) (fun _ =>
      decFitsOrLimit_bind_true (need_pos hlen_ne .invalid)
        (decFitsOrLimit_bind
          (decodeNfTerms_fitsOrLimit L deg none c.terms rest c.sorted (fun _ h => by cases h) c.belowDeg hcan)
          (fun _ => by
            dsimp only
            split
            { split
              { cases c; exact decFitsOrLimit_ok _ }
              { exact absurd c.belowDeg (by assumption) } }
            { exact absurd c.sorted (by assumption) }))))

private theorem decodeNfCoeff_sound (L : Limits) (nodeLimit deg : Nat) (c : NfCoeff deg)
    (bs rest : List Byte) (h : decodeNfCoeff L nodeLimit deg bs = .ok (c, rest)) :
    (c.Canonical /\ Ne c.terms []) /\
      (forall u, List.Mem u c.terms -> u.1 <= L.maxExponent /\ FractionFits L.maxIntegerBits u.2) /\
      bs = encodeNfCoeff c ++ rest := by
  unfold decodeNfCoeff at h
  cases (bind_eq_ok_iff _ _ _).mp h with | intro pn h1 =>
  cases (bind_eq_ok_iff _ _ _).mp h1.2 with | intro _ h2 =>
  cases (bind_eq_ok_iff _ _ _).mp h2.2 with | intro q h3 =>
  cases q with | mk ql qr =>
  have hneed := (need_eq_ok_iff _ _ _).mp h2.1
  have h3' := h3.2
  split at h3'
  { next hs =>
    split at h3'
    { next hbd =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h3'
      have hpns := readSize_sound .nodes nodeLimit pn.1 bs pn.2 h1.1
      have hnts := decodeNfTerms_sound L deg none pn.1 pn.2 ql qr h3.1
      rw [<- h3'.1, <- h3'.2]
      have hne : Ne ql [] := fun hnil => by
        rw [hnil] at hnts; have h0 : pn.1 = 0 := hnts.1.symm; rw [h0] at hneed; cases hneed
      refine And.intro (And.intro (fun t ht => And.intro (hnts.2.1 t ht).2.2.1 (hnts.2.1 t ht).2.2.2.1) hne)
        (And.intro (fun u hu => And.intro (hnts.2.1 u hu).1 (hnts.2.1 u hu).2.2.2.2) ?_)
      unfold encodeNfCoeff encodePolyTerms; rw [List.append_assoc, <- hnts.2.2, hnts.1]; exact hpns.2 }
    { cases h3' } }
  { cases h3' }

private theorem decodePolyTail_fitsOrLimit {C : Type} (L : Limits)
    (encC : C -> List Byte) (decC : Nat -> List Byte -> Dec (Prod C (List Byte)))
    (costC : C -> Storage) (hcostPos : forall c, 1 <= (costC c).nodes /\ 4 <= (costC c).bytes)
    (fitsC okC : C -> Prop) (needNodes : C -> Nat) (hneed : forall c, needNodes c <= (costC c).nodes)
    (hdecC : forall c n rem, okC c ->
      DecFitsOrLimit (decC n (encC c ++ rem)) (fitsC c /\ needNodes c <= n) (c, rem))
    (v : Ident) (ts : List (Prod Nat C)) (hpw : ts.Pairwise fun a b => a.1 < b.1)
    (hok : forall t, List.Mem t ts -> okC t.2) (b : Storage) (rest : List Byte) :
    DecFitsOrLimit
      (decodePolyTail L decC costC b (encodeIdent v ++ (encodePolyTerms encC ts ++ rest)))
      ((v.bytes.length <= L.maxInputBytes /\
        forall t, List.Mem t ts -> t.1 <= L.maxExponent /\ fitsC t.2) /\
        BudgetLe (storageAdd (polyTermsCost v.bytes.length costC ts) (nameCost v.bytes.length ts)) b)
      ((v, Subtype.mk ts hpw),
        storageSub b (storageAdd (polyTermsCost v.bytes.length costC ts) (nameCost v.bytes.length ts)), rest) := by
  unfold decodePolyTail encodePolyTerms; rw [List.append_assoc]
  let emp := emptyPolyCost ts.length
  let stp := polyTermsStepCost v.bytes.length costC none ts
  let nam := nameCost v.bytes.length ts
  have hcost1 : storageAdd emp stp = polyTermsCost v.bytes.length costC ts :=
    polyTermsStepCost_none_eq v.bytes.length costC ts
  rw [<- hcost1, <- storageSub_sub, <- storageSub_sub]
  refine decFitsOrLimit_congr ?_
    (decFitsOrLimit_bind (decodeIdent_fitsOrLimit .inputBytes L.maxInputBytes v _) (fun _ =>
      decFitsOrLimit_bind (readSize_fitsOrLimit .nodes b.nodes ts.length _) (fun _ =>
        decFitsOrLimit_bind (charge_fitsOrLimit emp b) (fun _ =>
          decFitsOrLimit_bind (decodePolyTerms_fitsOrLimit L v.bytes.length encC decC costC fitsC okC
            needNodes hneed hdecC none ts (storageSub b emp) rest hpw (fun _ h => by cases h) hok) (fun _ =>
            decFitsOrLimit_bind (charge_fitsOrLimit nam (storageSub (storageSub b emp) stp)) (fun _ => by
              simp only [checkSortedTerms, hpw, dite_true, Except.map]; exact decFitsOrLimit_ok _))))))
  have hptb := polyTermsCost_bounds v.bytes.length costC hcostPos ts
  constructor
  { intro h
    have h12 := (budgetLe_sub_iff h.2.2.1).mp h.2.2.2.1.2
    rw [storageSub_sub] at h
    have h123 := (budgetLe_sub_iff h12).mp h.2.2.2.2.1
    exact And.intro (And.intro h.1 h.2.2.2.1.1) h123 }
  { intro h
    have hbud : BudgetLe (storageAdd (storageAdd emp stp) nam) b := h.2
    have h12 := budgetLe_trans (budgetLe_add_left _ nam) hbud
    have hemp := budgetLe_trans (budgetLe_add_left emp stp) h12
    have hnam : BudgetLe nam (storageSub (storageSub b emp) stp) := by
      rw [storageSub_sub]; exact (budgetLe_sub_iff h12).mpr hbud
    have hlen : ts.length <= b.nodes := Nat.le_trans hptb.2.2 (by rw [<- hcost1]; exact h12.1)
    exact And.intro h.1.1 (And.intro hlen (And.intro hemp
      (And.intro (And.intro h.1.2 ((budgetLe_sub_iff hemp).mpr h12)) (And.intro hnam trivial)))) }

private theorem decodePolyTail_sound {C : Type} (L : Limits)
    (encC : C -> List Byte) (decC : Nat -> List Byte -> Dec (Prod C (List Byte)))
    (costC : C -> Storage) (okC fitsC : C -> Prop)
    (hdecS : forall n c bs rem, decC n bs = .ok (c, rem) -> okC c /\ fitsC c /\ bs = encC c ++ rem)
    (b : Storage) (bs : List Byte) (v : Ident)
    (st : Subtype fun l : List (Prod Nat C) => l.Pairwise fun a b => a.1 < b.1)
    (b' : Storage) (rest : List Byte)
    (h : decodePolyTail L decC costC b bs = .ok ((v, st), b', rest)) :
    v.bytes.length <= L.maxInputBytes /\
      (forall t, List.Mem t st.1 -> t.1 <= L.maxExponent /\ okC t.2 /\ fitsC t.2) /\
      BudgetLe (storageAdd (polyTermsCost v.bytes.length costC st.1) (nameCost v.bytes.length st.1)) b /\
      b' = storageSub b (storageAdd (polyTermsCost v.bytes.length costC st.1) (nameCost v.bytes.length st.1)) /\
      bs = encodeIdent v ++ encodePolyTerms encC st.1 ++ rest := by
  unfold decodePolyTail at h
  cases (bind_eq_ok_iff _ _ _).mp h with | intro pv h1 =>
  cases (bind_eq_ok_iff _ _ _).mp h1.2 with | intro pn h2 =>
  cases (bind_eq_ok_iff _ _ _).mp h2.2 with | intro b0 h3 =>
  cases (bind_eq_ok_iff _ _ _).mp h3.2 with | intro q h4 =>
  cases (bind_eq_ok_iff _ _ _).mp h4.2 with | intro b1 h5 =>
  cases (map_eq_ok_iff _ _ _).mp h5.2 with | intro st0 h6 =>
  have hst := h6.1; unfold checkSortedTerms at hst
  by_cases hpw : q.1.Pairwise fun a b => a.1 < b.1
  { simp only [hpw, dite_true, Except.ok.injEq] at hst
    have hpvs := decodeIdent_sound .inputBytes L.maxInputBytes pv.1 bs pv.2 h1.1
    have hpns := readSize_sound .nodes b.nodes pn.1 pv.2 pn.2 h2.1
    have hch0s := (charge_ok_iff _ b b0).mp h3.1
    have hpts := decodePolyTerms_sound L pv.1.bytes.length encC decC costC okC fitsC hdecS
      none pn.1 b0 pn.2 q.1 q.2.1 q.2.2 h4.1
    have hch1s := (charge_ok_iff _ q.2.1 b1).mp h5.1
    have hEq := h6.2; simp only [Prod.mk.injEq] at hEq
    rw [<- hEq.1.1, <- hEq.1.2, <- hst, <- hEq.2.1, <- hEq.2.2]
    have hcost1 : storageAdd (emptyPolyCost pn.1) (polyTermsStepCost pv.1.bytes.length costC none q.1) =
        polyTermsCost pv.1.bytes.length costC q.1 := by
      rw [<- hpts.1]; exact polyTermsStepCost_none_eq pv.1.bytes.length costC q.1
    have h12 : BudgetLe (polyTermsCost pv.1.bytes.length costC q.1) b := by
      rw [<- hcost1]; rw [hch0s.2] at hpts; exact (budgetLe_sub_iff hch0s.1).mp hpts.2.2.2.2.1
    have hq21 : q.2.1 = storageSub b (polyTermsCost pv.1.bytes.length costC q.1) := by
      rw [hpts.2.2.2.2.2.1, hch0s.2, storageSub_sub, hcost1]
    refine And.intro hpvs.1 (And.intro hpts.2.2.2.1 (And.intro ?_ (And.intro ?_ ?_)))
    { rw [hq21] at hch1s; exact (budgetLe_sub_iff h12).mp hch1s.1 }
    { rw [hch1s.2, hq21, storageSub_sub] }
    { unfold encodePolyTerms
      rw [List.append_assoc, List.append_assoc, <- hpts.2.2.2.2.2.2, hpts.1, <- hpns.2]; exact hpvs.2 } }
  { simp [hpw] at hst }

private theorem decodeModCoeff_fitsOrLimit (B m r : Nat) (hr : 0 < r /\ r < m) (rest : List Byte) :
    DecFitsOrLimit (decodeModCoeff B m (encodeNat r ++ rest)) (r.size <= B) (r, rest) := by
  unfold decodeModCoeff
  exact decFitsOrLimit_congr (by simp)
    (decFitsOrLimit_bind (readNatBits_fitsOrLimit B r rest) (fun _ =>
      decFitsOrLimit_bind_true (need_pos hr .invalid) (decFitsOrLimit_ok (r, rest))))

private theorem decodeModCoeff_sound (B m r : Nat) (bs rest : List Byte)
    (h : decodeModCoeff B m bs = .ok (r, rest)) :
    (0 < r /\ r < m) /\ r.size <= B /\ bs = encodeNat r ++ rest := by
  unfold decodeModCoeff at h
  cases (bind_eq_ok_iff _ _ _).mp h with | intro p h1 =>
  cases p with | mk p1 p2 =>
  cases (bind_eq_ok_iff _ _ _).mp h1.2 with | intro _ h2 =>
  have hneed := (need_eq_ok_iff _ _ _).mp h2.1
  have hps := readNatBits_sound B p1 bs p2 h1.1
  have heq := h2.2; simp only [Except.ok.injEq, Prod.mk.injEq] at heq
  rw [<- heq.1, <- heq.2]; exact And.intro hneed (And.intro hps.1 hps.2)

private theorem decodeModRing_fitsOrLimit (L : Limits) (b : Storage) (m : Nat) (hm : 2 <= m)
    (v : Ident) (ts : List (Prod Nat Nat)) (hpw : ts.Pairwise fun a b => a.1 < b.1)
    (hcan : forall t, List.Mem t ts -> 0 < t.2 /\ t.2 < m) (rest : List Byte)
    (ctor : forall m' : Nat, 2 <= m' -> Ident -> (l : List (Prod Nat Nat)) ->
      l.Pairwise (fun a b => a.1 < b.1) -> ErasedPoly) :
    DecFitsOrLimit
      ((readNatBits L.maxIntegerBits (encodeNat m ++ (encodeIdent v ++ (encodePolyTerms encodeNat ts ++ rest)))).bind fun pm =>
        if hpm : 2 <= pm.1 then
          (charge (Storage.mk 1 (natBytes pm.1)) b).bind fun b0 =>
            (decodePolyTail L (fun _ => decodeModCoeff L.maxIntegerBits pm.1)
              (fun r => Storage.mk 1 (natBytes r)) b0 pm.2).map fun q =>
              (ctor pm.1 hpm q.1.1 q.1.2.1 q.1.2.2, q.2)
        else .error .invalid)
      ((if L.maxIntegerBits < m.size then some .integerBits
        else if L.maxInputBytes < v.bytes.length then some .inputBytes
        else firstLimitFailure (fun t =>
          if L.maxExponent < t.1 then some .exponent
          else if L.maxIntegerBits < t.2.size then some .integerBits else none) ts) = none /\
        BudgetLe (storageAdd (Storage.mk 1 (natBytes m))
          (storageAdd (polyTermsCost v.bytes.length (fun r => Storage.mk 1 (natBytes r)) ts)
            (nameCost v.bytes.length ts))) b)
      (ctor m hm v ts hpw,
        storageSub b (storageAdd (Storage.mk 1 (natBytes m))
          (storageAdd (polyTermsCost v.bytes.length (fun r => Storage.mk 1 (natBytes r)) ts)
            (nameCost v.bytes.length ts))), rest) := by
  rw [<- storageSub_sub]
  refine decFitsOrLimit_congr ?_
    (decFitsOrLimit_bind (readNatBits_fitsOrLimit L.maxIntegerBits m _) (fun _ => by
      simp only [hm, dite_true]
      exact decFitsOrLimit_bind (charge_fitsOrLimit (Storage.mk 1 (natBytes m)) b) (fun _ =>
        decFitsOrLimit_map (fun q => (ctor m hm q.1.1 q.1.2.1 q.1.2.2, q.2))
          (decodePolyTail_fitsOrLimit L encodeNat (fun _ => decodeModCoeff L.maxIntegerBits m)
            (fun r => Storage.mk 1 (natBytes r)) (fun r => And.intro (Nat.le_refl 1) (by simp [natBytes]))
            (fun r => r.size <= L.maxIntegerBits) (fun r => 0 < r /\ r < m) (fun _ => 0)
            (fun _ => Nat.zero_le _)
            (fun r _ rem hok => decFitsOrLimit_congr (by simp)
              (decodeModCoeff_fitsOrLimit L.maxIntegerBits m r hok rem))
            v ts hpw hcan (storageSub b (Storage.mk 1 (natBytes m))) rest))))
  constructor
  { intro h
    refine And.intro ?_ ((budgetLe_sub_iff h.2.1).mp h.2.2.2)
    have hnm : Not (L.maxIntegerBits < m.size) := Nat.not_lt.mpr h.1
    have hnv : Not (L.maxInputBytes < v.bytes.length) := Nat.not_lt.mpr h.2.2.1.1
    simp only [hnm, hnv, ite_false, firstLimitFailure_eq_none_iff]
    intro t ht; have hti := h.2.2.1.2 t ht
    simp [Nat.not_lt.mpr hti.1, Nat.not_lt.mpr hti.2] }
  { intro h
    have h1c := budgetLe_trans (budgetLe_add_left (Storage.mk 1 (natBytes m)) _) h.2
    have h2c := (budgetLe_sub_iff h1c).mpr h.2
    by_cases hm1 : L.maxIntegerBits < m.size
    { simp [hm1] at h }
    { by_cases hv : L.maxInputBytes < v.bytes.length
      { simp [hm1, hv] at h }
      { simp only [hm1, hv, ite_false, firstLimitFailure_eq_none_iff] at h
        refine And.intro (Nat.not_lt.mp hm1) (And.intro h1c (And.intro (And.intro (Nat.not_lt.mp hv) (fun t ht => ?_)) h2c))
        have hti := h.1 t ht
        by_cases hd : L.maxExponent < t.1
        { simp [hd] at hti }
        { by_cases hr : L.maxIntegerBits < t.2.size
          { simp [hd, hr] at hti }
          { exact And.intro (Nat.not_lt.mp hd) (Nat.not_lt.mp hr) } } } } }

private theorem readBaseRing (r : BaseScalarRing) (xs : List Byte) :
    readEnumByte decodeBaseRingByte (baseRingByte r :: xs) = .ok (r, xs) := by
  cases r <;> rfl

private theorem ok_bind {A B : Type} (a : A) (f : A -> Dec B) :
    (Except.ok a : Dec A).bind f = f a := rfl

private theorem decodeSimpleRing_fitsOrLimit {C : Type} (L : Limits) (b : Storage)
    (encC : C -> List Byte) (decC : List Byte -> Dec (Prod C (List Byte)))
    (costC : C -> Storage) (hcostPos : forall c, 1 <= (costC c).nodes /\ 4 <= (costC c).bytes)
    (fitsC okC : C -> Prop)
    (hdecC : forall c rem, okC c -> DecFitsOrLimit (decC (encC c ++ rem)) (fitsC c) (c, rem))
    (v : Ident) (ts : List (Prod Nat C)) (hpw : ts.Pairwise fun a b => a.1 < b.1)
    (hcan : forall t, List.Mem t ts -> okC t.2) (rest : List Byte)
    (ctor : Ident -> (l : List (Prod Nat C)) -> l.Pairwise (fun a b => a.1 < b.1) -> ErasedPoly) :
    DecFitsOrLimit
      ((charge (Storage.mk 1 4) b).bind fun b0 =>
        (decodePolyTail L (fun _ => decC) costC b0 (encodeIdent v ++ (encodePolyTerms encC ts ++ rest))).map fun q =>
          (ctor q.1.1 q.1.2.1 q.1.2.2, q.2))
      ((v.bytes.length <= L.maxInputBytes /\
        forall t, List.Mem t ts -> t.1 <= L.maxExponent /\ fitsC t.2) /\
        BudgetLe (storageAdd (Storage.mk 1 4)
          (storageAdd (polyTermsCost v.bytes.length costC ts) (nameCost v.bytes.length ts))) b)
      (ctor v ts hpw,
        storageSub b (storageAdd (Storage.mk 1 4)
          (storageAdd (polyTermsCost v.bytes.length costC ts) (nameCost v.bytes.length ts))), rest) := by
  have h1 := charge_fitsOrLimit (Storage.mk 1 4) b
  have h2 := decodePolyTail_fitsOrLimit L encC (fun _ => decC) costC hcostPos fitsC okC
    (fun _ => 0) (fun _ => Nat.zero_le _)
    (fun c _ rem hok => decFitsOrLimit_congr (Iff.intro (fun h => And.intro h (Nat.zero_le _)) And.left) (hdecC c rem hok))
    v ts hpw hcan (storageSub b (Storage.mk 1 4)) rest
  constructor
  { intro h
    have h1c := budgetLe_trans (budgetLe_add_left (Storage.mk 1 4) _) h.2
    rw [h1.1 h1c, ok_bind, h2.1 (And.intro h.1 ((budgetLe_sub_iff h1c).mpr h.2))]
    simp only [Except.map, storageSub_sub] }
  { intro hnf
    by_cases c1 : BudgetLe (Storage.mk 1 4) b
    { rw [h1.1 c1, ok_bind]
      have nc2 : Not ((v.bytes.length <= L.maxInputBytes /\
          forall t, List.Mem t ts -> t.1 <= L.maxExponent /\ fitsC t.2) /\
          BudgetLe (storageAdd (polyTermsCost v.bytes.length costC ts) (nameCost v.bytes.length ts))
            (storageSub b (Storage.mk 1 4))) := fun c2 => hnf (And.intro c2.1 ((budgetLe_sub_iff c1).mp c2.2))
      cases h2.2 nc2 with | intro f hf => rw [hf]; exact Exists.intro f rfl }
    { cases h1.2 c1 with | intro f hf => rw [hf]; exact Exists.intro f rfl } }

/-! ## Tag dispatch and enum reader helpers -/

private theorem ite_nat_f {A : Type} {m n : Nat} [Decidable (m = n)] {a b : A} (h : Not (m = n)) : (if m = n then a else b) = b := by simp [h]

private theorem readEnumByte_eq_ok {E : Type} (dec : Byte -> Dec E) (bs : List Byte)
    (e : E) (rest : List Byte) (h : readEnumByte dec bs = .ok (e, rest)) :
    exists b, bs = b :: rest /\ dec b = .ok e := by
  cases bs with
  | nil => cases h
  | cons b tail =>
    unfold readEnumByte at h
    cases (map_eq_ok_iff _ _ _).mp h with | intro e' he =>
    have h1 := he.2; simp only [Prod.mk.injEq] at h1
    rw [<- h1.1, <- h1.2]; exact Exists.intro b (And.intro rfl he.1)

/-! ## No reader reports `unverified` -/

private theorem decode_ne_unv_of_not_unv {A B : Type} {r : Dec A} {f : A -> Dec B}
    (hr : Ne r (.error .unverified)) (hf : forall a, Ne (f a) (.error .unverified)) :
    Ne (r.bind f) (.error .unverified) := by
  cases r with
  | ok a => exact hf a
  | error _ => intro h; exact hr (by simp only [Except.bind, Except.error.injEq] at h; rw [h])

private theorem map_ne_unv {A B : Type} (g : A -> B) {r : Dec A}
    (hr : Ne r (.error .unverified)) : Ne (r.map g) (.error .unverified) := by
  cases r with | ok _ => intro h; cases h | error _ => intro h; exact hr (by simp only [Except.map, Except.error.injEq] at h; rw [h])

private theorem need_ne_unv (P : Prop) [Decidable P] {k : Rejection} (hk : Ne k .unverified) :
    Ne (need P k) (.error .unverified) := by
  unfold need; split; (intro h; cases h); intro h; exact hk (by injection h)

private theorem readDigits_ne_unv (k : Rejection) (hk : Ne k .unverified) :
    forall (cap : Nat) (bs : List Byte), Ne (readDigits k cap bs) (.error .unverified)
  | cap, [] => by cases cap <;> (unfold readDigits; intro h; cases h)
  | cap, b :: rest => by
    unfold readDigits
    by_cases hs : b = sentinel; { simp [hs] }
    by_cases hb : b < digitBase
    { cases cap with
      | zero => simp only [hs, ite_false, hb, ite_true]; intro h; exact hk (by injection h)
      | succ c => simp only [hs, ite_false, hb, ite_true]; exact map_ne_unv _ (readDigits_ne_unv k hk c rest) }
    simp [hs, hb]

private theorem readCapped_ne_unv (k : Rejection) (hk : Ne k .unverified) (cap : Nat) (bs : List Byte) :
    Ne (readCapped k cap bs) (.error .unverified) :=
  decode_ne_unv_of_not_unv (readDigits_ne_unv k hk cap bs) (fun _ => by split <;> (intro h; cases h))

private theorem readSize_ne_unv (f : LimitField) (limit : Nat) (bs : List Byte) :
    Ne (readSize f limit bs) (.error .unverified) :=
  decode_ne_unv_of_not_unv (readCapped_ne_unv _ (by intro h; cases h) _ bs)
    (fun _ => decode_ne_unv_of_not_unv (need_ne_unv _ (by intro h; cases h)) (fun _ => by intro h; cases h))

private theorem readNatBits_ne_unv (B : Nat) (bs : List Byte) :
    Ne (readNatBits B bs) (.error .unverified) :=
  decode_ne_unv_of_not_unv (readCapped_ne_unv _ (by intro h; cases h) _ bs)
    (fun _ => decode_ne_unv_of_not_unv (need_ne_unv _ (by intro h; cases h)) (fun _ => by intro h; cases h))

private theorem readBytes_ne_unv : forall (n : Nat) (bs : List Byte), Ne (readBytes n bs) (.error .unverified)
  | 0, _ => by intro h; cases h
  | _ + 1, [] => by intro h; cases h
  | n + 1, b :: rest => by unfold readBytes; split; exact map_ne_unv _ (readBytes_ne_unv n rest); intro h; cases h

private theorem decodeInt_ne_unv (B : Nat) (nz : Bool) (bs : List Byte) :
    Ne (decodeInt B nz bs) (.error .unverified) := by
  cases bs with
  | nil => intro h; cases h
  | cons _ tail =>
    exact decode_ne_unv_of_not_unv (need_ne_unv _ (by intro h; cases h)) (fun _ =>
      decode_ne_unv_of_not_unv (readNatBits_ne_unv B tail) (fun _ =>
        decode_ne_unv_of_not_unv (need_ne_unv _ (by intro h; cases h)) (fun _ =>
          decode_ne_unv_of_not_unv (need_ne_unv _ (by intro h; cases h)) (fun _ => by intro h; cases h))))

private theorem decodeFraction_ne_unv (B : Nat) (nz : Bool) (bs : List Byte) :
    Ne (decodeFraction B nz bs) (.error .unverified) :=
  decode_ne_unv_of_not_unv (decodeInt_ne_unv B nz bs) (fun pn => decode_ne_unv_of_not_unv (readNatBits_ne_unv B pn.2) (fun _ => by
    split; exact decode_ne_unv_of_not_unv (need_ne_unv _ (by intro h; cases h)) (fun _ => by intro h; cases h); intro h; cases h))

private theorem decodeByteSeq_ne_unv (f : LimitField) (limit : Nat) (bs : List Byte) :
    Ne (decodeByteSeq f limit bs) (.error .unverified) :=
  decode_ne_unv_of_not_unv (readSize_ne_unv f limit bs) (fun pn => map_ne_unv _ (readBytes_ne_unv pn.1 pn.2))

private theorem decodeIdent_ne_unv (f : LimitField) (limit : Nat) (bs : List Byte) :
    Ne (decodeIdent f limit bs) (.error .unverified) :=
  decode_ne_unv_of_not_unv (readSize_ne_unv f limit bs) (fun p => decode_ne_unv_of_not_unv (need_ne_unv _ (by intro h; cases h)) (fun _ =>
    decode_ne_unv_of_not_unv (readBytes_ne_unv p.1 p.2) (fun q => by
      cases decodeUtf8 q.1 with
      | none => intro h; cases h
      | some s => by_cases hv : validIdent (String.ofList s) = true <;> [simp only [hv, dite_true]; simp only [hv]] <;> (intro h; cases h))))

private theorem readEnumByte_ne_unv {E : Type} (dec : Byte -> Dec E)
    (hdec : forall b, Ne (dec b) (.error .unverified)) (bs : List Byte) :
    Ne (readEnumByte dec bs) (.error .unverified) := by
  cases bs with | nil => intro h; cases h | cons b _ => exact map_ne_unv _ (hdec b)

private theorem decodePolyTerms_ne_unv {C : Type} (L : Limits) (len : Nat)
    (decC : Nat -> List Byte -> Dec (Prod C (List Byte)))
    (hdec : forall n bs, Ne (decC n bs) (.error .unverified)) (costC : C -> Storage) :
    forall (prev : Option Nat) (n : Nat) (b : Storage) (bs : List Byte),
      Ne (decodePolyTerms L len decC costC prev n b bs) (.error .unverified)
  | _, 0, _, _ => by intro h; cases h
  | prev, n + 1, b, bs =>
    decode_ne_unv_of_not_unv (readSize_ne_unv .exponent L.maxExponent bs) (fun pd =>
      decode_ne_unv_of_not_unv (need_ne_unv _ (by intro h; cases h)) (fun _ =>
        decode_ne_unv_of_not_unv (hdec b.nodes pd.2) (fun pc =>
          decode_ne_unv_of_not_unv (charge_never_unverified _ b) (fun b1 =>
            map_ne_unv _ (decodePolyTerms_ne_unv L len decC hdec costC (some pd.1) n b1 pc.2)))))

private theorem decodeNfTerms_ne_unv (L : Limits) (deg : Nat) :
    forall (prev : Option Nat) (k : Nat) (bs : List Byte), Ne (decodeNfTerms L deg prev k bs) (.error .unverified)
  | _, 0, _ => by intro h; cases h
  | prev, k + 1, bs =>
    decode_ne_unv_of_not_unv (readSize_ne_unv .exponent L.maxExponent bs) (fun pd =>
      decode_ne_unv_of_not_unv (need_ne_unv _ (by intro h; cases h)) (fun _ =>
        decode_ne_unv_of_not_unv (decodeFraction_ne_unv L.maxIntegerBits true pd.2) (fun pf =>
          map_ne_unv _ (decodeNfTerms_ne_unv L deg (some pd.1) k pf.2))))

private theorem decodeNfCoeff_ne_unv (L : Limits) (n deg : Nat) (bs : List Byte) :
    Ne (decodeNfCoeff L n deg bs) (.error .unverified) :=
  decode_ne_unv_of_not_unv (readSize_ne_unv .nodes n bs) (fun pn => decode_ne_unv_of_not_unv (need_ne_unv _ (by intro h; cases h)) (fun _ =>
    decode_ne_unv_of_not_unv (decodeNfTerms_ne_unv L deg none pn.1 pn.2) (fun _ => by split <;> [split <;> (intro h; cases h); (intro h; cases h)])))

private theorem decodePolyTail_ne_unv {C : Type} (L : Limits)
    (decC : Nat -> List Byte -> Dec (Prod C (List Byte)))
    (hdec : forall n bs, Ne (decC n bs) (.error .unverified)) (costC : C -> Storage)
    (b : Storage) (bs : List Byte) : Ne (decodePolyTail L decC costC b bs) (.error .unverified) :=
  decode_ne_unv_of_not_unv (decodeIdent_ne_unv .inputBytes L.maxInputBytes bs) (fun pv =>
    decode_ne_unv_of_not_unv (readSize_ne_unv .nodes b.nodes pv.2) (fun pn =>
      decode_ne_unv_of_not_unv (charge_never_unverified _ b) (fun b0 =>
        decode_ne_unv_of_not_unv (decodePolyTerms_ne_unv L pv.1.bytes.length decC hdec costC none pn.1 b0 pn.2) (fun q =>
          decode_ne_unv_of_not_unv (charge_never_unverified _ q.2.1) (fun _ =>
            map_ne_unv _ (by unfold checkSortedTerms; split <;> (intro h; cases h)))))))

private theorem decodeModCoeff_ne_unv (B m : Nat) (bs : List Byte) :
    Ne (decodeModCoeff B m bs) (.error .unverified) :=
  decode_ne_unv_of_not_unv (readNatBits_ne_unv B bs)
    (fun _ => decode_ne_unv_of_not_unv (need_ne_unv _ (by intro h; cases h)) (fun _ => by intro h; cases h))

end Kalyx.Proofs.Encoding.RoundTrip
