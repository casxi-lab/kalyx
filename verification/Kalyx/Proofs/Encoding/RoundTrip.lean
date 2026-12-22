module

public import Kalyx.Spec.Encoding.Codec
import Kalyx.Proofs.Encoding.Primitives
public import Kalyx.Proofs.Encoding.Values
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding Part 1: round-trip, over-limit, and soundness proofs

Proves:
* `< 256` byte bounds for `encodeBody` and `encode`;
* `DecFitsOrLimit` combinators and exact round-trip / over-limit laws for all
  sub-decoders, `decodeValue`, `decodeBody`, and `decode`;
* unique-spelling soundness (`decodeValue_sound`, `decodeBody_sound`,
  `decode_sound`);
* `decodeValue_ne_unverified` and `decode_ne_unverified`.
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

/-! ## Byte bounds `< 256` for `encodeBody` and `encode` -/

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

private theorem encodeErasedPoly_lt_256 (p : ErasedPoly) (b : Byte)
    (hb : List.Mem b (encodeErasedPoly p)) : b < 256 := by
  cases p with
  | rationals v ts _ =>
    cases hb with
    | head => decide
    | tail _ ht =>
      exact mem_append_lt (encodeIdent_lt_256 v)
        (encodePolyTerms_lt_256 encodeFraction encodeFraction_lt_256 ts) b ht
  | primeField m _ v ts _ =>
    cases hb with
    | head => decide
    | tail _ ht =>
      exact mem_append_lt (mem_append_lt (encodeNat_lt_256 m) (encodeIdent_lt_256 v))
        (encodePolyTerms_lt_256 encodeNat encodeNat_lt_256 ts) b ht
  | numberField g mp ri v ts _ =>
    cases hb with
    | head => decide
    | tail _ ht =>
      exact mem_append_lt
        (mem_append_lt (mem_append_lt (mem_append_lt (encodeIdent_lt_256 g) (encodeAlgMinPoly_lt_256 mp))
          (encodeNat_lt_256 ri)) (encodeIdent_lt_256 v))
        (encodePolyTerms_lt_256 encodeNfCoeff
          (fun c => encodePolyTerms_lt_256 encodeFraction encodeFraction_lt_256 c.terms) ts) b ht
  | integers v ts _ =>
    cases hb with
    | head => decide
    | tail _ ht =>
      exact mem_append_lt (encodeIdent_lt_256 v)
        (encodePolyTerms_lt_256 encodeInt encodeInt_lt_256 ts) b ht
  | residueRing m _ v ts _ =>
    cases hb with
    | head => decide
    | tail _ ht =>
      exact mem_append_lt (mem_append_lt (encodeNat_lt_256 m) (encodeIdent_lt_256 v))
        (encodePolyTerms_lt_256 encodeNat encodeNat_lt_256 ts) b ht

private theorem encodeScopeEntries_lt_256 (es : List (Prod Ident (List UInt8))) (b : Byte)
    (hb : List.Mem b (encodeScopeEntries es)) : b < 256 := by
  refine mem_append_lt (encodeNat_lt_256 es.length) (fun c hc => ?_) b hb
  have hc' : Membership.mem (es.flatMap fun e => encodeIdent e.1 ++ encodeByteSeq e.2) c := hc
  rw [List.mem_flatMap] at hc'
  cases hc' with
  | intro e he => exact mem_append_lt (encodeIdent_lt_256 e.1) (encodeByteSeq_lt_256 e.2) c he.2

private theorem singleton_lt_256 {x : Byte} (hx : x < 256) (c : Byte) (hc : List.Mem c [x]) :
    c < 256 := by
  cases hc with | head => exact hx | tail _ h => cases h

public theorem encodeBody_lt_256 (v : Part1Value) (b : Byte) (hb : List.Mem b (encodeBody v)) :
    b < 256 := by
  unfold encodeBody at hb
  cases hb with
  | head => exact part1Value_tag_lt_256 v
  | tail _ ht =>
    cases v with
    | number f => exact encodeFraction_lt_256 f b ht
    | polynomial p => exact encodeErasedPoly_lt_256 p b ht
    | binary64 x => exact encodeU64BE_lt_256 x.bits b ht
    | algebraic _ a => exact mem_append_lt (encodeAlgMinPoly_lt_256 a.minPoly) (encodeNat_lt_256 a.rootIndex) b ht
    | symbol x => exact encodeIdent_lt_256 x b ht
    | constant c => exact singleton_lt_256 (by cases c <;> decide) b ht
    | truth t => exact singleton_lt_256 (by cases t <;> decide) b ht
    | evidence e => exact singleton_lt_256 (by cases e <;> decide) b ht
    | query t e bs =>
      cases ht with
      | head => cases t <;> decide
      | tail _ h2 => cases h2 with | head => cases e <;> decide | tail _ h3 => exact encodeByteSeq_lt_256 bs b h3
    | relation c bs =>
      cases ht with | head => cases c <;> decide | tail _ h2 => exact encodeByteSeq_lt_256 bs b h2
    | precision bits _ mode gb =>
      exact mem_append_lt (mem_append_lt (encodeNat_lt_256 bits) (singleton_lt_256 (by cases mode <;> decide)))
        (encodeNat_lt_256 gb) b ht
    | realBall lo hi _ g bits wb _ _ =>
      exact mem_append_lt
        (mem_append_lt (mem_append_lt (mem_append_lt (encodeFraction_lt_256 lo) (encodeFraction_lt_256 hi))
          (singleton_lt_256 (by cases g <;> decide))) (encodeNat_lt_256 bits))
        (encodeNat_lt_256 wb) b ht
    | complexBall rlo rhi ilo ihi _ _ g bits wb _ _ =>
      exact mem_append_lt
        (mem_append_lt (mem_append_lt
          (mem_append_lt (mem_append_lt (mem_append_lt (encodeFraction_lt_256 rlo) (encodeFraction_lt_256 rhi))
            (encodeFraction_lt_256 ilo)) (encodeFraction_lt_256 ihi))
          (singleton_lt_256 (by cases g <;> decide))) (encodeNat_lt_256 bits))
        (encodeNat_lt_256 wb) b ht
    | roundedReal val mode bits _ =>
      exact mem_append_lt (mem_append_lt (encodeFraction_lt_256 val) (singleton_lt_256 (by cases mode <;> decide)))
        (encodeNat_lt_256 bits) b ht
    | assumptionScope es _ => exact encodeScopeEntries_lt_256 es b ht
    | structured _ bs => exact encodeByteSeq_lt_256 bs b ht

public theorem encode_lt_256 (v : Part1Value) (b : Byte) (hb : List.Mem b (encode v)) : b < 256 := by
  unfold encode at hb
  cases hb with | head => decide | tail _ ht => exact encodeBody_lt_256 v.canonicalize b ht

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

private theorem scopeEntriesStepCost_eq (es : List (Prod Ident (List UInt8))) :
    storageAdd (Storage.mk 1 8) (scopeEntriesStepCost es) = scopeCost es := by
  unfold scopeCost; rw [foldl_storageAdd_shift]; congr 1
  induction es with
  | nil => rfl
  | cons e rest ih =>
    simp only [scopeEntriesStepCost, List.foldl_cons, storageAdd_zero_left]
    rw [foldl_storageAdd_shift, ih]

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

private theorem decodeAlgLower_fitsOrLimit (L : Limits) (deg : Nat) :
    forall (prev : Option Nat) (ts : List (Prod Nat RawFraction)) (b : Storage) (rest : List Byte),
      ts.Pairwise (fun a b => a.1 < b.1) ->
      (forall p, prev = some p -> forall t, List.Mem t ts -> p < t.1) ->
      (forall t, List.Mem t ts -> t.1 < deg) ->
      (forall t, List.Mem t ts -> Ne t.2.num 0 /\ t.2.Reduced) ->
      DecFitsOrLimit
        (decodeAlgLower L deg prev ts.length b
          ((ts.flatMap fun t => encodeNat t.1 ++ encodeFraction t.2) ++ rest))
        ((forall t, List.Mem t ts -> t.1 <= L.maxExponent /\ FractionFits L.maxIntegerBits t.2) /\
          BudgetLe (algLowerStepCost ts) b)
        (ts, storageSub b (algLowerStepCost ts), rest)
  | _, [], b, rest, _, _, _, _ => by
    unfold decodeAlgLower algLowerStepCost; rw [storageSub_zero]
    exact decFitsOrLimit_congr
      (Iff.intro (fun _ => And.intro (fun _ hm => by cases hm) (And.intro (Nat.zero_le _) (Nat.zero_le _)))
        (fun _ => trivial))
      (decFitsOrLimit_ok ([], b, rest))
  | prev, t :: ts, b, rest, hpw, hprev, hbd, hcan => by
    unfold decodeAlgLower; simp only [List.length_cons, List.flatMap_cons, List.append_assoc]
    have hab : degreeAbove prev t.1 = true /\ t.1 < deg :=
      And.intro (degreeAbove_of_prev (fun p hp => hprev p hp t (List.Mem.head _))) (hbd t (List.Mem.head _))
    have htcan := hcan t (List.Mem.head _)
    let step := storageAdd (polyTermCost 1 (ratCost t.2) t.1) (Storage.mk 1 4)
    change DecFitsOrLimit _ _ (t :: ts, storageSub b (storageAdd step (algLowerStepCost ts)), rest)
    rw [<- storageSub_sub]
    refine decFitsOrLimit_congr ?_
      (decFitsOrLimit_bind (readSize_fitsOrLimit .exponent L.maxExponent t.1 _) (fun _ =>
        decFitsOrLimit_bind_true (need_pos hab .invalid)
          (decFitsOrLimit_bind (decodeFraction_fitsOrLimit L.maxIntegerBits true t.2 htcan.2 (fun _ => htcan.1) _) (fun _ =>
            decFitsOrLimit_bind (charge_fitsOrLimit step b) (fun _ =>
              decFitsOrLimit_map (fun q => (t :: q.1, q.2))
                (decodeAlgLower_fitsOrLimit L deg (some t.1) ts (storageSub b step) rest
                  (List.pairwise_cons.mp hpw).2
                  (fun p hp u hu => by injection hp with heq; rw [<- heq]; exact (List.pairwise_cons.mp hpw).1 u hu)
                  (fun u hu => hbd u (List.Mem.tail _ hu)) (fun u hu => hcan u (List.Mem.tail _ hu))))))))
    constructor
    { intro h
      refine And.intro (fun u hu => ?_) ((budgetLe_sub_iff h.2.2.1).mp h.2.2.2.2)
      cases hu with | head => exact And.intro h.1 h.2.1 | tail _ htl => exact h.2.2.2.1 u htl }
    { intro h
      have hstep := budgetLe_trans (budgetLe_add_left step (algLowerStepCost ts)) h.2
      have ht := h.1 t (List.Mem.head _)
      exact And.intro ht.1 (And.intro ht.2 (And.intro hstep
        (And.intro (fun u hu => h.1 u (List.Mem.tail _ hu)) ((budgetLe_sub_iff hstep).mpr h.2)))) }

private theorem decodeAlgLower_sound (L : Limits) (deg : Nat) :
    forall (prev : Option Nat) (k : Nat) (b : Storage) (bs : List Byte)
      (ts : List (Prod Nat RawFraction)) (b' : Storage) (rest : List Byte),
      decodeAlgLower L deg prev k b bs = .ok (ts, b', rest) ->
      ts.length = k /\
      (forall t, List.Mem t ts -> t.1 <= L.maxExponent /\ t.1 < deg /\
        Ne t.2.num 0 /\ t.2.Reduced /\ FractionFits L.maxIntegerBits t.2) /\
      BudgetLe (algLowerStepCost ts) b /\ b' = storageSub b (algLowerStepCost ts) /\
      bs = (ts.flatMap fun t => encodeNat t.1 ++ encodeFraction t.2) ++ rest
  | _, 0, b, bs, ts, b', rest, h => by
    simp only [decodeAlgLower, Except.ok.injEq, Prod.mk.injEq] at h
    rw [<- h.1, <- h.2.1, <- h.2.2]
    exact And.intro rfl (And.intro (fun _ hm => by cases hm)
      (And.intro (And.intro (Nat.zero_le _) (Nat.zero_le _)) (And.intro (storageSub_zero b).symm rfl)))
  | prev, k + 1, b, bs, ts, b', rest, h => by
    unfold decodeAlgLower at h
    cases (bind_eq_ok_iff _ _ _).mp h with | intro pd h1 =>
    cases (bind_eq_ok_iff _ _ _).mp h1.2 with | intro _ h2 =>
    cases (bind_eq_ok_iff _ _ _).mp h2.2 with | intro pf h3 =>
    cases (bind_eq_ok_iff _ _ _).mp h3.2 with | intro b1 h4 =>
    cases (map_eq_ok_iff _ _ _).mp h4.2 with | intro q h5 =>
    cases q with | mk ql q2 => cases q2 with | mk qb qr =>
    have hneed := (need_eq_ok_iff _ _ _).mp h2.1
    have hpds := readSize_sound .exponent L.maxExponent pd.1 bs pd.2 h1.1
    have hpfs := decodeFraction_sound L.maxIntegerBits true pf.1 pd.2 pf.2 h3.1
    have hchs := (charge_ok_iff _ b b1).mp h4.1
    have ih := decodeAlgLower_sound L deg (some pd.1) k b1 pf.2 ql qb qr h5.1
    have hq := h5.2; simp only [Prod.mk.injEq] at hq
    rw [<- hq.1, <- hq.2.1, <- hq.2.2]
    refine And.intro (by simp [ih.1]) (And.intro (fun u hu => by
      cases hu with
      | head => exact And.intro hpds.1 (And.intro hneed.2 (And.intro (hpfs.2.2.1 rfl) (And.intro hpfs.1 hpfs.2.1)))
      | tail _ htl => exact ih.2.1 u htl) (And.intro ?_ (And.intro ?_ ?_)))
    { unfold algLowerStepCost; rw [hchs.2] at ih; exact (budgetLe_sub_iff hchs.1).mp ih.2.2.1 }
    { unfold algLowerStepCost; rw [ih.2.2.2.1, hchs.2, storageSub_sub] }
    { simp only [List.flatMap_cons, List.append_assoc]; rw [<- ih.2.2.2.2, <- hpfs.2.2.2]; exact hpds.2 }

private theorem decodeAlgMinPoly_fitsOrLimit (L : Limits) (b : Storage) (p : AlgMinPoly)
    (hcan : p.Canonical) (rest : List Byte) :
    DecFitsOrLimit (decodeAlgMinPoly L b (encodeAlgMinPoly p ++ rest))
      (checkAlgMinPolyFits L p = none /\ BudgetLe (algMinPolyCost p) b)
      (p, storageSub b (algMinPolyCost p), rest) := by
  unfold decodeAlgMinPoly encodeAlgMinPoly encodePolyTerms
  rw [List.append_assoc, List.append_assoc]
  let lead := polyTermCost 1 (Storage.mk 1 5) p.deg
  let lowerCost := algLowerStepCost p.lower
  have hcost : storageAdd lead lowerCost = algMinPolyCost p := by
    unfold algMinPolyCost; dsimp only [lead, lowerCost]; rw [foldl_storageAdd_shift, storageAdd_zero_left, algLowerStepCost_eq]
  rw [<- hcost, <- storageSub_sub]
  refine decFitsOrLimit_congr ?_
    (decFitsOrLimit_bind (readSize_fitsOrLimit .exponent L.maxExponent p.deg _) (fun _ => by
      simp only [p.deg_pos, dite_true]
      exact decFitsOrLimit_bind (charge_fitsOrLimit lead b) (fun _ =>
        decFitsOrLimit_bind (readSize_fitsOrLimit .nodes (storageSub b lead).nodes p.lower.length _) (fun _ =>
          decFitsOrLimit_bind (decodeAlgLower_fitsOrLimit L p.deg none p.lower (storageSub b lead) rest
            p.sorted (fun _ h => by cases h) p.belowDeg hcan) (fun _ => by
            split
            { split
              { cases p; exact decFitsOrLimit_ok _ }
              { exact absurd p.belowDeg (by assumption) } }
            { exact absurd p.sorted (by assumption) })))))
  rw [checkAlgMinPolyFits_eq_none_iff]
  have hmpb := algMinPolyCost_bounds p
  constructor
  { intro h
    exact And.intro (And.intro h.1 h.2.2.2.1.1) ((budgetLe_sub_iff h.2.1).mp h.2.2.2.1.2) }
  { intro h
    have hbud : BudgetLe (storageAdd lead lowerCost) b := h.2
    have hlead := budgetLe_trans (budgetLe_add_left lead lowerCost) hbud
    have hlen : p.lower.length <= (storageSub b lead).nodes := by
      have hn1 : (algMinPolyCost p).nodes <= b.nodes := by rw [<- hcost]; exact h.2.1
      have hn2 := hmpb.2.2; dsimp only [storageSub, lead]; omega
    exact And.intro h.1.1 (And.intro hlead (And.intro hlen
      (And.intro (And.intro h.1.2 ((budgetLe_sub_iff hlead).mpr hbud)) trivial))) }

private theorem decodeAlgMinPoly_sound (L : Limits) (b : Storage) (bs : List Byte)
    (mp : AlgMinPoly) (b' : Storage) (rest : List Byte)
    (h : decodeAlgMinPoly L b bs = .ok (mp, b', rest)) :
    mp.Canonical /\ checkAlgMinPolyFits L mp = none /\
      BudgetLe (algMinPolyCost mp) b /\ b' = storageSub b (algMinPolyCost mp) /\
      bs = encodeAlgMinPoly mp ++ rest := by
  unfold decodeAlgMinPoly at h
  cases (bind_eq_ok_iff _ _ _).mp h with | intro pdeg h1 =>
  by_cases hpos : 1 <= pdeg.1
  { have h1' := h1.2; simp only [hpos, dite_true] at h1'
    cases (bind_eq_ok_iff _ _ _).mp h1' with | intro b0 h2 =>
    cases (bind_eq_ok_iff _ _ _).mp h2.2 with | intro pn h3 =>
    cases (bind_eq_ok_iff _ _ _).mp h3.2 with | intro q h4 =>
    cases q with | mk ql q2 => cases q2 with | mk qb qr =>
    have h4' := h4.2
    split at h4'
    { next hs =>
      split at h4'
      { next hbd =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at h4'
        have hdegs := readSize_sound .exponent L.maxExponent pdeg.1 bs pdeg.2 h1.1
        have hchs := (charge_ok_iff _ b b0).mp h2.1
        have hpns := readSize_sound .nodes b0.nodes pn.1 pdeg.2 pn.2 h3.1
        have hlows := decodeAlgLower_sound L pdeg.1 none pn.1 b0 pn.2 ql qb qr h4.1
        rw [<- h4'.1, <- h4'.2.1, <- h4'.2.2]
        have hcost : algMinPolyCost (AlgMinPoly.mk pdeg.1 hpos ql hs hbd) =
            storageAdd (polyTermCost 1 (Storage.mk 1 5) pdeg.1) (algLowerStepCost ql) := by
          unfold algMinPolyCost; rw [foldl_storageAdd_shift, storageAdd_zero_left, algLowerStepCost_eq]
        refine And.intro (fun t ht => And.intro (hlows.2.1 t ht).2.2.1 (hlows.2.1 t ht).2.2.2.1)
          (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
        { rw [checkAlgMinPolyFits_eq_none_iff]
          exact And.intro hdegs.1 (fun t ht => And.intro (hlows.2.1 t ht).1 (hlows.2.1 t ht).2.2.2.2) }
        { rw [hcost]; rw [hchs.2] at hlows; exact (budgetLe_sub_iff hchs.1).mp hlows.2.2.1 }
        { rw [hcost, hlows.2.2.2.1, hchs.2, storageSub_sub] }
        { unfold encodeAlgMinPoly encodePolyTerms
          rw [List.append_assoc, List.append_assoc, <- hlows.2.2.2.2, hlows.1, <- hpns.2]; exact hdegs.2 } }
      { cases h4' } }
    { cases h4' } }
  { have h1' := h1.2; simp [hpos] at h1' }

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

private theorem decodeNumberField_fitsOrLimit (L : Limits) (b : Storage)
    (g : Ident) (mp : AlgMinPoly) (ri : Nat) (v : Ident)
    (ts : List (Prod Nat (NfCoeff mp.deg))) (hpw : ts.Pairwise fun a b => a.1 < b.1)
    (hcan : (ErasedPoly.numberField g mp ri v ts hpw).Canonical) (rest : List Byte) :
    DecFitsOrLimit
      ((decodeIdent .inputBytes L.maxInputBytes
        (encodeIdent g ++ (encodeAlgMinPoly mp ++ (encodeNat ri ++ (encodeIdent v ++ (encodePolyTerms encodeNfCoeff ts ++ rest)))))).bind fun pg =>
        (decodeAlgMinPoly L b pg.2).bind fun pmp =>
          (readSize .exponent L.maxExponent pmp.2.2).bind fun pri =>
            (charge (Storage.mk 1 (4 + pg.1.bytes.length + pri.1.size)) pmp.2.1).bind fun b0 =>
              (decodePolyTail L (fun remNodes => decodeNfCoeff L remNodes pmp.1.deg)
                nfCoeffCost b0 pri.2).map fun q =>
                (ErasedPoly.numberField pg.1 pmp.1 pri.1 q.1.1 q.1.2.1 q.1.2.2, q.2))
      ((ErasedPoly.numberField g mp ri v ts hpw).checkClassFits L = none /\
        BudgetLe (ErasedPoly.numberField g mp ri v ts hpw).cost b)
      (ErasedPoly.numberField g mp ri v ts hpw, storageSub b (ErasedPoly.numberField g mp ri v ts hpw).cost, rest) := by
  let cMp := algMinPolyCost mp
  let cHdr := Storage.mk 1 (4 + g.bytes.length + ri.size)
  let cBody := storageAdd (polyTermsCost v.bytes.length nfCoeffCost ts) (nameCost v.bytes.length ts)
  have hcost : storageAdd (storageAdd cMp cHdr) cBody = (ErasedPoly.numberField g mp ri v ts hpw).cost := by
    dsimp only [ErasedPoly.cost, ringHeaderCost, cBody]; rw [storageAdd_comm cMp cHdr]
  have h1 := decodeIdent_fitsOrLimit .inputBytes L.maxInputBytes g
    (encodeAlgMinPoly mp ++ (encodeNat ri ++ (encodeIdent v ++ (encodePolyTerms encodeNfCoeff ts ++ rest))))
  have h2 := decodeAlgMinPoly_fitsOrLimit L b mp hcan.1
    (encodeNat ri ++ (encodeIdent v ++ (encodePolyTerms encodeNfCoeff ts ++ rest)))
  have h3 := readSize_fitsOrLimit .exponent L.maxExponent ri
    (encodeIdent v ++ (encodePolyTerms encodeNfCoeff ts ++ rest))
  have h4 := charge_fitsOrLimit cHdr (storageSub b cMp)
  have h5 := decodePolyTail_fitsOrLimit L encodeNfCoeff (fun remNodes => decodeNfCoeff L remNodes mp.deg)
    nfCoeffCost (fun c => And.intro (nfCoeffCost_bounds c).1 (nfCoeffCost_bounds c).2.1)
    (fun c => forall u, List.Mem u c.terms -> u.1 <= L.maxExponent /\ FractionFits L.maxIntegerBits u.2)
    (fun c => c.Canonical /\ Ne c.terms []) (fun c => c.terms.length)
    (fun c => (nfCoeffCost_bounds c).2.2)
    (fun c n rem hok => decodeNfCoeff_fitsOrLimit L n mp.deg c hok.1 hok.2 rem)
    v ts hpw hcan.2 (storageSub (storageSub b cMp) cHdr) rest
  let P5 := (v.bytes.length <= L.maxInputBytes /\
    forall t, List.Mem t ts -> t.1 <= L.maxExponent /\
      forall u, List.Mem u t.2.terms -> u.1 <= L.maxExponent /\ FractionFits L.maxIntegerBits u.2) /\
    BudgetLe cBody (storageSub (storageSub b cMp) cHdr)
  have hiff : (g.bytes.length <= L.maxInputBytes /\ (checkAlgMinPolyFits L mp = none /\ BudgetLe cMp b) /\
      ri <= L.maxExponent /\ BudgetLe cHdr (storageSub b cMp) /\ P5) <->
      ((ErasedPoly.numberField g mp ri v ts hpw).checkClassFits L = none /\
        BudgetLe (ErasedPoly.numberField g mp ri v ts hpw).cost b) := by
    dsimp only [ErasedPoly.checkClassFits, P5]
    constructor
    { intro h
      have h12 := (budgetLe_sub_iff h.2.1.2).mp h.2.2.2.1
      have h123 : BudgetLe (storageAdd (storageAdd cMp cHdr) cBody) b :=
        (budgetLe_sub_iff h12).mp (by rw [<- storageSub_sub]; exact h.2.2.2.2.2)
      rw [hcost] at h123
      refine And.intro ?_ h123
      simp only [Nat.not_lt.mpr h.1, h.2.1.1, Nat.not_lt.mpr h.2.2.1, Nat.not_lt.mpr h.2.2.2.2.1.1,
        ite_false, firstLimitFailure_eq_none_iff]
      intro t ht; have hti := h.2.2.2.2.1.2 t ht
      simp only [Nat.not_lt.mpr hti.1, ite_false, firstLimitFailure_eq_none_iff]
      intro u hu; have hui := hti.2 u hu
      simp only [Nat.not_lt.mpr hui.1, ite_false]; exact (checkFracFits_eq_none_iff L u.2).mpr hui.2 }
    { intro h
      have hbud : BudgetLe (storageAdd (storageAdd cMp cHdr) cBody) b := by rw [hcost]; exact h.2
      have h12 := budgetLe_trans (budgetLe_add_left _ cBody) hbud
      have h1c := budgetLe_trans (budgetLe_add_left cMp cHdr) h12
      have h3c : BudgetLe cBody (storageSub (storageSub b cMp) cHdr) := by
        rw [storageSub_sub]; exact (budgetLe_sub_iff h12).mpr hbud
      by_cases hg : L.maxInputBytes < g.bytes.length
      { simp [hg] at h }
      { simp only [hg, ite_false] at h
        cases hmp : checkAlgMinPolyFits L mp with
        | some _ => rw [hmp] at h; cases h.1
        | none =>
          rw [hmp] at h
          by_cases hri : L.maxExponent < ri
          { simp [hri] at h }
          { by_cases hv : L.maxInputBytes < v.bytes.length
            { simp [hri, hv] at h }
            { simp only [hri, hv, ite_false, firstLimitFailure_eq_none_iff] at h
              refine And.intro (Nat.not_lt.mp hg) (And.intro (And.intro rfl h1c)
                (And.intro (Nat.not_lt.mp hri) (And.intro ((budgetLe_sub_iff h1c).mpr h12)
                  (And.intro (And.intro (Nat.not_lt.mp hv) (fun t ht => ?_)) h3c))))
              have hti := h.1 t ht
              by_cases hd : L.maxExponent < t.1
              { simp [hd] at hti }
              { simp only [hd, ite_false, firstLimitFailure_eq_none_iff] at hti
                refine And.intro (Nat.not_lt.mp hd) (fun u hu => ?_)
                have hui := hti u hu
                by_cases hd2 : L.maxExponent < u.1
                { simp [hd2] at hui }
                { simp only [hd2, ite_false] at hui
                  exact And.intro (Nat.not_lt.mp hd2) ((checkFracFits_eq_none_iff L u.2).mp hui) } } } } } }
  constructor
  { intro h
    have hp := hiff.mpr h
    rw [h1.1 hp.1, ok_bind, h2.1 hp.2.1, ok_bind, h3.1 hp.2.2.1, ok_bind, h4.1 hp.2.2.2.1, ok_bind, h5.1 hp.2.2.2.2]
    rw [<- hcost]; simp only [Except.map, storageSub_sub]; rfl }
  { intro hnf
    by_cases c1 : g.bytes.length <= L.maxInputBytes
    { rw [h1.1 c1, ok_bind]
      by_cases c2 : checkAlgMinPolyFits L mp = none /\ BudgetLe cMp b
      { rw [h2.1 c2, ok_bind]
        by_cases c3 : ri <= L.maxExponent
        { rw [h3.1 c3, ok_bind]
          by_cases c4 : BudgetLe cHdr (storageSub b cMp)
          { rw [h4.1 c4, ok_bind]
            have nc5 : Not P5 := fun c5 => hnf (hiff.mp (And.intro c1 (And.intro c2 (And.intro c3 (And.intro c4 c5)))))
            cases h5.2 nc5 with | intro f hf => rw [hf]; exact Exists.intro f rfl }
          { cases h4.2 c4 with | intro f hf => rw [hf]; exact Exists.intro f rfl } }
        { cases h3.2 c3 with | intro f hf => rw [hf]; exact Exists.intro f rfl } }
      { cases h2.2 c2 with | intro f hf => rw [hf]; exact Exists.intro f rfl } }
    { cases h1.2 c1 with | intro f hf => rw [hf]; exact Exists.intro f rfl } }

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

private theorem decodeErasedPoly_fitsOrLimit (L : Limits) (b : Storage) (p : ErasedPoly)
    (hcan : p.Canonical) (rest : List Byte) :
    DecFitsOrLimit (decodeErasedPoly L b (encodeErasedPoly p ++ rest))
      (p.checkClassFits L = none /\ BudgetLe p.cost b)
      (p, storageSub b p.cost, rest) := by
  cases p with
  | rationals v ts hpw =>
    dsimp only [encodeErasedPoly]; simp only [List.cons_append, List.append_assoc]; dsimp only [decodeErasedPoly]
    rw [readBaseRing, ok_bind]; dsimp only [ErasedPoly.cost, ringHeaderCost]
    refine decFitsOrLimit_congr ?_
      (decodeSimpleRing_fitsOrLimit L b encodeFraction (decodeFraction L.maxIntegerBits true)
        ratCost (fun f => And.intro (Nat.le_refl 1) (ratBytes_ge_four f))
        (FractionFits L.maxIntegerBits) (fun f => Ne f.num 0 /\ f.Reduced)
        (fun f rem hok => decodeFraction_fitsOrLimit L.maxIntegerBits true f hok.2 (fun _ => hok.1) rem)
        v ts hpw hcan rest ErasedPoly.rationals)
    dsimp only [ErasedPoly.checkClassFits]
    constructor
    { intro h
      refine And.intro ?_ h.2
      simp only [Nat.not_lt.mpr h.1.1, ite_false, firstLimitFailure_eq_none_iff]
      intro t ht; have hti := h.1.2 t ht
      simp only [Nat.not_lt.mpr hti.1, ite_false]; exact (checkFracFits_eq_none_iff L t.2).mpr hti.2 }
    { intro h
      by_cases hv : L.maxInputBytes < v.bytes.length
      { simp [hv] at h }
      { simp only [hv, ite_false, firstLimitFailure_eq_none_iff] at h
        refine And.intro (And.intro (Nat.not_lt.mp hv) (fun t ht => ?_)) h.2
        have hti := h.1 t ht
        by_cases hd : L.maxExponent < t.1
        { simp [hd] at hti }
        { simp only [hd, ite_false] at hti
          exact And.intro (Nat.not_lt.mp hd) ((checkFracFits_eq_none_iff L t.2).mp hti) } } }
  | primeField m hm v ts hpw =>
    dsimp only [encodeErasedPoly]; simp only [List.cons_append, List.append_assoc]; dsimp only [decodeErasedPoly]
    rw [readBaseRing, ok_bind]; dsimp only [ErasedPoly.checkClassFits, ErasedPoly.cost, ringHeaderCost]
    exact decodeModRing_fitsOrLimit L b m hm v ts hpw hcan rest ErasedPoly.primeField
  | numberField g mp ri v ts hpw =>
    dsimp only [encodeErasedPoly]; simp only [List.cons_append, List.append_assoc]; dsimp only [decodeErasedPoly]
    rw [readBaseRing, ok_bind]; dsimp only
    exact decodeNumberField_fitsOrLimit L b g mp ri v ts hpw hcan rest
  | integers v ts hpw =>
    dsimp only [encodeErasedPoly]; simp only [List.cons_append, List.append_assoc]; dsimp only [decodeErasedPoly]
    rw [readBaseRing, ok_bind]; dsimp only [ErasedPoly.cost, ringHeaderCost]
    refine decFitsOrLimit_congr ?_
      (decodeSimpleRing_fitsOrLimit L b encodeInt (decodeInt L.maxIntegerBits true)
        (fun z => Storage.mk 1 (intBytes z)) (fun z => And.intro (Nat.le_refl 1) (by simp [intBytes]))
        (fun z => z.natAbs.size <= L.maxIntegerBits) (fun z => Ne z 0)
        (fun z rem hok => decodeInt_fitsOrLimit L.maxIntegerBits true z (fun _ => hok) rem)
        v ts hpw hcan rest ErasedPoly.integers)
    dsimp only [ErasedPoly.checkClassFits]
    constructor
    { intro h
      refine And.intro ?_ h.2
      simp only [Nat.not_lt.mpr h.1.1, ite_false, firstLimitFailure_eq_none_iff]
      intro t ht; have hti := h.1.2 t ht
      simp [Nat.not_lt.mpr hti.1, Nat.not_lt.mpr hti.2] }
    { intro h
      by_cases hv : L.maxInputBytes < v.bytes.length
      { simp [hv] at h }
      { simp only [hv, ite_false, firstLimitFailure_eq_none_iff] at h
        refine And.intro (And.intro (Nat.not_lt.mp hv) (fun t ht => ?_)) h.2
        have hti := h.1 t ht
        by_cases hd : L.maxExponent < t.1
        { simp [hd] at hti }
        { by_cases hz : L.maxIntegerBits < t.2.natAbs.size
          { simp [hd, hz] at hti }
          { exact And.intro (Nat.not_lt.mp hd) (Nat.not_lt.mp hz) } } } }
  | residueRing m hm v ts hpw =>
    dsimp only [encodeErasedPoly]; simp only [List.cons_append, List.append_assoc]; dsimp only [decodeErasedPoly]
    rw [readBaseRing, ok_bind]; dsimp only [ErasedPoly.checkClassFits, ErasedPoly.cost, ringHeaderCost]
    exact decodeModRing_fitsOrLimit L b m hm v ts hpw hcan rest ErasedPoly.residueRing

private theorem decodeErasedPoly_sound (L : Limits) (b : Storage) (bs : List Byte)
    (p : ErasedPoly) (b' : Storage) (rest : List Byte)
    (h : decodeErasedPoly L b bs = .ok (p, b', rest)) :
    p.Canonical /\ p.checkClassFits L = none /\ BudgetLe p.cost b /\
      b' = storageSub b p.cost /\ bs = encodeErasedPoly p ++ rest := by
  unfold decodeErasedPoly at h
  cases (bind_eq_ok_iff _ _ _).mp h with | intro pr h1 =>
  cases bs with
  | nil => cases h1.1
  | cons rb rtail =>
    have hpr := h1.1; unfold readEnumByte at hpr
    cases (map_eq_ok_iff _ _ _).mp hpr with | intro r hr =>
    have hrbs := decodeBaseRingByte_sound rb r hr.1
    have h1' := h1.2
    rw [<- hr.2] at h1'
    dsimp only at h1'
    cases r with
    | rationals =>
      cases (bind_eq_ok_iff _ _ _).mp h1' with | intro b0 h2 =>
      cases (map_eq_ok_iff _ _ _).mp h2.2 with | intro q h3 =>
      cases q with | mk q1 q2 => cases q2 with | mk qb qr =>
      have hchs := (charge_ok_iff _ b b0).mp h2.1
      have hts := decodePolyTail_sound L encodeFraction (fun _ => decodeFraction L.maxIntegerBits true)
        ratCost (fun f => Ne f.num 0 /\ f.Reduced) (FractionFits L.maxIntegerBits)
        (fun _ f bs1 rem1 hf => have hs := decodeFraction_sound L.maxIntegerBits true f bs1 rem1 hf
          And.intro (And.intro (hs.2.2.1 rfl) hs.1) (And.intro hs.2.1 hs.2.2.2))
        b0 rtail q1.1 q1.2 qb qr h3.1
      have hEq := h3.2; simp only [Prod.mk.injEq] at hEq
      rw [<- hEq.1, <- hEq.2.1, <- hEq.2.2, hrbs]
      refine And.intro (fun t ht => (hts.2.1 t ht).2.1) (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
      { unfold ErasedPoly.checkClassFits
        simp only [Nat.not_lt.mpr hts.1, ite_false, firstLimitFailure_eq_none_iff]
        intro t ht; simp only [Nat.not_lt.mpr (hts.2.1 t ht).1, ite_false]
        exact (checkFracFits_eq_none_iff L t.2).mpr (hts.2.1 t ht).2.2 }
      { unfold ErasedPoly.cost ringHeaderCost; rw [hchs.2] at hts; exact (budgetLe_sub_iff hchs.1).mp hts.2.2.1 }
      { unfold ErasedPoly.cost ringHeaderCost; rw [hts.2.2.2.1, hchs.2, storageSub_sub] }
      { unfold encodeErasedPoly; simp only [List.cons_append]; rw [hts.2.2.2.2] }
    | primeField =>
      cases (bind_eq_ok_iff _ _ _).mp h1' with | intro pm h2 =>
      by_cases hm : 2 <= pm.1
      { have h2' := h2.2; simp only [hm, dite_true] at h2'
        cases (bind_eq_ok_iff _ _ _).mp h2' with | intro b0 h3 =>
        cases (map_eq_ok_iff _ _ _).mp h3.2 with | intro q h4 =>
        cases q with | mk q1 q2 => cases q2 with | mk qb qr =>
        have hpms := readNatBits_sound L.maxIntegerBits pm.1 rtail pm.2 h2.1
        have hchs := (charge_ok_iff _ b b0).mp h3.1
        have hts := decodePolyTail_sound L encodeNat (fun _ => decodeModCoeff L.maxIntegerBits pm.1)
          (fun r => Storage.mk 1 (natBytes r)) (fun r => 0 < r /\ r < pm.1)
          (fun r => r.size <= L.maxIntegerBits)
          (fun _ r bs1 rem1 hf => decodeModCoeff_sound L.maxIntegerBits pm.1 r bs1 rem1 hf)
          b0 pm.2 q1.1 q1.2 qb qr h4.1
        have hEq := h4.2; simp only [Prod.mk.injEq] at hEq
        rw [<- hEq.1, <- hEq.2.1, <- hEq.2.2, hrbs]
        refine And.intro (fun t ht => (hts.2.1 t ht).2.1) (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
        { unfold ErasedPoly.checkClassFits
          simp only [Nat.not_lt.mpr hpms.1, Nat.not_lt.mpr hts.1, ite_false, firstLimitFailure_eq_none_iff]
          intro t ht; simp [Nat.not_lt.mpr (hts.2.1 t ht).1, Nat.not_lt.mpr (hts.2.1 t ht).2.2] }
        { unfold ErasedPoly.cost ringHeaderCost; rw [hchs.2] at hts; exact (budgetLe_sub_iff hchs.1).mp hts.2.2.1 }
        { unfold ErasedPoly.cost ringHeaderCost; rw [hts.2.2.2.1, hchs.2, storageSub_sub] }
        { unfold encodeErasedPoly; rw [hpms.2, hts.2.2.2.2]; simp only [List.cons_append, List.append_assoc] } }
      { have h2' := h2.2; simp [hm] at h2' }
    | numberField =>
      cases (bind_eq_ok_iff _ _ _).mp h1' with | intro pg h2 =>
      cases (bind_eq_ok_iff _ _ _).mp h2.2 with | intro pmp h3 =>
      cases (bind_eq_ok_iff _ _ _).mp h3.2 with | intro pri h4 =>
      cases (bind_eq_ok_iff _ _ _).mp h4.2 with | intro b0 h5 =>
      cases (map_eq_ok_iff _ _ _).mp h5.2 with | intro q h6 =>
      cases q with | mk q1 q2 => cases q2 with | mk qb qr =>
      have hpgs := decodeIdent_sound .inputBytes L.maxInputBytes pg.1 rtail pg.2 h2.1
      have hpmps := decodeAlgMinPoly_sound L b pg.2 pmp.1 pmp.2.1 pmp.2.2 h3.1
      have hpris := readSize_sound .exponent L.maxExponent pri.1 pmp.2.2 pri.2 h4.1
      have hchs := (charge_ok_iff _ pmp.2.1 b0).mp h5.1
      have hts := decodePolyTail_sound L encodeNfCoeff (fun remNodes => decodeNfCoeff L remNodes pmp.1.deg)
        nfCoeffCost (fun c => c.Canonical /\ Ne c.terms [])
        (fun c => forall u, List.Mem u c.terms -> u.1 <= L.maxExponent /\ FractionFits L.maxIntegerBits u.2)
        (fun n c bs1 rem1 hf => decodeNfCoeff_sound L n pmp.1.deg c bs1 rem1 hf)
        b0 pri.2 q1.1 q1.2 qb qr h6.1
      have hEq := h6.2; simp only [Prod.mk.injEq] at hEq
      rw [<- hEq.1, <- hEq.2.1, <- hEq.2.2, hrbs]
      have hhdr : storageAdd (algMinPolyCost pmp.1) (Storage.mk 1 (4 + pg.1.bytes.length + pri.1.size)) =
          ringHeaderCost (ErasedPoly.numberField pg.1 pmp.1 pri.1 q1.1 q1.2.1 q1.2.2) := by
        unfold ringHeaderCost; rw [storageAdd_comm]
      have h12 : BudgetLe (ringHeaderCost (ErasedPoly.numberField pg.1 pmp.1 pri.1 q1.1 q1.2.1 q1.2.2)) b := by
        rw [<- hhdr]; rw [hpmps.2.2.2.1] at hchs; exact (budgetLe_sub_iff hpmps.2.2.1).mp hchs.1
      have hb0 : b0 = storageSub b (ringHeaderCost (ErasedPoly.numberField pg.1 pmp.1 pri.1 q1.1 q1.2.1 q1.2.2)) := by
        rw [hchs.2, hpmps.2.2.2.1, storageSub_sub, hhdr]
      refine And.intro (And.intro hpmps.1 (fun t ht => (hts.2.1 t ht).2.1))
        (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
      { unfold ErasedPoly.checkClassFits
        simp only [Nat.not_lt.mpr hpgs.1, hpmps.2.1, Nat.not_lt.mpr hpris.1, Nat.not_lt.mpr hts.1,
          ite_false, firstLimitFailure_eq_none_iff]
        intro t ht; simp only [Nat.not_lt.mpr (hts.2.1 t ht).1, ite_false, firstLimitFailure_eq_none_iff]
        intro u hu; have hui := (hts.2.1 t ht).2.2 u hu
        simp only [Nat.not_lt.mpr hui.1, ite_false]; exact (checkFracFits_eq_none_iff L u.2).mpr hui.2 }
      { unfold ErasedPoly.cost; rw [hb0] at hts; exact (budgetLe_sub_iff h12).mp hts.2.2.1 }
      { unfold ErasedPoly.cost; rw [hts.2.2.2.1, hb0, storageSub_sub] }
      { unfold encodeErasedPoly; rw [hpgs.2, hpmps.2.2.2.2, hpris.2, hts.2.2.2.2]; simp only [List.cons_append, List.append_assoc] }
    | integers =>
      cases (bind_eq_ok_iff _ _ _).mp h1' with | intro b0 h2 =>
      cases (map_eq_ok_iff _ _ _).mp h2.2 with | intro q h3 =>
      cases q with | mk q1 q2 => cases q2 with | mk qb qr =>
      have hchs := (charge_ok_iff _ b b0).mp h2.1
      have hts := decodePolyTail_sound L encodeInt (fun _ => decodeInt L.maxIntegerBits true)
        (fun z => Storage.mk 1 (intBytes z)) (fun z => Ne z 0)
        (fun z => z.natAbs.size <= L.maxIntegerBits)
        (fun _ z bs1 rem1 hf => have hs := decodeInt_sound L.maxIntegerBits true z bs1 rem1 hf
          And.intro (hs.2.1 rfl) (And.intro hs.1 hs.2.2))
        b0 rtail q1.1 q1.2 qb qr h3.1
      have hEq := h3.2; simp only [Prod.mk.injEq] at hEq
      rw [<- hEq.1, <- hEq.2.1, <- hEq.2.2, hrbs]
      refine And.intro (fun t ht => (hts.2.1 t ht).2.1) (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
      { unfold ErasedPoly.checkClassFits
        simp only [Nat.not_lt.mpr hts.1, ite_false, firstLimitFailure_eq_none_iff]
        intro t ht; simp [Nat.not_lt.mpr (hts.2.1 t ht).1, Nat.not_lt.mpr (hts.2.1 t ht).2.2] }
      { unfold ErasedPoly.cost ringHeaderCost; rw [hchs.2] at hts; exact (budgetLe_sub_iff hchs.1).mp hts.2.2.1 }
      { unfold ErasedPoly.cost ringHeaderCost; rw [hts.2.2.2.1, hchs.2, storageSub_sub] }
      { unfold encodeErasedPoly; simp only [List.cons_append]; rw [hts.2.2.2.2] }
    | residueRing =>
      cases (bind_eq_ok_iff _ _ _).mp h1' with | intro pm h2 =>
      by_cases hm : 2 <= pm.1
      { have h2' := h2.2; simp only [hm, dite_true] at h2'
        cases (bind_eq_ok_iff _ _ _).mp h2' with | intro b0 h3 =>
        cases (map_eq_ok_iff _ _ _).mp h3.2 with | intro q h4 =>
        cases q with | mk q1 q2 => cases q2 with | mk qb qr =>
        have hpms := readNatBits_sound L.maxIntegerBits pm.1 rtail pm.2 h2.1
        have hchs := (charge_ok_iff _ b b0).mp h3.1
        have hts := decodePolyTail_sound L encodeNat (fun _ => decodeModCoeff L.maxIntegerBits pm.1)
          (fun r => Storage.mk 1 (natBytes r)) (fun r => 0 < r /\ r < pm.1)
          (fun r => r.size <= L.maxIntegerBits)
          (fun _ r bs1 rem1 hf => decodeModCoeff_sound L.maxIntegerBits pm.1 r bs1 rem1 hf)
          b0 pm.2 q1.1 q1.2 qb qr h4.1
        have hEq := h4.2; simp only [Prod.mk.injEq] at hEq
        rw [<- hEq.1, <- hEq.2.1, <- hEq.2.2, hrbs]
        refine And.intro (fun t ht => (hts.2.1 t ht).2.1) (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
        { unfold ErasedPoly.checkClassFits
          simp only [Nat.not_lt.mpr hpms.1, Nat.not_lt.mpr hts.1, ite_false, firstLimitFailure_eq_none_iff]
          intro t ht; simp [Nat.not_lt.mpr (hts.2.1 t ht).1, Nat.not_lt.mpr (hts.2.1 t ht).2.2] }
        { unfold ErasedPoly.cost ringHeaderCost; rw [hchs.2] at hts; exact (budgetLe_sub_iff hchs.1).mp hts.2.2.1 }
        { unfold ErasedPoly.cost ringHeaderCost; rw [hts.2.2.2.1, hchs.2, storageSub_sub] }
        { unfold encodeErasedPoly; rw [hpms.2, hts.2.2.2.2]; simp only [List.cons_append, List.append_assoc] } }
      { have h2' := h2.2; simp [hm] at h2' }

private theorem decodeScopeEntries_fitsOrLimit (L : Limits) :
    forall (prev : Option Ident) (es : List (Prod Ident (List UInt8))) (b : Storage) (rest : List Byte),
      es.Pairwise (fun a b => stringLt a.1.name b.1.name) ->
      (forall p, prev = some p -> forall e, List.Mem e es -> stringLt p.name e.1.name) ->
      DecFitsOrLimit
        (decodeScopeEntries L prev es.length b
          ((es.flatMap fun e => encodeIdent e.1 ++ encodeByteSeq e.2) ++ rest))
        ((forall e, List.Mem e es -> e.1.bytes.length <= L.maxInputBytes /\ e.2.length <= L.maxInputBytes) /\
          BudgetLe (scopeEntriesStepCost es) b)
        (es, storageSub b (scopeEntriesStepCost es), rest)
  | _, [], b, rest, _, _ => by
    unfold decodeScopeEntries scopeEntriesStepCost; rw [storageSub_zero]
    exact decFitsOrLimit_congr
      (Iff.intro (fun _ => And.intro (fun _ hm => by cases hm) (And.intro (Nat.zero_le _) (Nat.zero_le _)))
        (fun _ => trivial))
      (decFitsOrLimit_ok ([], b, rest))
  | prev, e :: es, b, rest, hpw, hprev => by
    unfold decodeScopeEntries; simp only [List.length_cons, List.flatMap_cons, List.append_assoc]
    have hab := identAbove_of_prev (fun p hp => hprev p hp e (List.Mem.head _))
    let step := Storage.mk 1 (8 + e.1.bytes.length + e.2.length)
    change DecFitsOrLimit _ _ (e :: es, storageSub b (storageAdd step (scopeEntriesStepCost es)), rest)
    rw [<- storageSub_sub]
    refine decFitsOrLimit_congr ?_
      (decFitsOrLimit_bind (decodeIdent_fitsOrLimit .inputBytes L.maxInputBytes e.1 _) (fun _ =>
        decFitsOrLimit_bind_true (need_pos hab .invalid)
          (decFitsOrLimit_bind (decodeByteSeq_fitsOrLimit .inputBytes L.maxInputBytes e.2 _) (fun _ =>
            decFitsOrLimit_bind (charge_fitsOrLimit step b) (fun _ =>
              decFitsOrLimit_map (fun q => (e :: q.1, q.2))
                (decodeScopeEntries_fitsOrLimit L (some e.1) es (storageSub b step) rest
                  (List.pairwise_cons.mp hpw).2
                  (fun p hp u hu => by injection hp with heq; rw [<- heq]; exact (List.pairwise_cons.mp hpw).1 u hu)))))))
    constructor
    { intro h
      refine And.intro (fun u hu => ?_) ((budgetLe_sub_iff h.2.2.1).mp h.2.2.2.2)
      cases hu with | head => exact And.intro h.1 h.2.1 | tail _ htl => exact h.2.2.2.1 u htl }
    { intro h
      have hstep := budgetLe_trans (budgetLe_add_left step (scopeEntriesStepCost es)) h.2
      have he := h.1 e (List.Mem.head _)
      exact And.intro he.1 (And.intro he.2 (And.intro hstep
        (And.intro (fun u hu => h.1 u (List.Mem.tail _ hu)) ((budgetLe_sub_iff hstep).mpr h.2)))) }

private theorem decodeScopeEntries_sound (L : Limits) :
    forall (prev : Option Ident) (n : Nat) (b : Storage) (bs : List Byte)
      (es : List (Prod Ident (List UInt8))) (b' : Storage) (rest : List Byte),
      decodeScopeEntries L prev n b bs = .ok (es, b', rest) ->
      es.length = n /\
      (forall e, List.Mem e es -> e.1.bytes.length <= L.maxInputBytes /\ e.2.length <= L.maxInputBytes) /\
      BudgetLe (scopeEntriesStepCost es) b /\ b' = storageSub b (scopeEntriesStepCost es) /\
      bs = (es.flatMap fun e => encodeIdent e.1 ++ encodeByteSeq e.2) ++ rest
  | _, 0, b, bs, es, b', rest, h => by
    simp only [decodeScopeEntries, Except.ok.injEq, Prod.mk.injEq] at h
    rw [<- h.1, <- h.2.1, <- h.2.2]
    exact And.intro rfl (And.intro (fun _ hm => by cases hm)
      (And.intro (And.intro (Nat.zero_le _) (Nat.zero_le _)) (And.intro (storageSub_zero b).symm rfl)))
  | prev, n + 1, b, bs, es, b', rest, h => by
    unfold decodeScopeEntries at h
    cases (bind_eq_ok_iff _ _ _).mp h with | intro px h1 =>
    cases (bind_eq_ok_iff _ _ _).mp h1.2 with | intro _ h2 =>
    cases (bind_eq_ok_iff _ _ _).mp h2.2 with | intro pb h3 =>
    cases (bind_eq_ok_iff _ _ _).mp h3.2 with | intro b1 h4 =>
    cases (map_eq_ok_iff _ _ _).mp h4.2 with | intro q h5 =>
    cases q with | mk ql q2 => cases q2 with | mk qb qr =>
    have hpxs := decodeIdent_sound .inputBytes L.maxInputBytes px.1 bs px.2 h1.1
    have hpbs := decodeByteSeq_sound .inputBytes L.maxInputBytes pb.1 px.2 pb.2 h3.1
    have hchs := (charge_ok_iff _ b b1).mp h4.1
    have ih := decodeScopeEntries_sound L (some px.1) n b1 pb.2 ql qb qr h5.1
    have hq := h5.2; simp only [Prod.mk.injEq] at hq
    rw [<- hq.1, <- hq.2.1, <- hq.2.2]
    refine And.intro (by simp [ih.1]) (And.intro (fun u hu => by
      cases hu with | head => exact And.intro hpxs.1 hpbs.1 | tail _ htl => exact ih.2.1 u htl)
      (And.intro ?_ (And.intro ?_ ?_)))
    { unfold scopeEntriesStepCost; rw [hchs.2] at ih; exact (budgetLe_sub_iff hchs.1).mp ih.2.2.1 }
    { unfold scopeEntriesStepCost; rw [ih.2.2.2.1, hchs.2, storageSub_sub] }
    { simp only [List.flatMap_cons, List.append_assoc]; rw [<- ih.2.2.2.2, <- hpbs.2]; exact hpxs.2 }

/-! ## `decodeValue` round-trip, over-limit, and soundness -/

private theorem ite_nat_f {A : Type} {m n : Nat} [Decidable (m = n)] {a b : A} (h : Not (m = n)) : (if m = n then a else b) = b := by simp [h]

private theorem decodeValue_alg (L : Limits) (b : Storage) (fl : AlgFlavor) (tail : List Byte) :
    decodeValue L b (fl.tag :: tail) =
      (decodeAlgMinPoly L b tail).bind fun pmp =>
        (readSize .exponent L.maxExponent pmp.2.2).bind fun pri =>
          (charge (Storage.mk 1 (4 + pri.1.size)) pmp.2.1).map fun b1 =>
            (Part1Value.algebraic fl (AlgNumber.mk pmp.1 pri.1 none), b1, pri.2) := by
  have hr : ReservedSlot.ofTag? fl.tag = none := by cases fl <;> decide
  have ha : AlgFlavor.ofTag? fl.tag = some fl := algFlavor_ofTag?_tag fl
  dsimp only [decodeValue]; rw [hr, ha]
  cases fl <;> repeat rw [ite_nat_f (by decide)]

private theorem decodeValue_struct (L : Limits) (b : Storage) (sk : StructuredKind) (tail : List Byte) :
    decodeValue L b (sk.tag :: tail) =
      (decodeByteSeq .inputBytes L.maxInputBytes tail).bind fun pb =>
        (charge (Storage.mk 1 (8 + pb.1.length)) b).map fun b1 =>
          (Part1Value.structured sk pb.1, b1, pb.2) := by
  have hr : ReservedSlot.ofTag? sk.tag = none := by cases sk <;> decide
  have ha : AlgFlavor.ofTag? sk.tag = none := by cases sk <;> decide
  have hs : StructuredKind.ofTag? sk.tag = some sk := structuredKind_ofTag?_tag sk
  dsimp only [decodeValue]; rw [hr, ha, hs]
  cases sk <;> repeat rw [ite_nat_f (by decide)]

public theorem decodeValue_fitsOrLimit (L : Limits) (b : Storage) (v : Part1Value)
    (hcan : v.Canonical) (rest : List Byte) :
    DecFitsOrLimit (decodeValue L b (encodeBody v ++ rest))
      (v.classFits L = true /\ BudgetLe v.cost b)
      (v, storageSub b v.cost, rest) := by
  cases v with
  | number f =>
    unfold decodeValue encodeBody Part1Value.tag Part1Value.kind ValueKind.descriptor
    simp only [List.cons_append, ReservedSlot.ofTag?, ite_true]
    refine decFitsOrLimit_congr ?_
      (decFitsOrLimit_bind (decodeFraction_fitsOrLimit L.maxIntegerBits false f hcan (fun h => by cases h) rest)
        (fun _ => decFitsOrLimit_map (fun b1 => (Part1Value.number f, b1, rest)) (charge_fitsOrLimit (ratCost f) b)))
    unfold Part1Value.classFits Part1Value.checkClassFits Part1Value.cost
    rw [Option.isNone_iff_eq_none, checkFracFits_eq_none_iff]
  | polynomial p =>
    unfold decodeValue encodeBody Part1Value.tag Part1Value.kind ValueKind.descriptor
    simp only [List.cons_append, ReservedSlot.ofTag?]; repeat first | rw [ite_true] | rw [ite_nat_f (by decide)]
    refine decFitsOrLimit_congr ?_
      (decFitsOrLimit_map (fun q => (Part1Value.polynomial q.1, q.2)) (decodeErasedPoly_fitsOrLimit L b p hcan rest))
    unfold Part1Value.classFits Part1Value.checkClassFits Part1Value.cost
    rw [Option.isNone_iff_eq_none]
  | binary64 x =>
    unfold decodeValue encodeBody Part1Value.tag Part1Value.kind ValueKind.descriptor
    simp only [List.cons_append, ReservedSlot.ofTag?]; repeat first | rw [ite_true] | rw [ite_nat_f (by decide)]
    have hlt : x.bits < 2 ^ 64 := by
      have hf := x.finite; unfold isFiniteBinary64Bits at hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf; exact hf.1
    rw [decodeU64BE_encode x.bits rest hlt]; simp only [Except.bind, x.finite, dite_true]
    simpa [Part1Value.classFits, Part1Value.checkClassFits, Part1Value.cost] using
      decFitsOrLimit_map (fun b1 => (Part1Value.binary64 x, b1, rest)) (charge_fitsOrLimit (Storage.mk 1 8) b)
  | algebraic fl a =>
    cases a with | mk mp ri hint =>
    have hhint : hint = none := hcan.2; subst hhint
    have htag : (Part1Value.algebraic fl (AlgNumber.mk mp ri none)).tag = fl.tag := by cases fl <;> rfl
    dsimp only [encodeBody]; rw [htag, List.cons_append, decodeValue_alg, List.append_assoc]
    dsimp only [Part1Value.cost]; rw [<- storageSub_sub]
    refine decFitsOrLimit_congr ?_
      (decFitsOrLimit_bind (decodeAlgMinPoly_fitsOrLimit L b mp hcan.1 _) (fun _ =>
        decFitsOrLimit_bind (readSize_fitsOrLimit .exponent L.maxExponent ri rest) (fun _ =>
          decFitsOrLimit_map (fun b1 => (Part1Value.algebraic fl (AlgNumber.mk mp ri none), b1, rest))
            (charge_fitsOrLimit (Storage.mk 1 (4 + ri.size)) (storageSub b (algMinPolyCost mp))))))
    dsimp only [Part1Value.classFits, Part1Value.checkClassFits]
    rw [Option.isNone_iff_eq_none]
    constructor
    { intro h
      refine And.intro (by rw [h.1.1]; simp [Nat.not_lt.mpr h.2.1]) ((budgetLe_sub_iff h.1.2).mp h.2.2) }
    { intro h
      have h1c := budgetLe_trans (budgetLe_add_left (algMinPolyCost mp) _) h.2
      cases hmp : checkAlgMinPolyFits L mp with
      | some _ => rw [hmp] at h; cases h.1
      | none =>
        rw [hmp] at h
        by_cases hri : L.maxExponent < ri
        { simp [hri] at h }
        { exact And.intro (And.intro rfl h1c) (And.intro (Nat.not_lt.mp hri) ((budgetLe_sub_iff h1c).mpr h.2)) } }
  | symbol x =>
    unfold decodeValue encodeBody Part1Value.tag Part1Value.kind ValueKind.descriptor
    simp only [List.cons_append, ReservedSlot.ofTag?]; repeat first | rw [ite_true] | rw [ite_nat_f (by decide)]
    refine decFitsOrLimit_congr ?_
      (decFitsOrLimit_bind (decodeIdent_fitsOrLimit .inputBytes L.maxInputBytes x rest) (fun _ =>
        decFitsOrLimit_map (fun b1 => (Part1Value.symbol x, b1, rest))
          (charge_fitsOrLimit (Storage.mk 1 (8 + x.bytes.length)) b)))
    unfold Part1Value.classFits Part1Value.checkClassFits Part1Value.cost
    rw [Option.isNone_iff_eq_none]; by_cases hx : L.maxInputBytes < x.bytes.length <;> simp [hx]; omega
  | constant c =>
    unfold decodeValue encodeBody Part1Value.tag Part1Value.kind ValueKind.descriptor
    simp only [List.cons_append, ReservedSlot.ofTag?]; repeat first | rw [ite_true] | rw [ite_nat_f (by decide)]
    have hc : readEnumByte NamedConstant.ofByte (c.byte :: rest) = .ok (c, rest) := by cases c <;> rfl
    simpa [Part1Value.classFits, Part1Value.checkClassFits, Part1Value.cost] using
      decFitsOrLimit_congr (Iff.of_eq (and_true _)) (decFitsOrLimit_bind (charge_fitsOrLimit (Storage.mk 1 4) b) (fun _ => by
        rw [hc]; exact decFitsOrLimit_ok _))
  | truth t =>
    unfold decodeValue encodeBody Part1Value.tag Part1Value.kind ValueKind.descriptor
    simp only [List.cons_append, ReservedSlot.ofTag?]; repeat first | rw [ite_true] | rw [ite_nat_f (by decide)]
    have ht : readEnumByte decodeTruthByte (encodeTruth t :: rest) = .ok (t, rest) := by cases t <;> rfl
    simpa [Part1Value.classFits, Part1Value.checkClassFits, Part1Value.cost] using
      decFitsOrLimit_congr (Iff.of_eq (and_true _)) (decFitsOrLimit_bind (charge_fitsOrLimit (Storage.mk 1 4) b) (fun _ => by
        rw [ht]; exact decFitsOrLimit_ok _))
  | evidence e =>
    unfold decodeValue encodeBody Part1Value.tag Part1Value.kind ValueKind.descriptor
    simp only [List.cons_append, ReservedSlot.ofTag?]; repeat first | rw [ite_true] | rw [ite_nat_f (by decide)]
    have he : readEnumByte decodeEvidenceByte (encodeEvidence e :: rest) = .ok (e, rest) := by cases e <;> rfl
    simpa [Part1Value.classFits, Part1Value.checkClassFits, Part1Value.cost] using
      decFitsOrLimit_congr (Iff.of_eq (and_true _)) (decFitsOrLimit_bind (charge_fitsOrLimit (Storage.mk 1 4) b) (fun _ => by
        rw [he]; exact decFitsOrLimit_ok _))
  | query t e bs =>
    unfold decodeValue encodeBody Part1Value.tag Part1Value.kind ValueKind.descriptor
    simp only [List.cons_append, ReservedSlot.ofTag?]; repeat first | rw [ite_true] | rw [ite_nat_f (by decide)]
    have ht : readEnumByte decodeTruthByte (encodeTruth t :: encodeEvidence e :: (encodeByteSeq bs ++ rest)) =
        .ok (t, encodeEvidence e :: (encodeByteSeq bs ++ rest)) := by cases t <;> rfl
    have he : readEnumByte decodeEvidenceByte (encodeEvidence e :: (encodeByteSeq bs ++ rest)) =
        .ok (e, encodeByteSeq bs ++ rest) := by cases e <;> rfl
    rw [ht]; dsimp only [Except.bind]; rw [he]; dsimp only [Except.bind]
    refine decFitsOrLimit_congr ?_
      (decFitsOrLimit_bind (decodeByteSeq_fitsOrLimit .inputBytes L.maxInputBytes bs rest) (fun _ =>
        decFitsOrLimit_map (fun b1 => (Part1Value.query t e bs, b1, rest))
          (charge_fitsOrLimit (Storage.mk 1 (8 + bs.length)) b)))
    unfold Part1Value.classFits Part1Value.checkClassFits Part1Value.cost
    rw [Option.isNone_iff_eq_none]; by_cases hx : L.maxInputBytes < bs.length <;> simp [hx]; omega
  | relation c bs =>
    unfold decodeValue encodeBody Part1Value.tag Part1Value.kind ValueKind.descriptor
    simp only [List.cons_append, ReservedSlot.ofTag?]; repeat first | rw [ite_true] | rw [ite_nat_f (by decide)]
    have hc : readEnumByte decodeCompletenessByte (encodeCompleteness c :: (encodeByteSeq bs ++ rest)) =
        .ok (c, encodeByteSeq bs ++ rest) := by cases c <;> rfl
    rw [hc]; simp only [Except.bind]
    refine decFitsOrLimit_congr ?_
      (decFitsOrLimit_bind (decodeByteSeq_fitsOrLimit .inputBytes L.maxInputBytes bs rest) (fun _ =>
        decFitsOrLimit_map (fun b1 => (Part1Value.relation c bs, b1, rest))
          (charge_fitsOrLimit (Storage.mk 1 (8 + bs.length)) b)))
    unfold Part1Value.classFits Part1Value.checkClassFits Part1Value.cost
    rw [Option.isNone_iff_eq_none]; by_cases hx : L.maxInputBytes < bs.length <;> simp [hx]; omega
  | precision bits hpos mode gb =>
    unfold decodeValue encodeBody Part1Value.tag Part1Value.kind ValueKind.descriptor
    simp only [List.cons_append, ReservedSlot.ofTag?, List.append_assoc, List.nil_append]
    repeat first | rw [ite_true] | rw [ite_nat_f (by decide)]
    have hm : readEnumByte RoundingMode.ofByte (mode.byte :: (encodeNat gb ++ rest)) =
        .ok (mode, encodeNat gb ++ rest) := by cases mode <;> rfl
    refine decFitsOrLimit_congr ?_
      (decFitsOrLimit_bind (readSize_fitsOrLimit .exponent L.maxExponent bits _) (fun _ => by
        simp only [hpos, dite_true, hm, Except.bind]
        exact decFitsOrLimit_bind (readSize_fitsOrLimit .exponent L.maxExponent gb rest) (fun _ =>
          decFitsOrLimit_map (fun b1 => (Part1Value.precision bits hpos mode gb, b1, rest))
            (charge_fitsOrLimit (Storage.mk 1 (8 + bits.size + gb.size)) b))))
    dsimp only [Part1Value.classFits, Part1Value.checkClassFits, Part1Value.cost]
    rw [Option.isNone_iff_eq_none]
    by_cases h1b : L.maxExponent < bits
    { simp [h1b] }
    { by_cases h2b : L.maxExponent < gb
      { simp [h1b, h2b] }
      { simp [h1b, h2b, Nat.not_lt.mp h1b, Nat.not_lt.mp h2b] } }
  | realBall lo hi hle g bits wb hpos hwb =>
    unfold decodeValue encodeBody Part1Value.tag Part1Value.kind ValueKind.descriptor
    simp only [List.cons_append, ReservedSlot.ofTag?, List.append_assoc, List.nil_append]
    repeat first | rw [ite_true] | rw [ite_nat_f (by decide)]
    have hg : readEnumByte decodeGuaranteeByte (encodeGuarantee g :: (encodeNat bits ++ (encodeNat wb ++ rest))) =
        .ok (g, encodeNat bits ++ (encodeNat wb ++ rest)) := by cases g <;> rfl
    refine decFitsOrLimit_congr ?_
      (decFitsOrLimit_bind (decodeFraction_fitsOrLimit L.maxIntegerBits false lo hcan.1 (fun h => by cases h) _) (fun _ =>
        decFitsOrLimit_bind (decodeFraction_fitsOrLimit L.maxIntegerBits false hi hcan.2 (fun h => by cases h) _) (fun _ => by
          simp only [hle, dite_true, hg, Except.bind]
          exact decFitsOrLimit_bind (readSize_fitsOrLimit .exponent L.maxExponent bits _) (fun _ => by
            simp only [hpos, dite_true]
            exact decFitsOrLimit_bind (readSize_fitsOrLimit .exponent L.maxExponent wb rest) (fun _ => by
              simp only [hwb, dite_true]
              exact decFitsOrLimit_map (fun b1 => (Part1Value.realBall lo hi hle g bits wb hpos hwb, b1, rest))
                (charge_fitsOrLimit _ b))))))
    dsimp only [Part1Value.classFits, Part1Value.checkClassFits, Part1Value.cost]
    rw [Option.isNone_iff_eq_none, <- checkFracFits_eq_none_iff L lo, <- checkFracFits_eq_none_iff L hi]
    cases checkFracFits L lo with
    | some _ => simp
    | none =>
      cases checkFracFits L hi with
      | some _ => simp
      | none =>
        by_cases h1b : L.maxExponent < bits
        { simp [h1b] }
        { by_cases h2b : L.maxExponent < wb
          { simp [h1b, h2b] }
          { simp [h1b, h2b, Nat.not_lt.mp h1b, Nat.not_lt.mp h2b] } }
  | complexBall rlo rhi ilo ihi hre him g bits wb hpos hwb =>
    unfold decodeValue encodeBody Part1Value.tag Part1Value.kind ValueKind.descriptor
    simp only [List.cons_append, ReservedSlot.ofTag?, List.append_assoc, List.nil_append]
    repeat first | rw [ite_true] | rw [ite_nat_f (by decide)]
    have hg : readEnumByte decodeGuaranteeByte (encodeGuarantee g :: (encodeNat bits ++ (encodeNat wb ++ rest))) =
        .ok (g, encodeNat bits ++ (encodeNat wb ++ rest)) := by cases g <;> rfl
    refine decFitsOrLimit_congr ?_
      (decFitsOrLimit_bind (decodeFraction_fitsOrLimit L.maxIntegerBits false rlo hcan.1 (fun h => by cases h) _) (fun _ =>
        decFitsOrLimit_bind (decodeFraction_fitsOrLimit L.maxIntegerBits false rhi hcan.2.1 (fun h => by cases h) _) (fun _ => by
          simp only [hre, dite_true]
          exact decFitsOrLimit_bind (decodeFraction_fitsOrLimit L.maxIntegerBits false ilo hcan.2.2.1 (fun h => by cases h) _) (fun _ =>
            decFitsOrLimit_bind (decodeFraction_fitsOrLimit L.maxIntegerBits false ihi hcan.2.2.2 (fun h => by cases h) _) (fun _ => by
              simp only [him, dite_true, hg, Except.bind]
              exact decFitsOrLimit_bind (readSize_fitsOrLimit .exponent L.maxExponent bits _) (fun _ => by
                simp only [hpos, dite_true]
                exact decFitsOrLimit_bind (readSize_fitsOrLimit .exponent L.maxExponent wb rest) (fun _ => by
                  simp only [hwb, dite_true]
                  exact decFitsOrLimit_map (fun b1 => (Part1Value.complexBall rlo rhi ilo ihi hre him g bits wb hpos hwb, b1, rest))
                    (charge_fitsOrLimit _ b))))))))
    dsimp only [Part1Value.classFits, Part1Value.checkClassFits, Part1Value.cost]
    rw [Option.isNone_iff_eq_none, <- checkFracFits_eq_none_iff L rlo, <- checkFracFits_eq_none_iff L rhi,
      <- checkFracFits_eq_none_iff L ilo, <- checkFracFits_eq_none_iff L ihi]
    cases checkFracFits L rlo with
    | some _ => simp
    | none =>
      cases checkFracFits L rhi with
      | some _ => simp
      | none =>
        cases checkFracFits L ilo with
        | some _ => simp
        | none =>
          cases checkFracFits L ihi with
          | some _ => simp
          | none =>
            by_cases h1b : L.maxExponent < bits
            { simp [h1b] }
            { by_cases h2b : L.maxExponent < wb
              { simp [h1b, h2b] }
              { simp [h1b, h2b, Nat.not_lt.mp h1b, Nat.not_lt.mp h2b] } }
  | roundedReal val mode bits hpos =>
    unfold decodeValue encodeBody Part1Value.tag Part1Value.kind ValueKind.descriptor
    simp only [List.cons_append, ReservedSlot.ofTag?, List.append_assoc, List.nil_append]
    repeat first | rw [ite_true] | rw [ite_nat_f (by decide)]
    have hm : readEnumByte RoundingMode.ofByte (mode.byte :: (encodeNat bits ++ rest)) =
        .ok (mode, encodeNat bits ++ rest) := by cases mode <;> rfl
    refine decFitsOrLimit_congr ?_
      (decFitsOrLimit_bind (decodeFraction_fitsOrLimit L.maxIntegerBits false val hcan (fun h => by cases h) _) (fun _ => by
        simp only [hm, Except.bind]
        exact decFitsOrLimit_bind (readSize_fitsOrLimit .exponent L.maxExponent bits rest) (fun _ => by
          simp only [hpos, dite_true]
          exact decFitsOrLimit_map (fun b1 => (Part1Value.roundedReal val mode bits hpos, b1, rest))
            (charge_fitsOrLimit _ b))))
    dsimp only [Part1Value.classFits, Part1Value.checkClassFits, Part1Value.cost]
    rw [Option.isNone_iff_eq_none, <- checkFracFits_eq_none_iff L val]
    cases checkFracFits L val with
    | some _ => simp
    | none =>
      by_cases h1b : L.maxExponent < bits
      { simp [h1b] }
      { simp [h1b, Nat.not_lt.mp h1b] }
  | assumptionScope es hpw =>
    unfold decodeValue encodeBody encodeScopeEntries Part1Value.tag Part1Value.kind ValueKind.descriptor
    simp only [List.cons_append, ReservedSlot.ofTag?, List.append_assoc]
    repeat first | rw [ite_true] | rw [ite_nat_f (by decide)]
    let c0 := Storage.mk 1 8
    have hcost : storageAdd c0 (scopeEntriesStepCost es) = scopeCost es := scopeEntriesStepCost_eq es
    dsimp only [Part1Value.cost]; rw [<- hcost, <- storageSub_sub]
    refine decFitsOrLimit_congr ?_
      (decFitsOrLimit_bind (charge_fitsOrLimit c0 b) (fun _ =>
        decFitsOrLimit_bind (readSize_fitsOrLimit .nodes (storageSub b c0).nodes es.length _) (fun _ =>
          decFitsOrLimit_bind (decodeScopeEntries_fitsOrLimit L none es (storageSub b c0) rest hpw (fun _ h => by cases h))
            (fun _ => by
              split
              { exact decFitsOrLimit_ok _ }
              { exact absurd hpw (by assumption) }))))
    dsimp only [Part1Value.classFits, Part1Value.checkClassFits]
    rw [Option.isNone_iff_eq_none, firstLimitFailure_eq_none_iff]
    have hsc := scopeCost_bounds es
    constructor
    { intro h
      refine And.intro (fun e he => by have hei := h.2.2.1.1 e he; simp [Nat.not_lt.mpr hei.1, Nat.not_lt.mpr hei.2]) ?_
      exact (budgetLe_sub_iff h.1).mp h.2.2.1.2 }
    { intro h
      have hbud : BudgetLe (storageAdd c0 (scopeEntriesStepCost es)) b := h.2
      have hc0 := budgetLe_trans (budgetLe_add_left c0 _) hbud
      have hlen : es.length <= (storageSub b c0).nodes := by
        have hn1 : (scopeCost es).nodes <= b.nodes := by rw [<- hcost]; exact h.2.1
        have hn2 := hsc.2.2; dsimp only [storageSub, c0]; omega
      refine And.intro hc0 (And.intro hlen (And.intro (And.intro (fun e he => ?_) ((budgetLe_sub_iff hc0).mpr hbud)) trivial))
      have hei := h.1 e he
      by_cases h1e : L.maxInputBytes < e.1.bytes.length
      { simp [h1e] at hei }
      { by_cases h2e : L.maxInputBytes < e.2.length
        { simp [h1e, h2e] at hei }
        { exact And.intro (Nat.not_lt.mp h1e) (Nat.not_lt.mp h2e) } } }
  | structured sk bs =>
    have htag : (Part1Value.structured sk bs).tag = sk.tag := by cases sk <;> rfl
    dsimp only [encodeBody]; rw [htag, List.cons_append, decodeValue_struct]
    refine decFitsOrLimit_congr ?_
      (decFitsOrLimit_bind (decodeByteSeq_fitsOrLimit .inputBytes L.maxInputBytes bs rest) (fun _ =>
        decFitsOrLimit_map (fun b1 => (Part1Value.structured sk bs, b1, rest))
          (charge_fitsOrLimit (Storage.mk 1 (8 + bs.length)) b)))
    unfold Part1Value.classFits Part1Value.checkClassFits Part1Value.cost
    rw [Option.isNone_iff_eq_none]; by_cases hx : L.maxInputBytes < bs.length <;> simp [hx]; omega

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

public theorem decodeValue_sound (L : Limits) (b : Storage) (bs : List Byte)
    (v : Part1Value) (b' : Storage) (rest : List Byte)
    (h : decodeValue L b bs = .ok (v, b', rest)) :
    v.Canonical /\ v.classFits L = true /\ BudgetLe v.cost b /\
      b' = storageSub b v.cost /\ bs = encodeBody v ++ rest := by
  cases bs with
  | nil => cases h
  | cons tag tail =>
    dsimp only [decodeValue] at h
    cases hres : ReservedSlot.ofTag? tag with
    | some _ => rw [hres] at h; cases h
    | none =>
      rw [hres] at h
      by_cases h17 : tag = 0x17
      { simp only [h17, ite_true] at h
        cases (bind_eq_ok_iff _ _ _).mp h with | intro pf h1 =>
        cases (map_eq_ok_iff _ _ _).mp h1.2 with | intro b1 h2 =>
        have hpfs := decodeFraction_sound L.maxIntegerBits false pf.1 tail pf.2 h1.1
        have hchs := (charge_ok_iff _ b b1).mp h2.1
        have hEq := h2.2; simp only [Prod.mk.injEq] at hEq
        rw [<- hEq.1, <- hEq.2.1, <- hEq.2.2, h17]
        refine And.intro hpfs.1 (And.intro ?_ (And.intro hchs.1 (And.intro hchs.2 ?_)))
        { unfold Part1Value.classFits Part1Value.checkClassFits; rw [Option.isNone_iff_eq_none, checkFracFits_eq_none_iff]; exact hpfs.2.1 }
        { unfold encodeBody Part1Value.tag Part1Value.kind ValueKind.descriptor; simp only [List.cons_append]; rw [hpfs.2.2.2] } }
      simp only [h17, ite_false] at h; by_cases h4E : tag = 0x4E
      { simp only [h4E, ite_true] at h
        cases (map_eq_ok_iff _ _ _).mp h with | intro q h1 =>
        cases q with | mk qp q2 => cases q2 with | mk qb qr =>
        have hqs := decodeErasedPoly_sound L b tail qp qb qr h1.1
        have hEq := h1.2; simp only [Prod.mk.injEq] at hEq
        rw [<- hEq.1, <- hEq.2.1, <- hEq.2.2, h4E]
        refine And.intro hqs.1 (And.intro ?_ (And.intro hqs.2.2.1 (And.intro hqs.2.2.2.1 ?_)))
        { unfold Part1Value.classFits Part1Value.checkClassFits; rw [Option.isNone_iff_eq_none]; exact hqs.2.1 }
        { unfold encodeBody Part1Value.tag Part1Value.kind ValueKind.descriptor; simp only [List.cons_append]; rw [hqs.2.2.2.2] } }
      simp only [h4E, ite_false] at h; by_cases h4C : tag = 0x4C
      { simp only [h4C, ite_true] at h
        cases (bind_eq_ok_iff _ _ _).mp h with | intro pu h1 =>
        by_cases hf : isFiniteBinary64Bits pu.1 = true
        { have h1' := h1.2; simp only [hf, dite_true] at h1'
          cases (map_eq_ok_iff _ _ _).mp h1' with | intro b1 h2 =>
          have hpus := decodeU64BE_sound pu.1 tail pu.2 h1.1
          have hchs := (charge_ok_iff _ b b1).mp h2.1
          have hEq := h2.2; simp only [Prod.mk.injEq] at hEq
          rw [<- hEq.1, <- hEq.2.1, <- hEq.2.2, h4C]
          refine And.intro trivial (And.intro rfl (And.intro hchs.1 (And.intro hchs.2 ?_)))
          unfold encodeBody Part1Value.tag Part1Value.kind ValueKind.descriptor; simp only [List.cons_append]; rw [hpus.2] }
        { have h1' := h1.2; simp [hf] at h1' } }
      simp only [h4C, ite_false] at h; by_cases h1B : tag = 0x1B
      { simp only [h1B, ite_true] at h
        cases (bind_eq_ok_iff _ _ _).mp h with | intro px h1 =>
        cases (map_eq_ok_iff _ _ _).mp h1.2 with | intro b1 h2 =>
        have hpxs := decodeIdent_sound .inputBytes L.maxInputBytes px.1 tail px.2 h1.1
        have hchs := (charge_ok_iff _ b b1).mp h2.1
        have hEq := h2.2; simp only [Prod.mk.injEq] at hEq
        rw [<- hEq.1, <- hEq.2.1, <- hEq.2.2, h1B]
        refine And.intro trivial (And.intro ?_ (And.intro hchs.1 (And.intro hchs.2 ?_)))
        { unfold Part1Value.classFits Part1Value.checkClassFits; simp [Nat.not_lt.mpr hpxs.1] }
        { unfold encodeBody Part1Value.tag Part1Value.kind ValueKind.descriptor; simp only [List.cons_append]; rw [hpxs.2] } }
      simp only [h1B, ite_false] at h; by_cases h18 : tag = 0x18
      { simp only [h18, ite_true] at h
        cases (bind_eq_ok_iff _ _ _).mp h with | intro b1 h1 =>
        cases (map_eq_ok_iff _ _ _).mp h1.2 with | intro pc h2 =>
        have hchs := (charge_ok_iff _ b b1).mp h1.1
        cases readEnumByte_eq_ok NamedConstant.ofByte tail pc.1 pc.2 h2.1 with | intro cb hcb =>
        have hEq := h2.2; simp only [Prod.mk.injEq] at hEq
        rw [<- hEq.1, <- hEq.2.1, <- hEq.2.2, h18, hcb.1, namedConstant_ofByte_sound cb pc.1 hcb.2]
        exact And.intro trivial (And.intro rfl (And.intro hchs.1 (And.intro hchs.2 rfl))) }
      simp only [h18, ite_false] at h; by_cases h23 : tag = 0x23
      { simp only [h23, ite_true] at h
        cases (bind_eq_ok_iff _ _ _).mp h with | intro b1 h1 =>
        cases (map_eq_ok_iff _ _ _).mp h1.2 with | intro pt h2 =>
        have hchs := (charge_ok_iff _ b b1).mp h1.1
        cases readEnumByte_eq_ok decodeTruthByte tail pt.1 pt.2 h2.1 with | intro tb htb =>
        have hEq := h2.2; simp only [Prod.mk.injEq] at hEq
        rw [<- hEq.1, <- hEq.2.1, <- hEq.2.2, h23, htb.1, decodeTruthByte_sound tb pt.1 htb.2]
        exact And.intro trivial (And.intro rfl (And.intro hchs.1 (And.intro hchs.2 rfl))) }
      simp only [h23, ite_false] at h; by_cases h24 : tag = 0x24
      { simp only [h24, ite_true] at h
        cases (bind_eq_ok_iff _ _ _).mp h with | intro b1 h1 =>
        cases (map_eq_ok_iff _ _ _).mp h1.2 with | intro pe h2 =>
        have hchs := (charge_ok_iff _ b b1).mp h1.1
        cases readEnumByte_eq_ok decodeEvidenceByte tail pe.1 pe.2 h2.1 with | intro eb heb =>
        have hEq := h2.2; simp only [Prod.mk.injEq] at hEq
        rw [<- hEq.1, <- hEq.2.1, <- hEq.2.2, h24, heb.1, decodeEvidenceByte_sound eb pe.1 heb.2]
        exact And.intro trivial (And.intro rfl (And.intro hchs.1 (And.intro hchs.2 rfl))) }
      simp only [h24, ite_false] at h; by_cases h0A : tag = 0x0A
      { simp only [h0A, ite_true] at h
        cases (bind_eq_ok_iff _ _ _).mp h with | intro pt h1 =>
        cases (bind_eq_ok_iff _ _ _).mp h1.2 with | intro pe h2 =>
        cases (bind_eq_ok_iff _ _ _).mp h2.2 with | intro pb h3 =>
        cases (map_eq_ok_iff _ _ _).mp h3.2 with | intro b1 h4 =>
        cases readEnumByte_eq_ok decodeTruthByte tail pt.1 pt.2 h1.1 with | intro tb htb =>
        cases readEnumByte_eq_ok decodeEvidenceByte pt.2 pe.1 pe.2 h2.1 with | intro eb heb =>
        have hpbs := decodeByteSeq_sound .inputBytes L.maxInputBytes pb.1 pe.2 pb.2 h3.1
        have hchs := (charge_ok_iff _ b b1).mp h4.1
        have hEq := h4.2; simp only [Prod.mk.injEq] at hEq
        rw [<- hEq.1, <- hEq.2.1, <- hEq.2.2, h0A, htb.1, decodeTruthByte_sound tb pt.1 htb.2,
          heb.1, decodeEvidenceByte_sound eb pe.1 heb.2, hpbs.2]
        refine And.intro trivial (And.intro ?_ (And.intro hchs.1 (And.intro hchs.2 rfl)))
        unfold Part1Value.classFits Part1Value.checkClassFits; simp [Nat.not_lt.mpr hpbs.1] }
      simp only [h0A, ite_false] at h; by_cases h14 : tag = 0x14
      { simp only [h14, ite_true] at h
        cases (bind_eq_ok_iff _ _ _).mp h with | intro pc h1 =>
        cases (bind_eq_ok_iff _ _ _).mp h1.2 with | intro pb h2 =>
        cases (map_eq_ok_iff _ _ _).mp h2.2 with | intro b1 h3 =>
        cases readEnumByte_eq_ok decodeCompletenessByte tail pc.1 pc.2 h1.1 with | intro cb hcb =>
        have hpbs := decodeByteSeq_sound .inputBytes L.maxInputBytes pb.1 pc.2 pb.2 h2.1
        have hchs := (charge_ok_iff _ b b1).mp h3.1
        have hEq := h3.2; simp only [Prod.mk.injEq] at hEq
        rw [<- hEq.1, <- hEq.2.1, <- hEq.2.2, h14, hcb.1, decodeCompletenessByte_sound cb pc.1 hcb.2, hpbs.2]
        refine And.intro trivial (And.intro ?_ (And.intro hchs.1 (And.intro hchs.2 rfl)))
        unfold Part1Value.classFits Part1Value.checkClassFits; simp [Nat.not_lt.mpr hpbs.1] }
      simp only [h14, ite_false] at h
      by_cases h40 : tag = 0x40
      { simp only [h40, ite_true] at h
        cases (bind_eq_ok_iff _ _ _).mp h with | intro pbits h1 =>
        by_cases hpos : 1 <= pbits.1
        { have h1' := h1.2; simp only [hpos, dite_true] at h1'
          cases (bind_eq_ok_iff _ _ _).mp h1' with | intro pm h2 =>
          cases (bind_eq_ok_iff _ _ _).mp h2.2 with | intro pgb h3 =>
          cases (map_eq_ok_iff _ _ _).mp h3.2 with | intro b1 h4 =>
          have h1s := readSize_sound .exponent L.maxExponent pbits.1 tail pbits.2 h1.1
          cases readEnumByte_eq_ok RoundingMode.ofByte pbits.2 pm.1 pm.2 h2.1 with | intro mb hmb =>
          have h2s := readSize_sound .exponent L.maxExponent pgb.1 pm.2 pgb.2 h3.1
          have hchs := (charge_ok_iff _ b b1).mp h4.1
          have hEq := h4.2; simp only [Prod.mk.injEq] at hEq
          rw [<- hEq.1, <- hEq.2.1, <- hEq.2.2, h40]
          refine And.intro trivial (And.intro ?_ (And.intro hchs.1 (And.intro hchs.2 ?_)))
          { unfold Part1Value.classFits Part1Value.checkClassFits
            simp [Nat.not_lt.mpr h1s.1, Nat.not_lt.mpr h2s.1] }
          { unfold encodeBody Part1Value.tag Part1Value.kind ValueKind.descriptor
            simp only [List.cons_append, List.append_assoc, List.nil_append]
            rw [<- h2s.2, <- roundingMode_ofByte_sound mb pm.1 hmb.2, <- hmb.1, <- h1s.2] } }
        { have h1' := h1.2; simp [hpos] at h1' } }
      simp only [h40, ite_false] at h
      by_cases h41 : tag = 0x41
      { simp only [h41, ite_true] at h
        cases (bind_eq_ok_iff _ _ _).mp h with | intro plo h1 =>
        cases (bind_eq_ok_iff _ _ _).mp h1.2 with | intro phi h2 =>
        by_cases hle : plo.1.toRat <= phi.1.toRat
        { have h2' := h2.2; simp only [hle, dite_true] at h2'
          cases (bind_eq_ok_iff _ _ _).mp h2' with | intro pg h3 =>
          cases (bind_eq_ok_iff _ _ _).mp h3.2 with | intro pbits h4 =>
          by_cases hpos : 1 <= pbits.1
          { have h4' := h4.2; simp only [hpos, dite_true] at h4'
            cases (bind_eq_ok_iff _ _ _).mp h4' with | intro pwb h5 =>
            by_cases hwb : pbits.1 <= pwb.1
            { have h5' := h5.2; simp only [hwb, dite_true] at h5'
              cases (map_eq_ok_iff _ _ _).mp h5' with | intro b1 h6 =>
              have hlos := decodeFraction_sound L.maxIntegerBits false plo.1 tail plo.2 h1.1
              have hhis := decodeFraction_sound L.maxIntegerBits false phi.1 plo.2 phi.2 h2.1
              cases readEnumByte_eq_ok decodeGuaranteeByte phi.2 pg.1 pg.2 h3.1 with | intro gb hgb =>
              have h1s := readSize_sound .exponent L.maxExponent pbits.1 pg.2 pbits.2 h4.1
              have h2s := readSize_sound .exponent L.maxExponent pwb.1 pbits.2 pwb.2 h5.1
              have hchs := (charge_ok_iff _ b b1).mp h6.1
              have hEq := h6.2; simp only [Prod.mk.injEq] at hEq
              rw [<- hEq.1, <- hEq.2.1, <- hEq.2.2, h41]
              refine And.intro (And.intro hlos.1 hhis.1) (And.intro ?_ (And.intro hchs.1 (And.intro hchs.2 ?_)))
              { dsimp only [Part1Value.classFits, Part1Value.checkClassFits]
                rw [(checkFracFits_eq_none_iff L plo.1).mpr hlos.2.1, (checkFracFits_eq_none_iff L phi.1).mpr hhis.2.1]
                simp [Nat.not_lt.mpr h1s.1, Nat.not_lt.mpr h2s.1] }
              { unfold encodeBody Part1Value.tag Part1Value.kind ValueKind.descriptor
                simp only [List.cons_append, List.append_assoc, List.nil_append]
                rw [<- h2s.2, <- h1s.2, <- decodeGuaranteeByte_sound gb pg.1 hgb.2, <- hgb.1, <- hhis.2.2.2, <- hlos.2.2.2] } }
            { have h5' := h5.2; simp [hwb] at h5' } }
          { have h4' := h4.2; simp [hpos] at h4' } }
        { have h2' := h2.2; simp [hle] at h2' } }
      simp only [h41, ite_false] at h
      by_cases h42 : tag = 0x42
      { simp only [h42, ite_true] at h
        cases (bind_eq_ok_iff _ _ _).mp h with | intro prlo h1 =>
        cases (bind_eq_ok_iff _ _ _).mp h1.2 with | intro prhi h2 =>
        by_cases hre : prlo.1.toRat <= prhi.1.toRat
        { have h2' := h2.2; simp only [hre, dite_true] at h2'
          cases (bind_eq_ok_iff _ _ _).mp h2' with | intro pilo h3 =>
          cases (bind_eq_ok_iff _ _ _).mp h3.2 with | intro pihi h4 =>
          by_cases him : pilo.1.toRat <= pihi.1.toRat
          { have h4' := h4.2; simp only [him, dite_true] at h4'
            cases (bind_eq_ok_iff _ _ _).mp h4' with | intro pg h5 =>
            cases (bind_eq_ok_iff _ _ _).mp h5.2 with | intro pbits h6 =>
            by_cases hpos : 1 <= pbits.1
            { have h6' := h6.2; simp only [hpos, dite_true] at h6'
              cases (bind_eq_ok_iff _ _ _).mp h6' with | intro pwb h7 =>
              by_cases hwb : pbits.1 <= pwb.1
              { have h7' := h7.2; simp only [hwb, dite_true] at h7'
                cases (map_eq_ok_iff _ _ _).mp h7' with | intro b1 h8 =>
                have h1f := decodeFraction_sound L.maxIntegerBits false prlo.1 tail prlo.2 h1.1
                have h2f := decodeFraction_sound L.maxIntegerBits false prhi.1 prlo.2 prhi.2 h2.1
                have h3f := decodeFraction_sound L.maxIntegerBits false pilo.1 prhi.2 pilo.2 h3.1
                have h4f := decodeFraction_sound L.maxIntegerBits false pihi.1 pilo.2 pihi.2 h4.1
                cases readEnumByte_eq_ok decodeGuaranteeByte pihi.2 pg.1 pg.2 h5.1 with | intro gb hgb =>
                have h1s := readSize_sound .exponent L.maxExponent pbits.1 pg.2 pbits.2 h6.1
                have h2s := readSize_sound .exponent L.maxExponent pwb.1 pbits.2 pwb.2 h7.1
                have hchs := (charge_ok_iff _ b b1).mp h8.1
                have hEq := h8.2; simp only [Prod.mk.injEq] at hEq
                rw [<- hEq.1, <- hEq.2.1, <- hEq.2.2, h42]
                refine And.intro (And.intro h1f.1 (And.intro h2f.1 (And.intro h3f.1 h4f.1)))
                  (And.intro ?_ (And.intro hchs.1 (And.intro hchs.2 ?_)))
                { dsimp only [Part1Value.classFits, Part1Value.checkClassFits]
                  rw [(checkFracFits_eq_none_iff L prlo.1).mpr h1f.2.1, (checkFracFits_eq_none_iff L prhi.1).mpr h2f.2.1,
                    (checkFracFits_eq_none_iff L pilo.1).mpr h3f.2.1, (checkFracFits_eq_none_iff L pihi.1).mpr h4f.2.1]
                  simp [Nat.not_lt.mpr h1s.1, Nat.not_lt.mpr h2s.1] }
                { unfold encodeBody Part1Value.tag Part1Value.kind ValueKind.descriptor
                  simp only [List.cons_append, List.append_assoc, List.nil_append]
                  rw [<- h2s.2, <- h1s.2, <- decodeGuaranteeByte_sound gb pg.1 hgb.2, <- hgb.1,
                    <- h4f.2.2.2, <- h3f.2.2.2, <- h2f.2.2.2, <- h1f.2.2.2] } }
              { have h7' := h7.2; simp [hwb] at h7' } }
            { have h6' := h6.2; simp [hpos] at h6' } }
          { have h4' := h4.2; simp [him] at h4' } }
        { have h2' := h2.2; simp [hre] at h2' } }
      simp only [h42, ite_false] at h
      by_cases h43 : tag = 0x43
      { simp only [h43, ite_true] at h
        cases (bind_eq_ok_iff _ _ _).mp h with | intro pval h1 =>
        cases (bind_eq_ok_iff _ _ _).mp h1.2 with | intro pm h2 =>
        cases (bind_eq_ok_iff _ _ _).mp h2.2 with | intro pbits h3 =>
        by_cases hpos : 1 <= pbits.1
        { have h3' := h3.2; simp only [hpos, dite_true] at h3'
          cases (map_eq_ok_iff _ _ _).mp h3' with | intro b1 h4 =>
          have hvs := decodeFraction_sound L.maxIntegerBits false pval.1 tail pval.2 h1.1
          cases readEnumByte_eq_ok RoundingMode.ofByte pval.2 pm.1 pm.2 h2.1 with | intro mb hmb =>
          have h1s := readSize_sound .exponent L.maxExponent pbits.1 pm.2 pbits.2 h3.1
          have hchs := (charge_ok_iff _ b b1).mp h4.1
          have hEq := h4.2; simp only [Prod.mk.injEq] at hEq
          rw [<- hEq.1, <- hEq.2.1, <- hEq.2.2, h43]
          refine And.intro hvs.1 (And.intro ?_ (And.intro hchs.1 (And.intro hchs.2 ?_)))
          { dsimp only [Part1Value.classFits, Part1Value.checkClassFits]
            rw [(checkFracFits_eq_none_iff L pval.1).mpr hvs.2.1]; simp [Nat.not_lt.mpr h1s.1] }
          { unfold encodeBody Part1Value.tag Part1Value.kind ValueKind.descriptor
            simp only [List.cons_append, List.append_assoc, List.nil_append]
            rw [<- h1s.2, <- roundingMode_ofByte_sound mb pm.1 hmb.2, <- hmb.1, <- hvs.2.2.2] } }
        { have h3' := h3.2; simp [hpos] at h3' } }
      simp only [h43, ite_false] at h
      by_cases h4F : tag = 0x4F
      { simp only [h4F, ite_true] at h
        cases (bind_eq_ok_iff _ _ _).mp h with | intro b0 h1 =>
        cases (bind_eq_ok_iff _ _ _).mp h1.2 with | intro pn h2 =>
        cases (bind_eq_ok_iff _ _ _).mp h2.2 with | intro q h3 =>
        cases q with | mk ql q2 => cases q2 with | mk qb qr =>
        have h3' := h3.2
        split at h3'
        { next hs =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at h3'
          have hchs := (charge_ok_iff _ b b0).mp h1.1
          have hpns := readSize_sound .nodes b0.nodes pn.1 tail pn.2 h2.1
          have hses := decodeScopeEntries_sound L none pn.1 b0 pn.2 ql qb qr h3.1
          rw [<- h3'.1, <- h3'.2.1, <- h3'.2.2, h4F]
          have hcost : scopeCost ql = storageAdd (Storage.mk 1 8) (scopeEntriesStepCost ql) :=
            (scopeEntriesStepCost_eq ql).symm
          refine And.intro trivial (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
          { unfold Part1Value.classFits Part1Value.checkClassFits
            rw [Option.isNone_iff_eq_none, firstLimitFailure_eq_none_iff]
            intro e he; have hei := hses.2.1 e he; simp [Nat.not_lt.mpr hei.1, Nat.not_lt.mpr hei.2] }
          { dsimp only [Part1Value.cost]; rw [hcost]; rw [hchs.2] at hses; exact (budgetLe_sub_iff hchs.1).mp hses.2.2.1 }
          { dsimp only [Part1Value.cost]; rw [hcost, hses.2.2.2.1, hchs.2, storageSub_sub] }
          { unfold encodeBody encodeScopeEntries Part1Value.tag Part1Value.kind ValueKind.descriptor
            simp only [List.cons_append, List.append_assoc]; rw [<- hses.2.2.2.2, hses.1, <- hpns.2] } }
        { cases h3' } }
      simp only [h4F, ite_false] at h
      cases ha : AlgFlavor.ofTag? tag with
      | some fl =>
        rw [ha] at h
        cases (bind_eq_ok_iff _ _ _).mp h with | intro pmp h1 =>
        cases (bind_eq_ok_iff _ _ _).mp h1.2 with | intro pri h2 =>
        cases (map_eq_ok_iff _ _ _).mp h2.2 with | intro b1 h3 =>
        have hpmps := decodeAlgMinPoly_sound L b tail pmp.1 pmp.2.1 pmp.2.2 h1.1
        have hpris := readSize_sound .exponent L.maxExponent pri.1 pmp.2.2 pri.2 h2.1
        have hchs := (charge_ok_iff _ pmp.2.1 b1).mp h3.1
        have hEq := h3.2; simp only [Prod.mk.injEq] at hEq
        rw [<- hEq.1, <- hEq.2.1, <- hEq.2.2, algFlavor_ofTag?_sound tag fl ha]
        refine And.intro (And.intro hpmps.1 rfl) (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
        { dsimp only [Part1Value.classFits, Part1Value.checkClassFits]; rw [hpmps.2.1]; simp [Nat.not_lt.mpr hpris.1] }
        { dsimp only [Part1Value.cost]; rw [hpmps.2.2.2.1] at hchs; exact (budgetLe_sub_iff hpmps.2.2.1).mp hchs.1 }
        { dsimp only [Part1Value.cost]; rw [hchs.2, hpmps.2.2.2.1, storageSub_sub] }
        { unfold encodeBody
          have hft : (Part1Value.algebraic fl (AlgNumber.mk pmp.1 pri.1 none)).tag = fl.tag := rfl
          rw [hft]; simp only [List.cons_append, List.append_assoc]; rw [<- hpris.2, <- hpmps.2.2.2.2] }
      | none =>
        rw [ha] at h
        cases hs : StructuredKind.ofTag? tag with
        | none => rw [hs] at h; cases h
        | some sk =>
          rw [hs] at h
          cases (bind_eq_ok_iff _ _ _).mp h with | intro pb h1 =>
          cases (map_eq_ok_iff _ _ _).mp h1.2 with | intro b1 h2 =>
          have hpbs := decodeByteSeq_sound .inputBytes L.maxInputBytes pb.1 tail pb.2 h1.1
          have hchs := (charge_ok_iff _ b b1).mp h2.1
          have hEq := h2.2; simp only [Prod.mk.injEq] at hEq
          rw [<- hEq.1, <- hEq.2.1, <- hEq.2.2, structuredKind_ofTag?_sound tag sk hs]
          refine And.intro trivial (And.intro ?_ (And.intro hchs.1 (And.intro hchs.2 ?_)))
          { unfold Part1Value.classFits Part1Value.checkClassFits; simp [Nat.not_lt.mpr hpbs.1] }
          { unfold encodeBody
            have hst : (Part1Value.structured sk pb.1).tag = sk.tag := rfl
            rw [hst]; simp only [List.cons_append]; rw [<- hpbs.2] }

/-! ## `decodeBody` and `decode` round-trip, over-limit, soundness, and never-unverified -/

public theorem decodeBody_fitsOrLimit (L : Limits) (v : Part1Value) (hcan : v.Canonical) :
    DecFitsOrLimit (decodeBody L (encodeBody v)) (v.FitsBody L) v := by
  unfold decodeBody
  have h1 := decodeValue_fitsOrLimit L (Storage.mk L.maxNodes L.maxStorageBytes) v hcan []
  rw [List.append_nil] at h1
  refine decFitsOrLimit_congr (by unfold Part1Value.FitsBody BudgetLe; exact Iff.of_eq (and_true _))
    (decFitsOrLimit_bind h1 (fun _ => decFitsOrLimit_bind_true (need_pos rfl .invalid) (decFitsOrLimit_ok v)))

public theorem decodeBody_sound (L : Limits) (bs : List Byte) (v : Part1Value)
    (h : decodeBody L bs = .ok v) :
    v.Canonical /\ v.FitsBody L /\ bs = encodeBody v := by
  unfold decodeBody at h
  cases (bind_eq_ok_iff _ _ _).mp h with | intro p h1 =>
  cases (bind_eq_ok_iff _ _ _).mp h1.2 with | intro _ h2 =>
  have hneed := (need_eq_ok_iff _ _ _).mp h2.1
  have heq : p.1 = v := by injection h2.2
  have hdvs := decodeValue_sound L (Storage.mk L.maxNodes L.maxStorageBytes) bs p.1 p.2.1 p.2.2 h1.1
  rw [<- heq]; rw [hneed, List.append_nil] at hdvs
  exact And.intro hdvs.1 (And.intro (And.intro hdvs.2.1 (And.intro hdvs.2.2.1.1 hdvs.2.2.1.2)) hdvs.2.2.2.2)

public theorem decode_fitsOrLimit (L : Limits) (v : Part1Value) :
    DecFitsOrLimit (decode L (encode v)) (Fits L v.canonicalize) v.canonicalize := by
  let w := v.canonicalize
  have hcan := part1Value_canonical_canonicalize v
  have hres := part1Value_tag_not_reserved w
  have hp1 := (part1Value_part_and_tag w).2
  let bodyRest := (encodeBody w).tail
  have hbr : encodeBody w = w.tag :: bodyRest := rfl
  have hlenEq : bodyRest.length + 2 = (encodeBody w).length + 1 := by
    rw [hbr, List.length_cons]
  have h1 : decode L (encode v) =
      (need ((encodeBody w).length + 1 <= L.maxInputBytes) (.resourceLimit .inputBytes)).bind fun _ =>
        decodeBody L (encodeBody w) := by
    unfold encode; change decode L (version :: encodeBody w) = _
    rw [hbr]; dsimp only [decode]
    rw [need_pos rfl .invalid]; simp only [Except.bind, hres]
    rw [need_pos hp1 .invalid]; simp only [hlenEq, <- hbr]
  rw [h1]
  have hneed : DecFitsOrLimit
      (need ((encodeBody w).length + 1 <= L.maxInputBytes) (.resourceLimit .inputBytes))
      ((encodeBody w).length + 1 <= L.maxInputBytes) () :=
    And.intro (fun hl => need_pos hl _) (fun hnl => Exists.intro .inputBytes (need_neg hnl _))
  exact decFitsOrLimit_congr And.comm (decFitsOrLimit_bind hneed (fun _ => decodeBody_fitsOrLimit L w hcan))

public theorem decode_sound (L : Limits) (bs : List Byte) (v : Part1Value)
    (h : decode L bs = .ok v) :
    v.Canonical /\ Fits L v /\ bs = encode v := by
  cases bs with
  | nil => cases h
  | cons ver tail =>
    cases tail with
    | nil => cases h
    | cons tag rest =>
      dsimp only [decode] at h
      cases (bind_eq_ok_iff _ _ _).mp h with | intro _ h1 =>
      have hver := (need_eq_ok_iff _ _ _).mp h1.1
      have h1' := h1.2
      cases hres : ReservedSlot.ofTag? tag with
      | some _ => rw [hres] at h1'; cases h1'
      | none =>
        rw [hres] at h1'
        cases (bind_eq_ok_iff _ _ _).mp h1' with | intro _ h2 =>
        cases (bind_eq_ok_iff _ _ _).mp h2.2 with | intro _ h3 =>
        have hlen := (need_eq_ok_iff _ _ _).mp h3.1
        have hbs := decodeBody_sound L (tag :: rest) v h3.2
        have hlen' : (encodeBody v).length + 1 <= L.maxInputBytes := by
          rw [<- hbs.2.2, List.length_cons]; exact hlen
        refine And.intro hbs.1 (And.intro (And.intro hbs.2.1 hlen') ?_)
        unfold encode; rw [hver, part1Value_canonicalize_eq_self v hbs.1, hbs.2.2]

/-! ## `decode` never reports `unverified` -/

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

private theorem decodeAlgLower_ne_unv (L : Limits) (deg : Nat) :
    forall (prev : Option Nat) (k : Nat) (b : Storage) (bs : List Byte),
      Ne (decodeAlgLower L deg prev k b bs) (.error .unverified)
  | _, 0, _, _ => by intro h; cases h
  | prev, k + 1, b, bs =>
    decode_ne_unv_of_not_unv (readSize_ne_unv .exponent L.maxExponent bs) (fun pd =>
      decode_ne_unv_of_not_unv (need_ne_unv _ (by intro h; cases h)) (fun _ =>
        decode_ne_unv_of_not_unv (decodeFraction_ne_unv L.maxIntegerBits true pd.2) (fun pf =>
          decode_ne_unv_of_not_unv (charge_never_unverified _ b) (fun b1 =>
            map_ne_unv _ (decodeAlgLower_ne_unv L deg (some pd.1) k b1 pf.2)))))

private theorem decodeAlgMinPoly_ne_unv (L : Limits) (b : Storage) (bs : List Byte) :
    Ne (decodeAlgMinPoly L b bs) (.error .unverified) :=
  decode_ne_unv_of_not_unv (readSize_ne_unv .exponent L.maxExponent bs) (fun pdeg => by
    split
    { exact decode_ne_unv_of_not_unv (charge_never_unverified _ b) (fun b0 =>
        decode_ne_unv_of_not_unv (readSize_ne_unv .nodes b0.nodes pdeg.2) (fun pn =>
          decode_ne_unv_of_not_unv (decodeAlgLower_ne_unv L pdeg.1 none pn.1 b0 pn.2) (fun _ => by split <;> [split <;> (intro h; cases h); (intro h; cases h)]))) }
    { intro h; cases h })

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

private theorem decodeErasedPoly_ne_unv (L : Limits) (b : Storage) (bs : List Byte) :
    Ne (decodeErasedPoly L b bs) (.error .unverified) :=
  decode_ne_unv_of_not_unv (readEnumByte_ne_unv decodeBaseRingByte
      (fun _ => by unfold decodeBaseRingByte; split <;> (intro h; cases h)) bs)
    (fun pr => by
      cases pr.1 with
      | rationals => exact decode_ne_unv_of_not_unv (charge_never_unverified _ b) (fun b0 => map_ne_unv _ (decodePolyTail_ne_unv L _ (fun _ => decodeFraction_ne_unv _ _) _ b0 pr.2))
      | primeField => exact decode_ne_unv_of_not_unv (readNatBits_ne_unv L.maxIntegerBits pr.2) (fun pm => by split; exact decode_ne_unv_of_not_unv (charge_never_unverified _ b) (fun b0 => map_ne_unv _ (decodePolyTail_ne_unv L _ (fun _ => decodeModCoeff_ne_unv _ _) _ b0 pm.2)); intro h; cases h)
      | numberField => exact decode_ne_unv_of_not_unv (decodeIdent_ne_unv .inputBytes L.maxInputBytes pr.2) (fun pg => decode_ne_unv_of_not_unv (decodeAlgMinPoly_ne_unv L b pg.2) (fun pmp => decode_ne_unv_of_not_unv (readSize_ne_unv .exponent L.maxExponent pmp.2.2) (fun pri => decode_ne_unv_of_not_unv (charge_never_unverified _ pmp.2.1) (fun b0 => map_ne_unv _ (decodePolyTail_ne_unv L _ (fun n => decodeNfCoeff_ne_unv L n _) _ b0 pri.2)))))
      | integers => exact decode_ne_unv_of_not_unv (charge_never_unverified _ b) (fun b0 => map_ne_unv _ (decodePolyTail_ne_unv L _ (fun _ => decodeInt_ne_unv _ _) _ b0 pr.2))
      | residueRing => exact decode_ne_unv_of_not_unv (readNatBits_ne_unv L.maxIntegerBits pr.2) (fun pm => by split; exact decode_ne_unv_of_not_unv (charge_never_unverified _ b) (fun b0 => map_ne_unv _ (decodePolyTail_ne_unv L _ (fun _ => decodeModCoeff_ne_unv _ _) _ b0 pm.2)); intro h; cases h))

private theorem decodeScopeEntries_ne_unv (L : Limits) :
    forall (prev : Option Ident) (n : Nat) (b : Storage) (bs : List Byte),
      Ne (decodeScopeEntries L prev n b bs) (.error .unverified)
  | _, 0, _, _ => by intro h; cases h
  | prev, n + 1, b, bs =>
    decode_ne_unv_of_not_unv (decodeIdent_ne_unv .inputBytes L.maxInputBytes bs) (fun px =>
      decode_ne_unv_of_not_unv (need_ne_unv _ (by intro h; cases h)) (fun _ =>
        decode_ne_unv_of_not_unv (decodeByteSeq_ne_unv .inputBytes L.maxInputBytes px.2) (fun pb =>
          decode_ne_unv_of_not_unv (charge_never_unverified _ b) (fun b1 =>
            map_ne_unv _ (decodeScopeEntries_ne_unv L (some px.1) n b1 pb.2)))))

public theorem decodeValue_ne_unverified (L : Limits) (b : Storage) (bs : List Byte) :
    Ne (decodeValue L b bs) (.error .unverified) := by
  have hnc : forall x, Ne (NamedConstant.ofByte x) (.error .unverified) := fun _ => by unfold NamedConstant.ofByte; split <;> (intro h; cases h)
  have htr : forall x, Ne (decodeTruthByte x) (.error .unverified) := fun _ => by unfold decodeTruthByte; split <;> (intro h; cases h)
  have hev : forall x, Ne (decodeEvidenceByte x) (.error .unverified) := fun _ => by unfold decodeEvidenceByte; split <;> (intro h; cases h)
  have hco : forall x, Ne (decodeCompletenessByte x) (.error .unverified) := fun _ => by unfold decodeCompletenessByte; split <;> (intro h; cases h)
  have hrm : forall x, Ne (RoundingMode.ofByte x) (.error .unverified) := fun _ => by unfold RoundingMode.ofByte; split <;> (intro h; cases h)
  have hgu : forall x, Ne (decodeGuaranteeByte x) (.error .unverified) := fun _ => by unfold decodeGuaranteeByte; split <;> (intro h; cases h)
  cases bs with
  | nil => intro h; cases h
  | cons tag rest =>
    dsimp only [decodeValue]
    cases ReservedSlot.ofTag? tag with
    | some _ => intro h; cases h
    | none =>
      by_cases h17 : tag = 0x17
      { simp only [h17, ite_true]; exact decode_ne_unv_of_not_unv (decodeFraction_ne_unv _ _ rest) (fun _ => map_ne_unv _ (charge_never_unverified _ b)) }
      simp only [h17, ite_false]; by_cases h4E : tag = 0x4E
      { simp only [h4E, ite_true]; exact map_ne_unv _ (decodeErasedPoly_ne_unv L b rest) }
      simp only [h4E, ite_false]; by_cases h4C : tag = 0x4C
      { simp only [h4C, ite_true]; exact decode_ne_unv_of_not_unv (map_ne_unv _ (readBytes_ne_unv 8 rest)) (fun _ => by split <;> [exact map_ne_unv _ (charge_never_unverified _ b); (intro h; cases h)]) }
      simp only [h4C, ite_false]; by_cases h1B : tag = 0x1B
      { simp only [h1B, ite_true]; exact decode_ne_unv_of_not_unv (decodeIdent_ne_unv _ _ rest) (fun _ => map_ne_unv _ (charge_never_unverified _ b)) }
      simp only [h1B, ite_false]; by_cases h18 : tag = 0x18
      { simp only [h18, ite_true]; exact decode_ne_unv_of_not_unv (charge_never_unverified _ b) (fun _ => map_ne_unv _ (readEnumByte_ne_unv _ hnc rest)) }
      simp only [h18, ite_false]; by_cases h23 : tag = 0x23
      { simp only [h23, ite_true]; exact decode_ne_unv_of_not_unv (charge_never_unverified _ b) (fun _ => map_ne_unv _ (readEnumByte_ne_unv _ htr rest)) }
      simp only [h23, ite_false]; by_cases h24 : tag = 0x24
      { simp only [h24, ite_true]; exact decode_ne_unv_of_not_unv (charge_never_unverified _ b) (fun _ => map_ne_unv _ (readEnumByte_ne_unv _ hev rest)) }
      simp only [h24, ite_false]; by_cases h0A : tag = 0x0A
      { simp only [h0A, ite_true]; exact decode_ne_unv_of_not_unv (readEnumByte_ne_unv _ htr rest) (fun pt => decode_ne_unv_of_not_unv (readEnumByte_ne_unv _ hev pt.2) (fun pe => decode_ne_unv_of_not_unv (decodeByteSeq_ne_unv _ _ pe.2) (fun _ => map_ne_unv _ (charge_never_unverified _ b)))) }
      simp only [h0A, ite_false]; by_cases h14 : tag = 0x14
      { simp only [h14, ite_true]; exact decode_ne_unv_of_not_unv (readEnumByte_ne_unv _ hco rest) (fun pc => decode_ne_unv_of_not_unv (decodeByteSeq_ne_unv _ _ pc.2) (fun _ => map_ne_unv _ (charge_never_unverified _ b))) }
      simp only [h14, ite_false]; by_cases h40 : tag = 0x40
      { simp only [h40, ite_true]; exact decode_ne_unv_of_not_unv (readSize_ne_unv _ _ rest) (fun pbits => by split; exact decode_ne_unv_of_not_unv (readEnumByte_ne_unv _ hrm pbits.2) (fun pm => decode_ne_unv_of_not_unv (readSize_ne_unv _ _ pm.2) (fun _ => map_ne_unv _ (charge_never_unverified _ b))); intro h; cases h) }
      simp only [h40, ite_false]; by_cases h41 : tag = 0x41
      { simp only [h41, ite_true]; exact decode_ne_unv_of_not_unv (decodeFraction_ne_unv _ _ rest) (fun plo => decode_ne_unv_of_not_unv (decodeFraction_ne_unv _ _ plo.2) (fun phi => by split; exact decode_ne_unv_of_not_unv (readEnumByte_ne_unv _ hgu phi.2) (fun pg => decode_ne_unv_of_not_unv (readSize_ne_unv _ _ pg.2) (fun pbits => by split; exact decode_ne_unv_of_not_unv (readSize_ne_unv _ _ pbits.2) (fun _ => by split <;> [exact map_ne_unv _ (charge_never_unverified _ b); (intro h; cases h)]); intro h; cases h)); intro h; cases h)) }
      simp only [h41, ite_false]; by_cases h42 : tag = 0x42
      { simp only [h42, ite_true]; exact decode_ne_unv_of_not_unv (decodeFraction_ne_unv _ _ rest) (fun prlo => decode_ne_unv_of_not_unv (decodeFraction_ne_unv _ _ prlo.2) (fun prhi => by split; exact decode_ne_unv_of_not_unv (decodeFraction_ne_unv _ _ prhi.2) (fun pilo => decode_ne_unv_of_not_unv (decodeFraction_ne_unv _ _ pilo.2) (fun pihi => by split; exact decode_ne_unv_of_not_unv (readEnumByte_ne_unv _ hgu pihi.2) (fun pg => decode_ne_unv_of_not_unv (readSize_ne_unv _ _ pg.2) (fun pbits => by split; exact decode_ne_unv_of_not_unv (readSize_ne_unv _ _ pbits.2) (fun _ => by split <;> [exact map_ne_unv _ (charge_never_unverified _ b); (intro h; cases h)]); intro h; cases h)); intro h; cases h)); intro h; cases h)) }
      simp only [h42, ite_false]; by_cases h43 : tag = 0x43
      { simp only [h43, ite_true]; exact decode_ne_unv_of_not_unv (decodeFraction_ne_unv _ _ rest) (fun pval => decode_ne_unv_of_not_unv (readEnumByte_ne_unv _ hrm pval.2) (fun pm => decode_ne_unv_of_not_unv (readSize_ne_unv _ _ pm.2) (fun _ => by split <;> [exact map_ne_unv _ (charge_never_unverified _ b); (intro h; cases h)]))) }
      simp only [h43, ite_false]; by_cases h4F : tag = 0x4F
      { simp only [h4F, ite_true]; exact decode_ne_unv_of_not_unv (charge_never_unverified _ b) (fun b0 => decode_ne_unv_of_not_unv (readSize_ne_unv _ _ rest) (fun pn => decode_ne_unv_of_not_unv (decodeScopeEntries_ne_unv L none pn.1 b0 pn.2) (fun _ => by split <;> (intro h; cases h)))) }
      simp only [h4F, ite_false]
      cases AlgFlavor.ofTag? tag with
      | some _ => exact decode_ne_unv_of_not_unv (decodeAlgMinPoly_ne_unv L b rest) (fun pmp => decode_ne_unv_of_not_unv (readSize_ne_unv _ _ pmp.2.2) (fun _ => map_ne_unv _ (charge_never_unverified _ pmp.2.1)))
      | none => cases StructuredKind.ofTag? tag with
        | none => intro h; cases h
        | some _ => exact decode_ne_unv_of_not_unv (decodeByteSeq_ne_unv _ _ rest) (fun _ => map_ne_unv _ (charge_never_unverified _ b))

public theorem decode_ne_unverified (L : Limits) (bs : List Byte) :
    Ne (decode L bs) (.error .unverified) := by
  cases bs with
  | nil => intro h; cases h
  | cons _ tail =>
    cases tail with
    | nil => intro h; cases h
    | cons tag rest =>
      dsimp only [decode]
      refine decode_ne_unv_of_not_unv (need_ne_unv _ (by intro h; cases h)) (fun _ => ?_)
      cases ReservedSlot.ofTag? tag with
      | some _ => intro h; cases h
      | none =>
        exact decode_ne_unv_of_not_unv (need_ne_unv _ (by intro h; cases h)) (fun _ =>
          decode_ne_unv_of_not_unv (need_ne_unv _ (by intro h; cases h)) (fun _ =>
            decode_ne_unv_of_not_unv (decodeValue_ne_unverified L _ (tag :: rest)) (fun _ =>
              decode_ne_unv_of_not_unv (need_ne_unv _ (by intro h; cases h)) (fun _ => by intro h; cases h))))

end Kalyx.Proofs.Encoding.RoundTrip
