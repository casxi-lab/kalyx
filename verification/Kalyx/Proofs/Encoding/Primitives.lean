module

public import Kalyx.Statements.Encoding.Primitives
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding Part 1: proofs for carrier primitives

Proves `Base255VarintCodec`, `SignedIntAndFractionCodec`, and
`Binary64U64AndIdentifierCodec` of `Kalyx.Statements.Encoding.Primitives`, and
exports reusable primitive codec, soundness, and monotonicity lemmas for
downstream encoding proof modules.
-/

namespace Kalyx.Proofs.Encoding.Primitives

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Encoding
open Kalyx.Statements.Encoding

/-! ## Generic `Dec` and `need` helpers -/

public theorem need_pos {P : Prop} [Decidable P] (h : P) (k : Rejection) :
    need P k = .ok () := by
  unfold need; split; rfl; rename_i hn; exact absurd h hn

public theorem need_neg {P : Prop} [Decidable P] (h : Not P) (k : Rejection) :
    need P k = .error k := by
  unfold need; split; rename_i hp; exact absurd hp h; rfl

public theorem bind_eq_ok_iff {A B : Type} (r : Dec A) (f : A -> Dec B) (b : B) :
    r.bind f = .ok b <-> exists a, r = .ok a /\ f a = .ok b := by
  cases r with
  | error e =>
    exact Iff.intro (fun h => by cases h) (fun h => by cases h with | intro _ h => cases h.1)
  | ok a =>
    exact Iff.intro (fun h => Exists.intro a (And.intro rfl h))
      (fun h => by cases h with | intro a' h => injection h.1 with ha; rw [ha]; exact h.2)

public theorem map_eq_ok_iff {A B : Type} (g : A -> B) (r : Dec A) (b : B) :
    r.map g = .ok b <-> exists a, r = .ok a /\ g a = b := by
  cases r with
  | error e =>
    exact Iff.intro (fun h => by cases h) (fun h => by cases h with | intro _ h => cases h.1)
  | ok a =>
    exact Iff.intro
      (fun h => by simp only [Except.map, Except.ok.injEq] at h; exact Exists.intro a (And.intro rfl h))
      (fun h => by cases h with | intro a' h => injection h.1 with ha; rw [ha, <- h.2]; rfl)

public theorem need_eq_ok_iff (P : Prop) [Decidable P] (k : Rejection) (u : Unit) :
    need P k = .ok u <-> P := by
  unfold need; by_cases hp : P <;> simp [hp]

/-! ## Base-255 varints -/

public theorem encodeNat_lt_256 (n : Nat) (b : Byte) (hb : List.Mem b (encodeNat n)) :
    b < 256 := by
  have hb' : Membership.mem (Nat.digits digitBase n ++ [sentinel]) b := hb
  rw [List.mem_append, List.mem_singleton] at hb'
  cases hb' with
  | inl hd => exact Nat.lt_trans (Nat.digits_lt_base (by decide : 1 < digitBase) hd) (by decide)
  | inr hs => rw [hs]; decide

private theorem readDigits_nil (k : Rejection) (cap : Nat) :
    readDigits k cap [] = .error .invalid := by
  cases cap <;> rfl

private theorem readDigits_append (k : Rejection) :
    forall (ds : List Nat) (cap : Nat) (rest : List Byte),
      (forall d, List.Mem d ds -> d < digitBase) ->
      readDigits k cap (ds ++ sentinel :: rest) =
        if ds.length <= cap then .ok (ds, rest) else .error k
  | [], cap, rest, _ => by unfold readDigits; simp [sentinel]
  | d :: ds, cap, rest, h => by
    have hd : d < digitBase := h d (List.Mem.head _)
    have hne : Not (d = sentinel) := by
      have hd' : d < 255 := hd
      unfold sentinel; omega
    have htail : forall x, List.Mem x ds -> x < digitBase :=
      fun x hx => h x (List.Mem.tail _ hx)
    cases cap with
    | zero => unfold readDigits; simp [hne, hd]
    | succ c =>
      have ih := readDigits_append k ds c rest htail
      unfold readDigits
      simp only [List.cons_append, hne, ite_false, hd, ite_true, ih,
        List.length_cons, Nat.add_le_add_iff_right]
      by_cases hle : ds.length <= c <;> simp [hle, Except.map]

private theorem digits_getLast?_ne_zero (n : Nat) :
    Not ((Nat.digits digitBase n).getLast? = some 0) := by
  cases n with
  | zero => unfold digitBase; simp [Nat.digits]
  | succ m =>
    have hne : Ne (Nat.digits digitBase (m + 1)) [] :=
      Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [List.getLast?_eq_some_getLast hne]
    intro h; injection h with h0
    exact Nat.getLast_digit_ne_zero digitBase (Nat.succ_ne_zero m) h0

public theorem readCapped_encodeNat (k : Rejection) (cap n : Nat) (rest : List Byte) :
    readCapped k cap (encodeNat n ++ rest) =
      if digitCount n <= cap then .ok (n, rest) else .error k := by
  unfold readCapped encodeNat digitCount
  rw [List.append_assoc, List.singleton_append]
  have hlt : forall d, List.Mem d (Nat.digits digitBase n) -> d < digitBase :=
    fun d hd => Nat.digits_lt_base (by decide : 1 < digitBase) hd
  rw [readDigits_append k (Nat.digits digitBase n) cap rest hlt]
  by_cases hle : (Nat.digits digitBase n).length <= cap
  { simp only [hle, ite_true, Except.bind, digits_getLast?_ne_zero n, ite_false,
      Nat.ofDigits_digits] }
  { simp [hle, Except.bind] }

public theorem digitCount_mono {a b : Nat} (h : a <= b) : digitCount a <= digitCount b := by
  unfold digitCount
  have hb : b < digitBase ^ (Nat.digits digitBase b).length :=
    Nat.lt_base_pow_length_digits (by decide : 1 < digitBase)
  exact (Nat.digits_length_le_iff (by decide : 1 < digitBase) a).mpr (Nat.lt_of_le_of_lt h hb)

public theorem readField_encodeNat (k : Rejection) (limit n : Nat) (rest : List Byte) :
    readField k limit (encodeNat n ++ rest) =
      if n <= limit then .ok (n, rest) else .error k := by
  unfold readField
  rw [readCapped_encodeNat]
  by_cases hle : n <= limit
  { simp only [hle, digitCount_mono hle, ite_true, Except.bind, need] }
  { by_cases hdc : digitCount n <= digitCount limit
    { simp only [hle, hdc, ite_true, ite_false, Except.bind, need] }
    { simp [hle, hdc, Except.bind] } }

public theorem readSize_encodeNat (field : LimitField) (limit n : Nat) (rest : List Byte) :
    readSize field limit (encodeNat n ++ rest) =
      if n <= limit then .ok (n, rest) else .error (.resourceLimit field) :=
  readField_encodeNat (.resourceLimit field) limit n rest

private theorem readDigits_sound (k : Rejection) :
    forall (cap : Nat) (bs : List Byte) (ds : List Nat) (rest : List Byte),
      readDigits k cap bs = .ok (ds, rest) ->
      ds.length <= cap /\ (forall d, List.Mem d ds -> d < digitBase) /\
        bs = ds ++ sentinel :: rest
  | cap, [], _, _, h => by rw [readDigits_nil] at h; cases h
  | cap, b :: bs, ds, rest, h => by
    unfold readDigits at h
    by_cases hs : b = sentinel
    { simp only [hs, ite_true, Except.ok.injEq, Prod.mk.injEq] at h
      rw [<- h.1, <- h.2, hs]
      exact And.intro (Nat.zero_le _) (And.intro (fun _ hm => by cases hm) rfl) }
    { by_cases hb : b < digitBase
      { simp only [hs, ite_false, hb, ite_true] at h
        cases cap with
        | zero => simp at h
        | succ c =>
          dsimp only at h
          cases (map_eq_ok_iff _ _ _).mp h with
          | intro q hq =>
            have ih := readDigits_sound k c bs q.1 q.2 hq.1
            have h1 : b :: q.1 = ds := congrArg Prod.fst hq.2
            have h2 : q.2 = rest := congrArg Prod.snd hq.2
            rw [<- h1, <- h2]
            refine And.intro (by simp only [List.length_cons]; omega) (And.intro ?_ (by simp [ih.2.2]))
            intro d hd; cases hd with | head => exact hb | tail _ ht => exact ih.2.1 d ht }
      { simp [hs, hb] at h } }

public theorem readCapped_sound (k : Rejection) (cap n : Nat) (bs rest : List Byte)
    (h : readCapped k cap bs = .ok (n, rest)) :
    digitCount n <= cap /\ bs = encodeNat n ++ rest := by
  unfold readCapped at h
  cases (bind_eq_ok_iff _ _ _).mp h with
  | intro p hp =>
    by_cases hl : p.1.getLast? = some 0
    { simp [hl] at hp }
    { have h2 := hp.2
      simp only [hl, ite_false, Except.ok.injEq, Prod.mk.injEq] at h2
      have hs := readDigits_sound k cap bs p.1 p.2 hp.1
      have hlast : forall hne : Ne p.1 [], Ne (p.1.getLast hne) 0 := by
        intro hne h0; apply hl; rw [List.getLast?_eq_some_getLast hne, h0]
      have hdig : Nat.digits digitBase (Nat.ofDigits digitBase p.1) = p.1 :=
        Nat.digits_ofDigits digitBase (by decide : 1 < digitBase) p.1 hs.2.1 hlast
      rw [<- h2.1, <- h2.2]
      refine And.intro (by unfold digitCount; rw [hdig]; exact hs.1) ?_
      unfold encodeNat; rw [hdig, List.append_assoc, List.singleton_append]; exact hs.2.2 }

public theorem readField_sound (k : Rejection) (limit n : Nat) (bs rest : List Byte)
    (h : readField k limit bs = .ok (n, rest)) :
    n <= limit /\ bs = encodeNat n ++ rest := by
  unfold readField at h
  cases (bind_eq_ok_iff _ _ _).mp h with
  | intro p hp =>
    cases (bind_eq_ok_iff _ _ _).mp hp.2 with
    | intro _ hu =>
      have hle := (need_eq_ok_iff _ _ _).mp hu.1
      have hpeq : p = (n, rest) := by injection hu.2
      cases p; simp only [Prod.mk.injEq] at hpeq; rw [<- hpeq.1, <- hpeq.2]
      exact And.intro hle (readCapped_sound k (digitCount limit) _ bs _ hp.1).2

public theorem readSize_sound (field : LimitField) (limit n : Nat) (bs rest : List Byte)
    (h : readSize field limit bs = .ok (n, rest)) :
    n <= limit /\ bs = encodeNat n ++ rest :=
  readField_sound (.resourceLimit field) limit n bs rest h

public theorem readDigits_mono (k : Rejection) (hk : Ne k .invalid) :
    forall (c1 c2 : Nat) (bs : List Byte), c1 <= c2 ->
      (forall p, readDigits k c1 bs = .ok p -> readDigits k c2 bs = .ok p) /\
      (readDigits k c1 bs = .error .invalid -> readDigits k c2 bs = .error .invalid)
  | c1, c2, [], _ => by
    rw [readDigits_nil, readDigits_nil]
    exact And.intro (fun _ h => by cases h) (fun _ => rfl)
  | c1, c2, b :: rest, hc => by
    by_cases hs : b = sentinel
    { unfold readDigits; simp [hs] }
    { by_cases hb : b < digitBase
      { cases c1 with
        | zero =>
          refine And.intro (fun _ h => by unfold readDigits at h; simp [hs, hb] at h) (fun h => ?_)
          unfold readDigits at h; simp only [hs, ite_false, hb, ite_true, Except.error.injEq] at h
          exact absurd h hk
        | succ k1 =>
          cases c2 with
          | zero => omega
          | succ k2 =>
            have ih := readDigits_mono k hk k1 k2 rest (by omega)
            refine And.intro (fun p h => ?_) (fun h => ?_)
            { unfold readDigits at h; unfold readDigits
              simp only [hs, ite_false, hb, ite_true] at h
              simp only [hs, ite_false, hb, ite_true]
              cases hr : readDigits k k1 rest with
              | error _ => rw [hr] at h; cases h
              | ok q => rw [hr] at h; rw [ih.1 q hr]; exact h }
            { unfold readDigits at h; unfold readDigits
              simp only [hs, ite_false, hb, ite_true] at h
              simp only [hs, ite_false, hb, ite_true]
              cases hr : readDigits k k1 rest with
              | error _ =>
                rw [hr] at h; simp only [Except.map, Except.error.injEq] at h
                rw [h] at hr; rw [ih.2 hr]; rfl
              | ok _ => rw [hr] at h; cases h } }
      { unfold readDigits; simp [hs, hb] } }

public theorem readCapped_mono (k : Rejection) (hk : Ne k .invalid)
    {c1 c2 : Nat} (hc : c1 <= c2) (bs : List Byte) :
    (forall p, readCapped k c1 bs = .ok p -> readCapped k c2 bs = .ok p) /\
    (readCapped k c1 bs = .error .invalid -> readCapped k c2 bs = .error .invalid) := by
  have hd := readDigits_mono k hk c1 c2 bs hc
  unfold readCapped
  cases hr : readDigits k c1 bs with
  | error _ =>
    refine And.intro (fun _ h => by simp [Except.bind] at h) (fun h => ?_)
    simp only [Except.bind, Except.error.injEq] at h; rw [h] at hr; rw [hd.2 hr]; rfl
  | ok q => rw [hd.1 q hr]; exact And.intro (fun _ h => h) id

public theorem readSize_mono (field : LimitField) {l1 l2 : Nat} (hl : l1 <= l2) (bs : List Byte) :
    (forall p, readSize field l1 bs = .ok p -> readSize field l2 bs = .ok p) /\
    (readSize field l1 bs = .error .invalid -> readSize field l2 bs = .error .invalid) := by
  have hc := readCapped_mono (.resourceLimit field) (by intro h; cases h) (digitCount_mono hl) bs
  unfold readSize readField
  cases hr : readCapped (.resourceLimit field) (digitCount l1) bs with
  | error _ =>
    refine And.intro (fun _ h => by simp [Except.bind] at h) (fun h => ?_)
    simp only [Except.bind, Except.error.injEq] at h; rw [h] at hr; rw [hc.2 hr]; rfl
  | ok q =>
    rw [hc.1 q hr]; simp only [Except.bind]
    refine And.intro (fun p h => ?_) (fun h => ?_)
    { by_cases h1 : q.1 <= l1
      { rw [need_pos h1] at h; rw [need_pos (Nat.le_trans h1 hl)]; exact h }
      { rw [need_neg h1] at h; cases h } }
    { by_cases h1 : q.1 <= l1
      { rw [need_pos h1] at h; cases h }
      { rw [need_neg h1] at h; cases h } }

/-! ## Bit-bounded naturals, signed integers, and exact fractions -/

public theorem digitCount_le_bitCap {n B : Nat} (h : n.size <= B) :
    digitCount n <= bitCap B := by
  have h0 : n < 2 ^ B := Nat.size_le.mp h
  have h1 : 2 ^ B <= 2 ^ (7 * bitCap B) :=
    Nat.pow_le_pow_right (by decide) (by unfold bitCap; omega)
  have h2 : 2 ^ (7 * bitCap B) = 128 ^ bitCap B := by rw [Nat.pow_mul]
  have h3 : 128 ^ bitCap B <= digitBase ^ bitCap B := Nat.pow_le_pow_left (by decide) _
  exact (Nat.digits_length_le_iff (by decide : 1 < digitBase) n).mpr
    (Nat.lt_of_lt_of_le h0 (Nat.le_trans h1 (by rw [h2]; exact h3)))

public theorem readNatBits_encode (B n : Nat) (rest : List Byte) :
    readNatBits B (encodeNat n ++ rest) =
      if n.size <= B then .ok (n, rest) else .error (.resourceLimit .integerBits) := by
  unfold readNatBits
  rw [readCapped_encodeNat]
  by_cases hle : n.size <= B
  { simp only [hle, digitCount_le_bitCap hle, ite_true, Except.bind, need] }
  { by_cases hdc : digitCount n <= bitCap B
    { simp only [hle, hdc, ite_true, ite_false, Except.bind, need] }
    { simp [hle, hdc, Except.bind] } }

public theorem readNatBits_sound (B n : Nat) (bs rest : List Byte)
    (h : readNatBits B bs = .ok (n, rest)) :
    n.size <= B /\ bs = encodeNat n ++ rest := by
  unfold readNatBits at h
  cases (bind_eq_ok_iff _ _ _).mp h with
  | intro p hp =>
    cases (bind_eq_ok_iff _ _ _).mp hp.2 with
    | intro _ hu =>
      have hle := (need_eq_ok_iff _ _ _).mp hu.1
      have hpeq : p = (n, rest) := by injection hu.2
      cases p; simp only [Prod.mk.injEq] at hpeq; rw [<- hpeq.1, <- hpeq.2]
      exact And.intro hle (readCapped_sound _ _ _ bs _ hp.1).2

public theorem readNatBits_mono {B1 B2 : Nat} (hB : B1 <= B2) (bs : List Byte) :
    (forall p, readNatBits B1 bs = .ok p -> readNatBits B2 bs = .ok p) /\
    (readNatBits B1 bs = .error .invalid -> readNatBits B2 bs = .error .invalid) := by
  have hbc : bitCap B1 <= bitCap B2 := by unfold bitCap; omega
  have hc := readCapped_mono (.resourceLimit .integerBits) (by decide) hbc bs
  unfold readNatBits
  cases hr : readCapped (.resourceLimit .integerBits) (bitCap B1) bs with
  | error _ =>
    refine And.intro (fun _ h => by simp [Except.bind] at h) (fun h => ?_)
    simp only [Except.bind, Except.error.injEq] at h; rw [h] at hr; rw [hc.2 hr]; rfl
  | ok q =>
    rw [hc.1 q hr]; simp only [Except.bind]
    refine And.intro (fun p h => ?_) (fun h => ?_)
    { by_cases h1 : q.1.size <= B1
      { rw [need_pos h1] at h; rw [need_pos (Nat.le_trans h1 hB)]; exact h }
      { rw [need_neg h1] at h; cases h } }
    { by_cases h1 : q.1.size <= B1
      { rw [need_pos h1] at h; cases h }
      { rw [need_neg h1] at h; cases h } }

public theorem encodeInt_lt_256 (z : Int) (b : Byte) (hb : List.Mem b (encodeInt z)) :
    b < 256 := by
  unfold encodeInt at hb
  cases hb with
  | head => split <;> decide
  | tail _ ht => exact encodeNat_lt_256 z.natAbs b ht

private theorem ofSign_encodeInt (z : Int) :
    ofSign (if z < 0 then 1 else 0) z.natAbs = z := by
  cases z with
  | ofNat n => simp [ofSign]
  | negSucc n =>
    have hlt : Int.negSucc n < 0 := Int.negSucc_lt_zero n
    simp only [hlt, ite_true, ofSign, Int.natAbs_negSucc]
    omega

public theorem decodeInt_encode (B : Nat) (nz : Bool) (z : Int) (hz : nz = true -> Ne z 0)
    (rest : List Byte) :
    decodeInt B nz (encodeInt z ++ rest) =
      if z.natAbs.size <= B then .ok (z, rest) else .error (.resourceLimit .integerBits) := by
  unfold decodeInt encodeInt
  simp only [List.cons_append]
  have hs : (if z < 0 then (1 : Nat) else 0) = 0 \/ (if z < 0 then (1 : Nat) else 0) = 1 := by
    split <;> simp
  rw [need_pos hs]; simp only [Except.bind, readNatBits_encode]
  by_cases hle : z.natAbs.size <= B
  { simp only [hle, ite_true]
    have hnzSign : Not ((if z < 0 then (1 : Nat) else 0) = 1 /\ z.natAbs = 0) := by
      intro h; split at h
      { have hz0 : z = 0 := Int.natAbs_eq_zero.mp h.2; omega }
      { exact absurd h.1 (by decide) }
    have hnzZero : Not (nz = true /\ z.natAbs = 0) :=
      fun h => hz h.1 (Int.natAbs_eq_zero.mp h.2)
    rw [need_pos hnzSign, need_pos hnzZero]
    simp [ofSign_encodeInt] }
  { simp [hle] }

public theorem decodeInt_sound (B : Nat) (nz : Bool) (z : Int) (bs rest : List Byte)
    (h : decodeInt B nz bs = .ok (z, rest)) :
    z.natAbs.size <= B /\ (nz = true -> Ne z 0) /\ bs = encodeInt z ++ rest := by
  cases bs with
  | nil => cases h
  | cons s tail =>
    unfold decodeInt at h
    cases (bind_eq_ok_iff _ _ _).mp h with
    | intro _ h1 =>
      have hs := (need_eq_ok_iff _ _ _).mp h1.1
      cases (bind_eq_ok_iff _ _ _).mp h1.2 with
      | intro p h2 =>
        cases (bind_eq_ok_iff _ _ _).mp h2.2 with
        | intro _ h3 =>
          have hneg0 := (need_eq_ok_iff _ _ _).mp h3.1
          cases (bind_eq_ok_iff _ _ _).mp h3.2 with
          | intro _ h4 =>
            have hnz := (need_eq_ok_iff _ _ _).mp h4.1
            have heq := h4.2
            simp only [Except.ok.injEq, Prod.mk.injEq] at heq
            have hns := readNatBits_sound B p.1 tail p.2 h2.1
            rw [<- heq.1, <- heq.2]
            have habs : (ofSign s p.1).natAbs = p.1 := by unfold ofSign; split <;> simp
            have hsign : (if ofSign s p.1 < 0 then (1 : Nat) else 0) = s := by
              cases hs with
              | inl hs0 => subst hs0; simp [ofSign]
              | inr hs1 =>
                subst hs1
                have hp0 : Ne p.1 0 := fun h0 => hneg0 (And.intro rfl h0)
                have hlt : -(p.1 : Int) < 0 := by omega
                simp only [ofSign, ite_true, hlt]
            refine And.intro (by rw [habs]; exact hns.1) (And.intro ?_ ?_)
            { intro hnzT hz0; apply hnz; refine And.intro hnzT ?_; rw [<- habs, hz0]; rfl }
            { unfold encodeInt; rw [hsign, habs, List.cons_append, hns.2] }

public theorem decodeInt_mono {B1 B2 : Nat} (hB : B1 <= B2) (nz : Bool) (bs : List Byte) :
    (forall p, decodeInt B1 nz bs = .ok p -> decodeInt B2 nz bs = .ok p) /\
    (decodeInt B1 nz bs = .error .invalid -> decodeInt B2 nz bs = .error .invalid) := by
  cases bs with
  | nil => simp [decodeInt]
  | cons s tail =>
    unfold decodeInt; dsimp only
    by_cases hs : s = 0 \/ s = 1
    { rw [need_pos hs]; simp only [Except.bind]
      have hm := readNatBits_mono hB tail
      cases hr : readNatBits B1 tail with
      | error _ =>
        refine And.intro (fun _ h => by cases h) (fun h => ?_)
        injection h with he; rw [he] at hr; rw [hm.2 hr]
      | ok p => rw [hm.1 p hr]; exact And.intro (fun _ h => h) id }
    { rw [need_neg hs]; simp [Except.bind] }

public theorem RawFraction.reduce_eq_self (f : RawFraction) (h : f.Reduced) :
    f.reduce = f := by
  cases f with
  | mk num den hpos =>
    unfold RawFraction.reduce RawFraction.toRat; dsimp only
    have hcop : Nat.Coprime num.natAbs den := h
    have hne : Ne den 0 := Nat.ne_of_gt hpos
    have hnorm : mkRat num den = Rat.normalize num den hne := by unfold mkRat; simp [hne]
    have hnum : (mkRat num den).num = num := by rw [hnorm]; simp [Rat.normalize, hcop.gcd_eq_one]
    have hden : (mkRat num den).den = den := by rw [hnorm]; simp [Rat.normalize, hcop.gcd_eq_one]
    simp only [hnum, hden]

public theorem RawFraction.reduce_reduce (f : RawFraction) :
    f.reduce.reduce = f.reduce :=
  RawFraction.reduce_eq_self f.reduce f.reduced_reduce

public theorem encodeFraction_lt_256 (f : RawFraction) (b : Byte)
    (hb : List.Mem b (encodeFraction f)) : b < 256 := by
  have hb' : Membership.mem (encodeInt f.num ++ encodeNat f.den) b := hb
  rw [List.mem_append] at hb'
  cases hb' with
  | inl h1 => exact encodeInt_lt_256 f.num b h1
  | inr h2 => exact encodeNat_lt_256 f.den b h2

public theorem decodeFraction_encode (B : Nat) (nz : Bool) (f : RawFraction)
    (hred : f.Reduced) (hz : nz = true -> Ne f.num 0) (rest : List Byte) :
    (FractionFits B f -> decodeFraction B nz (encodeFraction f ++ rest) = .ok (f, rest)) /\
    (Not (FractionFits B f) ->
      decodeFraction B nz (encodeFraction f ++ rest) = .error (.resourceLimit .integerBits)) := by
  unfold decodeFraction encodeFraction
  rw [List.append_assoc, decodeInt_encode B nz f.num hz]
  by_cases hnum : f.num.natAbs.size <= B
  { simp only [hnum, ite_true, Except.bind, readNatBits_encode]
    by_cases hden : f.den.size <= B
    { have hfits : FractionFits B f := And.intro hnum hden
      have hcop : Nat.Coprime f.num.natAbs f.den := hred
      simp only [hden, ite_true, f.den_pos, dite_true]
      rw [need_pos hcop]
      exact And.intro (fun _ => rfl) (fun hnf => absurd hfits hnf) }
    { have hnf : Not (FractionFits B f) := fun hf => hden hf.2
      simp only [hden, ite_false]
      exact And.intro (fun hf => absurd hf hnf) (fun _ => trivial) } }
  { have hnf : Not (FractionFits B f) := fun hf => hnum hf.1
    simp only [hnum, ite_false, Except.bind]
    exact And.intro (fun hf => absurd hf hnf) (fun _ => trivial) }

public theorem decodeFraction_sound (B : Nat) (nz : Bool) (f : RawFraction)
    (bs rest : List Byte) (h : decodeFraction B nz bs = .ok (f, rest)) :
    f.Reduced /\ FractionFits B f /\ (nz = true -> Ne f.num 0) /\
      bs = encodeFraction f ++ rest := by
  unfold decodeFraction at h
  cases (bind_eq_ok_iff _ _ _).mp h with
  | intro pn h1 =>
    cases (bind_eq_ok_iff _ _ _).mp h1.2 with
    | intro pd h2 =>
      by_cases hpos : 0 < pd.1
      { have h2' := h2.2
        simp only [hpos, dite_true] at h2'
        cases (bind_eq_ok_iff _ _ _).mp h2' with
        | intro _ h3 =>
          have hcop := (need_eq_ok_iff _ _ _).mp h3.1
          have heq := h3.2
          simp only [Except.ok.injEq, Prod.mk.injEq] at heq
          have his := decodeInt_sound B nz pn.1 bs pn.2 h1.1
          have hds := readNatBits_sound B pd.1 pn.2 pd.2 h2.1
          rw [<- heq.1, <- heq.2]
          refine And.intro hcop (And.intro (And.intro his.1 hds.1) (And.intro his.2.1 ?_))
          unfold encodeFraction; rw [List.append_assoc, <- hds.2]; exact his.2.2 }
      { have h2' := h2.2; simp [hpos] at h2' }

public theorem decodeFraction_mono {B1 B2 : Nat} (hB : B1 <= B2) (nz : Bool) (bs : List Byte) :
    (forall p, decodeFraction B1 nz bs = .ok p -> decodeFraction B2 nz bs = .ok p) /\
    (decodeFraction B1 nz bs = .error .invalid -> decodeFraction B2 nz bs = .error .invalid) := by
  have hi := decodeInt_mono hB nz bs
  unfold decodeFraction
  cases h1 : decodeInt B1 nz bs with
  | error _ =>
    refine And.intro (fun _ h => by simp [Except.bind] at h) (fun h => ?_)
    simp only [Except.bind, Except.error.injEq] at h; rw [h] at h1; rw [hi.2 h1]; rfl
  | ok pn =>
    rw [hi.1 pn h1]; simp only [Except.bind]
    have hd := readNatBits_mono hB pn.2
    cases h2 : readNatBits B1 pn.2 with
    | error _ =>
      refine And.intro (fun _ h => by cases h) (fun h => ?_)
      injection h with he; rw [he] at h2; rw [hd.2 h2]
    | ok pd => rw [hd.1 pd h2]; exact And.intro (fun _ h => h) id

/-! ## Fixed 8-byte big-endian u64, UTF-8, byte sequences, and identifiers -/

public theorem encodeU64BE_length (bits : Nat) : (encodeU64BE bits).length = 8 := by
  simp [encodeU64BE]

public theorem encodeU64BE_lt_256 (bits : Nat) (b : Byte)
    (hb : List.Mem b (encodeU64BE bits)) : b < 256 := by
  have hb' : Membership.mem ((List.range 8).map (fun i => (bits / 2 ^ (8 * (7 - i))) % 256)) b := hb
  rw [List.mem_map] at hb'
  cases hb' with | intro i hi => rw [<- hi.2]; exact Nat.mod_lt _ (by decide)

public theorem readBytes_append :
    forall (xs rest : List Byte), (forall b, List.Mem b xs -> b < 256) ->
      readBytes xs.length (xs ++ rest) = .ok (xs, rest)
  | [], _, _ => rfl
  | x :: xs, rest, h => by
    have hx : x < 256 := h x (List.Mem.head _)
    have ih := readBytes_append xs rest (fun b hb => h b (List.Mem.tail _ hb))
    simp [readBytes, hx, ih, Except.map]

public theorem readBytes_sound :
    forall (n : Nat) (bs xs rest : List Byte),
      readBytes n bs = .ok (xs, rest) ->
      bs = xs ++ rest /\ xs.length = n /\ (forall b, List.Mem b xs -> b < 256)
  | 0, bs, xs, rest, h => by
    simp only [readBytes, Except.ok.injEq, Prod.mk.injEq] at h
    rw [<- h.1, <- h.2]
    exact And.intro rfl (And.intro rfl (fun _ hm => by cases hm))
  | _ + 1, [], _, _, h => by cases h
  | n + 1, b :: bs, xs, rest, h => by
    unfold readBytes at h
    by_cases hb : b < 256
    { simp only [hb, ite_true] at h
      cases (map_eq_ok_iff _ _ _).mp h with
      | intro q hq =>
        have ih := readBytes_sound n bs q.1 q.2 hq.1
        have hq2 := hq.2; simp only [Prod.mk.injEq] at hq2
        rw [<- hq2.1, <- hq2.2]
        refine And.intro (by simp [ih.1]) (And.intro (by simp [ih.2.1]) ?_)
        intro c hc; cases hc with | head => exact hb | tail _ ht => exact ih.2.2 c ht }
    { simp [hb] at h }

private theorem encodeU64BE_eq (bits : Nat) :
    encodeU64BE bits =
      [ (bits / 2 ^ 56) % 256, (bits / 2 ^ 48) % 256,
        (bits / 2 ^ 40) % 256, (bits / 2 ^ 32) % 256,
        (bits / 2 ^ 24) % 256, (bits / 2 ^ 16) % 256,
        (bits / 2 ^ 8) % 256, bits % 256 ] := by
  simp [encodeU64BE, List.range_succ]

public theorem decodeU64BE_encode (bits : Nat) (rest : List Byte) (h : bits < 2 ^ 64) :
    decodeU64BE (encodeU64BE bits ++ rest) = .ok (bits, rest) := by
  unfold decodeU64BE
  have hrb : readBytes 8 (encodeU64BE bits ++ rest) = .ok (encodeU64BE bits, rest) := by
    rw [<- encodeU64BE_length bits]
    exact readBytes_append (encodeU64BE bits) rest (encodeU64BE_lt_256 bits)
  rw [hrb]
  simp only [Except.map, Except.ok.injEq, Prod.mk.injEq, and_true]
  rw [encodeU64BE_eq]
  simp only [List.foldl_cons, List.foldl_nil]
  omega

private theorem u64be_roundtrip_nat (b7 b6 b5 b4 b3 b2 b1 b0 : Nat)
    (h7 : b7 < 256) (h6 : b6 < 256) (h5 : b5 < 256) (h4 : b4 < 256)
    (h3 : b3 < 256) (h2 : b2 < 256) (h1 : b1 < 256) (h0 : b0 < 256) :
    let v := (((((((0 * 256 + b7) * 256 + b6) * 256 + b5) * 256 + b4) * 256 + b3) * 256 + b2) * 256 + b1) * 256 + b0
    v < 2 ^ 64 /\
    [b7, b6, b5, b4, b3, b2, b1, b0] =
      [ (v / 2 ^ 56) % 256, (v / 2 ^ 48) % 256,
        (v / 2 ^ 40) % 256, (v / 2 ^ 32) % 256,
        (v / 2 ^ 24) % 256, (v / 2 ^ 16) % 256,
        (v / 2 ^ 8) % 256, v % 256 ] := by
  refine And.intro (by omega) ?_
  simp only [List.cons.injEq, and_true]
  exact And.intro (by omega) (And.intro (by omega) (And.intro (by omega)
    (And.intro (by omega) (And.intro (by omega) (And.intro (by omega)
      (And.intro (by omega) (by omega)))))))

public theorem decodeU64BE_sound (bits : Nat) (bs rest : List Byte)
    (h : decodeU64BE bs = .ok (bits, rest)) :
    bits < 2 ^ 64 /\ bs = encodeU64BE bits ++ rest := by
  unfold decodeU64BE at h
  cases (map_eq_ok_iff _ _ _).mp h with
  | intro p hp =>
    have hs := readBytes_sound 8 bs p.1 p.2 hp.1
    have hp2 := hp.2; simp only [Prod.mk.injEq] at hp2
    have h1 := hp2.1
    have h2 := hp2.2
    match hpl : p.1 with
    | [b7, b6, b5, b4, b3, b2, b1, b0] =>
      rw [hpl] at h1 hs
      simp only [List.foldl_cons, List.foldl_nil] at h1
      have h7 : (b7 : Nat) < 256 := hs.2.2 b7 (List.Mem.head _)
      have h6 : (b6 : Nat) < 256 := hs.2.2 b6 (List.Mem.tail _ (List.Mem.head _))
      have h5 : (b5 : Nat) < 256 := hs.2.2 b5 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      have h4 : (b4 : Nat) < 256 := hs.2.2 b4 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      have h3 : (b3 : Nat) < 256 := hs.2.2 b3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
      have h2b : (b2 : Nat) < 256 := hs.2.2 b2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
      have h1b : (b1 : Nat) < 256 := hs.2.2 b1 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
      have h0 : (b0 : Nat) < 256 := hs.2.2 b0 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))
      have hu := u64be_roundtrip_nat b7 b6 b5 b4 b3 b2 b1 b0 h7 h6 h5 h4 h3 h2b h1b h0
      rw [<- h1, <- h2]
      refine And.intro hu.1 ?_
      rw [hs.1, encodeU64BE_eq]
      exact congrArg (fun l => l ++ p.2) hu.2
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
    | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      rw [hpl] at hs; simp at hs

public theorem utf8_lt_256 (cs : List Char) (b : Byte) (hb : List.Mem b (utf8 cs)) : b < 256 := by
  have hb' : Membership.mem ((cs.flatMap String.utf8EncodeChar).map UInt8.toNat) b := hb
  rw [List.mem_map] at hb'
  cases hb' with | intro u hu => rw [<- hu.2]; exact u.toNat_lt

private theorem toBytes?_utf8 (cs : List Char) :
    toBytes? (utf8 cs) = some (cs.flatMap String.utf8EncodeChar) := by
  unfold toBytes?
  have hall : (utf8 cs).all (fun b => decide (b < 256)) = true :=
    List.all_eq_true.mpr (fun b hb => decide_eq_true (utf8_lt_256 cs b hb))
  simp only [hall, ite_true]
  unfold utf8
  simp [List.map_map, Function.comp_def, UInt8.ofNat_toNat]

public theorem decodeUtf8_utf8 (cs : List Char) : decodeUtf8 (utf8 cs) = some cs := by
  unfold decodeUtf8
  rw [toBytes?_utf8]
  have h1 : (cs.flatMap String.utf8EncodeChar).toByteArray = (String.ofList cs).toByteArray := by
    rw [String.toByteArray_ofList]; rfl
  have h2 : String.fromUTF8? (String.ofList cs).toByteArray = some (String.ofList cs) := by
    unfold String.fromUTF8?
    simp only [(String.ofList cs).isValidUTF8, dite_true]
    rfl
  simp only [Option.bind_some, h1, h2, Option.map_some, String.toList_ofList]

public theorem decodeUtf8_sound (bs : List Byte) (cs : List Char) (h : decodeUtf8 bs = some cs) :
    bs = utf8 cs := by
  unfold decodeUtf8 toBytes? at h
  by_cases hall : bs.all (fun b => decide (b < 256)) = true
  { simp only [hall, ite_true, Option.bind_some, Option.map_eq_some_iff] at h
    cases h with
    | intro s hs =>
      rw [<- hs.2]
      have hfs := hs.1
      unfold String.fromUTF8? at hfs
      split at hfs
      { simp only [Option.some.injEq] at hfs
        have hba : s.toByteArray = (bs.map UInt8.ofNat).toByteArray := by
          rw [<- hfs]; exact ByteArray.ext rfl
        have he : (s.toList.flatMap String.utf8EncodeChar).toByteArray = s.toByteArray := by
          have ht := String.toByteArray_ofList (l := s.toList)
          rw [String.ofList_toList] at ht; exact ht.symm
        have hl : bs.map UInt8.ofNat = s.toList.flatMap String.utf8EncodeChar :=
          List.toByteArray_inj.mp (hba.symm.trans he.symm)
        unfold utf8; rw [<- hl, List.map_map]
        have hlt : forall b, List.Mem b bs -> b < 256 :=
          fun b hb => of_decide_eq_true (List.all_eq_true.mp hall b hb)
        conv_lhs => rw [<- List.map_id bs]
        apply List.map_congr_left
        intro b hbm; simp [Nat.mod_eq_of_lt (hlt b hbm)] }
      { cases hfs } }
  { simp [hall] at h }

public theorem encodeByteSeq_lt_256 (xs : List UInt8) (b : Byte)
    (hb : List.Mem b (encodeByteSeq xs)) : b < 256 := by
  have hb' : Membership.mem (encodeNat xs.length ++ xs.map UInt8.toNat) b := hb
  rw [List.mem_append] at hb'
  cases hb' with
  | inl h1 => exact encodeNat_lt_256 xs.length b h1
  | inr h2 =>
    rw [List.mem_map] at h2
    cases h2 with | intro u hu => rw [<- hu.2]; exact u.toNat_lt

public theorem decodeByteSeq_encode (field : LimitField) (limit : Nat) (xs : List UInt8)
    (rest : List Byte) :
    decodeByteSeq field limit (encodeByteSeq xs ++ rest) =
      if xs.length <= limit then .ok (xs, rest) else .error (.resourceLimit field) := by
  unfold decodeByteSeq encodeByteSeq
  rw [List.append_assoc, readSize_encodeNat]
  by_cases hle : xs.length <= limit
  { simp only [hle, ite_true, Except.bind]
    have hlt : forall b, List.Mem b (xs.map UInt8.toNat) -> b < 256 := by
      intro b hb
      have hb' : Membership.mem (xs.map UInt8.toNat) b := hb
      rw [List.mem_map] at hb'
      cases hb' with | intro u hu => rw [<- hu.2]; exact u.toNat_lt
    have hrb : readBytes xs.length (xs.map UInt8.toNat ++ rest) =
        .ok (xs.map UInt8.toNat, rest) := by
      have hl : (xs.map UInt8.toNat).length = xs.length := List.length_map _
      rw [<- hl]; exact readBytes_append (xs.map UInt8.toNat) rest hlt
    rw [hrb]
    simp [Except.map, List.map_map, Function.comp_def, UInt8.ofNat_toNat] }
  { simp [hle, Except.bind] }

public theorem decodeByteSeq_sound (field : LimitField) (limit : Nat) (xs : List UInt8)
    (bs rest : List Byte) (h : decodeByteSeq field limit bs = .ok (xs, rest)) :
    xs.length <= limit /\ bs = encodeByteSeq xs ++ rest := by
  unfold decodeByteSeq at h
  cases (bind_eq_ok_iff _ _ _).mp h with
  | intro pn h1 =>
    cases (map_eq_ok_iff _ _ _).mp h1.2 with
    | intro q h2 =>
      have hs1 := readSize_sound field limit pn.1 bs pn.2 h1.1
      have hs2 := readBytes_sound pn.1 pn.2 q.1 q.2 h2.1
      have hq2 := h2.2; simp only [Prod.mk.injEq] at hq2
      rw [<- hq2.1, <- hq2.2]
      refine And.intro (by rw [List.length_map, hs2.2.1]; exact hs1.1) ?_
      unfold encodeByteSeq
      rw [List.length_map, hs2.2.1, List.append_assoc]
      have hmap : (q.1.map UInt8.ofNat).map UInt8.toNat = q.1 := by
        rw [List.map_map]
        conv_rhs => rw [<- List.map_id q.1]
        apply List.map_congr_left
        intro b hb; simp [Nat.mod_eq_of_lt (hs2.2.2 b hb)]
      rw [hmap, <- hs2.1]; exact hs1.2

public theorem decodeByteSeq_mono (field : LimitField) {l1 l2 : Nat} (hl : l1 <= l2)
    (bs : List Byte) :
    (forall p, decodeByteSeq field l1 bs = .ok p -> decodeByteSeq field l2 bs = .ok p) /\
    (decodeByteSeq field l1 bs = .error .invalid -> decodeByteSeq field l2 bs = .error .invalid) := by
  have hm := readSize_mono field hl bs
  unfold decodeByteSeq
  cases hr : readSize field l1 bs with
  | error _ =>
    refine And.intro (fun _ h => by simp [Except.bind] at h) (fun h => ?_)
    simp only [Except.bind, Except.error.injEq] at h; rw [h] at hr; rw [hm.2 hr]; rfl
  | ok pn => rw [hm.1 pn hr]; exact And.intro (fun _ h => h) id

public theorem Ident.ext {x y : Ident} (h : x.name = y.name) : x = y := by
  cases x; cases y; cases h; rfl

public theorem ident_bytes_lt_256 (x : Ident) (b : Byte) (hb : List.Mem b x.bytes) : b < 256 :=
  utf8_lt_256 x.name.toList b hb

public theorem ident_bytes_ne_nil (x : Ident) : Ne x.bytes.length 0 := by
  have hv := x.valid
  unfold validIdent at hv
  cases hl : x.name.toList with
  | nil => rw [hl] at hv; cases hv
  | cons c cs =>
    unfold Ident.bytes utf8; rw [hl]
    simp only [List.flatMap_cons, List.map_append, List.length_append, List.length_map,
      String.length_utf8EncodeChar]
    have hpos : 0 < c.utf8Size := by
      unfold Char.utf8Size; dsimp only
      split <;> [decide; split <;> [decide; split <;> decide]]
    omega

public theorem encodeIdent_lt_256 (x : Ident) (b : Byte) (hb : List.Mem b (encodeIdent x)) :
    b < 256 := by
  have hb' : Membership.mem (encodeNat x.bytes.length ++ x.bytes) b := hb
  rw [List.mem_append] at hb'
  cases hb' with
  | inl h1 => exact encodeNat_lt_256 x.bytes.length b h1
  | inr h2 => exact ident_bytes_lt_256 x b h2

public theorem decodeIdent_encode (field : LimitField) (limit : Nat) (x : Ident)
    (rest : List Byte) :
    decodeIdent field limit (encodeIdent x ++ rest) =
      if x.bytes.length <= limit then .ok (x, rest) else .error (.resourceLimit field) := by
  unfold decodeIdent encodeIdent
  rw [List.append_assoc, readSize_encodeNat]
  by_cases hle : x.bytes.length <= limit
  { simp only [hle, ite_true, Except.bind]
    rw [need_pos (bne_iff_ne.mpr (ident_bytes_ne_nil x))]
    dsimp only
    rw [readBytes_append x.bytes rest (ident_bytes_lt_256 x)]
    dsimp only
    unfold Ident.bytes
    rw [decodeUtf8_utf8]
    have hvalid : validIdent (String.ofList x.name.toList) = true := by
      rw [String.ofList_toList]; exact x.valid
    simp only [hvalid, dite_true]
    congr 1
    exact Prod.ext (Ident.ext (String.ofList_toList)) rfl }
  { simp [hle, Except.bind] }

public theorem decodeIdent_sound (field : LimitField) (limit : Nat) (x : Ident)
    (bs rest : List Byte) (h : decodeIdent field limit bs = .ok (x, rest)) :
    x.bytes.length <= limit /\ bs = encodeIdent x ++ rest := by
  unfold decodeIdent at h
  cases (bind_eq_ok_iff _ _ _).mp h with
  | intro p h1 =>
    cases (bind_eq_ok_iff _ _ _).mp h1.2 with
    | intro _ h2 =>
      cases (bind_eq_ok_iff _ _ _).mp h2.2 with
      | intro q h3 =>
        have hq3 := h3.2
        cases hu : decodeUtf8 q.1 with
        | none => rw [hu] at hq3; cases hq3
        | some cs =>
          rw [hu] at hq3
          by_cases hv : validIdent (String.ofList cs) = true
          { simp only [hv, dite_true, Except.ok.injEq, Prod.mk.injEq] at hq3
            have hs1 := readSize_sound field limit p.1 bs p.2 h1.1
            have hs2 := readBytes_sound p.1 p.2 q.1 q.2 h3.1
            have hq : q.1 = utf8 cs := decodeUtf8_sound q.1 cs hu
            rw [<- hq3.1, <- hq3.2]
            have hbytes : (Ident.mk (String.ofList cs) hv).bytes = q.1 := by
              unfold Ident.bytes; rw [String.toList_ofList, hq]
            refine And.intro (by rw [hbytes, hs2.2.1]; exact hs1.1) ?_
            unfold encodeIdent; rw [hbytes, hs2.2.1, List.append_assoc, <- hs2.1]; exact hs1.2 }
          { simp [hv] at hq3 }

public theorem decodeIdent_mono (field : LimitField) {l1 l2 : Nat} (hl : l1 <= l2)
    (bs : List Byte) :
    (forall p, decodeIdent field l1 bs = .ok p -> decodeIdent field l2 bs = .ok p) /\
    (decodeIdent field l1 bs = .error .invalid -> decodeIdent field l2 bs = .error .invalid) := by
  have hm := readSize_mono field hl bs
  unfold decodeIdent
  cases hr : readSize field l1 bs with
  | error _ =>
    refine And.intro (fun _ h => by simp [Except.bind] at h) (fun h => ?_)
    simp only [Except.bind, Except.error.injEq] at h; rw [h] at hr; rw [hm.2 hr]; rfl
  | ok p => rw [hm.1 p hr]; exact And.intro (fun _ h => h) id

/-! ## Registered theorems -/

/-- Proves `Base255VarintCodec`. -/
public theorem base255VarintCodec : Base255VarintCodec := by
  refine And.intro encodeNat_lt_256
    (And.intro readCapped_encodeNat
      (And.intro readField_encodeNat
        (And.intro readCapped_sound
          (And.intro readField_sound
            (And.intro readDigits_nil
              (And.intro ?_ (And.intro ?_ (fun field _ _ bs hl => readSize_mono field hl bs))))))))
  { intro k cap rest
    have h0 : readDigits k (cap + 1) (0 :: sentinel :: rest) = .ok ([0], rest) := by
      have h := readDigits_append k [0] (cap + 1) rest (fun d hd => by cases hd with | head => decide | tail _ hm => cases hm)
      simpa using h
    unfold readCapped; rw [h0]; rfl }
  { intro k b rest hb
    have hne : Not (b = sentinel) := by
      intro heq; rw [heq] at hb; exact absurd hb (by decide)
    unfold readDigits; simp [hne, hb] }

/-- Proves `SignedIntAndFractionCodec`. -/
public theorem signedIntAndFractionCodec : SignedIntAndFractionCodec := by
  refine And.intro encodeInt_lt_256
    (And.intro (fun B z rest => decodeInt_encode B false z (fun h => by cases h) rest)
      (And.intro decodeInt_sound
        (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
          (And.intro decodeFraction_sound ?_)))))))
  { intro B nz rest
    have hrb : readNatBits B (sentinel :: rest) = .ok (0, rest) := by
      have h0 : sentinel :: rest = encodeNat 0 ++ rest := rfl
      rw [h0, readNatBits_encode]; simp
    unfold decodeInt; dsimp only
    rw [need_pos (Or.inr rfl : (1 : Byte) = 0 \/ (1 : Byte) = 1)]
    simp [Except.bind, hrb, need] }
  { intro B nz s rest hs
    have hns : Not (s = 0 \/ s = 1) := by
      intro hor; cases hor with
      | inl h0 => rw [h0] at hs; cases hs
      | inr h1 => rw [h1] at hs; exact absurd hs (by decide)
    unfold decodeInt; dsimp only; rw [need_neg hns]; rfl }
  { intro f
    exact And.intro f.reduced_reduce
      (And.intro f.toRat_reduce
        (And.intro (RawFraction.reduce_reduce f) (RawFraction.reduce_eq_self f))) }
  { intro B f rest hred
    exact decodeFraction_encode B false f hred (fun h => by cases h) rest }
  { intro B nz z rest hle hnz
    unfold decodeFraction
    rw [List.append_assoc, decodeInt_encode B nz z hnz]
    simp only [hle, ite_true, Except.bind, readNatBits_encode, Nat.size_zero, Nat.zero_le,
      Nat.lt_irrefl, dite_false] }

/-- Proves `Binary64U64AndIdentifierCodec`. -/
public theorem binary64U64AndIdentifierCodec : Binary64U64AndIdentifierCodec := by
  refine And.intro (fun bits => And.intro (encodeU64BE_length bits) (encodeU64BE_lt_256 bits))
    (And.intro (fun bits rest h => decodeU64BE_encode bits rest h)
      (And.intro decodeU64BE_sound
        (And.intro decodeUtf8_utf8
          (And.intro decodeUtf8_sound
            (And.intro decodeByteSeq_encode
              (And.intro decodeByteSeq_sound
                (And.intro decodeIdent_encode
                  (And.intro decodeIdent_sound ?_))))))))
  intro field limit rest
  unfold decodeIdent
  have h0 : sentinel :: rest = encodeNat 0 ++ rest := rfl
  rw [h0, readSize_encodeNat]
  simp [need, Except.bind]

end Kalyx.Proofs.Encoding.Primitives
