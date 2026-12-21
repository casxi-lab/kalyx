module

public import Kalyx.Statements.Binary64.Bits
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.Operations
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalar Part 1: proofs for bit patterns and comparisons

Proves `BitPatternDecoding` and `ComparisonsAndOrder` of
`Kalyx.Statements.Binary64.Bits`, and exports reusable bit-decoding and
comparison lemmas for downstream Part 1 proof modules.
-/

namespace Kalyx.Proofs.Binary64.Bits

open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.Operations

/-! ## IEEE 754 extended-real comparison lemmas -/

public theorem toEReal_of_toReal {F : Format} {a : Fp F} {x : Real} (h : a.toReal = some x) :
    a.toEReal = some (x : EReal) := by
  cases a with
  | zero _ =>
    rw [<- Option.some.inj h]
    simp [Fp.toEReal]
  | finite _ _ _ =>
    rw [<- Option.some.inj h]
    rfl
  | inf _ => simp [Fp.toReal] at h
  | nan => simp [Fp.toReal] at h

public theorem lt_iff_toReal {F : Format} {a b : Fp F} {x y : Real}
    (ha : a.toReal = some x) (hb : b.toReal = some y) : a.lt b <-> x < y := by
  unfold Fp.lt
  rw [toEReal_of_toReal ha, toEReal_of_toReal hb]
  simp

public theorem le_iff_toReal {F : Format} {a b : Fp F} {x y : Real}
    (ha : a.toReal = some x) (hb : b.toReal = some y) : a.le b <-> x <= y := by
  unfold Fp.le
  rw [toEReal_of_toReal ha, toEReal_of_toReal hb]
  simp

public theorem nan_unordered {F : Format} (a : Fp F) :
    Not (a.lt .nan) /\ Not ((Fp.nan : Fp F).lt a) /\
      Not (a.le .nan) /\ Not ((Fp.nan : Fp F).le a) := by
  simp [Fp.lt, Fp.le, Fp.toEReal]

public theorem zeros_equal (F : Format) :
    (Fp.zero true : Fp F).le (.zero false) /\ (Fp.zero false : Fp F).le (.zero true) /\
      Not ((Fp.zero true : Fp F).lt (.zero false)) /\ Not ((Fp.zero false : Fp F).lt (.zero true)) := by
  simp [Fp.lt, Fp.le, Fp.toEReal]

public theorem toEReal_isSome {F : Format} {a : Fp F} (h : Ne a .nan) :
    a.toEReal.isSome = true := by
  cases a <;> simp_all [Fp.toEReal]

public theorem lt_trans {F : Format} {a b c : Fp F} (hab : a.lt b) (hbc : b.lt c) : a.lt c := by
  match hab, hbc with
  | Exists.intro u (Exists.intro v (And.intro hu (And.intro hv huv))),
    Exists.intro v' (Exists.intro w (And.intro hv' (And.intro hw hvw))) =>
    rw [hv] at hv'
    cases Option.some.inj hv'
    exact Exists.intro u (Exists.intro w (And.intro hu (And.intro hw (huv.trans hvw))))

public theorem lt_irrefl {F : Format} (a : Fp F) : Not (a.lt a) := by
  intro h
  match h with
  | Exists.intro u (Exists.intro v (And.intro hu (And.intro hv huv))) =>
    rw [hu] at hv
    cases Option.some.inj hv
    exact (lt_self_iff_false u).1 huv

public theorem toEReal_neg {F : Format} (a : Fp F) :
    a.neg.toEReal = a.toEReal.map (fun u => -u) := by
  cases a with
  | zero _ => simp [Fp.neg, Fp.toEReal]
  | finite _ _ _ => simp [Fp.neg, Fp.toEReal]
  | inf n => cases n <;> simp [Fp.neg, Fp.toEReal]
  | nan => rfl

public theorem neg_lt_neg_iff {F : Format} {a b : Fp F} : a.neg.lt b.neg <-> b.lt a := by
  unfold Fp.lt
  rw [toEReal_neg, toEReal_neg]
  constructor
  . intro h
    match h with
    | Exists.intro u (Exists.intro v (And.intro hu (And.intro hv huv))) =>
      match Option.map_eq_some_iff.1 hu, Option.map_eq_some_iff.1 hv with
      | Exists.intro u' (And.intro hu' hu'eq), Exists.intro v' (And.intro hv' hv'eq) =>
        subst hu'eq hv'eq
        exact Exists.intro v' (Exists.intro u'
          (And.intro hv' (And.intro hu' (EReal.neg_lt_neg_iff.1 huv))))
  . intro h
    match h with
    | Exists.intro u (Exists.intro v (And.intro hu (And.intro hv huv))) =>
      exact Exists.intro (-v) (Exists.intro (-u)
        (And.intro (by simp [hv]) (And.intro (by simp [hu]) (EReal.neg_lt_neg_iff.2 huv))))

public theorem eq_of_toReal {F : Format} {a b : Fp F} {x : Real}
    (ha : a.toReal = some x) (hb : b.toReal = some x) (h0 : Ne x 0) : a = b := by
  cases a with
  | zero _ =>
    have hx : (0 : Real) = x := Option.some.inj ha
    exact absurd hx.symm h0
  | finite y _ _ =>
    have hy : y = x := Option.some.inj ha
    subst hy
    cases b with
    | zero _ =>
      have hx : (0 : Real) = y := Option.some.inj hb
      exact absurd hx.symm h0
    | finite z _ _ =>
      have hz : z = y := Option.some.inj hb
      subst hz
      rfl
    | inf _ => simp [Fp.toReal] at hb
    | nan => simp [Fp.toReal] at hb
  | inf _ => simp [Fp.toReal] at ha
  | nan => simp [Fp.toReal] at ha

public theorem zero_of_toReal {F : Format} {a : Fp F} (h : a.toReal = some 0) :
    exists n : Bool, a = .zero n := by
  cases a with
  | zero n => exact Exists.intro n rfl
  | finite _ _ h0 => exact absurd (Option.some.inj h) h0
  | inf _ => simp [Fp.toReal] at h
  | nan => simp [Fp.toReal] at h

/-! ## Bit-pattern field and decoding lemmas -/

public theorem expField_lt (w : BitVec 64) : expField w < 2048 := by
  unfold expField
  omega

public theorem fracField_lt (w : BitVec 64) : fracField w < 2 ^ 52 := by
  unfold fracField
  omega

private theorem signBit_iff (w : BitVec 64) : signBit w = true <-> 2 ^ 63 <= w.toNat := by
  unfold signBit
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have := w.isLt
  simp only [decide_eq_true_eq]
  omega

private theorem magField_eq (w : BitVec 64) :
    magField w = expField w * 2 ^ 52 + fracField w := by
  unfold magField expField fracField
  omega

private theorem fieldValue_zero : fieldValue 0 0 = 0 := by
  simp [fieldValue]

private theorem fieldValue_pos {e f : Nat} (h : Not (e = 0 /\ f = 0)) : 0 < fieldValue e f := by
  unfold fieldValue
  split_ifs with he
  . have hf : Ne f 0 := fun h0 => h (And.intro he h0)
    have hfpos : (0 : Real) < f := by exact_mod_cast Nat.pos_of_ne_zero hf
    exact mul_pos hfpos (zpow_pos (by norm_num) _)
  . have hmpos : (0 : Real) < ((2 ^ 52 + f : Nat) : Real) := by
      exact_mod_cast (show 0 < 2 ^ 52 + f by omega)
    exact mul_pos hmpos (zpow_pos (by norm_num) _)

public theorem ofBits_nan_iff (w : BitVec 64) :
    ofBits w = .nan <-> expField w = 2047 /\ Ne (fracField w) 0 := by
  have he := expField_lt w
  have hf := fracField_lt w
  unfold ofBits ofFields
  split_ifs with h1 h2 h3 h4 <;> simp_all
  omega

public theorem ofBits_inf_iff (w : BitVec 64) (s : Bool) :
    ofBits w = .inf s <-> expField w = 2047 /\ fracField w = 0 /\ signBit w = s := by
  unfold ofBits ofFields
  by_cases h1 : expField w = 2047
  . rw [ite_eq_left h1]
    by_cases h2 : fracField w = 0
    . rw [ite_eq_left h2]
      simp [h1, h2]
    . rw [ite_eq_right h2]
      simp [h2]
  . rw [ite_eq_right h1]
    split_ifs <;> simp [h1]

public theorem ofBits_zero_iff (w : BitVec 64) (s : Bool) :
    ofBits w = .zero s <-> expField w = 0 /\ fracField w = 0 /\ signBit w = s := by
  unfold ofBits ofFields
  by_cases h1 : expField w = 2047
  . rw [ite_eq_left h1]
    split_ifs <;> simp [h1]
  . rw [ite_eq_right h1]
    by_cases h0 : expField w = 0 /\ fracField w = 0
    . rw [dite_eq_left h0]
      simp [h0]
    . rw [dite_eq_right h0]
      split_ifs <;> simp_all

public theorem ofBits_toReal (w : BitVec 64) (h : expField w < 2047) :
    (ofBits w).toReal =
      some (if signBit w then -fieldValue (expField w) (fracField w)
        else fieldValue (expField w) (fracField w)) := by
  unfold ofBits ofFields
  rw [ite_eq_right h.ne]
  by_cases h0 : expField w = 0 /\ fracField w = 0
  . rw [dite_eq_left h0, h0.1, h0.2, fieldValue_zero]
    cases signBit w <;> simp [Fp.toReal]
  . rw [dite_eq_right h0, dite_eq_left (And.intro h (fracField_lt w))]
    rfl

private theorem xor_mod (n : Nat) : (n ^^^ 2 ^ 63) % 2 ^ 52 = n % 2 ^ 52 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hi : i < 52
  . have : Not (63 = i) := by omega
    simp [hi, this]
  . simp [hi]

private theorem xor_div (n : Nat) : (n ^^^ 2 ^ 63) / 2 ^ 52 % 2 ^ 11 = n / 2 ^ 52 % 2 ^ 11 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hi : i < 11
  . have : Not (63 = i + 52) := by omega
    simp [hi, this]
  . simp [hi]

private theorem ofFields_not (s : Bool) (e f : Nat) : ofFields (!s) e f = (ofFields s e f).neg := by
  unfold ofFields
  by_cases h1 : e = 2047
  . rw [ite_eq_left h1, ite_eq_left h1]
    split_ifs <;> rfl
  . rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h0 : e = 0 /\ f = 0
    . rw [dite_eq_left h0, dite_eq_left h0]
      rfl
    . rw [dite_eq_right h0, dite_eq_right h0]
      by_cases h : e < 2047 /\ f < 2 ^ 52
      . rw [dite_eq_left h, dite_eq_left h]
        cases s <;> simp [Fp.neg]
      . rw [dite_eq_right h, dite_eq_right h]
        rfl

public theorem ofBits_neg (w : BitVec 64) : ofBits (negateBits w) = (ofBits w).neg := by
  have ht : (negateBits w).toNat = w.toNat ^^^ 2 ^ 63 := by
    unfold negateBits
    rw [BitVec.toNat_xor]
    rfl
  unfold ofBits signBit expField fracField
  rw [ht, xor_mod, xor_div, Nat.testBit_xor, Nat.testBit_two_pow_self, Bool.xor_true]
  exact ofFields_not _ _ _

private theorem pattern_eq (w : BitVec 64) :
    w.toNat = (if signBit w then 2 ^ 63 else 0) + expField w * 2 ^ 52 + fracField w := by
  have hs := signBit_iff w
  have := w.isLt
  unfold expField fracField at *
  by_cases h : signBit w = true
  . rw [ite_eq_left h]
    have := hs.1 h
    omega
  . rw [ite_eq_right h]
    have : w.toNat < 2 ^ 63 := by
      by_contra hc
      exact h (hs.2 (not_lt.1 hc))
    omega

private theorem fields_ofNat {s : Bool} {e f : Nat} (he : e < 2048) (hf : f < 2 ^ 52) :
    signBit (BitVec.ofNat 64 ((if s then 2 ^ 63 else 0) + e * 2 ^ 52 + f)) = s /\
      expField (BitVec.ofNat 64 ((if s then 2 ^ 63 else 0) + e * 2 ^ 52 + f)) = e /\
      fracField (BitVec.ofNat 64 ((if s then 2 ^ 63 else 0) + e * 2 ^ 52 + f)) = f := by
  have hlt : (if s then 2 ^ 63 else 0) + e * 2 ^ 52 + f < 2 ^ 64 := by
    cases s <;> simp <;> omega
  have hval : (BitVec.ofNat 64 ((if s then 2 ^ 63 else 0) + e * 2 ^ 52 + f)).toNat =
      (if s then 2 ^ 63 else 0) + e * 2 ^ 52 + f := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hlt
  refine And.intro ?_ (And.intro ?_ ?_)
  . cases s
    . by_contra hc
      have h1 : signBit (BitVec.ofNat 64 ((if false then 2 ^ 63 else 0) + e * 2 ^ 52 + f)) = true := by
        cases hsb : signBit (BitVec.ofNat 64 ((if false then 2 ^ 63 else 0) + e * 2 ^ 52 + f))
        . exact absurd hsb hc
        . rfl
      have h2 := (signBit_iff _).1 h1
      rw [hval] at h2
      simp at h2
      omega
    . exact (signBit_iff _).2 (by rw [hval]; simp; omega)
  . unfold expField
    rw [hval]
    cases s <;> simp <;> omega
  . unfold fracField
    rw [hval]
    cases s <;> simp <;> omega

private theorem ofBits_ofNat {s : Bool} {e f : Nat} (he : e < 2048) (hf : f < 2 ^ 52) :
    ofBits (BitVec.ofNat 64 ((if s then 2 ^ 63 else 0) + e * 2 ^ 52 + f)) = ofFields s e f := by
  have h := fields_ofNat (s := s) he hf
  unfold ofBits
  rw [h.1, h.2.1, h.2.2]

private theorem fieldValue_subnormal_lt {f : Nat} (hf : f < 2 ^ 52) :
    fieldValue 0 f < (2 : Real) ^ (-1022 : Int) := by
  have h : (2 : Real) ^ (-1022 : Int) = 2 ^ 52 * (2 : Real) ^ (-1074 : Int) := by
    rw [show (-1022 : Int) = 52 + (-1074) by norm_num, two_zpow_add]
    norm_num
  rw [h]
  simp only [fieldValue, ite_true]
  have : (f : Real) < 2 ^ 52 := by exact_mod_cast hf
  have := zpow_pos (show (0 : Real) < 2 by norm_num) (-1074)
  nlinarith

private theorem fieldValue_normal_bounds {e f : Nat} (he : Ne e 0) (hf : f < 2 ^ 52) :
    (2 : Real) ^ ((e : Int) - 1023) <= fieldValue e f /\
      fieldValue e f < (2 : Real) ^ ((e : Int) - 1023 + 1) := by
  have h1 : (2 : Real) ^ ((e : Int) - 1023) = 2 ^ 52 * (2 : Real) ^ ((e : Int) - 1075) := by
    rw [show (e : Int) - 1023 = 52 + ((e : Int) - 1075) by ring, two_zpow_add]
    norm_num
  have h2 : (2 : Real) ^ ((e : Int) - 1023 + 1) = 2 ^ 53 * (2 : Real) ^ ((e : Int) - 1075) := by
    rw [show (e : Int) - 1023 + 1 = 53 + ((e : Int) - 1075) by ring, two_zpow_add]
    norm_num
  rw [h1, h2]
  simp only [fieldValue, ite_eq_right (fun hc => absurd hc he)]
  have : (f : Real) < 2 ^ 52 := by exact_mod_cast hf
  have := zpow_pos (show (0 : Real) < 2 by norm_num) ((e : Int) - 1075)
  push_cast
  constructor <;> nlinarith

private theorem fieldValue_inj {e1 f1 e2 f2 : Nat} (hf1 : f1 < 2 ^ 52) (hf2 : f2 < 2 ^ 52)
    (h : fieldValue e1 f1 = fieldValue e2 f2) : e1 = e2 /\ f1 = f2 := by
  have hlow : forall e : Nat, Ne e 0 -> (2 : Real) ^ (-1022 : Int) <= 2 ^ ((e : Int) - 1023) :=
    fun e he => two_zpow_le_two_zpow (by omega)
  by_cases h1 : e1 = 0 <;> by_cases h2 : e2 = 0
  . subst h1 h2
    simp only [fieldValue, ite_true] at h
    have := mul_right_cancel_pos (zpow_pos (show (0 : Real) < 2 by norm_num) (-1074)) h
    exact And.intro rfl (by exact_mod_cast this)
  . subst h1
    have := fieldValue_subnormal_lt hf1
    have := (fieldValue_normal_bounds h2 hf2).1
    linarith [hlow e2 h2]
  . subst h2
    have := fieldValue_subnormal_lt hf2
    have := (fieldValue_normal_bounds h1 hf1).1
    linarith [hlow e1 h1]
  . have hb1 := fieldValue_normal_bounds h1 hf1
    have hb2 := fieldValue_normal_bounds h2 hf2
    have l1 := log_eq_of_bounds hb1.1 hb1.2
    have l2 := log_eq_of_bounds hb2.1 hb2.2
    rw [h] at l1
    have he : e1 = e2 := by
      have : (e1 : Int) - 1023 = (e2 : Int) - 1023 := l1.symm.trans l2
      omega
    subst he
    simp only [fieldValue, ite_eq_right (fun hc => absurd hc h1)] at h
    have := mul_right_cancel_pos (zpow_pos (show (0 : Real) < 2 by norm_num) ((e1 : Int) - 1075)) h
    have : (2 ^ 52 + f1 : Nat) = 2 ^ 52 + f2 := by exact_mod_cast this
    exact And.intro rfl (by omega)

private theorem exists_fields {y : Real} (hy : binary64.repr y) (hpos : 0 < y) :
    exists e f, e < 2047 /\ f < 2 ^ 52 /\ fieldValue e f = y := by
  have b64_p : binary64.p = 53 := rfl
  have b64_qmin : binary64.qmin = -1074 := rfl
  by_cases hsub : y < (2 : Real) ^ (-1022 : Int)
  . match (mem_repr_iff binary64).1 hy with
    | Exists.intro m (Exists.intro q (And.intro _ (And.intro hq1 (And.intro _ hmq)))) =>
      rw [b64_qmin] at hq1
      have hq : q = (q + 1074).toNat + (-1074 : Int) := by omega
      set N : Int := m * 2 ^ (q + 1074).toNat with hN
      have hval : (m : Real) * (2 : Real) ^ q = (N : Real) * (2 : Real) ^ (-1074 : Int) := by
        rw [hN]
        push_cast
        rw [mul_assoc, <- zpow_natCast, <- two_zpow_add]
        congr 2
      rw [hmq, hval] at hpos hsub
      rw [hmq, hval]
      have hc := zpow_pos (show (0 : Real) < 2 by norm_num) (-1074 : Int)
      have hN0 : (0 : Real) < N := pos_of_mul_pos_left hpos hc.le
      have h52 : (2 : Real) ^ (-1022 : Int) = 2 ^ 52 * (2 : Real) ^ (-1074 : Int) := by
        rw [show (-1022 : Int) = 52 + (-1074) by norm_num, two_zpow_add]
        norm_num
      rw [h52] at hsub
      have hNlt : (N : Real) < 2 ^ 52 := lt_of_mul_lt_mul_right hsub hc.le
      have hN0' : 0 < N := by exact_mod_cast hN0
      have hNlt' : N < 2 ^ 52 := by exact_mod_cast hNlt
      refine Exists.intro 0 (Exists.intro N.toNat (And.intro (by norm_num) (And.intro (by omega) ?_)))
      simp only [fieldValue, ite_true]
      congr 1
      have : ((N.toNat : Int) : Real) = (N : Real) := by rw [Int.toNat_of_nonneg hN0'.le]
      exact_mod_cast this
  . have habs : |y| = y := abs_of_pos hpos
    set k := Int.log 2 y with hk
    have hk1 : (2 : Real) ^ k <= y := by
      have := two_zpow_log_le hpos.ne'
      rwa [habs] at this
    have hk2 : y < (2 : Real) ^ (k + 1) := by
      have := abs_lt_two_zpow_log_succ y
      rwa [habs] at this
    have hkmin : -1022 <= k :=
      (Int.zpow_le_iff_le_log (b := 2) (by norm_num) hpos).1 (by simpa using not_lt.1 hsub)
    have hkmax : k <= 1023 := by
      have hlt : y < (2 : Real) ^ (binary64.emax + 1) :=
        (le_maxFinite binary64 hy).trans_lt (maxFinite_lt binary64)
      have := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) hpos (x := binary64.emax + 1)).1
        (by simpa using hlt)
      have he : binary64.emax = 1023 := rfl
      omega
    match repr_multiple binary64 hy (k := k) (by rwa [habs]) with
    | Exists.intro n hn =>
      rw [b64_p] at hn
      have hq := zpow_pos (show (0 : Real) < 2 by norm_num) (k - ((53 : Nat) - 1 : Int))
      have hsplit1 : (2 : Real) ^ k = 2 ^ 52 * (2 : Real) ^ (k - ((53 : Nat) - 1 : Int)) := by
        rw [<- zpow_natCast, <- two_zpow_add]
        congr 1
        push_cast
        ring
      have hsplit2 : (2 : Real) ^ (k + 1) = 2 ^ 53 * (2 : Real) ^ (k - ((53 : Nat) - 1 : Int)) := by
        rw [<- zpow_natCast, <- two_zpow_add]
        congr 1
        push_cast
        ring
      rw [hn, hsplit1] at hk1
      rw [hn, hsplit2] at hk2
      have hn1 : (2 : Real) ^ 52 <= n := le_of_mul_le_mul_right hk1 hq
      have hn2 : (n : Real) < 2 ^ 53 := lt_of_mul_lt_mul_right hk2 hq.le
      have hn1' : 2 ^ 52 <= n := by exact_mod_cast hn1
      have hn2' : n < 2 ^ 53 := by exact_mod_cast hn2
      refine Exists.intro (k + 1023).toNat (Exists.intro (n - 2 ^ 52).toNat
        (And.intro (by omega) (And.intro (by omega) ?_)))
      have hne : Ne (k + 1023).toNat 0 := by omega
      simp only [fieldValue, ite_eq_right (fun hc => absurd hc hne)]
      rw [hn]
      congr 1
      . have : ((2 ^ 52 + (n - 2 ^ 52).toNat : Nat) : Int) = n := by push_cast; omega
        exact_mod_cast this
      . congr 1
        push_cast
        omega

public theorem ofBits_surjective : Function.Surjective ofBits := by
  intro d
  cases d with
  | nan =>
    refine Exists.intro (BitVec.ofNat 64 ((if false then 2 ^ 63 else 0) + 2047 * 2 ^ 52 + 1)) ?_
    rw [ofBits_ofNat (by norm_num) (by norm_num)]
    simp [ofFields]
  | inf s =>
    refine Exists.intro (BitVec.ofNat 64 ((if s then 2 ^ 63 else 0) + 2047 * 2 ^ 52 + 0)) ?_
    rw [ofBits_ofNat (by norm_num) (by norm_num)]
    simp [ofFields]
  | zero s =>
    refine Exists.intro (BitVec.ofNat 64 ((if s then 2 ^ 63 else 0) + 0 * 2 ^ 52 + 0)) ?_
    rw [ofBits_ofNat (by norm_num) (by norm_num)]
    simp [ofFields]
  | finite x hx h0 =>
    have habs_mem : binary64.repr |x| := by
      rcases lt_or_gt_of_ne h0 with hlt | hlt
      . rw [abs_of_neg hlt]; exact neg_mem binary64 hx
      . rw [abs_of_pos hlt]; exact hx
    match exists_fields habs_mem (abs_pos.2 h0) with
    | Exists.intro e (Exists.intro f (And.intro he (And.intro hf hv))) =>
      have hz : Not (e = 0 /\ f = 0) := by
        intro h0ef
        rw [h0ef.1, h0ef.2, fieldValue_zero] at hv
        exact h0 (abs_eq_zero.1 hv.symm)
      refine Exists.intro (BitVec.ofNat 64
        ((if open Classical in decide (x < 0) then 2 ^ 63 else 0) + e * 2 ^ 52 + f)) ?_
      rw [ofBits_ofNat (by omega) hf]
      unfold ofFields
      rw [ite_eq_right (by omega), dite_eq_right hz, dite_eq_left (And.intro he hf)]
      congr 1
      rcases lt_or_gt_of_ne h0 with hlt | hlt
      . simp [hlt, hv, abs_of_neg hlt]
      . simp [not_lt.2 hlt.le, hv, abs_of_pos hlt]

private theorem fields_of_finite {w : BitVec 64} {x : Real} {hx : binary64.repr x} {h0 : Ne x 0}
    (h : ofBits w = .finite x hx h0) :
    expField w < 2047 /\ Not (expField w = 0 /\ fracField w = 0) /\
      x = (if signBit w then -fieldValue (expField w) (fracField w)
        else fieldValue (expField w) (fracField w)) := by
  unfold ofBits ofFields at h
  by_cases h1 : expField w = 2047
  . rw [ite_eq_left h1] at h
    split_ifs at h
  rw [ite_eq_right h1] at h
  by_cases h3 : expField w = 0 /\ fracField w = 0
  . rw [dite_eq_left h3] at h
    cases h
  rw [dite_eq_right h3] at h
  by_cases h4 : expField w < 2047 /\ fracField w < 2 ^ 52
  . rw [dite_eq_left h4] at h
    cases h
    exact And.intro h4.1 (And.intro h3 rfl)
  . rw [dite_eq_right h4] at h
    cases h

public theorem ofBits_injective_of_ne_nan {v w : BitVec 64} (h : ofBits v = ofBits w)
    (hn : Ne (ofBits w) .nan) : v = w := by
  have hfields : signBit v = signBit w /\ expField v = expField w /\ fracField v = fracField w := by
    cases hd : ofBits w with
    | zero s =>
      rw [hd] at h
      have a := (ofBits_zero_iff v s).1 h
      have b := (ofBits_zero_iff w s).1 hd
      exact And.intro (a.2.2.trans b.2.2.symm)
        (And.intro (a.1.trans b.1.symm) (a.2.1.trans b.2.1.symm))
    | finite x hx h0 =>
      rw [hd] at h
      have a := fields_of_finite h
      have b := fields_of_finite hd
      have hpa := fieldValue_pos a.2.1
      have hpb := fieldValue_pos b.2.1
      have hs : signBit v = signBit w := by
        have ha3 := a.2.2
        have hb3 := b.2.2
        cases hsv : signBit v <;> cases hsw : signBit w <;> simp [hsv, hsw] at ha3 hb3 <;>
          first | rfl | (exfalso; linarith)
      have ha3 := a.2.2
      have hb3 := b.2.2
      rw [hs] at ha3
      have hval : fieldValue (expField v) (fracField v) = fieldValue (expField w) (fracField w) := by
        cases hsw : signBit w <;> simp [hsw] at ha3 hb3 <;> linarith
      have heq := fieldValue_inj (fracField_lt v) (fracField_lt w) hval
      exact And.intro hs heq
    | inf s =>
      rw [hd] at h
      have a := (ofBits_inf_iff v s).1 h
      have b := (ofBits_inf_iff w s).1 hd
      exact And.intro (a.2.2.trans b.2.2.symm)
        (And.intro (a.1.trans b.1.symm) (a.2.1.trans b.2.1.symm))
    | nan => exact absurd hd hn
  apply BitVec.eq_of_toNat_eq
  rw [pattern_eq v, pattern_eq w, hfields.1, hfields.2.1, hfields.2.2]

/-! ## Pure-integer classification, abs, and identity -/

public theorem isNanBits_iff (w : BitVec 64) : isNanBits w = true <-> ofBits w = .nan := by
  rw [ofBits_nan_iff]
  unfold isNanBits infMag
  rw [decide_eq_true_eq, magField_eq]
  have := expField_lt w
  have := fracField_lt w
  omega

public theorem isInfiniteBits_iff (w : BitVec 64) :
    isInfiniteBits w = true <-> exists s : Bool, ofBits w = .inf s := by
  unfold isInfiniteBits infMag
  rw [beq_iff_eq, magField_eq]
  have := expField_lt w
  have := fracField_lt w
  constructor
  . intro h
    refine Exists.intro (signBit w) ?_
    exact (ofBits_inf_iff w (signBit w)).2 (And.intro (by omega) (And.intro (by omega) rfl))
  . intro h
    match h with
    | Exists.intro s hs =>
      have h' := (ofBits_inf_iff w s).1 hs
      omega

public theorem isFiniteBits_iff (w : BitVec 64) :
    isFiniteBits w = true <-> (ofBits w).toReal.isSome = true := by
  unfold isFiniteBits infMag
  rw [decide_eq_true_eq, magField_eq]
  have he := expField_lt w
  have hf := fracField_lt w
  constructor
  . intro h
    rw [ofBits_toReal w (by omega)]
    rfl
  . intro h
    by_contra hc
    have h2047 : expField w = 2047 := by omega
    by_cases hfz : fracField w = 0
    . have hinf : ofBits w = .inf (signBit w) :=
        (ofBits_inf_iff w (signBit w)).2 (And.intro h2047 (And.intro hfz rfl))
      rw [hinf] at h
      simp [Fp.toReal] at h
    . have hnan : ofBits w = .nan := (ofBits_nan_iff w).2 (And.intro h2047 hfz)
      rw [hnan] at h
      simp [Fp.toReal] at h

public theorem isZeroBits_iff (w : BitVec 64) :
    isZeroBits w = true <-> exists s : Bool, ofBits w = .zero s := by
  unfold isZeroBits
  rw [beq_iff_eq, magField_eq]
  have := fracField_lt w
  constructor
  . intro h
    refine Exists.intro (signBit w) ?_
    exact (ofBits_zero_iff w (signBit w)).2 (And.intro (by omega) (And.intro (by omega) rfl))
  . intro h
    match h with
    | Exists.intro s hs =>
      have h' := (ofBits_zero_iff w s).1 hs
      omega

private theorem absBits_toNat (w : BitVec 64) : (absBits w).toNat = w.toNat % 2 ^ 63 := by
  unfold absBits magMask
  rw [BitVec.toNat_and]
  change w.toNat &&& (2 ^ 63 - 1) = w.toNat % 2 ^ 63
  exact Nat.and_two_pow_sub_one_eq_mod w.toNat 63

public theorem absBits_fields (w : BitVec 64) :
    signBit (absBits w) = false /\ expField (absBits w) = expField w /\
      fracField (absBits w) = fracField w := by
  have hnat := absBits_toNat w
  have hlt : (absBits w).toNat < 2 ^ 63 := by
    rw [hnat]
    exact Nat.mod_lt _ (by norm_num)
  refine And.intro ?_ (And.intro ?_ ?_)
  . unfold signBit
    exact Nat.testBit_lt_two_pow hlt
  . unfold expField
    rw [hnat]
    omega
  . unfold fracField
    rw [hnat]
    omega

public theorem absBits_toReal (w : BitVec 64) {x : Real} (h : (ofBits w).toReal = some x) :
    (ofBits (absBits w)).toReal = some |x| := by
  have hfin : isFiniteBits w = true := (isFiniteBits_iff w).2 (by rw [h]; rfl)
  unfold isFiniteBits infMag at hfin
  rw [decide_eq_true_eq, magField_eq] at hfin
  have he : expField w < 2047 := by have := fracField_lt w; omega
  have hw := ofBits_toReal w he
  rw [h] at hw
  have hx : x = (if signBit w then -fieldValue (expField w) (fracField w)
      else fieldValue (expField w) (fracField w)) := Option.some.inj hw
  have haf := absBits_fields w
  have ha := ofBits_toReal (absBits w) (by rw [haf.2.1]; exact he)
  rw [haf.1, haf.2.1, haf.2.2] at ha
  simp only [Bool.false_eq_true, ite_false] at ha
  rw [ha]
  congr 1
  rw [hx]
  have hnonneg : 0 <= fieldValue (expField w) (fracField w) := by
    by_cases h0 : expField w = 0 /\ fracField w = 0
    . rw [h0.1, h0.2, fieldValue_zero]
    . exact (fieldValue_pos h0).le
  cases signBit w with
  | false => simp [abs_of_nonneg hnonneg]
  | true => simp [abs_of_nonneg hnonneg]

public theorem identicalBits_iff (v w : BitVec 64) :
    identicalBits v w = true <-> ofBits v = ofBits w := by
  unfold identicalBits
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, isNanBits_iff]
  constructor
  . intro h
    cases h with
    | inl h1 => rw [h1.1, h1.2]
    | inr hvw => rw [hvw]
  . intro h
    by_cases hnan : ofBits w = .nan
    . exact Or.inl (And.intro (h.trans hnan) hnan)
    . exact Or.inr (ofBits_injective_of_ne_nan h hnan)

/-- Proves `BitPatternDecoding`. -/
public theorem bitPatternDecoding : BitPatternDecoding := by
  refine And.intro (fun w => And.intro (expField_lt w) (fracField_lt w))
    (And.intro (fun w => And.intro (ofBits_nan_iff w)
      (And.intro (ofBits_inf_iff w) (And.intro (ofBits_zero_iff w)
        (And.intro (ofBits_toReal w) (ofBits_neg w)))))
    (And.intro ofBits_surjective
    (And.intro (fun _ _ h hn => ofBits_injective_of_ne_nan h hn)
    (And.intro (fun w => ?_)
      identicalBits_iff))))
  have hmag := magField_eq w
  have he := expField_lt w
  have hf := fracField_lt w
  refine And.intro (isNanBits_iff w)
    (And.intro (isInfiniteBits_iff w)
    (And.intro (isFiniteBits_iff w)
    (And.intro (isZeroBits_iff w)
    (And.intro ?_
    (And.intro ?_
    (And.intro ?_
    (And.intro ?_
    (And.intro ?_
    (And.intro (absBits_fields w)
      (fun _ hx => absBits_toReal w hx))))))))))
  . unfold classifyBits isZeroBits minNormalMag infMag
    dsimp only
    split_ifs <;> simp_all
  . unfold classifyBits minNormalMag infMag
    dsimp only
    split_ifs <;> simp_all <;> omega
  . unfold classifyBits minNormalMag infMag
    dsimp only
    split_ifs <;> simp_all <;> omega
  . unfold classifyBits isInfiniteBits minNormalMag infMag
    dsimp only
    split_ifs <;> simp_all <;> omega
  . unfold classifyBits isNanBits minNormalMag infMag
    dsimp only
    split_ifs <;> simp_all <;> omega

/-! ## Sign-and-magnitude order and pure-integer comparisons -/

private noncomputable def posDatum (m : Nat) : Fp binary64 :=
  ofFields false (m / 2 ^ 52 % 2 ^ 11) (m % 2 ^ 52)

private theorem ofBits_eq_mag (w : BitVec 64) :
    ofBits w = if signBit w then (posDatum (magField w)).neg else posDatum (magField w) := by
  have he : expField w = magField w / 2 ^ 52 % 2 ^ 11 := by
    unfold expField magField
    omega
  have hf : fracField w = magField w % 2 ^ 52 := by
    unfold fracField magField
    omega
  unfold ofBits posDatum
  rw [he, hf]
  cases signBit w
  . rfl
  . rw [<- ofFields_not]
    rfl

private theorem posDatum_toReal {m : Nat} (hm : m < infMag) :
    (posDatum m).toReal = some (fieldValue (m / 2 ^ 52 % 2 ^ 11) (m % 2 ^ 52)) := by
  unfold infMag at hm
  have he : m / 2 ^ 52 % 2 ^ 11 < 2047 := by omega
  have hf : m % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  unfold posDatum ofFields
  rw [ite_eq_right he.ne]
  by_cases h0 : m / 2 ^ 52 % 2 ^ 11 = 0 /\ m % 2 ^ 52 = 0
  . rw [dite_eq_left h0, h0.1, h0.2, fieldValue_zero]
    rfl
  . rw [dite_eq_right h0, dite_eq_left (And.intro he hf)]
    rfl

private theorem fieldValue_lt_of_lex {e1 f1 e2 f2 : Nat}
    (hf1 : f1 < 2 ^ 52) (hf2 : f2 < 2 ^ 52) (h : e1 < e2 \/ (e1 = e2 /\ f1 < f2)) :
    fieldValue e1 f1 < fieldValue e2 f2 := by
  cases h with
  | inl he =>
    have he2 : Ne e2 0 := by omega
    have hb2 := (fieldValue_normal_bounds he2 hf2).1
    by_cases he1 : e1 = 0
    . subst he1
      have hb1 := fieldValue_subnormal_lt hf1
      have hpow : (2 : Real) ^ (-1022 : Int) <= (2 : Real) ^ ((e2 : Int) - 1023) :=
        two_zpow_le_two_zpow (by omega)
      linarith
    . have hb1 := (fieldValue_normal_bounds he1 hf1).2
      have hpow : (2 : Real) ^ ((e1 : Int) - 1023 + 1) <= (2 : Real) ^ ((e2 : Int) - 1023) :=
        two_zpow_le_two_zpow (by omega)
      linarith
  | inr h2 =>
    have heq : e1 = e2 := h2.1
    have hf : f1 < f2 := h2.2
    subst heq
    unfold fieldValue
    split_ifs with he0
    . have hf' : (f1 : Real) < (f2 : Real) := by exact_mod_cast hf
      exact mul_lt_mul_of_pos_right hf' (zpow_pos (by norm_num) _)
    . have hf' : ((2 ^ 52 + f1 : Nat) : Real) < ((2 ^ 52 + f2 : Nat) : Real) := by
        exact_mod_cast (show 2 ^ 52 + f1 < 2 ^ 52 + f2 by omega)
      exact mul_lt_mul_of_pos_right hf' (zpow_pos (by norm_num) _)

private theorem posDatum_lt {m m' : Nat} (hlt : m < m') (hm' : m' <= infMag) :
    (posDatum m).lt (posDatum m') := by
  have hm : m < infMag := lt_of_lt_of_le hlt hm'
  by_cases htop : m' = infMag
  . subst htop
    have hinf : posDatum infMag = .inf false := by
      unfold posDatum infMag ofFields
      simp
    rw [hinf]
    refine Exists.intro (fieldValue (m / 2 ^ 52 % 2 ^ 11) (m % 2 ^ 52) : EReal)
      (Exists.intro (Top.top : EReal)
        (And.intro (toEReal_of_toReal (posDatum_toReal hm))
          (And.intro rfl (EReal.coe_lt_top _))))
  . have hm'lt : m' < infMag := lt_of_le_of_ne hm' htop
    rw [lt_iff_toReal (posDatum_toReal hm) (posDatum_toReal hm'lt)]
    apply fieldValue_lt_of_lex (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
    unfold infMag at hm hm'lt
    omega

private theorem posDatum_lt_iff {m m' : Nat} (hm : m <= infMag) (hm' : m' <= infMag) :
    (posDatum m).lt (posDatum m') <-> m < m' := by
  refine Iff.intro (fun h => ?_) (fun h => posDatum_lt h hm')
  by_contra hc
  rcases eq_or_lt_of_le (not_lt.1 hc) with he | hl
  . subst he
    exact lt_irrefl _ h
  . exact lt_irrefl _ (lt_trans h (posDatum_lt hl hm))

private theorem posDatum_toEReal {m : Nat} (hm : m <= infMag) :
    exists u : EReal, (posDatum m).toEReal = some u /\ 0 <= u /\ (u = 0 <-> m = 0) := by
  by_cases htop : m = infMag
  . subst htop
    refine Exists.intro (Top.top : EReal)
      (And.intro (by simp [posDatum, infMag, ofFields, Fp.toEReal])
        (And.intro le_top (by simp [infMag])))
  . have hlt : m < infMag := lt_of_le_of_ne hm htop
    refine Exists.intro (fieldValue (m / 2 ^ 52 % 2 ^ 11) (m % 2 ^ 52) : EReal)
      (And.intro (toEReal_of_toReal (posDatum_toReal hlt)) (And.intro ?_ ?_))
    . have hnn : (0 : Real) <= fieldValue (m / 2 ^ 52 % 2 ^ 11) (m % 2 ^ 52) := by
        by_cases hz : m / 2 ^ 52 % 2 ^ 11 = 0 /\ m % 2 ^ 52 = 0
        . rw [hz.1, hz.2, fieldValue_zero]
        . exact (fieldValue_pos hz).le
      exact_mod_cast hnn
    . unfold infMag at hlt
      constructor
      . intro h
        by_contra hz
        have hz' : Not (m / 2 ^ 52 % 2 ^ 11 = 0 /\ m % 2 ^ 52 = 0) := by omega
        have hp := fieldValue_pos hz'
        have h0 : fieldValue (m / 2 ^ 52 % 2 ^ 11) (m % 2 ^ 52) = 0 := by exact_mod_cast h
        linarith
      . intro hm0
        subst hm0
        simp [fieldValue_zero]

public theorem ofBits_lt_iff {v w : BitVec 64}
    (hv : Ne (ofBits v) .nan) (hw : Ne (ofBits w) .nan) :
    (ofBits v).lt (ofBits w) <->
      (signBit v = false /\ signBit w = false /\ magField v < magField w) \/
        (signBit v = true /\ signBit w = true /\ magField w < magField v) \/
        (signBit v = true /\ signBit w = false /\ Not (magField v = 0 /\ magField w = 0)) := by
  have hmag : forall u : BitVec 64, Ne (ofBits u) .nan -> magField u <= infMag := by
    intro u hu
    by_contra hc
    apply hu
    rw [<- isNanBits_iff]
    unfold isNanBits
    rw [decide_eq_true_eq]
    omega
  have bv := hmag v hv
  have bw := hmag w hw
  rw [ofBits_eq_mag v, ofBits_eq_mag w]
  match posDatum_toEReal bv, posDatum_toEReal bw with
  | Exists.intro u1 (And.intro hu1 (And.intro hu1p hu1z)),
    Exists.intro u2 (And.intro hu2 (And.intro hu2p hu2z)) =>
    cases hsv : signBit v <;> cases hsw : signBit w <;>
      simp only [ite_true, ite_false, Bool.false_eq_true]
    . rw [posDatum_lt_iff bv bw]
      simp
    . refine (?_ : _ <-> False).trans (by simp)
      simp only [iff_false]
      intro hlt
      match hlt with
      | Exists.intro a (Exists.intro b (And.intro ha (And.intro hb hab))) =>
        rw [hu1] at ha
        rw [toEReal_neg, hu2] at hb
        cases Option.some.inj ha
        simp only [Option.map_some, Option.some.injEq] at hb
        subst hb
        have h2 : -u2 <= 0 := by simpa using EReal.neg_le_neg_iff.2 hu2p
        exact absurd hab (not_lt.2 (h2.trans hu1p))
    . refine (?_ : _ <-> Not (magField v = 0 /\ magField w = 0)).trans (by simp)
      constructor
      . intro hlt hz
        match hlt with
        | Exists.intro a (Exists.intro b (And.intro ha (And.intro hb hab))) =>
          rw [toEReal_neg, hu1] at ha
          rw [hu2] at hb
          simp only [Option.map_some, Option.some.injEq] at ha
          cases Option.some.inj hb
          subst ha
          rw [hu1z.2 hz.1, hu2z.2 hz.2] at hab
          simp at hab
      . intro hz
        refine Exists.intro (-u1) (Exists.intro u2
          (And.intro (by rw [toEReal_neg, hu1]; rfl) (And.intro hu2 ?_)))
        rcases lt_or_eq_of_le hu1p with h1 | h1
        . exact lt_of_lt_of_le (EReal.neg_lt_zero.2 h1) hu2p
        . rcases lt_or_eq_of_le hu2p with h2 | h2
          . rw [<- h1]
            simpa using h2
          . exact absurd (And.intro (hu1z.1 h1.symm) (hu2z.1 h2.symm)) hz
    . rw [neg_lt_neg_iff, posDatum_lt_iff bw bv]
      simp

public theorem lessBits_iff (v w : BitVec 64) :
    lessBits v w = true <-> (ofBits v).lt (ofBits w) := by
  unfold lessBits
  by_cases hnan : isNanBits v = true \/ isNanBits w = true
  . rcases hnan with hv | hw
    . have hvn : ofBits v = .nan := (isNanBits_iff v).1 hv
      rw [hv, hvn]
      simp [Fp.lt, Fp.toEReal]
    . have hwn : ofBits w = .nan := (isNanBits_iff w).1 hw
      rw [hw, hwn]
      simp [Fp.lt, Fp.toEReal]
  . have hv : Ne (ofBits v) .nan := fun hc => hnan (Or.inl ((isNanBits_iff v).2 hc))
    have hw : Ne (ofBits w) .nan := fun hc => hnan (Or.inr ((isNanBits_iff w).2 hc))
    have hvf : isNanBits v = false := Bool.eq_false_iff.2 (fun hc => hnan (Or.inl hc))
    have hwf : isNanBits w = false := Bool.eq_false_iff.2 (fun hc => hnan (Or.inr hc))
    rw [hvf, hwf, ofBits_lt_iff hv hw]
    cases signBit v <;> cases signBit w <;> simp
    tauto

public theorem equalBits_iff (v w : BitVec 64) :
    equalBits v w = true <->
      exists u : EReal, (ofBits v).toEReal = some u /\ (ofBits w).toEReal = some u := by
  unfold equalBits
  by_cases hnan : isNanBits v = true \/ isNanBits w = true
  . rcases hnan with hv | hw
    . have hvn : ofBits v = .nan := (isNanBits_iff v).1 hv
      rw [hv, hvn]
      simp [Fp.toEReal]
    . have hwn : ofBits w = .nan := (isNanBits_iff w).1 hw
      rw [hw, hwn]
      simp [Fp.toEReal]
  . have hv : Ne (ofBits v) .nan := fun hc => hnan (Or.inl ((isNanBits_iff v).2 hc))
    have hw : Ne (ofBits w) .nan := fun hc => hnan (Or.inr ((isNanBits_iff w).2 hc))
    have hvf : isNanBits v = false := Bool.eq_false_iff.2 (fun hc => hnan (Or.inl hc))
    have hwf : isNanBits w = false := Bool.eq_false_iff.2 (fun hc => hnan (Or.inr hc))
    rw [hvf, hwf]
    simp only [Bool.or_false, Bool.false_eq_true, ite_false, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq]
    constructor
    . intro h
      cases h with
      | inl hm =>
        have mv := hm.1
        have mw := hm.2
        have hzv : exists s, ofBits v = .zero s := (isZeroBits_iff v).1 (by unfold isZeroBits; simp [mv])
        have hzw : exists s, ofBits w = .zero s := (isZeroBits_iff w).1 (by unfold isZeroBits; simp [mw])
        match hzv, hzw with
        | Exists.intro sv hsv, Exists.intro sw hsw =>
          exact Exists.intro 0 (And.intro (by rw [hsv]; rfl) (by rw [hsw]; rfl))
      | inr hvw =>
        subst hvw
        match Option.isSome_iff_exists.1 (toEReal_isSome hv) with
        | Exists.intro u hu => exact Exists.intro u (And.intro hu hu)
    . intro h
      match h with
      | Exists.intro u (And.intro huv huw) =>
        by_cases hu0 : u = 0
        . subst hu0
          left
          have hzv : exists s, ofBits v = .zero s := by
            cases hdv : ofBits v with
            | zero s => exact Exists.intro s rfl
            | finite x hx h0 =>
              rw [hdv] at huv
              simp [Fp.toEReal] at huv
              exact absurd huv h0
            | inf s => rw [hdv] at huv; cases s <;> simp [Fp.toEReal] at huv
            | nan => rw [hdv] at huv; simp [Fp.toEReal] at huv
          have hzw : exists s, ofBits w = .zero s := by
            cases hdw : ofBits w with
            | zero s => exact Exists.intro s rfl
            | finite x hx h0 =>
              rw [hdw] at huw
              simp [Fp.toEReal] at huw
              exact absurd huw h0
            | inf s => rw [hdw] at huw; cases s <;> simp [Fp.toEReal] at huw
            | nan => rw [hdw] at huw; simp [Fp.toEReal] at huw
          have mv := (isZeroBits_iff v).2 hzv
          have mw := (isZeroBits_iff w).2 hzw
          unfold isZeroBits at mv mw
          rw [beq_iff_eq] at mv mw
          exact And.intro mv mw
        . right
          apply ofBits_injective_of_ne_nan _ hw
          cases hdv : ofBits v with
          | zero sv =>
            rw [hdv] at huv; simp [Fp.toEReal] at huv; exact absurd huv.symm hu0
          | finite xv hxv hv0 =>
            cases hdw : ofBits w with
            | zero sw =>
              rw [hdw] at huw; simp [Fp.toEReal] at huw; exact absurd huw.symm hu0
            | finite xw hxw hw0 =>
              rw [hdv] at huv; rw [hdw] at huw
              simp [Fp.toEReal] at huv huw
              rw [<- huv] at huw
              have hxeq : xw = xv := by exact_mod_cast huw
              subst hxeq
              rfl
            | inf sw =>
              rw [hdv] at huv; rw [hdw] at huw
              cases sw <;> simp [Fp.toEReal] at huv huw <;> rw [<- huv] at huw <;>
                exact absurd huw.symm (by first | exact EReal.coe_ne_bot xv | exact EReal.coe_ne_top xv)
            | nan => exact absurd hdw hw
          | inf sv =>
            cases hdw : ofBits w with
            | zero sw =>
              rw [hdw] at huw; simp [Fp.toEReal] at huw; exact absurd huw.symm hu0
            | finite xw hxw hw0 =>
              rw [hdv] at huv; rw [hdw] at huw
              cases sv <;> simp [Fp.toEReal] at huv huw <;> rw [<- huw] at huv <;>
                exact absurd huv.symm (by first | exact EReal.coe_ne_bot xw | exact EReal.coe_ne_top xw)
            | inf sw =>
              rw [hdv] at huv; rw [hdw] at huw
              cases sv <;> cases sw <;> simp [Fp.toEReal] at huv huw <;>
                first | rfl | (rw [<- huv] at huw; simp at huw)
            | nan => exact absurd hdw hw
          | nan => exact absurd hdv hv

public theorem lessOrEqualBits_iff (v w : BitVec 64) :
    lessOrEqualBits v w = true <-> (ofBits v).le (ofBits w) := by
  have hle_decomp : (ofBits v).le (ofBits w) <->
      (ofBits v).lt (ofBits w) \/
        (exists u : EReal, (ofBits v).toEReal = some u /\ (ofBits w).toEReal = some u) := by
    unfold Fp.le Fp.lt
    constructor
    . intro h
      match h with
      | Exists.intro u (Exists.intro u' (And.intro hu (And.intro hu' hle))) =>
        rcases lt_or_eq_of_le hle with hlt | rfl
        . exact Or.inl (Exists.intro u (Exists.intro u' (And.intro hu (And.intro hu' hlt))))
        . exact Or.inr (Exists.intro u (And.intro hu hu'))
    . intro h
      rcases h with hlt | heq
      . match hlt with
        | Exists.intro u (Exists.intro u' (And.intro hu (And.intro hu' hlt'))) =>
          exact Exists.intro u (Exists.intro u' (And.intro hu (And.intro hu' hlt'.le)))
      . match heq with
        | Exists.intro u (And.intro hu hu') =>
          exact Exists.intro u (Exists.intro u (And.intro hu (And.intro hu' le_rfl)))
  rw [hle_decomp, <- lessBits_iff, <- equalBits_iff]
  unfold lessOrEqualBits lessBits equalBits
  by_cases hnan : isNanBits v = true \/ isNanBits w = true
  . cases hnan with
    | inl hv => simp [hv]
    | inr hw => simp [hw]
  . have hvf : isNanBits v = false := Bool.eq_false_iff.2 (fun hc => hnan (Or.inl hc))
    have hwf : isNanBits w = false := Bool.eq_false_iff.2 (fun hc => hnan (Or.inr hc))
    rw [hvf, hwf]
    have hveq : v = w <-> (signBit v = signBit w /\ magField v = magField w) := by
      constructor
      . intro h; subst h; exact And.intro rfl rfl
      . intro h
        apply BitVec.eq_of_toNat_eq
        have pv := pattern_eq v
        have pw := pattern_eq w
        have mv := magField_eq v
        have mw := magField_eq w
        rw [h.1] at pv
        omega
    cases hsv : signBit v <;> cases hsw : signBit w <;>
      simp [hsv, hsw, hveq] <;> omega

/-- Proves `ComparisonsAndOrder`. -/
public theorem comparisonsAndOrder : ComparisonsAndOrder :=
  And.intro (fun _ _ _ h => toEReal_of_toReal h)
  (And.intro (fun _ _ _ _ _ ha hb => And.intro (lt_iff_toReal ha hb) (le_iff_toReal ha hb))
  (And.intro (fun _ a =>
    And.intro (nan_unordered a).1
    (And.intro (nan_unordered a).2.1
    (And.intro (nan_unordered a).2.2.1
    (And.intro (nan_unordered a).2.2.2
    (And.intro toEReal_isSome
    (And.intro (lt_irrefl a) (toEReal_neg a)))))))
  (And.intro zeros_equal
  (And.intro (fun _ _ _ _ hab hbc => lt_trans hab hbc)
  (And.intro (fun _ _ _ => neg_lt_neg_iff)
  (And.intro (fun _ _ _ _ ha hb h0 => eq_of_toReal ha hb h0)
  (And.intro (fun _ _ h => zero_of_toReal h)
  (And.intro (fun _ _ hv hw => ofBits_lt_iff hv hw)
  (fun v w => And.intro (lessBits_iff v w)
    (And.intro (lessOrEqualBits_iff v w) (equalBits_iff v w)))))))))))

end Kalyx.Proofs.Binary64.Bits
