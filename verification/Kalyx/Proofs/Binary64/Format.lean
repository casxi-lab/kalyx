module

public import Kalyx.Statements.Binary64.Format
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalar Part 1: proofs for format and real-level rounding

Proves `FormatRepresentation`, `DirectedRealRounding`, and
`RoundingToNearestEven` of `Kalyx.Statements.Binary64.Format`, and exports the
reusable format and real-level rounding lemmas used by downstream Part 1 proof
modules.
-/

namespace Kalyx.Proofs.Binary64.Format

open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64

/-! ## Pure-ASCII power-of-two arithmetic helpers -/

private theorem two_zpow_succ (k : Int) : (2 : Real) ^ (k + 1) = (2 : Real) ^ k * 2 := by
  cases k with
  | ofNat n =>
    change (2 : Real) ^ ((n + 1 : Nat) : Int) = (2 : Real) ^ (n : Int) * 2
    rw [zpow_natCast, zpow_natCast, pow_succ]
  | negSucc n =>
    cases n with
    | zero =>
      norm_num
    | succ m =>
      have h1 : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [h1, zpow_negSucc, zpow_negSucc, pow_succ]
      have hne : Ne ((2 : Real) ^ (m + 1)) 0 := by positivity
      field_simp
      ring

private theorem two_zpow_pred (k : Int) : (2 : Real) ^ (k - 1) = (2 : Real) ^ k / 2 := by
  have h := two_zpow_succ (k - 1)
  have heq : k - 1 + 1 = k := by omega
  rw [heq] at h
  linarith

public theorem two_zpow_add (a b : Int) :
    (2 : Real) ^ (a + b) = (2 : Real) ^ a * (2 : Real) ^ b := by
  induction b using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [<- add_assoc, two_zpow_succ, ih, two_zpow_succ]
    ring
  | pred n ih =>
    have h1 : a + (-(n : Int) - 1) = a + (-(n : Int)) - 1 := by omega
    rw [h1, two_zpow_pred, ih, two_zpow_pred]
    ring

public theorem two_zpow_le_two_zpow {a b : Int} (h : a <= b) :
    (2 : Real) ^ a <= (2 : Real) ^ b := by
  have hdiff : b = a + ((b - a).toNat : Int) := by omega
  rw [hdiff, two_zpow_add, zpow_natCast]
  have h1 : (1 : Real) <= (2 : Real) ^ (b - a).toNat := by
    exact_mod_cast (Nat.one_le_two_pow : 1 <= 2 ^ (b - a).toNat)
  have hpos : (0 : Real) < (2 : Real) ^ a := zpow_pos (by norm_num) a
  nlinarith

public theorem mul_right_cancel_pos {a b c : Real} (hc : 0 < c) (h : a * c = b * c) : a = b := by
  nlinarith

/-! ## Format representation lemmas -/

public theorem mem_repr_iff (F : Format) {x : Real} :
    F.repr x <-> exists m e : Int,
      |m| <= 2 ^ F.p - 1 /\ F.qmin <= e /\ e <= F.qmax /\ x = (m : Real) * (2 : Real) ^ e := by
  constructor
  . intro hx
    match hx with
    | Exists.intro me (And.intro (And.intro (And.intro hm1 hm2) (And.intro he1 he2)) hme) =>
      exact Exists.intro me.1 (Exists.intro me.2
        (And.intro (abs_le.2 (And.intro hm1 hm2)) (And.intro he1 (And.intro he2 hme.symm))))
  . intro hx
    match hx with
    | Exists.intro m (Exists.intro e (And.intro hm (And.intro he1 (And.intro he2 hme)))) =>
      exact Exists.intro (m, e)
        (And.intro (And.intro (And.intro (abs_le.1 hm).1 (abs_le.1 hm).2) (And.intro he1 he2))
          hme.symm)

public theorem one_le_two_pow_p (F : Format) : (1 : Int) <= 2 ^ F.p - 1 := by
  have hnat : 2 ^ 1 <= 2 ^ F.p := Nat.pow_le_pow_right (by norm_num) F.p_pos
  have hint : ((2 ^ 1 : Nat) : Int) <= ((2 ^ F.p : Nat) : Int) := by exact_mod_cast hnat
  push_cast at hint
  omega

public theorem qmin_le_qmax (F : Format) : F.qmin <= F.qmax := by
  unfold Format.qmin Format.qmax
  have := F.emin_nonpos
  have := F.p_le_emax
  have := F.p_pos
  omega

public theorem emax_nonneg (F : Format) : 0 <= F.emax := by
  have := F.p_le_emax
  have := F.p_pos
  omega

public theorem qmin_nonpos (F : Format) : F.qmin <= 0 := by
  unfold Format.qmin
  have := F.emin_nonpos
  have := F.p_pos
  omega

public theorem qmax_nonneg (F : Format) : 0 <= F.qmax := by
  unfold Format.qmax
  have := F.p_le_emax
  omega

public theorem repr_finite (F : Format) : F.repr.Finite :=
  ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).image _

public theorem neg_mem (F : Format) {x : Real} (hx : F.repr x) : F.repr (-x) := by
  match (mem_repr_iff F).1 hx with
  | Exists.intro m (Exists.intro e (And.intro hm (And.intro he1 (And.intro he2 hme)))) =>
    refine (mem_repr_iff F).2
      (Exists.intro (-m) (Exists.intro e (And.intro (by simpa using hm)
        (And.intro he1 (And.intro he2 ?_)))))
    rw [hme]
    push_cast
    ring

public theorem int_mem (F : Format) (n : Int) (hn : |n| <= 2 ^ F.p - 1) : F.repr (n : Real) :=
  (mem_repr_iff F).2
    (Exists.intro n (Exists.intro 0 (And.intro hn (And.intro (qmin_nonpos F)
      (And.intro (qmax_nonneg F) (by simp))))))

public theorem zero_mem (F : Format) : F.repr 0 := by
  have := one_le_two_pow_p F
  simpa using int_mem F 0 (by simp; omega)

public theorem one_mem (F : Format) : F.repr 1 := by
  simpa using int_mem F 1 (by simpa using one_le_two_pow_p F)

public theorem maxFinite_mem (F : Format) : F.repr F.maxFinite := by
  have hpos : (0 : Int) < 2 ^ F.p - 1 := by have := one_le_two_pow_p F; omega
  exact (mem_repr_iff F).2
    (Exists.intro (2 ^ F.p - 1) (Exists.intro F.qmax
      (And.intro (by rw [abs_of_pos hpos]) (And.intro (qmin_le_qmax F)
        (And.intro le_rfl (by simp [Format.maxFinite]))))))

public theorem le_maxFinite (F : Format) {x : Real} (hx : F.repr x) : x <= F.maxFinite := by
  match (mem_repr_iff F).1 hx with
  | Exists.intro m (Exists.intro e (And.intro hm (And.intro _ (And.intro he2 hme)))) =>
    rw [hme]
    have hm' : (m : Real) <= 2 ^ F.p - 1 := by exact_mod_cast (abs_le.1 hm).2
    have he : (2 : Real) ^ e <= 2 ^ F.qmax := two_zpow_le_two_zpow he2
    have h0 : (0 : Real) <= 2 ^ e := (zpow_pos (by norm_num) e).le
    have h1 : (0 : Real) <= 2 ^ F.p - 1 := by
      have hnat : (1 : Real) <= (2 : Real) ^ F.p := by
        exact_mod_cast (Nat.one_le_two_pow : 1 <= 2 ^ F.p)
      linarith
    calc (m : Real) * 2 ^ e <= (2 ^ F.p - 1) * 2 ^ e := mul_le_mul_of_nonneg_right hm' h0
      _ <= (2 ^ F.p - 1) * 2 ^ F.qmax := mul_le_mul_of_nonneg_left he h1

public theorem neg_maxFinite_le (F : Format) {x : Real} (hx : F.repr x) : -F.maxFinite <= x := by
  have := le_maxFinite F (neg_mem F hx)
  linarith

public theorem maxFinite_pos (F : Format) : 0 < F.maxFinite := by
  unfold Format.maxFinite
  have h1 : (1 : Real) < (2 : Real) ^ F.p := by
    have hnat : 2 ^ 1 <= 2 ^ F.p := Nat.pow_le_pow_right (by norm_num) F.p_pos
    have hreal : ((2 ^ 1 : Nat) : Real) <= ((2 ^ F.p : Nat) : Real) := by exact_mod_cast hnat
    push_cast at hreal
    linarith
  have := zpow_pos (show (0 : Real) < 2 by norm_num) F.qmax
  nlinarith

public theorem maxFinite_lt (F : Format) : F.maxFinite < (2 : Real) ^ (F.emax + 1) := by
  have hsplit : (2 : Real) ^ (F.emax + 1) = (2 : Real) ^ F.p * (2 : Real) ^ F.qmax := by
    rw [<- zpow_natCast, <- two_zpow_add]
    congr 1
    unfold Format.qmax
    omega
  rw [hsplit, Format.maxFinite]
  have := zpow_pos (show (0 : Real) < 2 by norm_num) F.qmax
  nlinarith

public theorem threshold_lt (F : Format) : F.threshold < (2 : Real) ^ (F.emax + 1) := by
  have hsplit : (2 : Real) ^ (F.emax + 1) = (2 : Real) ^ F.p * (2 : Real) ^ F.qmax := by
    rw [<- zpow_natCast, <- two_zpow_add]
    congr 1
    unfold Format.qmax
    omega
  have hhalf : (2 : Real) ^ (F.emax - F.p) = (2 : Real) ^ F.qmax / 2 := by
    rw [<- two_zpow_pred]
    congr 1
    unfold Format.qmax
    omega
  rw [hsplit, Format.threshold, hhalf, Format.maxFinite]
  have := zpow_pos (show (0 : Real) < 2 by norm_num) F.qmax
  nlinarith

public theorem maxFinite_lt_threshold (F : Format) : F.maxFinite < F.threshold := by
  unfold Format.threshold
  have := zpow_pos (show (0 : Real) < 2 by norm_num) (F.emax - F.p)
  linarith

public theorem two_zpow_log_le {x : Real} (hx : Ne x 0) : (2 : Real) ^ Int.log 2 |x| <= |x| := by
  simpa using Int.zpow_log_le_self (b := 2) (by norm_num) (abs_pos.2 hx)

public theorem abs_lt_two_zpow_log_succ (x : Real) : |x| < (2 : Real) ^ (Int.log 2 |x| + 1) := by
  simpa using Int.lt_zpow_succ_log_self (b := 2) (by norm_num) |x|

public theorem log_eq_of_bounds {r : Real} {k : Int}
    (h1 : (2 : Real) ^ k <= r) (h2 : r < (2 : Real) ^ (k + 1)) : Int.log 2 r = k := by
  have hr : 0 < r := lt_of_lt_of_le (zpow_pos (by norm_num) k) h1
  have a := (Int.zpow_le_iff_le_log (b := 2) (by norm_num) hr (x := k)).1 (by simpa using h1)
  have b := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) hr (x := k + 1)).1 (by simpa using h2)
  omega

public theorem repr_multiple (F : Format) {f : Real} (hf : F.repr f) {k : Int}
    (hk : (2 : Real) ^ k <= |f|) :
    exists n : Int, f = (n : Real) * (2 : Real) ^ (k - ((F.p : Int) - 1)) := by
  match (mem_repr_iff F).1 hf with
  | Exists.intro m (Exists.intro e (And.intro hm (And.intro _ (And.intro _ hme)))) =>
    rw [hme] at hk
    rw [hme]
    have hpos : (0 : Real) < 2 ^ e := zpow_pos (by norm_num) e
    have hm' : |(m : Real)| <= 2 ^ F.p - 1 := by exact_mod_cast hm
    have hek : k - ((F.p : Int) - 1) <= e := by
      by_contra hlt
      have hlt' : e + F.p <= k := by omega
      have h1 : |(m : Real) * 2 ^ e| < 2 ^ (e + F.p) := by
        rw [abs_mul, abs_of_pos hpos, two_zpow_add, zpow_natCast]
        calc |(m : Real)| * 2 ^ e <= (2 ^ F.p - 1) * 2 ^ e := mul_le_mul_of_nonneg_right hm' hpos.le
          _ < 2 ^ e * 2 ^ F.p := by nlinarith
      have h2 : (2 : Real) ^ (e + F.p) <= 2 ^ k := two_zpow_le_two_zpow hlt'
      linarith
    refine Exists.intro (m * 2 ^ (e - (k - ((F.p : Int) - 1))).toNat) ?_
    push_cast
    rw [<- zpow_natCast, Int.toNat_of_nonneg (by omega), mul_assoc, <- two_zpow_add]
    congr 2
    omega

public theorem mem_gap_above (F : Format) {f : Real} (hf : F.repr f) {k N : Int}
    (hk : (2 : Real) ^ k <= (N : Real) * (2 : Real) ^ (k - ((F.p : Int) - 1)))
    (hN : (N : Real) * (2 : Real) ^ (k - ((F.p : Int) - 1)) < f) :
    ((N : Real) + 1) * (2 : Real) ^ (k - ((F.p : Int) - 1)) <= f := by
  have hq : (0 : Real) < 2 ^ (k - ((F.p : Int) - 1)) := zpow_pos (by norm_num) _
  have hfk : (2 : Real) ^ k <= |f| := by
    rw [abs_of_pos (by linarith [zpow_pos (show (0 : Real) < 2 by norm_num) k])]
    linarith
  match repr_multiple F hf hfk with
  | Exists.intro n hn =>
    rw [hn] at hN
    rw [hn]
    have h1 : (N : Real) < n := lt_of_mul_lt_mul_right hN hq.le
    have h2 : (N : Real) + 1 <= n := by
      have : N < n := by exact_mod_cast h1
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_right h2 hq.le

public theorem mem_gap_below (F : Format) {f : Real} (hf : F.repr f) {k N : Int}
    (hk : (2 : Real) ^ k <= (N : Real) * (2 : Real) ^ (k - ((F.p : Int) - 1)))
    (hN : f < ((N : Real) + 1) * (2 : Real) ^ (k - ((F.p : Int) - 1))) :
    f <= (N : Real) * (2 : Real) ^ (k - ((F.p : Int) - 1)) := by
  have hq : (0 : Real) < 2 ^ (k - ((F.p : Int) - 1)) := zpow_pos (by norm_num) _
  by_cases hfk : (2 : Real) ^ k <= |f|
  . match repr_multiple F hf hfk with
    | Exists.intro n hn =>
      rw [hn] at hN
      rw [hn]
      have h1 : (n : Real) < N + 1 := lt_of_mul_lt_mul_right hN hq.le
      have h2 : (n : Real) <= N := by
        have : n < N + 1 := by exact_mod_cast h1
        exact_mod_cast (Int.lt_add_one_iff.1 this)
      exact mul_le_mul_of_nonneg_right h2 hq.le
  . have := le_abs_self f
    linarith [not_le.1 hfk]

/-- Proves `FormatRepresentation`. -/
public theorem formatRepresentation : FormatRepresentation :=
  And.intro (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl rfl))))
  (And.intro (fun F _ => mem_repr_iff F)
  (And.intro (fun F => And.intro (one_le_two_pow_p F) (And.intro (qmin_le_qmax F)
    (And.intro (emax_nonneg F) (And.intro (qmin_nonpos F) (And.intro (qmax_nonneg F)
    (And.intro (repr_finite F) (And.intro (zero_mem F) (And.intro (one_mem F)
    (And.intro (maxFinite_mem F) (And.intro (maxFinite_pos F) (And.intro (maxFinite_lt F)
    (And.intro (threshold_lt F) (maxFinite_lt_threshold F)))))))))))))
  (And.intro (fun F _ hx => And.intro (neg_mem F hx) (And.intro (le_maxFinite F hx)
    (neg_maxFinite_le F hx)))
  (And.intro (fun F n hn => int_mem F n hn)
  (And.intro (fun _ hx => two_zpow_log_le hx)
  (And.intro abs_lt_two_zpow_log_succ
  (And.intro (fun _ _ h1 h2 => log_eq_of_bounds h1 h2)
  (And.intro (fun F _ _ hf hk => repr_multiple F hf hk)
  (And.intro (fun F _ _ _ hf hk hN => mem_gap_above F hf hk hN)
  (fun F _ _ _ hf hk hN => mem_gap_below F hf hk hN))))))))))

/-! ## Directed real rounding lemmas -/

public theorem below_finite (F : Format) (x : Real) : (F.below x).Finite :=
  (repr_finite F).subset fun _ h => h.1

public theorem above_finite (F : Format) (x : Real) : (F.above x).Finite :=
  (repr_finite F).subset fun _ h => h.1

public theorem below_nonempty (F : Format) {x : Real} (h : -F.maxFinite <= x) :
    (F.below x).Nonempty :=
  Exists.intro (-F.maxFinite) (And.intro (neg_mem F (maxFinite_mem F)) h)

public theorem above_nonempty (F : Format) {x : Real} (h : x <= F.maxFinite) :
    (F.above x).Nonempty :=
  Exists.intro F.maxFinite (And.intro (maxFinite_mem F) h)

public theorem down_mem (F : Format) {x : Real} (h : -F.maxFinite <= x) : F.repr (F.down x) :=
  ((below_nonempty F h).csSup_mem (below_finite F x)).1

public theorem up_mem (F : Format) {x : Real} (h : x <= F.maxFinite) : F.repr (F.up x) :=
  ((above_nonempty F h).csInf_mem (above_finite F x)).1

public theorem down_le (F : Format) {x : Real} (h : -F.maxFinite <= x) : F.down x <= x :=
  csSup_le (below_nonempty F h) fun _ hf => hf.2

public theorem le_up (F : Format) {x : Real} (h : x <= F.maxFinite) : x <= F.up x :=
  le_csInf (above_nonempty F h) fun _ hf => hf.2

public theorem le_down (F : Format) {x f : Real} (hf : F.repr f) (hfx : f <= x) :
    f <= F.down x :=
  le_csSup (below_finite F x).bddAbove (And.intro hf hfx)

public theorem up_le (F : Format) {x f : Real} (hf : F.repr f) (hxf : x <= f) :
    F.up x <= f :=
  csInf_le (above_finite F x).bddBelow (And.intro hf hxf)

public theorem down_le_of_forall (F : Format) {x c : Real} (h : -F.maxFinite <= x)
    (hc : forall f : Real, F.repr f -> f <= x -> f <= c) : F.down x <= c :=
  csSup_le (below_nonempty F h) fun _ hf => hc _ hf.1 hf.2

public theorem le_up_of_forall (F : Format) {x c : Real} (h : x <= F.maxFinite)
    (hc : forall f : Real, F.repr f -> x <= f -> c <= f) : c <= F.up x :=
  le_csInf (above_nonempty F h) fun _ hf => hc _ hf.1 hf.2

public theorem down_self (F : Format) {x : Real} (hx : F.repr x) : F.down x = x :=
  le_antisymm (down_le F (neg_maxFinite_le F hx)) (le_down F hx le_rfl)

public theorem up_self (F : Format) {x : Real} (hx : F.repr x) : F.up x = x :=
  le_antisymm (up_le F hx le_rfl) (le_up F (le_maxFinite F hx))

public theorem down_mono (F : Format) {x y : Real} (hx : -F.maxFinite <= x) (hxy : x <= y) :
    F.down x <= F.down y :=
  csSup_le_csSup (below_finite F y).bddAbove (below_nonempty F hx)
    fun _ hf => And.intro hf.1 (hf.2.trans hxy)

public theorem up_mono (F : Format) {x y : Real} (hy : y <= F.maxFinite) (hxy : x <= y) :
    F.up x <= F.up y :=
  csInf_le_csInf (above_finite F x).bddBelow (above_nonempty F hy)
    fun _ hf => And.intro hf.1 (hxy.trans hf.2)

public theorem down_min (F : Format) {a b : Real}
    (ha : -F.maxFinite <= a) (hb : -F.maxFinite <= b) :
    F.down (min a b) = min (F.down a) (F.down b) := by
  rcases le_total a b with h | h
  . rw [min_eq_left h, min_eq_left (down_mono F ha h)]
  . rw [min_eq_right h, min_eq_right (down_mono F hb h)]

public theorem up_max (F : Format) {a b : Real}
    (ha : a <= F.maxFinite) (hb : b <= F.maxFinite) :
    F.up (max a b) = max (F.up a) (F.up b) := by
  rcases le_total a b with h | h
  . rw [max_eq_right h, max_eq_right (up_mono F hb h)]
  . rw [max_eq_left h, max_eq_left (up_mono F ha h)]

public theorem down_neg (F : Format) {x : Real} (hx : x <= F.maxFinite) :
    F.down (-x) = -F.up x := by
  have hx' : -F.maxFinite <= -x := neg_le_neg hx
  apply le_antisymm
  . apply down_le_of_forall F hx'
    intro f hf hfx
    have := up_le F (x := x) (neg_mem F hf) (by linarith)
    linarith
  . have : -F.down (-x) <= F.up x := by
      apply le_up_of_forall F hx
      intro g hg hxg
      have := le_down F (x := -x) (neg_mem F hg) (by linarith)
      linarith
    linarith

public theorem up_neg (F : Format) {x : Real} (hx : -F.maxFinite <= x) :
    F.up (-x) = -F.down x := by
  have := down_neg F (x := -x) (by linarith)
  rw [neg_neg] at this
  linarith

public theorem up_of_maxFinite_lt (F : Format) {x : Real} (h : F.maxFinite < x) : F.up x = 0 := by
  have he : F.above x = EmptyCollection.emptyCollection := by
    ext f
    refine Iff.intro (fun hf => ?_) (fun hf => by simp at hf)
    exact absurd (h.trans_le (hf.2.trans (le_maxFinite F hf.1))) (lt_irrefl _)
  rw [Format.up, he, Real.sInf_empty]

public theorem down_of_lt_neg_maxFinite (F : Format) {x : Real} (h : x < -F.maxFinite) :
    F.down x = 0 := by
  have he : F.below x = EmptyCollection.emptyCollection := by
    ext f
    refine Iff.intro (fun hf => ?_) (fun hf => by simp at hf)
    exact absurd ((neg_maxFinite_le F hf.1).trans_lt (hf.2.trans_lt h)) (lt_irrefl _)
  rw [Format.down, he, Real.sSup_empty]

/-- Proves `DirectedRealRounding`. -/
public theorem directedRealRounding : DirectedRealRounding :=
  And.intro (fun F x => And.intro (below_finite F x) (above_finite F x))
  (And.intro (fun F _ h => And.intro (below_nonempty F h) (And.intro (down_mem F h)
    (And.intro (down_le F h) (And.intro (fun _ hc => down_le_of_forall F h hc) (up_neg F h)))))
  (And.intro (fun F _ h => And.intro (above_nonempty F h) (And.intro (up_mem F h)
    (And.intro (le_up F h) (And.intro (fun _ hc => le_up_of_forall F h hc) (down_neg F h)))))
  (And.intro (fun F _ _ hf => And.intro (fun hfx => le_down F hf hfx) (fun hxf => up_le F hf hxf))
  (And.intro (fun F _ hx => And.intro (down_self F hx) (up_self F hx))
  (And.intro (fun F _ _ hx hxy => down_mono F hx hxy)
  (And.intro (fun F _ _ hy hxy => up_mono F hy hxy)
  (And.intro (fun F _ _ ha hb => down_min F ha hb)
  (And.intro (fun F _ _ ha hb => up_max F ha hb)
  (And.intro (fun F _ h => up_of_maxFinite_lt F h)
  (fun F _ h => down_of_lt_neg_maxFinite F h))))))))))

/-! ## Rounding to nearest with ties to even -/

public theorem quantumExp_of_ne_zero (F : Format) {x : Real} (hx : Ne x 0) :
    F.quantumExp x = max (Int.log 2 |x|) F.emin - ((F.p : Int) - 1) := by
  rw [Format.quantumExp, ite_eq_right hx]

public theorem quantumExp_zero (F : Format) : F.quantumExp 0 = F.qmin := by
  simp [Format.quantumExp]

public theorem ulp_zero (F : Format) : F.ulp 0 = (2 : Real) ^ F.qmin := by
  rw [Format.ulp, quantumExp_zero]

public theorem ulp_pos (F : Format) (x : Real) : 0 < F.ulp x :=
  zpow_pos (by norm_num) _

public theorem quantumExp_neg (F : Format) (x : Real) : F.quantumExp (-x) = F.quantumExp x := by
  simp [Format.quantumExp]

public theorem ulp_neg (F : Format) (x : Real) : F.ulp (-x) = F.ulp x := by
  rw [Format.ulp, Format.ulp, quantumExp_neg]

public theorem choose_eq_or (F : Format) (x d u : Real) :
    F.choose x d u = d \/ F.choose x d u = u := by
  unfold Format.choose
  split_ifs <;> simp

public theorem choose_self (F : Format) (x : Real) : F.choose x x x = x := by
  unfold Format.choose
  split_ifs <;> rfl

public theorem choose_dist (F : Format) {x d u : Real} (hd : d <= x) (hu : x <= u) :
    |x - F.choose x d u| <= x - d /\ |x - F.choose x d u| <= u - x := by
  unfold Format.choose
  split_ifs with h1 h2 h3
  . rw [abs_of_nonneg (by linarith)]
    exact And.intro le_rfl h1.le
  . rw [abs_of_nonpos (by linarith)]
    constructor <;> linarith
  . rw [abs_of_nonneg (by linarith)]
    constructor <;> linarith
  . rw [abs_of_nonpos (by linarith)]
    constructor <;> linarith

public theorem mem_of_quantum_multiple (F : Format) {x : Real} (hx : |x| <= F.maxFinite) {n : Int}
    (hn : x / F.ulp x = (n : Real)) : F.repr x := by
  rcases eq_or_ne x 0 with rfl | h0
  . exact zero_mem F
  have hqe := quantumExp_of_ne_zero F h0
  have hq : 0 < F.ulp x := ulp_pos F x
  have hq' : (0 : Real) < (2 : Real) ^ F.quantumExp x := ulp_pos F x
  have hxeq : x = (n : Real) * (2 : Real) ^ F.quantumExp x := by
    rw [div_eq_iff hq.ne'] at hn
    simpa [Format.ulp] using hn
  refine (mem_repr_iff F).2
    (Exists.intro n (Exists.intro (F.quantumExp x) (And.intro ?_ (And.intro ?_ (And.intro ?_ hxeq)))))
  . have hbin : |x| < (2 : Real) ^ (max (Int.log 2 |x|) F.emin + 1) :=
      (abs_lt_two_zpow_log_succ x).trans_le
        (two_zpow_le_two_zpow (by have := le_max_left (Int.log 2 |x|) F.emin; omega))
    have hsplit : (2 : Real) ^ (max (Int.log 2 |x|) F.emin + 1) =
        2 ^ F.p * (2 : Real) ^ F.quantumExp x := by
      rw [<- zpow_natCast, <- two_zpow_add]
      congr 1
      rw [hqe]
      omega
    have habs : |x| = |(n : Real)| * (2 : Real) ^ F.quantumExp x := by
      calc |x| = |(n : Real) * (2 : Real) ^ F.quantumExp x| := by rw [<- hxeq]
        _ = |(n : Real)| * (2 : Real) ^ F.quantumExp x := by rw [abs_mul, abs_of_pos hq']
    rw [hsplit, habs] at hbin
    have hlt : |(n : Real)| < 2 ^ F.p := lt_of_mul_lt_mul_right hbin hq'.le
    have hlt' : |n| < 2 ^ F.p := by exact_mod_cast hlt
    omega
  . rw [hqe]
    unfold Format.qmin
    have := le_max_right (Int.log 2 |x|) F.emin
    omega
  . rw [hqe]
    unfold Format.qmax
    have hlog : Int.log 2 |x| <= F.emax := by
      have hlt : |x| < (2 : Real) ^ (F.emax + 1) := hx.trans_lt (maxFinite_lt F)
      have := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) (abs_pos.2 h0)
        (x := F.emax + 1)).1 (by simpa using hlt)
      omega
    have hmax : max (Int.log 2 |x|) F.emin <= F.emax :=
      max_le hlog (F.emin_nonpos.trans (emax_nonneg F))
    omega

public theorem choose_neg (F : Format) {x d u : Real}
    (h : d = u \/ Ne (Int.fract (x / F.ulp x)) 0) :
    F.choose (-x) (-u) (-d) = -F.choose x d u := by
  unfold Format.choose
  rw [ulp_neg, neg_div]
  have e1 : -x - -u = u - x := by ring
  have e2 : -d - -x = x - d := by ring
  rw [e1, e2]
  rcases lt_trichotomy (x - d) (u - x) with h1 | h1 | h1
  . have h2 : Not (u - x < x - d) := by linarith
    rw [ite_eq_right h2, ite_eq_left h1, ite_eq_left h1]
  . have h2 : Not (u - x < x - d) := by linarith
    have h3 : Not (x - d < u - x) := by linarith
    rw [ite_eq_right h2, ite_eq_right h3, ite_eq_right h3, ite_eq_right h2]
    rcases h with h | h
    . subst h
      split_ifs <;> rfl
    . have hceil : Int.ceil (x / F.ulp x) = Int.floor (x / F.ulp x) + 1 := by
        have h1' := Int.ceil_eq_add_one_sub_fract h
        have h2' := Int.floor_add_fract (x / F.ulp x)
        have : (Int.ceil (x / F.ulp x) : Real) = ((Int.floor (x / F.ulp x) + 1 : Int) : Real) := by
          push_cast
          linarith
        exact_mod_cast this
      simp only [Int.floor_neg, hceil, even_neg, Int.even_add_one]
      by_cases he : Even (Int.floor (x / F.ulp x))
      . simp [he]
      . simp [he]
  . have h3 : Not (x - d < u - x) := by linarith
    rw [ite_eq_left h1, ite_eq_right h3, ite_eq_left h1]

public theorem nearest_mem (F : Format) (x : Real) : F.repr (F.nearest x) := by
  unfold Format.nearest
  split_ifs with h1 h2
  . exact neg_mem F (maxFinite_mem F)
  . exact maxFinite_mem F
  . rcases choose_eq_or F x (F.down x) (F.up x) with h | h <;> rw [h]
    . exact down_mem F (not_lt.1 h1)
    . exact up_mem F (not_lt.1 h2)

public theorem nearest_self (F : Format) {x : Real} (hx : F.repr x) : F.nearest x = x := by
  unfold Format.nearest
  rw [ite_eq_right (not_lt.2 (neg_maxFinite_le F hx)), ite_eq_right (not_lt.2 (le_maxFinite F hx)),
    down_self F hx, up_self F hx, choose_self F]

public theorem nearest_eq_down_or_up (F : Format) {x : Real}
    (h1 : -F.maxFinite <= x) (h2 : x <= F.maxFinite) :
    F.nearest x = F.down x \/ F.nearest x = F.up x := by
  unfold Format.nearest
  rw [ite_eq_right (not_lt.2 h1), ite_eq_right (not_lt.2 h2)]
  exact choose_eq_or F _ _ _

public theorem nearest_neg (F : Format) (x : Real) : F.nearest (-x) = -F.nearest x := by
  by_cases h1 : x < -F.maxFinite
  . have h1' : F.maxFinite < -x := by linarith
    have h3 : Not (-x < -F.maxFinite) := by linarith [maxFinite_pos F]
    simp [Format.nearest, h1, h1', h3]
  by_cases h2 : F.maxFinite < x
  . have h2' : -x < -F.maxFinite := by linarith
    simp [Format.nearest, h1, h2, h2']
  have h1' : -F.maxFinite <= x := not_lt.1 h1
  have h2' : x <= F.maxFinite := not_lt.1 h2
  unfold Format.nearest
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right h1, ite_eq_right h2, down_neg F h2',
    up_neg F h1']
  apply choose_neg F
  by_cases hf : Int.fract (x / F.ulp x) = 0
  . left
    match Int.fract_eq_zero_iff.1 hf with
    | Exists.intro n hn =>
      have hx : F.repr x := mem_of_quantum_multiple F (abs_le.2 (And.intro h1' h2')) hn.symm
      rw [down_self F hx, up_self F hx]
  . exact Or.inr hf

public theorem down_le_nearest (F : Format) {x : Real}
    (h1 : -F.maxFinite <= x) (h2 : x <= F.maxFinite) : F.down x <= F.nearest x := by
  rcases nearest_eq_down_or_up F h1 h2 with h | h
  . exact h.ge
  . rw [h]
    exact (down_le F h1).trans (le_up F h2)

public theorem nearest_le_up (F : Format) {x : Real}
    (h1 : -F.maxFinite <= x) (h2 : x <= F.maxFinite) : F.nearest x <= F.up x := by
  rcases nearest_eq_down_or_up F h1 h2 with h | h
  . rw [h]
    exact (down_le F h1).trans (le_up F h2)
  . exact h.le

public theorem nearest_mono (F : Format) {x y : Real} (hxy : x <= y) :
    F.nearest x <= F.nearest y := by
  by_cases hx : x < -F.maxFinite
  . have hnx : F.nearest x = -F.maxFinite := by rw [Format.nearest, ite_eq_left hx]
    rw [hnx]
    exact neg_maxFinite_le F (nearest_mem F y)
  by_cases hy : F.maxFinite < y
  . have hny : F.nearest y = F.maxFinite := by
      have : Not (y < -F.maxFinite) := by linarith [maxFinite_pos F]
      rw [Format.nearest, ite_eq_right this, ite_eq_left hy]
    rw [hny]
    exact le_maxFinite F (nearest_mem F x)
  have hx1 : -F.maxFinite <= x := not_lt.1 hx
  have hy2 : y <= F.maxFinite := not_lt.1 hy
  have hx2 : x <= F.maxFinite := hxy.trans hy2
  have hy1 : -F.maxFinite <= y := hx1.trans hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  . exact le_rfl
  have hdd : F.down x <= F.down y := down_mono F hx1 hxy
  have huu : F.up x <= F.up y := up_mono F hy2 hxy
  rcases nearest_eq_down_or_up F hx1 hx2 with hnx | hnx
  . rw [hnx]
    exact hdd.trans (down_le_nearest F hy1 hy2)
  rw [hnx]
  by_cases hc : F.up x <= F.down y
  . exact hc.trans (down_le_nearest F hy1 hy2)
  have hyu : y < F.up x := by
    by_contra h
    exact hc (le_down F (up_mem F hx2) (not_lt.1 h))
  have hu : F.up y = F.up x := le_antisymm (up_le F (up_mem F hx2) hyu.le) huu
  have hdx : F.down y <= x := by
    by_contra h
    exact hc (up_le F (down_mem F hy1) (not_le.1 h).le)
  have hd : F.down y = F.down x := le_antisymm (le_down F (down_mem F hy1) hdx) hdd
  have hxnear : F.nearest x = F.choose x (F.down x) (F.up x) := by
    rw [Format.nearest, ite_eq_right hx, ite_eq_right (not_lt.2 hx2)]
  have hynear : F.nearest y = F.choose y (F.down y) (F.up y) := by
    rw [Format.nearest, ite_eq_right (not_lt.2 hy1), ite_eq_right hy]
  rw [hynear, hu, hd]
  rw [hxnear] at hnx
  by_cases hdu : F.down x = F.up x
  . rw [<- hdu]
    rcases choose_eq_or F y (F.down x) (F.down x) with h | h <;> rw [h]
  have hxd : F.down x <= x := down_le F hx1
  have hxu : x <= F.up x := le_up F hx2
  have hfar : Not (x - F.down x < F.up x - x) := by
    intro h
    rw [Format.choose, ite_eq_left h] at hnx
    exact hdu hnx
  unfold Format.choose
  rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]

public theorem nearest_best (F : Format) {x f : Real}
    (h1 : -F.maxFinite <= x) (h2 : x <= F.maxFinite) (hf : F.repr f) :
    |x - F.nearest x| <= |x - f| := by
  have hn : F.nearest x = F.choose x (F.down x) (F.up x) := by
    rw [Format.nearest, ite_eq_right (not_lt.2 h1), ite_eq_right (not_lt.2 h2)]
  rw [hn]
  have hcd := choose_dist F (down_le F h1) (le_up F h2)
  have hd := hcd.1
  have hu := hcd.2
  rcases le_or_gt f x with hfx | hxf
  . have := le_down F hf hfx
    rw [abs_of_nonneg (show (0 : Real) <= x - f by linarith)]
    linarith
  . have := up_le F hf hxf.le
    rw [abs_of_nonpos (show x - f <= 0 by linarith)]
    linarith

public theorem nearest_of_between (F : Format) {x : Real} {k N : Int}
    (hk : (2 : Real) ^ k <= (N : Real) * (2 : Real) ^ (k - ((F.p : Int) - 1)))
    (hd : F.repr ((N : Real) * (2 : Real) ^ (k - ((F.p : Int) - 1))))
    (hu : F.repr (((N : Real) + 1) * (2 : Real) ^ (k - ((F.p : Int) - 1))))
    (h1 : (N : Real) * (2 : Real) ^ (k - ((F.p : Int) - 1)) < x)
    (h2 : x < ((N : Real) + 1) * (2 : Real) ^ (k - ((F.p : Int) - 1))) :
    F.down x = (N : Real) * (2 : Real) ^ (k - ((F.p : Int) - 1)) /\
      F.up x = ((N : Real) + 1) * (2 : Real) ^ (k - ((F.p : Int) - 1)) /\
      F.nearest x = F.choose x ((N : Real) * (2 : Real) ^ (k - ((F.p : Int) - 1)))
        (((N : Real) + 1) * (2 : Real) ^ (k - ((F.p : Int) - 1))) := by
  have hx1 : -F.maxFinite <= x := (neg_maxFinite_le F hd).trans h1.le
  have hx2 : x <= F.maxFinite := h2.le.trans (le_maxFinite F hu)
  have hdown : F.down x = (N : Real) * (2 : Real) ^ (k - ((F.p : Int) - 1)) := by
    refine le_antisymm (down_le_of_forall F hx1 fun f hf hfx => ?_) (le_down F hd h1.le)
    by_contra hc
    have := mem_gap_above F hf hk (not_le.1 hc)
    linarith
  have hup : F.up x = ((N : Real) + 1) * (2 : Real) ^ (k - ((F.p : Int) - 1)) := by
    refine le_antisymm (up_le F hu h2.le) (le_up_of_forall F hx2 fun f hf hxf => ?_)
    by_contra hc
    have := mem_gap_below F hf hk (not_le.1 hc)
    linarith
  refine And.intro hdown (And.intro hup ?_)
  rw [Format.nearest, ite_eq_right (not_lt.2 hx1), ite_eq_right (not_lt.2 hx2), hdown, hup]

public theorem ulp_le_of_normal (F : Format) {x : Real} (hx : (2 : Real) ^ F.emin <= |x|) :
    F.ulp x <= (2 : Real) ^ (1 - (F.p : Int)) * |x| := by
  have hx0 : Ne x 0 := by
    intro h0
    rw [h0, abs_zero] at hx
    linarith [zpow_pos (show (0 : Real) < 2 by norm_num) F.emin]
  have hlog : F.emin <= Int.log 2 |x| :=
    (Int.zpow_le_iff_le_log (b := 2) (by norm_num) (abs_pos.2 hx0)).1 (by simpa using hx)
  rw [Format.ulp, quantumExp_of_ne_zero F hx0, max_eq_left hlog,
    show Int.log 2 |x| - ((F.p : Int) - 1) = (1 - (F.p : Int)) + Int.log 2 |x| by ring,
    two_zpow_add]
  exact mul_le_mul_of_nonneg_left (two_zpow_log_le hx0) (zpow_pos (by norm_num) _).le

public theorem relative_of_halfUlp (F : Format) (h : F.HalfUlpBound) : F.RelativeBound := by
  intro x hx1 hx2
  have hulp := ulp_le_of_normal F hx1
  have h2 : (2 : Real) ^ (1 - (F.p : Int)) = 2 * (2 : Real) ^ (-(F.p : Int)) := by
    rw [show (1 - (F.p : Int)) = 1 + (-(F.p : Int)) by ring, two_zpow_add, zpow_one]
  calc |x - F.nearest x| <= F.ulp x / 2 := h x hx2
    _ <= (2 : Real) ^ (1 - (F.p : Int)) * |x| / 2 := by linarith
    _ = (2 : Real) ^ (-(F.p : Int)) * |x| := by rw [h2]; ring

/-- Proves `RoundingToNearestEven`. -/
public theorem roundingToNearestEven : RoundingToNearestEven :=
  And.intro (fun F x => And.intro (fun hx => quantumExp_of_ne_zero F hx)
    (And.intro (quantumExp_zero F) (And.intro (ulp_zero F) (And.intro (ulp_pos F x)
    (And.intro (quantumExp_neg F x) (ulp_neg F x))))))
  (And.intro (fun F x d u => And.intro (choose_eq_or F x d u) (And.intro (choose_self F x)
    (And.intro (fun hd hu => choose_dist F hd hu) (fun h => choose_neg F h))))
  (And.intro (fun F _ _ hx hn => mem_of_quantum_multiple F hx hn)
  (And.intro (fun F x => And.intro (nearest_mem F x) (And.intro (fun hx => nearest_self F hx)
    (And.intro (nearest_neg F x) (fun h1 h2 => And.intro (nearest_eq_down_or_up F h1 h2)
    (And.intro (down_le_nearest F h1 h2) (And.intro (nearest_le_up F h1 h2)
    (fun _ hf => nearest_best F h1 h2 hf)))))))
  (And.intro (fun F _ _ hxy => nearest_mono F hxy)
  (And.intro (fun F _ _ _ hk hd hu h1 h2 => nearest_of_between F hk hd hu h1 h2)
  (And.intro (fun F _ hx => ulp_le_of_normal F hx)
  (fun F h => relative_of_halfUlp F h)))))))

end Kalyx.Proofs.Binary64.Format
