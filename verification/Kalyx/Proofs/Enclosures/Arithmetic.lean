module

public import Kalyx.Statements.Enclosures.Arithmetic
import Mathlib.Util.CountHeartbeats

/-!
# Enclosures specification: proofs for rounding, interval arithmetic, complex rectangles, and monotone kernels

Proves `RealEnclosuresAndRounding`, `IntervalArithmeticInclusion`,
`ComplexRectangleInclusion`, and `MonotoneKernelsInclusion` of
`Kalyx.Statements.Enclosures.Arithmetic`.
-/

namespace Kalyx.Proofs.Enclosures.Arithmetic

open Kalyx.Spec.Context (LimitField LimitAmount fieldExceeded)
open Kalyx.Spec.Enclosures
open Kalyx.Statements.Enclosures

/-! ## Core real-enclosure and rounding helpers -/

private theorem ball_lo_mem (b : Ball) : b.Mem (b.lo : Real) :=
  And.intro le_rfl (by exact_mod_cast b.le)

private theorem ball_hi_mem (b : Ball) : b.Mem (b.hi : Real) :=
  And.intro (by exact_mod_cast b.le) le_rfl

private theorem ball_mem_point (q : Rat) : (Ball.point q).Mem (q : Real) :=
  And.intro le_rfl le_rfl

private theorem ball_mem_zero_iff (b : Ball) :
    b.Mem 0 <-> b.lo <= 0 /\ 0 <= b.hi := by
  simp only [Ball.Mem]
  constructor
  . intro h
    exact And.intro (by exact_mod_cast h.1) (by exact_mod_cast h.2)
  . intro h
    exact And.intro (by exact_mod_cast h.1) (by exact_mod_cast h.2)

private theorem gridDown_roundsDown (k : Nat) : RoundsDown (gridDown k) := by
  intro q
  unfold gridDown
  have hp : (0 : Rat) < (2 : Rat) ^ k := by positivity
  have hfl : (Int.floor (q * (2 : Rat) ^ k) : Rat) <= q * (2 : Rat) ^ k := Int.floor_le _
  have h1 := div_le_div_of_nonneg_right hfl hp.le
  have h2 : q * (2 : Rat) ^ k / (2 : Rat) ^ k = q := by field_simp
  linarith

private theorem gridUp_roundsUp (k : Nat) : RoundsUp (gridUp k) := by
  intro q
  unfold gridUp
  have hp : (0 : Rat) < (2 : Rat) ^ k := by positivity
  have hcl : q * (2 : Rat) ^ k <= (Int.ceil (q * (2 : Rat) ^ k) : Rat) := Int.le_ceil _
  have h1 := div_le_div_of_nonneg_right hcl hp.le
  have h2 : q * (2 : Rat) ^ k / (2 : Rat) ^ k = q := by field_simp
  linarith

private theorem gridDown_dyadic (k : Nat) (q : Rat) : Dyadic (gridDown k q) :=
  Exists.intro (Int.floor (q * (2 : Rat) ^ k))
    (Exists.intro (-(k : Int)) (by
      rw [gridDown, zpow_neg, zpow_natCast, div_eq_mul_inv]))

private theorem gridUp_dyadic (k : Nat) (q : Rat) : Dyadic (gridUp k q) :=
  Exists.intro (Int.ceil (q * (2 : Rat) ^ k))
    (Exists.intro (-(k : Int)) (by
      rw [gridUp, zpow_neg, zpow_natCast, div_eq_mul_inv]))

/-- Proves `RealEnclosuresAndRounding`. -/
public theorem realEnclosuresAndRounding : RealEnclosuresAndRounding := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))
  . intro n hn
    cases hn with
    | intro h1 h2 => omega
  . intro b
    exact And.intro (ball_lo_mem b) (ball_hi_mem b)
  . exact ball_mem_point
  . intro lo hi h
    simp [Ball.ofBounds, not_le.mpr h]
  . intro lo hi h
    exact Exists.intro (Ball.mk lo hi h)
      (And.intro (by simp [Ball.ofBounds, h]) (And.intro rfl rfl))
  . intro bits q h
    cases h with
    | intro m h1 =>
      cases h1 with
      | intro e h2 =>
        exact Exists.intro m (Exists.intro e h2.2)
  . intro r b
    refine And.intro ?_ (And.intro (r.downDyadic b.lo) (r.upDyadic b.hi))
    intro x hx
    exact And.intro (le_trans (by exact_mod_cast r.roundsDown b.lo) hx.1)
      (le_trans hx.2 (by exact_mod_cast r.roundsUp b.hi))
  . intro k
    refine And.intro (gridDown_roundsDown k) (And.intro (gridUp_roundsUp k)
      (And.intro (fun q => And.intro (gridDown_dyadic k q) (gridUp_dyadic k q)) ?_))
    exact Exists.intro
      (Rounding.mk (gridDown k) (gridUp k)
        (gridDown_roundsDown k) (gridUp_roundsUp k)
        (gridDown_dyadic k) (gridUp_dyadic k))
      (And.intro rfl rfl)

/-! ## Interval arithmetic helpers -/

private theorem mul_between (lo hi x y : Real) (h1 : lo <= x) (h2 : x <= hi) :
    min (lo * y) (hi * y) <= x * y /\ x * y <= max (lo * y) (hi * y) := by
  rcases le_total 0 y with hy | hy
  . exact And.intro ((min_le_left _ _).trans (mul_le_mul_of_nonneg_right h1 hy))
      ((mul_le_mul_of_nonneg_right h2 hy).trans (le_max_right _ _))
  . exact And.intro ((min_le_right _ _).trans (mul_le_mul_of_nonpos_right h2 hy))
      ((mul_le_mul_of_nonpos_right h1 hy).trans (le_max_left _ _))

private theorem mul_between_left (lo hi y c : Real) (h1 : lo <= y) (h2 : y <= hi) :
    min (c * lo) (c * hi) <= c * y /\ c * y <= max (c * lo) (c * hi) := by
  have h := mul_between lo hi y c h1 h2
  simpa only [mul_comm c] using h

private theorem ball_mem_neg (b : Ball) (x : Real) (h : b.Mem x) : b.neg.Mem (-x) := by
  cases h with
  | intro h1 h2 =>
    simp only [Ball.Mem, Ball.neg]
    push_cast
    exact And.intro (by linarith) (by linarith)

private theorem ball_mem_add (a b : Ball) (x y : Real) (ha : a.Mem x) (hb : b.Mem y) :
    (a.add b).Mem (x + y) := by
  cases ha with
  | intro h1 h2 =>
    cases hb with
    | intro h3 h4 =>
      simp only [Ball.Mem, Ball.add]
      push_cast
      exact And.intro (by linarith) (by linarith)

private theorem ball_mem_sub (a b : Ball) (x y : Real) (ha : a.Mem x) (hb : b.Mem y) :
    (a.sub b).Mem (x - y) := by
  cases ha with
  | intro h1 h2 =>
    cases hb with
    | intro h3 h4 =>
      simp only [Ball.Mem, Ball.sub]
      push_cast
      exact And.intro (by linarith) (by linarith)

private theorem ball_mem_mul (a b : Ball) (x y : Real) (ha : a.Mem x) (hb : b.Mem y) :
    (a.mul b).Mem (x * y) := by
  have hx := mul_between _ _ x y ha.1 ha.2
  have hl := mul_between_left _ _ y (a.lo : Real) hb.1 hb.2
  have hh := mul_between_left _ _ y (a.hi : Real) hb.1 hb.2
  simp only [Ball.Mem, Ball.mul]
  push_cast
  constructor
  . refine le_trans (le_min ?_ ?_) hx.1
    . exact (min_le_left _ _).trans hl.1
    . exact (min_le_right _ _).trans hh.1
  . refine hx.2.trans (max_le ?_ ?_)
    . exact hl.2.trans (le_max_left _ _)
    . exact hh.2.trans (le_max_right _ _)

private theorem ball_reciprocal_zero : (Ball.point 0).reciprocal = .err .divisionByZero := by
  simp [Ball.reciprocal, Ball.point]

private theorem ball_reciprocal_undecided_iff (b : Ball) :
    b.reciprocal = .state .undecided <-> b.Mem 0 /\ Not (b.lo = 0 /\ b.hi = 0) := by
  rw [ball_mem_zero_iff]
  unfold Ball.reciprocal
  split_ifs with h0 h1 <;> simp_all

private theorem ball_reciprocal_err_iff (b : Ball) (e : Error) :
    b.reciprocal = .err e <-> e = .divisionByZero /\ b = Ball.point 0 := by
  unfold Ball.reciprocal
  split_ifs with h0 h1
  . cases h0 with
    | intro hl hh =>
      constructor
      . intro h
        cases h
        exact And.intro rfl (Ball.ext hl hh)
      . intro h
        cases h with
        | intro he _ =>
          subst he
          rfl
  . constructor
    . intro h; cases h
    . intro h
      cases h with
      | intro _ hb =>
        subst hb
        exact absurd (And.intro rfl rfl) h0
  . constructor
    . intro h; cases h
    . intro h
      cases h with
      | intro _ hb =>
        subst hb
        exact absurd (And.intro rfl rfl) h0

private theorem ball_mem_reciprocal (b r : Ball) (x : Real) (h : b.reciprocal = .ok r)
    (hx : b.Mem x) : Ne x 0 /\ r.Mem (1 / x) := by
  have hx1 := hx.1
  have hx2 := hx.2
  unfold Ball.reciprocal at h
  by_cases h0 : b.lo = 0 /\ b.hi = 0
  . simp only [h0] at h; cases h
  simp only [h0, ite_false] at h
  by_cases h1 : b.lo <= 0 /\ 0 <= b.hi
  . simp only [h1] at h; cases h
  simp only [h1, dite_false] at h
  cases h
  simp only [Ball.Mem]
  push_cast
  rcases not_and_or.mp h1 with h1 | h1
  . have hlo : (0 : Real) < b.lo := by exact_mod_cast not_le.mp h1
    have hpos : 0 < x := lt_of_lt_of_le hlo hx1
    exact And.intro hpos.ne'
      (And.intro (one_div_le_one_div_of_le hpos hx2) (one_div_le_one_div_of_le hlo hx1))
  . have hhi : (b.hi : Real) < 0 := by exact_mod_cast not_le.mp h1
    have hneg : x < 0 := lt_of_le_of_lt hx2 hhi
    exact And.intro hneg.ne
      (And.intro (one_div_le_one_div_of_neg_of_le hhi hx2)
        (one_div_le_one_div_of_neg_of_le hneg hx1))

private theorem ball_mem_div (a b q : Ball) (x y : Real) (h : a.div b = .ok q)
    (ha : a.Mem x) (hb : b.Mem y) : Ne y 0 /\ q.Mem (x / y) := by
  unfold Ball.div at h
  cases hr : b.reciprocal with
  | ok r =>
    rw [hr] at h
    cases h
    have hrec := ball_mem_reciprocal b r y hr hb
    refine And.intro hrec.1 ?_
    have hmul := ball_mem_mul a r x (1 / y) ha hrec.2
    rwa [mul_one_div] at hmul
  | err e => rw [hr] at h; cases h
  | state s => rw [hr] at h; cases h

private theorem ball_mem_square (b : Ball) (x : Real) (h : b.Mem x) : b.square.Mem (x ^ 2) := by
  have h1 := h.1
  have h2 := h.2
  unfold Ball.square
  split_ifs with hz
  . simp only [Ball.Mem]
    push_cast
    refine And.intro (sq_nonneg x) ?_
    rcases le_total 0 x with hx | hx
    . exact le_max_of_le_right (by nlinarith)
    . exact le_max_of_le_left (by nlinarith)
  . simp only [Ball.Mem]
    push_cast
    rcases not_and_or.mp hz with hz | hz
    . have hlo : (0 : Real) < b.lo := by exact_mod_cast not_le.mp hz
      exact And.intro ((min_le_left _ _).trans (by nlinarith))
        (le_max_of_le_right (by nlinarith))
    . have hhi : (b.hi : Real) < 0 := by exact_mod_cast not_le.mp hz
      exact And.intro ((min_le_right _ _).trans (by nlinarith))
        (le_max_of_le_left (by nlinarith))

private theorem ball_mem_abs (b : Ball) (x : Real) (h : b.Mem x) : b.abs.Mem |x| := by
  have h1 := h.1
  have h2 := h.2
  have upper : |x| <= max |(b.lo : Real)| |(b.hi : Real)| := by
    rcases le_total 0 x with hx | hx
    . rw [abs_of_nonneg hx]
      exact le_max_of_le_right (h2.trans (le_abs_self _))
    . rw [abs_of_nonpos hx]
      exact le_max_of_le_left ((neg_le_neg h1).trans (neg_le_abs _))
  unfold Ball.abs
  split_ifs with hz
  . simp only [Ball.Mem]
    push_cast
    exact And.intro (abs_nonneg x) upper
  . simp only [Ball.Mem]
    push_cast
    refine And.intro ?_ upper
    rcases not_and_or.mp hz with hz | hz
    . have hlo : (0 : Real) < b.lo := by exact_mod_cast not_le.mp hz
      rw [abs_of_pos hlo, abs_of_pos (hlo.trans_le h1)]
      exact (min_le_left _ _).trans h1
    . have hhi : (b.hi : Real) < 0 := by exact_mod_cast not_le.mp hz
      rw [abs_of_neg hhi, abs_of_neg (h2.trans_lt hhi)]
      exact (min_le_right _ _).trans (neg_le_neg h2)

private theorem ball_mem_npow (b : Ball) (x : Real) (h : b.Mem x) (n : Nat) :
    (b.npow n).Mem (x ^ n) := by
  induction n with
  | zero => simpa [Ball.npow] using ball_mem_point 1
  | succ n ih => rw [pow_succ]; exact ball_mem_mul _ _ _ _ ih h

private theorem point_zero_npow_succ (k : Nat) :
    (Ball.point 0).npow (k + 1) = Ball.point 0 := by
  induction k with
  | zero =>
    apply Ball.ext <;> simp [Ball.npow, Ball.mul, Ball.point]
  | succ k ih =>
    rw [Ball.npow, ih]
    apply Ball.ext <;> simp [Ball.mul, Ball.point]

/-- Proves `IntervalArithmeticInclusion`. -/
public theorem intervalArithmeticInclusion : IntervalArithmeticInclusion := by
  refine And.intro mul_between (And.intro mul_between_left (And.intro ball_mem_neg
    (And.intro ?_ (And.intro ball_reciprocal_zero (And.intro ball_reciprocal_undecided_iff
    (And.intro ball_reciprocal_err_iff (And.intro ball_mem_reciprocal
    (And.intro ?_ (And.intro ball_mem_div (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))))))))))
  . intro a b x y ha hb
    exact And.intro (ball_mem_add a b x y ha hb)
      (And.intro (ball_mem_sub a b x y ha hb) (ball_mem_mul a b x y ha hb))
  . intro a b
    refine And.intro ?_ ?_
    . simp [Ball.div, ball_reciprocal_zero]
    . rw [<- ball_reciprocal_undecided_iff b]
      unfold Ball.div
      cases b.reciprocal with
      | ok r => simp
      | err e => simp
      | state s => cases s <;> simp
  . intro b x hx
    exact And.intro (ball_mem_square b x hx) (ball_mem_abs b x hx)
  . intro a b x
    refine And.intro ?_ ?_
    . intro ha
      simp only [Ball.Mem, Ball.hull]
      push_cast
      exact And.intro ((min_le_left _ _).trans ha.1) (ha.2.trans (le_max_left _ _))
    . intro hb
      simp only [Ball.Mem, Ball.hull]
      push_cast
      exact And.intro ((min_le_right _ _).trans hb.1) (hb.2.trans (le_max_right _ _))
  . intro b x n hx
    exact ball_mem_npow b x hx n
  . intro b n maxExponent h
    simp [Ball.pow, h]
  . intro n maxExponent hn hle
    have hk : 0 < n.natAbs := Int.natAbs_pos.mpr (ne_of_lt hn)
    cases Nat.exists_eq_succ_of_ne_zero (ne_of_gt hk) with
    | intro k hk' =>
      unfold Ball.pow
      simp only [not_lt.mpr hle, not_le.mpr hn, ite_false]
      rw [hk', point_zero_npow_succ]
      exact ball_reciprocal_zero
  . intro b n maxExponent hn hle h0 hne
    have hk : 0 < n.natAbs := Int.natAbs_pos.mpr (ne_of_lt hn)
    unfold Ball.pow
    simp only [not_lt.mpr hle, not_le.mpr hn, ite_false]
    rw [ball_reciprocal_undecided_iff]
    refine And.intro ?_ ?_
    . have hzm := ball_mem_npow b 0 h0 n.natAbs
      rwa [zero_pow (ne_of_gt hk)] at hzm
    . intro hp
      have hlo_hi : Ne b.lo 0 \/ Ne b.hi 0 := by
        by_contra h
        simp only [not_or, ne_eq, not_not] at h
        exact hne h
      rcases hlo_hi with hne1 | hne2
      . have hne1' : Ne (b.lo : Real) 0 := by exact_mod_cast hne1
        have hmem := ball_mem_npow b (b.lo : Real) (ball_lo_mem b) n.natAbs
        simp only [Ball.Mem, hp.1, hp.2, Rat.cast_zero] at hmem
        exact hne1' (eq_zero_of_pow_eq_zero (le_antisymm hmem.2 hmem.1))
      . have hne2' : Ne (b.hi : Real) 0 := by exact_mod_cast hne2
        have hmem := ball_mem_npow b (b.hi : Real) (ball_hi_mem b) n.natAbs
        simp only [Ball.Mem, hp.1, hp.2, Rat.cast_zero] at hmem
        exact hne2' (eq_zero_of_pow_eq_zero (le_antisymm hmem.2 hmem.1))
  . intro b r x n maxExponent h hx
    unfold Ball.pow at h
    by_cases h1 : maxExponent < n.natAbs
    . simp only [h1, ite_true] at h; cases h
    simp only [h1, ite_false] at h
    by_cases h2 : 0 <= n
    . simp only [h2, ite_true] at h; cases h
      refine And.intro (fun hn => absurd h2 (not_le.mpr hn)) ?_
      rw [<- Int.natAbs_of_nonneg h2, zpow_natCast]
      exact ball_mem_npow b x hx _
    . simp only [h2, ite_false] at h
      have hn : n < 0 := not_le.mp h2
      have hrec := ball_mem_reciprocal _ _ _ h (ball_mem_npow b x hx n.natAbs)
      refine And.intro (fun _ => (pow_ne_zero_iff (by omega)).mp hrec.1) ?_
      rw [show n = -(n.natAbs : Int) by rw [Int.ofNat_natAbs_of_nonpos hn.le]; ring,
        zpow_neg, zpow_natCast, <- one_div]
      exact hrec.2

/-! ## Complex rectangle helpers -/

private theorem rect_mem_zero_iff (r : Rect) :
    r.Mem 0 <-> (r.re.lo <= 0 /\ 0 <= r.re.hi) /\ (r.im.lo <= 0 /\ 0 <= r.im.hi) := by
  simp only [Rect.Mem, Complex.zero_re, Complex.zero_im, ball_mem_zero_iff]

private theorem ball_square_lo_nonneg (b : Ball) : 0 <= b.square.lo := by
  unfold Ball.square
  split_ifs
  . exact le_rfl
  . exact le_min (sq_nonneg _) (sq_nonneg _)

private theorem ball_square_lo_pos {b : Ball} (h : Not (b.lo <= 0 /\ 0 <= b.hi)) :
    0 < b.square.lo := by
  unfold Ball.square
  simp only [h, ite_false]
  rcases not_and_or.mp h with h1 | h1
  . have hlo : 0 < b.lo := not_le.mp h1
    have hhi : 0 < b.hi := lt_of_lt_of_le hlo b.le
    exact lt_min (sq_pos_of_pos hlo) (sq_pos_of_pos hhi)
  . have hhi : b.hi < 0 := not_le.mp h1
    have hlo : b.lo < 0 := lt_of_le_of_lt b.le hhi
    exact lt_min (sq_pos_of_neg hlo) (sq_pos_of_neg hhi)

private theorem rect_normSq_lo_pos {r : Rect}
    (h : Not ((r.re.lo <= 0 /\ 0 <= r.re.hi) /\ (r.im.lo <= 0 /\ 0 <= r.im.hi))) :
    0 < r.normSq.lo := by
  simp only [Rect.normSq, Ball.add]
  rcases not_and_or.mp h with hre | him
  . exact add_pos_of_pos_of_nonneg (ball_square_lo_pos hre) (ball_square_lo_nonneg r.im)
  . exact add_pos_of_nonneg_of_pos (ball_square_lo_nonneg r.re) (ball_square_lo_pos him)

private theorem ball_reciprocal_ok_of_lo_pos {b : Ball} (h : 0 < b.lo) :
    exists inv, b.reciprocal = .ok inv := by
  have h1 : Not (b.lo = 0 /\ b.hi = 0) := fun hp => (ne_of_gt h) hp.1
  have h2 : Not (b.lo <= 0 /\ 0 <= b.hi) := fun hp => (not_le.mpr h) hp.1
  unfold Ball.reciprocal
  simp only [h1, h2, ite_false, dite_false]
  exact Exists.intro _ rfl

private theorem rect_mem_mul (a b : Rect) (z w : Complex) (ha : a.Mem z) (hb : b.Mem w) :
    (a.mul b).Mem (z * w) := by
  refine And.intro ?_ ?_
  . rw [Complex.mul_re]
    exact ball_mem_sub _ _ _ _ (ball_mem_mul _ _ _ _ ha.1 hb.1) (ball_mem_mul _ _ _ _ ha.2 hb.2)
  . rw [Complex.mul_im]
    exact ball_mem_add _ _ _ _ (ball_mem_mul _ _ _ _ ha.1 hb.2) (ball_mem_mul _ _ _ _ ha.2 hb.1)

private theorem rect_mem_normSq (r : Rect) (z : Complex) (h : r.Mem z) :
    r.normSq.Mem (z.re ^ 2 + z.im ^ 2) :=
  ball_mem_add _ _ _ _ (ball_mem_square r.re z.re h.1) (ball_mem_square r.im z.im h.2)

private theorem rect_reciprocal_zero : (Rect.point 0 0).reciprocal = .err .divisionByZero := by
  simp [Rect.reciprocal, Rect.point, Ball.point]

private theorem rect_reciprocal_undecided_iff (r : Rect) :
    r.reciprocal = .state .undecided <->
      r.Mem 0 /\ Not (r.re.lo = 0 /\ r.re.hi = 0 /\ r.im.lo = 0 /\ r.im.hi = 0) := by
  rw [rect_mem_zero_iff]
  unfold Rect.reciprocal
  split_ifs with h0 h1
  . simp [h0]
  . simp [h0, h1]
  . cases ball_reciprocal_ok_of_lo_pos (rect_normSq_lo_pos h1) with
    | intro inv hinv => simp [Ball.div, hinv, h1]

private theorem rect_reciprocal_err_iff (r : Rect) (e : Error) :
    r.reciprocal = .err e <-> e = .divisionByZero /\ r = Rect.point 0 0 := by
  unfold Rect.reciprocal
  split_ifs with h0 h1
  . constructor
    . intro h; cases h
      exact And.intro rfl (Rect.ext (Ball.ext h0.1 h0.2.1) (Ball.ext h0.2.2.1 h0.2.2.2))
    . intro h
      cases h with
      | intro he _ => subst he; rfl
  . constructor
    . intro h; cases h
    . intro h
      cases h with
      | intro _ hr =>
        subst hr
        exact absurd (And.intro rfl (And.intro rfl (And.intro rfl rfl))) h0
  . cases ball_reciprocal_ok_of_lo_pos (rect_normSq_lo_pos h1) with
    | intro inv hinv =>
      simp only [Ball.div, hinv]
      constructor
      . intro h; cases h
      . intro h
        cases h with
        | intro _ hr =>
          subst hr
          exact absurd (And.intro rfl (And.intro rfl (And.intro rfl rfl))) h0

private theorem rect_mem_reciprocal (r inv : Rect) (z : Complex)
    (h : r.reciprocal = .ok inv) (hz : r.Mem z) : Ne z 0 /\ inv.Mem (1 / z) := by
  unfold Rect.reciprocal at h
  by_cases h0 : r.re.lo = 0 /\ r.re.hi = 0 /\ r.im.lo = 0 /\ r.im.hi = 0
  . simp only [h0] at h; cases h
  simp only [h0, ite_false] at h
  by_cases h1 : (r.re.lo <= 0 /\ 0 <= r.re.hi) /\ (r.im.lo <= 0 /\ 0 <= r.im.hi)
  . simp only [h1] at h; cases h
  simp only [h1, ite_false] at h
  have hnorm : r.normSq.Mem (z.re ^ 2 + z.im ^ 2) := rect_mem_normSq r z hz
  cases ball_reciprocal_ok_of_lo_pos (rect_normSq_lo_pos h1) with
  | intro ninv hninv =>
    have hreDiv : r.re.div r.normSq = .ok (r.re.mul ninv) := by simp [Ball.div, hninv]
    have himDiv : r.im.neg.div r.normSq = .ok (r.im.neg.mul ninv) := by simp [Ball.div, hninv]
    rw [hreDiv, himDiv] at h
    cases h
    have hre := ball_mem_div r.re r.normSq _ z.re (z.re ^ 2 + z.im ^ 2) hreDiv hz.1 hnorm
    have him := ball_mem_div r.im.neg r.normSq _ (-z.im) (z.re ^ 2 + z.im ^ 2)
      himDiv (ball_mem_neg r.im z.im hz.2) hnorm
    have hz_ne : Ne z 0 := by
      intro hz0
      subst hz0
      simp at hre
    refine And.intro hz_ne ?_
    have hns_eq : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by
      simp [Complex.normSq_apply, sq]
    refine And.intro ?_ ?_
    . rw [one_div, Complex.inv_re, hns_eq]
      exact hre.2
    . rw [one_div, Complex.inv_im, hns_eq]
      exact him.2

/-- Proves `ComplexRectangleInclusion`. -/
public theorem complexRectangleInclusion : ComplexRectangleInclusion := by
  refine And.intro ?_ (And.intro ?_ (And.intro rect_reciprocal_zero
    (And.intro rect_reciprocal_undecided_iff (And.intro rect_reciprocal_err_iff
    (And.intro rect_mem_reciprocal ?_)))))
  . intro r z hz
    refine And.intro ?_ (And.intro ?_ (rect_mem_normSq r z hz))
    . exact And.intro (by rw [Complex.neg_re]; exact ball_mem_neg r.re z.re hz.1)
        (by rw [Complex.neg_im]; exact ball_mem_neg r.im z.im hz.2)
    . exact And.intro hz.1 (ball_mem_neg r.im z.im hz.2)
  . intro a b z w ha hb
    refine And.intro ?_ (And.intro ?_ (rect_mem_mul a b z w ha hb))
    . exact And.intro (by rw [Complex.add_re]; exact ball_mem_add _ _ _ _ ha.1 hb.1)
        (by rw [Complex.add_im]; exact ball_mem_add _ _ _ _ ha.2 hb.2)
    . exact And.intro (by rw [Complex.sub_re]; exact ball_mem_sub _ _ _ _ ha.1 hb.1)
        (by rw [Complex.sub_im]; exact ball_mem_sub _ _ _ _ ha.2 hb.2)
  . intro a b q z w h ha hb
    unfold Rect.div at h
    cases hr : b.reciprocal with
    | ok inv =>
      rw [hr] at h
      cases h
      have hrec := rect_mem_reciprocal b inv w hr hb
      refine And.intro hrec.1 ?_
      have hm := rect_mem_mul a inv z (1 / w) ha hrec.2
      rwa [mul_one_div] at hm
    | err e => rw [hr] at h; cases h
    | state s => rw [hr] at h; cases h

/-! ## Monotone kernels -/

private theorem mem_of_monotoneOn {f : Real -> Real} {S : Set Real} (hf : MonotoneOn f S)
    (b r : Ball) (hb : b.Inside S) (hr : KernelResult f b r) (x : Real) (hx : b.Mem x) :
    r.Mem (f x) :=
  And.intro (hr.1.trans (hf (hb _ (ball_lo_mem b)) (hb _ hx) hx.1))
    ((hf (hb _ hx) (hb _ (ball_hi_mem b)) hx.2).trans hr.2)

private theorem mem_of_monotone {f : Real -> Real} (hf : Monotone f)
    (b r : Ball) (hr : KernelResult f b r) (x : Real) (hx : b.Mem x) :
    r.Mem (f x) :=
  mem_of_monotoneOn (hf.monotoneOn Set.univ) b r (fun _ _ => trivial) hr x hx

/-- Proves `MonotoneKernelsInclusion`. -/
public theorem monotoneKernelsInclusion : MonotoneKernelsInclusion := by
  refine And.intro (fun _ _ hf b r hb hr x hx => mem_of_monotoneOn hf b r hb hr x hx)
    (And.intro (fun _ hf b r hr x hx => mem_of_monotone hf b r hr x hx)
    (And.intro (fun b r hr x hx => mem_of_monotone Real.exp_monotone b r hr x hx)
    (And.intro (fun b r hr x hx => mem_of_monotone Real.arctan_mono b r hr x hx)
    (And.intro (fun b r hb hr x hx =>
      mem_of_monotoneOn Real.strictMonoOn_log.monotoneOn b r hb hr x hx)
    (And.intro (fun b r hb hr x hx =>
      mem_of_monotoneOn (Real.sqrt_monotone.monotoneOn _) b r hb hr x hx)
    (And.intro ?_ (And.intro ?_ ?_)))))))
  . intro n hn
    have hmono : MonotoneOn (rootFn n) (Set.Ici 0) := by
      intro x hx y _ hxy
      unfold rootFn
      have hpos : (0 : Real) <= 1 / (n : Real) := by
        have hn' : 0 < n := Nat.pos_of_ne_zero hn
        positivity
      exact Real.rpow_le_rpow hx hxy hpos
    refine And.intro ?_ (And.intro hmono ?_)
    . intro x hx
      unfold rootFn
      rw [one_div]
      exact Real.rpow_inv_natCast_pow hx hn
    . intro b r hb hr x hx
      exact mem_of_monotoneOn hmono b r hb hr x hx
  . intro b r hb hr x hx
    exact mem_of_monotoneOn (Real.monotone_arcsin.monotoneOn _) b r hb hr x hx
  . intro p r hp x hr
    have h := ball_mem_sub _ _ _ _ (ball_mem_mul _ _ _ _ (ball_mem_point (1 / 2)) hp) hr
    have e : Real.arccos x = ((1 / 2 : Rat) : Real) * Real.pi - Real.arcsin x := by
      rw [Real.arccos_eq_pi_div_two_sub_arcsin]
      push_cast
      ring
    rw [e]
    exact h

end Kalyx.Proofs.Enclosures.Arithmetic
