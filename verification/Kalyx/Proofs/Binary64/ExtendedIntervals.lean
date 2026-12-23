module

public import Kalyx.Statements.Binary64.Interval
import Kalyx.Proofs.Binary64.ExtendedReals
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.Operations
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalars: lemmas about intervals with extended endpoints

Helper module of the interval proofs; it registers nothing. It holds the
outward rounding of extended endpoints, the zero test, inclusion for every
operation of `XInterval`, and the readings of `ofInterval` that carry the
operations on extended endpoints over to real ones.
-/

namespace Kalyx.Proofs.Binary64.ExtendedIntervals

open Kalyx.Spec.Binary64
open Kalyx.Proofs.Binary64.ExtendedReals
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.Operations

variable {F : Format} {R : RoundingPair}

/-! ## Outward rounding -/

public theorem directed_outward (F : Format) : F.directed.Outward F :=
  And.intro (fun _ h => down_le F h) (fun _ h => le_up F h)

public theorem rd_coe {x : Real} (h : -F.maxFinite <= x) :
    XInterval.rd F R (x : EReal) = (R.rd x : EReal) := by
  simp [XInterval.rd, not_lt.2 h]

public theorem ru_coe {x : Real} (h : x <= F.maxFinite) :
    XInterval.ru F R (x : EReal) = (R.ru x : EReal) := by
  simp [XInterval.ru, not_lt.2 h]

public theorem rd_le (hR : R.Outward F) (u : EReal) : XInterval.rd F R u <= u := by
  unfold XInterval.rd
  split_ifs with h1 h2 h3
  . exact bot_le
  . exact h2.ge
  . exact bot_le
  . exact (EReal.coe_le_coe_iff.2 (hR.1 _ (not_lt.1 h3))).trans_eq (EReal.coe_toReal h2 h1)

public theorem le_ru (hR : R.Outward F) (u : EReal) : u <= XInterval.ru F R u := by
  unfold XInterval.ru
  split_ifs with h1 h2 h3
  . exact h1.le
  . exact le_top
  . exact le_top
  . exact (EReal.coe_toReal h2 h1).symm.trans_le (EReal.coe_le_coe_iff.2 (hR.2 _ (not_lt.1 h3)))

public theorem outward_contains (hR : R.Outward F) {Z : XInterval} {x : Real} (h : Z.Contains x) :
    (XInterval.outward F R Z).Contains x :=
  And.intro ((rd_le hR _).trans h.1) (h.2.trans (le_ru hR _))

/-- The directed roundings of a real, read in the extended reals. -/
public theorem round_toEReal (F : Format) (x : Real) :
    (F.round .down x).toEReal = some (XInterval.rd F F.directed (x : EReal)) /\
      (F.round .up x).toEReal = some (XInterval.ru F F.directed (x : EReal)) := by
  have hread : forall (a : Fp F) (y : Real), a.toReal = some y -> a.toEReal = some (y : EReal) := by
    intro a y h
    cases a <;> simp_all [Fp.toReal, Fp.toEReal]
    rw [<- h]
    rfl
  have h0 := maxFinite_pos F
  constructor
  . by_cases h : x < -F.maxFinite
    . simp [Format.round, XInterval.rd, h, (h.trans (neg_neg_of_pos h0)).ne, Fp.toEReal]
    . rw [rd_coe (not_lt.1 h)]
      exact hread _ _ (round_down_toReal F (not_lt.1 h))
  . by_cases h : F.maxFinite < x
    . simp [Format.round, XInterval.ru, h, (h0.trans h).ne', Fp.toEReal]
    . rw [ru_coe (not_lt.1 h)]
      exact hread _ _ (round_up_toReal F (not_lt.1 h))

/-! ## Negation and the zero test -/

public theorem neg_contains (X : XInterval) (x : Real) :
    X.neg.Contains (-x) <-> X.Contains x := by
  unfold XInterval.Contains XInterval.neg
  rw [EReal.coe_neg, EReal.neg_le_neg_iff, EReal.neg_le_neg_iff]
  exact and_comm

public theorem neg_neg_interval (X : XInterval) : X.neg.neg = X := by
  simp [XInterval.neg]

public theorem neg_valid (X : XInterval) : X.neg.Valid <-> X.Valid := by
  unfold XInterval.Valid XInterval.neg
  rw [EReal.neg_le_neg_iff, Ne, Ne, EReal.neg_eq_top_iff, EReal.neg_eq_bot_iff]
  exact and_congr_right fun _ => and_comm

public theorem isZero_nonzero_iff (X : XInterval) :
    X.isZero = .nonzero <-> 0 < X.lo \/ X.hi < 0 := by
  unfold XInterval.isZero
  split_ifs <;> simp_all

public theorem isZero_undecided_iff (X : XInterval) :
    X.isZero = .undecided () <-> Not (0 < X.lo \/ X.hi < 0) /\ Not (X.lo = 0 /\ X.hi = 0) := by
  unfold XInterval.isZero
  split_ifs <;> simp_all

public theorem isZero_zero_iff (X : XInterval) : X.isZero = .zero <-> X.lo = 0 /\ X.hi = 0 := by
  unfold XInterval.isZero
  split_ifs with h1 h2
  . refine Iff.intro (fun h => by simp at h) (fun h => ?_)
    rw [h.1, h.2] at h1
    simp at h1
  . simp [h2]
  . simp [h2]

public theorem contains_zero_iff (X : XInterval) :
    X.Contains 0 <-> Not (0 < X.lo \/ X.hi < 0) := by
  simp [XInterval.Contains]

/-- An interval that encloses exactly the reals with a property has the
endpoints of its hull. -/
private theorem hull_unique {X Y : XInterval} {S : Real -> Prop} (hX : X.IsHull S)
    (hY : Y.IsHull S) : X.lo = Y.lo /\ X.hi = Y.hi :=
  And.intro (hX.1.unique hY.1) (hX.2.unique hY.2)

public theorem isZero_valid {X : XInterval} (hX : X.Valid) :
    (X.isZero = .nonzero <-> Not (X.Contains 0)) /\
      (X.isZero = .zero <-> forall x : Real, X.Contains x <-> x = 0) /\
      (X.isZero = .undecided () <-> X.Contains 0 /\ exists x : Real, X.Contains x /\ Ne x 0) := by
  have h1 : X.isZero = .nonzero <-> Not (X.Contains 0) := by
    rw [isZero_nonzero_iff, contains_zero_iff, not_not]
  have h2 : X.isZero = .zero <-> forall x : Real, X.Contains x <-> x = 0 := by
    rw [isZero_zero_iff]
    constructor
    . intro h x
      unfold XInterval.Contains
      rw [h.1, h.2, EReal.coe_nonneg, <- EReal.coe_zero, EReal.coe_le_coe_iff]
      exact Iff.intro (fun h => le_antisymm h.2 h.1) (fun h => by simp [h])
    . intro h
      have h3 : (XInterval.mk 0 0).IsHull X.Contains := by
        have h4 := isHull_self (X := XInterval.mk 0 0) (by simp [XInterval.Valid])
        have h5 : (XInterval.mk 0 0).Contains = X.Contains := by
          funext x
          refine propext (Iff.trans ?_ (h x).symm)
          simp only [XInterval.Contains, <- EReal.coe_zero, EReal.coe_le_coe_iff]
          exact Iff.intro (fun h => le_antisymm h.2 h.1) (fun h => by simp [h])
        rwa [h5] at h4
      exact hull_unique (isHull_self hX) h3
  refine And.intro h1 (And.intro h2 ?_)
  constructor
  . intro h
    have h3 : X.Contains 0 := by
      by_contra hc
      rw [h1.2 hc] at h
      simp at h
    refine And.intro h3 (by_contra fun hc => ?_)
    have h4 := h2.2 fun x => Iff.intro
      (fun hx => by_contra fun h0 => hc (Exists.intro x (And.intro hx h0))) (fun hx => hx ▸ h3)
    rw [h4] at h
    simp at h
  . intro h
    rw [isZero_undecided_iff]
    refine And.intro ((contains_zero_iff X).1 h.1) fun hc => ?_
    match h.2 with
    | Exists.intro x hx => exact hx.2 ((h2.1 ((isZero_zero_iff X).2 hc) x).1 hx.1)

/-! ## Inclusion -/

public theorem add_contains {X Y : XInterval} {x y : Real} (hx : X.Contains x)
    (hy : Y.Contains y) :
    (XInterval.mk (X.lo + Y.lo) (X.hi + Y.hi)).Contains (x + y) := by
  unfold XInterval.Contains
  rw [EReal.coe_add]
  exact And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

public theorem sub_eq_add_neg_interval (F : Format) (R : RoundingPair) (X Y : XInterval) :
    XInterval.sub F R X Y = XInterval.add F R X Y.neg := by
  simp only [XInterval.sub, XInterval.add, XInterval.neg, sub_eq_add_neg]

public theorem sub_contains {X Y : XInterval} {x y : Real} (hx : X.Contains x)
    (hy : Y.Contains y) :
    (XInterval.mk (X.lo - Y.hi) (X.hi - Y.lo)).Contains (x - y) := by
  have h := add_contains hx ((neg_contains Y y).2 hy)
  simpa only [XInterval.neg, <- sub_eq_add_neg] using h

public theorem mul_contains {X Y : XInterval} {x y : Real} (hx : X.Contains x)
    (hy : Y.Contains y) : (XInterval.mulRange X Y).Contains (x * y) := by
  unfold XInterval.Contains
  rw [EReal.coe_mul]
  exact mulRange_bounds hx.1 hx.2 hy.1 hy.2

public theorem div_contains {X Y : XInterval} {x y : Real} (h : 0 < Y.lo \/ Y.hi < 0)
    (hx : X.Contains x) (hy : Y.Contains y) :
    Ne y 0 /\ (XInterval.divRange X Y).Contains (x / y) := by
  have h1 := inverse_contains h hy
  rw [divRange_eq, div_eq_mul_inv]
  exact And.intro h1.1 (mul_contains hx h1.2)

/-- What a value of the quotient is, and what its other outcomes are. -/
public theorem div_eq (F : Format) (R : RoundingPair) (X Y : XInterval) :
    (XInterval.div F R X Y = .fault .divisionByZero <-> Y.isZero = .zero) /\
      (XInterval.div F R X Y = .undecided <-> Y.isZero = .undecided ()) /\
      (Y.isZero = .nonzero ->
        XInterval.div F R X Y = .value (XInterval.outward F R (XInterval.divRange X Y))) := by
  unfold XInterval.div
  cases Y.isZero <;> simp

public theorem div_value {X Y K : XInterval} (h : XInterval.div F R X Y = .value K) :
    (0 < Y.lo \/ Y.hi < 0) /\ K = XInterval.outward F R (XInterval.divRange X Y) := by
  unfold XInterval.div at h
  cases hz : Y.isZero <;> simp only [hz, reduceCtorEq, IntervalOutcome.value.injEq] at h
  exact And.intro ((isZero_nonzero_iff Y).1 hz) h.symm

/-- The reciprocal is the quotient of `[1, 1]`. -/
public theorem recip_eq_div (F : Format) (R : RoundingPair) {Y : XInterval} (hY : Y.lo <= Y.hi) :
    XInterval.recip F R Y = XInterval.div F R XInterval.one Y := by
  unfold XInterval.recip XInterval.div
  cases hz : Y.isZero with
  | nonzero =>
    have h := inverse_le hY ((isZero_nonzero_iff Y).1 hz)
    simp only [XInterval.divRange, XInterval.one, one_div, min_self, max_self]
    unfold inverse at h
    rw [min_eq_right h, max_eq_left h]
  | _ => rfl

/-! ## Square roots -/

public theorem sqrt_value {X K : XInterval} (h : XInterval.sqrt F R X = .value K) :
    0 <= X.lo /\ K = XInterval.outward F R
      (XInterval.mk (XInterval.sqrtEndpoint X.lo) (XInterval.sqrtEndpoint X.hi)) := by
  unfold XInterval.sqrt at h
  split_ifs at h with h1 h2
  exact And.intro (not_lt.1 h2) (IntervalOutcome.value.inj h).symm

/-- The outcomes of the square root of a valid interval. -/
public theorem sqrt_valid (F : Format) (R : RoundingPair) {X : XInterval} (hX : X.Valid) :
    (XInterval.sqrt F R X = .fault .outsideDomain <-> X.hi < 0) /\
      (XInterval.sqrt F R X = .undecided <-> X.lo < 0 /\ 0 <= X.hi) /\
      (0 <= X.lo -> XInterval.sqrt F R X = .value (XInterval.outward F R
        (XInterval.mk (XInterval.sqrtEndpoint X.lo) (XInterval.sqrtEndpoint X.hi)))) := by
  unfold XInterval.sqrt
  have h := hX.1
  split_ifs with h1 h2
  . exact And.intro (by simp [h1]) (And.intro (by simp [h1]) fun h3 =>
      absurd h1 (not_lt.2 (h3.trans h)))
  . exact And.intro (by simp [not_lt.1 h1]) (And.intro (by simp [h2, not_lt.1 h1]) fun h3 =>
      absurd h2 (not_lt.2 h3))
  . exact And.intro (by simp [not_lt.1 h1]) (And.intro (by simp [not_lt.1 h2]) fun _ => rfl)

/-- The signs of the endpoints of a valid interval, in terms of the enclosed
reals. -/
public theorem sign_of_contained {X : XInterval} (hX : X.Valid) :
    (X.hi < 0 <-> forall x : Real, X.Contains x -> x < 0) /\
      (X.lo < 0 <-> exists x : Real, X.Contains x /\ x < 0) /\
      (0 <= X.lo <-> forall x : Real, X.Contains x -> 0 <= x) /\
      (0 <= X.hi <-> exists x : Real, X.Contains x /\ 0 <= x) := by
  have h1 : X.lo < 0 -> exists x : Real, X.Contains x /\ x < 0 := by
    intro h
    match EReal.lt_iff_exists_real_btwn.1 h, (valid_iff X).1 hX with
    | Exists.intro r hr, Exists.intro x hx =>
      refine Exists.intro (min r x) (And.intro (And.intro ?_ ?_)
        ((min_le_left r x).trans_lt (EReal.coe_neg'.1 hr.2)))
      . rcases min_choice r x with h2 | h2 <;> rw [h2]
        . exact hr.1.le
        . exact hx.1
      . exact (EReal.coe_le_coe_iff.2 (min_le_right r x)).trans hx.2
  have h2 : 0 <= X.hi -> exists x : Real, X.Contains x /\ 0 <= x := by
    intro h
    match (valid_iff X).1 hX with
    | Exists.intro x hx =>
      refine Exists.intro (max 0 x) (And.intro (And.intro ?_ ?_) (le_max_left 0 x))
      . exact hx.1.trans (EReal.coe_le_coe_iff.2 (le_max_right 0 x))
      . rcases max_choice 0 x with h3 | h3 <;> rw [h3]
        . exact h
        . exact hx.2
  have h3 : forall x : Real, X.Contains x -> x < 0 -> X.lo < 0 :=
    fun x hx h => hx.1.trans_lt (EReal.coe_neg'.2 h)
  have h4 : forall x : Real, X.Contains x -> 0 <= x -> 0 <= X.hi :=
    fun x hx h => (EReal.coe_nonneg.2 h).trans hx.2
  refine And.intro (Iff.intro (fun h x hx => not_le.1 fun h0 => absurd h (not_lt.2 (h4 x hx h0)))
    fun h => not_le.1 fun h0 => ?_) (And.intro (Iff.intro h1 fun h => ?_)
    (And.intro (Iff.intro (fun h x hx => not_lt.1 fun h0 => absurd (h3 x hx h0) (not_lt.2 h))
      fun h => not_lt.1 fun h0 => ?_) (Iff.intro h2 fun h => ?_)))
  . match h2 h0 with
    | Exists.intro x hx => exact absurd (h x hx.1) (not_lt.2 hx.2)
  . match h with
    | Exists.intro x hx => exact h3 x hx.1 hx.2
  . match h1 h0 with
    | Exists.intro x hx => exact absurd (h x hx.1) (not_le.2 hx.2)
  . match h with
    | Exists.intro x hx => exact h4 x hx.1 hx.2

/-! ## Intervals with real endpoints -/

public theorem ofInterval_contains (I : Interval) (x : Real) :
    (XInterval.ofInterval I).Contains x <-> I.Contains x := by
  simp only [XInterval.Contains, XInterval.ofInterval, EReal.coe_le_coe_iff, Interval.Contains]

public theorem ofInterval_isZero (I : Interval) : (XInterval.ofInterval I).isZero = I.isZero := by
  simp only [XInterval.isZero, XInterval.ofInterval, Interval.isZero, EReal.coe_pos,
    EReal.coe_neg', EReal.coe_eq_zero]

public theorem ofInterval_excludes {I : Interval} (h : 0 < I.lo \/ I.hi < 0) :
    0 < (XInterval.ofInterval I).lo \/ (XInterval.ofInterval I).hi < 0 :=
  h.imp EReal.coe_pos.2 EReal.coe_neg'.2

public theorem ofInterval_mulRange (I J : Interval) :
    XInterval.mulRange (XInterval.ofInterval I) (XInterval.ofInterval J) =
      XInterval.ofInterval (Interval.mk (Interval.mulLo I J) (Interval.mulHi I J)) := by
  have hm := EReal.coe_strictMono.monotone
  simp only [XInterval.mulRange, XInterval.ofInterval, Interval.mulLo, Interval.mulHi, hm.map_min,
    hm.map_max, EReal.coe_mul]

public theorem ofInterval_divRange (I J : Interval) :
    XInterval.divRange (XInterval.ofInterval I) (XInterval.ofInterval J) =
      XInterval.ofInterval (Interval.mk (Interval.divLo I J) (Interval.divHi I J)) := by
  have hm := EReal.coe_strictMono.monotone
  simp only [XInterval.divRange, XInterval.ofInterval, Interval.divLo, Interval.divHi, hm.map_min,
    hm.map_max, EReal.coe_div]

public theorem outward_ofInterval {I : Interval} (h1 : -F.maxFinite <= I.lo)
    (h2 : I.hi <= F.maxFinite) :
    XInterval.outward F R (XInterval.ofInterval I) =
      XInterval.ofInterval (Interval.mk (R.rd I.lo) (R.ru I.hi)) := by
  simp only [XInterval.outward, XInterval.ofInterval, rd_coe h1, ru_coe h2]

end Kalyx.Proofs.Binary64.ExtendedIntervals
