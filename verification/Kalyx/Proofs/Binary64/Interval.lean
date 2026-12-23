module

public import Kalyx.Statements.Binary64.Interval
import Kalyx.Proofs.Binary64.ExtendedIntervals
import Kalyx.Proofs.Binary64.ExtendedReals
import Kalyx.Proofs.Binary64.Format
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalars: proofs for intervals with exact endpoints

Proves `BoundedIntervalOperations` and `ExtendedIntervalOperations` of
`Kalyx.Statements.Binary64.Interval`. The range of an operation is found once,
for extended endpoints (`Kalyx.Proofs.Binary64.ExtendedReals`); where no exact
endpoint leaves the finite range, the operations on real endpoints are these,
which gives their inclusion as well.
-/

namespace Kalyx.Proofs.Binary64.Interval

open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64
open Kalyx.Proofs.Binary64.ExtendedIntervals
open Kalyx.Proofs.Binary64.ExtendedReals
open Kalyx.Proofs.Binary64.Format

/-! ## Outcomes of the partial operations -/

private theorem recip_outcomes (R : RoundingPair) (J K : Interval) :
    (Interval.recip R J = .value K <->
      J.lo <= J.hi /\ (0 < J.lo \/ J.hi < 0) /\
      K = Interval.mk (R.rd (1 / J.hi)) (R.ru (1 / J.lo))) /\
    (Interval.recip R J = .fault .divisionByZero <-> J.lo = 0 /\ J.hi = 0) /\
    (Interval.recip R J = .undecided <-> J.lo <= 0 /\ 0 <= J.hi /\ Not (J.lo = 0 /\ J.hi = 0)) /\
    (Interval.recip R J = .fault .invalidInterval <-> J.hi < J.lo) /\
    Ne (Interval.recip R J) (.fault .outsideDomain) := by
  unfold Interval.recip
  grind

private theorem div_outcomes (R : RoundingPair) (I J K : Interval) :
    (Interval.div R I J = .value K <->
      J.lo <= J.hi /\ (0 < J.lo \/ J.hi < 0) /\
      K = Interval.mk (R.rd (Interval.divLo I J)) (R.ru (Interval.divHi I J))) /\
    (forall k : ScalarFault,
      Interval.div R I J = .fault k <-> Interval.recip R J = .fault k) /\
    (Interval.div R I J = .undecided <-> Interval.recip R J = .undecided) := by
  unfold Interval.div Interval.recip
  grind

private theorem sqrt_outcomes (R : RoundingPair) (I K : Interval) :
    (Interval.sqrt R I = .value K <->
      I.lo <= I.hi /\ 0 <= I.lo /\
      K = Interval.mk (R.rd (Real.sqrt I.lo)) (R.ru (Real.sqrt I.hi))) /\
    (Interval.sqrt R I = .fault .outsideDomain <-> I.lo <= I.hi /\ I.hi < 0) /\
    (Interval.sqrt R I = .undecided <-> I.lo < 0 /\ 0 <= I.hi) /\
    (Interval.sqrt R I = .fault .invalidInterval <-> I.hi < I.lo) /\
    Ne (Interval.sqrt R I) (.fault .divisionByZero) := by
  unfold Interval.sqrt
  grind

private theorem isZero_outcomes (I : Interval) :
    (I.isZero = .nonzero <-> 0 < I.lo \/ I.hi < 0) /\
    (I.isZero = .zero <-> I.lo = 0 /\ I.hi = 0) /\
    (forall x : Real, I.Contains x -> I.isZero.Sound (x = 0)) := by
  unfold Interval.isZero Interval.Contains Kalyx.Spec.Fields.ZeroTest.Sound
  grind

/-! ## Operations on real endpoints within the extended ones -/

variable {F : Format} {R : RoundingPair} {I J K : Interval}

private theorem add_ofInterval (h1 : -F.maxFinite <= I.lo + J.lo)
    (h2 : I.hi + J.hi <= F.maxFinite) :
    XInterval.add F R (XInterval.ofInterval I) (XInterval.ofInterval J) =
      XInterval.ofInterval (Interval.add R I J) :=
  outward_ofInterval (I := Interval.mk (I.lo + J.lo) (I.hi + J.hi)) h1 h2

private theorem sub_ofInterval (h1 : -F.maxFinite <= I.lo - J.hi)
    (h2 : I.hi - J.lo <= F.maxFinite) :
    XInterval.sub F R (XInterval.ofInterval I) (XInterval.ofInterval J) =
      XInterval.ofInterval (Interval.sub R I J) :=
  outward_ofInterval (I := Interval.mk (I.lo - J.hi) (I.hi - J.lo)) h1 h2

private theorem mul_ofInterval (h1 : -F.maxFinite <= Interval.mulLo I J)
    (h2 : Interval.mulHi I J <= F.maxFinite) :
    XInterval.mul F R (XInterval.ofInterval I) (XInterval.ofInterval J) =
      XInterval.ofInterval (Interval.mul R I J) := by
  rw [XInterval.mul, ofInterval_mulRange, outward_ofInterval h1 h2]
  rfl

private theorem div_ofInterval (hK : Interval.div R I J = .value K)
    (h1 : -F.maxFinite <= Interval.divLo I J) (h2 : Interval.divHi I J <= F.maxFinite) :
    XInterval.div F R (XInterval.ofInterval I) (XInterval.ofInterval J) =
      .value (XInterval.ofInterval K) := by
  have h := ((div_outcomes R I J K).1).1 hK
  rw [(div_eq F R _ _).2.2 ((isZero_nonzero_iff _).2 (ofInterval_excludes h.2.1)),
    ofInterval_divRange, outward_ofInterval h1 h2, h.2.2]

private theorem recip_ofInterval (hK : Interval.recip R J = .value K)
    (h1 : -F.maxFinite <= 1 / J.hi) (h2 : 1 / J.lo <= F.maxFinite) :
    XInterval.recip F R (XInterval.ofInterval J) = .value (XInterval.ofInterval K) := by
  have h := ((recip_outcomes R J K).1).1 hK
  unfold XInterval.recip
  rw [(isZero_nonzero_iff _).2 (ofInterval_excludes h.2.1), h.2.2]
  exact congrArg _ ((congrArg (XInterval.outward F R)
    (by simp [XInterval.ofInterval, EReal.coe_inv])).trans
    (outward_ofInterval (I := Interval.mk (1 / J.hi) (1 / J.lo)) h1 h2))

private theorem sqrt_ofInterval (hK : Interval.sqrt R I = .value K)
    (h2 : Real.sqrt I.hi <= F.maxFinite) :
    XInterval.sqrt F R (XInterval.ofInterval I) = .value (XInterval.ofInterval K) := by
  have h := ((sqrt_outcomes R I K).1).1 hK
  have h3 : (XInterval.ofInterval I).Valid :=
    (valid_iff _).2 (Exists.intro I.lo ((ofInterval_contains I I.lo).2 (And.intro le_rfl h.1)))
  have h4 : -F.maxFinite <= Real.sqrt I.lo :=
    (neg_nonpos.2 (maxFinite_pos F).le).trans (Real.sqrt_nonneg _)
  rw [(sqrt_valid F R h3).2.2 (EReal.coe_nonneg.2 h.2.1), h.2.2]
  exact congrArg _ ((congrArg (XInterval.outward F R)
    (by simp [XInterval.ofInterval, sqrtEndpoint_coe])).trans
    (outward_ofInterval (I := Interval.mk (Real.sqrt I.lo) (Real.sqrt I.hi)) h4 h2))

/-! ## Attained endpoints -/

/-- The extreme values of a function at the corners of two proper intervals are
values at enclosed reals. -/
private theorem extremes_attained (f : Real -> Real -> Real) (hI : I.lo <= I.hi)
    (hJ : J.lo <= J.hi) :
    (exists x y : Real, I.Contains x /\ J.Contains y /\ f x y =
      min (min (f I.lo J.lo) (f I.lo J.hi)) (min (f I.hi J.lo) (f I.hi J.hi))) /\
    (exists x y : Real, I.Contains x /\ J.Contains y /\ f x y =
      max (max (f I.lo J.lo) (f I.lo J.hi)) (max (f I.hi J.lo) (f I.hi J.hi))) := by
  have h : forall x y : Real, x = I.lo \/ x = I.hi -> y = J.lo \/ y = J.hi ->
      exists x' y' : Real, I.Contains x' /\ J.Contains y' /\ f x' y' = f x y := by
    intro x y hx hy
    refine Exists.intro x (Exists.intro y (And.intro ?_ (And.intro ?_ rfl)))
    . rcases hx with hx | hx <;> rw [hx] <;> simp [Interval.Contains, hI]
    . rcases hy with hy | hy <;> rw [hy] <;> simp [Interval.Contains, hJ]
  have h1 := h I.lo J.lo (Or.inl rfl) (Or.inl rfl)
  have h2 := h I.lo J.hi (Or.inl rfl) (Or.inr rfl)
  have h3 := h I.hi J.lo (Or.inr rfl) (Or.inl rfl)
  have h4 := h I.hi J.hi (Or.inr rfl) (Or.inr rfl)
  let p : Real -> Prop := fun z => exists x y : Real, I.Contains x /\ J.Contains y /\ f x y = z
  exact And.intro (min_rec' p (min_rec' p h1 h2) (min_rec' p h3 h4))
    (max_rec' p (max_rec' p h1 h2) (max_rec' p h3 h4))

/-! ## The statements -/

/-- Inclusion of the operations on extended endpoints. -/
private theorem extended_inclusion (hR : R.Outward F) {X Y : XInterval} {x y : Real}
    (hx : X.Contains x) (hy : Y.Contains y) :
    (XInterval.add F R X Y).Contains (x + y) /\
    (XInterval.sub F R X Y).Contains (x - y) /\
    (XInterval.mul F R X Y).Contains (x * y) /\
    (forall K : XInterval, XInterval.recip F R Y = .value K -> Ne y 0 /\ K.Contains (1 / y)) /\
    (forall K : XInterval, XInterval.div F R X Y = .value K -> Ne y 0 /\ K.Contains (x / y)) /\
    (forall K : XInterval, XInterval.sqrt F R X = .value K ->
      0 <= x /\ K.Contains (Real.sqrt x)) := by
  have hdiv : forall (X : XInterval) (x : Real) (K : XInterval), X.Contains x ->
      XInterval.div F R X Y = .value K -> Ne y 0 /\ K.Contains (x / y) := by
    intro X x K hx hK
    have h := div_contains (div_value hK).1 hx hy
    exact And.intro h.1 ((div_value hK).2 ▸ outward_contains hR h.2)
  refine And.intro (outward_contains hR (add_contains hx hy))
    (And.intro (outward_contains hR (sub_contains hx hy))
    (And.intro (outward_contains hR (mul_contains hx hy)) (And.intro (fun K hK => ?_)
    (And.intro (fun K hK => hdiv X x K hx hK) (fun K hK => ?_)))))
  . rw [recip_eq_div F R (hy.1.trans hy.2)] at hK
    exact hdiv XInterval.one 1 K (by simp [XInterval.Contains, XInterval.one]) hK
  . have h := sqrt_value hK
    exact And.intro (EReal.coe_nonneg.1 (h.1.trans hx.1))
      (h.2 ▸ outward_contains hR (sqrt_contains h.1 hx))

/-- Proves `BoundedIntervalOperations`. -/
public theorem boundedIntervalOperations : BoundedIntervalOperations := by
  refine And.intro directed_outward (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro (fun R I J K => ?_) (And.intro sqrt_outcomes isZero_outcomes)))))
  . intro F R hR I J x y hx hy
    have h := extended_inclusion hR ((ofInterval_contains I x).2 hx)
      ((ofInterval_contains J y).2 hy)
    refine And.intro (fun h1 h2 => ?_) (And.intro (fun h1 h2 => ?_) (And.intro (fun h1 h2 => ?_)
      (And.intro (fun K hK h1 h2 => ?_) (And.intro (fun K hK h1 h2 => ?_) (fun K hK h2 => ?_)))))
    all_goals refine (ofInterval_contains _ _).1 ?_
    . exact add_ofInterval h1 h2 ▸ h.1
    . exact sub_ofInterval h1 h2 ▸ h.2.1
    . exact mul_ofInterval h1 h2 ▸ h.2.2.1
    . exact (h.2.2.2.1 _ (recip_ofInterval hK h1 h2)).2
    . exact (h.2.2.2.2.1 _ (div_ofInterval hK h1 h2)).2
    . exact (h.2.2.2.2.2 _ (sqrt_ofInterval hK h2)).2
  . intro I J hI hJ
    have hmul := extremes_attained (fun x y => x * y) hI hJ
    have hdiv := extremes_attained (fun x y => x / y) hI hJ
    refine And.intro (fun x y hx hy => ?_) (And.intro hmul.1 (And.intro hmul.2 fun h =>
      And.intro (fun x y hx hy => ?_) hdiv))
    . have h1 := mul_contains ((ofInterval_contains I x).2 hx) ((ofInterval_contains J y).2 hy)
      rw [ofInterval_mulRange] at h1
      exact (ofInterval_contains _ _).1 h1
    . have h1 := div_contains (ofInterval_excludes h) ((ofInterval_contains I x).2 hx)
        ((ofInterval_contains J y).2 hy)
      rw [ofInterval_divRange] at h1
      exact And.intro h1.1 ((ofInterval_contains _ _).1 h1.2)
  . intro F I J h
    have h1 := h (I.lo * J.lo) (Or.inl rfl)
    have h2 := h (I.lo * J.hi) (Or.inr (Or.inl rfl))
    have h3 := h (I.hi * J.lo) (Or.inr (Or.inr (Or.inl rfl)))
    have h4 := h (I.hi * J.hi) (Or.inr (Or.inr (Or.inr rfl)))
    simp only [Interval.mul, Interval.mulLo, Interval.mulHi, Format.directed]
    rw [down_min F (le_min h1.1 h2.1) (le_min h3.1 h4.1), down_min F h1.1 h2.1,
      down_min F h3.1 h4.1, up_max F (max_le h1.2 h2.2) (max_le h3.2 h4.2), up_max F h1.2 h2.2,
      up_max F h3.2 h4.2]
  . have h1 := recip_outcomes R J K
    have h2 := div_outcomes R I J K
    exact And.intro h1.1 (And.intro h1.2.1 (And.intro h1.2.2.1 (And.intro h1.2.2.2.1
      (And.intro h1.2.2.2.2 h2))))

/-- The hulls of the exact results, and the candidates that the signs select. -/
private theorem extended_hulls {X Y : XInterval} (hX : X.Valid) (hY : Y.Valid) :
    (XInterval.mk (X.lo + Y.lo) (X.hi + Y.hi)).IsHull
      (fun z => exists x y : Real, X.Contains x /\ Y.Contains y /\ z = x + y) /\
    (XInterval.mk (X.lo - Y.hi) (X.hi - Y.lo)).IsHull
      (fun z => exists x y : Real, X.Contains x /\ Y.Contains y /\ z = x - y) /\
    (XInterval.mulRange X Y).IsHull
      (fun z => exists x y : Real, X.Contains x /\ Y.Contains y /\ z = x * y) /\
    XInterval.mulSelected X Y = XInterval.mulRange X Y /\
    (Not (Y.Contains 0) ->
      (XInterval.divRange X Y).IsHull
        (fun z => exists x y : Real, X.Contains x /\ Y.Contains y /\ z = x / y) /\
      XInterval.divSelected X Y = XInterval.divRange X Y) /\
    ((forall x : Real, X.Contains x -> 0 <= x) ->
      (XInterval.mk (XInterval.sqrtEndpoint X.lo) (XInterval.sqrtEndpoint X.hi)).IsHull
        (fun z => exists x : Real, X.Contains x /\ z = Real.sqrt x)) := by
  have hneX := (valid_iff X).1 hX
  have hneY := (valid_iff Y).1 hY
  have h1 := isHull_self hX
  have h2 := isHull_self hY
  refine And.intro (isHull_add h1 h2 hX hY hneX hneY) (And.intro ?_ (And.intro
    (isHull_mul h1 h2 hneX hneY) (And.intro (mulSelected_eq hX.1 hY.1) (And.intro (fun h => ?_)
    (fun h => isHull_sqrt hX ((sign_of_contained hX).2.2.1.2 h))))))
  . have hn := (neg_valid Y).2 hY
    have h3 := isHull_add h1 (isHull_self hn) hX hn hneX ((valid_iff _).1 hn)
    have h4 : (fun z => exists x y : Real, X.Contains x /\ Y.neg.Contains y /\ z = x + y) =
        fun z => exists x y : Real, X.Contains x /\ Y.Contains y /\ z = x - y := by
      funext z
      refine propext (exists_congr fun x => Iff.intro (fun h => ?_) (fun h => ?_))
      . match h with
        | Exists.intro y hy =>
          refine Exists.intro (-y) (And.intro hy.1 (And.intro ?_ (by rw [hy.2.2]; ring)))
          have h5 := (neg_contains Y.neg y).2 hy.2.1
          rwa [neg_neg_interval] at h5
      . match h with
        | Exists.intro y hy =>
          exact Exists.intro (-y) (And.intro hy.1 (And.intro ((neg_contains Y y).2 hy.2.1)
            (by rw [hy.2.2]; ring)))
    rw [h4] at h3
    exact h3
  . have h3 := not_not.1 (mt (contains_zero_iff Y).2 h)
    refine And.intro ?_ (divSelected_eq hX.1 hY.1 h3)
    have hne : exists z y : Real, Y.Contains y /\ z = y⁻¹ := by
      match hneY with
      | Exists.intro y hy => exact Exists.intro y⁻¹ (Exists.intro y (And.intro hy rfl))
    have h4 := isHull_mul h1 (isHull_inverse hY h3) hneX hne
    have h5 : (fun z => exists x v : Real, X.Contains x /\
        (exists y : Real, Y.Contains y /\ v = y⁻¹) /\ z = x * v) =
        fun z => exists x y : Real, X.Contains x /\ Y.Contains y /\ z = x / y := by
      funext z
      refine propext (exists_congr fun x => Iff.intro (fun h => ?_) (fun h => ?_))
      . match h with
        | Exists.intro v (And.intro hx (And.intro (Exists.intro y hy) hz)) =>
          exact Exists.intro y (And.intro hx (And.intro hy.1 (by rw [hz, hy.2, div_eq_mul_inv])))
      . match h with
        | Exists.intro y hy =>
          exact Exists.intro y⁻¹ (And.intro hy.1 (And.intro (Exists.intro y
            (And.intro hy.2.1 rfl)) (by rw [hy.2.2, div_eq_mul_inv])))
    rw [h5] at h4
    rwa [divRange_eq]

/-- Proves `ExtendedIntervalOperations`. -/
public theorem extendedIntervalOperations : ExtendedIntervalOperations := by
  refine And.intro valid_iff (And.intro (fun F R hR u => And.intro (rd_le hR u) (le_ru hR u))
    (And.intro round_toEReal (And.intro (fun X => And.intro (neg_contains X)
      (And.intro (neg_neg_interval X) (neg_valid X))) (And.intro (fun X => isZero_valid)
    (And.intro (fun F R hR X Y x y => extended_inclusion hR) (And.intro (fun X Y => extended_hulls)
    (And.intro (fun F R X Y hY => ?_) (And.intro (fun F R X hX => ?_) (fun F R I J => ?_)))))))))
  . have h := div_eq F R X Y
    exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2 (recip_eq_div F R hY.1)))
  . have h1 := sqrt_valid F R hX
    have h2 := sign_of_contained hX
    exact And.intro (h1.1.trans h2.1) (And.intro (h1.2.1.trans (and_congr h2.2.1 h2.2.2.2))
      fun h => h1.2.2 (h2.2.2.1.2 h))
  . refine And.intro (ofInterval_contains I) (And.intro ?_ (And.intro (ofInterval_isZero I)
      (And.intro add_ofInterval (And.intro sub_ofInterval (And.intro mul_ofInterval
      (And.intro (fun K => div_ofInterval) (And.intro (fun K => recip_ofInterval)
      (fun K => sqrt_ofInterval))))))))
    simp [XInterval.Valid, XInterval.ofInterval]

end Kalyx.Proofs.Binary64.Interval
