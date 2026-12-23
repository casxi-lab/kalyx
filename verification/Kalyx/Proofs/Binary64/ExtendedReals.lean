module

public import Kalyx.Spec.Binary64.Interval
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalars: ranges of operations in the extended reals

Helper module of the interval proofs; it registers nothing. It holds

* the bounds of a product by the four products of the endpoints of its factors,
  and which of the four the signs of the endpoints select;
* the hull of an interval, of its negation and of its inverse, and the hull of
  the sums, products and square roots of two sets from the hulls of the sets. An
  endpoint that is not attained is a limit of enclosed reals, so these follow
  from the continuity of the operation; `0 * inf`, where multiplication is not
  continuous, is a limit of products with a factor that tends to zero.
-/

namespace Kalyx.Proofs.Binary64.ExtendedReals

open Kalyx.Spec.Binary64

/-! ## Products of ordered factors -/

public theorem mul_anti_left {a b c : EReal} (h : a <= b) (hc : c <= 0) : c * b <= c * a := by
  have h1 := mul_le_mul_of_nonneg_left h (by simpa using EReal.neg_le_neg_iff.2 hc : 0 <= -c)
  rwa [EReal.neg_mul, EReal.neg_mul, EReal.neg_le_neg_iff] at h1

public theorem mul_anti_right {a b c : EReal} (h : a <= b) (hc : c <= 0) : b * c <= a * c := by
  rw [mul_comm b, mul_comm a]
  exact mul_anti_left h hc

public theorem min_row_nonneg {c d e : EReal} (h : c <= d) (he : 0 <= e) :
    min (e * c) (e * d) = e * c /\ max (e * c) (e * d) = e * d :=
  And.intro (min_eq_left (mul_le_mul_of_nonneg_left h he))
    (max_eq_right (mul_le_mul_of_nonneg_left h he))

public theorem min_row_nonpos {c d e : EReal} (h : c <= d) (he : e <= 0) :
    min (e * c) (e * d) = e * d /\ max (e * c) (e * d) = e * c :=
  And.intro (min_eq_right (mul_anti_left h he)) (max_eq_left (mul_anti_left h he))

private theorem mul_nonpos_right {a c : EReal} (ha : a <= 0) (hc : 0 <= c) : a * c <= 0 := by
  simpa using mul_le_mul_of_nonneg_right ha hc

private theorem mul_nonpos_left {a c : EReal} (ha : 0 <= a) (hc : c <= 0) : a * c <= 0 := by
  simpa using mul_le_mul_of_nonneg_left hc ha

private theorem mul_nonneg_both {a c : EReal} (ha : a <= 0) (hc : c <= 0) : 0 <= a * c := by
  simpa using mul_anti_left hc ha

private theorem row_bounds {c d y : EReal} (hc : c <= y) (hd : y <= d) (e : EReal) :
    min (e * c) (e * d) <= e * y /\ e * y <= max (e * c) (e * d) := by
  rcases le_total 0 e with he | he
  . rw [(min_row_nonneg (hc.trans hd) he).1, (min_row_nonneg (hc.trans hd) he).2]
    exact And.intro (mul_le_mul_of_nonneg_left hc he) (mul_le_mul_of_nonneg_left hd he)
  . rw [(min_row_nonpos (hc.trans hd) he).1, (min_row_nonpos (hc.trans hd) he).2]
    exact And.intro (mul_anti_left hd he) (mul_anti_left hc he)

/-- A product of two enclosed factors lies between the extreme endpoint
products. -/
public theorem mulRange_bounds {X Y : XInterval} {x y : EReal} (h1 : X.lo <= x) (h2 : x <= X.hi)
    (h3 : Y.lo <= y) (h4 : y <= Y.hi) :
    (XInterval.mulRange X Y).lo <= x * y /\ x * y <= (XInterval.mulRange X Y).hi := by
  have hcol := row_bounds h1 h2 y
  rw [mul_comm y, mul_comm y, mul_comm y] at hcol
  have hlo := row_bounds h3 h4 X.lo
  have hhi := row_bounds h3 h4 X.hi
  exact And.intro ((min_le_min hlo.1 hhi.1).trans hcol.1)
    (hcol.2.trans (max_le_max hlo.2 hhi.2))

/-- The products that the signs of the operands select are the extreme ones. -/
public theorem mulSelected_eq {X Y : XInterval} (hX : X.lo <= X.hi) (hY : Y.lo <= Y.hi) :
    XInterval.mulSelected X Y = XInterval.mulRange X Y := by
  unfold XInterval.mulSelected XInterval.mulRange
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  . have hb := h1.trans hX
    rw [(min_row_nonneg hY h1).1, (min_row_nonneg hY h1).2, (min_row_nonneg hY hb).1,
      (min_row_nonneg hY hb).2, min_eq_left (mul_le_mul_of_nonneg_right hX h2),
      max_eq_right (mul_le_mul_of_nonneg_right hX (h2.trans hY))]
  . have hb := h1.trans hX
    rw [(min_row_nonneg hY h1).1, (min_row_nonneg hY h1).2, (min_row_nonneg hY hb).1,
      (min_row_nonneg hY hb).2, min_eq_right (mul_anti_right hX (hY.trans h3)),
      max_eq_left (mul_anti_right hX h3)]
  . have hb := h1.trans hX
    rw [(min_row_nonneg hY h1).1, (min_row_nonneg hY h1).2, (min_row_nonneg hY hb).1,
      (min_row_nonneg hY hb).2, min_eq_right (mul_anti_right hX (not_le.1 h2).le),
      max_eq_right (mul_le_mul_of_nonneg_right hX (not_le.1 h3).le)]
  . have ha := hX.trans h4
    rw [(min_row_nonpos hY ha).1, (min_row_nonpos hY ha).2, (min_row_nonpos hY h4).1,
      (min_row_nonpos hY h4).2, min_eq_left (mul_le_mul_of_nonneg_right hX (h5.trans hY)),
      max_eq_right (mul_le_mul_of_nonneg_right hX h5)]
  . have ha := hX.trans h4
    rw [(min_row_nonpos hY ha).1, (min_row_nonpos hY ha).2, (min_row_nonpos hY h4).1,
      (min_row_nonpos hY h4).2, min_eq_right (mul_anti_right hX h6),
      max_eq_left (mul_anti_right hX (hY.trans h6))]
  . have ha := hX.trans h4
    rw [(min_row_nonpos hY ha).1, (min_row_nonpos hY ha).2, (min_row_nonpos hY h4).1,
      (min_row_nonpos hY h4).2, min_eq_left (mul_le_mul_of_nonneg_right hX (not_le.1 h6).le),
      max_eq_left (mul_anti_right hX (not_le.1 h5).le)]
  all_goals
    have ha := (not_le.1 h1).le
    have hb := (not_le.1 h4).le
    rw [(min_row_nonpos hY ha).1, (min_row_nonpos hY ha).2, (min_row_nonneg hY hb).1,
      (min_row_nonneg hY hb).2]
  . rw [min_eq_left ((mul_nonpos_right ha (h7.trans hY)).trans (mul_nonneg hb h7)),
      max_eq_right ((mul_nonpos_right ha h7).trans (mul_nonneg hb (h7.trans hY)))]
  . rw [min_eq_right ((mul_nonpos_left hb (hY.trans h8)).trans (mul_nonneg_both ha h8)),
      max_eq_left ((mul_nonpos_left hb h8).trans (mul_nonneg_both ha (hY.trans h8)))]

/-! ## Division by an interval that excludes zero -/

public theorem inv_anti {a b : EReal} (ha : 0 < a) (h : a <= b) : b⁻¹ <= a⁻¹ :=
  EReal.inv_strictAntiOn.antitoneOn ha (ha.trans_le h) h

/-- The interval of the inverses of the reals that an interval excluding zero
encloses. -/
@[expose] public noncomputable def inverse (Y : XInterval) : XInterval :=
  XInterval.mk (Y.hi)⁻¹ (Y.lo)⁻¹

public theorem divRange_eq (X Y : XInterval) :
    XInterval.divRange X Y = XInterval.mulRange X (inverse Y) := by
  simp only [XInterval.divRange, XInterval.mulRange, inverse, div_eq_mul_inv,
    min_comm (_ * (Y.lo)⁻¹), max_comm (_ * (Y.lo)⁻¹)]

public theorem divRange_neg (X Y : XInterval) :
    XInterval.divRange X.neg Y.neg = XInterval.divRange X Y := by
  simp only [XInterval.divRange, XInterval.neg, div_eq_mul_inv, EReal.inv_neg, neg_mul_neg]
  rw [min_comm (min _ _), max_comm (max _ _), min_comm (X.lo * _), min_comm (X.hi * _),
    max_comm (X.lo * _), max_comm (X.hi * _)]

/-- The inverse of a proper interval that excludes zero is proper. -/
public theorem inverse_le {Y : XInterval} (hY : Y.lo <= Y.hi) (h : 0 < Y.lo \/ Y.hi < 0) :
    (inverse Y).lo <= (inverse Y).hi := by
  rcases h with h | h
  . exact inv_anti h hY
  . have h1 := inv_anti (a := -Y.hi) (b := -Y.lo) (EReal.neg_pos.2 h)
      (EReal.neg_le_neg_iff.2 hY)
    rwa [EReal.inv_neg, EReal.inv_neg, EReal.neg_le_neg_iff] at h1

private theorem divSelectedPositive_eq {X Y : XInterval} (hX : X.lo <= X.hi) (hY : Y.lo <= Y.hi)
    (h : 0 < Y.lo) : XInterval.divSelectedPositive X Y = XInterval.divRange X Y := by
  have hc : 0 <= (Y.hi)⁻¹ := EReal.inv_nonneg_of_nonneg (h.le.trans hY)
  rw [divRange_eq, <- mulSelected_eq hX (inverse_le hY (Or.inl h))]
  unfold XInterval.divSelectedPositive XInterval.mulSelected
  simp only [inverse, div_eq_mul_inv]
  by_cases h1 : 0 <= X.lo
  . by_cases h2 : X.hi <= 0
    . have h3 : X.hi = 0 := le_antisymm h2 (h1.trans hX)
      simp [h1, h3, hc]
    . simp [h1, h2, hc]
  . by_cases h2 : X.hi <= 0 <;> simp [h1, h2, hc]

/-- The quotients that the signs of the operands select are the extreme ones. -/
public theorem divSelected_eq {X Y : XInterval} (hX : X.lo <= X.hi) (hY : Y.lo <= Y.hi)
    (h : 0 < Y.lo \/ Y.hi < 0) : XInterval.divSelected X Y = XInterval.divRange X Y := by
  unfold XInterval.divSelected
  split_ifs with h1
  . rw [divSelectedPositive_eq (EReal.neg_le_neg_iff.2 hX) (EReal.neg_le_neg_iff.2 hY)
      (EReal.neg_pos.2 h1), divRange_neg]
  . exact divSelectedPositive_eq hX hY (h.resolve_right h1)

/-! ## Hulls and limits -/

/-- The reals with the property `S`, as extended reals. -/
@[expose] public def extended (S : Real -> Prop) : Set EReal :=
  {u : EReal | exists x : Real, S x /\ u = (x : EReal)}

/-- The hull of a set of reals: two bounds that are limits of the set. -/
private theorem isHull_of_limits {Z : XInterval} {S : Real -> Prop}
    (hb : forall x : Real, S x -> Z.Contains x) (h1 : Z.lo ∈ closure (extended S))
    (h2 : Z.hi ∈ closure (extended S)) : Z.IsHull S := by
  refine And.intro (isGLB_of_mem_closure ?_ h1) (isLUB_of_mem_closure ?_ h2)
  . intro u hu
    cases hu with
    | intro x hx => rw [hx.2]; exact (hb x hx.1).1
  . intro u hu
    cases hu with
    | intro x hx => rw [hx.2]; exact (hb x hx.1).2

public theorem hull_contains {Z : XInterval} {S : Real -> Prop} (h : Z.IsHull S) {x : Real}
    (hx : S x) : Z.Contains x :=
  And.intro (h.1.1 (Exists.intro x (And.intro hx rfl))) (h.2.1 (Exists.intro x (And.intro hx rfl)))

private theorem hull_limits {Z : XInterval} {S : Real -> Prop} (h : Z.IsHull S)
    (hS : exists x : Real, S x) :
    Z.lo ∈ closure (extended S) /\ Z.hi ∈ closure (extended S) := by
  have hne : (extended S).Nonempty := by
    cases hS with
    | intro x hx => exact Exists.intro (x : EReal) (Exists.intro x (And.intro hx rfl))
  exact And.intro (h.1.mem_closure hne) (h.2.mem_closure hne)

/-- The valid intervals are those that enclose a real. -/
public theorem valid_iff (X : XInterval) : X.Valid <-> exists x : Real, X.Contains x := by
  constructor
  . intro h
    rcases lt_or_eq_of_le h.1 with h1 | h1
    . cases EReal.lt_iff_exists_real_btwn.1 h1 with
      | intro r hr => exact Exists.intro r (And.intro hr.1.le hr.2.le)
    . have h2 : Ne X.lo Bot.bot := by rw [h1]; exact h.2.2
      refine Exists.intro X.lo.toReal ?_
      unfold XInterval.Contains
      rw [EReal.coe_toReal h.2.1 h2]
      exact And.intro le_rfl h.1
  . intro h
    cases h with
    | intro x hx =>
      exact And.intro (hx.1.trans hx.2) (And.intro (ne_top_of_le_ne_top (EReal.coe_ne_top x) hx.1)
        (ne_bot_of_le_ne_bot (EReal.coe_ne_bot x) hx.2))

/-- A valid interval is the hull of the reals that it encloses. -/
public theorem isHull_self {X : XInterval} (h : X.Valid) : X.IsHull X.Contains := by
  rcases lt_or_eq_of_le h.1 with h1 | h1
  . refine And.intro (And.intro ?_ ?_) (And.intro ?_ ?_)
    . intro u hu
      cases hu with
      | intro x hx => rw [hx.2]; exact hx.1.1
    . intro w hw
      refine le_of_not_gt fun hc => ?_
      cases EReal.lt_iff_exists_real_btwn.1 (lt_min hc h1) with
      | intro r hr =>
        have h2 := hw (Exists.intro r (And.intro (And.intro hr.1.le
          (hr.2.le.trans (min_le_right _ _))) rfl))
        exact absurd (hr.2.trans_le (min_le_left _ _)) (not_lt.2 h2)
    . intro u hu
      cases hu with
      | intro x hx => rw [hx.2]; exact hx.1.2
    . intro w hw
      refine le_of_not_gt fun hc => ?_
      cases EReal.lt_iff_exists_real_btwn.1 (max_lt hc h1) with
      | intro r hr =>
        have h2 := hw (Exists.intro r (And.intro (And.intro
          ((le_max_right _ _).trans hr.1.le) hr.2.le) rfl))
        exact absurd ((le_max_left _ _).trans_lt hr.1) (not_lt.2 h2)
  . have h2 : Ne X.lo Bot.bot := by rw [h1]; exact h.2.2
    have h3 : X.lo = (X.lo.toReal : EReal) := (EReal.coe_toReal h.2.1 h2).symm
    have hmem : X.lo ∈ extended X.Contains :=
      Exists.intro X.lo.toReal (And.intro (by
        unfold XInterval.Contains
        rw [<- h3]
        exact And.intro le_rfl h.1) h3)
    exact isHull_of_limits (fun _ hx => hx) (subset_closure hmem) (h1 ▸ subset_closure hmem)

/-- A value of a binary operation at limits of two sets is a limit of its values,
where the operation is continuous. -/
private theorem limit_of_continuousAt {A B : Real -> Prop} {G : Prod EReal EReal -> EReal}
    {g : Real -> Real -> Real} (hG : forall x y : Real, G (x, y) = (g x y : EReal)) {u v : EReal}
    (hu : u ∈ closure (extended A)) (hv : v ∈ closure (extended B)) (hc : ContinuousAt G (u, v)) :
    G (u, v) ∈ closure (extended fun z => exists x y : Real, A x /\ B y /\ z = g x y) := by
  have h1 : (u, v) ∈ closure (Set.prod (extended A) (extended B)) := by
    have h2 := closure_prod_eq (s := extended A) (t := extended B)
    exact h2 ▸ And.intro hu hv
  refine closure_mono ?_ (hc.continuousWithinAt.mem_closure_image h1)
  intro w hw
  match hw with
  | Exists.intro p (And.intro (And.intro (Exists.intro x hx) (Exists.intro y hy)) hp) =>
    refine Exists.intro (g x y) (And.intro (Exists.intro x (Exists.intro y
      (And.intro hx.1 (And.intro hy.1 rfl)))) ?_)
    rw [<- hp, <- hG, <- hx.2, <- hy.2]

/-- The hull of the sums of two sets. -/
public theorem isHull_add {A B : Real -> Prop} {X Y : XInterval} (hA : X.IsHull A)
    (hB : Y.IsHull B) (hX : X.Valid) (hY : Y.Valid) (hne : exists x : Real, A x)
    (hne' : exists y : Real, B y) :
    (XInterval.mk (X.lo + Y.lo) (X.hi + Y.hi)).IsHull
      fun z => exists x y : Real, A x /\ B y /\ z = x + y := by
  have h1 := hull_limits hA hne
  have h2 := hull_limits hB hne'
  refine isHull_of_limits ?_
    (limit_of_continuousAt (G := fun p => p.1 + p.2) EReal.coe_add h1.1 h2.1
      (EReal.continuousAt_add (Or.inl hX.2.1) (Or.inr hY.2.1)))
    (limit_of_continuousAt (G := fun p => p.1 + p.2) EReal.coe_add h1.2 h2.2
      (EReal.continuousAt_add (Or.inr hY.2.2) (Or.inl hX.2.2)))
  intro z hz
  match hz with
  | Exists.intro x (Exists.intro y (And.intro hx (And.intro hy hz))) =>
    have h3 := hull_contains hA hx
    have h4 := hull_contains hB hy
    unfold XInterval.Contains
    rw [hz, EReal.coe_add]
    exact And.intro (add_le_add h3.1 h4.1) (add_le_add h3.2 h4.2)

/-- A product of two limits is a limit of products, also for `0 * inf`. -/
private theorem limit_mul {A B : Real -> Prop} {u v : EReal} (hu : u ∈ closure (extended A))
    (hv : v ∈ closure (extended B)) (hne : exists x : Real, A x) (hne' : exists y : Real, B y) :
    u * v ∈ closure (extended fun z => exists x y : Real, A x /\ B y /\ z = x * y) := by
  have hreal : forall (S : Real -> Prop) (x : Real), S x -> (x : EReal) ∈ closure (extended S) :=
    fun S x hx => subset_closure (Exists.intro x (And.intro hx rfl))
  have hzero : forall (p : Prod EReal EReal), Or (p.1 = 0 /\ Ne p.2 Top.top /\ Ne p.2 Bot.bot)
      (p.2 = 0 /\ Ne p.1 Top.top /\ Ne p.1 Bot.bot) ->
      ContinuousAt (fun q : Prod EReal EReal => q.1 * q.2) p := by
    intro p hp
    rcases hp with hp | hp
    . exact EReal.continuousAt_mul (Or.inr hp.2.2) (Or.inr hp.2.1)
        (Or.inl (by simp [hp.1])) (Or.inl (by simp [hp.1]))
    . exact EReal.continuousAt_mul (Or.inr (by simp [hp.1])) (Or.inr (by simp [hp.1]))
        (Or.inl hp.2.2) (Or.inl hp.2.1)
  match hne, hne' with
  | Exists.intro x0 hx0, Exists.intro y0 hy0 =>
    by_cases h1 : u = 0
    . have h2 := limit_of_continuousAt (G := fun p => p.1 * p.2) EReal.coe_mul hu (hreal B y0 hy0)
        (hzero (u, (y0 : EReal)) (Or.inl (And.intro h1 (by simp))))
      simp only [h1, zero_mul] at h2
      rw [h1, zero_mul]
      exact h2
    by_cases h2 : v = 0
    . have h3 := limit_of_continuousAt (G := fun p => p.1 * p.2) EReal.coe_mul (hreal A x0 hx0) hv
        (hzero ((x0 : EReal), v) (Or.inr (And.intro h2 (by simp))))
      simp only [h2, mul_zero] at h3
      rw [h2, mul_zero]
      exact h3
    exact limit_of_continuousAt (G := fun p => p.1 * p.2) EReal.coe_mul hu hv
      (EReal.continuousAt_mul (Or.inl h1) (Or.inl h1) (Or.inr h2) (Or.inr h2))

/-- The hull of the products of two sets. -/
public theorem isHull_mul {A B : Real -> Prop} {X Y : XInterval} (hA : X.IsHull A)
    (hB : Y.IsHull B) (hne : exists x : Real, A x) (hne' : exists y : Real, B y) :
    (XInterval.mulRange X Y).IsHull fun z => exists x y : Real, A x /\ B y /\ z = x * y := by
  have h1 := hull_limits hA hne
  have h2 := hull_limits hB hne'
  have hmin : forall (s : Set EReal) (a b : EReal), a ∈ s -> b ∈ s ->
      min a b ∈ s /\ max a b ∈ s := by
    intro s a b ha hb
    rcases le_total a b with h | h <;> simp [h, ha, hb]
  have h3 := limit_mul h1.1 h2.1 hne hne'
  have h4 := limit_mul h1.1 h2.2 hne hne'
  have h5 := limit_mul h1.2 h2.1 hne hne'
  have h6 := limit_mul h1.2 h2.2 hne hne'
  refine isHull_of_limits ?_ (hmin _ _ _ (hmin _ _ _ h3 h4).1 (hmin _ _ _ h5 h6).1).1
    (hmin _ _ _ (hmin _ _ _ h3 h4).2 (hmin _ _ _ h5 h6).2).2
  intro z hz
  match hz with
  | Exists.intro x (Exists.intro y (And.intro hx (And.intro hy hz))) =>
    have h7 := hull_contains hA hx
    have h8 := hull_contains hB hy
    unfold XInterval.Contains
    rw [hz, EReal.coe_mul]
    exact mulRange_bounds h7.1 h7.2 h8.1 h8.2

/-- The inverse of an enclosed real lies between the inverses of the endpoints. -/
public theorem inverse_contains {Y : XInterval} {y : Real} (h : 0 < Y.lo \/ Y.hi < 0)
    (hy : Y.Contains y) : Ne y 0 /\ (inverse Y).Contains y⁻¹ := by
  unfold XInterval.Contains inverse
  rw [EReal.coe_inv]
  rcases h with h | h
  . have h1 := h.trans_le hy.1
    exact And.intro (EReal.coe_pos.1 h1).ne' (And.intro (inv_anti h1 hy.2) (inv_anti h hy.1))
  . have h1 := hy.2.trans_lt h
    refine And.intro (EReal.coe_neg'.1 h1).ne ?_
    have h2 := inv_anti (EReal.neg_pos.2 h1) (EReal.neg_le_neg_iff.2 hy.1)
    have h3 := inv_anti (EReal.neg_pos.2 h) (EReal.neg_le_neg_iff.2 hy.2)
    rw [EReal.inv_neg, EReal.inv_neg, EReal.neg_le_neg_iff] at h2 h3
    exact And.intro h3 h2

/-- The hull of the inverses of an interval that excludes zero. -/
public theorem isHull_inverse {Y : XInterval} (hY : Y.Valid) (h : 0 < Y.lo \/ Y.hi < 0) :
    (inverse Y).IsHull fun z => exists y : Real, Y.Contains y /\ z = y⁻¹ := by
  refine isHull_of_limits ?_ ?_ ?_
  . intro z hz
    match hz with
    | Exists.intro y hy => rw [hy.2]; exact (inverse_contains h hy.1).2
  . by_cases h1 : Y.hi = Top.top
    . have h2 : Filter.Tendsto (fun r : Real => ((r⁻¹ : Real) : EReal)) Filter.atTop
          (nhds (0 : EReal)) := by
        have := (EReal.tendsto_coe (a := 0)).2 tendsto_inv_atTop_zero
        exact this
      have h3 : (inverse Y).lo = 0 := by simp [inverse, h1]
      rw [h3]
      refine mem_closure_of_tendsto h2 ?_
      filter_upwards [Filter.eventually_ge_atTop Y.lo.toReal] with r hr
      refine Exists.intro r⁻¹ (And.intro (Exists.intro r (And.intro (And.intro ?_ ?_) rfl)) rfl)
      . exact (EReal.le_coe_toReal hY.2.1).trans (EReal.coe_le_coe_iff.2 hr)
      . rw [h1]; exact le_top
    . have h2 := EReal.coe_toReal h1 hY.2.2
      refine subset_closure (Exists.intro (Y.hi.toReal)⁻¹ (And.intro (Exists.intro Y.hi.toReal
        (And.intro ?_ rfl)) ?_))
      . unfold XInterval.Contains
        rw [h2]
        exact And.intro hY.1 le_rfl
      . rw [EReal.coe_inv, h2]; rfl
  . by_cases h1 : Y.lo = Bot.bot
    . have h2 : Filter.Tendsto (fun r : Real => ((r⁻¹ : Real) : EReal)) Filter.atBot
          (nhds (0 : EReal)) := by
        have := (EReal.tendsto_coe (a := 0)).2 tendsto_inv_atBot_zero
        exact this
      have h3 : (inverse Y).hi = 0 := by simp [inverse, h1]
      rw [h3]
      refine mem_closure_of_tendsto h2 ?_
      filter_upwards [Filter.eventually_le_atBot Y.hi.toReal] with r hr
      refine Exists.intro r⁻¹ (And.intro (Exists.intro r (And.intro (And.intro ?_ ?_) rfl)) rfl)
      . rw [h1]; exact bot_le
      . exact (EReal.coe_le_coe_iff.2 hr).trans (EReal.coe_toReal_le hY.2.2)
    . have h2 := EReal.coe_toReal hY.2.1 h1
      refine subset_closure (Exists.intro (Y.lo.toReal)⁻¹ (And.intro (Exists.intro Y.lo.toReal
        (And.intro ?_ rfl)) ?_))
      . unfold XInterval.Contains
        rw [h2]
        exact And.intro le_rfl hY.1
      . rw [EReal.coe_inv, h2]; rfl

/-! ## Square roots -/

public theorem sqrtEndpoint_coe (x : Real) :
    XInterval.sqrtEndpoint (x : EReal) = (Real.sqrt x : EReal) := by
  simp [XInterval.sqrtEndpoint]

public theorem sqrtEndpoint_top : XInterval.sqrtEndpoint Top.top = Top.top := by
  simp [XInterval.sqrtEndpoint]

public theorem sqrtEndpoint_nonneg (u : EReal) : 0 <= XInterval.sqrtEndpoint u := by
  unfold XInterval.sqrtEndpoint
  split_ifs
  . exact le_top
  . exact EReal.coe_nonneg.2 (Real.sqrt_nonneg _)

/-- The square root of an enclosed real lies between those of the endpoints. -/
public theorem sqrt_contains {X : XInterval} {x : Real} (h : 0 <= X.lo) (hx : X.Contains x) :
    (XInterval.mk (XInterval.sqrtEndpoint X.lo) (XInterval.sqrtEndpoint X.hi)).Contains
      (Real.sqrt x) := by
  have h1 : Ne X.lo Top.top := ne_top_of_le_ne_top (EReal.coe_ne_top x) hx.1
  have h2 : Ne X.lo Bot.bot := ne_bot_of_le_ne_bot EReal.zero_ne_bot h
  constructor
  . have h3 := hx.1
    rw [<- EReal.coe_toReal h1 h2] at h3
    change XInterval.sqrtEndpoint X.lo <= _
    rw [<- EReal.coe_toReal h1 h2, sqrtEndpoint_coe]
    exact EReal.coe_le_coe_iff.2 (Real.sqrt_le_sqrt (EReal.coe_le_coe_iff.1 h3))
  . change _ <= XInterval.sqrtEndpoint X.hi
    by_cases h3 : X.hi = Top.top
    . rw [h3, sqrtEndpoint_top]; exact le_top
    . have h4 : Ne X.hi Bot.bot := ne_bot_of_le_ne_bot (EReal.coe_ne_bot x) hx.2
      have h5 := hx.2
      rw [<- EReal.coe_toReal h3 h4] at h5
      rw [<- EReal.coe_toReal h3 h4, sqrtEndpoint_coe]
      exact EReal.coe_le_coe_iff.2 (Real.sqrt_le_sqrt (EReal.coe_le_coe_iff.1 h5))

/-- The hull of the square roots of an interval without negative reals. -/
public theorem isHull_sqrt {X : XInterval} (hX : X.Valid) (h : 0 <= X.lo) :
    (XInterval.mk (XInterval.sqrtEndpoint X.lo) (XInterval.sqrtEndpoint X.hi)).IsHull
      fun z => exists x : Real, X.Contains x /\ z = Real.sqrt x := by
  have hatt : forall u : EReal, Ne u Top.top -> Ne u Bot.bot -> X.lo <= u -> u <= X.hi ->
      XInterval.sqrtEndpoint u ∈
        closure (extended fun z => exists x : Real, X.Contains x /\ z = Real.sqrt x) := by
    intro u h1 h2 h3 h4
    have h5 := EReal.coe_toReal h1 h2
    refine subset_closure (Exists.intro (Real.sqrt u.toReal) (And.intro (Exists.intro u.toReal
      (And.intro ?_ rfl)) ?_))
    . unfold XInterval.Contains
      rw [h5]
      exact And.intro h3 h4
    . rw [<- sqrtEndpoint_coe, h5]
  refine isHull_of_limits ?_ (hatt X.lo hX.2.1 (ne_bot_of_le_ne_bot EReal.zero_ne_bot h) le_rfl hX.1)
    ?_
  . intro z hz
    match hz with
    | Exists.intro x hx => rw [hx.2]; exact sqrt_contains h hx.1
  . by_cases h1 : X.hi = Top.top
    . change XInterval.sqrtEndpoint X.hi ∈ _
      rw [h1, sqrtEndpoint_top]
      refine mem_closure_of_tendsto (EReal.tendsto_coe_atTop.comp Real.tendsto_sqrt_atTop) ?_
      filter_upwards [Filter.eventually_ge_atTop X.lo.toReal] with r hr
      refine Exists.intro (Real.sqrt r) (And.intro (Exists.intro r (And.intro (And.intro ?_ ?_)
        rfl)) rfl)
      . exact (EReal.le_coe_toReal hX.2.1).trans (EReal.coe_le_coe_iff.2 hr)
      . rw [h1]; exact le_top
    . exact hatt X.hi h1 hX.2.2 hX.1 le_rfl

end Kalyx.Proofs.Binary64.ExtendedReals
