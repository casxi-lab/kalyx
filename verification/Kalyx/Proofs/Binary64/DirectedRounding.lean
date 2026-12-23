module

public import Kalyx.Statements.Binary64.Directed
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.Operations
import Kalyx.Proofs.Binary64.Bits
import Kalyx.Proofs.Binary64.Eft
import Kalyx.Proofs.Binary64.Neighbours
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalars: directed rounding from rounding to nearest

Lemmas for every format that the proofs of `DirectedRoundingFromNearest` and
`DirectedPairs` share: the directed roundings of a real from its rounding to
nearest and the side on which the real lies, and the signs of the residuals
that tell that side. The statements toward positive infinity follow from those
toward negative infinity by negation.
-/

namespace Kalyx.Proofs.Binary64.DirectedRounding

open Kalyx.Spec.Binary64
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.Operations
open Kalyx.Proofs.Binary64.Bits
open Kalyx.Proofs.Binary64.Eft
open Kalyx.Proofs.Binary64.Neighbours

/-! ## Below the smallest positive value -/

private theorem down_of_lt_qmin (F : Format) {x : Real} (h0 : 0 <= x)
    (h : x < (2 : Real) ^ F.qmin) : F.down x = 0 := by
  apply le_antisymm _ (le_down F (zero_mem F) h0)
  apply down_le_of_forall F (by linarith [maxFinite_pos F])
  intro f hf hfx
  by_contra hc
  have hpos : 0 < f := not_le.1 hc
  have := two_zpow_qmin_le_abs F hf hpos.ne'
  rw [abs_of_pos hpos] at this
  linarith

private theorem up_of_le_qmin (F : Format) {x : Real} (h0 : 0 < x)
    (h : x <= (2 : Real) ^ F.qmin) : F.up x = (2 : Real) ^ F.qmin := by
  have hmem := two_zpow_qmin_mem F
  apply le_antisymm (up_le F hmem h)
  apply le_up_of_forall F (h.trans (le_maxFinite F hmem))
  intro f hf hxf
  have hpos : 0 < f := h0.trans_le hxf
  have := two_zpow_qmin_le_abs F hf hpos.ne'
  rwa [abs_of_pos hpos] at this

public theorem rounding_below_qmin (F : Format) (x : Real) :
    (0 <= x -> x < (2 : Real) ^ F.qmin -> F.down x = 0) /\
    (0 < x -> x <= (2 : Real) ^ F.qmin ->
      F.up x = (2 : Real) ^ F.qmin /\
      (x < (2 : Real) ^ F.qmin / 2 -> F.nearest x = 0) /\
      ((2 : Real) ^ F.qmin / 2 < x -> F.nearest x = (2 : Real) ^ F.qmin)) := by
  refine And.intro (down_of_lt_qmin F) (fun h0 h => And.intro (up_of_le_qmin F h0 h) ?_)
  have hmem := two_zpow_qmin_mem F
  have hn : x < (2 : Real) ^ F.qmin -> F.nearest x = F.choose x 0 ((2 : Real) ^ F.qmin) := by
    intro hlt
    rw [Format.nearest, ite_eq_right (by linarith [maxFinite_pos F]),
      ite_eq_right (by linarith [le_maxFinite F hmem]), down_of_lt_qmin F h0.le hlt,
      up_of_le_qmin F h0 h]
  constructor
  . intro hlt
    rw [hn (by linarith), Format.choose, ite_eq_left (by linarith)]
  . intro hgt
    rcases eq_or_lt_of_le h with he | hlt
    . rw [he, nearest_self F hmem]
    . rw [hn hlt, Format.choose, ite_eq_right (by linarith), ite_eq_left (by linarith)]

/-! ## Sign and symmetry of the roundings -/

public theorem negative_of_toReal {F : Format} {a : Fp F} {x : Real} (ha : a.toReal = some x)
    (h0 : Ne x 0) : a.negative = (open Classical in decide (x < 0)) := by
  cases a with
  | zero _ => exact absurd (Option.some.inj ha).symm h0
  | finite _ _ _ => rw [<- Option.some.inj ha]; rfl
  | inf _ => simp [Fp.toReal] at ha
  | nan => simp [Fp.toReal] at ha

private theorem decide_neg_lt {x : Real} (h0 : Ne x 0) :
    (open Classical in decide (-x < 0)) = !(open Classical in decide (x < 0)) := by
  rcases lt_or_gt_of_ne h0 with h | h
  . simp [h, h.le]
  . simp [h, h.le]

public theorem negative_neg {F : Format} {a : Fp F} (h : Ne a .nan) :
    a.neg.negative = !a.negative := by
  cases a with
  | zero _ => rfl
  | finite _ _ h0 => exact decide_neg_lt h0
  | inf _ => rfl
  | nan => exact absurd rfl h

public theorem ne_nan_of_toReal {F : Format} {a : Fp F} {x : Real} (h : a.toReal = some x) :
    Ne a .nan := by
  intro hn
  rw [hn] at h
  cases h

/-- Negation exchanges the directed roundings of a nonzero real and keeps the
rounding to nearest. -/
private theorem round_neg (F : Format) {x : Real} (h0 : Ne x 0) :
    F.round .nearestEven (-x) = (F.round .nearestEven x).neg /\
      F.round .down (-x) = (F.round .up x).neg := by
  have h0' : Ne (-x) 0 := neg_ne_zero.2 h0
  have hthr := (maxFinite_pos F).trans (maxFinite_lt_threshold F)
  constructor
  . simp only [Format.round, ite_eq_right h0, ite_eq_right h0']
    by_cases h1 : F.threshold <= x
    . rw [ite_eq_right (by linarith), ite_eq_left (by linarith), ite_eq_left h1]
      rfl
    by_cases h2 : x <= -F.threshold
    . rw [ite_eq_left (by linarith), ite_eq_right h1, ite_eq_left h2]
      rfl
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right h1, ite_eq_right h2,
      nearest_neg, ofValue_neg, decide_neg_lt h0, Bool.not_not]
  . simp only [Format.round, ite_eq_right h0, ite_eq_right h0']
    by_cases h1 : F.maxFinite < x
    . rw [ite_eq_left (by linarith), ite_eq_left h1]
      rfl
    rw [ite_eq_right (by linarith), ite_eq_right h1, down_neg F (not_lt.1 h1), ofValue_neg,
      decide_neg_lt h0, Bool.not_not]

public theorem round_nearest_negative (F : Format) (x : Real) :
    (F.round .nearestEven x).negative = (open Classical in decide (x < 0)) := by
  by_cases h0 : x = 0
  . simp [h0, Format.round, Fp.negative]
  have hthr := (maxFinite_pos F).trans (maxFinite_lt_threshold F)
  simp only [Format.round, ite_eq_right h0]
  split_ifs with h1 h2
  . have : Not (x < 0) := by linarith
    simp [Fp.negative, this]
  . have : x < 0 := by linarith
    simp [Fp.negative, this]
  . by_cases hn : F.nearest x = 0
    . rw [hn, ofValue_zero]
      rfl
    . rw [ofValue_finite F (nearest_mem F x) hn]
      simp only [Fp.negative]
      rcases lt_or_gt_of_ne h0 with hx | hx
      . have := nearest_mono F hx.le
        rw [nearest_self F (zero_mem F)] at this
        simp [lt_of_le_of_ne this hn, hx]
      . have := nearest_mono F hx.le
        rw [nearest_self F (zero_mem F)] at this
        simp [not_lt.2 this, not_lt.2 hx.le]

/-! ## The directed roundings from the rounding to nearest -/

/-- A finite rounding to nearest bounds the rounded real away from the overflow
threshold. -/
private theorem abs_lt_threshold (F : Format) {x s : Real}
    (h : (F.round .nearestEven x).toReal = some s) : -F.threshold < x /\ x < F.threshold := by
  by_cases h0 : x = 0
  . have hthr := (maxFinite_pos F).trans (maxFinite_lt_threshold F)
    rw [h0]
    exact And.intro (by linarith) hthr
  simp only [Format.round, ite_eq_right h0] at h
  split_ifs at h with h1 h2
  . simp [Fp.toReal] at h
  . simp [Fp.toReal] at h
  . exact And.intro (not_le.1 h2) (not_le.1 h1)

public theorem round_nearest_finite (F : Format) {x : Real} (h : |x| <= F.maxFinite) :
    (F.round .nearestEven x).toReal = some (F.nearest x) := by
  have hthr := maxFinite_lt_threshold F
  have hx := abs_le.1 h
  by_cases h0 : x = 0
  . rw [h0, nearest_self F (zero_mem F)]
    simp [Format.round, Fp.toReal]
  simp only [Format.round, ite_eq_right h0, ite_eq_right (show Not (F.threshold <= x) by linarith),
    ite_eq_right (show Not (x <= -F.threshold) by linarith)]
  exact ofValue_toReal F (nearest_mem F x) _

private theorem down_eq_nearest (F : Format) {x : Real} (h1 : -F.maxFinite <= x)
    (h : F.nearest x <= x) : F.down x = F.nearest x := by
  refine le_antisymm ?_ (le_down F (nearest_mem F x) h)
  by_cases h2 : x <= F.maxFinite
  . rcases nearest_eq_down_or_up F h1 h2 with hn | hn
    . exact hn.ge
    . rw [hn]
      exact (down_le F h1).trans (le_up F h2)
  . rw [Format.nearest, ite_eq_right (not_lt.2 h1), ite_eq_left (not_le.1 h2)]
    exact le_maxFinite F (down_mem F h1)

private theorem down_eq_predVal (F : Format) {x : Real} (h1 : -F.maxFinite <= x)
    (h : x < F.nearest x) : F.down x = F.predVal (F.nearest x) := by
  have h2 : x <= F.maxFinite := h.le.trans (le_maxFinite F (nearest_mem F x))
  have hn : F.nearest x = F.up x := by
    rcases nearest_eq_down_or_up F h1 h2 with hn | hn
    . rw [hn] at h
      linarith [down_le F h1]
    . exact hn
  have hm : -F.maxFinite < F.nearest x := h1.trans_lt h
  apply le_antisymm
  . exact le_predVal F (down_mem F h1) (by linarith [down_le F h1])
  . apply le_down F (predVal_mem F hm)
    by_contra hc
    have := up_le F (predVal_mem F hm) (not_le.1 hc).le
    linarith [predVal_lt F hm]

private theorem round_down_of_nearest (F : Format) {x s : Real} (h0 : Ne x 0)
    (hs : (F.round .nearestEven x).toReal = some s) :
    (x < s -> F.round .down x = (F.round .nearestEven x).pred) /\
      (s <= x -> F.round .down x = F.round .nearestEven x) := by
  have hb := abs_lt_threshold F hs
  have hsv := round_nearest_toReal F hs
  have hr : F.round .nearestEven x =
      F.ofValue (open Classical in decide (x < 0)) (F.nearest x) := by
    simp only [Format.round, ite_eq_right h0, ite_eq_right (not_le.2 hb.1),
      ite_eq_right (not_le.2 hb.2)]
  constructor
  . intro h
    by_cases hm : x < -F.maxFinite
    . have hn : s = -F.maxFinite := by rw [hsv, Format.nearest, ite_eq_left hm]
      rw [pred_bot hs hn.le]
      simp only [Format.round, ite_eq_right h0, ite_eq_left hm]
    . have h1 := not_lt.1 hm
      rw [hsv] at h hs
      have hd := down_eq_predVal F h1 h
      have hp := pred_toReal hs (h1.trans_lt h)
      have hr1 := round_down_toReal F h1
      rw [hd] at hr1
      by_cases hp0 : F.predVal (F.nearest x) = 0
      . have hpos : 0 < x := by
          have := down_le F h1
          rw [hd, hp0] at this
          exact lt_of_le_of_ne this h0.symm
        have hnpos : 0 < F.nearest x := hpos.trans h
        rw [hr, ofValue_finite F (nearest_mem F x) hnpos.ne']
        simp only [Format.round, ite_eq_right h0, ite_eq_right hm, hd, Fp.pred,
          ite_eq_left (h1.trans_lt h)]
        congr 1
        rw [decide_eq_decide]
        constructor <;> intro hc <;> linarith
      . exact eq_of_toReal hr1 hp hp0
  . intro h
    rw [hsv] at h
    have h1 : -F.maxFinite <= x := (neg_maxFinite_le F (nearest_mem F x)).trans h
    rw [hr]
    simp only [Format.round, ite_eq_right h0, ite_eq_right (not_lt.2 h1),
      down_eq_nearest F h1 h]

public theorem round_directed_of_nearest (F : Format) {x s : Real} (h0 : Ne x 0)
    (hs : (F.round .nearestEven x).toReal = some s) :
    ((x < s -> F.round .down x = (F.round .nearestEven x).pred) /\
      (s <= x -> F.round .down x = F.round .nearestEven x)) /\
    ((s < x -> F.round .up x = (F.round .nearestEven x).succ) /\
      (x <= s -> F.round .up x = F.round .nearestEven x)) := by
  refine And.intro (round_down_of_nearest F h0 hs) ?_
  have hn := round_neg F h0
  have hs' := toReal_neg hs
  rw [<- hn.1] at hs'
  have h := round_down_of_nearest F (neg_ne_zero.2 h0) hs'
  rw [hn.1, hn.2, pred_neg] at h
  refine And.intro (fun hlt => ?_) (fun hle => ?_)
  . have := congrArg Fp.neg (h.1 (by linarith))
    rwa [neg_neg, neg_neg] at this
  . have := congrArg Fp.neg (h.2 (by linarith))
    rwa [neg_neg, neg_neg] at this

public theorem round_overflow (F : Format) (x : Real) :
    (F.round .nearestEven x = .inf false ->
      (F.round .down x).toReal = some F.maxFinite /\ F.round .up x = .inf false) /\
    (F.round .nearestEven x = .inf true ->
      F.round .down x = .inf true /\ (F.round .up x).toReal = some (-F.maxFinite)) := by
  have hthr := maxFinite_lt_threshold F
  have hpos := maxFinite_pos F
  have key : forall y : Real, F.round .nearestEven y = .inf false ->
      (F.round .down y).toReal = some F.maxFinite /\ F.round .up y = .inf false := by
    intro y h
    have hy : F.threshold <= y := by
      by_contra hc
      by_cases hc' : y <= -F.threshold
      . have := (round_nearest_overflow F (x := -y) (by linarith)).2
        rw [_root_.neg_neg, h] at this
        cases this
      . have hf : (F.round .nearestEven y).toReal = some (F.nearest y) := by
          by_cases h0 : y = 0
          . exact round_nearest_finite F (by rw [h0, abs_zero]; exact hpos.le)
          . simp only [Format.round, ite_eq_right h0, ite_eq_right hc, ite_eq_right hc']
            exact ofValue_toReal F (nearest_mem F y) _
        rw [h] at hf
        cases hf
    have hm : F.maxFinite < y := by linarith
    have h1 : -F.maxFinite <= y := by linarith
    constructor
    . rw [round_down_toReal F h1, le_antisymm (le_maxFinite F (down_mem F h1))
        (le_down F (maxFinite_mem F) hm.le)]
    . simp only [Format.round, ite_eq_right (show Not (y = 0) by linarith), ite_eq_left hm]
  refine And.intro (key x) (fun h => ?_)
  have h0 : Ne x 0 := by
    intro h0
    rw [h0] at h
    simp [Format.round] at h
  have hn := round_neg F h0
  have hn' := round_neg F (neg_ne_zero.2 h0)
  rw [_root_.neg_neg] at hn'
  have hk := key (-x) (by rw [hn.1, h]; rfl)
  constructor
  . rw [hn'.2, hk.2]
    rfl
  . have := toReal_neg hk.1
    rwa [hn.2, neg_neg] at this

/-- The directed roundings enclose the real, an infinite endpoint included. -/
public theorem round_encloses (F : Format) (x : Real) :
    (exists u : EReal, (F.round .down x).toEReal = some u /\ u <= (x : EReal)) /\
      (exists u : EReal, (F.round .up x).toEReal = some u /\ (x : EReal) <= u) := by
  have hpos := maxFinite_pos F
  constructor
  . by_cases h : -F.maxFinite <= x
    . exact Exists.intro _ (And.intro (toEReal_of_toReal (round_down_toReal F h))
        (EReal.coe_le_coe_iff.2 (down_le F h)))
    . have h0 : Ne x 0 := by intro h0; rw [h0] at h; exact h (by linarith)
      refine Exists.intro Bot.bot (And.intro ?_ bot_le)
      simp only [Format.round, ite_eq_right h0, ite_eq_left (not_le.1 h)]
      rfl
  . by_cases h : x <= F.maxFinite
    . exact Exists.intro _ (And.intro (toEReal_of_toReal (round_up_toReal F h))
        (EReal.coe_le_coe_iff.2 (le_up F h)))
    . have h0 : Ne x 0 := by intro h0; rw [h0] at h; exact h hpos.le
      refine Exists.intro Top.top (And.intro ?_ le_top)
      simp only [Format.round, ite_eq_right h0, ite_eq_left (not_le.1 h)]
      rfl

/-- One step outward from the rounding to nearest encloses the real, whatever
the side of the error. -/
public theorem nearest_steps_enclose (F : Format) {x s : Real}
    (hs : (F.round .nearestEven x).toReal = some s) :
    (exists u : EReal, (F.round .nearestEven x).pred.toEReal = some u /\ u <= (x : EReal)) /\
      (exists u : EReal, (F.round .nearestEven x).succ.toEReal = some u /\ (x : EReal) <= u) := by
  have hne := ne_nan_of_toReal hs
  have hinf : forall n, Ne (F.round .nearestEven x) (.inf n) := by
    intro n h
    rw [h] at hs
    cases hs
  have h0 : Ne s x -> Ne x 0 := by
    intro h hx
    apply h
    rw [round_nearest_toReal F hs, hx, nearest_self F (zero_mem F)]
  constructor
  . by_cases hlt : x < s
    . rw [<- (round_directed_of_nearest F (h0 hlt.ne') hs).1.1 hlt]
      exact (round_encloses F x).1
    . match pred_lt hne (hinf true) with
      | Exists.intro u (Exists.intro v (And.intro hu (And.intro hv huv))) =>
        rw [toEReal_of_toReal hs] at hv
        rw [<- Option.some.inj hv] at huv
        exact Exists.intro u (And.intro hu
          (huv.le.trans (EReal.coe_le_coe_iff.2 (not_lt.1 hlt))))
  . by_cases hlt : s < x
    . rw [<- (round_directed_of_nearest F (h0 hlt.ne) hs).2.1 hlt]
      exact (round_encloses F x).2
    . match lt_succ hne (hinf false) with
      | Exists.intro u (Exists.intro v (And.intro hu (And.intro hv huv))) =>
        rw [toEReal_of_toReal hs] at hu
        rw [<- Option.some.inj hu] at huv
        exact Exists.intro v (And.intro hv
          ((EReal.coe_le_coe_iff.2 (not_lt.1 hlt)).trans huv.le))

/-! ## Exact results of finite operands -/

public theorem deliver_num_ne_nan (F : Format) (mode : Mode) (n : Bool) (v : Real) :
    Ne (F.deliver mode (.num n v)) .nan := by
  simp only [Format.deliver]
  split_ifs
  . simp
  . exact round_ne_nan F mode v

public theorem deliver_nearest_finite (F : Format) (n : Bool) {v : Real} (h : |v| <= F.maxFinite) :
    (F.deliver .nearestEven (.num n v)).toReal = some (F.nearest v) := by
  simp only [Format.deliver]
  split_ifs with h0
  . rw [h0, nearest_self F (zero_mem F)]
    rfl
  . exact round_nearest_finite F h

private theorem deliver_nearest_negative (F : Format) (n : Bool) (v : Real) :
    (F.deliver .nearestEven (.num n v)).negative =
      (open Classical in if v = 0 then n else decide (v < 0)) := by
  simp only [Format.deliver]
  split_ifs
  . rfl
  . exact round_nearest_negative F v

public theorem mul_eq_deliver (F : Format) (mode : Mode) {a b : Fp F} {x y : Real}
    (ha : a.toReal = some x) (hb : b.toReal = some y) :
    F.mul mode a b = F.deliver mode (.num (xor a.negative b.negative) (x * y)) := by
  rw [Format.mul, exact_of_toReal ha, exact_of_toReal hb]
  rfl

public theorem div_eq_deliver (F : Format) (mode : Mode) {a b : Fp F} {x y : Real}
    (ha : a.toReal = some x) (hb : b.toReal = some y) (hy : Ne y 0) :
    F.div mode a b = F.deliver mode (.num (xor a.negative b.negative) (x / y)) := by
  rw [Format.div, exact_of_toReal ha, exact_of_toReal hb]
  simp only [Exact.div, ite_eq_right hy]

/-- The value of a datum with a clear sign bit is not negative. -/
public theorem nonneg_of_negative {F : Format} {a : Fp F} {x : Real} (ha : a.toReal = some x)
    (hn : a.negative = false) : 0 <= x := by
  by_contra hc
  rw [negative_of_toReal ha (not_le.1 hc).ne] at hn
  simp [not_le.1 hc] at hn

public theorem sqrt_eq_deliver (F : Format) (mode : Mode) {a : Fp F} {x : Real}
    (ha : a.toReal = some x) (hn : a.negative = false) :
    F.sqrt mode a = F.deliver mode (.num false (Real.sqrt x)) := by
  rw [Format.sqrt, exact_of_toReal ha, hn]
  simp only [Exact.sqrt]
  split_ifs with h0 h1
  . rw [h0, Real.sqrt_zero]
  . exact absurd h1 (not_lt.2 (nonneg_of_negative ha hn))
  . rfl

public theorem fma_eq_deliver (F : Format) (mode : Mode) {a b c : Fp F} {x y z : Real}
    (ha : a.toReal = some x) (hb : b.toReal = some y) (hc : c.toReal = some z) :
    F.fma mode a b c = F.deliver mode (.num
      (open Classical in if x * y + z = 0 then
        Exact.zeroSign mode (xor a.negative b.negative) c.negative
      else decide (x * y + z < 0)) (x * y + z)) := by
  rw [Format.fma, exact_of_toReal ha, exact_of_toReal hb, exact_of_toReal hc]
  rfl

public theorem fma_ne_nan (F : Format) (mode : Mode) {a b c : Fp F} {x y z : Real}
    (ha : a.toReal = some x) (hb : b.toReal = some y) (hc : c.toReal = some z) :
    Ne (F.fma mode a b c) .nan := by
  rw [fma_eq_deliver F mode ha hb hc]
  exact deliver_num_ne_nan F mode _ _

/-! ## Signs of the residuals -/

/-- The sign bit of a fused multiply-add whose two terms have opposite signs is
the sign of the exact result, also where that is zero or underflows. -/
private theorem fma_negative_iff (F : Format) {a b c : Fp F} {x y z : Real}
    (ha : a.toReal = some x) (hb : b.toReal = some y) (hc : c.toReal = some z)
    (h : xor a.negative b.negative = !c.negative) :
    (F.fma .nearestEven a b c).negative = true <-> x * y + z < 0 := by
  rw [fma_eq_deliver F _ ha hb hc, deliver_nearest_negative, h]
  by_cases h0 : x * y + z = 0
  . simp [h0, Exact.zeroSign]
  . simp [h0]

public theorem product_residual_sign (F : Format) {a b : Fp F} {x y s : Real}
    (ha : a.toReal = some x) (hb : b.toReal = some y)
    (hs : (F.mul .nearestEven a b).toReal = some s) :
    ((F.fma .nearestEven a b (F.mul .nearestEven a b).neg).negative = true <-> x * y < s) /\
    ((F.fma .nearestEven a.neg b (F.mul .nearestEven a b)).negative = true <-> s < x * y) := by
  have hsign : (F.mul .nearestEven a b).negative = xor a.negative b.negative := by
    rw [mul_eq_deliver F _ ha hb, deliver_nearest_negative]
    split_ifs with h0
    . rfl
    . have hx := left_ne_zero_of_mul h0
      have hy := right_ne_zero_of_mul h0
      rw [negative_of_toReal ha hx, negative_of_toReal hb hy]
      rcases lt_or_gt_of_ne hx with hx | hx <;> rcases lt_or_gt_of_ne hy with hy | hy
      . simp [hx, hy, (mul_pos_of_neg_of_neg hx hy).le]
      . simp [hx, hy.le, mul_neg_of_neg_of_pos hx hy]
      . simp [hx.le, hy, mul_neg_of_pos_of_neg hx hy]
      . simp [not_lt.2 hx.le, not_lt.2 hy.le, not_lt.2 (mul_pos hx hy).le]
  constructor
  . rw [fma_negative_iff F ha hb (toReal_neg hs)
      (by rw [negative_neg (ne_nan_of_toReal hs), hsign, Bool.not_not])]
    constructor <;> intro h <;> linarith
  . rw [fma_negative_iff F (toReal_neg ha) hb hs
      (by rw [negative_neg (ne_nan_of_toReal ha), hsign, Bool.not_xor])]
    constructor <;> intro h <;> linarith

public theorem quotient_residual_sign (F : Format) {a b : Fp F} {x y s : Real}
    (ha : a.toReal = some x) (hb : b.toReal = some y) (hy : 0 < y)
    (hs : (F.div .nearestEven a b).toReal = some s) :
    ((F.fma .nearestEven (F.div .nearestEven a b).neg b a).negative = true <-> x / y < s) /\
    ((F.fma .nearestEven (F.div .nearestEven a b) b a.neg).negative = true <-> s < x / y) := by
  have hbn : b.negative = false := by
    rw [negative_of_toReal hb hy.ne']
    simp [hy.le]
  have hxy : x / y * y = x := by field_simp
  have hsign : (F.div .nearestEven a b).negative = a.negative := by
    rw [div_eq_deliver F _ ha hb hy.ne', deliver_nearest_negative, hbn, Bool.xor_false]
    split_ifs with h0
    . rfl
    . have hx : Ne x 0 := fun h => h0 (by rw [h, zero_div])
      rw [negative_of_toReal ha hx]
      congr 1
      rw [eq_iff_iff]
      constructor <;> intro h <;> by_contra hc <;> nlinarith
  constructor
  . rw [fma_negative_iff F (toReal_neg hs) hb ha
      (by rw [negative_neg (ne_nan_of_toReal hs), hsign, hbn, Bool.xor_false])]
    constructor <;> intro h <;> by_contra hc <;> nlinarith
  . rw [fma_negative_iff F hs hb (toReal_neg ha)
      (by rw [negative_neg (ne_nan_of_toReal ha), hsign, hbn, Bool.xor_false, Bool.not_not])]
    constructor <;> intro h <;> by_contra hc <;> nlinarith

public theorem sqrt_residual_sign (F : Format) {a : Fp F} {x s : Real}
    (ha : a.toReal = some x) (hn : a.negative = false)
    (hs : (F.sqrt .nearestEven a).toReal = some s) :
    ((F.fma .nearestEven (F.sqrt .nearestEven a).neg (F.sqrt .nearestEven a) a).negative = true <->
      Real.sqrt x < s) /\
    ((F.fma .nearestEven (F.sqrt .nearestEven a) (F.sqrt .nearestEven a) a.neg).negative = true <->
      s < Real.sqrt x) := by
  have hsign : (F.sqrt .nearestEven a).negative = false := by
    rw [sqrt_eq_deliver F _ ha hn, deliver_nearest_negative]
    split_ifs
    . rfl
    . simp [Real.sqrt_nonneg x]
  have h1 := Real.sqrt_lt_sqrt_iff (nonneg_of_negative ha hn) (y := s * s)
  have h2 := Real.sqrt_lt_sqrt_iff (mul_self_nonneg s) (y := x)
  rw [Real.sqrt_mul_self (nonneg_of_negative hs hsign)] at h1 h2
  rw [h1, h2]
  constructor
  . rw [fma_negative_iff F (toReal_neg hs) hs ha
      (by rw [negative_neg (ne_nan_of_toReal hs), hsign, hn]; rfl)]
    constructor <;> intro h <;> linarith
  . rw [fma_negative_iff F hs hs (toReal_neg ha)
      (by rw [negative_neg (ne_nan_of_toReal ha), hsign, hn]; rfl)]
    constructor <;> intro h <;> linarith

public theorem twoSum_error_sign (F : Format) (hex : F.TwoSumExact) {a b : Fp F} {x y s t : Real}
    (ha : a.toReal = some x) (hb : b.toReal = some y) (hs : (F.twoSum a b).1.toReal = some s)
    (ht : (F.twoSum a b).2.toReal = some t) : (t < 0 <-> x + y < s) /\ (0 < t <-> s < x + y) := by
  have := hex a b x y s t ha hb hs ht
  constructor <;> constructor <;> intro h <;> linarith

/-! ## Negated and nonfinite operands -/

private theorem exact_neg {F : Format} (a : Fp F) :
    a.neg.exact = match a.exact with
      | .nan => .nan
      | .inf s => .inf (!s)
      | .num s v => .num (!s) (-v) := by
  cases a with
  | zero _ => simp [Fp.neg, Fp.exact]
  | finite _ _ h0 => simp only [Fp.neg, Fp.exact, decide_neg_lt h0]
  | inf _ => rfl
  | nan => rfl

/-- A quotient does not change when both operands change sign, zeros, infinities
and NaN included. -/
public theorem div_neg_neg (F : Format) (mode : Mode) (a b : Fp F) :
    F.div mode a.neg b.neg = F.div mode a b := by
  rw [Format.div, Format.div, exact_neg, exact_neg]
  cases a.exact <;> cases b.exact <;> simp [Exact.div]

/-- With an operand that is NaN or an infinity the exact result is NaN, an
infinity or a zero, and every rounding direction delivers it alike. -/
public theorem mode_of_nonfinite (F : Format) (m m' : Mode) {a b : Fp F}
    (h : a.toReal = none \/ b.toReal = none) :
    F.add m a b = F.add m' a b /\ F.mul m a b = F.mul m' a b /\ F.div m a b = F.div m' a b := by
  revert h
  cases a <;> cases b <;>
    simp [Fp.toReal, Format.add, Format.mul, Format.div, Fp.exact, Exact.add, Exact.mul, Exact.div,
      Format.deliver] <;>
    split_ifs <;> simp

public theorem sqrt_mode_of_nonfinite (F : Format) (m m' : Mode) {a : Fp F}
    (h : a.toReal = none) : F.sqrt m a = F.sqrt m' a := by
  revert h
  cases a <;> simp [Fp.toReal, Format.sqrt, Fp.exact, Exact.sqrt, Format.deliver]
  split_ifs <;> rfl

end Kalyx.Proofs.Binary64.DirectedRounding
