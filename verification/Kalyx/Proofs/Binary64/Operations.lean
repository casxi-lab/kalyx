module

public import Kalyx.Statements.Binary64.Format
public import Kalyx.Statements.Binary64.Witnesses
import Kalyx.Proofs.Binary64.Format
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalar Part 1: proofs for datum rounding, operations and witnesses

Proves `DatumAndRounding`, `SingleRoundingOperations`, `SpecialValueRules`,
and `RoundingAndOperationWitnesses`, and exports reusable datum and operation
lemmas for downstream Part 1 proof modules.
-/

namespace Kalyx.Proofs.Binary64.Operations

open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64
open Kalyx.Proofs.Binary64.Format

/-! ## Datum projections and rounding -/

public theorem toReal_mem {F : Format} {a : Fp F} {x : Real} (h : a.toReal = some x) :
    F.repr x := by
  cases a with
  | zero _ => rw [<- Option.some.inj h]; exact zero_mem F
  | finite _ hy _ => rw [<- Option.some.inj h]; exact hy
  | inf _ => exact absurd h (by simp [Fp.toReal])
  | nan => exact absurd h (by simp [Fp.toReal])

public theorem toReal_neg {F : Format} {a : Fp F} {x : Real} (h : a.toReal = some x) :
    a.neg.toReal = some (-x) := by
  cases a with
  | zero _ =>
    rw [<- Option.some.inj h]
    simp [Fp.toReal, Fp.neg]
  | finite _ _ _ =>
    rw [<- Option.some.inj h]
    rfl
  | inf _ => exact absurd h (by simp [Fp.toReal])
  | nan => exact absurd h (by simp [Fp.toReal])

public theorem ofValue_toReal (F : Format) {v : Real} (hv : F.repr v) (n : Bool) :
    (F.ofValue n v).toReal = some v := by
  unfold Format.ofValue
  rw [dite_eq_left hv]
  split_ifs with h0
  . simp [Fp.toReal, h0]
  . rfl

public theorem ofValue_ne_nan (F : Format) {v : Real} (hv : F.repr v) (n : Bool) :
    Ne (F.ofValue n v) .nan := by
  unfold Format.ofValue
  rw [dite_eq_left hv]
  split_ifs <;> simp

public theorem round_ne_nan (F : Format) (mode : Mode) (x : Real) :
    Ne (F.round mode x) .nan := by
  cases mode with
  | nearestEven =>
    simp only [Format.round]
    split_ifs
    . simp
    . simp
    . simp
    . exact ofValue_ne_nan F (nearest_mem F x) _
  | down =>
    simp only [Format.round]
    split_ifs with _ h
    . simp
    . simp
    . exact ofValue_ne_nan F (down_mem F (not_lt.1 h)) _
  | up =>
    simp only [Format.round]
    split_ifs with _ h
    . simp
    . simp
    . exact ofValue_ne_nan F (up_mem F (not_lt.1 h)) _

public theorem round_self (F : Format) (mode : Mode) {x : Real} (hx : F.repr x) (h0 : Ne x 0) :
    F.round mode x = .finite x hx h0 := by
  have h1 := neg_maxFinite_le F hx
  have h2 := le_maxFinite F hx
  have h3 : Not (F.threshold <= x) := by linarith [maxFinite_lt_threshold F]
  have h4 : Not (x <= -F.threshold) := by linarith [maxFinite_lt_threshold F]
  have hv : forall n, F.ofValue n x = .finite x hx h0 := by
    intro n
    unfold Format.ofValue
    rw [dite_eq_left hx, dite_eq_right h0]
  cases mode
  . simp only [Format.round, ite_eq_right (fun h => absurd h h0),
      ite_eq_right (fun h => absurd h h3), ite_eq_right (fun h => absurd h h4),
      nearest_self F hx, hv]
  . simp only [Format.round, ite_eq_right (fun h => absurd h h0),
      ite_eq_right (fun h => absurd h (not_lt.2 h1)), down_self F hx, hv]
  . simp only [Format.round, ite_eq_right (fun h => absurd h h0),
      ite_eq_right (fun h => absurd h (not_lt.2 h2)), up_self F hx, hv]

public theorem round_down_le (F : Format) {x v : Real}
    (h : (F.round .down x).toReal = some v) : v <= x := by
  by_cases h0 : x = 0
  . subst h0
    simp [Format.round, Fp.toReal] at h
    linarith
  . simp only [Format.round, ite_eq_right (fun hc => absurd hc h0)] at h
    split_ifs at h with hlt
    . simp [Fp.toReal] at h
    . have hm : -F.maxFinite <= x := not_lt.1 hlt
      rw [ofValue_toReal F (down_mem F hm)] at h
      rw [<- Option.some.inj h]
      exact down_le F hm

public theorem le_round_up (F : Format) {x v : Real}
    (h : (F.round .up x).toReal = some v) : x <= v := by
  by_cases h0 : x = 0
  . subst h0
    simp [Format.round, Fp.toReal] at h
    linarith
  . simp only [Format.round, ite_eq_right (fun hc => absurd hc h0)] at h
    split_ifs at h with hlt
    . simp [Fp.toReal] at h
    . have hm : x <= F.maxFinite := not_lt.1 hlt
      rw [ofValue_toReal F (up_mem F hm)] at h
      rw [<- Option.some.inj h]
      exact le_up F hm

public theorem round_nearest_toReal (F : Format) {x v : Real}
    (h : (F.round .nearestEven x).toReal = some v) : v = F.nearest x := by
  by_cases h0 : x = 0
  . subst h0
    simp [Format.round, Fp.toReal] at h
    rw [nearest_self F (zero_mem F)]
    linarith
  . simp only [Format.round, ite_eq_right (fun hc => absurd hc h0)] at h
    split_ifs at h
    . simp [Fp.toReal] at h
    . simp [Fp.toReal] at h
    . rw [ofValue_toReal F (nearest_mem F x)] at h
      exact (Option.some.inj h).symm

public theorem round_down_toReal (F : Format) {x : Real} (h : -F.maxFinite <= x) :
    (F.round .down x).toReal = some (F.down x) := by
  by_cases h0 : x = 0
  . subst h0
    simp [Format.round, Fp.toReal, down_self F (zero_mem F)]
  . simp only [Format.round, ite_eq_right (fun hc => absurd hc h0),
      ite_eq_right (fun hc => absurd hc (not_lt.2 h))]
    exact ofValue_toReal F (down_mem F h) _

public theorem round_up_toReal (F : Format) {x : Real} (h : x <= F.maxFinite) :
    (F.round .up x).toReal = some (F.up x) := by
  by_cases h0 : x = 0
  . subst h0
    simp [Format.round, Fp.toReal, up_self F (zero_mem F)]
  . simp only [Format.round, ite_eq_right (fun hc => absurd hc h0),
      ite_eq_right (fun hc => absurd hc (not_lt.2 h))]
    exact ofValue_toReal F (up_mem F h) _

public theorem round_nearest_overflow (F : Format) {x : Real} (h : F.threshold <= x) :
    F.round .nearestEven x = .inf false /\ F.round .nearestEven (-x) = .inf true := by
  have hpos : 0 < x := lt_of_lt_of_le ((maxFinite_pos F).trans (maxFinite_lt_threshold F)) h
  constructor
  . simp only [Format.round, ite_eq_right hpos.ne', ite_eq_left h]
  . have h1 : Not (F.threshold <= -x) := by linarith [maxFinite_pos F, maxFinite_lt_threshold F]
    simp only [Format.round, ite_eq_right (neg_ne_zero.2 hpos.ne'),
      ite_eq_right h1, ite_eq_left (neg_le_neg h)]

public theorem two_zpow_qmin_le_abs (F : Format) {x : Real} (hx : F.repr x) (h0 : Ne x 0) :
    (2 : Real) ^ F.qmin <= |x| := by
  match (mem_repr_iff F).1 hx with
  | Exists.intro m (Exists.intro e (And.intro _ (And.intro he1 (And.intro _ hme)))) =>
    rw [hme] at h0
    rw [hme]
    have hm : Ne m 0 := by
      intro hm0
      rw [hm0] at h0
      simp at h0
    have h1 : (1 : Real) <= |(m : Real)| := by exact_mod_cast Int.one_le_abs hm
    have he : (0 : Real) < 2 ^ e := zpow_pos (by norm_num) e
    rw [abs_mul, abs_of_pos he]
    calc (2 : Real) ^ F.qmin <= 2 ^ e := two_zpow_le_two_zpow he1
      _ = 1 * 2 ^ e := (one_mul _).symm
      _ <= |(m : Real)| * 2 ^ e := mul_le_mul_of_nonneg_right h1 he.le

/-- Proves `DatumAndRounding`. -/
public theorem datumAndRounding : DatumAndRounding :=
  And.intro (fun _ _ _ h => And.intro (toReal_mem h) (toReal_neg h))
  (And.intro (fun _ _ => And.intro rfl rfl)
  (And.intro (fun F _ n hv => And.intro (ofValue_toReal F hv n) (ofValue_ne_nan F hv n))
  (And.intro (fun F mode x => round_ne_nan F mode x)
  (And.intro (fun F mode _ hx h0 => round_self F mode hx h0)
  (And.intro (fun F _ _ => And.intro (fun h => round_down_le F h)
    (And.intro (fun h => le_round_up F h) (fun h => round_nearest_toReal F h)))
  (And.intro (fun F _ => And.intro (fun h => round_down_toReal F h)
    (And.intro (fun h => round_up_toReal F h) (fun h => round_nearest_overflow F h)))
  (fun F _ hx h0 => two_zpow_qmin_le_abs F hx h0)))))))

/-! ## Single-rounding operations -/

public theorem exact_of_toReal {F : Format} {a : Fp F} {x : Real} (h : a.toReal = some x) :
    a.exact = .num a.negative x := by
  cases a with
  | zero _ => rw [<- Option.some.inj h]; rfl
  | finite _ _ _ => rw [<- Option.some.inj h]; rfl
  | inf _ => simp [Fp.toReal] at h
  | nan => simp [Fp.toReal] at h

public theorem deliver_num_toReal (F : Format) (mode : Mode) {v : Real} (hv : F.repr v) (n : Bool) :
    (F.deliver mode (.num n v)).toReal = some v := by
  simp only [Format.deliver]
  split_ifs with h0
  . simp [Fp.toReal, h0]
  . rw [round_self F mode hv h0]
    rfl

public theorem add_toReal (F : Format) (mode : Mode) {a b : Fp F} {x y : Real}
    (ha : a.toReal = some x) (hb : b.toReal = some y) (h : F.repr (x + y)) :
    (F.add mode a b).toReal = some (x + y) := by
  rw [Format.add, exact_of_toReal ha, exact_of_toReal hb]
  simp only [Exact.add]
  exact deliver_num_toReal F mode h _

public theorem sub_toReal (F : Format) (mode : Mode) {a b : Fp F} {x y : Real}
    (ha : a.toReal = some x) (hb : b.toReal = some y) (h : F.repr (x - y)) :
    (F.sub mode a b).toReal = some (x - y) := by
  rw [Format.sub, sub_eq_add_neg] at *
  exact add_toReal F mode ha (toReal_neg hb) h

public theorem mul_toReal (F : Format) (mode : Mode) {a b : Fp F} {x y : Real}
    (ha : a.toReal = some x) (hb : b.toReal = some y) (h : F.repr (x * y)) :
    (F.mul mode a b).toReal = some (x * y) := by
  rw [Format.mul, exact_of_toReal ha, exact_of_toReal hb]
  simp only [Exact.mul]
  exact deliver_num_toReal F mode h _

public theorem div_toReal (F : Format) (mode : Mode) {a b : Fp F} {x y : Real}
    (ha : a.toReal = some x) (hb : b.toReal = some y) (hy : Ne y 0) (h : F.repr (x / y)) :
    (F.div mode a b).toReal = some (x / y) := by
  rw [Format.div, exact_of_toReal ha, exact_of_toReal hb]
  simp only [Exact.div, ite_eq_right (fun hc => absurd hc hy)]
  exact deliver_num_toReal F mode h _

public theorem sqrt_toReal (F : Format) (mode : Mode) {a : Fp F} {x : Real}
    (ha : a.toReal = some x) (hx : 0 < x) (h : F.repr (Real.sqrt x)) :
    (F.sqrt mode a).toReal = some (Real.sqrt x) := by
  rw [Format.sqrt, exact_of_toReal ha]
  simp only [Exact.sqrt, ite_eq_right (fun hc => absurd hc hx.ne'),
    ite_eq_right (fun hc => absurd hc (not_lt.2 hx.le))]
  exact deliver_num_toReal F mode h _

public theorem fma_toReal (F : Format) (mode : Mode) {a b c : Fp F} {x y z : Real}
    (ha : a.toReal = some x) (hb : b.toReal = some y) (hc : c.toReal = some z)
    (h : F.repr (x * y + z)) :
    (F.fma mode a b c).toReal = some (x * y + z) := by
  rw [Format.fma, exact_of_toReal ha, exact_of_toReal hb, exact_of_toReal hc]
  simp only [Exact.mul, Exact.add]
  exact deliver_num_toReal F mode h _

public theorem add_eq_round (F : Format) (mode : Mode) {a b : Fp F} {x y : Real}
    (ha : a.toReal = some x) (hb : b.toReal = some y) (h : Ne (x + y) 0) :
    F.add mode a b = F.round mode (x + y) := by
  rw [Format.add, exact_of_toReal ha, exact_of_toReal hb]
  simp only [Exact.add, Format.deliver, ite_eq_right (fun hc => absurd hc h)]

public theorem mul_eq_round (F : Format) (mode : Mode) {a b : Fp F} {x y : Real}
    (ha : a.toReal = some x) (hb : b.toReal = some y) (h : Ne (x * y) 0) :
    F.mul mode a b = F.round mode (x * y) := by
  rw [Format.mul, exact_of_toReal ha, exact_of_toReal hb]
  simp only [Exact.mul, Format.deliver, ite_eq_right (fun hc => absurd hc h)]

public theorem div_eq_round (F : Format) (mode : Mode) {a b : Fp F} {x y : Real}
    (ha : a.toReal = some x) (hb : b.toReal = some y) (hx : Ne x 0) (hy : Ne y 0) :
    F.div mode a b = F.round mode (x / y) := by
  rw [Format.div, exact_of_toReal ha, exact_of_toReal hb]
  simp only [Exact.div, ite_eq_right (fun hc => absurd hc hy), Format.deliver,
    ite_eq_right (fun hc => absurd hc (div_ne_zero hx hy))]

public theorem sqrt_eq_round (F : Format) (mode : Mode) {a : Fp F} {x : Real}
    (ha : a.toReal = some x) (hx : 0 < x) :
    F.sqrt mode a = F.round mode (Real.sqrt x) := by
  rw [Format.sqrt, exact_of_toReal ha]
  simp only [Exact.sqrt, ite_eq_right (fun hc => absurd hc hx.ne'),
    ite_eq_right (fun hc => absurd hc (not_lt.2 hx.le)), Format.deliver,
    ite_eq_right (fun hc => absurd hc (Real.sqrt_pos.2 hx).ne')]

public theorem fma_eq_round (F : Format) (mode : Mode) {a b c : Fp F} {x y z : Real}
    (ha : a.toReal = some x) (hb : b.toReal = some y) (hc : c.toReal = some z)
    (h : Ne (x * y + z) 0) :
    F.fma mode a b c = F.round mode (x * y + z) := by
  rw [Format.fma, exact_of_toReal ha, exact_of_toReal hb, exact_of_toReal hc]
  simp only [Exact.mul, Exact.add, Format.deliver, ite_eq_right (fun hc' => absurd hc' h)]

/-- Proves `SingleRoundingOperations`. -/
public theorem singleRoundingOperations : SingleRoundingOperations := by
  refine And.intro (fun mode e => And.intro rfl (And.intro (by cases e <;> rfl)
    (And.intro (by cases e <;> rfl) (by cases e <;> rfl))))
    (And.intro (fun _ _ _ h => exact_of_toReal h)
    (And.intro (fun F mode _ n hv => deliver_num_toReal F mode hv n)
    (And.intro (fun F mode _ _ _ _ ha hb =>
      And.intro (fun h => add_toReal F mode ha hb h)
      (And.intro (fun h => sub_toReal F mode ha hb h)
      (And.intro (fun h => mul_toReal F mode ha hb h)
      (And.intro (fun hy h => div_toReal F mode ha hb hy h)
      (And.intro (fun h => add_eq_round F mode ha hb h)
      (And.intro (fun h => mul_eq_round F mode ha hb h)
        (fun hx hy => div_eq_round F mode ha hb hx hy)))))))
    (And.intro (fun F mode _ _ ha hx =>
      And.intro (fun h => sqrt_toReal F mode ha hx h) (sqrt_eq_round F mode ha hx))
    (And.intro (fun F mode _ _ _ _ _ _ ha hb hc =>
      And.intro (fun h => fma_toReal F mode ha hb hc h) (fun h => fma_eq_round F mode ha hb hc h))
    (fun _ _ _ _ => rfl))))))

/-! ## IEEE 754 special-value rules -/

public theorem sub_self_nearest (F : Format) (a : Fp F) {x : Real} (ha : a.toReal = some x) :
    F.sub .nearestEven a a = .zero false := by
  have hsign : (a.negative && a.neg.negative) = false := by
    cases a with
    | zero _ => simp [Fp.negative, Fp.neg]
    | finite y _ _ =>
      by_cases hneg : y < 0
      . simp [Fp.negative, Fp.neg, hneg, show Not (-y < 0) by linarith]
      . simp [Fp.negative, Fp.neg, hneg]
    | inf _ => simp [Fp.toReal] at ha
    | nan => simp [Fp.toReal] at ha
  rw [Format.sub, Format.add, exact_of_toReal ha, exact_of_toReal (toReal_neg ha)]
  simp [Exact.add, Format.deliver, Exact.zeroSign, hsign]

public theorem div_finite_inf (F : Format) (mode : Mode) (t : Bool) {x : Real}
    (hx : F.repr x) (h0 : Ne x 0) :
    F.div mode (.finite x hx h0) (.inf t) =
      (open Classical in .zero (xor (decide (x < 0)) t)) := by
  simp [Format.div, Exact.div, Fp.exact, Format.deliver]

/-- Proves `SpecialValueRules`. -/
public theorem specialValueRules : SpecialValueRules := by
  have hex_add_nan : forall mode (e : Exact), e.add mode .nan = .nan := by
    intro mode e; cases e <;> rfl
  have hex_mul_nan : forall (e : Exact), e.mul .nan = .nan := by
    intro e; cases e <;> rfl
  refine And.intro (fun F mode a b c =>
      And.intro rfl
      (And.intro (by cases a <;> rfl)
      (And.intro rfl
      (And.intro (by cases a <;> rfl)
      (And.intro rfl
      (And.intro (by cases a <;> rfl)
      (And.intro rfl
      (And.intro rfl
      (And.intro (by simp only [Format.fma, Fp.exact, hex_mul_nan, Exact.add, Format.deliver])
        (by simp only [Format.fma, Fp.exact, hex_add_nan, Format.deliver]))))))))))
    (And.intro (fun F mode =>
      And.intro (by simp [Format.add, Exact.add, Fp.exact, Format.deliver])
      (And.intro (by simp [Format.add, Exact.add, Fp.exact, Format.deliver])
      (And.intro (by simp [Format.add, Exact.add, Exact.zeroSign, Fp.exact, Format.deliver])
      (And.intro (by simp [Format.add, Exact.add, Exact.zeroSign, Fp.exact, Format.deliver])
        (by simp [Format.add, Exact.add, Exact.zeroSign, Fp.exact, Format.deliver])))))
    (And.intro (fun F a _ ha => sub_self_nearest F a ha)
    (And.intro (fun F mode s t =>
      And.intro (by simp [Format.mul, Exact.mul, Fp.exact, Format.deliver])
      (And.intro (by simp [Format.div, Exact.div, Fp.exact, Format.deliver])
      (And.intro (by simp [Format.div, Exact.div, Fp.exact, Format.deliver])
      (And.intro (by simp [Format.div, Exact.div, Fp.exact, Format.deliver])
      (And.intro (by simp [Format.sqrt, Exact.sqrt, Fp.exact, Format.deliver])
      (And.intro (by simp [Format.sqrt, Exact.sqrt, Fp.exact, Format.deliver])
        (by simp [Format.sqrt, Exact.sqrt, Fp.exact, Format.deliver])))))))
    (And.intro (fun F mode t x hx h0 =>
      And.intro (by simp [Format.div, Exact.div, Fp.exact, Format.deliver, h0])
        (div_finite_inf F mode t hx h0))
    (fun F mode x hx hneg => by
      simp [Format.sqrt, Exact.sqrt, Fp.exact, Format.deliver, hneg, hneg.ne])))))

/-! ## Concrete rounding and operation witnesses -/

public theorem neighbours_one_add_half_ulp :
    binary64.down (1 + (2 : Real) ^ (-53 : Int)) = 1 /\
      binary64.up (1 + (2 : Real) ^ (-53 : Int)) = 1 + (2 : Real) ^ (-52 : Int) /\
      binary64.nearest (1 + (2 : Real) ^ (-53 : Int)) =
        binary64.choose (1 + (2 : Real) ^ (-53 : Int)) 1 (1 + (2 : Real) ^ (-52 : Int)) := by
  have hq : (2 : Real) ^ ((0 : Int) - ((binary64.p : Int) - 1)) = (2 : Real) ^ (-52 : Int) := by
    norm_num [binary64]
  have e1 : ((2 ^ 52 : Int) : Real) * (2 : Real) ^ (-52 : Int) = 1 := by
    push_cast
    norm_num
  have e2 : (((2 ^ 52 : Int) : Real) + 1) * (2 : Real) ^ (-52 : Int) = 1 + (2 : Real) ^ (-52 : Int) := by
    push_cast
    norm_num
  have h := nearest_of_between binary64 (x := 1 + (2 : Real) ^ (-53 : Int)) (k := 0) (N := 2 ^ 52)
    (by rw [hq]; norm_num)
    ((mem_repr_iff binary64).2 (Exists.intro (2 ^ 52) (Exists.intro (-52)
      (And.intro (by norm_num [binary64]) (And.intro (by norm_num [Format.qmin, binary64])
        (And.intro (by norm_num [Format.qmax, binary64]) (by rw [hq])))))))
    ((mem_repr_iff binary64).2 (Exists.intro (2 ^ 52 + 1) (Exists.intro (-52)
      (And.intro (by norm_num [binary64]) (And.intro (by norm_num [Format.qmin, binary64])
        (And.intro (by norm_num [Format.qmax, binary64]) (by rw [hq]; push_cast; ring)))))))
    (by rw [hq]; norm_num) (by rw [hq]; norm_num)
  rw [hq, e1, e2] at h
  exact h

public theorem nearest_one_add_half_ulp :
    binary64.nearest (1 + (2 : Real) ^ (-53 : Int)) = 1 := by
  have hlog : Int.log 2 |(1 : Real) + (2 : Real) ^ (-53 : Int)| = 0 :=
    log_eq_of_bounds (by rw [abs_of_pos (by positivity)]; norm_num)
      (by rw [abs_of_pos (by positivity)]; norm_num)
  have hulp : binary64.ulp (1 + (2 : Real) ^ (-53 : Int)) = (2 : Real) ^ (-52 : Int) := by
    rw [Format.ulp, quantumExp_of_ne_zero binary64 (by positivity), hlog]
    norm_num [binary64]
  have hfl : Int.floor ((1 + (2 : Real) ^ (-53 : Int)) /
      binary64.ulp (1 + (2 : Real) ^ (-53 : Int))) = 2 ^ 52 := by
    rw [hulp, Int.floor_eq_iff]
    push_cast
    norm_num
  have hev : Even (Int.floor ((1 + (2 : Real) ^ (-53 : Int)) /
      binary64.ulp (1 + (2 : Real) ^ (-53 : Int)))) := by
    rw [hfl]
    exact Int.even_pow.2 (And.intro even_two (by norm_num))
  rw [neighbours_one_add_half_ulp.2.2]
  unfold Format.choose
  have hlt1 : Not ((1 + (2 : Real) ^ (-53 : Int)) - 1 <
      (1 + (2 : Real) ^ (-52 : Int)) - (1 + (2 : Real) ^ (-53 : Int))) := by norm_num
  have hlt2 : Not ((1 + (2 : Real) ^ (-52 : Int)) - (1 + (2 : Real) ^ (-53 : Int)) <
      (1 + (2 : Real) ^ (-53 : Int)) - 1) := by norm_num
  rw [ite_eq_right hlt1, ite_eq_right hlt2, ite_eq_left hev]

public theorem nearest_two_pow_53_add_one :
    binary64.nearest ((2 : Real) ^ 53 + 1) = (2 : Real) ^ 53 := by
  have hq : (2 : Real) ^ ((53 : Int) - ((binary64.p : Int) - 1)) = 2 := by
    norm_num [binary64]
  have hbetween := nearest_of_between binary64 (x := (2 : Real) ^ 53 + 1) (k := 53) (N := 2 ^ 52)
    (by rw [hq]; norm_num)
    ((mem_repr_iff binary64).2 (Exists.intro (2 ^ 52) (Exists.intro 1
      (And.intro (by norm_num [binary64]) (And.intro (by norm_num [Format.qmin, binary64])
        (And.intro (by norm_num [Format.qmax, binary64]) (by rw [hq]; norm_num)))))))
    ((mem_repr_iff binary64).2 (Exists.intro (2 ^ 52 + 1) (Exists.intro 1
      (And.intro (by norm_num [binary64]) (And.intro (by norm_num [Format.qmin, binary64])
        (And.intro (by norm_num [Format.qmax, binary64]) (by rw [hq]; push_cast; ring)))))))
    (by rw [hq]; norm_num) (by rw [hq]; norm_num)
  have hlog : Int.log 2 |(2 : Real) ^ 53 + 1| = 53 :=
    log_eq_of_bounds (by rw [abs_of_pos (by positivity)]; norm_num)
      (by rw [abs_of_pos (by positivity)]; norm_num)
  have hulp : binary64.ulp ((2 : Real) ^ 53 + 1) = 2 := by
    rw [Format.ulp, quantumExp_of_ne_zero binary64 (by positivity), hlog]
    norm_num [binary64]
  have hfl : Int.floor (((2 : Real) ^ 53 + 1) / binary64.ulp ((2 : Real) ^ 53 + 1)) = 2 ^ 52 := by
    rw [hulp, Int.floor_eq_iff]
    push_cast
    norm_num
  have hev : Even (Int.floor (((2 : Real) ^ 53 + 1) / binary64.ulp ((2 : Real) ^ 53 + 1))) := by
    rw [hfl]
    exact Int.even_pow.2 (And.intro even_two (by norm_num))
  rw [hbetween.2.2, hq]
  unfold Format.choose
  have hlt1 : Not (((2 : Real) ^ 53 + 1) - ((2 ^ 52 : Int) : Real) * 2 <
      (((2 ^ 52 : Int) : Real) + 1) * 2 - ((2 : Real) ^ 53 + 1)) := by push_cast; norm_num
  have hlt2 : Not ((((2 ^ 52 : Int) : Real) + 1) * 2 - ((2 : Real) ^ 53 + 1) <
      ((2 : Real) ^ 53 + 1) - ((2 ^ 52 : Int) : Real) * 2) := by push_cast; norm_num
  rw [ite_eq_right hlt1, ite_eq_right hlt2, ite_eq_left hev]
  push_cast
  norm_num

public theorem nearest_tenth :
    binary64.nearest (1 / 10) = 3602879701896397 / 36028797018963968 := by
  have hq : (2 : Real) ^ ((-4 : Int) - ((binary64.p : Int) - 1)) = (2 : Real) ^ (-56 : Int) := by
    norm_num [binary64]
  have hbetween := nearest_of_between binary64 (x := 1 / 10) (k := -4) (N := 7205759403792793)
    (by rw [hq]; norm_num)
    ((mem_repr_iff binary64).2 (Exists.intro 7205759403792793 (Exists.intro (-56)
      (And.intro (by norm_num [binary64]) (And.intro (by norm_num [Format.qmin, binary64])
        (And.intro (by norm_num [Format.qmax, binary64]) (by rw [hq])))))))
    ((mem_repr_iff binary64).2 (Exists.intro (7205759403792793 + 1) (Exists.intro (-56)
      (And.intro (by norm_num [binary64]) (And.intro (by norm_num [Format.qmin, binary64])
        (And.intro (by norm_num [Format.qmax, binary64]) (by rw [hq]; push_cast; ring)))))))
    (by rw [hq]; norm_num) (by rw [hq]; norm_num)
  rw [hbetween.2.2, hq]
  unfold Format.choose
  push_cast
  norm_num

/-- Proves `RoundingAndOperationWitnesses`. -/
public theorem roundingAndOperationWitnesses : RoundingAndOperationWitnesses := by
  have h10 : Not (binary64.repr (1 / 10 : Real)) := by
    intro h
    have := nearest_self binary64 h
    rw [nearest_tenth] at this
    norm_num at this
  have hov : binary64.round .nearestEven ((2 : Real) ^ (1024 : Int)) = .inf false /\
      binary64.round .nearestEven (-((2 : Real) ^ (1024 : Int))) = .inf true := by
    have h : binary64.threshold <= (2 : Real) ^ (1024 : Int) := by
      have := threshold_lt binary64
      norm_num [binary64] at this
      exact this.le
    exact round_nearest_overflow binary64 h
  have hof1 : binary64.ofValue false 1 = .finite 1 (one_mem binary64) one_ne_zero := by
    unfold Format.ofValue
    rw [dite_eq_left (one_mem binary64), dite_eq_right one_ne_zero]
  have hofm1 : binary64.ofValue true (-1) =
      .finite (-1) (neg_mem binary64 (one_mem binary64)) (by norm_num) := by
    unfold Format.ofValue
    rw [dite_eq_left (neg_mem binary64 (one_mem binary64)), dite_eq_right (by norm_num)]
  have h11 : (binary64.add .nearestEven (binary64.ofValue false 1)
      (binary64.ofValue false 1)).toReal = some 2 /\
      binary64.round .nearestEven 1 = binary64.ofValue false 1 := by
    have h2 : binary64.repr ((1 : Real) + 1) := by
      have := int_mem binary64 2 (by norm_num [binary64])
      rw [one_add_one_eq_two]
      exact_mod_cast this
    rw [hof1]
    refine And.intro ?_ (round_self binary64 _ _ _)
    have := add_toReal binary64 .nearestEven
      (a := .finite 1 (one_mem binary64) one_ne_zero)
      (b := .finite 1 (one_mem binary64) one_ne_zero) rfl rfl h2
    rw [one_add_one_eq_two] at this
    exact this
  have hts : binary64.twoSum (.zero true) (.zero true) = (.zero true, .zero false) := by
    simp [Format.twoSum, Format.add, Format.sub, Fp.neg, Fp.exact, Exact.add, Exact.zeroSign,
      Format.deliver]
  have hdiv : binary64.div .nearestEven (binary64.ofValue false 1) (.inf true) = .zero true /\
      binary64.div .nearestEven (binary64.ofValue true (-1)) (.inf true) = .zero false := by
    rw [hof1, hofm1]
    constructor
    . rw [div_finite_inf]
      simp
    . rw [div_finite_inf]
      simp
  exact And.intro neighbours_one_add_half_ulp
    (And.intro nearest_one_add_half_ulp
    (And.intro nearest_two_pow_53_add_one
    (And.intro nearest_tenth
    (And.intro h10
    (And.intro hov
    (And.intro h11
    (And.intro hts hdiv)))))))

end Kalyx.Proofs.Binary64.Operations
