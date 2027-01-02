module

public import Kalyx.Spec.Binary64.DoubleDouble
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.HalfUlpBounds
import Kalyx.Proofs.Binary64.PatternReadings
import Kalyx.Proofs.Binary64.DoubleDoubleParts
import Kalyx.Proofs.Binary64DoubleDoubleMath.Rounding
import Kalyx.Proofs.Binary64DoubleDoubleMath.Operands
import Kalyx.Proofs.Binary64DoubleDoubleMath.SafeRange
import Kalyx.Proofs.Binary64DoubleDoubleMath.MulLattice
import Kalyx.Proofs.Binary64DoubleDoubleMath.MulBudgets
import Mathlib.Util.CountHeartbeats

/-!
# Double-double multiplication: the error bound

Helper module of the refinement of the double-double code; it registers nothing and
imports no generated code. `ddMul_bound` says that the multiplication of the
specification meets its obligation with the relative error `4 u^2`, for every provider
of the primitive operations that refines them.

`trace` reads off the real value of every step of a product that has a result. From
there on the error is a matter of the reals: `MulBudgets` bounds it, and this module
shows that rounding to nearest and the parts of normalized operands meet its
assumptions, with `MulLattice` for the two cases in which the last addition is exact.
-/

namespace Kalyx.Proofs.Binary64DoubleDoubleMath.MulBound

open Kalyx.Spec.Binary64
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.HalfUlpBounds
open Kalyx.Proofs.Binary64.PatternReadings
open Kalyx.Proofs.Binary64.DoubleDoubleParts
open Kalyx.Proofs.Binary64DoubleDoubleMath.Rounding
open Kalyx.Proofs.Binary64DoubleDoubleMath.Operands
open Kalyx.Proofs.Binary64DoubleDoubleMath.SafeRange
open Kalyx.Proofs.Binary64DoubleDoubleMath.MulLattice
open Kalyx.Proofs.Binary64DoubleDoubleMath.MulBudgets

/-! ## Rounding to nearest at a scale -/

/-- A multiple of a power of the unit roundoff at the scale `2 ^ k`, as one power of two. -/
private theorem unit_scale {c : Real} {k e : Int} (i j : Nat) (hc : c = 2 ^ i)
    (he : e = k + i - 53 * j) : c * unitRoundoff ^ j * (2 : Real) ^ k = (2 : Real) ^ e := by
  rw [mul_assoc, unitRoundoff_pow_mul, hc, <- zpow_natCast (2 : Real) i, <- two_zpow_add, he]
  congr 1
  ring

private theorem unit_scale_one {c : Real} {k e : Int} (i : Nat) (hc : c = 2 ^ i)
    (he : e = k + i - 53) : c * unitRoundoff * (2 : Real) ^ k = (2 : Real) ^ e := by
  rw [<- unit_scale i 1 hc (k := k) (e := e) (by rw [he]; push_cast; ring), pow_one]

private theorem four_eq : (4 : Real) = 2 ^ 2 := by norm_num

private theorem eight_eq : (8 : Real) = 2 ^ 3 := by norm_num

/-- The error of rounding a real below `2 ^ (q + 53)`, which is in the finite range. -/
private theorem error_le {z : Real} {q : Int} (h1 : -1074 <= q) (h2 : q + 53 <= 1023)
    (h : |z| < (2 : Real) ^ (q + 53)) : |binary64.nearest z - z| <= (2 : Real) ^ (q - 1) := by
  have hm := le_maxFinite binary64
    (two_zpow_mem binary64 (show (-1074 : Int) <= q + 53 by omega) h2)
  exact rounding_error_quantum binary64 h1 h
    ((h.trans_le hm).trans (maxFinite_lt_threshold binary64))

/-- Rounding to nearest meets the assumptions of the budgets at every scale that the
operands of the error domain can have. -/
private theorem nearest_roundsAt {k : Int} (h1 : -918 <= k) (h2 : k <= 1023) :
    RoundsAt binary64.nearest unitRoundoff ((2 : Real) ^ k) where
  error_two z hz := by
    rw [unit_scale_one (k := k) (e := k - 105 + 53) 1 (pow_one 2).symm (by push_cast; ring)] at hz
    refine (error_le (by omega) (by omega) hz).trans_eq ?_
    rw [<- one_mul (unitRoundoff ^ 2), unit_scale (e := k - 105 - 1) 0 2 (pow_zero 2).symm
      (by push_cast; ring)]
  error_four z hz := by
    rw [unit_scale_one (k := k) (e := k - 104 + 53) 2 four_eq (by push_cast; ring)] at hz
    refine (error_le (by omega) (by omega) hz).trans_eq ?_
    rw [unit_scale (e := k - 104 - 1) 1 2 (pow_one 2).symm (by push_cast; ring)]
  error_eight z hz := by
    rw [unit_scale_one (k := k) (e := k - 103 + 53) 3 eight_eq (by push_cast; ring)] at hz
    refine (error_le (by omega) (by omega) hz).trans_eq ?_
    rw [unit_scale (e := k - 103 - 1) 2 2 four_eq (by push_cast; ring)]
  error_low z hz := by
    rw [<- one_mul (unitRoundoff ^ 2), unit_scale (k := k) (e := k - 106) 0 2 (pow_zero 2).symm
      (by push_cast; ring)] at hz
    refine (error_le (q := k - 156) (by omega) (by omega)
      (hz.trans_lt (zpow_lt_zpow_right₀ (by norm_num) (by omega)))).trans_eq ?_
    rw [unit_scale (e := k - 156 - 1) 2 3 four_eq (by push_cast; ring)]
  below_two z hz := by
    rw [unit_scale_one (k := k) (e := k - 52) 1 (pow_one 2).symm (by push_cast; ring)] at hz ⊢
    by_contra hc
    have hp : (0 : Real) < (2 : Real) ^ (k - 52) := two_zpow_pos _
    have h := abs_le_abs_nearest binary64
      (two_zpow_mem binary64 (show (-1074 : Int) <= k - 52 by omega)
        (show k - 52 <= (1023 : Int) by omega)) (z := z)
      (by rw [abs_of_pos hp]; exact not_lt.1 hc)
    rw [abs_of_pos hp] at h
    exact absurd hz (not_lt.2 h)

/-! ## The parts of normalized operands -/

section

variable {x y : DD}

/-- The value of a number is at most twice the power of two that opens the binade of its
high part. -/
private theorem abs_value_le (hx : x.Normalized binary64) (h0 : Ne x.hi 0) :
    |x.value| <= 2 * (2 : Real) ^ Int.log 2 |x.hi| := by
  have hp : (0 : Real) < (2 : Real) ^ Int.log 2 |x.hi| := two_zpow_pos _
  have := abs_add_le x.hi x.lo
  rw [DD.value]
  linarith [input_binade_upper hx.1 h0, low_binade_bound hx h0, mul_pos unitRoundoff_pos hp]

/-- The scales of the operands of the error domain: a product of at least `2 ^ -916` keeps
the scale from `2 ^ -918` on, and a finite product of the high parts keeps it at most
`2 ^ 1023`, which opens the top binade. -/
private theorem scale_range (hx : x.Normalized binary64) (hy : y.Normalized binary64)
    (hx0 : Ne x.hi 0) (hy0 : Ne y.hi 0) (ht : |x.hi * y.hi| < binary64.threshold)
    (hf : (2 : Real) ^ (-916 : Int) <= |x.value * y.value|) :
    -918 <= Int.log 2 |x.hi| + Int.log 2 |y.hi| /\
      Int.log 2 |x.hi| + Int.log 2 |y.hi| <= 1023 := by
  constructor
  . have h := mul_le_mul (abs_value_le hx hx0) (abs_value_le hy hy0) (abs_nonneg _)
      (mul_nonneg (by norm_num) (two_zpow_pos _).le)
    rw [<- abs_mul] at h
    have e : 2 * (2 : Real) ^ Int.log 2 |x.hi| * (2 * (2 : Real) ^ Int.log 2 |y.hi|) =
        (2 : Real) ^ (Int.log 2 |x.hi| + Int.log 2 |y.hi| + 2) := by
      rw [two_zpow_add _ 2, two_zpow_add]
      norm_num
      ring
    have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : Real) < 2)).1 (hf.trans (h.trans_eq e))
    omega
  . have h := mul_le_mul (two_zpow_log_le hx0) (two_zpow_log_le hy0)
      (two_zpow_pos _).le (abs_nonneg _)
    rw [<- two_zpow_add, <- abs_mul] at h
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : Real) < 2)).1
      (h.trans_lt (ht.trans (threshold_lt binary64)))
    have e : binary64.emax + 1 = 1024 := rfl
    omega

/-- The terms of the product of two normalized operands meet the assumptions of the
budgets. -/
private theorem terms_of_normalized (hx : x.Normalized binary64) (hy : y.Normalized binary64)
    (hx0 : Ne x.hi 0) (hy0 : Ne y.hi 0) (ht : |x.hi * y.hi| < binary64.threshold)
    (h1 : -918 <= Int.log 2 |x.hi| + Int.log 2 |y.hi|) :
    Terms unitRoundoff ((2 : Real) ^ Int.log 2 |x.hi| * (2 : Real) ^ Int.log 2 |y.hi|)
      (x.hi * y.hi) (x.hi * y.lo) (x.lo * y.hi) (x.lo * y.lo)
      (x.hi * y.hi - binary64.nearest (x.hi * y.hi)) := by
  have hu := unitRoundoff_pos
  have hs := unitRoundoff_small
  have hlt := mul_lt_mul'' (abs_lt_two_zpow_log_succ x.hi) (abs_lt_two_zpow_log_succ y.hi)
    (abs_nonneg _) (abs_nonneg _)
  rw [<- abs_mul, <- two_zpow_add] at hlt
  refine terms_of_parts hu.le (by linarith) (two_zpow_pos _).le (two_zpow_pos _).le
    (two_zpow_log_le hx0) (input_binade_upper hx.1 hx0)
    (low_binade_bound hx hx0) (two_zpow_log_le hy0) (input_binade_upper hy.1 hy0)
    (low_binade_bound hy hy0) ?_ (fun h => ?_) <;> rw [<- two_zpow_add, abs_sub_comm]
  all_goals generalize Int.log 2 |x.hi| = m at *
  all_goals generalize Int.log 2 |y.hi| = n at *
  . rw [unit_scale_one (k := m + n) (e := m + n - 51 - 1) 1 (pow_one 2).symm
      (by push_cast; ring)]
    refine rounding_error_quantum binary64 (show (-1074 : Int) <= m + n - 51 by omega) ?_ ht
    rwa [show m + n - 51 + (binary64.p : Int) = m + 1 + (n + 1) by
      change m + n - 51 + 53 = _; ring]
  . rw [<- one_mul unitRoundoff,
      unit_scale_one (k := m + n) (e := m + n - 52 - 1) 0 (pow_zero 2).symm (by push_cast; ring)]
    refine rounding_error_quantum binary64 (show (-1074 : Int) <= m + n - 52 by omega) ?_ ht
    rw [<- two_zpow_add] at h
    rwa [show m + n - 52 + (binary64.p : Int) = m + n + 1 by
      change m + n - 52 + 53 = _; ring, two_zpow_succ]

/-- Where the product `h` of the high parts is representable, which is so when one of them
is a power of two, its rounding has no error and the last addition is exact. -/
private theorem last_exact_of_mem {h c : Real} (hh : binary64.repr h) (hc : binary64.repr c) :
    binary64.nearest (h - binary64.nearest h + c) = h - binary64.nearest h + c := by
  rw [nearest_self binary64 hh, sub_self, zero_add, nearest_self binary64 hc]

/-- Either the last addition is exact, or the product has the margin over the scale that
covers the error of the product of the low parts. -/
private theorem exact_or_margin (hx : x.Normalized binary64) (hy : y.Normalized binary64)
    (hx0 : Ne x.hi 0) (hy0 : Ne y.hi 0) (h1 : -918 <= Int.log 2 |x.hi| + Int.log 2 |y.hi|)
    (h2 : Int.log 2 |x.hi| + Int.log 2 |y.hi| <= 1023) {c : Real} (hc : binary64.repr c) :
    binary64.nearest (x.hi * y.hi - binary64.nearest (x.hi * y.hi) + c) =
        x.hi * y.hi - binary64.nearest (x.hi * y.hi) + c \/
      (1 + unitRoundoff) ^ 2 * ((2 : Real) ^ Int.log 2 |x.hi| * (2 : Real) ^ Int.log 2 |y.hi|) <=
        |(x.hi + x.lo) * (y.hi + y.lo)| := by
  by_cases hxp : |x.hi| = (2 : Real) ^ Int.log 2 |x.hi|
  . exact .inl (last_exact_of_mem (product_mem_of_power hy.1 hxp (two_zpow_log_le hy0)
      (abs_lt_two_zpow_log_succ _) (by omega) h2) hc)
  by_cases hyp : |y.hi| = (2 : Real) ^ Int.log 2 |y.hi|
  . refine .inl (last_exact_of_mem ?_ hc)
    rw [mul_comm]
    exact product_mem_of_power hx.1 hyp (two_zpow_log_le hx0) (abs_lt_two_zpow_log_succ _)
      (by omega) (by omega)
  . exact .inr (margin_of_parts unitRoundoff_pos.le (two_zpow_pos _).le
      (input_binade_gap hx.1 hx0 hxp) (low_binade_bound hx hx0)
      (input_binade_gap hy.1 hy0 hyp) (low_binade_bound hy hy0))

/-! ## The error of the real steps -/

/-- The relative error of the steps of a product on the domain from `2 ^ -916` on. -/
private theorem steps_bound (hx : x.Normalized binary64) (hy : y.Normalized binary64)
    (ht : |x.hi * y.hi| < binary64.threshold)
    (hf : (2 : Real) ^ (-916 : Int) <= |x.value * y.value|) {t0 t1 c v : Real}
    (h0 : t0 = binary64.nearest (x.lo * y.lo)) (h1 : t1 = binary64.nearest (x.hi * y.lo + t0))
    (h2 : c = binary64.nearest (x.lo * y.hi + t1))
    (hv : v = binary64.nearest (x.hi * y.hi) + binary64.nearest
      (binary64.nearest (x.hi * y.hi - binary64.nearest (x.hi * y.hi)) + c)) :
    RelErrorBound v (x.value * y.value) ddMulError := by
  have hne : Ne (x.value * y.value) 0 :=
    abs_pos.1 ((two_zpow_pos _).trans_le hf)
  have hx0 : Ne x.hi 0 := fun h => left_ne_zero_of_mul hne
    (by rw [DD.value, h, lo_eq_zero_of_hi hx h, add_zero])
  have hy0 : Ne y.hi 0 := fun h => right_ne_zero_of_mul hne
    (by rw [DD.value, h, lo_eq_zero_of_hi hy h, add_zero])
  obtain ⟨r1, r2⟩ := scale_range hx hy hx0 hy0 ht hf
  have hT := terms_of_normalized hx hy hx0 hy0 ht r1
  have hR := nearest_roundsAt r1 r2
  have hcm : binary64.repr c := by
    rw [h2]
    exact nearest_mem binary64 _
  have hm := exact_or_margin hx hy hx0 hy0 r1 r2 hcm
  have hxm := two_zpow_log_le hx0
  have hym := two_zpow_log_le hy0
  have hS : (0 : Real) < (2 : Real) ^ (Int.log 2 |x.hi| + Int.log 2 |y.hi|) :=
    two_zpow_pos _
  rw [<- two_zpow_add] at hT hm
  generalize Int.log 2 |x.hi| = m at *
  generalize Int.log 2 |y.hi| = n at *
  have e2 := unit_scale_one (k := m + n) (e := m + n - 52) 1 (pow_one (2 : Real)).symm
    (by push_cast; ring)
  have e4 := unit_scale_one (k := m + n) (e := m + n - 51) 2 four_eq (by push_cast; ring)
  have hd := residual_mem hx.1 hy.1 hxm hym (by omega) r2 (by rw [<- e2]; exact hT.residual)
  have he : (x.hi + x.lo) * (y.hi + y.lo) =
      x.hi * y.hi + x.hi * y.lo + x.lo * y.hi + x.lo * y.lo := by ring
  rw [he] at hm
  have hb := corrections_bound unitRoundoff_pos
    (by linarith [unitRoundoff_pos, unitRoundoff_small]) hS hR hT h0 h1 h2
    (fun hl hs => nearest_self binary64 (residual_add_mem hx.1 hy.1 hcm hxm hym (by omega) r2
      (by rw [<- e2]; exact hl) (by rw [<- e4]; exact hs))) hm
  rw [RelErrorBound, ddMulError, DD.value, DD.value, he, hv, nearest_self binary64 hd]
  refine (le_of_eq (congrArg abs ?_)).trans hb
  ring

end

/-! ## The steps of a product -/

/-- The real value of every step of a product that has a result. -/
private theorem trace {P : Primitives} (hP : P.Refines) {a b r : DoubleDoubleBits} {x y : DD}
    (ha : a.Reads x) (hb : b.Reads y) (h : P.ddMul a b = some r) :
    |x.hi * y.hi| < binary64.threshold /\ exists (z : DD) (t0 t1 c : Real), r.Standard z /\
      t0 = binary64.nearest (x.lo * y.lo) /\ t1 = binary64.nearest (x.hi * y.lo + t0) /\
      c = binary64.nearest (x.lo * y.hi + t1) /\
      z.value = binary64.nearest (x.hi * y.hi) + binary64.nearest
        (binary64.nearest (x.hi * y.hi - binary64.nearest (x.hi * y.hi)) + c) := by
  simp only [Primitives.ddMul, Primitives.twoProduct, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at h
  obtain ⟨ch, hch, c1, hc1, v0, hv0, v1, hv1, c2, hc2, c3, hc3, hr⟩ := h
  have hh := mul_rounds hP ha.1 hb.1
  obtain ⟨rh, ht⟩ := hh.1 ch hch
  have r1 := ((fma_rounds hP ha.1 hb.1 (neg_reading (hh.2 ht).2 rfl)).1 c1 hc1).1
  have s0 := ((mul_rounds hP ha.2 hb.2).1 v0 hv0).1
  have s1 := ((fma_rounds hP ha.1 hb.2 s0).1 v1 hv1).1
  have r2 := ((fma_rounds hP ha.2 hb.1 s1).1 c2 hc2).1
  have r3 := ((add_rounds hP r1 r2).1 c3 hc3).1
  obtain ⟨z, hz, hv⟩ := ddNormalize_standard hP rh r3 hr
  exact ⟨ht, z, _, _, _, hz, rfl, rfl, rfl, by rw [hv, sub_eq_add_neg]⟩

/-- A product with a zero exact value has the value zero. -/
private theorem zero_value {x y : DD} (hx : x.Normalized binary64) (hy : y.Normalized binary64)
    (h : x.value * y.value = 0) {t0 t1 c v : Real}
    (h0 : t0 = binary64.nearest (x.lo * y.lo)) (h1 : t1 = binary64.nearest (x.hi * y.lo + t0))
    (h2 : c = binary64.nearest (x.lo * y.hi + t1))
    (hv : v = binary64.nearest (x.hi * y.hi) + binary64.nearest
      (binary64.nearest (x.hi * y.hi - binary64.nearest (x.hi * y.hi)) + c)) : v = 0 := by
  have hn := nearest_self binary64 (zero_mem binary64)
  rcases mul_eq_zero.1 h with h | h
  . obtain ⟨e1, e0⟩ := parts_zero_of_value_zero hx h
    simp only [h0, h1, h2, hv, e1, e0, zero_mul, add_zero, sub_zero, hn]
  . obtain ⟨e1, e0⟩ := parts_zero_of_value_zero hy h
    simp only [h0, h1, h2, hv, e1, e0, mul_zero, add_zero, sub_zero, hn]

/-- The multiplication of the specification meets its obligation with the constant
`4 u^2`. -/
public theorem ddMul_bound {P : Primitives} (h : P.Refines) : DDMulBound P.ddMul ddMulError := by
  intro a b x y ha hb
  refine ⟨fun r hr => ?_, ddMul_isSome h ha hb⟩
  obtain ⟨ht, z, t0, t1, c, hz, h0, h1, h2, hv⟩ := trace h ha.1 hb.1 hr
  refine ⟨z, hz, fun hd => hd.elim (fun hn => ?_)
    (fun hf => steps_bound ha.2.1 hb.2.1 ht hf h0 h1 h2 hv)⟩
  rw [RelErrorBound, zero_value ha.2.1 hb.2.1 hn h0 h1 h2 hv, hn, sub_self, abs_zero, mul_zero]

end Kalyx.Proofs.Binary64DoubleDoubleMath.MulBound
