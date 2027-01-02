module

public import Kalyx.Spec.Binary64.DoubleDouble
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.Operations
import Kalyx.Proofs.Binary64.DoubleDouble
import Kalyx.Proofs.Binary64.DoubleDoubleParts
import Kalyx.Proofs.Binary64DoubleDoubleMath.Rounding
import Mathlib.Util.CountHeartbeats

/-!
# Double-double error bounds: normalized operands

Helper module of the proofs that the double-double algorithms meet their error
bounds; it registers nothing and imports no generated code. It bounds the parts of a
normalized pair by the binade of the high part and by the value, and carries the bounds
to the product of two pairs. The first section holds the facts on the unit roundoff from
which the estimates start; no later proof unfolds it.
-/

namespace Kalyx.Proofs.Binary64DoubleDoubleMath.Operands

open Kalyx.Spec.Binary64
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.Operations
open Kalyx.Proofs.Binary64.DoubleDouble
open Kalyx.Proofs.Binary64.DoubleDoubleParts
open Kalyx.Proofs.Binary64DoubleDoubleMath.Rounding

/-! ## The unit roundoff -/

/-- The unit roundoff is positive. -/
public theorem unitRoundoff_pos : 0 < unitRoundoff := two_zpow_pos _

/-- The only numeric bound on the unit roundoff that the estimates need. -/
public theorem unitRoundoff_small : 1048576 * unitRoundoff <= 1 := by
  norm_num [unitRoundoff]

/-- A power of the unit roundoff shifts a power of two. -/
public theorem unitRoundoff_pow_mul (n : Nat) (k : Int) :
    unitRoundoff ^ n * (2 : Real) ^ k = (2 : Real) ^ (k - 53 * n) := by
  unfold unitRoundoff
  rw [<- zpow_natCast, <- zpow_mul, <- two_zpow_add]
  congr 1
  ring

/-- The unit in the last place of a normal binade. -/
public theorem binade_quantum (k : Int) :
    (2 : Real) ^ (k - 52) = 2 * unitRoundoff * (2 : Real) ^ k := by
  have h := unitRoundoff_pow_mul 1 k
  have hs := two_zpow_succ (k - 53)
  rw [pow_one, Nat.cast_one, mul_one] at h
  rw [show k - 53 + 1 = k - 52 by ring] at hs
  rw [hs, <- h]
  ring

/-- A scale in units of its roundoff. -/
public theorem roundoff_scale (B : Real) : 9007199254740992 * (unitRoundoff * B) = B := by
  rw [<- mul_assoc, show 9007199254740992 * unitRoundoff = 1 by norm_num [unitRoundoff], one_mul]

/-! ## A representable value in its binade -/

/-- A representable value is a multiple of the unit in the last place of its binade. -/
private theorem binade_multiple {x : Real} (hx : binary64.repr x) (h0 : Ne x 0) :
    exists n : Int, |x| = (n : Real) * (2 * unitRoundoff * (2 : Real) ^ Int.log 2 |x|) := by
  obtain ⟨n, hn⟩ := repr_multiple binary64 hx (two_zpow_log_le h0)
  refine ⟨|n|, ?_⟩
  rw [<- binade_quantum]
  conv_lhs => rw [hn]
  rw [abs_mul, abs_of_pos (two_zpow_pos _), Int.cast_abs]
  rfl

/-- A representable value stays at least one unit in the last place below the next power of
two. -/
public theorem input_binade_upper {x : Real} (hx : binary64.repr x) (h0 : Ne x 0) :
    |x| <= (2 - 2 * unitRoundoff) * (2 : Real) ^ Int.log 2 |x| := by
  obtain ⟨n, hn⟩ := binade_multiple hx h0
  have hlt := abs_lt_two_zpow_log_succ x
  have hB := two_zpow_pos (Int.log 2 |x|)
  rw [two_zpow_succ] at hlt
  generalize (2 : Real) ^ Int.log 2 |x| = B at hn hlt hB ⊢
  have hq : 0 < 2 * unitRoundoff * B := mul_pos (by linarith [unitRoundoff_pos]) hB
  have hi := roundoff_scale B
  have h1 : (n : Real) < 9007199254740992 := by
    refine lt_of_mul_lt_mul_right ?_ hq.le
    rw [<- hn]
    linarith
  have h2 : n < 9007199254740992 := by exact_mod_cast h1
  have h3 : (n : Real) <= 9007199254740991 := by exact_mod_cast (by omega : n <= 9007199254740991)
  calc |x| = (n : Real) * (2 * unitRoundoff * B) := hn
    _ <= 9007199254740991 * (2 * unitRoundoff * B) := mul_le_mul_of_nonneg_right h3 hq.le
    _ = (2 - 2 * unitRoundoff) * B := by linarith

/-- A representable value that does not open its binade lies at least one unit in the last
place above the power of two that does. -/
public theorem input_binade_gap {x : Real} (hx : binary64.repr x) (h0 : Ne x 0)
    (hne : Ne |x| ((2 : Real) ^ Int.log 2 |x|)) :
    (1 + 2 * unitRoundoff) * (2 : Real) ^ Int.log 2 |x| <= |x| := by
  obtain ⟨n, hn⟩ := binade_multiple hx h0
  have hlt := lt_of_le_of_ne (two_zpow_log_le h0) hne.symm
  have hB := two_zpow_pos (Int.log 2 |x|)
  generalize (2 : Real) ^ Int.log 2 |x| = B at hn hlt hB ⊢
  have hq : 0 < 2 * unitRoundoff * B := mul_pos (by linarith [unitRoundoff_pos]) hB
  have hi := roundoff_scale B
  have h1 : (4503599627370496 : Real) < n := by
    refine lt_of_mul_lt_mul_right ?_ hq.le
    rw [<- hn]
    linarith
  have h2 : 4503599627370496 < n := by exact_mod_cast h1
  have h3 : (4503599627370497 : Real) <= n := by exact_mod_cast (by omega : 4503599627370497 <= n)
  calc (1 + 2 * unitRoundoff) * B = 4503599627370497 * (2 * unitRoundoff * B) := by linarith
    _ <= (n : Real) * (2 * unitRoundoff * B) := mul_le_mul_of_nonneg_right h3 hq.le
    _ = |x| := hn.symm

/-! ## The parts of a normalized pair -/

/-- The low part is at most half a unit in the last place of the binade of the high part;
a subnormal high part leaves no room for a low part. -/
public theorem low_binade_bound {d : DD} (hd : d.Normalized binary64) (h0 : Ne d.hi 0) :
    |d.lo| <= unitRoundoff * (2 : Real) ^ Int.log 2 |d.hi| := by
  have hl := (doubleDoubleNormalization.2.2.1 binary64 d hd).1
  by_cases hk : binary64.emin <= Int.log 2 |d.hi|
  . rw [Format.ulp, quantumExp_of_ne_zero binary64 h0, max_eq_left hk] at hl
    change |d.lo| <= (2 : Real) ^ (Int.log 2 |d.hi| - 52) / 2 at hl
    rw [binade_quantum] at hl
    linarith
  . have hs : |d.hi| < (2 : Real) ^ binary64.emin :=
      (abs_lt_two_zpow_log_succ d.hi).trans_le (two_zpow_le_two_zpow (by omega))
    have h1 : d.lo = 0 := by
      by_contra hn
      have h2 := two_zpow_qmin_le_abs binary64 hd.2.1 hn
      rw [ulp_subnormal binary64 hs] at hl
      linarith [two_zpow_pos binary64.qmin]
    rw [h1, abs_zero]
    exact mul_nonneg unitRoundoff_pos.le (two_zpow_pos _).le

/-- The low part is at most the unit roundoff times the high part. -/
public theorem low_relative {d : DD} (hd : d.Normalized binary64) :
    |d.lo| <= unitRoundoff * |d.hi| := by
  by_cases h0 : d.hi = 0
  . rw [lo_eq_zero_of_hi hd h0, h0, abs_zero, mul_zero]
  . exact (low_binade_bound hd h0).trans
      (mul_le_mul_of_nonneg_left (two_zpow_log_le h0) unitRoundoff_pos.le)

/-- The high part is at most the value over `1 - u`, in magnitude. -/
public theorem high_le {d : DD} (hd : d.Normalized binary64) :
    (1 - unitRoundoff) * |d.hi| <= |d.value| := by
  have h := abs_sub_abs_le_abs_sub d.hi (-d.lo)
  rw [abs_neg, sub_neg_eq_add] at h
  rw [DD.value]
  linarith [low_relative hd]

/-- A normalized pair of the value zero has two zero parts. -/
public theorem parts_zero_of_value_zero {d : DD} (hd : d.Normalized binary64)
    (h0 : d.value = 0) : d.hi = 0 /\ d.lo = 0 := by
  have h : d.hi = 0 := by rw [<- hd.2.2.2, h0, nearest_self binary64 (zero_mem binary64)]
  exact ⟨h, lo_eq_zero_of_hi hd h⟩

/-! ## The product of two pairs -/

/-- The product of the high parts is at most the product of the values over `(1 - u) ^ 2`,
in magnitude. -/
public theorem high_product_le {a b : DD} (ha : a.Normalized binary64)
    (hb : b.Normalized binary64) :
    (1 - unitRoundoff) ^ 2 * |a.hi * b.hi| <= |a.value * b.value| := by
  have h0 : 0 <= 1 - unitRoundoff := by linarith [unitRoundoff_small, unitRoundoff_pos]
  have h := mul_le_mul (high_le ha) (high_le hb) (mul_nonneg h0 (abs_nonneg _)) (abs_nonneg _)
  rw [abs_mul, abs_mul]
  linarith

end Kalyx.Proofs.Binary64DoubleDoubleMath.Operands
