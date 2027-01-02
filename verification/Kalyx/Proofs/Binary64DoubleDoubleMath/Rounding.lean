module

public import Kalyx.Spec.Binary64.DoubleDouble
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.Operations
import Kalyx.Proofs.Binary64.DirectedRounding
import Kalyx.Proofs.Binary64.PatternReadings
import Kalyx.Proofs.Binary64.HalfUlpBounds
import Kalyx.Proofs.Binary64.DoubleDoubleParts
import Mathlib.Util.CountHeartbeats

/-!
# Double-double error bounds: one rounding

Helper module of the proofs that the double-double algorithms meet their error
bounds; it registers nothing and imports no generated code. It bounds the error of a
rounding to nearest by the binade of its argument, in the subnormal range too, and
keeps a rounding within representable bounds. `Rounds` is what one rounded operation
of the algorithms delivers on patterns.
-/

namespace Kalyx.Proofs.Binary64DoubleDoubleMath.Rounding

open Kalyx.Spec.Binary64
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.Operations
open Kalyx.Proofs.Binary64.DirectedRounding
open Kalyx.Proofs.Binary64.PatternReadings
open Kalyx.Proofs.Binary64.HalfUlpBounds
open Kalyx.Proofs.Binary64.DoubleDoubleParts

/-! ## The error of a rounding by binades -/

/-- Below the normal range the unit in the last place is the least positive value. -/
public theorem ulp_subnormal (F : Format) {x : Real} (hx : |x| < (2 : Real) ^ F.emin) :
    F.ulp x = (2 : Real) ^ F.qmin := by
  by_cases h0 : x = 0
  . rw [h0, ulp_zero]
  . have hl := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) (abs_pos.2 h0)).1
      (by exact_mod_cast hx)
    rw [Format.ulp, quantumExp_of_ne_zero F h0, max_eq_right hl.le, Format.qmin]

/-- The unit in the last place of a real below `2 ^ (q + p)` is at most `2 ^ q`. -/
public theorem ulp_le_quantum (F : Format) {x : Real} {q : Int} (hq : F.qmin <= q)
    (hx : |x| < (2 : Real) ^ (q + F.p)) : F.ulp x <= (2 : Real) ^ q := by
  by_cases h0 : x = 0
  . rw [h0, ulp_zero]
    exact two_zpow_le_two_zpow hq
  . have hl := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) (abs_pos.2 h0)).1
      (by exact_mod_cast hx)
    rw [Format.ulp, quantumExp_of_ne_zero F h0]
    unfold Format.qmin at hq
    exact two_zpow_le_two_zpow (by omega)

/-- The rounding of a real below `2 ^ (q + p)` moves it by at most `2 ^ (q - 1)`. -/
public theorem rounding_error_quantum (F : Format) {x : Real} {q : Int} (hq : F.qmin <= q)
    (hx : |x| < (2 : Real) ^ (q + F.p)) (ht : |x| < F.threshold) :
    |F.nearest x - x| <= (2 : Real) ^ (q - 1) := by
  have he := half_ulp F ht
  have hu := ulp_le_quantum F hq hx
  have hs := two_zpow_succ (q - 1)
  rw [sub_add_cancel] at hs
  rw [abs_sub_comm]
  linarith

/-! ## Representable bounds -/

/-- A representable bound of a magnitude bounds the rounding. -/
public theorem nearest_abs_le_anchor (F : Format) {x A : Real} (hA : F.repr A) (hx : |x| <= A) :
    |F.nearest x| <= A :=
  abs_le.2 ⟨le_nearest F (neg_mem F hA) (abs_le.1 hx).1, nearest_le F hA (abs_le.1 hx).2⟩

/-! ## One rounded operation on patterns -/

/-- The pattern `w` is the datum to which `z` rounds, as the check `finite` sees it: what
passes the check reads as the rounding of `z`, a real below the overflow threshold, and
below the threshold the pattern passes. -/
@[expose] public def Rounds (w : BitVec 64) (z : Real) : Prop :=
  (forall c : BitVec 64, finiteBits w = some c ->
    (ofBits c).toReal = some (binary64.nearest z) /\ |z| < binary64.threshold) /\
  (|z| < binary64.threshold ->
    finiteBits w = some w /\ (ofBits w).toReal = some (binary64.nearest z))

/-- A finite delivered datum is the rounding of a real below the overflow threshold. -/
private theorem deliver_finite (F : Format) {n : Bool} {z v : Real}
    (h : (F.deliver .nearestEven (.num n z)).toReal = some v) :
    v = F.nearest z /\ |z| < F.threshold := by
  by_cases h0 : z = 0
  . rw [h0] at h ⊢
    rw [nearest_self F (zero_mem F), abs_zero]
    exact ⟨Option.some.inj (h.symm.trans (deliver_num_toReal F .nearestEven (zero_mem F) n)),
      (maxFinite_pos F).trans (maxFinite_lt_threshold F)⟩
  . simp only [Format.deliver, ite_eq_right h0] at h
    exact ⟨round_nearest_toReal F h, abs_lt_threshold F h⟩

private theorem rounds_of_deliver {w : BitVec 64} {n : Bool} {z : Real}
    (h : ofBits w = binary64.deliver .nearestEven (.num n z)) : Rounds w z := by
  constructor
  . intro c hc
    obtain ⟨hf, rfl⟩ := finiteBits_eq_some.1 hc
    obtain ⟨v, hv⟩ := reading_of_finite hf
    have hd := deliver_finite binary64 (by rw [<- h]; exact hv)
    exact ⟨by rw [hv, hd.1], hd.2⟩
  . intro ht
    have hr := deliver_nearest_finite binary64 n ht
    rw [<- h] at hr
    exact ⟨finiteBits_eq_some.2 ⟨finite_of_reading hr, rfl⟩, hr⟩

private theorem add_eq_deliver (F : Format) (mode : Mode) {a b : Fp F} {x y : Real}
    (ha : a.toReal = some x) (hb : b.toReal = some y) :
    F.add mode a b = F.deliver mode (.num
      (open Classical in if x + y = 0 then Exact.zeroSign mode a.negative b.negative
        else decide (x + y < 0)) (x + y)) := by
  rw [Format.add, exact_of_toReal ha, exact_of_toReal hb]
  rfl

/-- The rounded sum of two finite patterns. -/
public theorem add_rounds {P : Primitives} (hP : P.Refines) {a b : BitVec 64} {x y : Real}
    (ha : (ofBits a).toReal = some x) (hb : (ofBits b).toReal = some y) :
    Rounds (P.add a b) (x + y) :=
  rounds_of_deliver ((hP.1 a b).trans (add_eq_deliver binary64 _ ha hb))

/-- The rounded product of two finite patterns. -/
public theorem mul_rounds {P : Primitives} (hP : P.Refines) {a b : BitVec 64} {x y : Real}
    (ha : (ofBits a).toReal = some x) (hb : (ofBits b).toReal = some y) :
    Rounds (P.mul a b) (x * y) :=
  rounds_of_deliver ((hP.2.2.1 a b).trans (mul_eq_deliver binary64 _ ha hb))

/-- The fused multiply-add of three finite patterns. -/
public theorem fma_rounds {P : Primitives} (hP : P.Refines) {a b c : BitVec 64} {x y z : Real}
    (ha : (ofBits a).toReal = some x) (hb : (ofBits b).toReal = some y)
    (hc : (ofBits c).toReal = some z) : Rounds (P.fma a b c) (x * y + z) :=
  rounds_of_deliver ((hP.2.2.2.2.2 a b c).trans (fma_eq_deliver binary64 _ ha hb hc))

end Kalyx.Proofs.Binary64DoubleDoubleMath.Rounding
