module

public import Kalyx.Spec.Binary64.DoubleDouble
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.Operations
import Kalyx.Proofs.Binary64.DirectedRounding
import Kalyx.Proofs.Binary64.PatternReadings
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalars: normal form and stored double-double numbers

Helper module of the proofs about double-double numbers; it registers nothing.
It holds the normal form `DD.Normalized` in terms of `Format.round`, and the
invariant `DoubleDoubleBits.Standard` of stored numbers with the normalization
step that establishes it.
-/

namespace Kalyx.Proofs.Binary64.DoubleDoubleParts

open Kalyx.Spec.Binary64
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.Operations
open Kalyx.Proofs.Binary64.DirectedRounding
open Kalyx.Proofs.Binary64.PatternReadings

/-! ## Powers of two -/

public theorem two_zpow_pos (k : Int) : (0 : Real) < (2 : Real) ^ k := zpow_pos (by norm_num) k

public theorem two_zpow_succ (k : Int) : (2 : Real) ^ (k + 1) = 2 * (2 : Real) ^ k := by
  rw [two_zpow_add, zpow_one, mul_comm]

/-! ## The normal form -/

/-- A pair is normalized exactly when its parts are representable and its high
part is the datum value to which its sum rounds to nearest. -/
public theorem normalized_iff_round (F : Format) (d : DD) :
    d.Normalized F <->
      F.repr d.hi /\ F.repr d.lo /\ (F.round .nearestEven d.value).toReal = some d.hi := by
  constructor
  . rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, ?_⟩
    rw [round_nearest_finite F h3, h4]
  . rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, abs_lt_threshold F h3, (round_nearest_toReal F h3).symm⟩

/-- A representable value with a zero low part is normalized. -/
public theorem normalized_of_mem (F : Format) {x : Real} (hx : F.repr x) :
    (DD.mk x 0).Normalized F := by
  refine ⟨hx, zero_mem F, ?_, ?_⟩ <;> simp only [DD.value, add_zero]
  . exact (abs_le.2 ⟨neg_maxFinite_le F hx, le_maxFinite F hx⟩).trans_lt
      (maxFinite_lt_threshold F)
  . exact nearest_self F hx

/-- Negation negates the value. -/
public theorem neg_value (d : DD) : d.neg.value = -d.value := by
  simp only [DD.value, DD.neg]
  ring

/-- Negation keeps the normal form. -/
public theorem normalized_neg {F : Format} {d : DD} (h : d.Normalized F) :
    d.neg.Normalized F := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨neg_mem F h1, neg_mem F h2, ?_, ?_⟩
  . rwa [neg_value, abs_neg]
  . rw [neg_value, nearest_neg, h4]
    rfl

/-- A normalized pair with a zero high part is zero: its value is then its
representable low part, which rounds to itself. -/
public theorem lo_eq_zero_of_hi {F : Format} {d : DD} (h : d.Normalized F) (h0 : d.hi = 0) :
    d.lo = 0 := by
  obtain ⟨-, hlo, -, hn⟩ := h
  rwa [DD.value, h0, zero_add, nearest_self F hlo] at hn

/-- A power of two in units of its last place. -/
public theorem two_zpow_binade (k : Int) :
    (2 : Real) ^ k = 2 ^ 52 * (2 : Real) ^ (k - 52) := by
  rw [show (2 : Real) ^ k = (2 : Real) ^ (52 + (k - 52)) by congr 1; ring, two_zpow_add]
  norm_num

/-- The multiples of a unit in the last place by a significand of 53 bits are
representable. -/
public theorem grid_mem {k m : Int} (hk : -1022 <= k) (hk' : k <= 1023)
    (hm : |m| <= 2 ^ 53 - 1) : binary64.repr ((m : Real) * (2 : Real) ^ (k - 52)) :=
  (mem_repr_iff binary64).2 ⟨m, k - 52, hm,
    show (-1022 : Int) - (((53 : Nat) : Int) - 1) <= k - 52 by omega,
    show k - 52 <= (1023 : Int) - (((53 : Nat) : Int) - 1) by omega, rfl⟩

/-- A power of two in the normal range with a positive low part below half an
ulp is normalized: the next representable value is one ulp away. -/
public theorem normalized_pow_add {k : Int} {y : Real} (hk : -1022 <= k) (hk' : k <= 1023)
    (hy : binary64.repr y) (h0 : 0 < y) (h : 2 * y < (2 : Real) ^ (k - 52)) :
    (DD.mk ((2 : Real) ^ k) y).Normalized binary64 := by
  have hq : k - ((binary64.p : Int) - 1) = k - 52 := rfl
  have e : ((2 ^ 52 : Int) : Real) * (2 : Real) ^ (k - 52) = (2 : Real) ^ k := by
    rw [two_zpow_binade k]
    norm_num
  have hd := grid_mem (m := 2 ^ 52) hk hk' (by norm_num)
  have hu := grid_mem (m := 2 ^ 52 + 1) hk hk' (by norm_num)
  rw [Int.cast_add, Int.cast_one] at hu
  have hb := nearest_of_between binary64 (x := (2 : Real) ^ k + y) (k := k) (N := 2 ^ 52)
    (by rw [hq, e]) (by rwa [hq]) (by rwa [hq]) (by rw [hq, e]; linarith)
    (by rw [hq, add_mul, e, one_mul]; linarith)
  rw [hq, add_mul, e, one_mul] at hb
  rw [add_mul, e, one_mul] at hu
  have hpos := two_zpow_pos k
  refine ⟨by rwa [e] at hd, hy, ?_, ?_⟩ <;> simp only [DD.value]
  . rw [abs_of_pos (add_pos hpos h0)]
    linarith [le_maxFinite binary64 hu, maxFinite_lt_threshold binary64]
  . rw [hb.2.2, Format.choose, ite_eq_left (by linarith)]

/-! ## Stored numbers -/

/-- A finite datum with the low part `+0` is a stored number. -/
public theorem standard_single {w : BitVec 64} {x : Real} (h : (ofBits w).toReal = some x) :
    (DoubleDoubleBits.mk w 0x0000000000000000#64).Standard (DD.mk x 0) :=
  ⟨⟨h, zero_reading⟩, normalized_of_mem binary64 (toReal_mem h), fun _ => rfl⟩

/-- The high reading of a stored number is determined by its pattern. -/
public theorem hi_eq_of_standard {d : DoubleDoubleBits} {z : DD} {x : Real} (h : d.Standard z)
    (hx : (ofBits d.hi).toReal = some x) : z.hi = x :=
  Option.some.inj (h.1.1.symm.trans hx)

/-- The low reading of a stored number is determined by its pattern. -/
public theorem lo_eq_of_standard {d : DoubleDoubleBits} {z : DD} {x : Real} (h : d.Standard z)
    (hx : (ofBits d.lo).toReal = some x) : z.lo = x :=
  Option.some.inj (h.1.2.symm.trans hx)

/-- A normalized pair with a nonzero low part is stored by any patterns of its
parts. -/
public theorem standard_of_normalized {h l : BitVec 64} {z : DD} (hn : z.Normalized binary64)
    (hh : (ofBits h).toReal = some z.hi) (hl : (ofBits l).toReal = some z.lo) (h0 : Ne z.lo 0) :
    (DoubleDoubleBits.mk h l).Standard z :=
  ⟨⟨hh, hl⟩, hn, fun hc => absurd hc h0⟩

/-- The stored low part has the reading of the low part, and a zero is `+0`. -/
public theorem canonicalLow_reading {w : BitVec 64} {x : Real} (h : (ofBits w).toReal = some x) :
    (ofBits (canonicalLow w)).toReal = some x /\ (x = 0 -> canonicalLow w = zeroBits false) := by
  unfold canonicalLow
  by_cases h0 : x = 0
  . rw [ite_eq_left ((isZeroBits_of_reading h).2 h0), h0]
    exact ⟨zero_reading, fun _ => rfl⟩
  . rw [ite_eq_right fun hc => h0 ((isZeroBits_of_reading h).1 hc)]
    exact ⟨h, fun hc => absurd hc h0⟩

/-! ## The normalization step -/

/-- The normalization of two parts has a result exactly when both results of
`TwoSum` are finite, and then stores them. -/
public theorem ddNormalize_eq_some {P : Primitives} {h l : BitVec 64} {d : DoubleDoubleBits} :
    P.ddNormalize h l = some d <->
      isFiniteBits (P.twoSum h l).1 = true /\ isFiniteBits (P.twoSum h l).2 = true /\
        d = DoubleDoubleBits.mk (P.twoSum h l).1 (canonicalLow (P.twoSum h l).2) := by
  unfold Primitives.ddNormalize
  by_cases h1 : isFiniteBits (P.twoSum h l).1 = true <;>
    by_cases h2 : isFiniteBits (P.twoSum h l).2 = true <;> simp [h1, h2, eq_comm]

/-- A datum that passes the check `finite` is finite and unchanged. -/
public theorem finiteBits_eq_some {v w : BitVec 64} :
    finiteBits v = some w <-> isFiniteBits v = true /\ w = v := by
  unfold finiteBits
  by_cases h : isFiniteBits v = true <;> simp [h, eq_comm]

end Kalyx.Proofs.Binary64.DoubleDoubleParts
