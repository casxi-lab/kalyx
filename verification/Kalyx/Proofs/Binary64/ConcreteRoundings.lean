module

public import Kalyx.Spec.Binary64.Primitives
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.Operations
import Kalyx.Proofs.Binary64.Bits
import Kalyx.Proofs.Binary64.Eft
import Kalyx.Proofs.Binary64.DirectedRounding
import Kalyx.Proofs.Binary64.PatternReadings
import Kalyx.Proofs.Binary64.DoubleDoubleParts
import Kalyx.Proofs.Binary64.HalfUlpBounds
import Kalyx.Proofs.Binary64.TwoSumExact
import Kalyx.Proofs.Binary64.TwoProductExact
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalars: concrete error-free transformations

Helper module of the proofs about the extracted error-free transformations; it
registers nothing and imports no generated code. It evaluates `twoSum` and
`twoProduct` on the data of particular patterns, and it holds the operands on
which a product and a sum, each rounded, differ from the fused operation.
-/

namespace Kalyx.Proofs.Binary64.ConcreteRoundings

open Kalyx.Spec.Binary64
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.Operations
open Kalyx.Proofs.Binary64.Bits
open Kalyx.Proofs.Binary64.Eft
open Kalyx.Proofs.Binary64.DirectedRounding
open Kalyx.Proofs.Binary64.PatternReadings
open Kalyx.Proofs.Binary64.DoubleDoubleParts
open Kalyx.Proofs.Binary64.HalfUlpBounds
open Kalyx.Proofs.Binary64.TwoSumExact
open Kalyx.Proofs.Binary64.TwoProductExact

/-! ## Sums -/

/-- A sum of `1` and a positive datum of at most half an ulp of `1` rounds to
`1`, and the error is the small operand. -/
public theorem twoSum_one {w : BitVec 64} {y : Real} (hw : (ofBits w).toReal = some y)
    (h0 : 0 < y) (h : y <= (2 : Real) ^ (-53 : Int)) :
    binary64.twoSum (ofBits 0x3ff0000000000000#64) (ofBits w) =
      (ofBits 0x3ff0000000000000#64, ofBits w) := by
  have hone := ofBits_one_toReal
  have hy := toReal_mem hw
  have hhalf : (2 : Real) ^ (-53 : Int) <= 1 := by norm_num
  have h2 : (2 : Real) <= binary64.maxFinite := by
    exact_mod_cast le_maxFinite binary64 (int_mem binary64 2 (by norm_num [binary64]))
  have hthr : |1 + y| < binary64.threshold := by
    rw [abs_of_pos (by linarith)]
    linarith [maxFinite_lt_threshold binary64]
  have hnear : binary64.nearest (1 + y) = 1 := by
    refine le_antisymm ?_ (le_nearest binary64 (one_mem binary64) (by linarith))
    exact (nearest_mono binary64 (by linarith)).trans_eq nearest_one_add_half_ulp
  have h1 : (binary64.twoSum (ofBits 0x3ff0000000000000#64) (ofBits w)).1.toReal = some 1 := by
    rw [<- hnear]
    exact add_nearest_finite binary64 hone hw hthr
  have e : 1 + y - 1 = y := by ring
  have h3 := twoSum_error binary64 hone hw h1 (by rw [sub_self]; exact zero_mem binary64)
    (by rwa [e])
  rw [e] at h3
  exact Prod.ext (eq_of_toReal h1 hone one_ne_zero) (eq_of_toReal h3 hw h0.ne')

/-- The sum of two negative zeros is a negative zero, and its error is `+0`. -/
public theorem twoSum_negative_zeros :
    binary64.twoSum (ofBits 0x8000000000000000#64) (ofBits 0x8000000000000000#64) =
      (ofBits 0x8000000000000000#64, ofBits 0x0000000000000000#64) := by
  have hm : ofBits 0x8000000000000000#64 = .zero true := ofBits_zeroBits true
  have hp : ofBits 0x0000000000000000#64 = .zero false := ofBits_zeroBits false
  rw [hm, hp]
  simp [Format.twoSum, Format.add, Format.sub, Fp.neg, Fp.exact, Exact.add, Exact.zeroSign,
    Format.deliver]

/-! ## Products of successors of powers of two -/

/-- The square of `2 ^ 52 + 1`, in units of `2 ^ (k - 104)`, rounds to
`2 ^ 52 + 2` units in the last place of `2 ^ k`. -/
private theorem nearest_square {k : Int} (hk : -1022 <= k) (hk' : k <= 1023) :
    binary64.nearest ((2 ^ 52 + 1) ^ 2 * (2 : Real) ^ (k - 104)) =
        (2 ^ 52 + 2) * (2 : Real) ^ (k - 52) /\
      (2 ^ 52 + 1) ^ 2 * (2 : Real) ^ (k - 104) <= binary64.maxFinite := by
  have hq : k - ((binary64.p : Int) - 1) = k - 52 := rfl
  have ht := two_zpow_pos (k - 104)
  have e : (2 : Real) ^ (k - 52) = 2 ^ 52 * (2 : Real) ^ (k - 104) := by
    rw [two_zpow_binade (k - 52), sub_sub]
    norm_num
  have hd := grid_mem (m := 2 ^ 52 + 2) hk hk' (by norm_num)
  have hu := grid_mem (m := 2 ^ 52 + 2 + 1) hk hk' (by norm_num)
  rw [Int.cast_add (2 ^ 52 + 2) 1, Int.cast_one] at hu
  have hN : ((2 ^ 52 + 2 : Int) : Real) = 2 ^ 52 + 2 := by norm_num
  have hb := (nearest_of_between binary64 (x := (2 ^ 52 + 1) ^ 2 * (2 : Real) ^ (k - 104))
    (k := k) (N := 2 ^ 52 + 2)
    (by rw [hq, hN, two_zpow_binade k]
        exact mul_le_mul_of_nonneg_right (by norm_num) (two_zpow_pos _).le)
    (by rwa [hq]) (by rwa [hq])
    (by rw [hq, hN, e]; linarith) (by rw [hq, hN, e]; linarith)).2.2
  rw [hN] at hu
  constructor
  . rw [hb, hq, hN, Format.choose, ite_eq_left (by rw [e]; linarith)]
  . refine le_trans ?_ (le_maxFinite binary64 hu)
    rw [e]
    linarith

/-- The product of the successors of two powers of two, in the normal range: its
rounding, and the exact error `2 ^ (k - 104)`. -/
private theorem mul_successors {k i j : Int} {a b : Fp binary64} (hk : -1022 <= k)
    (hk' : k <= 1023) (hij : i + j = k - 104)
    (ha : a.toReal = some ((2 ^ 52 + 1) * (2 : Real) ^ i))
    (hb : b.toReal = some ((2 ^ 52 + 1) * (2 : Real) ^ j)) :
    (binary64.mul .nearestEven a b).toReal = some ((2 ^ 52 + 2) * (2 : Real) ^ (k - 52)) /\
      (2 ^ 52 + 1) * (2 : Real) ^ i * ((2 ^ 52 + 1) * (2 : Real) ^ j) =
        (2 ^ 52 + 2) * (2 : Real) ^ (k - 52) + (2 : Real) ^ (k - 104) := by
  have ht := two_zpow_pos (k - 104)
  have e : (2 : Real) ^ (k - 52) = 2 ^ 52 * (2 : Real) ^ (k - 104) := by
    rw [two_zpow_binade (k - 52), sub_sub]
    norm_num
  have hx : (2 ^ 52 + 1) * (2 : Real) ^ i * ((2 ^ 52 + 1) * (2 : Real) ^ j) =
      (2 ^ 52 + 1) ^ 2 * (2 : Real) ^ (k - 104) := by
    rw [<- hij, two_zpow_add]
    ring
  have hn := nearest_square hk hk'
  constructor
  . rw [mul_eq_deliver binary64 _ ha hb, hx, <- hn.1]
    refine deliver_nearest_finite binary64 _ ?_
    rw [abs_of_pos (mul_pos (by norm_num) ht)]
    exact hn.2.trans_lt (maxFinite_lt_threshold binary64)
  . rw [hx, e]
    ring

/-- The reading of a normal pattern with the fraction `f`. -/
private theorem fraction_reading {w : BitVec 64} {i : Int} (f : Nat)
    (h : signBit w = false /\ fracField w = f /\ Ne (expField w) 0 /\ expField w < 2047 /\
      (expField w : Int) - 1075 = i) :
    (ofBits w).toReal = some ((2 ^ 52 + (f : Real)) * (2 : Real) ^ i) := by
  obtain ⟨hs, hf, h0, h1, rfl⟩ := h
  rw [normal_reading ⟨hs, rfl, hf, h0, h1⟩, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]

/-- The product of `(1 + 2 ^ (-52)) * 2 ^ (-500)` and `(1 + 2 ^ (-52)) * 2 ^ (-469)`
rounds to `(1 + 2 ^ (-51)) * 2 ^ (-969)`, and its error is `2 ^ (-1073)`. -/
public theorem twoProduct_subnormal_error :
    binary64.twoProduct (ofBits 0x20b0000000000001#64) (ofBits 0x22a0000000000001#64) =
      (ofBits 0x0360000000000002#64, ofBits 0x0000000000000002#64) := by
  have ha := fraction_reading (w := 0x20b0000000000001#64) (i := -552) 1 (by decide)
  have hb := fraction_reading (w := 0x22a0000000000001#64) (i := -521) 1 (by decide)
  have hs := fraction_reading (w := 0x0360000000000002#64) (i := -1021) 2 (by decide)
  have he : (ofBits 0x0000000000000002#64).toReal = some ((2 : Real) ^ (-1073 : Int)) := by
    rw [ofBits_toReal _ (by decide), show signBit 0x0000000000000002#64 = false by decide,
      show expField 0x0000000000000002#64 = 0 by decide,
      show fracField 0x0000000000000002#64 = 2 by decide,
      show (-1073 : Int) = 1 + -1074 by norm_num, two_zpow_add]
    simp [fieldValue]
  rw [Nat.cast_one] at ha hb
  rw [Nat.cast_ofNat] at hs
  obtain ⟨h1, h2⟩ := mul_successors (k := -969) (by norm_num) (by norm_num) (by norm_num) ha hb
  have hp := two_zpow_pos (-969)
  have hlow : (2 : Real) ^ (binary64.emin + binary64.p) <=
      |(2 ^ 52 + 1) * (2 : Real) ^ (-552 : Int) * ((2 ^ 52 + 1) * (2 : Real) ^ (-521 : Int))| := by
    have h52 := two_zpow_pos (-969 - 52)
    have h104 := two_zpow_pos (-969 - 104)
    rw [h2, abs_of_pos (by linarith)]
    change (2 : Real) ^ (-969 : Int) <= _
    rw [two_zpow_binade (-969)]
    linarith
  have h3 := twoProduct_error binary64 ha hb hlow h1
  rw [h2, add_sub_cancel_left] at h3
  exact Prod.ext (eq_of_toReal h1 hs (mul_pos (by norm_num) (two_zpow_pos _)).ne')
    (eq_of_toReal h3 he (two_zpow_pos _).ne')

/-- With `a = 1 + 2 ^ (-52)` and `c = -(1 + 2 ^ (-51))`, the sum of `c` and the
rounded square of `a` is zero, and the fused `a * a + c` is `2 ^ (-104)`. -/
public theorem split_fma :
    Ne (binary64.add .nearestEven
        (binary64.mul .nearestEven (ofBits 0x3ff0000000000001#64) (ofBits 0x3ff0000000000001#64))
        (ofBits 0xbff0000000000002#64))
      (binary64.fma .nearestEven (ofBits 0x3ff0000000000001#64) (ofBits 0x3ff0000000000001#64)
        (ofBits 0xbff0000000000002#64)) := by
  have ha := fraction_reading (w := 0x3ff0000000000001#64) (i := -52) 1 (by decide)
  have hc := neg_reading (w := 0xbff0000000000002#64)
    (fraction_reading (w := 0x3ff0000000000002#64) (i := -52) 2 (by decide)) (by decide)
  rw [Nat.cast_one] at ha
  rw [Nat.cast_ofNat] at hc
  obtain ⟨h1, h2⟩ := mul_successors (k := 0) (by norm_num) (by norm_num) (by norm_num) ha ha
  rw [zero_sub] at h1 h2
  have hadd := add_toReal binary64 .nearestEven h1 hc
    (by rw [add_neg_cancel]; exact zero_mem binary64)
  have e : (2 ^ 52 + 1) * (2 : Real) ^ (-52 : Int) * ((2 ^ 52 + 1) * (2 : Real) ^ (-52 : Int)) +
      -((2 ^ 52 + 2) * (2 : Real) ^ (-52 : Int)) = (2 : Real) ^ (0 - 104 : Int) := by
    rw [h2]
    ring
  have hfma := fma_toReal binary64 .nearestEven ha ha hc
    (by rw [e]; exact two_zpow_mem binary64 (by decide) (by decide))
  rw [add_neg_cancel] at hadd
  rw [e] at hfma
  intro h
  rw [h, hfma] at hadd
  exact (two_zpow_pos _).ne' (Option.some.inj hadd)

end Kalyx.Proofs.Binary64.ConcreteRoundings
