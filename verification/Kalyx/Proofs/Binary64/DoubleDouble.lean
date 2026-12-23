module

public import Kalyx.Statements.Binary64.DoubleDouble
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.Operations
import Kalyx.Proofs.Binary64.Eft
import Kalyx.Proofs.Binary64.Neighbours
import Kalyx.Proofs.Binary64.Directed
import Kalyx.Proofs.Binary64.DirectedRounding
import Kalyx.Proofs.Binary64.PatternReadings
import Kalyx.Proofs.Binary64.DoubleDoubleParts
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalars: proofs for double-double numbers

Proves `DoubleDoubleNormalization` and `DoubleDoubleErrorDomains` of
`Kalyx.Statements.Binary64.DoubleDouble`: the normal form and the invariant of
stored numbers, and the error constants and magnitude domains of double-double
arithmetic with the methods that the obligations reject.
-/

namespace Kalyx.Proofs.Binary64.DoubleDouble

open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.Operations
open Kalyx.Proofs.Binary64.Eft
open Kalyx.Proofs.Binary64.DirectedRounding
open Kalyx.Proofs.Binary64.PatternReadings
open Kalyx.Proofs.Binary64.DoubleDoubleParts

/-! ## The low part of the normal form -/

/-- A nonnegative low part is at most half an ulp of the high part. Below
`maxFinite` the representable value one ulp above the high part would otherwise
be nearer; at `maxFinite` the value stays below the overflow threshold. -/
private theorem lo_le_of_nonneg {F : Format} {d : DD} (h : d.Normalized F) (hl : 0 <= d.lo) :
    d.lo <= F.ulp d.hi / 2 := by
  obtain ⟨hhi, -, hthr, hnear⟩ := h
  have hN := Neighbours.neighbourSteps.2.2.1 F d.hi hhi
  by_cases hM : d.hi = F.maxFinite
  . have hx : d.value < F.threshold := (le_abs_self _).trans_lt hthr
    have e : (2 : Real) ^ F.qmax = 2 * (2 : Real) ^ (F.emax - F.p) := by
      rw [show F.qmax = 1 + (F.emax - F.p) by unfold Format.qmax; omega, two_zpow_add, zpow_one]
    rw [DD.value, hM, Format.threshold] at hx
    rw [hM, hN.2.2, e]
    linarith
  . have hx2 : d.value <= F.maxFinite := by
      by_contra hc
      have h1 := not_le.1 hc
      apply hM
      rw [<- hnear, Format.nearest,
        ite_eq_right (fun hb => absurd hb (by linarith [maxFinite_pos F])), ite_eq_left h1]
    have hx1 : -F.maxFinite <= d.value := by
      rw [DD.value]
      linarith [neg_maxFinite_le F hhi]
    have hb := nearest_best F hx1 hx2 (hN.1 hM)
    rw [hnear, DD.value, add_sub_cancel_left, abs_of_nonneg hl,
      show d.hi + d.lo - (d.hi + F.ulp d.hi) = d.lo - F.ulp d.hi by ring] at hb
    have hu := ulp_pos F d.hi
    rcases le_abs.1 hb with h1 | h1 <;> linarith

/-- The low part of a normalized pair is at most half an ulp of the high part. -/
private theorem abs_lo_le {F : Format} {d : DD} (h : d.Normalized F) :
    |d.lo| <= F.ulp d.hi / 2 := by
  rcases le_total 0 d.lo with hl | hl
  . rw [abs_of_nonneg hl]
    exact lo_le_of_nonneg h hl
  . have h1 := lo_le_of_nonneg (normalized_neg h) (by simp only [DD.neg]; linarith)
    simp only [DD.neg, ulp_neg] at h1
    rwa [abs_of_nonpos hl]

/-! ## Stored numbers -/

/-- Two stored numbers of the same value have the same parts and low patterns,
and the same high pattern unless the value is zero. -/
private theorem standard_unique {a b : DoubleDoubleBits} {x y : DD} (ha : a.Standard x)
    (hb : b.Standard y) (h : x.value = y.value) :
    x = y /\ a.lo = b.lo /\ (Ne x.value 0 -> a = b) := by
  obtain ⟨⟨hah, hal⟩, hxn, hxl⟩ := ha
  obtain ⟨⟨hbh, hbl⟩, hyn, hyl⟩ := hb
  have hhi : x.hi = y.hi := by rw [<- hxn.2.2.2, <- hyn.2.2.2, h]
  have hlo : x.lo = y.lo := by
    simp only [DD.value] at h
    linarith
  have hw : a.lo = b.lo := by
    by_cases h0 : x.lo = 0
    . rw [hxl h0, hyl (hlo.symm.trans h0)]
    . exact eq_of_reading hal (hlo.symm ▸ hbl) h0
  refine ⟨?_, hw, fun hv => ?_⟩
  . cases x
    cases y
    simp_all
  . have h0 : Ne x.hi 0 := fun h0 => hv (by rw [DD.value, h0, lo_eq_zero_of_hi hxn h0, add_zero])
    have hh := eq_of_reading hah (hhi.symm ▸ hbh) h0
    cases a
    cases b
    simp_all

/-- Negation keeps the invariant of stored numbers. -/
private theorem ddNegate_standard {d : DoubleDoubleBits} {z : DD} (h : d.Standard z) :
    (ddNegate d).Standard z.neg := by
  obtain ⟨⟨hh, hl⟩, hn, hlo⟩ := h
  have hz := isZeroBits_of_reading hl
  refine ⟨⟨neg_reading hh rfl, ?_⟩, normalized_neg hn, fun h0 => ?_⟩
  . simp only [ddNegate, DD.neg]
    by_cases h0 : z.lo = 0
    . rw [ite_eq_left (hz.2 h0), h0, neg_zero]
      exact zero_reading
    . rw [ite_eq_right fun hc => h0 (hz.1 hc)]
      exact neg_reading hl rfl
  . simp only [ddNegate]
    rw [ite_eq_left (hz.2 (neg_eq_zero.1 h0))]

/-- Where `TwoSum` is exact, the normalization of two finite parts gives a stored
number of exactly their sum. -/
private theorem ddNormalize_standard {P : Primitives} (hP : P.Refines)
    (hex : binary64.TwoSumExact) {h l : BitVec 64} {x y : Real} (hx : (ofBits h).toReal = some x)
    (hy : (ofBits l).toReal = some y) {d : DoubleDoubleBits} (hd : P.ddNormalize h l = some d) :
    exists z : DD, d.Standard z /\ z.value = x + y := by
  obtain ⟨h1, h2, rfl⟩ := ddNormalize_eq_some.1 hd
  obtain ⟨s, hs⟩ := reading_of_finite h1
  obtain ⟨t, ht⟩ := reading_of_finite h2
  have hr := primitiveRefinementBoundary.2.2 P hP
  have hts := hr.2.2.2.2.2.2.2 h l
  have hs' : (binary64.twoSum (ofBits h) (ofBits l)).1.toReal = some s := by rw [<- hts.1, hs]
  have ht' : (binary64.twoSum (ofBits h) (ofBits l)).2.toReal = some t := by rw [<- hts.2.1, ht]
  have hsum : s + t = x + y := hex _ _ x y s t hx hy hs' ht'
  have hc := canonicalLow_reading ht
  refine ⟨DD.mk s t, ⟨⟨hs, hc.1⟩, ?_, hc.2⟩, hsum⟩
  refine (normalized_iff_round binary64 _).2 ⟨toReal_mem hs, toReal_mem ht, ?_⟩
  change (binary64.round .nearestEven (s + t)).toReal = some s
  rw [hsum]
  change (binary64.add .nearestEven (ofBits h) (ofBits l)).toReal = some s at hs'
  by_cases h0 : x + y = 0
  . have hadd := add_toReal binary64 .nearestEven hx hy (by rw [h0]; exact zero_mem binary64)
    rw [<- hs', hadd, h0]
    simp [Format.round, Fp.toReal]
  . rwa [<- add_eq_round binary64 .nearestEven hx hy h0]

/-- `2 ^ 1022` is below the overflow threshold. -/
private theorem domain_lt_threshold : (2 : Real) ^ (1022 : Int) < binary64.threshold :=
  (le_maxFinite binary64 (toReal_mem
    (pow_reading (w := 0x7fd0000000000000#64) (k := 1022) (by decide)))).trans_lt
      (maxFinite_lt_threshold binary64)

/-- The normalization of parts whose magnitudes total at most `2 ^ 1022` has a
result: the rounded sum is finite, and the one-step corner of a sum, where the
error of `TwoSum` is not finite, does not occur there. -/
private theorem ddNormalize_isSome {P : Primitives} (hP : P.Refines) {h l : BitVec 64}
    {x y : Real} (hx : (ofBits h).toReal = some x) (hy : (ofBits l).toReal = some y)
    (hb : |x| + |y| <= (2 : Real) ^ (1022 : Int)) :
    exists d : DoubleDoubleBits, P.ddNormalize h l = some d := by
  have hr := add_nearest_finite binary64 hx hy
    (((abs_add_le x y).trans hb).trans_lt domain_lt_threshold)
  rw [<- hP.1] at hr
  have h1 : isFiniteBits (P.add h l) = true := finite_of_reading hr
  have hc := (Directed.directedPairs P hP).2.2.2.2.2.2 h l x y hx hy hb
  have h2 : isFiniteBits (P.twoSum h l).2 = true := by
    simpa [Primitives.sumCorner, h1] using hc
  exact ⟨_, ddNormalize_eq_some.2 ⟨h1, h2, rfl⟩⟩

/-- Every result of the three operations is the normalization of two finite
parts, whatever the operands are. -/
private theorem result_is_normalized {P : Primitives} {a b r : DoubleDoubleBits}
    (h : P.ddAdd a b = some r \/ P.ddSub a b = some r \/ P.ddMul a b = some r) :
    exists u v : BitVec 64, isFiniteBits u = true /\ isFiniteBits v = true /\
      P.ddNormalize u v = some r := by
  have hadd : forall b' : DoubleDoubleBits, P.ddAdd a b' = some r ->
      exists u v : BitVec 64, isFiniteBits u = true /\ isFiniteBits v = true /\
        P.ddNormalize u v = some r := by
    intro b' h
    simp only [Primitives.ddAdd, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s, -, t, -, c, -, v, hv, w, hw, hr⟩ := h
    obtain ⟨hw1, rfl⟩ := finiteBits_eq_some.1 hw
    obtain ⟨hv1, -, rfl⟩ := ddNormalize_eq_some.1 hv
    exact ⟨_, _, hv1, hw1, hr⟩
  rcases h with h | h | h
  . exact hadd b h
  . exact hadd (ddNegate b) h
  . simp only [Primitives.ddMul, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ch, hch, c1, -, t0, -, t1, -, c2, -, c3, hc3, hr⟩ := h
    obtain ⟨hh, rfl⟩ := finiteBits_eq_some.1 hch
    obtain ⟨hl, rfl⟩ := finiteBits_eq_some.1 hc3
    exact ⟨_, _, hh, hl, hr⟩

/-- Proves `DoubleDoubleNormalization`. -/
public theorem doubleDoubleNormalization : DoubleDoubleNormalization := by
  refine ⟨fun F d => ⟨normalized_iff_round F d, neg_value d, normalized_neg⟩,
    fun F x hx => normalized_of_mem F hx,
    fun F d h => ⟨abs_lo_le h, lo_eq_zero_of_hi h⟩,
    fun a b x y ha hb h => standard_unique ha hb h, fun w hw => ?_,
    fun d z h => ddNegate_standard h, fun P hP hex => ⟨fun h l x y hx hy => ?_, ?_⟩⟩
  . obtain ⟨x, hx⟩ := reading_of_finite hw
    refine ⟨_, DD.mk x 0, ite_eq_left hw, rfl, rfl, standard_single hx, ?_⟩
    rw [hx, DD.value, add_zero]
  . have hf : isFiniteBits h && isFiniteBits l := by
      rw [finite_of_reading hx, finite_of_reading hy, Bool.and_self]
    have he : P.ddFromParts h l = .ok (P.ddNormalize h l) := ite_eq_left hf
    simp only [he, Except.ok.injEq]
    refine ⟨fun d hd => ddNormalize_standard hP hex hx hy hd, ?_,
      fun hb => ddNormalize_isSome hP hx hy hb⟩
    rw [Option.eq_none_iff_forall_ne_some]
    exact ⟨fun hn hc => hn _ (ddNormalize_eq_some.2 ⟨hc.1, hc.2, rfl⟩),
      fun hn d hd => hn ⟨(ddNormalize_eq_some.1 hd).1, (ddNormalize_eq_some.1 hd).2.1⟩⟩
  . intro a b r h
    obtain ⟨u, v, hu, hv, hr⟩ := result_is_normalized h
    obtain ⟨x, hx⟩ := reading_of_finite hu
    obtain ⟨y, hy⟩ := reading_of_finite hv
    obtain ⟨z, hz, -⟩ := ddNormalize_standard hP hex hx hy hr
    exact ⟨z, hz⟩

/-! ## Operands of the error domains -/

/-- The value of a stored number is the sum of the readings of its patterns. -/
private theorem value_of_standard {d : DoubleDoubleBits} {z : DD} {x y : Real} (h : d.Standard z)
    (hx : (ofBits d.hi).toReal = some x) (hy : (ofBits d.lo).toReal = some y) :
    z.value = x + y := by
  rw [DD.value, hi_eq_of_standard h hx, lo_eq_of_standard h hy]

private theorem zero_standard :
    (DoubleDoubleBits.mk (zeroBits false) (zeroBits false)).Standard (DD.mk 0 0) :=
  standard_single zero_reading

private theorem one_standard :
    (DoubleDoubleBits.mk 0x3ff0000000000000#64 0x0000000000000000#64).Standard (DD.mk 1 0) :=
  standard_single ofBits_one_toReal

/-- `(2^k, 0)` for a pattern of `2^k`. -/
private theorem pow_standard {w : BitVec 64} {k : Int}
    (h : signBit w = false /\ fracField w = 0 /\ Ne (expField w) 0 /\ expField w < 2047 /\
      (expField w : Int) - 1023 = k) :
    (DoubleDoubleBits.mk w 0x0000000000000000#64).Standard (DD.mk ((2 : Real) ^ k) 0) :=
  standard_single (pow_reading h)

/-- `(1, 2^-60)`. -/
private theorem one_low_standard :
    (DoubleDoubleBits.mk 0x3ff0000000000000#64 0x3c30000000000000#64).Standard
      (DD.mk 1 ((2 : Real) ^ (-60 : Int))) := by
  have hl := pow_reading (w := 0x3c30000000000000#64) (k := -60) (by decide)
  refine standard_of_normalized ?_ ofBits_one_toReal hl (two_zpow_pos _).ne'
  simpa using normalized_pow_add (k := 0) (by norm_num) (by norm_num) (toReal_mem hl)
    (two_zpow_pos _) (by norm_num)

/-! ## The constants and the domains -/

private theorem error_constants :
    ddAddError = 3 * (2 : Real) ^ (-106 : Int) + 13 * (2 : Real) ^ (-159 : Int) /\
      ddMulError = (2 : Real) ^ (-104 : Int) /\
      0 < ddAddError /\ ddAddError < ddMulError /\ ddMulError < 1 := by
  unfold ddAddError ddMulError unitRoundoff
  norm_num

/-- The thresholds of the domains as sums and products of powers of two. -/
private theorem thresholds :
    (2 : Real) ^ (1022 : Int) = 2 * (2 : Real) ^ (1021 : Int) /\
      (2 : Real) ^ (1022 : Int) = (2 : Real) ^ (511 : Int) * (2 : Real) ^ (511 : Int) /\
      (2 : Real) ^ (-916 : Int) = (2 : Real) ^ (-458 : Int) * (2 : Real) ^ (-458 : Int) :=
  ⟨two_zpow_succ 1021, two_zpow_add 511 511, by rw [<- two_zpow_add]; congr 1⟩

private theorem two_pow_1021_standard :
    (DoubleDoubleBits.mk 0x7fc0000000000000#64 0x0000000000000000#64).Standard
      (DD.mk ((2 : Real) ^ (1021 : Int)) 0) :=
  pow_standard (by decide)

private theorem two_pow_511_standard :
    (DoubleDoubleBits.mk 0x5fe0000000000000#64 0x0000000000000000#64).Standard
      (DD.mk ((2 : Real) ^ (511 : Int)) 0) :=
  pow_standard (by decide)

private theorem two_pow_neg458_standard :
    (DoubleDoubleBits.mk 0x2350000000000000#64 0x0000000000000000#64).Standard
      (DD.mk ((2 : Real) ^ (-458 : Int)) 0) :=
  pow_standard (by decide)

private theorem accuracy_end_le_one : (2 : Real) ^ (-916 : Int) <= 1 := by
  simpa using two_zpow_le_two_zpow (show (-916 : Int) <= 0 by norm_num)

/-- Stored operands inside both domains and at each of their ends. -/
private theorem domain_operands :
    (exists (a b : DoubleDoubleBits) (x y : DD), a.Standard x /\ b.Standard y /\
      Ne x.lo 0 /\ Ne y.lo 0 /\ |x.value| + |y.value| <= (2 : Real) ^ (1022 : Int) /\
      (2 : Real) ^ (-916 : Int) <= |x.value * y.value| /\
      |x.value * y.value| <= (2 : Real) ^ (1022 : Int)) /\
    (exists (a b : DoubleDoubleBits) (x y : DD), a.Standard x /\ b.Standard y /\
      |x.value| + |y.value| = (2 : Real) ^ (1022 : Int)) /\
    (exists (a b : DoubleDoubleBits) (x y : DD), a.Standard x /\ b.Standard y /\
      |x.value * y.value| = (2 : Real) ^ (1022 : Int)) /\
    (exists (a b : DoubleDoubleBits) (x y : DD), a.Standard x /\ b.Standard y /\
      |x.value * y.value| = (2 : Real) ^ (-916 : Int)) := by
  obtain ⟨h1, h2, h3⟩ := thresholds
  have hp := two_zpow_pos 1021
  have hq := two_zpow_pos 511
  have hr := two_zpow_pos (-458)
  refine ⟨⟨_, _, _, _, one_low_standard, one_low_standard, (two_zpow_pos _).ne',
      (two_zpow_pos _).ne', ?_⟩,
    ⟨_, _, _, _, two_pow_1021_standard, two_pow_1021_standard, ?_⟩,
    ⟨_, _, _, _, two_pow_511_standard, two_pow_511_standard, ?_⟩,
    ⟨_, _, _, _, two_pow_neg458_standard, two_pow_neg458_standard, ?_⟩⟩ <;>
    simp only [DD.value, add_zero]
  . have h4 : (2 : Real) ^ (2 : Int) <= (2 : Real) ^ (1022 : Int) :=
      two_zpow_le_two_zpow (by norm_num)
    have h5 := accuracy_end_le_one
    norm_num only at h4 ⊢
    generalize (2 : Real) ^ (1022 : Int) = s at h4 ⊢
    generalize (2 : Real) ^ (-916 : Int) = t at h5 ⊢
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  . rw [abs_of_pos hp, h1, two_mul]
  . rw [abs_of_pos (mul_pos hq hq), h2]
  . rw [abs_of_pos (mul_pos hr hr), h3]

/-- The obligation of a subtraction is that of the addition of the negated
operand, and the other way round. -/
private theorem sub_iff_add
    (f : DoubleDoubleBits -> DoubleDoubleBits -> Option DoubleDoubleBits) (eps : Real) :
    (DDAddBound f eps -> DDSubBound (fun a b => f a (ddNegate b)) eps) /\
      (DDSubBound f eps -> DDAddBound (fun a b => f a (ddNegate b)) eps) := by
  constructor <;> intro h a b x y ha hb <;>
    simpa [neg_value, sub_eq_add_neg] using h a (ddNegate b) x y.neg ha (ddNegate_standard hb)

/-! ## Where the obligations end -/

private theorem answerAt_self (f : DoubleDoubleBits -> DoubleDoubleBits -> Option DoubleDoubleBits)
    (a b : DoubleDoubleBits) (r : Option DoubleDoubleBits) : answerAt f a b r a b = r :=
  ite_eq_left ⟨rfl, rfl⟩

/-- An addition without an answer at the end `2 ^ 1022` of its domain does not
meet its obligation; without one just beyond the end it still does. -/
private theorem add_domain_end
    (f : DoubleDoubleBits -> DoubleDoubleBits -> Option DoubleDoubleBits) (eps : Real) :
    Not (DDAddBound (answerAt f (.mk 0x7fc0000000000000#64 0x0000000000000000#64)
        (.mk 0x7fc0000000000000#64 0x0000000000000000#64) none) eps) /\
      (DDAddBound f eps ->
        DDAddBound (answerAt f (.mk 0x7fc0000000000000#64 0x0000000000000000#64)
          (.mk 0x7fc0000000000000#64 0x0000000000000001#64) none) eps) := by
  have hp := two_zpow_pos 1021
  constructor
  . intro h
    have h1 := (h _ _ _ _ two_pow_1021_standard two_pow_1021_standard).2
      (by simp only [DD.value, add_zero]; rw [abs_of_pos hp, thresholds.1, two_mul])
    rw [answerAt_self] at h1
    cases h1
  . intro h a b x y hx hy
    unfold answerAt
    split_ifs with hc
    case neg => exact h a b x y hx hy
    obtain ⟨rfl, rfl⟩ := hc
    refine ⟨fun d hd => (by cases hd), fun hb => absurd hb (not_le.2 ?_)⟩
    have hl := two_zpow_pos (-1074)
    rw [value_of_standard hx two_pow_1021_standard.1.1 zero_reading,
      value_of_standard hy two_pow_1021_standard.1.1 least_reading, add_zero, abs_of_pos hp,
      abs_of_pos (add_pos hp hl), thresholds.1]
    linarith

/-- The same for a multiplication at the end `2 ^ 1022` of its domain. -/
private theorem mul_domain_end
    (f : DoubleDoubleBits -> DoubleDoubleBits -> Option DoubleDoubleBits) (eps : Real) :
    Not (DDMulBound (answerAt f (.mk 0x5fe0000000000000#64 0x0000000000000000#64)
        (.mk 0x5fe0000000000000#64 0x0000000000000000#64) none) eps) /\
      (DDMulBound f eps ->
        DDMulBound (answerAt f (.mk 0x5fe0000000000000#64 0x0000000000000000#64)
          (.mk 0x5fe0000000000000#64 0x0000000000000001#64) none) eps) := by
  have hp := two_zpow_pos 511
  constructor
  . intro h
    have h1 := (h _ _ _ _ two_pow_511_standard two_pow_511_standard).2
      (by simp only [DD.value, add_zero]; rw [abs_of_pos (mul_pos hp hp), thresholds.2.1])
    rw [answerAt_self] at h1
    cases h1
  . intro h a b x y hx hy
    unfold answerAt
    split_ifs with hc
    case neg => exact h a b x y hx hy
    obtain ⟨rfl, rfl⟩ := hc
    refine ⟨fun d hd => (by cases hd), fun hb => absurd hb (not_le.2 ?_)⟩
    have hl := two_zpow_pos (-1074)
    rw [value_of_standard hx two_pow_511_standard.1.1 zero_reading,
      value_of_standard hy two_pow_511_standard.1.1 least_reading, add_zero,
      abs_of_pos (mul_pos hp (add_pos hp hl)), thresholds.2.1]
    exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hl) hp

/-- A multiplication that answers `1` for a product of exactly `2 ^ -916` meets
no obligation with a constant of at most one; just below `2 ^ -916` the answer
is allowed. -/
private theorem mul_accuracy_end
    (f : DoubleDoubleBits -> DoubleDoubleBits -> Option DoubleDoubleBits) (eps : Real) :
    (eps <= 1 ->
        Not (DDMulBound (answerAt f (.mk 0x2350000000000000#64 0x0000000000000000#64)
          (.mk 0x2350000000000000#64 0x0000000000000000#64)
          (some (.mk 0x3ff0000000000000#64 0x0000000000000000#64))) eps)) /\
      (DDMulBound f eps ->
        DDMulBound (answerAt f (.mk 0x2350000000000000#64 0x0000000000000000#64)
          (.mk 0x2350000000000000#64 0x8000000000000001#64)
          (some (.mk 0x3ff0000000000000#64 0x0000000000000000#64))) eps) := by
  have hp := two_zpow_pos (-458)
  constructor
  . intro heps h
    have h0 := two_zpow_pos (-916)
    have hs := two_pow_neg458_standard
    obtain ⟨z, hz, hb⟩ := (h _ _ _ _ hs hs).1 _ (answerAt_self _ _ _ _)
    simp only [DD.value, add_zero] at hb
    rw [<- thresholds.2.2, abs_of_pos h0] at hb
    have hb := hb (Or.inr le_rfl)
    rw [RelErrorBound, hi_eq_of_standard hz ofBits_one_toReal, lo_eq_of_standard hz zero_reading,
      abs_of_pos h0] at hb
    have ht : (2 : Real) ^ (-916 : Int) <= (2 : Real) ^ (-2 : Int) :=
      two_zpow_le_two_zpow (by norm_num)
    norm_num only at ht
    generalize (2 : Real) ^ (-916 : Int) = t at hb ht h0
    nlinarith [le_abs_self (1 + 0 - t)]
  . intro h a b x y hx hy
    unfold answerAt
    split_ifs with hc
    case neg => exact h a b x y hx hy
    obtain ⟨rfl, rfl⟩ := hc
    refine ⟨fun d hd => ⟨_, Option.some.inj hd ▸ one_standard, fun hc => absurd hc ?_⟩,
      fun _ => rfl⟩
    have hl := two_zpow_pos (-1074)
    have hlt : (2 : Real) ^ (-1074 : Int) <= (2 : Real) ^ (-459 : Int) :=
      two_zpow_le_two_zpow (by norm_num)
    have hs := two_zpow_succ (-459)
    norm_num only at hs
    have hm : (0 : Real) < (2 : Real) ^ (-458 : Int) + -(2 : Real) ^ (-1074 : Int) := by linarith
    rw [value_of_standard hx two_pow_neg458_standard.1.1 zero_reading,
      value_of_standard hy two_pow_neg458_standard.1.1 (neg_reading least_reading (by decide)),
      add_zero, abs_of_pos (mul_pos hp hm), thresholds.2.2]
    rintro (h0 | h0)
    . exact absurd h0 (mul_pos hp hm).ne'
    . linarith [mul_pos hp hl]

/-! ## Methods that the obligations reject -/

/-- `(2, 2)` is not a stored number: its value rounds to `4`. -/
private theorem not_standard_two_two (z : DD) :
    Not ((DoubleDoubleBits.mk 0x4000000000000000#64 0x4000000000000000#64).Standard z) := by
  intro h
  have h2 := pow_reading (w := 0x4000000000000000#64) (k := 1) (by decide)
  have h4 := toReal_mem (pow_reading (w := 0x4010000000000000#64) (k := 2) (by decide))
  have hn := h.2.1.2.2.2
  rw [value_of_standard h h2 h2, hi_eq_of_standard h h2, <- two_mul, <- two_zpow_succ,
    show (1 : Int) + 1 = 2 by norm_num, nearest_self binary64 h4] at hn
  norm_num at hn

/-- `(1, -0)` is not a stored number: a zero low part is `+0`. -/
private theorem not_standard_neg_zero (z : DD) :
    Not ((DoubleDoubleBits.mk 0x3ff0000000000000#64 0x8000000000000000#64).Standard z) := by
  intro h
  have h0 : z.lo = 0 := by
    rw [lo_eq_of_standard h (neg_reading zero_reading (by decide)), neg_zero]
  exact absurd (h.2.2 h0) (by decide)

/-- A method that never answers, and a method that always answers `1`, which is
wrong for a zero sum and a zero product, meet no obligation. -/
private theorem reject_constant_methods (eps : Real) :
    (Not (DDAddBound (fun _ _ => none) eps) /\ Not (DDSubBound (fun _ _ => none) eps) /\
      Not (DDMulBound (fun _ _ => none) eps)) /\
    Not (DDAddBound (fun _ _ => some (DoubleDoubleBits.mk 0x3ff0000000000000#64 (zeroBits false)))
      eps) /\
    Not (DDMulBound (fun _ _ => some (DoubleDoubleBits.mk 0x3ff0000000000000#64 (zeroBits false)))
      eps) := by
  have hp := (two_zpow_pos 1022).le
  have hz := zero_standard
  refine ⟨⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩
  . simpa [DD.value, hp] using (h _ _ _ _ hz hz).2
  . simpa [DD.value, hp] using (h _ _ _ _ hz hz).2
  . simpa [DD.value, hp] using (h _ _ _ _ hz hz).2
  . obtain ⟨z, h1, h2⟩ := (h _ _ _ _ hz hz).1 _ rfl
    rw [value_of_standard h1 ofBits_one_toReal zero_reading] at h2
    norm_num [RelErrorBound, DD.value] at h2
  . obtain ⟨z, h1, h2⟩ := (h _ _ _ _ hz hz).1 _ rfl
    rw [value_of_standard h1 ofBits_one_toReal zero_reading] at h2
    norm_num [RelErrorBound, DD.value] at h2

/-- The constant zero meets the obligations with the constant `1`, but not with
the published ones. -/
private theorem constant_zero :
    DDAddBound (fun _ _ => some (.mk (zeroBits false) (zeroBits false))) 1 /\
      DDMulBound (fun _ _ => some (.mk (zeroBits false) (zeroBits false))) 1 /\
      Not (DDAddBound (fun _ _ => some (.mk (zeroBits false) (zeroBits false))) ddAddError) /\
      Not (DDMulBound (fun _ _ => some (.mk (zeroBits false) (zeroBits false))) ddMulError) := by
  obtain ⟨-, -, hc1, hc2, hc3⟩ := error_constants
  have hz : forall v : Real, RelErrorBound (DD.mk 0 0).value v 1 := by
    intro v
    simp [RelErrorBound, DD.value]
  refine ⟨fun _ _ _ _ _ _ => ⟨fun r hr => ⟨_, Option.some.inj hr ▸ zero_standard, hz _⟩,
      fun _ => rfl⟩,
    fun _ _ _ _ _ _ => ⟨fun r hr => ⟨_, Option.some.inj hr ▸ zero_standard, fun _ => hz _⟩,
      fun _ => rfl⟩, fun h => ?_, fun h => ?_⟩
  . obtain ⟨z, h1, h2⟩ := (h _ _ _ _ one_standard zero_standard).1 _ rfl
    rw [value_of_standard h1 zero_reading zero_reading] at h2
    norm_num [RelErrorBound, DD.value] at h2
    linarith
  . obtain ⟨z, h1, h2⟩ := (h _ _ _ _ one_standard one_standard).1 _ rfl
    have h2 := h2 (Or.inr (by simpa [DD.value] using accuracy_end_le_one))
    rw [value_of_standard h1 zero_reading zero_reading] at h2
    norm_num [RelErrorBound, DD.value] at h2
    linarith

/-- The rounded sum and the rounded product of the high parts lose low parts of
relative size `2 ^ -60`. -/
private theorem reject_high_parts {P : Primitives} (hP : P.Refines) :
    Not (DDAddBound (fun a b => some (.mk (P.add a.hi b.hi) (zeroBits false))) ddAddError) /\
      Not (DDMulBound (fun a b => some (.mk (P.mul a.hi b.hi) (zeroBits false))) ddMulError) := by
  obtain ⟨hc1, hc2, -⟩ := error_constants
  constructor <;> intro h
  . obtain ⟨z, h1, h2⟩ := (h _ _ _ _ one_low_standard one_low_standard).1 _ rfl
    have hs : (ofBits (P.add 0x3ff0000000000000#64 0x3ff0000000000000#64)).toReal =
        some (1 + 1) := by
      rw [hP.1]
      refine add_toReal binary64 _ ofBits_one_toReal ofBits_one_toReal ?_
      exact_mod_cast int_mem binary64 (1 + 1) (by norm_num [binary64])
    rw [value_of_standard h1 hs zero_reading, hc1] at h2
    norm_num [RelErrorBound, DD.value, abs_of_nonneg, abs_of_nonpos] at h2
  . obtain ⟨z, h1, h2⟩ := (h _ _ _ _ one_low_standard one_standard).1 _ rfl
    have hs : (ofBits (P.mul 0x3ff0000000000000#64 0x3ff0000000000000#64)).toReal =
        some (1 * 1) := by
      rw [hP.2.2.1]
      exact mul_toReal binary64 _ ofBits_one_toReal ofBits_one_toReal
        (by rw [one_mul]; exact one_mem binary64)
    have h2 := h2 (Or.inr (by
      simp only [DD.value, add_zero, mul_one]
      exact accuracy_end_le_one.trans (by norm_num)))
    rw [value_of_standard h1 hs zero_reading, hc2] at h2
    norm_num [RelErrorBound, DD.value] at h2

/-- A relative error below one encloses the exact value around the computed
one. -/
private theorem relErrorBound_enclose {y v eps : Real} (h : RelErrorBound y v eps)
    (h0 : 0 <= eps) (h1 : eps < 1) : |y - v| <= eps / (1 - eps) * |y| := by
  unfold RelErrorBound at h
  have h2 : 0 < 1 - eps := by linarith
  have hv : |v| <= |y| / (1 - eps) := by
    rw [le_div_iff₀ h2]
    have h3 := abs_sub_abs_le_abs_sub v y
    rw [abs_sub_comm v y] at h3
    linarith
  calc |y - v| <= eps * |v| := h
    _ <= eps * (|y| / (1 - eps)) := mul_le_mul_of_nonneg_left hv h0
    _ = eps / (1 - eps) * |y| := by ring

/-- Proves `DoubleDoubleErrorDomains`. -/
public theorem doubleDoubleErrorDomains : DoubleDoubleErrorDomains := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := error_constants
  refine ⟨⟨h1, h2, h3, h4, h5, rfl, rfl⟩, domain_operands, sub_iff_add,
    fun f eps => ⟨add_domain_end f eps, mul_domain_end f eps, mul_accuracy_end f eps⟩,
    fun eps => ⟨(reject_constant_methods eps).1, fun f => ⟨⟨fun h => ?_, fun h => ?_⟩,
      fun h => ?_, fun h => ?_⟩, (reject_constant_methods eps).2⟩,
    fun zero hz => hz ▸ constant_zero, fun P hP => reject_high_parts hP,
    fun y v eps => relErrorBound_enclose⟩
  . have ht := pow_standard (w := 0x4000000000000000#64) (k := 1) (by decide)
    obtain ⟨z, hz, -⟩ := (h _ _ _ _ ht ht).1 _ (answerAt_self _ _ _ _)
    exact not_standard_two_two z hz
  . have ht := pow_standard (w := 0x4000000000000000#64) (k := 1) (by decide)
    obtain ⟨z, hz, -⟩ := (h _ _ _ _ ht ht).1 _ (answerAt_self _ _ _ _)
    exact not_standard_two_two z hz
  . obtain ⟨z, hz, -⟩ := (h _ _ _ _ one_standard zero_standard).1 _ (answerAt_self _ _ _ _)
    exact not_standard_neg_zero z hz
  . obtain ⟨z, hz, -⟩ := (h _ _ _ _ one_standard one_standard).1 _ (answerAt_self _ _ _ _)
    exact not_standard_neg_zero z hz

end Kalyx.Proofs.Binary64.DoubleDouble
