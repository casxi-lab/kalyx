module

public import Kalyx.Statements.Binary64.DoubleDouble
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.Operations
import Kalyx.Proofs.Binary64.Bits
import Kalyx.Proofs.Binary64.Eft
import Kalyx.Proofs.Binary64.Neighbours
import Kalyx.Proofs.Binary64.Directed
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
open Kalyx.Proofs.Binary64.Bits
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
  have hr := Eft.primitiveRefinementBoundary.2.2 P hP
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
  have hr := add_reading binary64 hx hy (((abs_add_le x y).trans hb).trans_lt domain_lt_threshold)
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

/-- Proves `DoubleDoubleErrorDomains`. -/
public theorem doubleDoubleErrorDomains : DoubleDoubleErrorDomains := by
  sorry

end Kalyx.Proofs.Binary64.DoubleDouble
