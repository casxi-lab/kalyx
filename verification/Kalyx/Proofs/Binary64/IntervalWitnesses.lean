module

public import Kalyx.Statements.Binary64.IntervalWitnesses
import Kalyx.Proofs.Binary64.Bits
import Kalyx.Proofs.Binary64.Directed
import Kalyx.Proofs.Binary64.ExtendedIntervals
import Kalyx.Proofs.Binary64.ExtendedReals
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.Interval
import Kalyx.Proofs.Binary64.Neighbours
import Kalyx.Proofs.Binary64.Operations
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalars: proofs for concrete neighbours, directed roundings and intervals

Proves `IntervalWitnesses` of `Kalyx.Statements.Binary64.IntervalWitnesses` by
exact arithmetic. A pattern is read by its fields, which the kernel computes, and
a rounded result is found from the multiples of the quantum around the exact one
(`nearest_of_between`).
-/

namespace Kalyx.Proofs.Binary64.IntervalWitnesses

open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64
open Kalyx.Proofs.Binary64.Bits
open Kalyx.Proofs.Binary64.ExtendedIntervals
open Kalyx.Proofs.Binary64.ExtendedReals
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.Operations

/-! ## Values of patterns -/

/-- The value of a normal pattern from its fields. -/
private theorem normal_reading (w : BitVec 64) (s : Bool) (e f : Nat) (hs : signBit w = s)
    (he : expField w = e) (hf : fracField w = f) (h1 : e < 2047) (h2 : Ne e 0) :
    (ofBits w).toReal = some ((if s then -1 else 1) *
      (((2 ^ 52 + f : Nat) : Real) * (2 : Real) ^ ((e : Int) - 1075))) := by
  rw [ofBits_toReal w (he ▸ h1), hs, he, hf]
  cases s <;> simp [fieldValue, h2]

private theorem one_reading : (ofBits 0x3ff0000000000000#64).toReal = some 1 := by
  rw [normal_reading _ false 1023 0 (by decide) (by decide) (by decide) (by decide) (by decide)]
  norm_num

private theorem one_datum : ofBits 0x3ff0000000000000#64 = .finite 1 (one_mem _) one_ne_zero :=
  eq_of_toReal one_reading rfl one_ne_zero

private theorem below_one_reading :
    (ofBits 0x3fefffffffffffff#64).toReal = some (1 - (2 : Real) ^ (-53 : Int)) := by
  rw [normal_reading _ false 1022 (2 ^ 52 - 1) (by decide) (by decide) (by decide) (by decide)
    (by decide)]
  norm_num

private theorem tiny_reading (s : Bool) :
    (ofBits (if s then 0x8000000000000001#64 else 0x0000000000000001#64)).toReal =
      some ((if s then -1 else 1) * (2 : Real) ^ (-1074 : Int)) := by
  cases s
  . rw [ofBits_toReal _ (by decide), show expField (if false then _ else _) = 0 by decide,
      show fracField (if false then _ else _) = 1 by decide,
      show signBit (if false then _ else _) = false by decide]
    simp [fieldValue]
  . rw [ofBits_toReal _ (by decide), show expField (if true then _ else _) = 0 by decide,
      show fracField (if true then _ else _) = 1 by decide,
      show signBit (if true then _ else _) = true by decide]
    simp [fieldValue]

/-- The scale of the largest binade: `maxFinite` and the threshold of rounding to
nearest, as multiples of `2 ^ 970`. -/
private theorem scale :
    (2 : Real) ^ (971 : Int) = 2 * (2 : Real) ^ (970 : Int) /\
      binary64.maxFinite = (2 ^ 54 - 2) * (2 : Real) ^ (970 : Int) /\
      binary64.threshold = (2 ^ 54 - 1) * (2 : Real) ^ (970 : Int) /\
      1 < (2 : Real) ^ (970 : Int) := by
  have h1 : (2 : Real) ^ (971 : Int) = 2 * (2 : Real) ^ (970 : Int) := by
    rw [show (971 : Int) = 1 + 970 by norm_num, two_zpow_add]
    norm_num
  have h2 : binary64.maxFinite = (2 ^ 54 - 2) * (2 : Real) ^ (970 : Int) := by
    change (2 ^ 53 - 1) * (2 : Real) ^ (971 : Int) = _
    rw [h1]
    ring
  refine And.intro h1 (And.intro h2 (And.intro ?_ ?_))
  . change binary64.maxFinite + (2 : Real) ^ (970 : Int) = _
    rw [h2]
    ring
  . have h3 := two_zpow_le_two_zpow (show (1 : Int) <= 970 by norm_num)
    rw [zpow_one] at h3
    exact one_lt_two.trans_le h3

/-- The four patterns of the sum in the one-step corner, as multiples of
`2 ^ 970`. -/
private theorem corner_readings :
    (ofBits 0xfca8000000000000#64).toReal = some (-3 * (2 : Real) ^ (970 : Int)) /\
    (ofBits 0x7fefffffffffffff#64).toReal = some ((2 ^ 54 - 2) * (2 : Real) ^ (970 : Int)) /\
    (ofBits 0x7feffffffffffffe#64).toReal = some ((2 ^ 54 - 4) * (2 : Real) ^ (970 : Int)) /\
    (ofBits 0x7feffffffffffffd#64).toReal = some ((2 ^ 54 - 6) * (2 : Real) ^ (970 : Int)) := by
  have h1 : (2 : Real) ^ (970 : Int) = (2 : Real) ^ (919 : Int) * 2 ^ 51 := by
    rw [show (970 : Int) = 919 + 51 by norm_num, two_zpow_add]
    norm_num
  have h2 : forall (w : BitVec 64) (f : Nat), signBit w = false -> expField w = 2046 ->
      fracField w = f -> (ofBits w).toReal = some
        (2 * ((2 ^ 52 + f : Nat) : Real) * (2 : Real) ^ (970 : Int)) := by
    intro w f hs he hf
    rw [normal_reading w false 2046 f hs he hf (by norm_num) (by norm_num)]
    refine congrArg some ?_
    have h3 : ((2046 : Nat) : Int) - 1075 = 971 := by norm_num
    rw [h3, scale.1]
    simp only [Bool.false_eq_true, ite_false]
    ring
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . rw [normal_reading _ true 1994 (2 ^ 51) (by decide) (by decide) (by decide) (by decide)
      (by decide), h1]
    refine congrArg some ?_
    have h3 : ((1994 : Nat) : Int) - 1075 = 919 := by norm_num
    rw [h3]
    simp only [ite_true]
    push_cast
    ring
  . rw [h2 _ (2 ^ 52 - 1) (by decide) (by decide) (by decide)]
    norm_num
  . rw [h2 _ (2 ^ 52 - 2) (by decide) (by decide) (by decide)]
    norm_num
  . rw [h2 _ (2 ^ 52 - 3) (by decide) (by decide) (by decide)]
    norm_num

/-! ## Rounded results as patterns -/

/-- The datum of a finite rounding to nearest. -/
private theorem round_nearest_eq {x : Real} (h0 : Ne x 0) (h1 : -binary64.threshold < x)
    (h2 : x < binary64.threshold) :
    binary64.round .nearestEven x =
      binary64.ofValue (open Classical in decide (x < 0)) (binary64.nearest x) := by
  simp only [Format.round, h0, not_le.2 h1, not_le.2 h2, ite_false]

/-- The pattern of a finite rounding to nearest that is not zero. -/
private theorem round_nearest_pattern {w : BitVec 64} {x v : Real} (h1 : -binary64.threshold < x)
    (h2 : x < binary64.threshold) (hx : Ne x 0) (h : binary64.nearest x = v)
    (hw : (ofBits w).toReal = some v) (hv : Ne v 0) : binary64.round .nearestEven x = ofBits w := by
  refine eq_of_toReal ?_ hw hv
  rw [round_nearest_eq hx h1 h2, <- h]
  exact ofValue_toReal binary64 (nearest_mem binary64 x) _

/-- A rounding to nearest that underflows keeps the sign of the real. -/
private theorem round_nearest_zero {x : Real} (h1 : -binary64.threshold < x)
    (h2 : x < binary64.threshold) (hx : Ne x 0) (h : binary64.nearest x = 0) :
    binary64.round .nearestEven x = .zero (open Classical in decide (x < 0)) := by
  rw [round_nearest_eq hx h1 h2, h, Format.ofValue, dite_eq_left (zero_mem binary64),
    dite_eq_left rfl]

private theorem eq_pattern {v w : BitVec 64} {d : Fp binary64} (hv : ofBits v = d)
    (hw : ofBits w = d) (hd : Ne d .nan) : v = w :=
  ofBits_injective_of_ne_nan (hv.trans hw.symm) (hw ▸ hd)

private theorem zero_pattern (s : Bool) : ofBits (zeroBits s) = .zero s :=
  (ofBits_zero_iff _ s).2 (by cases s <;> decide)

private theorem inf_pattern (s : Bool) : ofBits (infBits s) = .inf s :=
  (ofBits_inf_iff _ s).2 (by cases s <;> decide)

/-! ## A product residual that underflows -/

/-- Below half the smallest positive value a rounding to nearest is zero, and
between this half and the value it is the value. -/
private theorem nearest_subnormal {x : Real} (h0 : 0 < x) (h1 : x <= (2 : Real) ^ (-1074 : Int)) :
    (x < (2 : Real) ^ (-1074 : Int) / 2 -> binary64.nearest x = 0) /\
      ((2 : Real) ^ (-1074 : Int) / 2 < x -> binary64.nearest x = (2 : Real) ^ (-1074 : Int)) :=
  ((Directed.directedRoundingFromNearest.2.2.2.2.1 binary64 x).2 h0 h1).2

private theorem product_witness {P : Primitives} (hP : P.Refines) :
    P.mul 0x3fefffffffffffff#64 0x0000000000000001#64 = 0x0000000000000001#64 /\
      P.fma 0x3fefffffffffffff#64 0x0000000000000001#64 0x8000000000000001#64 = zeroBits true /\
      P.directedMul 0x3fefffffffffffff#64 0x0000000000000001#64 =
        (zeroBits false, 0x0000000000000001#64) := by
  have ha := below_one_reading
  have hb : (ofBits 0x0000000000000001#64).toReal = some ((2 : Real) ^ (-1074 : Int)) := by
    simpa using tiny_reading false
  have hc : (ofBits 0x8000000000000001#64).toReal = some (-(2 : Real) ^ (-1074 : Int)) := by
    simpa using tiny_reading true
  have hd := toReal_neg ha
  rw [<- ofBits_neg] at hd
  have hq : (0 : Real) < (2 : Real) ^ (-1074 : Int) := zpow_pos (by norm_num) _
  have hq1 : (2 : Real) ^ (-1074 : Int) < 1 :=
    (two_zpow_le_two_zpow (show (-1074 : Int) <= -1 by norm_num)).trans_lt (by norm_num)
  have hT : 1 < binary64.threshold := by
    have h1 := scale.2.2.2
    rw [scale.2.2.1]
    generalize (2 : Real) ^ (970 : Int) = t at h1
    linarith
  have hn := fun x : Real => nearest_subnormal (x := x)
  rw [show (2 : Real) ^ (-53 : Int) = 1 / 9007199254740992 by norm_num] at ha hd
  generalize (2 : Real) ^ (-1074 : Int) = q at hq hq1 hb hc hn
  have h1 : P.mul 0x3fefffffffffffff#64 0x0000000000000001#64 = 0x0000000000000001#64 := by
    refine ofBits_injective_of_ne_nan ?_ (fun h => by simp [h, Fp.toReal] at hb)
    rw [hP.2.2.1, mul_eq_round binary64 .nearestEven ha hb (by linarith)]
    exact round_nearest_pattern (by linarith) (by linarith) (by linarith)
      ((hn _ (by linarith) (by linarith)).2 (by linarith)) hb hq.ne'
  have h2 : binary64.nearest (1 / 9007199254740992 * q) = 0 :=
    (hn _ (by linarith) (by linarith)).1 (by linarith)
  have h3 : P.fma 0x3fefffffffffffff#64 0x0000000000000001#64 0x8000000000000001#64 =
      zeroBits true := by
    refine eq_pattern ?_ (zero_pattern true) (by simp)
    have h4 : (1 - 1 / 9007199254740992) * q + -q = -(1 / 9007199254740992 * q) := by ring
    rw [hP.2.2.2.2.2, fma_eq_round binary64 .nearestEven ha hb hc (by linarith), h4,
      round_nearest_zero (by linarith) (by linarith) (by linarith)
        (by rw [nearest_neg, h2, neg_zero]), decide_eq_true (by linarith)]
  have h4 : P.fma (negateBits 0x3fefffffffffffff#64) 0x0000000000000001#64 0x0000000000000001#64 =
      zeroBits false := by
    refine eq_pattern ?_ (zero_pattern false) (by simp)
    have h5 : -(1 - 1 / 9007199254740992) * q + q = 1 / 9007199254740992 * q := by ring
    rw [hP.2.2.2.2.2, fma_eq_round binary64 .nearestEven hd hb hb (by linarith), h5,
      round_nearest_zero (by linarith) (by linarith) (by linarith) h2,
      decide_eq_false (by linarith)]
  refine And.intro h1 (And.intro h3 ?_)
  unfold Primitives.directedMul
  simp only [h1, show negateBits 0x0000000000000001#64 = 0x8000000000000001#64 by decide, h3, h4]
  decide

/-! ## The operands that the directed pairs leave out -/

private theorem excluded_witness {P : Primitives} (hP : P.Refines) :
    P.directedSqrt (zeroBits true) = (0x8000000000000001#64, zeroBits true) /\
      P.directedDiv 0x3ff0000000000000#64 (zeroBits false) =
        (0x7fefffffffffffff#64, infBits false) /\
      binary64.div .down (ofBits 0x3ff0000000000000#64) (.zero false) = .inf false := by
  have h1 : P.sqrt (zeroBits true) = zeroBits true := by
    refine eq_pattern ?_ (zero_pattern true) (by simp)
    rw [hP.2.2.2.2.1, zero_pattern]
    simp [Format.sqrt, Fp.exact, Exact.sqrt, Format.deliver]
  have h2 : P.fma (negateBits (zeroBits true)) (zeroBits true) (zeroBits true) = zeroBits true := by
    refine eq_pattern ?_ (zero_pattern true) (by simp)
    rw [hP.2.2.2.2.2, ofBits_neg, zero_pattern]
    simp [Format.fma, Fp.neg, Fp.exact, Exact.mul, Exact.add, Exact.zeroSign, Format.deliver]
  have h3 : P.fma (zeroBits true) (zeroBits true) (negateBits (zeroBits true)) =
      zeroBits false := by
    refine eq_pattern ?_ (zero_pattern false) (by simp)
    rw [hP.2.2.2.2.2, ofBits_neg, zero_pattern]
    simp [Format.fma, Fp.neg, Fp.exact, Exact.mul, Exact.add, Exact.zeroSign, Format.deliver]
  have h4 : forall m : Mode, binary64.div m (ofBits 0x3ff0000000000000#64) (.zero false) =
      .inf false := by
    intro m
    rw [one_datum]
    simp [Format.div, Fp.exact, Exact.div, Format.deliver]
  have h5 : P.div 0x3ff0000000000000#64 (zeroBits false) = infBits false := by
    refine eq_pattern ?_ (inf_pattern false) (by simp)
    rw [hP.2.2.2.1, zero_pattern, h4]
  refine And.intro ?_ (And.intro ?_ (h4 .down))
  . unfold Primitives.directedSqrt
    simp only [h1, h2, h3]
    decide
  . unfold Primitives.directedDiv
    simp only [show signBit (zeroBits false) = false by decide, Bool.false_eq_true, ite_false, h5,
      show isFiniteBits 0x3ff0000000000000#64 = true by decide,
      show isFiniteBits (zeroBits false) = true by decide,
      show isInfiniteBits (infBits false) = true by decide, Bool.not_true, Bool.or_self, ite_true]
    decide

/-! ## The one-step corner of a sum -/

/-- The exact sum in the corner lies halfway between two values, `5 * 2 ^ 970`
below `2 ^ 1024`. -/
private theorem corner_rounding :
    binary64.down ((2 ^ 54 - 5) * (2 : Real) ^ (970 : Int)) = (2 ^ 54 - 6) * 2 ^ (970 : Int) /\
      binary64.up ((2 ^ 54 - 5) * (2 : Real) ^ (970 : Int)) = (2 ^ 54 - 4) * 2 ^ (970 : Int) /\
      binary64.nearest ((2 ^ 54 - 5) * (2 : Real) ^ (970 : Int)) =
        (2 ^ 54 - 4) * 2 ^ (970 : Int) := by
  have hq : (2 : Real) ^ ((1023 : Int) - ((binary64.p : Int) - 1)) =
      2 * (2 : Real) ^ (970 : Int) := by
    rw [<- scale.1]
    norm_num [binary64]
  have h1 : (2 : Real) ^ (1023 : Int) = 2 ^ 53 * (2 : Real) ^ (970 : Int) := by
    rw [show (1023 : Int) = 53 + 970 by norm_num, two_zpow_add]
    norm_num
  have h2 : (2 : Real) ^ ((1023 : Int) + 1) = 2 ^ 54 * (2 : Real) ^ (970 : Int) := by
    rw [show (1023 : Int) + 1 = 54 + 970 by norm_num, two_zpow_add]
    norm_num
  have hbetween := nearest_of_between binary64 (x := (2 ^ 54 - 5) * (2 : Real) ^ (970 : Int))
    (k := 1023) (N := 2 ^ 53 - 3)
  have hlog := log_eq_of_bounds (r := (2 ^ 54 - 5) * (2 : Real) ^ (970 : Int)) (k := 1023)
  have hulp : (2 : Real) ^ ((max 1023 binary64.emin) - ((binary64.p : Int) - 1)) =
      2 * (2 : Real) ^ (970 : Int) := by
    rw [<- scale.1]
    norm_num [binary64]
  have hd := toReal_mem corner_readings.2.2.2
  have hu := toReal_mem corner_readings.2.2.1
  have ht := scale.2.2.2
  have hexp := quantumExp_of_ne_zero binary64 (x := (2 ^ 54 - 5) * (2 : Real) ^ (970 : Int))
  rw [hq, h1] at hbetween
  rw [h1, h2] at hlog
  generalize (2 : Real) ^ (970 : Int) = t at *
  have e1 : ((2 ^ 53 - 3 : Int) : Real) * (2 * t) = (2 ^ 54 - 6) * t := by push_cast; ring
  have e2 : (((2 ^ 53 - 3 : Int) : Real) + 1) * (2 * t) = (2 ^ 54 - 4) * t := by push_cast; ring
  rw [e1, e2] at hbetween
  have h3 := hbetween (by linarith only [ht]) hd hu (by linarith only [ht]) (by linarith only [ht])
  refine And.intro h3.1 (And.intro h3.2.1 (h3.2.2.trans ?_))
  have hpos : 0 < (2 ^ 54 - 5) * t := by linarith only [ht]
  have h4 : binary64.ulp ((2 ^ 54 - 5) * t) = 2 * t := by
    rw [Format.ulp, hexp hpos.ne', abs_of_pos hpos, hlog (by linarith only [ht])
      (by linarith only [ht]), hulp]
  have h5 : Int.floor ((2 ^ 54 - 5) * t / binary64.ulp ((2 ^ 54 - 5) * t)) = 2 ^ 53 - 3 := by
    have h6 : (2 ^ 54 - 5) * t / (2 * t) = (2 ^ 54 - 5) / 2 := by
      have h7 : Ne t 0 := by linarith only [ht]
      field_simp
    rw [h4, h6, Int.floor_eq_iff]
    push_cast
    norm_num
  unfold Format.choose
  rw [ite_eq_right (by linarith only [ht]), ite_eq_right (by linarith only [ht]), h5,
    ite_eq_right (by decide)]

/-- A finite datum less an infinity. -/
private theorem sub_inf {a : Fp binary64} {x : Real} (ha : a.toReal = some x) (n : Bool) :
    binary64.sub .nearestEven a (.inf n) = .inf !n := by
  rw [Format.sub, Format.add, exact_of_toReal ha]
  rfl

private theorem corner_witness {P : Primitives} (hP : P.Refines) :
    P.sumCorner 0xfca8000000000000#64 0x7fefffffffffffff#64 = true /\
      P.directedAdd 0xfca8000000000000#64 0x7fefffffffffffff#64 =
        (0x7feffffffffffffd#64, 0x7fefffffffffffff#64) /\
      binary64.add .down (ofBits 0xfca8000000000000#64) (ofBits 0x7fefffffffffffff#64) =
        ofBits 0x7feffffffffffffd#64 /\
      binary64.add .up (ofBits 0xfca8000000000000#64) (ofBits 0x7fefffffffffffff#64) =
        ofBits 0x7feffffffffffffe#64 := by
  have hr := corner_readings
  have hx := corner_rounding
  have hs := scale.2
  have hover := round_nearest_overflow binary64 (le_refl binary64.threshold)
  rw [hs.2.1] at hover
  have hdn := round_down_toReal binary64 (x := (2 ^ 54 - 5) * (2 : Real) ^ (970 : Int))
  have hup := round_up_toReal binary64 (x := (2 ^ 54 - 5) * (2 : Real) ^ (970 : Int))
  have hnear := fun (w : BitVec 64) (v : Real) => round_nearest_pattern (w := w) (v := v)
    (x := (2 ^ 54 - 5) * (2 : Real) ^ (970 : Int))
  rw [hx.1] at hdn
  rw [hx.2.1] at hup
  rw [hs.1] at hdn hup
  rw [hs.2.1] at hnear
  have hn := hx.2.2
  have ht := hs.2.2
  generalize (2 : Real) ^ (970 : Int) = t at *
  have hsum : -3 * t + (2 ^ 54 - 2) * t = (2 ^ 54 - 5) * t := by ring
  have h1 : forall m : Mode, binary64.add m (ofBits 0xfca8000000000000#64)
      (ofBits 0x7fefffffffffffff#64) = binary64.round m ((2 ^ 54 - 5) * t) := by
    intro m
    rw [add_eq_round binary64 m hr.1 hr.2.1 (by rw [hsum]; linarith only [ht]), hsum]
  have h2 : P.add 0xfca8000000000000#64 0x7fefffffffffffff#64 = 0x7feffffffffffffe#64 := by
    refine ofBits_injective_of_ne_nan ?_ (fun h => by simp [h, Fp.toReal] at hr)
    rw [hP.1, h1]
    exact hnear _ _ (by linarith only [ht]) (by linarith only [ht]) (by linarith only [ht]) hn
      hr.2.2.1 (by linarith only [ht])
  have h3 : P.sub 0x7feffffffffffffe#64 0xfca8000000000000#64 = infBits false := by
    refine eq_pattern ?_ (inf_pattern false) (by simp)
    have h4 : (2 ^ 54 - 4) * t + -(-3 * t) = (2 ^ 54 - 1) * t := by ring
    rw [hP.2.1, Format.sub, add_eq_round binary64 .nearestEven hr.2.2.1 (toReal_neg hr.1)
      (by rw [h4]; linarith only [ht]), h4, hover.1]
  have h4 : forall (w : BitVec 64) (x : Real) (n : Bool), (ofBits w).toReal = some x ->
      P.sub w (infBits n) = infBits !n := by
    intro w x n hw
    refine eq_pattern ?_ (inf_pattern !n) (by simp)
    rw [hP.2.1, inf_pattern, sub_inf hw]
  have h5 : isFiniteBits (P.add (infBits false) (infBits true)) = false := by
    rw [<- Bool.not_eq_true, isFiniteBits_iff, hP.1, inf_pattern, inf_pattern]
    simp [Format.add, Fp.exact, Exact.add, Format.deliver, Fp.toReal]
  have h6 : P.twoSum 0xfca8000000000000#64 0x7fefffffffffffff#64 =
      (0x7feffffffffffffe#64, P.add (infBits false) (infBits true)) := by
    unfold Primitives.twoSum
    simp only [h2, h3, h4 _ _ false hr.2.2.1, h4 _ _ false hr.2.1, Bool.not_false,
      h4 _ _ true hr.1, Bool.not_true]
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . unfold Primitives.sumCorner
    rw [h2, h6, h5]
    decide
  . unfold Primitives.directedAdd
    simp only [h6, h5, show isFiniteBits 0xfca8000000000000#64 = true by decide,
      show isFiniteBits 0x7fefffffffffffff#64 = true by decide,
      show isInfiniteBits 0x7feffffffffffffe#64 = false by decide, Bool.not_true, Bool.or_self,
      Bool.false_eq_true, Bool.not_false, ite_false, ite_true]
    decide
  . exact (h1 .down).trans (eq_of_toReal (hdn (by linarith only [ht])) hr.2.2.2
      (by linarith only [ht]))
  . exact (h1 .up).trans (eq_of_toReal (hup (by linarith only [ht])) hr.2.2.1
      (by linarith only [ht]))

/-! ## Roundings, neighbours and the public boundary -/

private theorem small_mem (n : Int) (h : |n| <= 2 ^ 53 - 1) : binary64.repr (n : Real) :=
  int_mem binary64 n h

private theorem four_le_maxFinite : 4 <= binary64.maxFinite := by
  exact_mod_cast le_maxFinite binary64 (small_mem 4 (by norm_num))

private theorem maxFinite_lt_1024 : binary64.maxFinite < (2 : Real) ^ (1024 : Int) :=
  maxFinite_lt binary64

private theorem rounding_witness :
    (binary64.round .down (1 + (2 : Real) ^ (-53 : Int))).toReal = some 1 /\
      (binary64.round .up (1 + (2 : Real) ^ (-53 : Int))).toReal =
        some (1 + (2 : Real) ^ (-52 : Int)) /\
      binary64.round .up ((2 : Real) ^ (1024 : Int)) = .inf false /\
      binary64.up ((2 : Real) ^ (1024 : Int)) = 0 /\
      Not (binary64.repr (binary64.maxFinite + binary64.ulp binary64.maxFinite)) /\
      binary64.repr (1 + binary64.ulp 1) := by
  have h4 := four_le_maxFinite
  have h1 : (2 : Real) ^ (-53 : Int) = 1 / 9007199254740992 := by norm_num
  have h2 := neighbours_one_add_half_ulp
  have hup : 1 + (2 : Real) ^ (-53 : Int) <= binary64.maxFinite := by rw [h1]; linarith
  have hulp : binary64.ulp 1 = (2 : Real) ^ (-52 : Int) := by
    have hlog : Int.log 2 |(1 : Real)| = 0 := log_eq_of_bounds (by norm_num) (by norm_num)
    rw [Format.ulp, quantumExp_of_ne_zero binary64 one_ne_zero, hlog]
    norm_num [binary64]
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro
    (up_of_maxFinite_lt binary64 maxFinite_lt_1024) (And.intro (fun h => ?_) ?_))))
  . rw [round_down_toReal binary64 (by rw [h1]; linarith), h2.1]
  . rw [round_up_toReal binary64 hup, h2.2.1]
  . have h3 : Ne ((2 : Real) ^ (1024 : Int)) 0 := (zpow_pos (by norm_num) _).ne'
    simp only [Format.round, h3, maxFinite_lt_1024, ite_false, ite_true]
  . have h3 := le_maxFinite binary64 h
    linarith [ulp_pos binary64 binary64.maxFinite]
  . rw [hulp, <- h2.2.1]
    exact up_mem binary64 hup

private theorem neighbour_witness :
    (ofBits 0x3ff0000000000000#64).succ = ofBits 0x3ff0000000000001#64 /\
      (ofBits 0x3ff0000000000001#64).toReal = some (1 + (2 : Real) ^ (-52 : Int)) /\
      (ofBits 0x8000000000000001#64).succ = .zero true /\
      (ofBits 0x7fefffffffffffff#64).succ = .inf false := by
  have h : forall v w : BitVec 64, nextUpBits v = w -> (ofBits v).succ = ofBits w :=
    fun v w hw => hw ▸ (Neighbours.neighbourSteps.2.2.2.2.2.2.2.2 v).1.symm
  refine And.intro (h _ _ (by decide)) (And.intro ?_ (And.intro
    ((h _ (zeroBits true) (by decide)).trans (zero_pattern true))
    ((h _ (infBits false) (by decide)).trans (inf_pattern false))))
  rw [normal_reading _ false 1023 1 (by decide) (by decide) (by decide) (by decide) (by decide)]
  norm_num

private theorem public_witness :
    binary64.publicApply (binary64.add .nearestEven) .nan (binary64.ofValue false 1) =
        .error .outsideDomain /\
      binary64.publicApply (binary64.add .nearestEven)
          (binary64.ofValue false binary64.maxFinite) (binary64.ofValue false binary64.maxFinite) =
        .ok .nonFinite /\
      binary64.publicApply (binary64.add .nearestEven) (binary64.ofValue false 1)
        (binary64.ofValue false 1) = .ok (.value 2) := by
  have hM := ofValue_toReal binary64 (maxFinite_mem binary64) false
  have h1 := ofValue_toReal binary64 (one_mem binary64) false
  have h2 : binary64.threshold <= binary64.maxFinite + binary64.maxFinite := by
    have ht := scale.2.2.2
    rw [scale.2.1, scale.2.2.1]
    generalize (2 : Real) ^ (970 : Int) = t at *
    linarith
  have h3 : Ne (binary64.maxFinite + binary64.maxFinite) 0 := by
    linarith [maxFinite_pos binary64]
  have h4 : (binary64.add .nearestEven (binary64.ofValue false 1)
      (binary64.ofValue false 1)).toReal = some 2 := by
    rw [add_toReal binary64 .nearestEven h1 h1
      (by exact_mod_cast small_mem 2 (by norm_num)), one_add_one_eq_two]
  refine And.intro rfl (And.intro ?_ ?_)
  . simp only [Format.publicApply, Format.publicInput, hM, Format.publicResult,
      add_eq_round binary64 .nearestEven hM hM h3, (round_nearest_overflow binary64 h2).1]
    rfl
  . simp only [Format.publicApply, Format.publicInput, h1, Format.publicResult, h4]

/-! ## Intervals with real endpoints -/

private theorem down_third :
    binary64.down (1 / 3) = 6004799503160661 / 18014398509481984 := by
  have hq : (2 : Real) ^ ((-2 : Int) - ((binary64.p : Int) - 1)) = 1 / 18014398509481984 := by
    norm_num [binary64]
  have hrepr : forall n : Int, |n| <= 2 ^ 53 - 1 ->
      binary64.repr ((n : Real) * (1 / 18014398509481984)) := fun n hn =>
    (mem_repr_iff binary64).2 (Exists.intro n (Exists.intro (-54) (And.intro hn
      (And.intro (by norm_num [Format.qmin, binary64])
        (And.intro (by norm_num [Format.qmax, binary64]) (by norm_num))))))
  have h := nearest_of_between binary64 (x := 1 / 3) (k := -2) (N := 6004799503160661)
  rw [hq] at h
  have h1 := (h (by norm_num) (hrepr _ (by norm_num))
    (by exact_mod_cast hrepr 6004799503160662 (by norm_num)) (by norm_num) (by norm_num)).1
  rw [h1]
  norm_num

/-- Beyond the finite range `down` stays at `maxFinite`. -/
private theorem down_large {x : Real} (h : binary64.maxFinite <= x) :
    binary64.down x = binary64.maxFinite :=
  le_antisymm (down_le_of_forall binary64 (by linarith [maxFinite_pos binary64])
    fun _ hf _ => le_maxFinite binary64 hf) (le_down binary64 (maxFinite_mem binary64) h)

private theorem inv_tiny :
    ((2 : Real) ^ (-1074 : Int))⁻¹ = (2 : Real) ^ (1074 : Int) /\
      binary64.maxFinite < (2 : Real) ^ (1074 : Int) :=
  And.intro (by rw [<- zpow_neg, neg_neg])
    (maxFinite_lt_1024.trans_le (two_zpow_le_two_zpow (by norm_num)))

private theorem bounded_witness :
    Interval.add binary64.directed (Interval.mk 1 2) (Interval.mk 3 4) = Interval.mk 4 6 /\
      Interval.add binary64.directed (Interval.mk 1 1)
          (Interval.mk ((2 : Real) ^ (-53 : Int)) ((2 : Real) ^ (-53 : Int))) =
        Interval.mk 1 (1 + (2 : Real) ^ (-52 : Int)) /\
      Interval.div binary64.directed (Interval.mk 3 3) (Interval.mk 3 3) =
        .value (Interval.mk 1 1) /\
      (forall K : Interval, Interval.recip binary64.directed (Interval.mk 3 3) = .value K ->
        (Interval.mul binary64.directed (Interval.mk 3 3) K).lo < 1) /\
      Interval.div binary64.directed (Interval.mk 1 1)
          (Interval.mk ((2 : Real) ^ (-1074 : Int)) ((2 : Real) ^ (-1074 : Int))) =
        .value (Interval.mk binary64.maxFinite 0) := by
  have hout := Interval.boundedIntervalOperations.2.2.2.2.1 binary64.directed
  have h4 : binary64.repr 4 := by exact_mod_cast small_mem 4 (by norm_num)
  have h6 : binary64.repr 6 := by exact_mod_cast small_mem 6 (by norm_num)
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro (fun K hK => ?_) ?_)))
  . simp only [Interval.add, Format.directed]
    rw [show (1 : Real) + 3 = 4 by norm_num, show (2 : Real) + 4 = 6 by norm_num,
      down_self binary64 h4, up_self binary64 h6]
  . simp only [Interval.add, Format.directed]
    rw [neighbours_one_add_half_ulp.1, neighbours_one_add_half_ulp.2.1]
  . refine ((hout _ _ _).2.2.2.2.2.1).2 (And.intro le_rfl (And.intro (Or.inl (by norm_num)) ?_))
    simp only [Interval.divLo, Interval.divHi, min_self, max_self, Format.directed]
    rw [show (3 : Real) / 3 = 1 by norm_num, down_self binary64 (one_mem _),
      up_self binary64 (one_mem _)]
  . have h1 := (((hout (Interval.mk 3 3) _ _).1).1 hK).2.2
    have h2 : Interval.mulLo (Interval.mk 3 3) K < 1 := by
      refine ((min_le_left _ _).trans (min_le_left _ _)).trans_lt ?_
      simp only [h1, Format.directed]
      rw [down_third]
      norm_num
    simp only [Interval.mul, Format.directed]
    by_cases h3 : -binary64.maxFinite <= Interval.mulLo (Interval.mk 3 3) K
    . exact (down_le binary64 h3).trans_lt h2
    . rw [down_of_lt_neg_maxFinite binary64 (not_le.1 h3)]
      exact one_pos
  . refine ((hout _ _ _).2.2.2.2.2.1).2 (And.intro le_rfl
      (And.intro (Or.inl (zpow_pos (by norm_num) _)) ?_))
    simp only [Interval.divLo, Interval.divHi, min_self, max_self, Format.directed]
    rw [one_div, inv_tiny.1, down_large inv_tiny.2.le, up_of_maxFinite_lt binary64 inv_tiny.2]

private theorem wide_witness :
    exists R : RoundingPair, R.Outward binary64 /\
      Interval.add R (Interval.mk 1 2) (Interval.mk 3 4) =
        Interval.mk (-binary64.maxFinite) binary64.maxFinite :=
  Exists.intro (RoundingPair.mk (fun _ => -binary64.maxFinite) (fun _ => binary64.maxFinite))
    (And.intro (And.intro (fun _ h => h) (fun _ h => h)) rfl)

/-! ## Unbounded intervals -/

private theorem extended_witness :
    let top : EReal := Top.top
    let bot : EReal := Bot.bot
    let most : EReal := (binary64.maxFinite : EReal)
    let least : EReal := (((2 : Real) ^ (-1074 : Int) : Real) : EReal)
    let R : RoundingPair := binary64.directed
    XInterval.add binary64 R (XInterval.mk most most) (XInterval.mk most most) =
        XInterval.mk most top /\
      XInterval.mul binary64 R (XInterval.mk 0 0) (XInterval.mk 1 top) = XInterval.mk 0 0 /\
      XInterval.div binary64 R (XInterval.mk 1 1) (XInterval.mk least least) =
        .value (XInterval.mk most top) /\
      XInterval.recip binary64 R (XInterval.mk least 1) = .value (XInterval.mk 1 top) /\
      XInterval.recip binary64 R (XInterval.mk 1 top) = .value (XInterval.mk 0 1) /\
      XInterval.recip binary64 R (XInterval.mk 0 top) = .undecided /\
      XInterval.recip binary64 R (XInterval.mk bot top) = .undecided /\
      XInterval.recip binary64 R (XInterval.mk 0 0) = .fault .divisionByZero /\
      XInterval.sqrt binary64 R (XInterval.mk 4 top) = .value (XInterval.mk 2 top) /\
      XInterval.sqrt binary64 R (XInterval.mk bot top) = .undecided /\
      XInterval.sqrt binary64 R (XInterval.mk bot (-1)) = .fault .outsideDomain := by
  intro top bot most least R
  have hM := maxFinite_pos binary64
  have hself : forall x : Real, binary64.repr x ->
      XInterval.rd binary64 R (x : EReal) = x /\ XInterval.ru binary64 R (x : EReal) = x := by
    intro x hx
    rw [rd_coe (neg_maxFinite_le binary64 hx), ru_coe (le_maxFinite binary64 hx)]
    exact And.intro (congrArg _ (down_self binary64 hx)) (congrArg _ (up_self binary64 hx))
  have hbig : forall x : Real, binary64.maxFinite < x ->
      XInterval.rd binary64 R (x : EReal) = most /\ XInterval.ru binary64 R (x : EReal) = top := by
    intro x hx
    rw [rd_coe (by linarith)]
    exact And.intro (congrArg _ (down_large hx.le)) (by simp [XInterval.ru, hx, top])
  have hone := hself 1 (one_mem _)
  have hzero := hself 0 (zero_mem _)
  have htwo := hself 2 (by exact_mod_cast small_mem 2 (by norm_num))
  have htop : XInterval.ru binary64 R top = top := by simp [XInterval.ru, top]
  rw [EReal.coe_one] at hone
  rw [EReal.coe_zero] at hzero
  have hinv := hbig _ inv_tiny.2
  have hleast : 0 < least := EReal.coe_pos.2 (zpow_pos (by norm_num) _)
  have hinv' : least⁻¹ = (((2 : Real) ^ (1074 : Int) : Real) : EReal) := by
    change (((2 : Real) ^ (-1074 : Int) : Real) : EReal)⁻¹ = _
    rw [<- EReal.coe_inv, inv_tiny.1]
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))))
  . have h := hbig (binary64.maxFinite + binary64.maxFinite) (by linarith)
    simp only [XInterval.add, XInterval.outward, most, <- EReal.coe_add, h.1, h.2]
  . simp [XInterval.mul, XInterval.mulRange, XInterval.outward, hzero.1, hzero.2]
  . rw [(div_eq binary64 R _ _).2.2 ((isZero_nonzero_iff _).2 (Or.inl hleast))]
    simp only [XInterval.divRange, min_self, max_self, one_div, hinv', XInterval.outward, hinv.1,
      hinv.2]
  . unfold XInterval.recip
    rw [(isZero_nonzero_iff _).2 (Or.inl hleast)]
    simp only [inv_one, hinv', XInterval.outward, hinv.2, hone.1]
  . unfold XInterval.recip
    rw [(isZero_nonzero_iff _).2 (Or.inl (EReal.coe_pos.2 one_pos))]
    simp only [inv_one, top, EReal.inv_top, XInterval.outward, hzero.1, hone.2]
  . unfold XInterval.recip
    rw [(isZero_undecided_iff _).2 (by simp [top])]
  . unfold XInterval.recip
    rw [(isZero_undecided_iff _).2 (by simp [top, bot])]
  . unfold XInterval.recip
    rw [(isZero_zero_iff _).2 (And.intro rfl rfl)]
  . have h4 : (4 : EReal) = ((4 : Real) : EReal) := rfl
    have h2 : Real.sqrt 4 = 2 := by
      rw [show (4 : Real) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h5 : (0 : EReal) <= 4 := by rw [h4]; exact EReal.coe_nonneg.2 (by norm_num)
    have hv : (XInterval.mk 4 top).Valid :=
      And.intro le_top (And.intro (h4 ▸ EReal.coe_ne_top 4) (by simp [top]))
    rw [(sqrt_valid binary64 R hv).2.2 h5]
    simp only [h4, sqrtEndpoint_coe, h2, top, sqrtEndpoint_top, XInterval.outward, htwo.1]
    exact congrArg _ (congrArg _ htop)
  . unfold XInterval.sqrt
    simp [top, bot]
  . unfold XInterval.sqrt
    rw [ite_eq_left]
    change (-1 : EReal) < 0
    exact EReal.coe_neg'.2 (by norm_num : (-1 : Real) < 0)

/-- Proves `IntervalWitnesses`. -/
public theorem intervalWitnesses : IntervalWitnesses :=
  And.intro rounding_witness (And.intro neighbour_witness (And.intro
    (fun _ hP => And.intro (product_witness hP) (And.intro (excluded_witness hP)
      (corner_witness hP)))
    (And.intro bounded_witness (And.intro wide_witness (And.intro extended_witness
      public_witness)))))

end Kalyx.Proofs.Binary64.IntervalWitnesses
