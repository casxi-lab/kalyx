module

public import Kalyx.Statements.Binary64.DoubleDoubleWitnesses
import Kalyx.Proofs.Binary64.Format
import Kalyx.Proofs.Binary64.Operations
import Kalyx.Proofs.Binary64.Bits
import Kalyx.Proofs.Binary64.Eft
import Kalyx.Proofs.Binary64.DirectedRounding
import Kalyx.Proofs.Binary64.PatternReadings
import Kalyx.Proofs.Binary64.DoubleDoubleParts
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalars: proofs for concrete double-double numbers

Proves `DoubleDoubleWitnesses` of
`Kalyx.Statements.Binary64.DoubleDoubleWitnesses`: a value that no datum has,
results with nonzero low parts, and the operands that show why the normal form
and the magnitude domains are what they are.
-/

namespace Kalyx.Proofs.Binary64.DoubleDoubleWitnesses

open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64
open Kalyx.Proofs.Binary64.Format
open Kalyx.Proofs.Binary64.Operations
open Kalyx.Proofs.Binary64.Bits
open Kalyx.Proofs.Binary64.Eft
open Kalyx.Proofs.Binary64.DirectedRounding
open Kalyx.Proofs.Binary64.PatternReadings
open Kalyx.Proofs.Binary64.DoubleDoubleParts

/-! ## The normal form -/

private theorem two_le_maxFinite : (2 : Real) <= binary64.maxFinite := by
  exact_mod_cast le_maxFinite binary64 (int_mem binary64 2 (by norm_num [binary64]))

/-- `(1, 2^-53)` is normalized and its value is not representable. -/
private theorem unrepresentable_value :
    (DD.mk 1 ((2 : Real) ^ (-53 : Int))).Normalized binary64 /\
      Not (binary64.repr (DD.mk 1 ((2 : Real) ^ (-53 : Int))).value) := by
  have hl := toReal_mem (pow_reading (w := 0x3ca0000000000000#64) (k := -53) (by decide))
  refine ⟨⟨one_mem binary64, hl, ?_, nearest_one_add_half_ulp⟩, fun h => ?_⟩
  . have h1 : |(1 : Real) + (2 : Real) ^ (-53 : Int)| <= 2 := by norm_num [abs_le]
    exact (h1.trans two_le_maxFinite).trans_lt (maxFinite_lt_threshold binary64)
  . have h1 := (nearest_self binary64 h).symm.trans nearest_one_add_half_ulp
    norm_num [DD.value] at h1

/-- The low part of `(2, -2^-52)` is half an ulp of the high part, and the value
is representable, so it rounds to itself. -/
private theorem half_ulp_not_normalized :
    |(DD.mk 2 (-(2 : Real) ^ (-52 : Int))).lo| <= binary64.ulp 2 / 2 /\
      Not ((DD.mk 2 (-(2 : Real) ^ (-52 : Int))).Normalized binary64) := by
  constructor
  . have hlog : Int.log 2 |(2 : Real)| = 1 := log_eq_of_bounds (by norm_num) (by norm_num)
    rw [Format.ulp, quantumExp_of_ne_zero binary64 (by norm_num), hlog]
    norm_num [binary64]
  . rintro ⟨-, -, -, h⟩
    have hm := toReal_mem (normal_reading (w := 0x3fffffffffffffff#64) (e := 1023)
      (f := 2 ^ 52 - 1) (by decide))
    have he : (DD.mk 2 (-(2 : Real) ^ (-52 : Int))).value =
        ((2 ^ 52 + (2 ^ 52 - 1) : Nat) : Real) * (2 : Real) ^ (((1023 : Nat) : Int) - 1075) := by
      norm_num [DD.value]
    rw [he, nearest_self binary64 hm] at h
    norm_num at h

/-! ## Results of the algorithms -/

/-- The normalization of parts with a representable nonzero sum stores the sum
with the low part `+0`. -/
private theorem ddNormalize_exact {P : Primitives} (hP : P.Refines) {h l w : BitVec 64}
    {x y : Real} (hx : (ofBits h).toReal = some x) (hy : (ofBits l).toReal = some y)
    (hw : (ofBits w).toReal = some (x + y)) (h0 : Ne (x + y) 0) :
    P.ddNormalize h l = some (.mk w 0x0000000000000000#64) := by
  have hr := (primitiveRefinementBoundary.2.2 P hP).2.2.2.2.2.2.2 h l
  obtain ⟨h1, h2, h3⟩ :=
    errorFreeTransformations.2.2.1 binary64 (ofBits h) (ofBits l) x y hx hy (toReal_mem hw)
  rw [<- hr.1] at h1
  rw [<- hr.2.1] at h2 h3
  have e1 : (P.twoSum h l).1 = w := eq_of_reading h1 hw h0
  have e2 : (P.twoSum h l).2 = zeroBits false :=
    ofBits_injective_of_ne_nan (h3.trans (ofBits_zeroBits false).symm)
      (by rw [ofBits_zeroBits]; simp)
  refine ddNormalize_eq_some.2 ⟨finite_of_reading h1, finite_of_reading h2, ?_⟩
  rw [e1, e2]
  rfl

/-- The normalization of the parts of a normalized pair without zeros returns
the pair: the first difference of `TwoSum` is zero and every later one is
exact. -/
private theorem ddNormalize_apart {P : Primitives} (hP : P.Refines) {h l : BitVec 64}
    {x y : Real} (hx : (ofBits h).toReal = some x) (hy : (ofBits l).toReal = some y)
    (hx0 : Ne x 0) (hy0 : Ne y 0) (hn : (DD.mk x y).Normalized binary64) :
    P.ddNormalize h l = some (.mk h l) := by
  have hsub : forall {v w : BitVec 64} {a b c : Real}, (ofBits v).toReal = some a ->
      (ofBits w).toReal = some b -> a - b = c -> binary64.repr c ->
      (ofBits (P.sub v w)).toReal = some c := by
    rintro v w a b c hv hw rfl hc
    rw [hP.2.1]
    exact sub_toReal binary64 _ hv hw hc
  have hz := zero_mem binary64
  have hs : (ofBits (P.add h l)).toReal = some x := by
    rw [hP.1, add_nearest_finite binary64 hx hy hn.2.2.1]
    exact congrArg some hn.2.2.2
  have hbb := hsub hs hx (sub_self x) hz
  have har := hsub hx (hsub hs hbb (sub_zero x) (toReal_mem hx)) (sub_self x) hz
  have hbr := hsub hy hbb (sub_zero y) (toReal_mem hy)
  have ht : (ofBits (P.twoSum h l).2).toReal = some y := by
    have ha := add_toReal binary64 .nearestEven har hbr (by rw [zero_add]; exact toReal_mem hy)
    rwa [<- hP.1, zero_add] at ha
  have e1 : (P.twoSum h l).1 = h := eq_of_reading hs hx hx0
  have e2 : (P.twoSum h l).2 = l := eq_of_reading ht hy hy0
  refine ddNormalize_eq_some.2 ⟨finite_of_reading hs, finite_of_reading ht, ?_⟩
  rw [e1, e2, canonicalLow, ite_eq_right fun hc => hy0 ((isZeroBits_of_reading hy).1 hc)]

private theorem finiteBits_of_reading {w : BitVec 64} {x : Real} (h : (ofBits w).toReal = some x) :
    finiteBits w = some w :=
  finiteBits_eq_some.2 ⟨finite_of_reading h, rfl⟩

private theorem two_reading : (ofBits 0x4000000000000000#64).toReal = some 2 := by
  simpa using pow_reading (w := 0x4000000000000000#64) (k := 1) (by decide)

/-- `(1, 2^-60) + (1, 2^-60) = (2, 2^-59)` and `(1, 2^-60) * (2, 0) = (2, 2^-59)`. -/
private theorem kept_low_parts {P : Primitives} (hP : P.Refines) :
    P.ddAdd (.mk 0x3ff0000000000000#64 0x3c30000000000000#64)
        (.mk 0x3ff0000000000000#64 0x3c30000000000000#64) =
      some (.mk 0x4000000000000000#64 0x3c40000000000000#64) /\
    P.ddMul (.mk 0x3ff0000000000000#64 0x3c30000000000000#64)
        (.mk 0x4000000000000000#64 0x0000000000000000#64) =
      some (.mk 0x4000000000000000#64 0x3c40000000000000#64) := by
  have h60 := pow_reading (w := 0x3c30000000000000#64) (k := -60) (by decide)
  have h59 := pow_reading (w := 0x3c40000000000000#64) (k := -59) (by decide)
  have hp := two_zpow_pos (-59)
  have hd : (2 : Real) ^ (-59 : Int) = 2 * (2 : Real) ^ (-60 : Int) := by norm_num
  have h2 := toReal_mem two_reading
  have hz : (ofBits 0x0000000000000000#64).toReal = some 0 := zero_reading
  have hv : P.ddNormalize 0x4000000000000000#64 0x3c40000000000000#64 =
      some (.mk 0x4000000000000000#64 0x3c40000000000000#64) := by
    refine ddNormalize_apart hP two_reading h59 two_ne_zero hp.ne' ?_
    simpa using normalized_pow_add (k := 1) (by norm_num) (by norm_num) (toReal_mem h59) hp
      (by norm_num)
  have hadd : forall {v : BitVec 64}, (ofBits v).toReal = some 0 ->
      P.add v 0x3c40000000000000#64 = 0x3c40000000000000#64 := by
    intro v h
    have ha := add_toReal binary64 .nearestEven h h59 (by rw [zero_add]; exact toReal_mem h59)
    rw [<- hP.1, zero_add] at ha
    exact eq_of_reading ha h59 hp.ne'
  constructor
  . have hs : P.ddNormalize 0x3ff0000000000000#64 0x3ff0000000000000#64 =
        some (.mk 0x4000000000000000#64 0x0000000000000000#64) :=
      ddNormalize_exact hP ofBits_one_toReal ofBits_one_toReal (by rw [two_reading]; norm_num)
        (by norm_num)
    have ht : P.ddNormalize 0x3c30000000000000#64 0x3c30000000000000#64 =
        some (.mk 0x3c40000000000000#64 0x0000000000000000#64) := by
      refine ddNormalize_exact hP h60 h60 ?_ ?_ <;> rw [<- two_mul, <- hd]
      . exact h59
      . exact hp.ne'
    simp only [Primitives.ddAdd, hs, ht, hv, hadd hz, finiteBits_of_reading h59,
      Option.bind_eq_bind, Option.bind_some]
  . have hfma : forall {u v w : BitVec 64} {a b c d : Real}, (ofBits u).toReal = some a ->
        (ofBits v).toReal = some b -> (ofBits w).toReal = some c -> a * b + c = d ->
        binary64.repr d -> (ofBits (P.fma u v w)).toReal = some d := by
      rintro u v w a b c d hu hv hw rfl hd
      rw [hP.2.2.2.2.2]
      exact fma_toReal binary64 _ hu hv hw hd
    have hmul := mul_toReal binary64 .nearestEven ofBits_one_toReal two_reading
      (by rw [one_mul]; exact h2)
    rw [<- hP.2.2.1, one_mul] at hmul
    have hm : P.mul 0x3ff0000000000000#64 0x4000000000000000#64 = 0x4000000000000000#64 :=
      eq_of_reading hmul two_reading two_ne_zero
    have h0 := zero_mem binary64
    have hc := hfma ofBits_one_toReal two_reading (neg_reading two_reading rfl) (d := 0)
      (by ring) h0
    have ht := mul_toReal binary64 .nearestEven h60 hz (by rw [mul_zero]; exact h0)
    rw [<- hP.2.2.1, mul_zero] at ht
    have ht1 := hfma ofBits_one_toReal hz ht (d := 0) (by ring) h0
    have ht2 := hfma h60 two_reading ht1 (by rw [hd]; ring) (toReal_mem h59)
    have e2 := eq_of_reading ht2 h59 hp.ne'
    simp only [Primitives.ddMul, Primitives.twoProduct, hm, finiteBits_of_reading two_reading,
      finiteBits_of_reading hc, finiteBits_of_reading ht, finiteBits_of_reading ht1, e2,
      finiteBits_of_reading h59, hadd hc, hv, Option.bind_eq_bind, Option.bind_some]

/-! ## The completion domain -/

/-- A tie between two neighbours of the binade of `2 ^ k` goes to the upper one
when the significand `N` of the lower one is odd. -/
private theorem nearest_tie_up {k N : Int} (hk : -1022 <= k) (hk' : k <= 1023) (h1 : 2 ^ 52 <= N)
    (h2 : N + 1 < 2 ^ 53) (ho : Not (Even N)) :
    binary64.nearest (((N : Real) + 1 / 2) * (2 : Real) ^ (k - 52)) =
      ((N : Real) + 1) * (2 : Real) ^ (k - 52) := by
  have hq : k - ((binary64.p : Int) - 1) = k - 52 := rfl
  have e1 := two_zpow_binade k
  have e2 : (2 : Real) ^ (k + 1) = 2 ^ 53 * (2 : Real) ^ (k - 52) := by
    rw [two_zpow_succ, e1]
    ring
  have hd := grid_mem (m := N) hk hk' (by rw [abs_of_nonneg (by omega)]; omega)
  have hu := grid_mem (m := N + 1) hk hk' (by rw [abs_of_nonneg (by omega)]; omega)
  rw [Int.cast_add, Int.cast_one] at hu
  have h1' : (2 : Real) ^ 52 <= (N : Real) := by exact_mod_cast h1
  have h2' : (N : Real) + 1 < (2 : Real) ^ 53 := by exact_mod_cast h2
  have hpos := two_zpow_pos (k - 52)
  have hlog : Int.log 2 |((N : Real) + 1 / 2) * (2 : Real) ^ (k - 52)| = k := by
    rw [abs_of_pos (mul_pos (by linarith) hpos)]
    refine log_eq_of_bounds ?_ ?_
    . rw [e1]
      exact mul_le_mul_of_nonneg_right (by linarith) hpos.le
    . rw [e2]
      exact mul_lt_mul_of_pos_right (by linarith) hpos
  have hulp : binary64.ulp (((N : Real) + 1 / 2) * (2 : Real) ^ (k - 52)) =
      (2 : Real) ^ (k - 52) := by
    rw [Format.ulp, quantumExp_of_ne_zero binary64 (mul_pos (by linarith) hpos).ne', hlog,
      max_eq_left (show binary64.emin <= k from hk), hq]
  have hb := (nearest_of_between binary64 (x := ((N : Real) + 1 / 2) * (2 : Real) ^ (k - 52))
    (k := k) (N := N) (by rw [hq, e1]; exact mul_le_mul_of_nonneg_right h1' hpos.le)
    (by rwa [hq]) (by rwa [hq]) (by rw [hq]; exact mul_lt_mul_of_pos_right (by linarith) hpos)
    (by rw [hq]; exact mul_lt_mul_of_pos_right (by linarith) hpos)).2.2
  have hfl : Int.floor (((N : Real) + 1 / 2) * (2 : Real) ^ (k - 52) /
      (2 : Real) ^ (k - 52)) = N := by
    rw [mul_div_cancel_right₀ _ hpos.ne', Int.floor_eq_iff]
    constructor <;> linarith
  rw [hb, hq, Format.choose, hulp, hfl, ite_eq_right (by linarith), ite_eq_right (by linarith),
    ite_eq_right ho]

/-- `(maxFinite - 2^971, -2^970)` and `(3 * 2^970, 0)` are stored numbers with the
exact sum `maxFinite`, and the sum of their high parts is the overflow
threshold. -/
private theorem overflow_operands : exists x y : DD,
    (DoubleDoubleBits.mk 0x7feffffffffffffe#64 0xfc90000000000000#64).Standard x /\
    (DoubleDoubleBits.mk 0x7ca8000000000000#64 0x0000000000000000#64).Standard y /\
    x.value + y.value = binary64.maxFinite /\
    forall P : Primitives, P.Refines ->
      P.ddAdd (DoubleDoubleBits.mk 0x7feffffffffffffe#64 0xfc90000000000000#64)
        (DoubleDoubleBits.mk 0x7ca8000000000000#64 0x0000000000000000#64) = none := by
  have h971 : (2 : Real) ^ (971 : Int) = 2 * (2 : Real) ^ (970 : Int) := two_zpow_succ 970
  have h970 : (2 : Real) ^ (970 : Int) = 2 ^ 51 * (2 : Real) ^ (919 : Int) := by
    rw [show (970 : Int) = 51 + 919 by norm_num, two_zpow_add]
    norm_num
  have ht := two_zpow_pos 970
  have hmax : binary64.maxFinite = (2 ^ 53 - 1) * (2 * (2 : Real) ^ (970 : Int)) := by
    rw [<- h971]
    rfl
  have hthr : binary64.threshold = binary64.maxFinite + (2 : Real) ^ (970 : Int) := rfl
  have hah : (ofBits 0x7feffffffffffffe#64).toReal =
      some ((2 ^ 53 - 2) * (2 * (2 : Real) ^ (970 : Int))) := by
    rw [normal_reading (w := 0x7feffffffffffffe#64) (e := 2046) (f := 2 ^ 52 - 2) (by decide),
      <- h971]
    norm_num
  have hal := neg_reading (w := 0xfc90000000000000#64)
    (pow_reading (w := 0x7c90000000000000#64) (k := 970) (by decide)) (by decide)
  have hbh : (ofBits 0x7ca8000000000000#64).toReal = some (3 * (2 : Real) ^ (970 : Int)) := by
    rw [normal_reading (w := 0x7ca8000000000000#64) (e := 1994) (f := 2 ^ 51) (by decide), h970,
      <- mul_assoc]
    norm_num
  have hn := nearest_tie_up (k := 1023) (N := 2 ^ 53 - 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide)
  rw [show (1023 : Int) - 52 = 971 by norm_num, h971] at hn
  push_cast at hn
  refine ⟨DD.mk _ _, DD.mk _ _, standard_of_normalized ⟨toReal_mem hah, toReal_mem hal, ?_, ?_⟩
    hah hal (neg_ne_zero.2 ht.ne'), standard_single hbh, ?_, fun P hP => ?_⟩
  . simp only [DD.value]
    rw [hthr, hmax]
    generalize (2 : Real) ^ (970 : Int) = t at ht ⊢
    rw [abs_of_pos (by linarith)]
    linarith
  . rw [DD.value]
    convert hn using 1 <;> ring_nf
  . rw [hmax]
    simp only [DD.value]
    ring
  . have hsum : (2 ^ 53 - 2) * (2 * (2 : Real) ^ (970 : Int)) + 3 * (2 : Real) ^ (970 : Int) =
        binary64.threshold := by
      rw [hthr, hmax]
      ring
    have h0 : 0 < binary64.threshold :=
      (maxFinite_pos binary64).trans (maxFinite_lt_threshold binary64)
    have hs : ofBits (P.add 0x7feffffffffffffe#64 0x7ca8000000000000#64) = .inf false := by
      rw [hP.1, add_eq_round binary64 _ hah hbh (by rw [hsum]; exact h0.ne'), hsum]
      exact (round_nearest_overflow binary64 le_rfl).1
    have hnone : P.ddNormalize 0x7feffffffffffffe#64 0x7ca8000000000000#64 = none := by
      refine Option.eq_none_iff_forall_ne_some.2 fun d hd => ?_
      obtain ⟨v, hv⟩ := reading_of_finite (ddNormalize_eq_some.1 hd).1
      change (ofBits (P.add _ _)).toReal = some v at hv
      rw [hs] at hv
      cases hv
    simp only [Primitives.ddAdd, hnone, Option.bind_eq_bind, Option.bind_none]

/-! ## The accuracy domain of a product -/

/-- Every representable value is a multiple of the least positive one. -/
private theorem least_multiple {x : Real} (hx : binary64.repr x) :
    exists n : Int, x = (n : Real) * (2 : Real) ^ (-1074 : Int) := by
  obtain ⟨m, e, -, he, -, rfl⟩ := (mem_repr_iff binary64).1 hx
  have he : (-1074 : Int) <= e := he
  refine ⟨m * 2 ^ (e + 1074).toNat, ?_⟩
  push_cast
  rw [<- zpow_natCast, mul_assoc, <- two_zpow_add]
  congr 2
  omega

/-- The exact product `2^-1022 + 2^-1102` is farther than `2^-90` of itself from
every multiple of `2^-1074`. -/
private theorem underflow_operands : exists x y : DD,
    (DoubleDoubleBits.mk 0x2000000000000000#64 0x1b00000000000000#64).Standard x /\
    (DoubleDoubleBits.mk 0x2000000000000000#64 0x0000000000000000#64).Standard y /\
    Ne (x.value * y.value) 0 /\ |x.value * y.value| < (2 : Real) ^ (-916 : Int) /\
    ddAddError < (2 : Real) ^ (-90 : Int) /\ ddMulError < (2 : Real) ^ (-90 : Int) /\
    forall z : DD, binary64.repr z.hi -> binary64.repr z.lo ->
      Not (RelErrorBound z.value (x.value * y.value) ((2 : Real) ^ (-90 : Int))) := by
  have hh := pow_reading (w := 0x2000000000000000#64) (k := -511) (by decide)
  have hl := pow_reading (w := 0x1b00000000000000#64) (k := -591) (by decide)
  have hu := two_zpow_pos (-1102)
  have hn : (DD.mk ((2 : Real) ^ (-511 : Int)) ((2 : Real) ^ (-591 : Int))).Normalized
      binary64 := by
    refine normalized_pow_add (by norm_num) (by norm_num) (toReal_mem hl) (two_zpow_pos _) ?_
    rw [<- two_zpow_succ]
    exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  have hsplit : forall k : Nat,
      (2 : Real) ^ ((k : Int) - 1102) = 2 ^ k * (2 : Real) ^ (-1102 : Int) := by
    intro k
    rw [sub_eq_add_neg, two_zpow_add, zpow_natCast]
  have e1 : (2 : Real) ^ (-1074 : Int) = 2 ^ 28 * (2 : Real) ^ (-1102 : Int) := hsplit 28
  have hprod : (DD.mk ((2 : Real) ^ (-511 : Int)) ((2 : Real) ^ (-591 : Int))).value *
      (DD.mk ((2 : Real) ^ (-511 : Int)) 0).value = (2 ^ 80 + 1) * (2 : Real) ^ (-1102 : Int) := by
    simp only [DD.value, add_zero]
    rw [add_mul, <- two_zpow_add, <- two_zpow_add, add_mul, one_mul]
    exact congrArg (. + (2 : Real) ^ (-1102 : Int)) (hsplit 80)
  have hpos : (0 : Real) < (2 ^ 80 + 1) * (2 : Real) ^ (-1102 : Int) := mul_pos (by norm_num) hu
  refine ⟨_, _, standard_of_normalized hn hh hl (two_zpow_pos _).ne', standard_single hh, ?_, ?_,
    by norm_num [ddAddError, unitRoundoff], by norm_num [ddMulError, unitRoundoff],
    fun z hz1 hz2 hb => ?_⟩
  . rw [hprod]
    exact hpos.ne'
  . rw [hprod, abs_of_pos hpos,
      show (2 : Real) ^ (-916 : Int) = 2 ^ 186 * 2 ^ (-1102 : Int) from hsplit 186]
    exact mul_lt_mul_of_pos_right (by norm_num) hu
  . obtain ⟨n1, h1⟩ := least_multiple hz1
    obtain ⟨n2, h2⟩ := least_multiple hz2
    rw [RelErrorBound, hprod, abs_of_pos hpos, DD.value, h1, h2, e1,
      show (n1 : Real) * (2 ^ 28 * (2 : Real) ^ (-1102 : Int)) +
          n2 * (2 ^ 28 * (2 : Real) ^ (-1102 : Int)) - (2 ^ 80 + 1) * (2 : Real) ^ (-1102 : Int) =
        (((n1 + n2) * 2 ^ 28 - 2 ^ 80 - 1 : Int) : Real) * (2 : Real) ^ (-1102 : Int) by
          push_cast; ring,
      abs_mul, abs_of_pos hu, <- mul_assoc] at hb
    have h3 := le_of_mul_le_mul_right hb hu
    have h4 : (1 : Real) <= |(((n1 + n2) * 2 ^ 28 - 2 ^ 80 - 1 : Int) : Real)| := by
      exact_mod_cast Int.one_le_abs (by omega)
    have h5 : (2 : Real) ^ (-90 : Int) * (2 ^ 80 + 1) < 1 := by norm_num
    linarith

/-- Proves `DoubleDoubleWitnesses`. -/
public theorem doubleDoubleWitnesses : DoubleDoubleWitnesses :=
  ⟨unrepresentable_value, half_ulp_not_normalized, fun _ hP => kept_low_parts hP,
    overflow_operands, underflow_operands⟩

end Kalyx.Proofs.Binary64.DoubleDoubleWitnesses
