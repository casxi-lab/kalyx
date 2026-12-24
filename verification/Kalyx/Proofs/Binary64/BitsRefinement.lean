module

public import Kalyx.Statements.Binary64.BitsRefinement
import Kalyx.Proofs.Binary64.Bits
import Kalyx.Proofs.Binary64.WordOperations
import Mathlib.Util.CountHeartbeats

/-!
# Integer code on patterns: refinement proofs

One theorem for each registered statement of
`Kalyx.Statements.Binary64.BitsRefinement`, whose type is exactly that statement.

The fields of a pattern come first: the masked words and the constants of the
code are the magnitude, the sign and the bounds of the specification. The tests
`is_nan`, `is_infinite`, `is_finite`, `is_zero` and `sign_bit` return those of the
specification, which the comparisons and the neighbours then use. Each theorem
unfolds the functions it is about and follows their branches one at a time.

Seven further theorems are public, each about one function of the code, so that each
can be registered for its function: `sign_bit_eq`, `is_nan_eq`, `is_infinite_eq`,
`is_finite_eq`, `is_zero_eq`, `negate_spec` and `less_spec`.
-/

namespace Kalyx.Proofs.Binary64.BitsRefinement

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64Eft
open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64
open Kalyx.Statements.Binary64.EftCode
open Kalyx.Proofs.Binary64.Bits
open Kalyx.Proofs.Binary64.WordOperations

/-! ## Constants and masked words -/

private theorem zero_val : (0#u64).val = 0 := rfl

private theorem infinity_val : binary64.INFINITY.val = infMag := by
  unfold binary64.INFINITY
  rfl

private theorem infinity_bv : binary64.INFINITY.bv = infBits false := by
  unfold binary64.INFINITY
  rfl

private theorem min_normal_val : binary64.MIN_NORMAL.val = minNormalMag := by
  unfold binary64.MIN_NORMAL
  rfl

/-- The masked word of the code holds the magnitude field. -/
private theorem magnitude_val (a : Datum) :
    (a.bits &&& binary64.MAGNITUDE).val = magField (bitsOf a) :=
  and_low_val a.bits binary64.MAGNITUDE (k := 63) (by unfold binary64.MAGNITUDE; rfl)

/-! ## Tests and the negation -/

/-- `binary64.sign_bit` returns the sign bit of the pattern. -/
public theorem sign_bit_eq (a : Datum) :
    binary64.sign_bit a = ok (signBit (bitsOf a)) := by
  unfold binary64.sign_bit
  simp only [lift, bind_ok]
  rw [and_top_ne_zero a.bits binary64.SIGN (by unfold binary64.SIGN; rfl)]
  rfl

/-- `binary64.is_nan` returns the test of the pattern for NaN. -/
public theorem is_nan_eq (a : Datum) :
    binary64.is_nan a = ok (isNanBits (bitsOf a)) := by
  unfold binary64.is_nan isNanBits
  simp only [lift, bind_ok, gt_iff_lt, UScalar.lt_equiv, magnitude_val, infinity_val]

/-- `binary64.is_infinite` returns the test of the pattern for an infinity. -/
public theorem is_infinite_eq (a : Datum) :
    binary64.is_infinite a = ok (isInfiniteBits (bitsOf a)) := by
  unfold binary64.is_infinite isInfiniteBits
  simp only [lift, bind_ok, decide_eq_val, magnitude_val, infinity_val]

/-- `binary64.is_finite` returns the test of the pattern for a finite datum. -/
public theorem is_finite_eq (a : Datum) :
    binary64.is_finite a = ok (isFiniteBits (bitsOf a)) := by
  unfold binary64.is_finite isFiniteBits
  simp only [lift, bind_ok, UScalar.lt_equiv, magnitude_val, infinity_val]

/-- `binary64.is_zero` returns the test of the pattern for a zero of either sign. -/
public theorem is_zero_eq (a : Datum) :
    binary64.is_zero a = ok (isZeroBits (bitsOf a)) := by
  unfold binary64.is_zero isZeroBits
  simp only [lift, bind_ok, decide_eq_val, magnitude_val]
  rfl

/-- `binary64.negate` returns the pattern with its sign bit flipped. -/
public theorem negate_spec (a : Datum) :
    spec (binary64.negate a) fun r => bitsOf r = negateBits (bitsOf a) := by
  unfold binary64.negate negateBits
  simp only [lift, bind_ok, spec_ok, bitsOf, UScalar.bv_xor]
  unfold binary64.SIGN signMask
  rfl

/-- Proves `BitOperationsRefine`. -/
public theorem bitOperationsRefine : BitOperationsRefine := by
  refine And.intro ?_ (And.intro (fun a => And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro (negate_spec a) ?_))))))))
    ?_)
  . -- `from_bits` keeps the word.
    intro w
    unfold binary64.Binary64.from_bits
    simp only [spec_ok, bitsOf]
  . -- `to_bits` returns the word.
    unfold binary64.Binary64.to_bits
    simp only [spec_ok, bitsOf]
  . -- `classify` compares the magnitude with zero, the least normal one and infinity.
    unfold binary64.classify classifyBits
    simp only [lift, bind_ok, UScalar.eq_equiv, UScalar.lt_equiv, magnitude_val, zero_val,
      min_normal_val, infinity_val, beq_iff_eq]
    by_cases h0 : magField (bitsOf a) = 0
    . rw [ite_eq_left h0, ite_eq_left h0]
      exact (spec_ok _).2 rfl
    rw [ite_eq_right h0, ite_eq_right h0]
    by_cases h1 : magField (bitsOf a) < minNormalMag
    . rw [ite_eq_left h1, ite_eq_left h1]
      exact (spec_ok _).2 rfl
    rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : magField (bitsOf a) < infMag
    . rw [ite_eq_left h2, ite_eq_left h2]
      exact (spec_ok _).2 rfl
    rw [ite_eq_right h2, ite_eq_right h2]
    by_cases h3 : magField (bitsOf a) = infMag
    . rw [ite_eq_left h3, ite_eq_left h3]
      exact (spec_ok _).2 rfl
    . rw [ite_eq_right h3, ite_eq_right h3]
      exact (spec_ok _).2 rfl
  . rw [sign_bit_eq]
    exact (spec_ok _).2 rfl
  . rw [is_nan_eq]
    exact (spec_ok _).2 rfl
  . rw [is_infinite_eq]
    exact (spec_ok _).2 rfl
  . rw [is_finite_eq]
    exact (spec_ok _).2 rfl
  . rw [is_zero_eq]
    exact (spec_ok _).2 rfl
  . -- `abs` clears bit 63.
    unfold binary64.abs absBits
    simp only [lift, bind_ok, spec_ok, bitsOf, UScalar.bv_and]
    unfold binary64.MAGNITUDE magMask
    rfl
  . -- `identical` compares the words unless both operands are NaN.
    intro a b
    unfold binary64.identical identicalBits
    simp only [is_nan_eq, bind_ok, decide_eq_bv]
    cases isNanBits (bitsOf a) with
    | false =>
      simp only [Bool.false_eq_true, ite_false, Bool.false_and, Bool.false_or]
      exact (spec_ok _).2 rfl
    | true =>
      cases isNanBits (bitsOf b) with
      | false =>
        simp only [Bool.false_eq_true, ite_true, ite_false, Bool.and_false, Bool.false_or]
        exact (spec_ok _).2 rfl
      | true =>
        simp only [ite_true, Bool.and_true, Bool.true_or, spec_ok]

/-! ## Comparisons -/

/-- `binary64.less` returns the comparison of the two patterns. -/
public theorem less_spec (a b : Datum) :
    spec (binary64.less a b) fun r => r = lessBits (bitsOf a) (bitsOf b) := by
  unfold binary64.less lessBits
  simp only [is_nan_eq, sign_bit_eq, lift, bind_ok]
  cases isNanBits (bitsOf a) with
  | true => simp only [ite_true, Bool.true_or, spec_ok]
  | false =>
    cases isNanBits (bitsOf b) with
    | true => simp only [Bool.false_eq_true, ite_true, ite_false, Bool.or_true, spec_ok]
    | false =>
      simp only [Bool.false_eq_true, ite_false, Bool.or_false]
      cases signBit (bitsOf a) with
      | false =>
        cases signBit (bitsOf b) with
        | false =>
          simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_false, Bool.and_true,
            spec_ok, UScalar.lt_equiv, magnitude_val]
        | true =>
          simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_false, Bool.not_true,
            Bool.and_false, Bool.and_true, spec_ok]
      | true =>
        cases signBit (bitsOf b) with
        | true =>
          simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_true, Bool.and_false,
            Bool.and_true, spec_ok, UScalar.lt_equiv, magnitude_val]
        | false =>
          simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_false, Bool.not_true,
            Bool.and_false, Bool.and_true, UScalar.eq_equiv, magnitude_val]
          by_cases h : magField (bitsOf a) = 0
          . simp [h, beq_eq_decide]
          . simp [h]

/-- Proves `ComparisonsRefine`. -/
public theorem comparisonsRefine : ComparisonsRefine := by
  intro a b
  refine And.intro (less_spec a b) (And.intro ?_ ?_)
  . -- `less_or_equal`: no NaN, then the four pairs of signs.
    unfold binary64.less_or_equal lessOrEqualBits
    simp only [is_nan_eq, sign_bit_eq, lift, bind_ok]
    cases isNanBits (bitsOf a) with
    | true => simp only [ite_true, Bool.true_or, spec_ok]
    | false =>
      cases isNanBits (bitsOf b) with
      | true => simp only [Bool.false_eq_true, ite_true, ite_false, Bool.or_true, spec_ok]
      | false =>
        simp only [Bool.false_eq_true, ite_false, Bool.or_false]
        cases signBit (bitsOf a) with
        | false =>
          cases signBit (bitsOf b) with
          | false =>
            simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_false, Bool.and_true,
              spec_ok, UScalar.le_equiv, magnitude_val]
          | true =>
            simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_false, Bool.not_true,
              Bool.and_false, Bool.and_true, UScalar.eq_equiv, magnitude_val]
            by_cases h : magField (bitsOf a) = 0
            . simp [h, beq_eq_decide]
            . simp [h]
        | true =>
          cases signBit (bitsOf b) with
          | true =>
            simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_true, Bool.and_false,
              Bool.and_true, spec_ok, UScalar.le_equiv, magnitude_val]
          | false =>
            simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_false, Bool.not_true,
              Bool.and_false, Bool.and_true, spec_ok]
  . -- `equal`: no NaN, then two zeros of any sign, then the words.
    unfold binary64.equal equalBits
    simp only [is_nan_eq, lift, bind_ok, decide_eq_bv]
    cases isNanBits (bitsOf a) with
    | true => simp only [ite_true, Bool.true_or, spec_ok]
    | false =>
      cases isNanBits (bitsOf b) with
      | true => simp only [Bool.false_eq_true, ite_true, ite_false, Bool.or_true, spec_ok]
      | false =>
        simp only [Bool.false_eq_true, ite_false, Bool.or_false, UScalar.eq_equiv, magnitude_val,
          zero_val]
        by_cases ha : magField (bitsOf a) = 0
        . by_cases hb : magField (bitsOf b) = 0
          . rw [ite_eq_left ha, ite_eq_left hb, ha, hb]
            exact (spec_ok _).2 rfl
          . rw [ite_eq_left ha, ite_eq_right hb, beq_eq_false_iff_ne.2 hb, Bool.and_false,
              Bool.false_or]
            exact (spec_ok _).2 rfl
        . rw [ite_eq_right ha, beq_eq_false_iff_ne.2 ha, Bool.false_and, Bool.false_or]
          exact (spec_ok _).2 rfl

/-! ## Neighbours -/

/-- The word one above a pattern with a clear sign bit exists. -/
private theorem succ_lt (a : Datum) (h : signBit (bitsOf a) = false) :
    a.bits.val + 1 < 2 ^ 64 := by
  have h1 : Not (2 ^ 63 <= a.bits.val) := fun h2 => by
    rw [(signBit_iff (bitsOf a)).2 h2] at h
    exact Bool.noConfusion h
  omega

/-- The word one below a pattern other than the zeros exists. -/
private theorem one_le (a : Datum) (h : isZeroBits (bitsOf a) = false) : 1 <= a.bits.val := by
  have h1 : Ne (magField (bitsOf a)) 0 := beq_eq_false_iff_ne.1 h
  refine Nat.one_le_iff_ne_zero.2 fun h2 => h1 ?_
  change a.bits.val % 2 ^ 63 = 0
  rw [h2, Nat.zero_mod]

/-- Proves `NeighboursRefine`. -/
public theorem neighboursRefine : NeighboursRefine := by
  have up : forall a : Datum,
      spec (binary64.next_up a) fun r => bitsOf r = nextUpBits (bitsOf a) := by
    intro a
    unfold binary64.next_up nextUpBits
    simp only [is_nan_eq, is_zero_eq, sign_bit_eq, bind_ok, UScalar.eq_equiv_bv_eq, infinity_bv]
    cases isNanBits (bitsOf a) with
    | true =>
      simp only [ite_true, Bool.true_or]
      exact (spec_ok _).2 rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false, Bool.false_or, beq_iff_eq]
      change spec (if bitsOf a = infBits false then _ else _) _
      by_cases hi : bitsOf a = infBits false
      . rw [ite_eq_left hi, ite_eq_left hi]
        exact (spec_ok _).2 rfl
      rw [ite_eq_right hi, ite_eq_right hi]
      cases hz : isZeroBits (bitsOf a) with
      | true =>
        -- Both zeros step to the least positive pattern.
        rw [ite_eq_left rfl, ite_eq_left rfl]
        exact (spec_ok _).2 rfl
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        cases hs : signBit (bitsOf a) with
        | true =>
          rw [ite_eq_left rfl, ite_eq_left rfl]
          apply WP.spec_bind (sub_one_spec a.bits (one_le a hz))
          intro i hi
          exact (spec_ok _).2 hi
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          apply WP.spec_bind (add_one_spec a.bits (succ_lt a hs))
          intro i hi
          exact (spec_ok _).2 hi
  intro a
  refine And.intro (up a) ?_
  unfold binary64.next_down nextDownBits
  -- The code negates, takes the successor and negates again.
  apply WP.spec_bind (negate_spec a)
  intro b hb
  apply WP.spec_bind (up b)
  intro c hc
  refine WP.spec_mono (negate_spec c) ?_
  intro r hr
  rw [hr, hc, hb]

end Kalyx.Proofs.Binary64.BitsRefinement
