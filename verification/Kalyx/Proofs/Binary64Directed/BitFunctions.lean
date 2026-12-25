module

public import Kalyx.Statements.Binary64Directed.BitFunctions
import Kalyx.Proofs.Binary64.Bits
import Kalyx.Proofs.Binary64.WordOperations
import Mathlib.Util.CountHeartbeats

/-!
# Integer code of directed rounding: refinement proofs

One theorem for each registered statement of
`Kalyx.Statements.Binary64Directed.BitFunctions`, whose type is exactly that statement.

Each theorem unfolds the function it is about and takes the functions which that one calls
by their theorems here, so an edit that changes what a translated function returns fails
in the theorem of that function. A masked word and a named constant are read off where
they are used. Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64Directed.BitFunctions

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64Directed
open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64Directed
open Kalyx.Proofs.Binary64.Bits
open Kalyx.Proofs.Binary64.WordOperations

/-! ## Tests and the negation -/

/-- A word masked with the low 63 bits holds the magnitude field. -/
private theorem magnitude_val (a : Datum) {m : Std.U64} (h : m.val = 2 ^ 63 - 1) :
    (a.bits &&& m).val = magField (bitsOf a) :=
  and_low_val a.bits m h

/-- Proves `SignBitRefines`. -/
public theorem signBitRefines : SignBitRefines := by
  intro a
  unfold binary64.sign_bit
  simp only [lift, bind_ok, spec_ok]
  rw [and_top_ne_zero a.bits binary64.SIGN (by unfold binary64.SIGN; rfl)]
  rfl

/-- Proves `IsNanRefines`. -/
public theorem isNanRefines : IsNanRefines := by
  intro a
  have hm := magnitude_val a (m := binary64.MAGNITUDE) (by unfold binary64.MAGNITUDE; rfl)
  have hi : binary64.INFINITY.val = infMag := by unfold binary64.INFINITY; rfl
  unfold binary64.is_nan isNanBits
  simp only [lift, bind_ok, spec_ok, gt_iff_lt, UScalar.lt_equiv, hm, hi]

/-- Proves `IsInfiniteRefines`. -/
public theorem isInfiniteRefines : IsInfiniteRefines := by
  intro a
  have hm := magnitude_val a (m := binary64.MAGNITUDE) (by unfold binary64.MAGNITUDE; rfl)
  have hi : binary64.INFINITY.val = infMag := by unfold binary64.INFINITY; rfl
  unfold binary64.is_infinite isInfiniteBits
  simp only [lift, bind_ok, spec_ok, decide_eq_val, hm, hi]

/-- Proves `IsFiniteRefines`. -/
public theorem isFiniteRefines : IsFiniteRefines := by
  intro a
  have hm := magnitude_val a (m := binary64.MAGNITUDE) (by unfold binary64.MAGNITUDE; rfl)
  have hi : binary64.INFINITY.val = infMag := by unfold binary64.INFINITY; rfl
  unfold binary64.is_finite isFiniteBits
  simp only [lift, bind_ok, spec_ok, UScalar.lt_equiv, hm, hi]

/-- Proves `IsZeroRefines`. -/
public theorem isZeroRefines : IsZeroRefines := by
  intro a
  have hm := magnitude_val a (m := binary64.MAGNITUDE) (by unfold binary64.MAGNITUDE; rfl)
  unfold binary64.is_zero isZeroBits
  simp only [lift, bind_ok, spec_ok, decide_eq_val, hm]
  rfl

/-- Proves `NegateRefines`. -/
public theorem negateRefines : NegateRefines := by
  intro a
  unfold binary64.negate negateBits
  simp only [lift, bind_ok, spec_ok, bitsOf, UScalar.bv_xor]
  unfold binary64.SIGN signMask
  rfl

/-! ## The comparison -/

/-- Proves `LessRefines`. -/
public theorem lessRefines : LessRefines := by
  intro a b
  have hm := fun c : Datum => magnitude_val c (m := binary64.MAGNITUDE)
    (by unfold binary64.MAGNITUDE; rfl)
  unfold binary64.less lessBits
  apply spec_bind (isNanRefines a)
  rintro _ rfl
  cases isNanBits (bitsOf a) with
  | true => simp only [ite_true, Bool.true_or, spec_ok]
  | false =>
    simp only [Bool.false_eq_true, ite_false, Bool.false_or]
    apply spec_bind (isNanRefines b)
    rintro _ rfl
    cases isNanBits (bitsOf b) with
    | true => simp only [ite_true, spec_ok]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      apply spec_bind (signBitRefines a)
      rintro _ rfl
      apply spec_bind (signBitRefines b)
      rintro _ rfl
      simp only [lift, bind_ok]
      -- The code repeats its tests of the two sign bits: four cases remain.
      cases signBit (bitsOf a) with
      | false =>
        cases signBit (bitsOf b) with
        | false =>
          simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_false, Bool.and_true,
            spec_ok, UScalar.lt_equiv, hm]
        | true =>
          simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_false, Bool.not_true,
            Bool.and_false, Bool.and_true, spec_ok]
      | true =>
        cases signBit (bitsOf b) with
        | true =>
          simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_true, Bool.and_false,
            Bool.and_true, spec_ok, UScalar.lt_equiv, hm]
        | false =>
          -- A negative operand is less than a positive one unless both are zeros.
          simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_false, Bool.not_true,
            Bool.and_false, Bool.and_true, UScalar.eq_equiv, hm]
          by_cases h : magField (bitsOf a) = 0
          . simp [h, beq_eq_decide]
          . simp [h]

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

/-- Proves `NextUpRefines`. -/
public theorem nextUpRefines : NextUpRefines := by
  intro a
  have hinf : binary64.INFINITY.bv = infBits false := by unfold binary64.INFINITY; rfl
  unfold binary64.next_up nextUpBits
  apply spec_bind (isNanRefines a)
  rintro _ rfl
  cases isNanBits (bitsOf a) with
  | true =>
    simp only [ite_true, Bool.true_or]
    exact (spec_ok _).2 rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false, Bool.false_or, beq_iff_eq,
      UScalar.eq_equiv_bv_eq, hinf]
    change spec (if bitsOf a = infBits false then _ else _) _
    by_cases hi : bitsOf a = infBits false
    . rw [ite_eq_left hi, ite_eq_left hi]
      exact (spec_ok _).2 rfl
    rw [ite_eq_right hi, ite_eq_right hi]
    apply spec_bind (isZeroRefines a)
    rintro _ rfl
    cases hz : isZeroBits (bitsOf a) with
    | true =>
      -- Both zeros step to the least positive pattern.
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact (spec_ok _).2 rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      apply spec_bind (signBitRefines a)
      rintro _ rfl
      cases hs : signBit (bitsOf a) with
      | true =>
        rw [ite_eq_left rfl, ite_eq_left rfl]
        apply spec_bind (sub_one_spec a.bits (one_le a hz))
        intro i hi
        exact (spec_ok _).2 hi
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        apply spec_bind (add_one_spec a.bits (succ_lt a hs))
        intro i hi
        exact (spec_ok _).2 hi

/-- Proves `NextDownRefines`. -/
public theorem nextDownRefines : NextDownRefines := by
  intro a
  unfold binary64.next_down nextDownBits
  -- The code negates, takes the successor and negates again.
  apply spec_bind (negateRefines a)
  intro b hb
  apply spec_bind (nextUpRefines b)
  intro c hc
  refine spec_mono (negateRefines c) fun r hr => ?_
  rw [hr, hc, hb]

end Kalyx.Proofs.Binary64Directed.BitFunctions
