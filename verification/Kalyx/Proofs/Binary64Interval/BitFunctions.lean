module

public import Kalyx.Statements.Binary64Interval.BitFunctions
import Kalyx.Proofs.Binary64.WordOperations
import Mathlib.Util.CountHeartbeats

/-!
# Extracted intervals, integer code: proofs

One theorem for each registered statement of
`Kalyx.Statements.Binary64Interval.BitFunctions`, whose type is exactly that statement.

Each theorem unfolds the function that it is about, reads the masked words and the
constants of the code as the fields and the bounds of the specification, and uses the
theorems above it for the functions that this one calls. `less` and `equal` then
follow the tests one at a time.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64Interval.BitFunctions

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64Interval
open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64Interval
open Kalyx.Proofs.Binary64.WordOperations

/-- A computation that returns, and only the value `v`, is `ok v`. -/
private theorem eq_ok_of_spec {A : Type} {m : Result A} {v : A} (h : spec m fun r => r = v) :
    m = ok v := by
  cases m using Result.cases with
  | ret x => rw [(spec_ok x).1 h]
  | vis e k => exact ((spec_vis e k).1 h).elim
  | div => exact (spec_div.1 h).elim

/-! ## Tests and the negation -/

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
  have magnitude : (a.bits &&& binary64.MAGNITUDE).val = magField (bitsOf a) :=
    and_low_val a.bits binary64.MAGNITUDE (k := 63) (by unfold binary64.MAGNITUDE; rfl)
  have infinity : binary64.INFINITY.val = infMag := by unfold binary64.INFINITY; rfl
  unfold binary64.is_nan isNanBits
  simp only [lift, bind_ok, spec_ok, gt_iff_lt, UScalar.lt_equiv, magnitude, infinity]

/-- Proves `IsInfiniteRefines`. -/
public theorem isInfiniteRefines : IsInfiniteRefines := by
  intro a
  have magnitude : (a.bits &&& binary64.MAGNITUDE).val = magField (bitsOf a) :=
    and_low_val a.bits binary64.MAGNITUDE (k := 63) (by unfold binary64.MAGNITUDE; rfl)
  have infinity : binary64.INFINITY.val = infMag := by unfold binary64.INFINITY; rfl
  unfold binary64.is_infinite isInfiniteBits
  simp only [lift, bind_ok, spec_ok, decide_eq_val, magnitude, infinity]

/-- Proves `IsZeroRefines`. -/
public theorem isZeroRefines : IsZeroRefines := by
  intro a
  have magnitude : (a.bits &&& binary64.MAGNITUDE).val = magField (bitsOf a) :=
    and_low_val a.bits binary64.MAGNITUDE (k := 63) (by unfold binary64.MAGNITUDE; rfl)
  unfold binary64.is_zero isZeroBits
  simp only [lift, bind_ok, spec_ok, decide_eq_val, magnitude]
  rfl

/-- Proves `NegateRefines`. -/
public theorem negateRefines : NegateRefines := by
  intro a
  unfold binary64.negate negateBits
  simp only [lift, bind_ok, spec_ok, bitsOf, UScalar.bv_xor]
  unfold binary64.SIGN signMask
  rfl

/-! ## Comparisons -/

/-- Proves `LessRefines`. -/
public theorem lessRefines : LessRefines := by
  intro a b
  have nan (c : Datum) := eq_ok_of_spec (isNanRefines c)
  have sign (c : Datum) := eq_ok_of_spec (signBitRefines c)
  have magnitude (c : Datum) : (c.bits &&& binary64.MAGNITUDE).val = magField (bitsOf c) :=
    and_low_val c.bits binary64.MAGNITUDE (k := 63) (by unfold binary64.MAGNITUDE; rfl)
  unfold binary64.less lessBits
  simp only [nan, sign, lift, bind_ok]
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
          -- Two nonnegative data: the magnitudes in their order.
          simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_false, Bool.and_true,
            spec_ok, UScalar.lt_equiv, magnitude]
        | true =>
          simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_false, Bool.not_true,
            Bool.and_false, Bool.and_true, spec_ok]
      | true =>
        cases signBit (bitsOf b) with
        | true =>
          -- Two negative data: the magnitudes in the opposite order.
          simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_true, Bool.and_false,
            Bool.and_true, spec_ok, UScalar.lt_equiv, magnitude]
        | false =>
          -- A negative and a nonnegative datum: less unless both are zeros.
          simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_false, Bool.not_true,
            Bool.and_false, Bool.and_true, UScalar.eq_equiv, magnitude]
          by_cases h : magField (bitsOf a) = 0
          . simp [h, beq_eq_decide]
          . simp [h]

/-- Proves `EqualRefines`. -/
public theorem equalRefines : EqualRefines := by
  intro a b
  have nan (c : Datum) := eq_ok_of_spec (isNanRefines c)
  have magnitude (c : Datum) : (c.bits &&& binary64.MAGNITUDE).val = magField (bitsOf c) :=
    and_low_val c.bits binary64.MAGNITUDE (k := 63) (by unfold binary64.MAGNITUDE; rfl)
  have zero : (0#u64).val = 0 := rfl
  unfold binary64.equal equalBits
  simp only [nan, lift, bind_ok, decide_eq_bv]
  cases isNanBits (bitsOf a) with
  | true => simp only [ite_true, Bool.true_or, spec_ok]
  | false =>
    cases isNanBits (bitsOf b) with
    | true => simp only [Bool.false_eq_true, ite_true, ite_false, Bool.or_true, spec_ok]
    | false =>
      simp only [Bool.false_eq_true, ite_false, Bool.or_false, UScalar.eq_equiv, magnitude, zero]
      by_cases ha : magField (bitsOf a) = 0
      . by_cases hb : magField (bitsOf b) = 0
        . -- Two zeros are equal, whatever their signs.
          rw [ite_eq_left ha, ite_eq_left hb, ha, hb]
          exact (spec_ok _).2 rfl
        . rw [ite_eq_left ha, ite_eq_right hb, beq_eq_false_iff_ne.2 hb, Bool.and_false,
            Bool.false_or]
          exact (spec_ok _).2 rfl
      . rw [ite_eq_right ha, beq_eq_false_iff_ne.2 ha, Bool.false_and, Bool.false_or]
        exact (spec_ok _).2 rfl

end Kalyx.Proofs.Binary64Interval.BitFunctions
