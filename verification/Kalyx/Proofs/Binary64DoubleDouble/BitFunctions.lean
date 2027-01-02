module

public import Kalyx.Statements.Binary64DoubleDouble.BitFunctions
import Kalyx.Proofs.Binary64.WordOperations
import Mathlib.Util.CountHeartbeats

/-!
# Double-double numbers, integer code: proofs

One theorem for each registered statement of
`Kalyx.Statements.Binary64DoubleDouble.BitFunctions`, whose type is exactly that
statement.

Each theorem unfolds the function that it is about and reads the constants of the code,
and a word masked with one of them, as the fields and the bounds of the specification.
Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Binary64DoubleDouble.BitFunctions

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64DoubleDouble
open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64DoubleDouble
open Kalyx.Proofs.Binary64.WordOperations

/-- Proves `IsFiniteRefines`. -/
public theorem isFiniteRefines : IsFiniteRefines := by
  intro a
  have magnitude : (a.bits &&& binary64.MAGNITUDE).val = magField (bitsOf a) :=
    and_low_val a.bits binary64.MAGNITUDE (k := 63) (by unfold binary64.MAGNITUDE; rfl)
  have infinity : binary64.INFINITY.val = infMag := by unfold binary64.INFINITY; rfl
  unfold binary64.is_finite isFiniteBits
  simp only [lift, bind_ok, spec_ok, UScalar.lt_equiv, magnitude, infinity]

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

end Kalyx.Proofs.Binary64DoubleDouble.BitFunctions
