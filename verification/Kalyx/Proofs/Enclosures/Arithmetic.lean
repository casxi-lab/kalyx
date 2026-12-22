module

public import Kalyx.Statements.Enclosures.Arithmetic
import Mathlib.Util.CountHeartbeats

/-!
# Enclosures specification: planned proofs for rounding, interval arithmetic, complex rectangles, and monotone kernels

One theorem for each registered statement of `Kalyx.Statements.Enclosures.Arithmetic`.
Every theorem here is planned until an independent proof pull request proves it.
-/

namespace Kalyx.Proofs.Enclosures.Arithmetic

open Kalyx.Statements.Enclosures

/-- Proves `RealEnclosuresAndRounding`. -/
public theorem realEnclosuresAndRounding : RealEnclosuresAndRounding := by
  sorry

/-- Proves `IntervalArithmeticInclusion`. -/
public theorem intervalArithmeticInclusion : IntervalArithmeticInclusion := by
  sorry

/-- Proves `ComplexRectangleInclusion`. -/
public theorem complexRectangleInclusion : ComplexRectangleInclusion := by
  sorry

/-- Proves `MonotoneKernelsInclusion`. -/
public theorem monotoneKernelsInclusion : MonotoneKernelsInclusion := by
  sorry

end Kalyx.Proofs.Enclosures.Arithmetic
