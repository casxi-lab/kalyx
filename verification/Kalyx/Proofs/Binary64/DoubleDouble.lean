module

public import Kalyx.Statements.Binary64.DoubleDouble
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalars: planned proofs for double-double numbers

One theorem for each registered statement about the normal form of double-double
numbers and the error constants and magnitude domains of their arithmetic. Every
theorem here is planned until an independent proof pull request proves it.
-/

namespace Kalyx.Proofs.Binary64.DoubleDouble

open Kalyx.Statements.Binary64

/-- Proves `DoubleDoubleNormalization`. -/
public theorem doubleDoubleNormalization : DoubleDoubleNormalization := by
  sorry

/-- Proves `DoubleDoubleErrorDomains`. -/
public theorem doubleDoubleErrorDomains : DoubleDoubleErrorDomains := by
  sorry

end Kalyx.Proofs.Binary64.DoubleDouble
