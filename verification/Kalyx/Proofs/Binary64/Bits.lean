module

public import Kalyx.Statements.Binary64.Bits
import Mathlib.Util.CountHeartbeats

/-!
# Binary64 scalar Part 1: planned proofs for bit patterns and comparisons

One theorem for each registered statement of `Kalyx.Statements.Binary64.Bits`
covering 64-bit IEEE 754 decoding, pure-integer bit operations, and IEEE 754
comparisons. Every theorem here is planned until an independent proof pull
request proves it.
-/

namespace Kalyx.Proofs.Binary64.Bits

open Kalyx.Statements.Binary64

/-- Proves `BitPatternDecoding`. -/
public theorem bitPatternDecoding : BitPatternDecoding := by
  sorry

/-- Proves `ComparisonsAndOrder`. -/
public theorem comparisonsAndOrder : ComparisonsAndOrder := by
  sorry

end Kalyx.Proofs.Binary64.Bits
