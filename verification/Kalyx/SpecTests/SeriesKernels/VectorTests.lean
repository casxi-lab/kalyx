module

public meta import Kalyx.Statements.SeriesKernels.Vectors
meta import Mathlib.Tactic.NormNum

/-!
# Executable tests of the numbers in the vectors of the elementary kernels

The kernels call functions without a body, so `KernelVectorWitnesses` cannot be
evaluated. These tests evaluate its numbers on the definitions of the
specification that the statements use. The inversion of an arctangent argument
greater than 1, the halvings and the powers of two have no definition there. What
`Kalyx.SpecTests.Enclosures.Tests` already evaluates is not repeated.
-/

open Kalyx.Spec.Context (LimitAmount fieldExceeded counterMax)
open Kalyx.Spec.Enclosures
open Kalyx.Statements.SeriesKernels

namespace Kalyx.SpecTests.SeriesKernels.VectorTests

/-! ## The stop rule: V15 to V17 -/

#guard threshold 1 == 1 / 32 && small (1 / 32) 1 && !small (1 / 31) 1
#guard threshold 53 == 1 / 2 ^ 57 && threshold 53 == 1 / 144115188075855872
#guard small (1 / 144115188075855872) 53 && !small (1 / 144115188075855871) 53
-- The threshold at the largest precision has more than 4 billion bits, so it is
-- not evaluated. This line only checks the arithmetic of the exponent, written out
-- here; the formula of `threshold` is checked by the lines above.
#guard -((2 ^ 32 - 1 : Nat) : Int) - 4 == -4294967299

/-! ## The divisors and the signs: V23, V24, V26, V27, V30, V31 -/

#guard stepDivisor .expSeries 1 == 2
#guard stepDivisor .expSeries 18446744073709551615 == 18446744073709551616
#guard stepDivisor .logSeries 1 == 3 && stepDivisor .atanSeries 1 == 3
#guard stepDivisor .logSeries 9223372036854775808 == 18446744073709551617
#guard stepDivisor .atanSeries 9223372036854775808 == 18446744073709551617
#guard subtractsAtStep .atanSeries 2 == false && subtractsAtStep .atanSeries 3 == true

/-! ## The tail bounds: V32 to V34 -/

#guard tailMultiplier .expSeries * (1 / 8) == 1 / 4
#guard tailMultiplier .logSeries * (1 / 8) == 3 / 8
#guard tailMultiplier .atanSeries * (1 / 8) == 1 / 4

/-! ## The reduction of the logarithm: V43 -/

#guard logAtanhArg (4 / 3) == 1 / 7

/-! ## The limit of the exponential: V54 to V57 -/

/-- The kernel is evaluated: the limit admits the argument. -/
meta def admitted (limit : Nat) (q : Rat) : Bool :=
  expPoint limit q (.ok (Ball.point 7)) == .ok (Ball.point 7) &&
    expPoint limit q (.state .undecided) == .state .undecided

/-- The limit does not admit the argument, and the error reports `amount`. -/
meta def refused (limit : Nat) (q : Rat) (amount : LimitAmount) : Bool :=
  expPoint limit q (.ok (Ball.point 7)) ==
    .err (.resource (fieldExceeded .integerBits limit amount))

#guard admitted 1 (1 / 2) && admitted 3 (-3)
#guard admitted 1 1 && admitted 64 64 && admitted 64 (-64)
#guard admitted 18446744073709551615 18446744073709551615
#guard refused 0 (1 / 2) (requested (some 1#u64))
#guard refused 64 (129 / 2) (requested (some 65#u64))
#guard refused 64 (-(129 / 2)) (requested (some 65#u64))
#guard refused 18446744073709551615 (36893488147419103231 / 2) (requested none)
#guard requested (some 65#u64) == .required 65 && requested none == .bound 18446744073709551615

/-! ## The placement of the logarithm: V44, V45, V58 to V61 -/

#guard logPlacement (Ball.mk 1 2 (by norm_num)) == .inside
#guard logPlacement (Ball.mk (-1) 1 (by norm_num)) == .straddling
#guard logPlacement (Ball.mk 0 1 (by norm_num)) == .straddling
#guard logPlacement (Ball.mk (-2) 0 (by norm_num)) == .outside
#guard logPlacement (Ball.point 0) == .outside && logPlacement (Ball.point (-1)) == .outside

/-! ## The shape of the remainder -/

#guard match remainderCode .nonnegative, remainderCode .symmetric with
  | .Nonnegative, .Symmetric => true
  | _, _ => false

end Kalyx.SpecTests.SeriesKernels.VectorTests
