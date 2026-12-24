module

public meta import Kalyx.Statements.Binary64Directed.Vectors
public meta import Kalyx.SpecTests.Binary64.Reference

/-!
# Executable tests of the extracted directed rounding

Evaluates the vectors of `Kalyx.Statements.Binary64Directed.Vectors`:
* the 41 vectors of the bit functions, of `overflow` and of `residuals` on the
  functions that Aeneas extracts from `src/binary64.rs` and
  `src/binary64/directed.rs`, and on the functions of the specification that the
  refinement statements compare them with;
* the 8 vectors of the five directed operations, which call functions without a
  body, on the operations of the specification over the exact rational reference of
  `Kalyx.SpecTests.Binary64.Reference`. What the extracted functions give on them is
  part of `DirectedVectorWitnesses`.

Two more vectors are evaluated on the specification only. The further checks
compare both sides on every pattern, and on every two patterns, of a list with all
classes and their boundaries, and check that the reading of the patterns loses
nothing.
-/

open Aeneas Aeneas.Std Result
open KalyxGen.Binary64Directed
open Kalyx.Spec.Binary64
open Kalyx.SpecTests.Binary64
open Kalyx.Statements.Binary64Directed

namespace Kalyx.SpecTests.Binary64Directed.VectorTests

/-- The value that a computation returns; `none` for a panic and for an endless
computation. -/
meta def returned {Output : Type} (r : Result Output) : Option Output :=
  match r.match with
  | .ok value => some value
  | _ => none

/-- Whether `run` returns the expected value for the input of every vector. -/
meta def hold {Input Output Expected : Type} [BEq Expected] (run : Input -> Result Output)
    (read : Output -> Expected) (vectors : List (Prod Input Expected)) : Bool :=
  vectors.all fun v => (returned (run v.1)).map read == some v.2

/-- The patterns of two results. -/
meta def pairOf (r : Prod Datum Datum) : Prod (BitVec 64) (BitVec 64) := (bitsOf r.1, bitsOf r.2)

/-! ## The vectors on the extracted functions -/

#guard hold (fun w => binary64.sign_bit (patternOf w)) id Vectors.signs
#guard hold (fun w => binary64.is_nan (patternOf w)) id Vectors.nans
#guard hold (fun w => binary64.is_infinite (patternOf w)) id Vectors.infinities
#guard hold (fun w => binary64.is_finite (patternOf w)) id Vectors.finites
#guard hold (fun w => binary64.is_zero (patternOf w)) id Vectors.zeros
#guard hold (fun w => binary64.negate (patternOf w)) bitsOf Vectors.negations
#guard hold (fun w => binary64.less (patternOf w.1) (patternOf w.2)) id Vectors.less
#guard hold (fun w => binary64.next_up (patternOf w)) bitsOf Vectors.successors
#guard hold (fun w => binary64.next_down (patternOf w)) bitsOf Vectors.predecessors
#guard hold (fun w => binary64.directed.overflow (patternOf w)) pairOf Vectors.overflows
#guard hold
  (fun w => binary64.directed.residuals (patternOf w.1) (patternOf w.2.1) (patternOf w.2.2))
  pairOf Vectors.residuals

/-! ## The vectors on the specification -/

#guard Vectors.signs.all fun v => signBit v.1 == v.2
#guard Vectors.nans.all fun v => isNanBits v.1 == v.2
#guard Vectors.infinities.all fun v => isInfiniteBits v.1 == v.2
#guard Vectors.finites.all fun v => isFiniteBits v.1 == v.2
#guard Vectors.zeros.all fun v => isZeroBits v.1 == v.2
#guard Vectors.negations.all fun v => negateBits v.1 == v.2
#guard Vectors.less.all fun v => lessBits v.1.1 v.1.2 == v.2
#guard Vectors.successors.all fun v => nextUpBits v.1 == v.2
#guard Vectors.predecessors.all fun v => nextDownBits v.1 == v.2
#guard Vectors.overflows.all fun v => overflowPair v.1 == v.2
#guard Vectors.residuals.all fun v => residualPair v.1.1 v.1.2.1 v.1.2.2 == v.2

/-! ## The vectors of the directed operations -/

#guard Vectors.sums.all fun v => reference.directedAdd v.1.1 v.1.2 == v.2
#guard Vectors.differences.all fun v => reference.directedSub v.1.1 v.1.2 == v.2
#guard Vectors.products.all fun v => reference.directedMul v.1.1 v.1.2 == v.2
#guard Vectors.quotients.all fun v => reference.directedDiv v.1.1 v.1.2 == v.2
#guard Vectors.roots.all fun v => reference.directedSqrt v.1 == v.2

/-! ## Vectors of the specification only

Their exact results are no data, so the two endpoints differ and a wrong direction
on either side is seen. They have no counterpart in `DirectedVectorWitnesses`. -/

/-- `0.1 + 0.2`, whose error is negative: the upper endpoint is the rounded sum. -/
meta def inexactSums : Vectors.Pairs2 :=
  [((0x3fb999999999999a, 0x3fc999999999999a), (0x3fd3333333333333, 0x3fd3333333333334))]

/-- `1 / (-3)`, whose divisor is made positive together with the dividend. -/
meta def inexactQuotients : Vectors.Pairs2 :=
  [((0x3ff0000000000000, 0xc008000000000000), (0xbfd5555555555556, 0xbfd5555555555555))]

#guard inexactSums.all fun v => reference.directedAdd v.1.1 v.1.2 == v.2
#guard inexactQuotients.all fun v => reference.directedDiv v.1.1 v.1.2 == v.2

/-! ## The number of vectors -/

#guard Vectors.signs.length + Vectors.nans.length + Vectors.infinities.length +
  Vectors.finites.length + Vectors.zeros.length + Vectors.negations.length +
  Vectors.less.length == 20
#guard Vectors.successors.length + Vectors.predecessors.length == 14
#guard Vectors.overflows.length + Vectors.residuals.length == 7
#guard Vectors.sums.length + Vectors.differences.length + Vectors.products.length +
  Vectors.quotients.length + Vectors.roots.length == 8
#guard inexactSums.length + inexactQuotients.length == 2

/-! ## Both sides on every boundary -/

/-- Both signs of the zeros, the least, a middle and the largest subnormal
magnitude, the least normal one, `1` and its neighbours, the largest finite one,
the infinities, and NaN with the least, the quiet and the full payload. -/
meta def boundaries : List (BitVec 64) :=
  let magnitudes : List (BitVec 64) :=
    [0x0000000000000000, 0x0000000000000001, 0x0008000000000000, 0x000fffffffffffff,
      0x0010000000000000, 0x3fefffffffffffff, 0x3ff0000000000000, 0x3ff0000000000001,
      0x7fefffffffffffff, 0x7ff0000000000000, 0x7ff0000000000001, 0x7ff8000000000000,
      0x7fffffffffffffff]
  magnitudes ++ magnitudes.map (0x8000000000000000 ||| ·)

/-- Whether a function of the code and one on patterns agree on every boundary. -/
meta def agree {Output Expected : Type} [BEq Expected] (run : Datum -> Result Output)
    (read : Output -> Expected) (value : BitVec 64 -> Expected) : Bool :=
  boundaries.all fun w => (returned (run (patternOf w))).map read == some (value w)

/-- `agree` for the comparisons, on every two boundaries. -/
meta def agree2 (run : Datum -> Datum -> Result Bool)
    (value : BitVec 64 -> BitVec 64 -> Bool) : Bool :=
  boundaries.all fun v => boundaries.all fun w =>
    returned (run (patternOf v) (patternOf w)) == some (value v w)

/-- The residuals that differ in their sign or in being zero: `+0`, `-0`, `1` and
`-1`. -/
meta def signedResiduals : List (BitVec 64) :=
  [0x0000000000000000, 0x8000000000000000, 0x3ff0000000000000, 0xbff0000000000000]

#guard agree binary64.sign_bit id signBit
#guard agree binary64.is_nan id isNanBits
#guard agree binary64.is_infinite id isInfiniteBits
#guard agree binary64.is_finite id isFiniteBits
#guard agree binary64.is_zero id isZeroBits
#guard agree binary64.negate bitsOf negateBits
#guard agree binary64.next_up bitsOf nextUpBits
#guard agree binary64.next_down bitsOf nextDownBits
#guard agree binary64.directed.overflow pairOf overflowPair
#guard agree2 binary64.less lessBits
#guard signedResiduals.all fun down => signedResiduals.all fun up =>
  agree (fun a => binary64.directed.residuals a (patternOf down) (patternOf up)) pairOf
    (fun w => residualPair w down up)

/-! ## The readings lose nothing -/

example (w : BitVec 64) : bitsOf (patternOf w) = w := rfl
example (a : Datum) : patternOf (bitsOf a) = a := rfl

end Kalyx.SpecTests.Binary64Directed.VectorTests
