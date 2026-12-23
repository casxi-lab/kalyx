module

public meta import Kalyx.Statements.Binary64.EftVectors
public meta import Kalyx.Spec.Binary64.Neighbours
public meta import Kalyx.SpecTests.Binary64.Reference

/-!
# Executable tests of the extracted scalar code

Evaluates the vectors of `Kalyx.Statements.Binary64.EftVectors`:
* the 53 vectors of the integer functions on the functions that Aeneas extracts
  from `src/binary64.rs`, and on the functions of the specification that the
  refinement statements compare them with;
* the 4 vectors of `two_sum` and `two_product`, which call operations without a
  body, on the transformations of the specification over the exact rational
  reference of `Kalyx.SpecTests.Binary64.Reference`. What the extracted functions
  give on them is part of `EftVectorWitnesses`.

The further checks compare both sides on every pattern, and on every two patterns,
of a list with all classes and their boundaries, and check that the reading of the
patterns and of the classes loses nothing.
-/

open Aeneas Aeneas.Std Result
open KalyxGen.Binary64Eft
open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64
open Kalyx.Statements.Binary64.EftCode

namespace Kalyx.SpecTests.Binary64.EftVectorTests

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

/-! ## The vectors on the extracted functions -/

#guard hold (fun w => binary64.Binary64.from_bits (UScalar.mk w)) bitsOf EftVectors.fromBits
#guard hold (fun w => binary64.Binary64.to_bits (patternOf w)) (fun r => r.bv) EftVectors.toBits
#guard hold (fun w => binary64.classify (patternOf w)) classOf EftVectors.classes
#guard hold (fun w => binary64.sign_bit (patternOf w)) id EftVectors.signs
#guard hold (fun w => binary64.is_nan (patternOf w)) id EftVectors.nans
#guard hold (fun w => binary64.is_infinite (patternOf w)) id EftVectors.infinities
#guard hold (fun w => binary64.is_finite (patternOf w)) id EftVectors.finites
#guard hold (fun w => binary64.is_zero (patternOf w)) id EftVectors.zeros
#guard hold (fun w => binary64.negate (patternOf w)) bitsOf EftVectors.negations
#guard hold (fun w => binary64.abs (patternOf w)) bitsOf EftVectors.magnitudes
#guard hold (fun w => binary64.next_up (patternOf w)) bitsOf EftVectors.successors
#guard hold (fun w => binary64.next_down (patternOf w)) bitsOf EftVectors.predecessors
#guard hold (fun w => binary64.less (patternOf w.1) (patternOf w.2)) id EftVectors.less
#guard hold (fun w => binary64.less_or_equal (patternOf w.1) (patternOf w.2)) id
  EftVectors.lessOrEqual
#guard hold (fun w => binary64.equal (patternOf w.1) (patternOf w.2)) id EftVectors.equal
#guard hold (fun w => binary64.identical (patternOf w.1) (patternOf w.2)) id EftVectors.identical

/-! ## The vectors on the specification -/

#guard EftVectors.classes.all fun v => classifyBits v.1 == v.2
#guard EftVectors.signs.all fun v => signBit v.1 == v.2
#guard EftVectors.nans.all fun v => isNanBits v.1 == v.2
#guard EftVectors.infinities.all fun v => isInfiniteBits v.1 == v.2
#guard EftVectors.finites.all fun v => isFiniteBits v.1 == v.2
#guard EftVectors.zeros.all fun v => isZeroBits v.1 == v.2
#guard EftVectors.negations.all fun v => negateBits v.1 == v.2
#guard EftVectors.magnitudes.all fun v => absBits v.1 == v.2
#guard EftVectors.successors.all fun v => nextUpBits v.1 == v.2
#guard EftVectors.predecessors.all fun v => nextDownBits v.1 == v.2
#guard EftVectors.less.all fun v => lessBits v.1.1 v.1.2 == v.2
#guard EftVectors.lessOrEqual.all fun v => lessOrEqualBits v.1.1 v.1.2 == v.2
#guard EftVectors.equal.all fun v => equalBits v.1.1 v.1.2 == v.2
#guard EftVectors.identical.all fun v => identicalBits v.1.1 v.1.2 == v.2

/-! ## The vectors of the error-free transformations

The exact sum or product of the operands is the exact sum of the results, and the
results are those of the transformations over the reference. -/

#guard EftVectors.twoSum.all fun v => reference.twoSum v.1.1 v.1.2 == v.2
#guard EftVectors.twoProduct.all fun v => reference.twoProduct v.1.1 v.1.2 == v.2
#guard EftVectors.twoSum.all fun v => exact v.2.1 + exact v.2.2 == exact v.1.1 + exact v.1.2
#guard EftVectors.twoProduct.all fun v => exact v.2.1 + exact v.2.2 == exact v.1.1 * exact v.1.2

/-! ## The number of vectors -/

#guard EftVectors.fromBits.length + EftVectors.toBits.length + EftVectors.classes.length == 9
#guard EftVectors.signs.length + EftVectors.nans.length + EftVectors.infinities.length +
  EftVectors.finites.length + EftVectors.zeros.length + EftVectors.negations.length +
  EftVectors.magnitudes.length == 14
#guard EftVectors.successors.length + EftVectors.predecessors.length == 11
#guard EftVectors.less.length + EftVectors.lessOrEqual.length + EftVectors.equal.length +
  EftVectors.identical.length == 19
#guard EftVectors.twoSum.length + EftVectors.twoProduct.length == 4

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

#guard agree binary64.classify classOf classifyBits
#guard agree binary64.sign_bit id signBit
#guard agree binary64.is_nan id isNanBits
#guard agree binary64.is_infinite id isInfiniteBits
#guard agree binary64.is_finite id isFiniteBits
#guard agree binary64.is_zero id isZeroBits
#guard agree binary64.negate bitsOf negateBits
#guard agree binary64.abs bitsOf absBits
#guard agree binary64.next_up bitsOf nextUpBits
#guard agree binary64.next_down bitsOf nextDownBits
#guard agree2 binary64.less lessBits
#guard agree2 binary64.less_or_equal lessOrEqualBits
#guard agree2 binary64.equal equalBits
#guard agree2 binary64.identical identicalBits

/-! ## The readings lose nothing -/

example (w : BitVec 64) : bitsOf (patternOf w) = w := rfl
example (a : Datum) : patternOf (bitsOf a) = a := rfl
example (c d : KalyxGen.Binary64Eft.binary64.Binary64Class) (h : classOf c = classOf d) :
    c = d := by
  cases c <;> cases d <;> first | rfl | cases h

end Kalyx.SpecTests.Binary64.EftVectorTests
