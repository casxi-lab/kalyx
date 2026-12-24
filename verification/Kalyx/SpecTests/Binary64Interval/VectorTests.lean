module

public meta import Kalyx.Statements.Binary64Interval.Vectors
public meta import Kalyx.SpecTests.Binary64.Reference

/-!
# Executable tests of the extracted intervals

Evaluates the vectors of `Kalyx.Statements.Binary64Interval.Vectors`:
* the 23 vectors of the functions that reach no cut function on the functions that
  Aeneas extracts from `src/binary64/interval.rs`, and on the functions of the
  specification that the refinement statements compare them with;
* the 34 vectors of the other functions, which call one without a body, on the
  operations of the specification, over the exact rational reference of
  `Kalyx.SpecTests.Binary64.Reference` where they compute with the endpoints. What
  the extracted functions give on them is part of `IntervalVectorWitnesses`.

Six more vectors are evaluated on the specification only. The further checks
compare both sides on every pattern, and on every two patterns, of a list with all
classes and their boundaries, and check that the readings of the patterns, of the
intervals, of the kinds and of the answers lose nothing and confuse nothing.
-/

open Aeneas Aeneas.Std Result
open KalyxGen.Binary64Interval
open Kalyx.Spec.Binary64
open Kalyx.Spec.Fields (ZeroTest)
open Kalyx.SpecTests.Binary64
open Kalyx.Statements.Binary64Interval

namespace Kalyx.SpecTests.Binary64Interval.VectorTests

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

/-- Whether the constructor gives the expected interval or the expected fault. -/
meta def constructs : Except ScalarFault IntervalBits -> Except ScalarFault IntervalBits -> Bool
  | .ok K, .ok L => K == L
  | .error j, .error k => j == k
  | _, _ => false

/-! ## The vectors on the extracted functions -/

#guard hold (fun w => binary64.interval.positive_zero (patternOf w)) bitsOf Vectors.positiveZeros
#guard hold (fun w => binary64.interval.minimum (patternOf w.1) (patternOf w.2)) bitsOf
  Vectors.minima
#guard hold (fun w => binary64.interval.maximum (patternOf w.1) (patternOf w.2)) bitsOf
  Vectors.maxima
#guard hold
  (fun w => binary64.interval.Binary64Interval.endpoints (patternOf w.1) (patternOf w.2))
  intervalOf Vectors.endpoints
#guard hold (fun w => binary64.interval.Binary64Interval.impl.lower (storedOf w)) bitsOf
  Vectors.lowers
#guard hold (fun w => binary64.interval.Binary64Interval.impl.upper (storedOf w)) bitsOf
  Vectors.uppers
#guard hold (fun w => binary64.interval.Binary64Interval.is_zero (storedOf w)) answerOf
  Vectors.zeroTests
#guard hold (fun w => binary64.interval.Binary64Interval.negate (storedOf w)) intervalOf
  Vectors.negations

/-! ## The vectors on the specification -/

#guard Vectors.positiveZeros.all fun v => positiveZeroBits v.1 == v.2
#guard Vectors.minima.all fun v => minimumBits v.1.1 v.1.2 == v.2
#guard Vectors.maxima.all fun v => maximumBits v.1.1 v.1.2 == v.2
#guard Vectors.endpoints.all fun v => intervalEndpoints v.1.1 v.1.2 == v.2
#guard Vectors.lowers.all fun v => v.1.lower == v.2
#guard Vectors.uppers.all fun v => v.1.upper == v.2
#guard Vectors.zeroTests.all fun v => intervalIsZero v.1 == v.2
#guard Vectors.negations.all fun v => intervalNegate v.1 == v.2

/-! ## The vectors of the constructor and of the operations -/

#guard Vectors.constructions.all fun v => constructs (newInterval v.1.1 v.1.2) v.2
#guard Vectors.endpointProducts.all fun v => reference.endpointProduct v.1.1 v.1.2 == v.2
#guard Vectors.sums.all fun v => reference.intervalAdd v.1.1 v.1.2 == v.2
#guard Vectors.differences.all fun v => reference.intervalSub v.1.1 v.1.2 == v.2
#guard Vectors.products.all fun v => reference.intervalMul v.1.1 v.1.2 == v.2
#guard Vectors.reciprocals.all fun v => reference.intervalRecip v.1 == v.2
#guard Vectors.quotients.all fun v => reference.intervalDiv v.1.1 v.1.2 == v.2
#guard Vectors.roots.all fun v => reference.intervalSqrt v.1 == v.2

/-! ## Vectors of the specification only

In each of them a wrong pair of endpoints, a wrong direction or a rounded reciprocal
changes the result. They have no counterpart in `IntervalVectorWitnesses`. -/

/-- `[2, 3] * [5, 7]`, two positive operands, and `[-2, 3] * [-5, 7]`, two operands
around zero, whose lower endpoint is the lesser of `-14` and `-15`. -/
meta def boundedProducts : Vectors.Combinations :=
  [((.mk 0x4000000000000000 0x4008000000000000, .mk 0x4014000000000000 0x401c000000000000),
      .mk 0x4024000000000000 0x4035000000000000),
    ((.mk 0xc000000000000000 0x4008000000000000, .mk 0xc014000000000000 0x401c000000000000),
      .mk 0xc02e000000000000 0x4035000000000000)]

/-- The reciprocal of `3`, which lies between two data. -/
meta def inexactReciprocals : List (Prod IntervalBits (IntervalOutcome IntervalBits)) :=
  [(.mk 0x4008000000000000 0x4008000000000000, .value (.mk 0x3fd5555555555555 0x3fd5555555555556))]

/-- `3 / 3`, which is `1` when the quotient is rounded once and wider through a
rounded reciprocal, and `1 / 3`, which lies between two data. -/
meta def pointQuotients :
    List (Prod (Prod IntervalBits IntervalBits) (IntervalOutcome IntervalBits)) :=
  [((.mk 0x4008000000000000 0x4008000000000000, .mk 0x4008000000000000 0x4008000000000000),
      .value (.mk 0x3ff0000000000000 0x3ff0000000000000)),
    ((.mk 0x3ff0000000000000 0x3ff0000000000000, .mk 0x4008000000000000 0x4008000000000000),
      .value (.mk 0x3fd5555555555555 0x3fd5555555555556))]

/-- The square root of `2`, which lies between two data. -/
meta def inexactRoots : List (Prod IntervalBits (IntervalOutcome IntervalBits)) :=
  [(.mk 0x4000000000000000 0x4000000000000000, .value (.mk 0x3ff6a09e667f3bcc 0x3ff6a09e667f3bcd))]

#guard boundedProducts.all fun v => reference.intervalMul v.1.1 v.1.2 == v.2
#guard inexactReciprocals.all fun v => reference.intervalRecip v.1 == v.2
#guard pointQuotients.all fun v => reference.intervalDiv v.1.1 v.1.2 == v.2
#guard inexactRoots.all fun v => reference.intervalSqrt v.1 == v.2

/-! ## The number of vectors -/

#guard Vectors.positiveZeros.length + Vectors.minima.length + Vectors.maxima.length +
  Vectors.endpoints.length + Vectors.lowers.length + Vectors.uppers.length +
  Vectors.zeroTests.length + Vectors.negations.length == 23
#guard Vectors.constructions.length + Vectors.endpointProducts.length + Vectors.sums.length +
  Vectors.differences.length + Vectors.products.length + Vectors.reciprocals.length +
  Vectors.quotients.length + Vectors.roots.length == 34
#guard boundedProducts.length + inexactReciprocals.length + pointQuotients.length +
  inexactRoots.length == 6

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

/-- `agree` for two operands, on every two boundaries. -/
meta def agree2 {Output Expected : Type} [BEq Expected] (run : Datum -> Datum -> Result Output)
    (read : Output -> Expected) (value : BitVec 64 -> BitVec 64 -> Expected) : Bool :=
  boundaries.all fun v => boundaries.all fun w =>
    (returned (run (patternOf v) (patternOf w))).map read == some (value v w)

/-- `agree2` for a function of one interval, on every pair of boundaries as its
endpoints, valid or not. -/
meta def agreeInterval {Output Expected : Type} [BEq Expected] (run : Stored -> Result Output)
    (read : Output -> Expected) (value : IntervalBits -> Expected) : Bool :=
  agree2 (fun a b => run { lower := a, upper := b }) read fun v w => value (.mk v w)

#guard agree binary64.sign_bit id signBit
#guard agree binary64.is_nan id isNanBits
#guard agree binary64.is_infinite id isInfiniteBits
#guard agree binary64.is_zero id isZeroBits
#guard agree binary64.negate bitsOf negateBits
#guard agree2 binary64.less id lessBits
#guard agree2 binary64.equal id equalBits
#guard agree binary64.interval.positive_zero bitsOf positiveZeroBits
#guard agree2 binary64.interval.minimum bitsOf minimumBits
#guard agree2 binary64.interval.maximum bitsOf maximumBits
#guard agree2 binary64.interval.Binary64Interval.endpoints intervalOf intervalEndpoints
#guard agreeInterval binary64.interval.Binary64Interval.impl.lower bitsOf (·.lower)
#guard agreeInterval binary64.interval.Binary64Interval.impl.upper bitsOf (·.upper)
#guard agreeInterval binary64.interval.Binary64Interval.is_zero answerOf intervalIsZero
#guard agreeInterval binary64.interval.Binary64Interval.negate intervalOf intervalNegate

/-! ## The readings lose nothing

The kinds and the answers are compared by name, so that two of them cannot change
places. -/

example (w : BitVec 64) : bitsOf (patternOf w) = w := rfl
example (a : Datum) : patternOf (bitsOf a) = a := rfl
example (I : IntervalBits) : intervalOf (storedOf I) = I := rfl
example (I : Stored) : storedOf (intervalOf I) = I := rfl

example : kindOf .invalidInterval = .InvalidInterval := rfl
example : kindOf .divisionByZero = .DivisionByZero := rfl
example : kindOf .outsideDomain = .OutsideDomain := rfl

example : answerOf .Zero = .zero := rfl
example : answerOf .Nonzero = .nonzero := rfl
example : answerOf (.Undecided ()) = .undecided () := rfl

end Kalyx.SpecTests.Binary64Interval.VectorTests
