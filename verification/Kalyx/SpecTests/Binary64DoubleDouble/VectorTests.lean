module

public meta import Kalyx.Statements.Binary64DoubleDouble.Vectors
public meta import Kalyx.SpecTests.Binary64.Reference

/-!
# Executable tests of the extracted double-double arithmetic

Evaluates the vectors of `Kalyx.Statements.Binary64DoubleDouble.Vectors`:
* the 17 vectors of the functions that reach no cut function, on the functions that
  Aeneas extracts from `src/binary64/double_double.rs` and `src/binary64.rs` and on the
  functions of the specification that the refinement statements compare them with;
* the 50 vectors with operands of the functions that call one without a body, on the
  operations of the specification, over the exact rational reference of
  `Kalyx.SpecTests.Binary64.Reference` where they compute with the parts. What the
  extracted functions give on them is part of `DoubleDoubleVectorWitnesses`, as is the
  fault of `nonfinite_input`.

Eleven more vectors are evaluated on the specification only. The further checks compare
the expected results with exact rational arithmetic: the invariant, the error bounds and
the domains of completion. They show that a product and a sum in place of one fused
multiply-add miss the error bound, compare both sides on every boundary pattern, and
check that the readings of the patterns, of the kinds and of the answers lose nothing.
-/

open Aeneas Aeneas.Std Result
open KalyxGen.Binary64DoubleDouble
open Kalyx.Spec.Binary64
open Kalyx.SpecTests.Binary64
open Kalyx.Statements.Binary64DoubleDouble

namespace Kalyx.SpecTests.Binary64DoubleDouble.VectorTests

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

/-- Whether two answers of a constructor are the same value or the same fault. -/
meta def same {A : Type} [BEq A] : Except ScalarFault A -> Except ScalarFault A -> Bool
  | .ok r, .ok s => r == s
  | .error j, .error k => j == k
  | _, _ => false

/-! ## The vectors on the extracted functions -/

#guard hold (fun w => binary64.is_finite (patternOf w)) id Vectors.finites
#guard hold (fun w => binary64.is_zero (patternOf w)) id Vectors.zeros
#guard hold (fun w => binary64.negate (patternOf w)) bitsOf Vectors.negations
#guard hold (fun w => binary64.double_double.finite (patternOf w)) (Option.map bitsOf)
  Vectors.finiteParts
#guard hold (fun d => binary64.double_double.DoubleDouble.high (storedOf d)) bitsOf Vectors.highs
#guard hold (fun d => binary64.double_double.DoubleDouble.low (storedOf d)) bitsOf Vectors.lows
#guard hold (fun d => binary64.double_double.DoubleDouble.negate (storedOf d)) patternsOf
  Vectors.opposites

/-! ## The vectors on the specification -/

#guard Vectors.finites.all fun v => isFiniteBits v.1 == v.2
#guard Vectors.zeros.all fun v => isZeroBits v.1 == v.2
#guard Vectors.negations.all fun v => negateBits v.1 == v.2
#guard Vectors.finiteParts.all fun v => finiteBits v.1 == v.2
#guard Vectors.highs.all fun v => v.1.hi == v.2
#guard Vectors.lows.all fun v => v.1.lo == v.2
#guard Vectors.opposites.all fun v => ddNegate v.1 == v.2
#guard Vectors.conversions.all fun v => same (ddFromBinary64 v.1) v.2
#guard Vectors.normalizations.all fun v => reference.ddNormalize v.1.1 v.1.2 == v.2
#guard Vectors.constructions.all fun v => same (reference.ddFromParts v.1.1 v.1.2) v.2
#guard Vectors.sums.all fun v => reference.ddAdd v.1.1 v.1.2 == v.2
#guard Vectors.differences.all fun v => reference.ddSub v.1.1 v.1.2 == v.2
#guard Vectors.products.all fun v => reference.ddMul v.1.1 v.1.2 == v.2

/-! ## Vectors of the specification only

They have no counterpart in `DoubleDoubleVectorWitnesses`: results with many inexact
steps, operands just outside a threshold, and operands that violate the invariant. -/

/-- Magnitudes that total `2^1022 + 2^-1074`, which still have a result; approximations
of `pi` and `e`; and low parts whose sum is the corner of `normalize`. -/
meta def furtherSums : Vectors.Combinations :=
  [((.mk 0x7fc0000000000000 0x0000000000000000, .mk 0x7fc0000000000000 0x0000000000000001),
      some (.mk 0x7fd0000000000000 0x0000000000000001)),
    ((.mk 0x400921fb54442d18 0x3ca1a62633145c07, .mk 0x4005bf0a8b145769 0x3ca4d57ee2b1013a),
      some (.mk 0x40177082efac4241 0xbca9845aea3aa2bf)),
    ((.mk 0x3ff0000000000000 0xfca8000000000000, .mk 0x3ff0000000000000 0x7fefffffffffffff),
      none)]

/-- The approximations of `pi` and `e`. -/
meta def furtherDifferences : Vectors.Combinations :=
  [((.mk 0x400921fb54442d18 0x3ca1a62633145c07, .mk 0x4005bf0a8b145769 0x3ca4d57ee2b1013a),
      some (.mk 0x3fdb1786497ead78 0xbc797ac57ce52998))]

/-- The approximations of `pi` and `e`; the factors of `splitMul` below; products just
above `2^1022`, which still have a result, and just below `2^-916`; a product inside the
domain of the error bound whose cross terms underflow; one far below that domain; and low
parts whose product overflows. -/
meta def furtherProducts : Vectors.Combinations :=
  [((.mk 0x400921fb54442d18 0x3ca1a62633145c07, .mk 0x4005bf0a8b145769 0x3ca4d57ee2b1013a),
      some (.mk 0x402114580b45d475 0xbcc867bdea1974bc)),
    ((.mk 0x3ff0000000000001 0x3c9ffffffffffffd, .mk 0x3ff0000000000001 0x3c9fffffffffffff),
      some (.mk 0x3ff0000000000003 0x3970000000000000)),
    ((.mk 0x5fe0000000000000 0x0000000000000000, .mk 0x5fe0000000000000 0x0000000000000001),
      some (.mk 0x7fd0000000000000 0x1cc0000000000000)),
    ((.mk 0x2350000000000000 0x0000000000000000, .mk 0x2350000000000000 0x8000000000000001),
      some (.mk 0x06b0000000000000 0x0000000000000000)),
    ((.mk 0x23d0000000000000 0x0170000000000000, .mk 0x23d0000000000000 0x0170000000000000),
      some (.mk 0x07b0000000000000 0x0000000000000000)),
    ((.mk 0x2000000000000000 0x1b00000000000000, .mk 0x2000000000000000 0x0000000000000000),
      some (.mk 0x0010000000000000 0x0000000000000000)),
    ((.mk 0x3ff0000000000000 0x6570000000000000, .mk 0x3ff0000000000000 0x6570000000000000),
      none)]

#guard furtherSums.all fun v => reference.ddAdd v.1.1 v.1.2 == v.2
#guard furtherDifferences.all fun v => reference.ddSub v.1.1 v.1.2 == v.2
#guard furtherProducts.all fun v => reference.ddMul v.1.1 v.1.2 == v.2

/-! ## The number of vectors -/

#guard Vectors.finites.length + Vectors.zeros.length + Vectors.negations.length +
  Vectors.finiteParts.length + Vectors.highs.length + Vectors.lows.length +
  Vectors.opposites.length == 17
#guard Vectors.conversions.length + Vectors.normalizations.length +
  Vectors.constructions.length + Vectors.sums.length + Vectors.differences.length +
  Vectors.products.length == 50
#guard furtherSums.length + furtherDifferences.length + furtherProducts.length == 11

/-! ## The expected results in exact arithmetic -/

/-- The exact value of a stored number. -/
meta def value (d : DoubleDoubleBits) : Rat := exact d.hi + exact d.lo

meta def magnitude (q : Rat) : Rat := if q < 0 then -q else q

/-- The invariant of a stored number, evaluated: finite parts, a high part that is the
rounding of the value, and `+0` for a zero low part. -/
meta def standard (d : DoubleDoubleBits) : Bool :=
  isFiniteBits d.hi && isFiniteBits d.lo &&
    equalBits (roundNearest false (value d)) d.hi && (!isZeroBits d.lo || d.lo == zeroBits false)

/-- Whether `r` lies within the relative error `eps` of the exact `v`. -/
meta def within (r v eps : Rat) : Bool := decide (magnitude (r - v) <= eps * magnitude v)

meta def u : Rat := pow2 (-53)
meta def addError : Rat := 3 * u * u + 13 * u * u * u
meta def mulError : Rat := 4 * u * u

/-- The domain on which a sum has a result: the magnitudes total at most `2^1022`. -/
meta def inSum (x y : Rat) : Bool := decide (magnitude x + magnitude y <= pow2 1022)

/-- Whether both operands of a vector satisfy the invariant. -/
meta def valid (v : Prod (Prod DoubleDoubleBits DoubleDoubleBits) (Option DoubleDoubleBits)) :
    Bool :=
  standard v.1.1 && standard v.1.2

/-- The obligation of an operation on one vector. Every result satisfies the invariant.
On operands that satisfy it, a result is within `eps` of `target` where `bounded` holds,
and there is one where `complete` holds. -/
meta def meets (target : Rat -> Rat -> Rat) (eps : Rat) (bounded complete : Rat -> Rat -> Bool)
    (v : Prod (Prod DoubleDoubleBits DoubleDoubleBits) (Option DoubleDoubleBits)) : Bool :=
  let x := value v.1.1
  let y := value v.1.2
  match v.2 with
  | some r => standard r && (!valid v || !bounded x y || within (value r) (target x y) eps)
  | none => !valid v || !complete x y

#guard (Vectors.sums ++ furtherSums).all (meets (· + ·) addError (fun _ _ => true) inSum)
#guard (Vectors.differences ++ furtherDifferences).all
  (meets (· - ·) addError (fun _ _ => true) inSum)
#guard (Vectors.products ++ furtherProducts).all
  (meets (· * ·) mulError
    (fun x y => decide (x * y = 0) || decide (pow2 (-916) <= magnitude (x * y)))
    (fun x y => decide (magnitude (x * y) <= pow2 1022)))
-- The operands of all but the last sum and the last product satisfy the invariant.
#guard [Vectors.sums ++ furtherSums, Vectors.differences ++ furtherDifferences,
  Vectors.products ++ furtherProducts].map (fun l => (l.filter valid).length) == [15, 6, 16]

-- A constructor loses nothing: its number has exactly the sum of the parts, only a part
-- that is not finite is a fault, and magnitudes in the domain of a sum never give `None`.
#guard Vectors.conversions.all fun v =>
  match v.2 with
  | .ok d => standard d && d.hi == v.1 && value d == exact v.1
  | .error _ => !isFiniteBits v.1
#guard Vectors.constructions.all fun v =>
  match v.2 with
  | .ok (some d) => standard d && value d == exact v.1.1 + exact v.1.2
  | .ok none => isFiniteBits v.1.1 && isFiniteBits v.1.2 && !inSum (exact v.1.1) (exact v.1.2)
  | .error _ => !(isFiniteBits v.1.1 && isFiniteBits v.1.2)
#guard Vectors.opposites.all fun v => standard v.2 && value v.2 == -value v.1

/-! ## A product and a sum in place of the first fused multiply-add -/

/-- `ddMul` with the first fused multiply-add split into a product and a sum, each
rounded. -/
meta def splitMul (a b : DoubleDoubleBits) : Option DoubleDoubleBits := do
  let r := reference.twoProduct a.hi b.hi
  let ch <- finiteBits r.1
  let cl1 <- finiteBits r.2
  let tl0 <- finiteBits (reference.mul a.lo b.lo)
  let tl1 <- finiteBits (reference.add (reference.mul a.hi b.lo) tl0)
  let cl2 <- finiteBits (reference.fma a.lo b.hi tl1)
  let cl3 <- finiteBits (reference.add cl1 cl2)
  reference.ddNormalize ch cl3

-- The factors `(1 + 2^-52, 2^-53 - 3 * 2^-106)` and `(1 + 2^-52, 2^-53 - 2^-106)` are
-- stored numbers. The product of the algorithm, the second of `furtherProducts`, is within
-- `4 u^2`; the one of `splitMul` is a stored number too, and it is not.
#guard
  let a : DoubleDoubleBits := .mk 0x3ff0000000000001 0x3c9ffffffffffffd
  let b : DoubleDoubleBits := .mk 0x3ff0000000000001 0x3c9fffffffffffff
  let fused : DoubleDoubleBits := .mk 0x3ff0000000000003 0x3970000000000000
  let split : DoubleDoubleBits := .mk 0x3ff0000000000003 0x0000000000000000
  valid ((a, b), some fused) && reference.ddMul a b == some fused &&
    within (value fused) (value a * value b) mulError &&
    splitMul a b == some split && standard split &&
    !within (value split) (value a * value b) mulError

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
    (read : Output -> Expected) (expected : BitVec 64 -> Expected) : Bool :=
  boundaries.all fun w => (returned (run (patternOf w))).map read == some (expected w)

/-- `agree` for a function of one stored number, on every two boundaries as its parts,
valid or not. -/
meta def agreeStored {Output Expected : Type} [BEq Expected] (run : Stored -> Result Output)
    (read : Output -> Expected) (expected : DoubleDoubleBits -> Expected) : Bool :=
  boundaries.all fun h => boundaries.all fun l =>
    (returned (run (storedOf (.mk h l)))).map read == some (expected (.mk h l))

#guard agree binary64.is_finite id isFiniteBits
#guard agree binary64.is_zero id isZeroBits
#guard agree binary64.negate bitsOf negateBits
#guard agree binary64.double_double.finite (Option.map bitsOf) finiteBits
#guard agreeStored binary64.double_double.DoubleDouble.high bitsOf (·.hi)
#guard agreeStored binary64.double_double.DoubleDouble.low bitsOf (·.lo)
#guard agreeStored binary64.double_double.DoubleDouble.negate patternsOf ddNegate

/-! ## The readings lose nothing

The kinds are compared by name, so that two of them cannot change places, and a value of
the code is never the answer that the specification gives as a fault. -/

example (w : BitVec 64) : bitsOf (patternOf w) = w := rfl
example (a : Datum) : patternOf (bitsOf a) = a := rfl
example (d : DoubleDoubleBits) : patternsOf (storedOf d) = d := rfl
example (d : Stored) : storedOf (patternsOf d) = d := rfl

example : kindOf .invalidInterval = .InvalidInterval := rfl
example : kindOf .divisionByZero = .DivisionByZero := rfl
example : kindOf .outsideDomain = .OutsideDomain := rfl

example (e : Failure) (d : DoubleDoubleBits) : Not (Answers patternsOf (.Err e) (.ok d)) := id
example (d : Stored) (k : ScalarFault) : Not (Answers patternsOf (.Ok d) (.error k)) := id

end Kalyx.SpecTests.Binary64DoubleDouble.VectorTests
