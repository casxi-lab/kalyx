module

public import Kalyx.Statements.Binary64.EftCode

/-!
# Concrete results of the extracted scalar code

Vectors for the functions of `src/binary64.rs` and of
`src/binary64/error_free.rs`: operands as 64-bit patterns, with the result that
the contract (`docs/components/binary64/contract.md`, FP-R01, FP-R03 and FP-R07)
prescribes, down to the bits. `EftVectorWitnesses` states that the extracted
functions give these results. The 53 vectors of the integer functions have no
premise, and `Kalyx.SpecTests.Binary64.EftVectorTests` evaluates the same lists.
`two_sum` and `two_product` call operations without a body, so their 4 vectors
cannot be evaluated; they are stated under the premises of
`Kalyx.Statements.Binary64.EftCode`, for every provider, and the same tests
compare their expected results with exact rational arithmetic.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64Eft
open Kalyx.Spec.Binary64

namespace Kalyx.Statements.Binary64

open EftCode

namespace EftVectors

/-- A pattern and the pattern that a function returns for it. -/
abbrev Steps := List (Prod (BitVec 64) (BitVec 64))

/-- A pattern and the answer of a predicate on it. -/
abbrev Answers := List (Prod (BitVec 64) Bool)

/-- Two patterns and the answer of a comparison of them. -/
abbrev Comparisons := List (Prod (Prod (BitVec 64) (BitVec 64)) Bool)

/-- Two patterns and the two patterns of a transformation of them. -/
abbrev Transformations := List (Prod (Prod (BitVec 64) (BitVec 64)) (Prod (BitVec 64) (BitVec 64)))

/-! ## Patterns, classes and signs -/

/-- `from_bits` keeps the sign bit. -/
def fromBits : Steps := [(0x8000000000000000, 0x8000000000000000)]

/-- `to_bits` keeps the sign and the payload of a NaN. -/
def toBits : Steps := [(0xfff8000000000001, 0xfff8000000000001)]

/-- The five classes on both sides of their boundaries. -/
def classes : List (Prod (BitVec 64) Binary64Class) :=
  [(0x0000000000000000, .zero), (0x0000000000000001, .subnormal),
    (0x000fffffffffffff, .subnormal), (0x0010000000000000, .normal),
    (0x7fefffffffffffff, .normal), (0xfff0000000000000, .infinite),
    (0x7ff0000000000001, .nan)]

/-- `+0` and `-0`. -/
def signs : Answers := [(0x0000000000000000, false), (0x8000000000000000, true)]

/-- The least NaN magnitude and the infinity below it. -/
def nans : Answers := [(0x7ff0000000000001, true), (0x7ff0000000000000, false)]

/-- `-inf` and a negative NaN. -/
def infinities : Answers := [(0xfff0000000000000, true), (0xfff8000000000000, false)]

/-- The largest finite datum and the infinity above it. -/
def finites : Answers := [(0x7fefffffffffffff, true), (0x7ff0000000000000, false)]

/-- `-0` and the least positive datum. -/
def zeros : Answers := [(0x8000000000000000, true), (0x0000000000000001, false)]

/-- `-(+0)` is `-0`, and the sign of a NaN is flipped too. -/
def negations : Steps :=
  [(0x0000000000000000, 0x8000000000000000), (0x7ff8000000000000, 0xfff8000000000000)]

/-- `|-1|` is `1`, and the sign of a NaN is cleared too. -/
def magnitudes : Steps :=
  [(0xbff0000000000000, 0x3ff0000000000000), (0xfff8000000000000, 0x7ff8000000000000)]

/-! ## Neighbours -/

/-- `next_up` at `+0`, the least negative magnitude, `1`, `-1`, the largest
finite datum, `+inf` and NaN. -/
def successors : Steps :=
  [(0x0000000000000000, 0x0000000000000001), (0x8000000000000001, 0x8000000000000000),
    (0x3ff0000000000000, 0x3ff0000000000001), (0xbff0000000000000, 0xbfefffffffffffff),
    (0x7fefffffffffffff, 0x7ff0000000000000), (0x7ff0000000000000, 0x7ff0000000000000),
    (0x7ff8000000000000, 0x7ff8000000000000)]

/-- `next_down` at `+0`, the least positive magnitude, the least finite datum and
`-inf`. -/
def predecessors : Steps :=
  [(0x0000000000000000, 0x8000000000000001), (0x0000000000000001, 0x0000000000000000),
    (0xffefffffffffffff, 0xfff0000000000000), (0xfff0000000000000, 0xfff0000000000000)]

/-! ## Comparisons -/

/-- `less`: `1` and its successor, `-2` and `-1`, `-1` and `1`, `-0` and `+0`,
`1` and `-1`, NaN and `1`. -/
def less : Comparisons :=
  [((0x3ff0000000000000, 0x3ff0000000000001), true),
    ((0xc000000000000000, 0xbff0000000000000), true),
    ((0xbff0000000000000, 0x3ff0000000000000), true),
    ((0x8000000000000000, 0x0000000000000000), false),
    ((0x3ff0000000000000, 0xbff0000000000000), false),
    ((0x7ff8000000000000, 0x3ff0000000000000), false)]

/-- `less_or_equal`: equal operands of both signs, the infinities in both orders,
`+0` and `-0`, and `1` and NaN. -/
def lessOrEqual : Comparisons :=
  [((0x3ff0000000000000, 0x3ff0000000000000), true),
    ((0xbff0000000000000, 0xbff0000000000000), true),
    ((0xfff0000000000000, 0x7ff0000000000000), true),
    ((0x0000000000000000, 0x8000000000000000), true),
    ((0x7ff0000000000000, 0xfff0000000000000), false),
    ((0x3ff0000000000000, 0x7ff8000000000000), false)]

/-- `equal`: `-0 = +0`, `1 = 1`, `1` and its successor, and NaN, which does not
equal itself. -/
def equal : Comparisons :=
  [((0x8000000000000000, 0x0000000000000000), true),
    ((0x3ff0000000000000, 0x3ff0000000000000), true),
    ((0x3ff0000000000000, 0x3ff0000000000001), false),
    ((0x7ff8000000000000, 0x7ff8000000000000), false)]

/-- `identical`: `+0` and itself, `+0` and `-0`, and two NaN patterns, which are
one value. -/
def identical : Comparisons :=
  [((0x0000000000000000, 0x0000000000000000), true),
    ((0x0000000000000000, 0x8000000000000000), false),
    ((0x7ff8000000000000, 0xfff8000000000000), true)]

/-! ## Error-free transformations -/

/-- `two_sum`: `1 + 2 ^ (-53)`, a tie that rounds to `1`; `1 + 2 ^ (-1074)`; and
`(-0) + (-0)`, whose error is `+0`. -/
def twoSum : Transformations :=
  [((0x3ff0000000000000, 0x3ca0000000000000), (0x3ff0000000000000, 0x3ca0000000000000)),
    ((0x3ff0000000000000, 0x0000000000000001), (0x3ff0000000000000, 0x0000000000000001)),
    ((0x8000000000000000, 0x8000000000000000), (0x8000000000000000, 0x0000000000000000))]

/-- `two_product`: `(1 + 2 ^ (-52)) * 2 ^ (-500)` times `(1 + 2 ^ (-52)) * 2 ^ (-469)`.
The product lies just above `2 ^ (-969)`, and its error `2 ^ (-1073)` is
subnormal. -/
def twoProduct : Transformations :=
  [((0x20b0000000000001, 0x22a0000000000001), (0x0360000000000002, 0x0000000000000002))]

/-- `run` returns on the input of every vector, and `read` of its result is the
expected value. -/
def Hold {Input Output Expected : Type} (run : Input -> Result Output)
    (read : Output -> Expected) (vectors : List (Prod Input Expected)) : Prop :=
  forall v, List.Mem v vectors -> spec (run v.1) fun r => read r = v.2

end EftVectors

/-- The extracted functions give the results of the 57 vectors above. `two_sum`
is taken under the premises on `add` and `sub`, and `two_product` under those on
`mul` and `fma`; no vector of theirs has a NaN result, so their results are
determined to the bit. -/
def EftVectorWitnesses : Prop :=
  EftVectors.Hold (fun w => binary64.Binary64.from_bits (UScalar.mk w)) bitsOf
    EftVectors.fromBits /\
  EftVectors.Hold (fun w => binary64.Binary64.to_bits (patternOf w)) (fun r => r.bv)
    EftVectors.toBits /\
  EftVectors.Hold (fun w => binary64.classify (patternOf w)) classOf EftVectors.classes /\
  EftVectors.Hold (fun w => binary64.sign_bit (patternOf w)) id EftVectors.signs /\
  EftVectors.Hold (fun w => binary64.is_nan (patternOf w)) id EftVectors.nans /\
  EftVectors.Hold (fun w => binary64.is_infinite (patternOf w)) id EftVectors.infinities /\
  EftVectors.Hold (fun w => binary64.is_finite (patternOf w)) id EftVectors.finites /\
  EftVectors.Hold (fun w => binary64.is_zero (patternOf w)) id EftVectors.zeros /\
  EftVectors.Hold (fun w => binary64.negate (patternOf w)) bitsOf EftVectors.negations /\
  EftVectors.Hold (fun w => binary64.abs (patternOf w)) bitsOf EftVectors.magnitudes /\
  EftVectors.Hold (fun w => binary64.next_up (patternOf w)) bitsOf EftVectors.successors /\
  EftVectors.Hold (fun w => binary64.next_down (patternOf w)) bitsOf EftVectors.predecessors /\
  EftVectors.Hold (fun w => binary64.less (patternOf w.1) (patternOf w.2)) id
    EftVectors.less /\
  EftVectors.Hold (fun w => binary64.less_or_equal (patternOf w.1) (patternOf w.2)) id
    EftVectors.lessOrEqual /\
  EftVectors.Hold (fun w => binary64.equal (patternOf w.1) (patternOf w.2)) id
    EftVectors.equal /\
  EftVectors.Hold (fun w => binary64.identical (patternOf w.1) (patternOf w.2)) id
    EftVectors.identical /\
  (forall P : Primitives, P.Refines -> DeliversAdd P -> DeliversSub P ->
    EftVectors.Hold (fun w => binary64.error_free.two_sum (patternOf w.1) (patternOf w.2))
      (fun r => (bitsOf r.1, bitsOf r.2)) EftVectors.twoSum) /\
  (forall P : Primitives, P.Refines -> DeliversMul P -> DeliversFma P ->
    EftVectors.Hold (fun w => binary64.error_free.two_product (patternOf w.1) (patternOf w.2))
      (fun r => (bitsOf r.1, bitsOf r.2)) EftVectors.twoProduct)

end Kalyx.Statements.Binary64

end
