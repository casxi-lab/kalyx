module

public import Kalyx.Statements.Binary64Directed.Code

/-!
# Concrete results of the extracted directed rounding

Vectors for the bit functions of `src/binary64.rs` that directed rounding uses
and for the functions of `src/binary64/directed.rs`: operands as 64-bit patterns,
with the result that the contract (`docs/components/binary64/contract.md`, FP-R01
and FP-R03) prescribes, down to the bits. `DirectedVectorWitnesses` states that
the extracted functions give these results. The 41 vectors of the bit functions,
of `overflow` and of `residuals` have no premise, and
`Kalyx.SpecTests.Binary64Directed.VectorTests` evaluates the same lists. The five
helpers call functions without a body, so their 8 vectors cannot be evaluated;
they are stated under the premises of `Kalyx.Statements.Binary64Directed.Code`,
for every provider, and the same tests compare their expected results with the
specification over exact rational arithmetic.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64Directed
open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64Directed.Delivery

namespace Kalyx.Statements.Binary64Directed

namespace Vectors

/-- A pattern and the answer of a predicate on it. -/
abbrev Answers := List (Prod (BitVec 64) Bool)

/-- A pattern and the pattern that a function returns for it. -/
abbrev Steps := List (Prod (BitVec 64) (BitVec 64))

/-- An operand and its directed pair. -/
abbrev Pairs1 := List (Prod (BitVec 64) (Prod (BitVec 64) (BitVec 64)))

/-- Two operands and their directed pair. -/
abbrev Pairs2 := List (Prod (Prod (BitVec 64) (BitVec 64)) (Prod (BitVec 64) (BitVec 64)))

/-! ## Signs, classes and comparisons -/

/-- `sign_bit`: `+0` and `-0`, which only their sign bit tells apart. -/
def signs : Answers :=
  [(0x0000000000000000, false), (0x8000000000000000, true)]

/-- `is_nan`: the least NaN magnitude and the infinity below it. -/
def nans : Answers :=
  [(0x7ff0000000000001, true), (0x7ff0000000000000, false)]

/-- `is_infinite`: `-inf` and a negative NaN. -/
def infinities : Answers :=
  [(0xfff0000000000000, true), (0xfff8000000000000, false)]

/-- `is_finite`: the largest finite datum and the infinity above it. -/
def finites : Answers :=
  [(0x7fefffffffffffff, true), (0x7ff0000000000000, false)]

/-- `is_zero`: `-0` and the least positive datum. -/
def zeros : Answers :=
  [(0x8000000000000000, true), (0x0000000000000001, false)]

/-- `negate`: `-(+0)` is `-0`, `-(-1)` is `1`, and the sign of a NaN is flipped
too. -/
def negations : Steps :=
  [(0x0000000000000000, 0x8000000000000000), (0xbff0000000000000, 0x3ff0000000000000),
    (0x7ff8000000000000, 0xfff8000000000000)]

/-- `less`: two positive and two negative operands, `-1` and `1`, `-0` and `+0`, `1`
and `-1`, and NaN on either side. -/
def less : List (Prod (Prod (BitVec 64) (BitVec 64)) Bool) :=
  [((0x3ff0000000000000, 0x3ff0000000000001), true),
    ((0xc000000000000000, 0xbff0000000000000), true),
    ((0xbff0000000000000, 0x3ff0000000000000), true),
    ((0x8000000000000000, 0x0000000000000000), false),
    ((0x3ff0000000000000, 0xbff0000000000000), false),
    ((0x7ff8000000000000, 0x3ff0000000000000), false),
    ((0x3ff0000000000000, 0x7ff8000000000000), false)]

/-! ## Neighbours -/

/-- `next_up`: both zeros, whose successor is the least positive datum; the least
negative magnitude, which steps to `-0`; `1` and `-1`, whose magnitudes move in
opposite directions; the largest finite datum; and `+inf` and a negative NaN,
which are kept. -/
def successors : Steps :=
  [(0x0000000000000000, 0x0000000000000001), (0x8000000000000000, 0x0000000000000001),
    (0x8000000000000001, 0x8000000000000000), (0x3ff0000000000000, 0x3ff0000000000001),
    (0xbff0000000000000, 0xbfefffffffffffff), (0x7fefffffffffffff, 0x7ff0000000000000),
    (0x7ff0000000000000, 0x7ff0000000000000), (0xfff8000000000001, 0xfff8000000000001)]

/-- `next_down`: `+0`; the least positive datum, which steps to `+0`; the least
finite datum and `-inf`; `+inf`, which steps inward; and a negative NaN, whose two
negations cancel. -/
def predecessors : Steps :=
  [(0x0000000000000000, 0x8000000000000001), (0x0000000000000001, 0x0000000000000000),
    (0xffefffffffffffff, 0xfff0000000000000), (0xfff0000000000000, 0xfff0000000000000),
    (0x7ff0000000000000, 0x7fefffffffffffff), (0xfff8000000000001, 0xfff8000000000001)]

/-! ## The helpers without a cut function -/

/-- `overflow`: both infinities, each with the largest finite datum of its sign. -/
def overflows : Pairs1 :=
  [(0x7ff0000000000000, (0x7fefffffffffffff, 0x7ff0000000000000)),
    (0xfff0000000000000, (0xfff0000000000000, 0xffefffffffffffff))]

/-- `residuals`, whose operands are the rounded value and the residuals for the
lower and the upper endpoint: no endpoint moves; the residual `-0` moves the lower
one; a residual moves only the upper one; both move; and NaN is its own
neighbour. -/
def residuals :
    List (Prod (Prod (BitVec 64) (Prod (BitVec 64) (BitVec 64))) (Prod (BitVec 64) (BitVec 64))) :=
  [((0x3ff0000000000000, 0x0000000000000000, 0x0000000000000000),
      (0x3ff0000000000000, 0x3ff0000000000000)),
    ((0x0000000000000001, 0x8000000000000000, 0x0000000000000000),
      (0x0000000000000000, 0x0000000000000001)),
    ((0x3ff0000000000000, 0x3ff0000000000000, 0xbff0000000000000),
      (0x3ff0000000000000, 0x3ff0000000000001)),
    ((0x3ff0000000000000, 0xbff0000000000000, 0xbff0000000000000),
      (0x3fefffffffffffff, 0x3ff0000000000001)),
    ((0x7ff8000000000000, 0x8000000000000000, 0x8000000000000000),
      (0x7ff8000000000000, 0x7ff8000000000000))]

/-! ## The directed operations -/

/-- `add`: `-1.5 * 2 ^ 971` and the largest finite datum, whose TwoSum has an error
that is not finite, so that both endpoints are neighbours of the rounded sum;
`1 + 2 ^ (-53)`, a tie that rounds down, so that the upper endpoint moves; `1 + 1`,
which is exact; and `(-0) + (-0)`, which keeps its sign. -/
def sums : Pairs2 :=
  [((0xfca8000000000000, 0x7fefffffffffffff), (0x7feffffffffffffd, 0x7fefffffffffffff)),
    ((0x3ff0000000000000, 0x3ca0000000000000), (0x3ff0000000000000, 0x3ff0000000000001)),
    ((0x3ff0000000000000, 0x3ff0000000000000), (0x4000000000000000, 0x4000000000000000)),
    ((0x8000000000000000, 0x8000000000000000), (0x8000000000000000, 0x8000000000000000))]

/-- `sub`: `1 - (-1)`. -/
def differences : Pairs2 :=
  [((0x3ff0000000000000, 0xbff0000000000000), (0x4000000000000000, 0x4000000000000000))]

/-- `mul`: `(1 - 2 ^ (-53)) * 2 ^ (-1074)` rounds to `2 ^ (-1074)`, and its residual
underflows to `-0`, whose sign bit still moves the lower endpoint. -/
def products : Pairs2 :=
  [((0x3fefffffffffffff, 0x0000000000000001), (0x0000000000000000, 0x0000000000000001))]

/-- `div`: `1 / 0`, where the rounded quotient is `+inf` and the lower endpoint is
the largest finite datum, although the quotient has no exact value. -/
def quotients : Pairs2 :=
  [((0x3ff0000000000000, 0x0000000000000000), (0x7fefffffffffffff, 0x7ff0000000000000))]

/-- `sqrt`: `-0`, whose root is `-0` and whose lower endpoint is one neighbour
further out. -/
def roots : Pairs1 :=
  [(0x8000000000000000, (0x8000000000000001, 0x8000000000000000))]

end Vectors

/-- The extracted functions give the results of the 49 vectors above. The bit
functions, `overflow` and `residuals` have no premise. Each of the five helpers
is taken under `Primitives.Refines` for a provider and the premises on the cut
functions that it reaches; no vector of theirs has a NaN result, so their results
are determined to the bit. -/
def DirectedVectorWitnesses : Prop :=
  Hold (fun w => binary64.sign_bit (patternOf w)) (fun r e => r = e) Vectors.signs /\
  Hold (fun w => binary64.is_nan (patternOf w)) (fun r e => r = e) Vectors.nans /\
  Hold (fun w => binary64.is_infinite (patternOf w)) (fun r e => r = e) Vectors.infinities /\
  Hold (fun w => binary64.is_finite (patternOf w)) (fun r e => r = e) Vectors.finites /\
  Hold (fun w => binary64.is_zero (patternOf w)) (fun r e => r = e) Vectors.zeros /\
  Hold (fun w => binary64.negate (patternOf w)) (fun r e => bitsOf r = e) Vectors.negations /\
  Hold (fun w => binary64.less (patternOf w.1) (patternOf w.2)) (fun r e => r = e) Vectors.less /\
  Hold (fun w => binary64.next_up (patternOf w)) (fun r e => bitsOf r = e) Vectors.successors /\
  Hold (fun w => binary64.next_down (patternOf w)) (fun r e => bitsOf r = e)
    Vectors.predecessors /\
  Hold (fun w => binary64.directed.overflow (patternOf w))
    (fun r e => (bitsOf r.1, bitsOf r.2) = e) Vectors.overflows /\
  Hold (fun w =>
      binary64.directed.residuals (patternOf w.1) (patternOf w.2.1) (patternOf w.2.2))
    (fun r e => (bitsOf r.1, bitsOf r.2) = e) Vectors.residuals /\
  (forall P : Primitives, P.Refines -> DeliversAdd P -> DeliversTwoSum ->
    Hold (fun w => binary64.directed.add (patternOf w.1) (patternOf w.2))
      (fun r e => (bitsOf r.1, bitsOf r.2) = e) Vectors.sums) /\
  (forall P : Primitives, P.Refines -> DeliversAdd P -> DeliversTwoSum ->
    Hold (fun w => binary64.directed.sub (patternOf w.1) (patternOf w.2))
      (fun r e => (bitsOf r.1, bitsOf r.2) = e) Vectors.differences) /\
  (forall P : Primitives, P.Refines -> DeliversMul P -> DeliversFma P ->
    Hold (fun w => binary64.directed.mul (patternOf w.1) (patternOf w.2))
      (fun r e => (bitsOf r.1, bitsOf r.2) = e) Vectors.products) /\
  (forall P : Primitives, P.Refines -> DeliversDiv P -> DeliversFma P ->
    Hold (fun w => binary64.directed.div (patternOf w.1) (patternOf w.2))
      (fun r e => (bitsOf r.1, bitsOf r.2) = e) Vectors.quotients) /\
  (forall P : Primitives, P.Refines -> DeliversSqrt P -> DeliversFma P ->
    Hold (fun w => binary64.directed.sqrt (patternOf w))
      (fun r e => (bitsOf r.1, bitsOf r.2) = e) Vectors.roots)

end Kalyx.Statements.Binary64Directed

end
