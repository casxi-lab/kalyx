module

public import Kalyx.Statements.Binary64DoubleDouble.Code
public import Kalyx.Statements.Binary64Directed.Delivery

/-!
# Concrete results of the extracted double-double arithmetic

Vectors for the functions of `src/binary64/double_double.rs` and for the integer code
that they use: operands as 64-bit patterns, with the pattern, the parts, the answer,
`None` or the kind of fault that the contract (`docs/components/binary64/contract.md`,
Double-double arithmetic) prescribes. `DoubleDoubleVectorWitnesses` states that the
extracted functions give these results, to the bit.

The 17 vectors of the functions that reach no cut function have no premise, and
`Kalyx.SpecTests.Binary64DoubleDouble.VectorTests` evaluates them on the extracted
functions. The other functions call one without a body, so their 51 vectors cannot be
evaluated; they are stated under the premises of
`Kalyx.Statements.Binary64DoubleDouble.Code` on the cut functions that they reach. The
same tests compare the expected results with the specification, over exact rational
arithmetic where it computes with the parts.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64DoubleDouble
open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64Directed.Delivery (Hold)

namespace Kalyx.Statements.Binary64DoubleDouble

namespace Vectors

/-- Two stored numbers and the result of an operation on them. -/
abbrev Combinations :=
  List (Prod (Prod DoubleDoubleBits DoubleDoubleBits) (Option DoubleDoubleBits))

/-! ## Integer code -/

/-- `is_finite`: the largest finite datum, the infinity above it and the least NaN. -/
def finites : List (Prod (BitVec 64) Bool) :=
  [(0x7fefffffffffffff, true), (0x7ff0000000000000, false), (0x7ff0000000000001, false)]

/-- `is_zero`: `-0` and the least positive datum. -/
def zeros : List (Prod (BitVec 64) Bool) :=
  [(0x8000000000000000, true), (0x0000000000000001, false)]

/-- `negate` of `src/binary64.rs`: `-(+0)` is `-0`, and the sign of a NaN is flipped
too. -/
def negations : List (Prod (BitVec 64) (BitVec 64)) :=
  [(0x0000000000000000, 0x8000000000000000), (0x7ff8000000000000, 0xfff8000000000000)]

/-! ## Parts -/

/-- `finite`: the largest finite datum and `-0`, which are kept, an infinity and a
NaN. -/
def finiteParts : List (Prod (BitVec 64) (Option (BitVec 64))) :=
  [(0x7fefffffffffffff, some 0x7fefffffffffffff), (0x8000000000000000, some 0x8000000000000000),
    (0x7ff0000000000000, none), (0x7ff8000000000000, none)]

/-- `high` of `(1, 2^-60)`. -/
def highs : List (Prod DoubleDoubleBits (BitVec 64)) :=
  [(.mk 0x3ff0000000000000 0x3c30000000000000, 0x3ff0000000000000)]

/-- `low` of `(1, 2^-60)`. -/
def lows : List (Prod DoubleDoubleBits (BitVec 64)) :=
  [(.mk 0x3ff0000000000000 0x3c30000000000000, 0x3c30000000000000)]

/-- `DoubleDouble::negate`: a nonzero low part changes sign; a low part `+0` stays, also
under a zero high part; and a low part `-0`, which no constructor stores, gives `+0`. -/
def opposites : List (Prod DoubleDoubleBits DoubleDoubleBits) :=
  [(.mk 0x3ff0000000000000 0x3c30000000000000, .mk 0xbff0000000000000 0xbc30000000000000),
    (.mk 0x3ff0000000000000 0x0000000000000000, .mk 0xbff0000000000000 0x0000000000000000),
    (.mk 0x0000000000000000 0x0000000000000000, .mk 0x8000000000000000 0x0000000000000000),
    (.mk 0x3ff0000000000000 0x8000000000000000, .mk 0xbff0000000000000 0x0000000000000000)]

/-! ## Construction -/

/-- `from_binary64`: `1`, `-0`, whose sign is kept, the least and the largest positive
datum, and two faults, of an infinity and of a negative NaN. -/
def conversions : List (Prod (BitVec 64) (Except ScalarFault DoubleDoubleBits)) :=
  [(0x3ff0000000000000, .ok (.mk 0x3ff0000000000000 0x0000000000000000)),
    (0x8000000000000000, .ok (.mk 0x8000000000000000 0x0000000000000000)),
    (0x0000000000000001, .ok (.mk 0x0000000000000001 0x0000000000000000)),
    (0x7fefffffffffffff, .ok (.mk 0x7fefffffffffffff 0x0000000000000000)),
    (0x7ff0000000000000, .error .outsideDomain), (0xfff0000000000001, .error .outsideDomain)]

/-- `normalize`: two parts in the wrong order; `1` and `1`; the corner `-3 * 2^970` and
the largest finite datum, whose rounded sum is finite and whose error is not; the same
parts in the other order, which have a result; and an infinity, which is no fault
here. -/
def normalizations : List (Prod (Prod (BitVec 64) (BitVec 64)) (Option DoubleDoubleBits)) :=
  [((0x3c30000000000000, 0x3ff0000000000000), some (.mk 0x3ff0000000000000 0x3c30000000000000)),
    ((0x3ff0000000000000, 0x3ff0000000000000), some (.mk 0x4000000000000000 0x0000000000000000)),
    ((0xfca8000000000000, 0x7fefffffffffffff), none),
    ((0x7fefffffffffffff, 0xfca8000000000000), some (.mk 0x7feffffffffffffe 0xfc90000000000000)),
    ((0x7ff0000000000000, 0x3ff0000000000000), none)]

/-- `from_parts`: a normalized pair; `2` and `-2^-52`, whose sum is one datum; a tie that
rounds up; two negative zeros; a low part `-0`; magnitudes that total `2^1022`; a sum
at the overflow threshold and one just below it; the corner of `normalize`, which is
`None` and no fault; and a part that is not finite in either place. -/
def constructions :
    List (Prod (Prod (BitVec 64) (BitVec 64)) (Except ScalarFault (Option DoubleDoubleBits))) :=
  [((0x3ff0000000000000, 0x3c30000000000000),
      .ok (some (.mk 0x3ff0000000000000 0x3c30000000000000))),
    ((0x4000000000000000, 0xbcb0000000000000),
      .ok (some (.mk 0x3fffffffffffffff 0x0000000000000000))),
    ((0x3ff0000000000001, 0x3ca0000000000000),
      .ok (some (.mk 0x3ff0000000000002 0xbca0000000000000))),
    ((0x8000000000000000, 0x8000000000000000),
      .ok (some (.mk 0x8000000000000000 0x0000000000000000))),
    ((0x3ff0000000000000, 0x8000000000000000),
      .ok (some (.mk 0x3ff0000000000000 0x0000000000000000))),
    ((0x7fc0000000000000, 0x7fc0000000000000),
      .ok (some (.mk 0x7fd0000000000000 0x0000000000000000))),
    ((0x7fefffffffffffff, 0x7c90000000000000), .ok none),
    ((0x7fefffffffffffff, 0x7c8fffffffffffff),
      .ok (some (.mk 0x7fefffffffffffff 0x7c8fffffffffffff))),
    ((0xfca8000000000000, 0x7fefffffffffffff), .ok none),
    ((0x3ff0000000000000, 0x7ff0000000000000), .error .outsideDomain),
    ((0x7ff8000000000000, 0x3ff0000000000000), .error .outsideDomain)]

/-! ## Operations -/

/-- `add`: two nonzero low parts; that of the left and that of the right operand alone;
the error of the high sum; the error of the low sum after the high parts cancel; a last
normalization that changes the high part; total cancellation; two negative zeros, which
give `+0`; magnitudes that total `2^1022`; the corner of `normalize` at the high parts
and its operands in the other order; an overflow of the high sum although the exact sum
is the largest finite datum; and an overflow in the third normalization, after a finite
high sum. -/
def sums : Combinations :=
  [((.mk 0x3ff0000000000000 0x3c30000000000000, .mk 0x3ff0000000000000 0x3c30000000000000),
      some (.mk 0x4000000000000000 0x3c40000000000000)),
    ((.mk 0x3ff0000000000000 0x3c30000000000000, .mk 0x0000000000000000 0x0000000000000000),
      some (.mk 0x3ff0000000000000 0x3c30000000000000)),
    ((.mk 0x0000000000000000 0x0000000000000000, .mk 0x3ff0000000000000 0x3c30000000000000),
      some (.mk 0x3ff0000000000000 0x3c30000000000000)),
    ((.mk 0x3ff0000000000000 0x0000000000000000, .mk 0x3c30000000000000 0x0000000000000000),
      some (.mk 0x3ff0000000000000 0x3c30000000000000)),
    ((.mk 0x3ff0000000000000 0x3c30000000000000, .mk 0xbff0000000000000 0x3870000000000000),
      some (.mk 0x3c30000000000000 0x3870000000000000)),
    ((.mk 0x3ff0000000000000 0x3ca0000000000000, .mk 0xbff0000000000001 0x3950000000000000),
      some (.mk 0xbc9fffffffffffff 0x0000000000000000)),
    ((.mk 0x3ff0000000000000 0x3c30000000000000, .mk 0xbff0000000000000 0xbc30000000000000),
      some (.mk 0x0000000000000000 0x0000000000000000)),
    ((.mk 0x8000000000000000 0x0000000000000000, .mk 0x8000000000000000 0x0000000000000000),
      some (.mk 0x0000000000000000 0x0000000000000000)),
    ((.mk 0x7fc0000000000000 0x0000000000000000, .mk 0x7fc0000000000000 0x0000000000000000),
      some (.mk 0x7fd0000000000000 0x0000000000000000)),
    ((.mk 0xfca8000000000000 0x0000000000000000, .mk 0x7fefffffffffffff 0x0000000000000000),
      none),
    ((.mk 0x7fefffffffffffff 0x0000000000000000, .mk 0xfca8000000000000 0x0000000000000000),
      some (.mk 0x7feffffffffffffe 0xfc90000000000000)),
    ((.mk 0x7feffffffffffffe 0xfc90000000000000, .mk 0x7ca8000000000000 0x0000000000000000),
      none),
    ((.mk 0x7fefffffffffffff 0x7c80000000000000, .mk 0x7c80000000000000 0x0000000000000000),
      none)]

/-- `subtract`: equal operands; a nonzero low part on the right; `-0` less `+0`, which is
`+0`; magnitudes that total `2^1022`; and the corner of `normalize`. -/
def differences : Combinations :=
  [((.mk 0x3ff0000000000000 0x3c30000000000000, .mk 0x3ff0000000000000 0x3c30000000000000),
      some (.mk 0x0000000000000000 0x0000000000000000)),
    ((.mk 0x4000000000000000 0x0000000000000000, .mk 0x3ff0000000000000 0x3c30000000000000),
      some (.mk 0x3ff0000000000000 0xbc30000000000000)),
    ((.mk 0x8000000000000000 0x0000000000000000, .mk 0x0000000000000000 0x0000000000000000),
      some (.mk 0x0000000000000000 0x0000000000000000)),
    ((.mk 0x7fc0000000000000 0x0000000000000000, .mk 0xffc0000000000000 0x0000000000000000),
      some (.mk 0x7fd0000000000000 0x0000000000000000)),
    ((.mk 0xfca8000000000000 0x0000000000000000, .mk 0xffefffffffffffff 0x0000000000000000),
      none)]

/-- `multiply`: the low part of the left and of the right factor; the error of the high
product; a normalization that changes the high part; the factors `+0` and `-0`, which both
give `+0` here; the product `2^1022`; an overflow of the high product, and one in the
normalization after a finite high product; and the product `2^-916`. -/
def products : Combinations :=
  [((.mk 0x3ff0000000000000 0x3c30000000000000, .mk 0x4000000000000000 0x0000000000000000),
      some (.mk 0x4000000000000000 0x3c40000000000000)),
    ((.mk 0x4000000000000000 0x0000000000000000, .mk 0x3ff0000000000000 0x3c30000000000000),
      some (.mk 0x4000000000000000 0x3c40000000000000)),
    ((.mk 0x3ff0000000000001 0x0000000000000000, .mk 0x3ff0000000000001 0x0000000000000000),
      some (.mk 0x3ff0000000000002 0x3970000000000000)),
    ((.mk 0x3ff0000000000000 0x3ca0000000000000, .mk 0x3ff0000000000000 0x3ca0000000000000),
      some (.mk 0x3ff0000000000001 0x0000000000000000)),
    ((.mk 0x0000000000000000 0x0000000000000000, .mk 0x3ff0000000000000 0x3c30000000000000),
      some (.mk 0x0000000000000000 0x0000000000000000)),
    ((.mk 0x8000000000000000 0x0000000000000000, .mk 0x3ff0000000000000 0x3c30000000000000),
      some (.mk 0x0000000000000000 0x0000000000000000)),
    ((.mk 0x5fe0000000000000 0x0000000000000000, .mk 0x5fe0000000000000 0x0000000000000000),
      some (.mk 0x7fd0000000000000 0x0000000000000000)),
    ((.mk 0x7fefffffffffffff 0x0000000000000000, .mk 0x4000000000000000 0x0000000000000000),
      none),
    ((.mk 0x7fefffffffffffff 0x0000000000000000, .mk 0x3ff0000000000000 0x3ca0000000000000),
      none),
    ((.mk 0x2350000000000000 0x0000000000000000, .mk 0x2350000000000000 0x0000000000000000),
      some (.mk 0x06b0000000000000 0x0000000000000000))]

end Vectors

/-- The extracted functions give the results of the 68 vectors: those of the 67 entries
of the lists above, and the fault of `nonfinite_input`, which has no operand. Each
function returns on each of its inputs, and its result is the expected one to the bit,
the sign of a zero and `None` included. A fault has the expected kind, no span and no
cause frame; its message is not said, and nothing is said of other operands.

The 17 vectors of `is_finite`, `is_zero`, `negate`, `finite`, `high`, `low` and
`DoubleDouble::negate` have no premise. The other functions are taken under the premises
on the cut functions that they reach: `nonfinite_input` and `from_binary64` under the one
on `text`, `normalize` under the one on `sum_and_error`, and `from_parts` under both;
`add` and `subtract` under those on `nearest_add` and `sum_and_error`, and `multiply`
under those on the five cut functions that compute with binary64, for every provider
that meets `Primitives.Refines`. -/
def DoubleDoubleVectorWitnesses : Prop :=
  Hold (fun w => binary64.is_finite (patternOf w)) (fun r e => r = e) Vectors.finites /\
  Hold (fun w => binary64.is_zero (patternOf w)) (fun r e => r = e) Vectors.zeros /\
  Hold (fun w => binary64.negate (patternOf w)) (fun r e => bitsOf r = e) Vectors.negations /\
  Hold (fun w => binary64.double_double.finite (patternOf w)) (fun r e => r.map bitsOf = e)
    Vectors.finiteParts /\
  Hold (fun d => binary64.double_double.DoubleDouble.high (storedOf d))
    (fun r e => bitsOf r = e) Vectors.highs /\
  Hold (fun d => binary64.double_double.DoubleDouble.low (storedOf d))
    (fun r e => bitsOf r = e) Vectors.lows /\
  Hold (fun d => binary64.double_double.DoubleDouble.negate (storedOf d))
    (fun r e => patternsOf r = e) Vectors.opposites /\
  (TextReturns ->
    spec binary64.double_double.nonfinite_input (Reports .outsideDomain) /\
    Hold (fun w => binary64.double_double.DoubleDouble.from_binary64 (patternOf w))
      (Answers patternsOf) Vectors.conversions) /\
  (DeliversTwoSum ->
    Hold (fun w => binary64.double_double.normalize (patternOf w.1) (patternOf w.2))
      (fun r e => r.map patternsOf = e) Vectors.normalizations) /\
  (DeliversTwoSum -> TextReturns ->
    Hold (fun w => binary64.double_double.DoubleDouble.from_parts (patternOf w.1) (patternOf w.2))
      (Answers (Option.map patternsOf)) Vectors.constructions) /\
  (forall P : Primitives, P.Refines -> DeliversAdd P -> DeliversTwoSum ->
    Hold (fun w => binary64.double_double.DoubleDouble.add (storedOf w.1) (storedOf w.2))
      (fun r e => r.map patternsOf = e) Vectors.sums /\
    Hold (fun w => binary64.double_double.DoubleDouble.subtract (storedOf w.1) (storedOf w.2))
      (fun r e => r.map patternsOf = e) Vectors.differences) /\
  (forall P : Primitives, P.Refines -> DeliversAdd P -> DeliversMul P -> DeliversFma P ->
    DeliversTwoSum -> DeliversTwoProduct ->
      Hold (fun w => binary64.double_double.DoubleDouble.multiply (storedOf w.1) (storedOf w.2))
        (fun r e => r.map patternsOf = e) Vectors.products)

end Kalyx.Statements.Binary64DoubleDouble

end
