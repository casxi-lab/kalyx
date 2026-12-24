module

public import KalyxGen.Binary64Interval.Funs
public import Kalyx.Spec.Binary64.IntervalBits
public import Kalyx.Statements.Binary64Directed.Delivery

/-!
# The extracted code of the intervals: its values, outcomes and premises

How the values of `src/binary64/interval.rs` and of what it uses, as Aeneas
translates them into `KalyxGen.Binary64Interval`, stand for the patterns, stored
intervals and outcomes of `Kalyx.Spec.Binary64`, and what the refinement
statements assume of the six functions that the extraction cuts.

`bitsOf` reads all 64 bits of a value of the code and `intervalOf` the 128 bits of
a stored interval; `patternOf` and `storedOf` are their inverses. Every pair of
patterns is a stored interval here, so the statements about single functions cover
fields that the constructor rejects.

A fault of the code is read by its kind, its span and its cause frames, which
follow from the translated `Error::new`. Its message is part of no statement.

## The premises

The code calls `add`, `sub`, `mul`, `div` and `sqrt` of
`src/binary64/directed.rs`, and builds the message of a fault in the private
function `text`. The extraction cuts these six, so they are declarations without a
body in the generated code, and nothing is known about them there.

- `DeliversAdd` and its four siblings say that the directed helper returns for all
  operands and that its two results decode to those of `Primitives.directedAdd`,
  `directedSub`, `directedMul`, `directedDiv` or `directedSqrt`, also where the
  error of TwoSum is not finite. They are the conclusions of `AddRefines`,
  `SubRefines`, `MulRefines`, `DivRefines` and `SqrtRefines` of
  `Kalyx.Statements.Binary64Directed` for the same provider `P`, which those state
  under `Primitives.Refines` and premises of their own. The predicates are the
  same; the two translations of the code are not, so that the texts agree is
  established by review.
- `TextReturns` says that `text` returns, and not what it returns.

They say nothing about the bits of a NaN result, and no statement speaks of the
bits of a NaN that a directed helper returned. `P` is universally quantified in the
statements, and none of this is an axiom.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64Interval
open Kalyx.Spec.Binary64
open Kalyx.Spec.Fields (ZeroTest)
open Kalyx.Statements.Binary64Directed.Delivery

namespace Kalyx.Statements.Binary64Interval

/-! ## Values -/

/-- The struct `Binary64` of `src/binary64.rs`, which holds a `u64`. -/
abbrev Datum := KalyxGen.Binary64Interval.binary64.Binary64

/-- The 64-bit pattern of a value of the code. -/
def bitsOf (a : Datum) : BitVec 64 := a.bits.bv

/-- The value of the code with the pattern `w`, the inverse of `bitsOf`. -/
def patternOf (w : BitVec 64) : Datum := { bits := UScalar.mk w }

/-- The datum that a value of the code encodes. -/
noncomputable def datumOf (a : Datum) : Fp binary64 := ofBits (bitsOf a)

/-- The struct `Binary64Interval`: the two endpoints, which need not satisfy the
invariant. -/
abbrev Stored := KalyxGen.Binary64Interval.binary64.interval.Binary64Interval

/-- The two patterns of a stored interval. -/
def intervalOf (I : Stored) : IntervalBits := IntervalBits.mk (bitsOf I.lower) (bitsOf I.upper)

/-- The stored interval with the two patterns, the inverse of `intervalOf`. -/
def storedOf (I : IntervalBits) : Stored :=
  { lower := patternOf I.lower, upper := patternOf I.upper }

/-- The endpoints of `K` and of `L` encode the same data. Where neither endpoint of
`L` is NaN, as in every valid interval, this is equality to the bit. -/
def SameData (K : Stored) (L : IntervalBits) : Prop :=
  datumOf K.lower = ofBits L.lower /\ datumOf K.upper = ofBits L.upper

/-! ## Answers, faults and outcomes -/

/-- The answer of a zero test. -/
def answerOf : coefficient.ZeroTest Unit -> ZeroTest Unit
  | .Zero => .zero
  | .Nonzero => .nonzero
  | .Undecided reason => .undecided reason

/-- The enum `IntervalOutcome` of `src/binary64/interval.rs`. -/
abbrev Outcome := KalyxGen.Binary64Interval.binary64.interval.IntervalOutcome

/-- The struct `Error` of `src/error.rs`. -/
abbrev Failure := KalyxGen.Binary64Interval.error.Error

/-- The kind of the code for a fault of the specification. -/
def kindOf : ScalarFault -> error.FaultKind
  | .invalidInterval => .InvalidInterval
  | .divisionByZero => .DivisionByZero
  | .outsideDomain => .OutsideDomain

/-- The error `e` is the fault `k`, without a span and without a cause frame. Its
message is not said. -/
def Reports (k : ScalarFault) (e : Failure) : Prop :=
  e.cause = .Fault (kindOf k) /\ e.span = none /\ e.frames.val = []

/-- What `new` returns is what the constructor of the specification returns: the
same interval, to the bit, or a fault of the same kind. -/
def Constructs : core.result.Result Stored Failure -> Except ScalarFault IntervalBits -> Prop
  | .Ok K, .ok L => intervalOf K = L
  | .Err e, .error k => Reports k e
  | _, _ => False

/-- A partial operation of the code has the given outcome of the specification: a
value that `same` relates to that of the outcome, no decision, or a fault of the
same kind. -/
def Settles {A : Type} (same : Stored -> A -> Prop) :
    core.result.Result Outcome Failure -> IntervalOutcome A -> Prop
  | .Ok (.Value K), .value L => same K L
  | .Ok .Undecided, .undecided => True
  | .Err e, .fault k => Reports k e
  | _, _ => False

/-! ## Premises on the cut functions -/

/-- The premise on `directed::add`. -/
def DeliversAdd (P : Primitives) : Prop :=
  DeliversPair2 bitsOf binary64.directed.add P.directedAdd

/-- The premise on `directed::sub`. -/
def DeliversSub (P : Primitives) : Prop :=
  DeliversPair2 bitsOf binary64.directed.sub P.directedSub

/-- The premise on `directed::mul`. -/
def DeliversMul (P : Primitives) : Prop :=
  DeliversPair2 bitsOf binary64.directed.mul P.directedMul

/-- The premise on `directed::div`. -/
def DeliversDiv (P : Primitives) : Prop :=
  DeliversPair2 bitsOf binary64.directed.div P.directedDiv

/-- The premise on `directed::sqrt`. -/
def DeliversSqrt (P : Primitives) : Prop :=
  DeliversPair1 bitsOf binary64.directed.sqrt P.directedSqrt

/-- `text` returns for every message; what it returns is not said. -/
def Returns (text : Str -> Result String) : Prop :=
  forall message : Str, spec (text message) fun _ => True

/-- The premise on `text` of `src/binary64/interval.rs`. -/
def TextReturns : Prop := Returns binary64.interval.text

end Kalyx.Statements.Binary64Interval

end
