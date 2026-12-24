module

public import Kalyx.Statements.Binary64Interval.Code

/-!
# Inclusion and exact endpoints of the extracted interval operations

What the operations of `src/binary64/interval.rs` are good for, said of the code
and not only of the operations on patterns
(`docs/components/binary64/contract.md`, FP-R08). `IntervalCodeInclusion` says that
a result encloses the exact result, for all reals that the operands enclose.
`IntervalCodeEndpoints` says which endpoints it has: the directed roundings of the
exact ones, in the extended reals.

The operands satisfy the invariant `IntervalBits.isValid`, which the constructor
establishes and which the results satisfy again; for other fields only the
refinement statements about the single functions speak.

Both statements take all six premises on the cut functions, for a provider `P` that
meets `Primitives.Refines`. That TwoSum is exact is no premise:
`Kalyx.Statements.Binary64.TwoSumExactHolds` says it of every format and is proved.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64Interval
open Kalyx.Spec.Binary64

namespace Kalyx.Statements.Binary64Interval

/-- The five premises on the directed helpers. -/
def DeliversDirected (P : Primitives) : Prop :=
  DeliversAdd P /\ DeliversSub P /\ DeliversMul P /\ DeliversDiv P /\ DeliversSqrt P

/-- A stored interval that satisfies the invariant and encloses `z`. -/
def Holds (K : Stored) (z : Real) : Prop :=
  (intervalOf K).isValid = true /\ (intervalOf K).Contains z

/-- What a quotient by the interval `J`, with the exact result `z` at the enclosed
divisor `y`, shows: a value that `y` is not zero and that `z` is enclosed, no
decision that `J` encloses zero, and a fault that it is a division by zero and that
`y` is zero. -/
def QuotientShows (J : Stored) (y z : Real) : core.result.Result Outcome Failure -> Prop
  | .Ok (.Value K) => Ne y 0 /\ Holds K z
  | .Ok .Undecided => (intervalOf J).Contains 0
  | .Err e => Reports .divisionByZero e /\ y = 0

/-- What a square root of the interval `I`, at the enclosed `x`, shows: a value that
`x` is not negative and that its root is enclosed, no decision that `I` encloses a
negative real, and a fault that it is outside the domain and that `x` is
negative. -/
def RootShows (I : Stored) (x : Real) : core.result.Result Outcome Failure -> Prop
  | .Ok (.Value K) => 0 <= x /\ Holds K (Real.sqrt x)
  | .Ok .Undecided => exists z : Real, (intervalOf I).Contains z /\ z < 0
  | .Err e => Reports .outsideDomain e /\ x < 0

/-- Inclusion on the code. For stored operands that satisfy the invariant and all
reals `x` and `y` that they enclose, bounded or not, with overflow and in the
one-step corner of TwoSum, each of the seven operations returns.

- The result of `negate`, `add`, `subtract` and `multiply` satisfies the invariant
  and encloses the exact result.
- A value of `reciprocal`, `divide` or `sqrt` does so too, and shows that the
  operation is defined at `x` and `y`. A fault has the kind that the contract
  gives, and shows that the operation is not defined there. As `x` and `y` are any
  enclosed reals, a value says that it is defined at all of them and a fault that
  it is defined at none.
- An outcome without a decision shows that the divisor encloses zero, or the
  operand of the root a negative real.

The premises are those on all six cut functions and `Primitives.Refines`. -/
def IntervalCodeInclusion : Prop :=
  forall P : Primitives, P.Refines -> DeliversDirected P -> TextReturns ->
    forall (I J : Stored) (x y : Real),
      (intervalOf I).isValid = true -> (intervalOf J).isValid = true ->
      (intervalOf I).Contains x -> (intervalOf J).Contains y ->
      spec (binary64.interval.Binary64Interval.negate I) (fun K => Holds K (-x)) /\
      spec (binary64.interval.Binary64Interval.add I J) (fun K => Holds K (x + y)) /\
      spec (binary64.interval.Binary64Interval.subtract I J) (fun K => Holds K (x - y)) /\
      spec (binary64.interval.Binary64Interval.multiply I J) (fun K => Holds K (x * y)) /\
      spec (binary64.interval.Binary64Interval.reciprocal J) (QuotientShows J y (1 / y)) /\
      spec (binary64.interval.Binary64Interval.divide I J) (QuotientShows J y (x / y)) /\
      spec (binary64.interval.Binary64Interval.sqrt I) (RootShows I x)

/-- The endpoints of the stored interval `K`, read as extended reals, are those of
`Z`. -/
def Reads (K : Stored) (Z : XInterval) : Prop := (intervalOf K).Denotes Z

/-- The endpoints on the code. The operands satisfy the invariant and read as `X`
and `Y`, with an infinite endpoint for an unbounded side.

- `negate` returns the exact negation, and `is_zero` the answer for `X`.
- `multiply`, `reciprocal`, `divide` and `sqrt` return the operations of
  `XInterval` with the directed roundings of `binary64`: the endpoints of a value
  are the outward roundings of the exact ones, with overflow to an unbounded side,
  and a partial operation has the same outcome, with a fault of the same kind.
- `add` and `subtract` do so at each endpoint whose own sum or difference is
  outside the one-step corner of TwoSum. Of an endpoint in the corner nothing is
  said here; `IntervalCodeInclusion` speaks of it too.

The premises are those on all six cut functions and `Primitives.Refines`. -/
def IntervalCodeEndpoints : Prop :=
  forall P : Primitives, P.Refines -> DeliversDirected P -> TextReturns ->
    forall (I J : Stored) (X Y : XInterval),
      (intervalOf I).isValid = true -> (intervalOf J).isValid = true ->
      (intervalOf I).Denotes X -> (intervalOf J).Denotes Y ->
      spec (binary64.interval.Binary64Interval.negate I) (fun K => Reads K X.neg) /\
      spec (binary64.interval.Binary64Interval.is_zero I) (fun r => answerOf r = X.isZero) /\
      spec (binary64.interval.Binary64Interval.multiply I J)
        (fun K => Reads K (XInterval.mul binary64 (Format.directed binary64) X Y)) /\
      spec (binary64.interval.Binary64Interval.reciprocal J)
        (fun r => Settles Reads r (XInterval.recip binary64 (Format.directed binary64) Y)) /\
      spec (binary64.interval.Binary64Interval.divide I J)
        (fun r => Settles Reads r (XInterval.div binary64 (Format.directed binary64) X Y)) /\
      spec (binary64.interval.Binary64Interval.sqrt I)
        (fun r => Settles Reads r (XInterval.sqrt binary64 (Format.directed binary64) X)) /\
      spec (binary64.interval.Binary64Interval.add I J) (fun K =>
        (P.sumCorner (bitsOf I.lower) (bitsOf J.lower) = false ->
          (datumOf K.lower).toEReal =
            some (XInterval.add binary64 (Format.directed binary64) X Y).lo) /\
        (P.sumCorner (bitsOf I.upper) (bitsOf J.upper) = false ->
          (datumOf K.upper).toEReal =
            some (XInterval.add binary64 (Format.directed binary64) X Y).hi)) /\
      spec (binary64.interval.Binary64Interval.subtract I J) (fun K =>
        (P.sumCorner (bitsOf I.lower) (negateBits (bitsOf J.upper)) = false ->
          (datumOf K.lower).toEReal =
            some (XInterval.sub binary64 (Format.directed binary64) X Y).lo) /\
        (P.sumCorner (bitsOf I.upper) (negateBits (bitsOf J.lower)) = false ->
          (datumOf K.upper).toEReal =
            some (XInterval.sub binary64 (Format.directed binary64) X Y).hi))

end Kalyx.Statements.Binary64Interval

end
