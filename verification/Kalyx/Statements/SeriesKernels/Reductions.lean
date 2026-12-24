module

public import Kalyx.Statements.SeriesKernels.Premises

/-!
# The remainder and the reduction loops

`enclose` of `src/numerical/elementary.rs`, which adds the bound of the tail to
a partial sum, and the two loops that reduce the argument of the exponential and
undo the reduction: `halve` and `square_repeatedly`, with the comparison `above`
of the first one. The specification has no definition of the loops, so
`ReductionLoopsRefine` says directly how many rounds they make.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KalyxGen.SeriesKernels
open number context numerical.interval numerical.elementary
open Kalyx.Spec.Enclosures (Ball)

namespace Kalyx.Statements.SeriesKernels

/-- The generated remainder shape of the same name. -/
def remainderCode : Kalyx.Spec.Enclosures.Remainder -> numerical.elementary.Remainder
  | .nonnegative => .Nonnegative
  | .symmetric => .Symmetric

/-- Rounds `[lo, hi]` outward, once. For a nonnegative bound `tail`, these are the
endpoints of the enclosure of the specification, before rounding. -/
def Enclosed (read : Integer -> Int) (sum : Ball) (tail : Rat)
    (remainder : Kalyx.Spec.Enclosures.Remainder) (lo hi : Rational) (bits : U32) (c : Context) :
    Chain RealBall error.Error := fun code =>
  (forall nonneg : 0 <= tail,
    value codeOps read lo = (sum.enclose tail nonneg remainder).lo /\
    value codeOps read hi = (sum.enclose tail nonneg remainder).hi) /\
  After (RealBall.from_bounds lo hi bits c) id Gives code

/-- For a valid enclosure and a valid bound, `enclose` always returns normally.
For a nonnegative remainder it adds the bound to the upper endpoint and keeps the
lower one; for a symmetric one it first subtracts the bound from the lower
endpoint and then adds it to the upper one. The endpoints are exact and are
rounded once, together.

`NumberDelivers` gives the return and the values of the two operations, and
`BallReturns` the return of `from_bounds`. It rejects a symmetric remainder that
is added on one side only, and endpoints that are rounded before the bound is
added. -/
def EncloseRefines : Prop :=
  forall read, NumberDelivers codeOps read -> BallReturns codeOps read ->
    forall (sum : RealBall) (tail : Rational) (bits : U32) (c : Context)
      (valid : ValidBall codeOps read sum), ValidRational codeOps read tail ->
      After (Rational.add sum.upper tail c) id
        (fun hi => Enclosed read (ballOf codeOps read sum valid) (value codeOps read tail)
          .nonnegative sum.lower hi bits)
        (numerical.elementary.enclose sum tail (remainderCode .nonnegative) bits c) /\
      After (Rational.subtract sum.lower tail c) id
        (fun lo c1 => After (Rational.add sum.upper tail c1) id fun hi =>
          Enclosed read (ballOf codeOps read sum valid) (value codeOps read tail)
            .symmetric lo hi bits)
        (numerical.elementary.enclose sum tail (remainderCode .symmetric) bits c)

/-- One round of `halve`: compares `x` with `half`, and divides it by `two`. -/
def Halving (half two x : Rational) (c : Context)
    (next : Rational -> Context -> Chain (Prod Rational U32) error.Error) :
    Chain (Prod Rational U32) error.Error :=
  After (Rational.compare x half c) id fun _ c1 => After (Rational.divide x two c1) id next

/-- The comparison and the two loops of the reduction, for valid arguments.

- `above` compares and always returns normally: true exactly if the argument is
  greater than the bound. An error of the comparison comes back unchanged.
- `halve` starts from the absolute value and halves it as often as it is greater
  than 1/2: `count` is the least number of halvings after which it is not. Every
  round compares and then divides, and one more comparison ends the loop. It
  returns the value and `count`, and an error of any comparison or division comes
  back unchanged, with its context. This is the whole behavior while a `u32`
  holds `count`; past that, the increment after the `2 ^ 32`-th division
  overflows, and the code fails. For an argument of absolute value less than
  `2 ^ 64`, which is all that `exp_point` passes, `count` is at most 65, so the
  function always returns normally.
- `square_repeatedly` always returns normally. It squares `squares` times, each
  time the result before, and stops at the first error.

`NumberDelivers` gives the return and the truth of the comparisons and the exact
halves, and `BallReturns` the return of the squares. It rejects one halving more
or less, a loop that halves 1/2 itself, one square less, and an error of a
comparison that is read as an answer. -/
def ReductionLoopsRefine : Prop :=
  forall read, NumberDelivers codeOps read -> BallReturns codeOps read ->
    (forall (x bound : Rational) (c : Context),
      ValidRational codeOps read x -> ValidRational codeOps read bound ->
      After (Rational.compare x bound c) id
        (fun _ => Gives (decide (value codeOps read bound < value codeOps read x)))
        (numerical.elementary.above x bound c)) /\
    (forall (q : Rational) (c : Context), ValidRational codeOps read q ->
      exists (count : Nat) (x half two : Rational),
        Reads codeOps read x |value codeOps read q| /\ Reads codeOps read half (1 / 2) /\
        Reads codeOps read two 2 /\
        |value codeOps read q| / 2 ^ count <= 1 / 2 /\
        (forall m, m < count -> 1 / 2 < |value codeOps read q| / 2 ^ m) /\
        (|value codeOps read q| < 2 ^ 64 -> count <= 65) /\
        (count < 2 ^ 32 ->
          Rounds (Halving half two)
            (fun y c1 => After (Rational.compare y half c1) id fun _ c2 code =>
              value codeOps read y = |value codeOps read q| / 2 ^ count /\
              exists squares : U32, squares.val = count /\ Gives (y, squares) c2 code)
            count x c (numerical.elementary.halve q c)) /\
        (2 ^ 32 <= count ->
          Rounds (Halving half two) (fun _ _ => Overflows) (2 ^ 32) x c
            (numerical.elementary.halve q c))) /\
    (forall (b : RealBall) (squares bits : U32) (c : Context),
      Rounds (fun x c1 next => After (RealBall.square x bits c1) id next) Gives squares.val b c
        (numerical.elementary.square_repeatedly b squares bits c))

end Kalyx.Statements.SeriesKernels

end
