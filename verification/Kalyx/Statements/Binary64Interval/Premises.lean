module

public import Kalyx.Statements.Binary64Interval.Code

/-!
# Intervals: the premises can be met together

The statements about the extracted intervals assume what
`Kalyx.Statements.Binary64Interval.Code` states of the six functions that the
extraction cuts. The one statement here says that these premises are not
contradictory and that each of them excludes some wrong function. It speaks of
functions of the same types and not of the cut ones, so it does not say that the
functions of `src/binary64/directed.rs` and `src/binary64/interval.rs` meet the
premises.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KalyxGen.Binary64Interval
open Kalyx.Spec.Binary64
open Kalyx.Statements.Binary64Directed.Delivery

namespace Kalyx.Statements.Binary64Interval

/-- The function that gives the result of `f`, an operation rounded to nearest, at
both ends. -/
def nearestTwice (f : BitVec 64 -> BitVec 64 -> BitVec 64) (a b : Datum) :
    Result (Prod Datum Datum) :=
  ok (patternOf (f (bitsOf a) (bitsOf b)), patternOf (f (bitsOf a) (bitsOf b)))

/-- The premises can be met together, on the types of the code, and they are not
empty.

1. A provider that meets `Primitives.Refines` exists together with five functions
   that deliver its directed operations and a function that returns for every
   message.
2. Of no such provider does the rounding to nearest at both ends deliver the
   directed sum, whose ends differ for `1 + 2 ^ (-53)`, or the directed product,
   whose ends differ for `(1 - 2 ^ (-53)) * 2 ^ (-1074)`.
3. Of no such provider does the function that returns its first operand twice
   deliver a directed operation: at `1 + 1`, `1 - 1`, `2 * 2`, `4 / 2` and the
   square root of `4` it gives another number.
4. A function that panics for every message does not meet the premise on `text`. -/
def IntervalPremisesSatisfiable : Prop :=
  (exists (P : Primitives) (add sub mul div : Datum -> Datum -> Result (Prod Datum Datum))
      (sqrt : Datum -> Result (Prod Datum Datum)) (text : Str -> Result String),
    P.Refines /\ DeliversPair2 bitsOf add P.directedAdd /\
      DeliversPair2 bitsOf sub P.directedSub /\ DeliversPair2 bitsOf mul P.directedMul /\
      DeliversPair2 bitsOf div P.directedDiv /\ DeliversPair1 bitsOf sqrt P.directedSqrt /\
      Returns text) /\
  (forall P : Primitives, P.Refines ->
    Not (DeliversPair2 bitsOf (nearestTwice P.add) P.directedAdd) /\
    Not (DeliversPair2 bitsOf (nearestTwice P.mul) P.directedMul) /\
    Not (DeliversPair2 bitsOf (fun a _ => ok (a, a)) P.directedAdd) /\
    Not (DeliversPair2 bitsOf (fun a _ => ok (a, a)) P.directedSub) /\
    Not (DeliversPair2 bitsOf (fun a _ => ok (a, a)) P.directedMul) /\
    Not (DeliversPair2 bitsOf (fun a _ => ok (a, a)) P.directedDiv) /\
    Not (DeliversPair1 bitsOf (fun a => ok (a, a)) P.directedSqrt)) /\
  Not (Returns fun _ => fail .panic)

end Kalyx.Statements.Binary64Interval

end
