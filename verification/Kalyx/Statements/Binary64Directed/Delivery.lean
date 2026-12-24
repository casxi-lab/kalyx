module

public import Aeneas
public import Kalyx.Spec.Binary64.Directed

/-!
# What a function of the extracted code delivers

The predicates that the statements about directed rounding
(`Kalyx.Statements.Binary64Directed`) and those about the intervals
(`Kalyx.Statements.Binary64Interval`) share. The tools translate the code once for
each of the two targets, so each has a type `Binary64` of its own, and no theorem
about one translation speaks of the other. This module imports neither of them:
it takes the type of the values and the reading of their patterns as parameters.
The conclusion about a directed helper in the first and the premise on the same
helper in the second are therefore one predicate, applied to two translations.

`spec m p` says that `m` returns a value and that `p` holds of it: each predicate
excludes a panic and an endless computation, not only a wrong result.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Kalyx.Spec.Binary64

namespace Kalyx.Statements.Binary64Directed.Delivery

/-- `f` returns for every operand, and its two results encode the data that `g`
gives on the pattern. `bits` reads the pattern of a value of the code. Nothing is
said about the bits of a NaN result, since all NaN patterns are one datum. -/
def DeliversPair1 {D : Type} (bits : D -> BitVec 64) (f : D -> Result (Prod D D))
    (g : BitVec 64 -> Prod (BitVec 64) (BitVec 64)) : Prop :=
  forall a : D, spec (f a) fun r =>
    (ofBits (bits r.1), ofBits (bits r.2)) = (ofBits (g (bits a)).1, ofBits (g (bits a)).2)

/-- `DeliversPair1` for two operands. -/
def DeliversPair2 {D : Type} (bits : D -> BitVec 64) (f : D -> D -> Result (Prod D D))
    (g : BitVec 64 -> BitVec 64 -> Prod (BitVec 64) (BitVec 64)) : Prop :=
  forall a b : D, spec (f a b) fun r =>
    (ofBits (bits r.1), ofBits (bits r.2)) =
      (ofBits (g (bits a) (bits b)).1, ofBits (g (bits a) (bits b)).2)

/-- `run` returns on the input of every vector, and its result meets the expected
value. -/
def Hold {Input Output Expected : Type} (run : Input -> Result Output)
    (meets : Output -> Expected -> Prop) (vectors : List (Prod Input Expected)) : Prop :=
  forall v, List.Mem v vectors -> spec (run v.1) fun r => meets r v.2

end Kalyx.Statements.Binary64Directed.Delivery

end
