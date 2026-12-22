module

public import Kalyx.Spec.Binary64.DoubleDouble

/-!
# Statements about the public scalar boundary

The registered statement `PublicScalarBoundary` about the checks of a public
scalar entry (`docs/components/binary64/contract.md`, FP-R05), for every format
and every operation, and about the two constructors of a double-double number,
which are such entries. The constructor of an interval accepts an infinity as an
unbounded side and has a rule of its own, in `IntervalRepresentation`.
-/

@[expose] public section

namespace Kalyx.Statements.Binary64

open Kalyx.Spec.Binary64

/-- The public scalar boundary (`FP-R05`):
1. an input is accepted with its value exactly when it is finite, and the only
   fault of an input is `OutsideDomain`, exactly for a NaN and the infinities;
2. a result is delivered with its value exactly when it is finite, that value is
   representable, and otherwise the state says that it is not finite;
3. an operation of two operands is a fault exactly when an operand is not
   finite, whatever the operation returns there, and it is applied to finite
   operands only; from finite operands it is never a fault;
4. `DoubleDouble::from_binary64` and `DoubleDouble::from_parts` are faults
   exactly where these checks are. -/
def PublicScalarBoundary : Prop :=
  (forall (F : Format) (a : Fp F) (x : Real), F.publicInput a = .ok x <-> a.toReal = some x) /\
  (forall (F : Format) (a : Fp F) (k : ScalarFault),
    F.publicInput a = .error k <->
      k = .outsideDomain /\ (a = .nan \/ exists n : Bool, a = .inf n)) /\
  (forall (F : Format) (a : Fp F) (x : Real),
    (F.publicResult a = .value x <-> a.toReal = some x) /\
    (F.publicResult a = .value x -> F.repr x) /\
    (F.publicResult a = .nonFinite <-> a = .nan \/ exists n : Bool, a = .inf n)) /\
  (forall (F : Format) (op : Fp F -> Fp F -> Fp F) (a b : Fp F),
    (forall k : ScalarFault, F.publicApply op a b = .error k <->
      k = .outsideDomain /\ (a.toReal = none \/ b.toReal = none)) /\
    (forall x y : Real, a.toReal = some x -> b.toReal = some y ->
      F.publicApply op a b = .ok (F.publicResult (op a b))) /\
    (forall op' : Fp F -> Fp F -> Fp F,
      (forall (c d : Fp F) (x y : Real), c.toReal = some x -> d.toReal = some y ->
        op c d = op' c d) ->
      F.publicApply op a b = F.publicApply op' a b)) /\
  (forall w : BitVec 64,
    (forall k : ScalarFault,
      ddFromBinary64 w = .error k <-> binary64.publicInput (ofBits w) = .error k)) /\
  (forall (P : Primitives) (h l : BitVec 64) (k : ScalarFault),
    P.ddFromParts h l = .error k <->
      binary64.publicInput (ofBits h) = .error k \/ binary64.publicInput (ofBits l) = .error k)

end Kalyx.Statements.Binary64

end
