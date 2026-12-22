module

public import Kalyx.Spec.Binary64.Data

/-!
# Binary64 scalar specification: the public scalar boundary

Inside the scalar path a NaN and the infinities are data. At a public scalar
entry they are not (`docs/components/binary64/contract.md`, FP-R05): an input
that is NaN or an infinity is the fault `OutsideDomain`, before anything is
computed, and a result that is NaN or an infinity from finite inputs is a
result state, which carries no value and is not a fault.

`ScalarFault` names the kinds of a fault that the interval and the
double-double operations report as well.
-/

@[expose] public section

namespace Kalyx.Spec.Binary64

/-- The kinds of the faults (`FaultKind`) that the binary64 scalar entries
report. -/
inductive ScalarFault where
  /-- `InvalidInterval`: the lower endpoint exceeds the upper one. -/
  | invalidInterval
  /-- `DivisionByZero`. -/
  | divisionByZero
  /-- `OutsideDomain`. -/
  | outsideDomain
  deriving DecidableEq, Repr

/-- What a public entry returns from finite inputs: a value, or the state that
the result is not finite. -/
inductive PublicOutcome (A : Type) where
  | value (result : A)
  | nonFinite
  deriving DecidableEq, Repr

namespace Format

variable (F : Format)

/-- A datum received by a public entry: its value, or `OutsideDomain`. -/
def publicInput (a : Fp F) : Except ScalarFault Real :=
  match a.toReal with
  | some x => .ok x
  | none => .error .outsideDomain

/-- A datum delivered by a public entry: its value, or the state that it is not
finite. -/
def publicResult (a : Fp F) : PublicOutcome Real :=
  match a.toReal with
  | some x => .value x
  | none => .nonFinite

/-- A binary operation at the public boundary: the left input is checked first,
then the right one, and only then is the operation applied and its result
delivered. Both checks report the same fault, so their order does not show in
the result. -/
def publicApply (op : Fp F -> Fp F -> Fp F) (a b : Fp F) :
    Except ScalarFault (PublicOutcome Real) :=
  match F.publicInput a, F.publicInput b with
  | .error e, _ => .error e
  | .ok _, .error e => .error e
  | .ok _, .ok _ => .ok (F.publicResult (op a b))

end Format

end Kalyx.Spec.Binary64

end
