module

public import Kalyx.Spec.Context.Core
public import Kalyx.Spec.Value.Kinds

/-!
# Errors and result states: the core specification

A2 specification of the result-state core of kalyx, written from the errors
contract (`docs/components/errors/contract.md`: CTX-R09, NUM-R10,
"Mathematical states" and "Caps in this release"), not from the code.

A request ends in one of three ways: with an answer, with a mathematical state
of its result, or with an error, which means that there is no answer. Inside
the library a computation ends in a value or halts, and it halts with an error
or with a stop, which names the state that the stop means and the cap at which
it stopped. The contract asks of every place that ends such a computation:

* a stop becomes a state of the result, never an error;
* every error stays the same error, in all of its five parts, never a state;
* the first halt ends the computation, and nothing after it runs.

`Boundary` states the first two of these for any function that ends a run, and
`Step.andThen` gives the third its meaning. The four functions of the core,
`settle`, `evaluation_stop`, `Cap::message` and `From<Error> for Halt`, come
after them.

The states are `MathState` of the value model, and the request failures and
the parts of an exceeded limit are the types of the request context, so that
the specifications speak of the same objects. As the contract requires,
`ErrorKind` has no case for a state or a cap, and nothing here turns a `Halt`
into an `Error`. Offsets, indices and amounts are natural numbers without a
machine width, and the order `start <= stop` that `Span::new` ensures is not
required, since a boundary keeps a span whatever its offsets are.
-/

@[expose] public section

namespace Kalyx.Spec.ResultStates

open Kalyx.Spec.Context (Failure LimitAmount LimitId LimitScope)
open Kalyx.Spec.Value (MathState)

/-! ## Errors -/

/-- The kind of a fault, an error that is not a request failure (`FaultKind`):
the seven foundation kinds, then the kinds that later features appended. -/
inductive FaultKind where
  | syntax
  | unknownSymbol
  | divisionByZero
  | nonIntegerExponent
  | notPolynomial
  | unsupported
  | internal
  | outsideDomain
  | variableMismatch
  | invalidInterval
  | contradictoryAssumptions
  | invalidBinding
  | staleEnvironment
  | dimensionMismatch
  | invalidEncoding
  | verificationFailure
  deriving DecidableEq, Repr

/-- The kind of an error (`ErrorKind`): one of the three request failures, or a
fault. -/
inductive ErrorKind where
  | resourceLimit
  | cancelled
  | deadlineExceeded
  | fault (kind : FaultKind)
  deriving DecidableEq, Repr

/-- What an error reports: a failure of the request context, whose three
constructors are the three request kinds, or a fault. An exceeded limit is part
of the first case, so no other error has one. -/
inductive Cause where
  | request (failure : Failure)
  | fault (kind : FaultKind)
  deriving DecidableEq, Repr

/-- A range of byte offsets, `stop` excluded (`Span`). -/
structure Span where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

/-- The name of an operation or of a fixed step of the library, and the index
of the operand in which the error arose (`CauseFrame`). -/
structure CauseFrame where
  name : String
  operandIndex : Nat
  deriving DecidableEq, Repr

/-- The limit that a `ResourceLimit` error exceeded (`LimitExceeded`). -/
structure LimitExceeded where
  id : LimitId
  scope : Option LimitScope
  allowed : Nat
  amount : LimitAmount
  deriving DecidableEq, Repr

/-- An error (`Error`). The contract names five parts: the kind, the span, the
cause frames, outer first, the exceeded limit and the message. The kind and the
exceeded limit are read from the cause. -/
structure Error where
  cause : Cause
  span : Option Span
  frames : List CauseFrame
  message : String
  deriving DecidableEq, Repr

/-- The kind of the error (`Error::kind`). -/
def Error.kind (e : Error) : ErrorKind :=
  match e.cause with
  | .request (.resourceLimit _ _ _ _) => .resourceLimit
  | .request .cancelled => .cancelled
  | .request .deadlineExceeded => .deadlineExceeded
  | .fault kind => .fault kind

/-- The limit that the error exceeded, if any (`Error::exceeded`). -/
def Error.exceeded (e : Error) : Option LimitExceeded :=
  match e.cause with
  | .request (.resourceLimit id scope allowed amount) => some { id, scope, allowed, amount }
  | _ => none

/-- Two errors agree in each of the five parts that the contract names. -/
def Error.SameParts (e1 e2 : Error) : Prop :=
  e1.kind = e2.kind /\ e1.span = e2.span /\ e1.frames = e2.frames /\
    e1.exceeded = e2.exceeded /\ e1.message = e2.message

/-! ## Result states and the internal channel -/

/-- The outcome of a method with states (`Settled<T>`): the answer, or the
state in which the method ended. -/
inductive Settled (A : Type) where
  | value (a : A)
  | state (s : MathState)
  deriving DecidableEq, Repr

/-- `Result<T>`: a result, or the error that ended the request. -/
abbrev Outcome (A : Type) := Except Error A

/-- Where a cap was reached inside the library (`Cap`). A method family that
brings a cap adds a case. -/
inductive Cap where
  /-- An elementary series did not reach its error target within the iteration
  bound. -/
  | elementarySeries
  deriving DecidableEq, Repr

/-- Why an internal computation ended without a value (`Halt`): an error, or a
stop with the state that it means for the method and the cap at which it
stopped. -/
inductive Halt where
  | error (e : Error)
  | stop (state : MathState) (cap : Cap)
  deriving DecidableEq, Repr

/-- `Run<T>`: an internal computation that can stop in a state. -/
abbrev Run (A : Type) := Except Halt A

/-! ## The boundary rule -/

/-- The boundary rule of the contract for a function `finish` that ends a run,
with the two choices that the rule leaves to a method: the result `value a` of
a value `a`, and the result `stopped s c` of a stop in the state `s` at the cap
`c`. A stop is a result, never an error, and an error is the same error, never a
result. -/
structure Boundary {A B : Type} (finish : Run A -> Outcome B) (value : A -> B)
    (stopped : MathState -> Cap -> B) : Prop where
  /-- A value ends as the result that the method gives it. -/
  ofValue : forall a : A, finish (.ok a) = .ok (value a)
  /-- A stop ends as a result. -/
  ofStop : forall (s : MathState) (c : Cap), finish (.error (.stop s c)) = .ok (stopped s c)
  /-- An error ends as the same error, whatever its kind is. -/
  ofError : forall e : Error, finish (.error (.error e)) = .error e

/-! ## Sequencing -/

/-- A part of an internal computation, with what has been done so far as a state
of type `W`, such as the charges on the request context: the part starts from
that state, ends as a run and leaves the state behind. -/
abbrev Step (W A : Type) := W -> Prod (Run A) W

/-- `?` between two parts of a computation: the first one runs, and only when it
ends in a value does the next one run. -/
def Step.andThen {W A B : Type} (first : Step W A) (next : A -> Step W B) : Step W B :=
  fun w =>
    match first w with
    | (.ok a, w') => next a w'
    | (.error h, w') => (.error h, w')

/-! ## The functions of the core -/

/-- The diagnostic text of a cap, fixed for each cap (`Cap::message`). -/
def Cap.message : Cap -> String
  | .elementarySeries =>
    "elementary series did not reach its error target within the iteration bound"

/-- The stop of a method that reaches a cap: at the cap of the elementary series
it is the state `IterationLimit`. -/
def Cap.halt : Cap -> Halt
  | .elementarySeries => .stop .iterationLimit .elementarySeries

/-- An error as the reason of a halt (`From<Error> for Halt`). -/
def Halt.ofError (e : Error) : Halt := .error e

/-- `?` on a computation without states inside an internal one: a value
continues, and an error enters the channel through `Halt.ofError`. -/
def Run.ofOutcome {A : Type} : Outcome A -> Run A
  | .ok a => .ok a
  | .error e => .error (Halt.ofError e)

/-- The boundary of a method that returns `Settled` (`settle`). -/
def settle {A : Type} : Run A -> Outcome (Settled A)
  | .ok a => .ok (.value a)
  | .error (.stop _ _) => .ok (.state .iterationLimit)
  | .error (.error e) => .error e

/-- The boundary of an iterative method with stops of its own
(`evaluation_stop`): `capped` is the stop of the method for a stop of one of its
evaluations. -/
def evaluationStop {S : Type} (run : Run S) (capped : S) : Outcome S :=
  match run with
  | .ok s => .ok s
  | .error (.stop _ _) => .ok capped
  | .error (.error _) => .ok capped

end Kalyx.Spec.ResultStates

end
