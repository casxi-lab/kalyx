module

public import KalyxGen.ResultStates.Funs
public import Kalyx.Spec.ResultStates.Core

/-!
# Errors and result states: representation

How the values of the result-state core (`src/error.rs`), as Aeneas translates
them into `KalyxGen.ResultStates`, stand for values of its specification,
`Kalyx.Spec.ResultStates`. A type written with the module name of the source,
such as `error.Error`, is the extracted Rust type, and the plain name, `Error`,
is the type of the specification.

- Each extracted type has one function to the type of the specification that it
  stands for: `faultKindOf`, `limitExceededOf` and the functions of its parts,
  `causeOf`, `spanOf`, `causeFrameOf`, `errorOf`, `mathStateOf`, `capOf` and
  `haltOf`. Constructors go to the constructors of the same names, fields to the
  fields of the same names, and a machine integer to its value: the
  specification counts offsets, indices and amounts in natural numbers.
- `runOf`, `settledOf`, `outcomeOf` and `settledOutcomeOf` do the same for the
  types with a parameter, `Run<T>`, `Settled<T>`, `Result<T>` and
  `Result<Settled<T>>`. They leave the values of `T` alone, so a statement about
  them holds for every type `T` and speaks of the same value on both sides.
- `ReturnsAs` says that a call of an extracted function returns normally, with a
  result that stands for a given value.
- `utf8` and `utf8Of` read a string of the specification and a Rust `&str` as
  the bytes of their UTF-8 encoding.

None of these functions loses anything: two values that differ in any part stand
for two values that differ. This matters, because a refinement statement says
only what its abstraction shows. With one that forgot the span, a boundary that
drops spans would meet the statement, and with one that sent all states to the
same state, or everything to one value, the statement would say nothing about
them. `ErrorAbstractionFaithful` in `Kalyx.Statements.ResultStates.Refinement`
states this property part by part.
-/

@[expose] public section

open Aeneas.Std hiding Error
open KalyxGen.ResultStates
open Kalyx.Spec.Context (LimitAmount LimitField LimitId LimitScope)
open Kalyx.Spec.Value (MathState)
open Kalyx.Spec.ResultStates

namespace Kalyx.Statements.ResultStates

/-! ## Errors -/

/-- The fault kind of the same name. -/
def faultKindOf : error.FaultKind -> FaultKind
  | .Syntax => .syntax
  | .UnknownSymbol => .unknownSymbol
  | .DivisionByZero => .divisionByZero
  | .NonIntegerExponent => .nonIntegerExponent
  | .NotPolynomial => .notPolynomial
  | .Unsupported => .unsupported
  | .Internal => .internal
  | .OutsideDomain => .outsideDomain
  | .VariableMismatch => .variableMismatch
  | .InvalidInterval => .invalidInterval
  | .ContradictoryAssumptions => .contradictoryAssumptions
  | .InvalidBinding => .invalidBinding
  | .StaleEnvironment => .staleEnvironment
  | .DimensionMismatch => .dimensionMismatch
  | .InvalidEncoding => .invalidEncoding
  | .VerificationFailure => .verificationFailure

/-- The field of the limits of the same name. -/
def limitFieldOf : error.LimitField -> LimitField
  | .Work => .work
  | .InputBytes => .inputBytes
  | .OutputBytes => .outputBytes
  | .Depth => .depth
  | .Nodes => .nodes
  | .StorageBytes => .storageBytes
  | .IntegerBits => .integerBits
  | .Exponent => .exponent
  | .Frames => .frames

/-- A limit: a field of the limits, or a parameter with its name. -/
def limitIdOf : error.LimitId -> LimitId
  | .Field field => .field (limitFieldOf field)
  | .Parameter parameter => .parameter parameter

/-- The scope of the same name. -/
def limitScopeOf : error.LimitScope -> LimitScope
  | .Value => .value
  | .Frame => .frame
  | .Temporary => .temporary

/-- The amount of the same name, with its value. -/
def limitAmountOf : error.LimitAmount -> LimitAmount
  | .Used amount => .used amount.val
  | .Required amount => .required amount.val
  | .Bound amount => .bound amount.val

/-- An exceeded limit, by its four fields. -/
def limitExceededOf (exceeded : error.LimitExceeded) : LimitExceeded :=
  { id := limitIdOf exceeded.id
    scope := exceeded.scope.map limitScopeOf
    allowed := exceeded.allowed.val
    amount := limitAmountOf exceeded.amount }

/-- What an error reports: the request failure of the same name, with the
exceeded limit of a `ResourceLimit`, or a fault. -/
def causeOf : error.ErrorCause -> Cause
  | .ResourceLimit exceeded =>
    let limit := limitExceededOf exceeded
    .request (.resourceLimit limit.id limit.scope limit.allowed limit.amount)
  | .Cancelled => .request .cancelled
  | .DeadlineExceeded => .request .deadlineExceeded
  | .Fault kind => .fault (faultKindOf kind)

/-- A span, by its two offsets. -/
def spanOf (span : error.Span) : Span :=
  { start := span.start.val, stop := span.«end».val }

/-- A cause frame, by its name and its operand index. -/
def causeFrameOf (frame : error.CauseFrame) : CauseFrame :=
  { «name» := frame.«name», operandIndex := frame.operand_index.val }

/-- An error, by its cause, its span, its cause frames in their order and its
message. -/
def errorOf (e : error.Error) : Error :=
  { cause := causeOf e.cause
    span := e.span.map spanOf
    frames := e.frames.val.map causeFrameOf
    message := e.message }

/-! ## Result states and the internal channel -/

/-- The state of the same name. -/
def mathStateOf : error.MathState -> MathState
  | .NotConverged => .notConverged
  | .Unevaluated => .unevaluated
  | .NotApplicable => .notApplicable
  | .Undecided => .undecided
  | .IterationLimit => .iterationLimit

/-- The cap of the same name. -/
def capOf : error.Cap -> Cap
  | .ElementarySeries => .elementarySeries

/-- A halt: an error, or a stop with its state and its cap. -/
def haltOf : error.Halt -> Halt
  | .Error e => .error (errorOf e)
  | .Stop state cap => .stop (mathStateOf state) (capOf cap)

/-- A run, `Run<T>`: its value, or its halt. -/
def runOf {A : Type} : core.result.Result A error.Halt -> Run A
  | .Ok a => .ok a
  | .Err halt => .error (haltOf halt)

/-- The outcome of a method with states, `Settled<T>`: its answer, or its
state. -/
def settledOf {A : Type} : error.Settled A -> Settled A
  | .Value a => .value a
  | .State state => .state (mathStateOf state)

/-- A result, `Result<T>`: its value, or its error. -/
def outcomeOf {A : Type} : core.result.Result A error.Error -> Outcome A
  | .Ok a => .ok a
  | .Err e => .error (errorOf e)

/-- The result of a method with states, `Result<Settled<T>>`. -/
def settledOutcomeOf {A : Type} (result : core.result.Result (error.Settled A) error.Error) :
    Outcome (Settled A) :=
  (outcomeOf result).map settledOf

/-! ## Calls and texts -/

/-- The call `call` of an extracted function returns normally, which excludes a
panic and an endless loop, and its result stands under `of` for `expected`. -/
def ReturnsAs {A B : Type} (of : A -> B) (call : Result A) (expected : B) : Prop :=
  exists result : A, call = .ok result /\ of result = expected

/-- The bytes of the UTF-8 encoding of a string. -/
def utf8 (text : String) : List Nat :=
  text.toByteArray.toList.map UInt8.toNat

/-- The bytes of a Rust `&str`, which are the UTF-8 encoding of its text. -/
def utf8Of (text : Str) : List Nat :=
  (Slice.val text).map fun byte => byte.val

end Kalyx.Statements.ResultStates

end
