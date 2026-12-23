module

public import Kalyx.Statements.ResultStates.Refinement
public meta import Kalyx.Statements.ResultStates.Refinement

/-!
# Errors and result states: the frozen vectors on the extracted functions

The 13 vectors of `FrozenVectorWitnesses`, run through the functions of
`KalyxGen.ResultStates` when this module is built, so that they are checked
whether that statement is proved yet or not. Each `#guard` compares two results
with a written-out one: what the extracted function returns, read through
`Kalyx.Statements.ResultStates.Representation`, and what the function of the
specification gives for the same input. The extracted types have no decidable
equality, so the comparison is one of values of the specification, and an error
is compared by its five parts, each written out.

`Cap::message` cannot be run, since `String::from`, which it calls, is an
external function without a definition. The kernel checks instead which text it
passes to `String::from`, by unfolding `Cap::message`.

The vectors meet only some of the constructors of the extracted types, so the
last section compares the others by name.
-/

namespace Kalyx.SpecTests.ResultStates.Vectors

open Aeneas.Std hiding Error
open KalyxGen.ResultStates
open Kalyx.Spec.ResultStates
open Kalyx.Statements.ResultStates

private meta instance [BEq E] [BEq A] : BEq (Except E A) where
  beq
    | .ok a, .ok b => a == b
    | .error e1, .error e2 => e1 == e2
    | _, _ => false

/-! ## Reading a call -/

/-- The five parts of an error: kind, span, cause frames, exceeded limit and
message. -/
private meta abbrev Parts :=
  Prod ErrorKind (Prod (Option Span) (Prod (List CauseFrame) (Prod (Option LimitExceeded) String)))

private meta def partsOf (e : Error) : Parts :=
  (e.kind, e.span, e.frames, e.exceeded, e.message)

/-- An outcome, with an error taken apart. -/
private meta def ending {A : Type} : Outcome A -> Except Parts A
  | .ok a => .ok a
  | .error e => .error (partsOf e)

/-- What a call returns, `none` when it does not return normally. -/
private meta def returned {A : Type} (call : Result A) : Option A :=
  match call.match with
  | .ok a => some a
  | _ => none

/-- `settle` ends `run` in `expected`, in the code and in the specification. -/
private meta def settles (run : core.result.Result Nat error.Halt)
    (expected : Except Parts (Settled Nat)) : Bool :=
  (returned (error.settle run)).map (fun result => ending (settledOutcomeOf result)) ==
      some expected &&
    ending (settle (runOf run)) == expected

/-- `evaluation_stop` ends `run`, with `"capped"` for a stop of an evaluation,
in `expected`, in the code and in the specification. -/
private meta def stops (run : core.result.Result String error.Halt)
    (expected : Except Parts String) : Bool :=
  (returned (error.evaluation_stop run "capped")).map (fun result => ending (outcomeOf result)) ==
      some expected &&
    ending (evaluationStop (runOf run) "capped") == expected

/-- The parts of the error with which a run halts, `none` for a stop. -/
private meta def failure : Halt -> Option Parts
  | .error e => some (partsOf e)
  | .stop _ _ => none

private meta def exhaustedParts : Parts :=
  (.resourceLimit, some { start := 0, stop := 3 }, [],
    some { id := .field .work, scope := none, allowed := 10, amount := .required 11 },
    "resource limit exceeded: max_work")

private meta def zeroDivisionParts : Parts :=
  (.fault .divisionByZero, some { start := 0, stop := 7 },
    [{ «name» := "alg-at", operandIndex := 1 },
      { «name» := "algebraic-evaluation", operandIndex := 0 }],
    none, "division by zero")

/-! ## The vectors -/

-- 1. A value is the answer.
#guard settles (.Ok 7) (.ok (.value 7))

-- 2 to 6. A stop is the state that it carries, for each of the five states.
#guard settles (.Err (.Stop .NotConverged .ElementarySeries)) (.ok (.state .notConverged))
#guard settles (.Err (.Stop .Unevaluated .ElementarySeries)) (.ok (.state .unevaluated))
#guard settles (.Err (.Stop .NotApplicable .ElementarySeries)) (.ok (.state .notApplicable))
#guard settles (.Err (.Stop .Undecided .ElementarySeries)) (.ok (.state .undecided))
#guard settles (.Err (.Stop .IterationLimit .ElementarySeries)) (.ok (.state .iterationLimit))

-- 7 and 8. An error, a request failure or a fault, is the same error in its five
-- parts and not a state.
#guard settles (.Err (.Error exhausted)) (.error exhaustedParts)
#guard settles (.Err (.Error zeroDivision)) (.error zeroDivisionParts)

-- 9. The stop that the method reached itself is kept.
#guard stops (.Ok "decided") (.ok "decided")

-- 10. A stop of an evaluation is `capped`.
#guard stops (.Err (.Stop .IterationLimit .ElementarySeries)) (.ok "capped")

-- 11. An error is the same error in its five parts and not `capped`.
#guard stops (.Err (.Error zeroDivision)) (.error zeroDivisionParts)

-- 12. An error is the halt with that error.
#guard (returned (error.Halt.Insts.CoreConvertFromError.from zeroDivision)).map
    (fun halt => failure (haltOf halt)) == some (some zeroDivisionParts)
#guard failure (Halt.ofError (errorOf zeroDivision)) == some zeroDivisionParts

-- 13. The text that `Cap::message` passes to `String::from` is the fixed text of
-- the contract, byte for byte.
example : error.Cap.message .ElementarySeries =
    alloc.string.String.Insts.CoreConvertFromShared0Str.from
      (toStr "elementary series did not reach its error target within the iteration bound") :=
  rfl
#guard utf8Of
    (toStr "elementary series did not reach its error target within the iteration bound") ==
  utf8 (Cap.message (capOf .ElementarySeries))

/-! ## No part of an error is lost -/

/-- `exhausted` with the limit of the work of one value. -/
private meta def exhaustedByValue : error.Error :=
  let limit : error.LimitExceeded :=
    { id := .Field .Work, scope := some .Value, allowed := 10#u64, amount := .Required 11#u64 }
  { exhausted with cause := .ResourceLimit limit }

-- An error that differs in one part, the kind, the span, the cause frames, the
-- scope of the exceeded limit or the message, stands for another error.
#guard partsOf (errorOf { zeroDivision with cause := .Fault .Internal }) != zeroDivisionParts
#guard partsOf (errorOf { zeroDivision with span := none }) != zeroDivisionParts
#guard partsOf (errorOf { zeroDivision with frames := Slice.new _ }) != zeroDivisionParts
#guard partsOf (errorOf exhaustedByValue) != exhaustedParts
#guard partsOf (errorOf { zeroDivision with message := "" }) != zeroDivisionParts

/-! ## Each constructor stands for the one of its name

A representation that exchanges two names loses nothing, so
`ErrorAbstractionFaithful` allows it, and a vector finds it only in the
constructors that it meets. The checks below read constructors of the extracted
types, whose names begin with a capital letter, and compare each with the one of
the specification written out for it. They take every constructor that no vector
meets, and list the enumerations in full. -/

/-- The values `code` stand under `of` for the values `spec`, in that order. -/
private meta def named {A B : Type} [BEq B] (of : A -> B) (code : List A) (spec : List B) : Bool :=
  code.map of == spec

-- The 16 fault kinds.
#guard named faultKindOf
  [.Syntax, .UnknownSymbol, .DivisionByZero, .NonIntegerExponent, .NotPolynomial, .Unsupported,
    .Internal, .OutsideDomain, .VariableMismatch, .InvalidInterval, .ContradictoryAssumptions,
    .InvalidBinding, .StaleEnvironment, .DimensionMismatch, .InvalidEncoding, .VerificationFailure]
  [.syntax, .unknownSymbol, .divisionByZero, .nonIntegerExponent, .notPolynomial, .unsupported,
    .internal, .outsideDomain, .variableMismatch, .invalidInterval, .contradictoryAssumptions,
    .invalidBinding, .staleEnvironment, .dimensionMismatch, .invalidEncoding, .verificationFailure]

-- The 9 fields of the limits.
#guard named limitFieldOf
  [.Work, .InputBytes, .OutputBytes, .Depth, .Nodes, .StorageBytes, .IntegerBits, .Exponent,
    .Frames]
  [.work, .inputBytes, .outputBytes, .depth, .nodes, .storageBytes, .integerBits, .exponent,
    .frames]

-- The 2 forms of a limit, the 3 scopes and the 3 forms of an amount.
#guard named limitIdOf [.Field .Work, .Parameter "terms"] [.field .work, .parameter "terms"]
#guard named limitScopeOf [.Value, .Frame, .Temporary] [.value, .frame, .temporary]
#guard named limitAmountOf [.Used 1#u64, .Required 2#u64, .Bound 3#u64]
  [.used 1, .required 2, .bound 3]

-- The 2 request failures without an exceeded limit.
#guard named causeOf [.Cancelled, .DeadlineExceeded]
  [.request .cancelled, .request .deadlineExceeded]

end Kalyx.SpecTests.ResultStates.Vectors
