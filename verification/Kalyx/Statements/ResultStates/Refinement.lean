module

public import Kalyx.Statements.ResultStates.Representation

/-!
# Errors and result states: refinement statements

Registered A3 statements about the result-state core of `src/error.rs`: each of
its four functions, as extracted into `KalyxGen.ResultStates`, refines the
function of the same name in the specification, `Kalyx.Spec.ResultStates`. They
are written from that specification and from the errors contract
(`docs/components/errors/contract.md`), and read the extracted values only
through the functions of `Kalyx.Statements.ResultStates.Representation`.

| Extracted function | Function of the specification | Statement |
| --- | --- | --- |
| `settle` | `settle` | `SettleRefines` |
| `evaluation_stop` | `evaluationStop` | `EvaluationStopRefines` |
| `From<Error> for Halt` | `Halt.ofError` | `HaltFromRefines` |
| `Cap::message` | `Cap.message` | `CapMessageRefines` |

`ErrorAbstractionFaithful` says that the representation loses nothing, which the
statements of the table need to mean what they seem to mean, and
`FrozenVectorWitnesses` applies the extracted functions to 13 written-out inputs.
With the first, what the statements of `Kalyx.Statements.ResultStates.Core` say
about the specification holds for the code: `BoundaryRule`, `SettleOutcomes`
and `EvaluationStopOutcomes` for the two boundaries, `ErrorEntersUnchanged` for
`From<Error> for Halt`, `CapTextAndState` for `Cap::message`, and of
`FirstHaltEndsComputation` what the two boundaries make of a halt. Its other
half, that `?` runs nothing after a halt, concerns no extracted function and is
not refined here.

The extraction leaves one function without a definition, `String::from`, by
which `Cap::message` builds its owned string: `CapMessageRefines` says how the
statement treats it.
-/

@[expose] public section

open Aeneas.Std hiding Error
open KalyxGen.ResultStates
open Kalyx.Spec.Value (MathState)
open Kalyx.Spec.ResultStates

namespace Kalyx.Statements.ResultStates

/-! ## The representation loses nothing -/

/-- Two values stand under `of` for the same value only if they are the same. -/
def Faithful {A B : Type} (of : A -> B) : Prop :=
  forall a1 a2 : A, of a1 = of a2 <-> a1 = a2

/-- The representation of errors, states, caps and results keeps every
difference:
* two extracted errors stand for errors that agree in their kind and exceeded
  limit, in their span, in their cause frames or in their message exactly when
  they agree in the field that holds that part, and in all five parts, which is
  what "the same error" means (`SameErrorHasFiveParts`), exactly when they are
  the same error;
* the five states stay apart, and each state and each cap of the specification
  is one of the code; two caps would have to stay apart as well, but there is
  only one so far;
* halts, runs and results that differ stand for halts, runs and results that
  differ, for every type of their values.

It rejects a representation that leaves out a part of an error, such as its span
or the scope of an exceeded limit, that shortens the cause frames or that sends
two states to one. Under such a representation the statements below would hold
for functions that lose the same part. It allows one that exchanges two
constructors, such as two fault kinds, and loses nothing: the vectors below and
the checks of `Kalyx.SpecTests.ResultStates.Vectors` compare the constructors by
name. -/
def ErrorAbstractionFaithful : Prop :=
  (forall e1 e2 : error.Error,
    ((errorOf e1).kind = (errorOf e2).kind /\ (errorOf e1).exceeded = (errorOf e2).exceeded <->
      e1.cause = e2.cause) /\
    ((errorOf e1).span = (errorOf e2).span <-> e1.span = e2.span) /\
    ((errorOf e1).frames = (errorOf e2).frames <-> e1.frames = e2.frames) /\
    ((errorOf e1).message = (errorOf e2).message <-> e1.message = e2.message) /\
    ((errorOf e1).SameParts (errorOf e2) <-> e1 = e2)) /\
  (Faithful mathStateOf /\ forall s : MathState, exists state, mathStateOf state = s) /\
  (Faithful capOf /\ forall c : Cap, exists cap, capOf cap = c) /\
  Faithful haltOf /\
  (forall A : Type, Faithful (runOf (A := A))) /\
  (forall A : Type, Faithful (outcomeOf (A := A))) /\
  (forall A : Type, Faithful (settledOutcomeOf (A := A)))

/-! ## The boundaries -/

/-- `settle` returns normally on every run, for every type of its values, with
the outcome that `settle` of the specification gives for that run: a value is
the answer, a stop is the state that it carries, and an error is the same error.

It rejects a boundary that panics or does not end on some run; one that makes an
answer of a stop or a state of a value; one that reports a stop as an error, or
one fixed state for every stop; and one that reports an error as a state, or
drops or changes one of its five parts, such as its span. -/
def SettleRefines : Prop :=
  forall (T : Type) (run : core.result.Result T error.Halt),
    ReturnsAs settledOutcomeOf (error.settle run) (settle (runOf run))

/-- `evaluation_stop` returns normally on every run and with every `capped`, for
every type of stops, with the outcome that `evaluationStop` of the specification
gives for them: a stop that the method reached itself is kept, a stop of one of
its evaluations is `capped`, whatever its state and its cap are, and an error is
the same error.

It rejects a boundary that panics or does not end on some run; one that returns
`capped` for a stop that the method reached itself or for an error; one that
reports a stop of an evaluation as an error; and one that drops or changes a
part of an error, such as its span. -/
def EvaluationStopRefines : Prop :=
  forall (S : Type) (run : core.result.Result S error.Halt) (capped : S),
    ReturnsAs outcomeOf (error.evaluation_stop run capped) (evaluationStop (runOf run) capped)

/-! ## The conversion of an error and the text of a cap -/

/-- `From<Error> for Halt` returns normally for every error, a request failure
as well as a fault, with the halt that `Halt.ofError` of the specification gives
for it, which holds the same error.

It rejects a conversion that makes a stop of an error, as well as one that drops
or changes a part of it. -/
def HaltFromRefines : Prop :=
  forall e : error.Error,
    ReturnsAs haltOf (error.Halt.Insts.CoreConvertFromError.from e) (Halt.ofError (errorOf e))

/-- `Cap::message` is `String::from` applied to the text that `Cap.message` of
the specification fixes for the cap, letter for letter, and does nothing else.

`String::from` is a function of the Rust standard library that the extraction
leaves without a definition: its generated declaration only gives its type, and
nothing is assumed about it. So the statement names the text that is passed to
it and says nothing about the string that comes back, not even that the call
returns; that `String::from` returns the text that it is given is trusted, not
proved. The equation still fixes the text: proved without an assumption about
`String::from`, it holds for every function in its place, also for one that
gives different results for different texts.

It rejects a function that passes any other text to `String::from`. -/
def CapMessageRefines : Prop :=
  forall cap : error.Cap, exists text : Str,
    error.Cap.message cap = alloc.string.String.Insts.CoreConvertFromShared0Str.from text /\
      utf8Of text = utf8 (Cap.message (capOf cap))

/-! ## Witnesses on the frozen vectors -/

/-- An exhausted limit, with a span and without cause frames. -/
def exhausted : error.Error :=
  { cause := .ResourceLimit
      { id := .Field .Work, scope := none, allowed := 10#u64, amount := .Required 11#u64 }
    span := some { start := 0#usize, «end» := 3#usize }
    message := "resource limit exceeded: max_work"
    frames := Slice.new error.CauseFrame }

/-- A division by zero, with a span and two cause frames, outer first. -/
def zeroDivision : error.Error :=
  { cause := .Fault .DivisionByZero
    span := some { start := 0#usize, «end» := 7#usize }
    message := "division by zero"
    frames := Slice.from
      [{ «name» := "alg-at", operand_index := 1#u64 },
        { «name» := "algebraic-evaluation", operand_index := 0#u64 }]
      (by scalar_tac) }

/-- The error of the specification that `exhausted` is to stand for. -/
def exhaustedError : Error :=
  { cause := .request (.resourceLimit (.field .work) none 10 (.required 11))
    span := some { start := 0, stop := 3 }
    frames := []
    message := "resource limit exceeded: max_work" }

/-- The error of the specification that `zeroDivision` is to stand for. -/
def zeroDivisionError : Error :=
  { cause := .fault .divisionByZero
    span := some { start := 0, stop := 7 }
    frames := [{ «name» := "alg-at", operandIndex := 1 },
      { «name» := "algebraic-evaluation", operandIndex := 0 }]
    message := "division by zero" }

/-- The extracted functions on 13 inputs, each with its written-out result:
1. `settle` of a value is the answer;
2. to 6. `settle` of a stop is its state, for each of the five states;
7. and 8. `settle` of an exhausted limit and of a division by zero is that error;
9. `evaluation_stop` keeps the stop that the method reached itself;
10. `evaluation_stop` gives `capped` for a stop of an evaluation;
11. `evaluation_stop` of a division by zero is that error;
12. `From<Error> for Halt` gives the halt with that error;
13. `Cap::message` passes the text of the contract to `String::from`.

The results are written in the types of the specification and not computed by
it, so the statement also fixes which state, kind and part of the specification
each one of the code stands for, on these inputs. It rejects a representation
that exchanges two states, which `ErrorAbstractionFaithful` alone would allow. -/
def FrozenVectorWitnesses : Prop :=
  -- 1.
  ReturnsAs settledOutcomeOf (error.settle (.Ok 7#u8)) (.ok (.value 7#u8)) /\
  -- 2 to 6.
  ReturnsAs settledOutcomeOf (error.settle (T := U8) (.Err (.Stop .NotConverged .ElementarySeries)))
    (.ok (.state .notConverged)) /\
  ReturnsAs settledOutcomeOf (error.settle (T := U8) (.Err (.Stop .Unevaluated .ElementarySeries)))
    (.ok (.state .unevaluated)) /\
  ReturnsAs settledOutcomeOf (error.settle (T := U8) (.Err (.Stop .NotApplicable .ElementarySeries)))
    (.ok (.state .notApplicable)) /\
  ReturnsAs settledOutcomeOf (error.settle (T := U8) (.Err (.Stop .Undecided .ElementarySeries)))
    (.ok (.state .undecided)) /\
  ReturnsAs settledOutcomeOf (error.settle (T := U8) (.Err (.Stop .IterationLimit .ElementarySeries)))
    (.ok (.state .iterationLimit)) /\
  -- 7 and 8.
  ReturnsAs settledOutcomeOf (error.settle (T := U8) (.Err (.Error exhausted)))
    (.error exhaustedError) /\
  ReturnsAs settledOutcomeOf (error.settle (T := U8) (.Err (.Error zeroDivision)))
    (.error zeroDivisionError) /\
  -- 9 to 11.
  ReturnsAs outcomeOf (error.evaluation_stop (.Ok "decided") "capped") (.ok "decided") /\
  ReturnsAs outcomeOf
    (error.evaluation_stop (.Err (.Stop .IterationLimit .ElementarySeries)) "capped")
    (.ok "capped") /\
  ReturnsAs outcomeOf (error.evaluation_stop (.Err (.Error zeroDivision)) "capped")
    (.error zeroDivisionError) /\
  -- 12.
  ReturnsAs haltOf (error.Halt.Insts.CoreConvertFromError.from zeroDivision)
    (.error zeroDivisionError) /\
  -- 13.
  (exists text : Str,
    error.Cap.message .ElementarySeries =
        alloc.string.String.Insts.CoreConvertFromShared0Str.from text /\
      utf8Of text =
        utf8 "elementary series did not reach its error target within the iteration bound")

end Kalyx.Statements.ResultStates

end
