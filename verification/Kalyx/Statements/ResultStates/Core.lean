module

public import Kalyx.Spec.ResultStates.Core

/-!
# Statements about the result-state core

Registered A2 statements about `Kalyx.Spec.ResultStates.Core`, by the rules of
the errors contract (`docs/components/errors/contract.md`) that they check:

| Rule of the contract | Statement |
| --- | --- |
| "Mathematical states", the parts of an error at a boundary | `SameErrorHasFiveParts` |
| "Mathematical states", the boundary rule | `BoundaryRule` |
| CTX-R09, a cap is a state and an error is never one; `settle` | `SettleOutcomes` |
| CTX-R09, the outer method's own stops; `evaluation_stop` | `EvaluationStopOutcomes` |
| CTX-R09 for inner computations; NUM-R10, precedence of failures | `FirstHaltEndsComputation` |
| "Mathematical states", `?` on a computation without states | `ErrorEntersUnchanged` |
| "Caps in this release" | `CapTextAndState` |

Each statement holds for every value, every state, every cap and every error,
whether a request failure or a fault, and names the wrong implementations that
it rejects.
-/

@[expose] public section

namespace Kalyx.Statements.ResultStates

open Kalyx.Spec.ResultStates
open Kalyx.Spec.Value (MathState)

/-- What "the same error" means at a boundary: two errors are equal exactly when
they agree in their kind, span, cause frames, exceeded limit and message, and an
error has an exceeded limit exactly when its kind is `ResourceLimit`. The
statements below that keep an error therefore keep each of its five parts.

It rejects a notion of the same error that leaves a part out, under which a
boundary could drop a cause frame, the span or the scope of an exceeded limit
unnoticed. -/
def SameErrorHasFiveParts : Prop :=
  (forall e1 e2 : Error, e1.SameParts e2 <-> e1 = e2) /\
  (forall e : Error, e.exceeded.isSome = true <-> e.kind = .resourceLimit)

/-- The boundary rule:
* `settle` follows it, with a value as `Settled::Value` and a stop as
  `Settled::State` with the state of the stop;
* `evaluation_stop` follows it for every `capped`, with a value as itself and
  every stop as `capped`;
* at any boundary that follows it no stop is an error and no error is a result;
* it leaves no other freedom: two functions that follow it with the same results
  for values and stops agree on every run. An implementation of `settle` or
  `evaluation_stop` that differs from it on a single run breaks the rule.

It rejects a boundary that reports a cap as an error, one that turns an error of
some kind, such as an exhausted limit or a cancellation, into a state, and one
that treats some state or error apart from the others. -/
def BoundaryRule : Prop :=
  (forall A : Type, Boundary (settle (A := A)) .value (fun s _ => .state s)) /\
  (forall (S : Type) (capped : S),
    Boundary (fun run => evaluationStop run capped) id (fun _ _ => capped)) /\
  (forall (A B : Type) (finish : Run A -> Outcome B) (value : A -> B)
      (stopped : MathState -> Cap -> B),
    Boundary finish value stopped ->
      (forall (s : MathState) (c : Cap) (e : Error),
        Ne (finish (.error (.stop s c))) (.error e)) /\
      (forall (e : Error) (b : B), Ne (finish (.error (.error e))) (.ok b)) /\
      (forall other : Run A -> Outcome B, Boundary other value stopped ->
        forall run : Run A, other run = finish run))

/-- What an outcome of `settle` says about the run that it ended:
* it is the answer `a` exactly when the run ended in the value `a`;
* it is the state `s` exactly when the run stopped in the state `s`, at whatever
  cap;
* it is the error `e` exactly when the run failed with the error `e`.

It rejects a boundary that reports one fixed state, such as `IterationLimit`,
for every stop; one that confuses two of the five states; one that reports an
error as a state or a stop as an answer; and one that changes a part of an
error, such as its span, or replaces it by an error of its own. -/
def SettleOutcomes : Prop :=
  forall (A : Type) (run : Run A),
    (forall a : A, settle run = .ok (.value a) <-> run = .ok a) /\
    (forall s : MathState,
      settle run = .ok (.state s) <-> exists c : Cap, run = .error (.stop s c)) /\
    (forall e : Error, settle run = .error e <-> run = .error (.error e))

/-- What an outcome of `evaluation_stop` says about the run that it ended:
* it is the stop `s` exactly when the method reached `s` itself, or when one of
  its evaluations stopped and `s` is `capped`;
* it is the error `e` exactly when the run failed with the error `e`, whatever
  `capped` is;
* a stop of an evaluation gives the same outcome whatever its state and its cap
  are.

It rejects a boundary that returns `capped` for a stop that the method reached
itself; one that looks at the state or the cap of a stop, for instance one that
returns `capped` only for `IterationLimit`; and one that turns an error into
`capped` or changes a part of it. -/
def EvaluationStopOutcomes : Prop :=
  (forall (S : Type) (run : Run S) (capped s : S),
    evaluationStop run capped = .ok s <->
      run = .ok s \/
      (s = capped /\ exists (state : MathState) (cap : Cap), run = .error (.stop state cap))) /\
  (forall (S : Type) (run : Run S) (capped : S) (e : Error),
    evaluationStop run capped = .error e <-> run = .error (.error e)) /\
  (forall (S : Type) (capped : S) (state state' : MathState) (cap cap' : Cap),
    evaluationStop (.error (.stop state cap)) capped =
      evaluationStop (.error (.stop state' cap')) capped)

/-- The first halt ends a computation. When its first part, run from `w`, leaves
`w'`,
* and ends in a value, the next part runs from `w'` with that value;
* and stops in the state `s`, the outcome is the state `s` at `settle` and
  `capped` at `evaluation_stop`, and nothing after the first part has run: what
  has been done is `w'`;
* and fails with the error `e`, the outcome is the error `e` at both boundaries,
  and what has been done is `w'`.
The part that follows is arbitrary, so a request failure takes precedence over
every state that the computation would otherwise have reached, and an error
after a stop is never reached.

It rejects sequencing that runs the next part after a halt, for instance to
prefer a later error to an earlier stop or a later state to an earlier request
failure, and an inner stop that becomes an error of the outer method. -/
def FirstHaltEndsComputation : Prop :=
  forall (W A B : Type) (first : Step W A) (next : A -> Step W B) (w w' : W),
    (forall a : A, first w = (.ok a, w') -> first.andThen next w = next a w') /\
    (forall (s : MathState) (c : Cap), first w = (.error (.stop s c), w') ->
      settle (first.andThen next w).1 = .ok (.state s) /\
      (forall capped : B, evaluationStop (first.andThen next w).1 capped = .ok capped) /\
      (first.andThen next w).2 = w') /\
    (forall e : Error, first w = (.error (.error e), w') ->
      settle (first.andThen next w).1 = .error e /\
      (forall capped : B, evaluationStop (first.andThen next w).1 capped = .error e) /\
      (first.andThen next w).2 = w')

/-- An error enters the internal channel unchanged:
* `From<Error> for Halt` gives the halt with that same error;
* a computation without states that runs inside an internal one keeps its
  outcome, its value or its error, at both boundaries.

It rejects a conversion that makes a stop of an error, for instance of a
`ResourceLimit` error, as well as one that drops or rewrites a part of it. -/
def ErrorEntersUnchanged : Prop :=
  (forall e : Error, Halt.ofError e = .error e) /\
  (forall (A : Type) (r : Outcome A), settle (Run.ofOutcome r) = r.map .value) /\
  (forall (S : Type) (r : Outcome S) (capped : S), evaluationStop (Run.ofOutcome r) capped = r)

/-- The cap of this release:
* the diagnostic text of `ElementarySeries` is the fixed text of the contract,
  letter for letter;
* a method that reaches a cap ends in the state `IterationLimit` at `settle` and
  in its own stop at `evaluation_stop`, and in an error at neither.

It rejects any other wording of the text and a cap that is reported as an error
or as another state. -/
def CapTextAndState : Prop :=
  Cap.message .elementarySeries =
    "elementary series did not reach its error target within the iteration bound" /\
  (forall (A : Type) (c : Cap), settle (A := A) (.error c.halt) = .ok (.state .iterationLimit)) /\
  (forall (S : Type) (c : Cap) (capped : S), evaluationStop (.error c.halt) capped = .ok capped)

end Kalyx.Statements.ResultStates

end
