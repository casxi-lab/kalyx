module

public meta import Kalyx.Spec.ResultStates.Core

/-!
# Specification tests for errors and result states

Executable `#guard` checks over `Kalyx.Spec.ResultStates.Core`, 26 tests in the
numbered comments below: 13 of `settle` (1 to 11, 25 and 26), 11 of
`evaluation_stop` (12 to 22), and one each of `Cap::message` (23) and
`From<Error> for Halt` (24). They reach every case of `Settled`, `MathState` and
`Cap` and every branch of the two boundaries. The expected parts of an error are
written out, not read from the error that goes in.
-/

namespace Kalyx.SpecTests.ResultStates

open Kalyx.Spec.ResultStates
open Kalyx.Spec.Value (MathState)

private meta instance [BEq E] [BEq A] : BEq (Except E A) where
  beq
    | .ok a, .ok b => a == b
    | .error e1, .error e2 => e1 == e2
    | _, _ => false

/-! ## Fixtures -/

/-- A run that stopped in the state `s`. -/
private meta def stop {A : Type} (s : MathState) : Run A := .error (.stop s .elementarySeries)

/-- A run that failed with the error `e`. -/
private meta def fail {A : Type} (e : Error) : Run A := .error (.error e)

/-- The five parts of an error: kind, span, cause frames, exceeded limit and
message. -/
private meta abbrev Parts :=
  Prod ErrorKind (Prod (Option Span) (Prod (List CauseFrame) (Prod (Option LimitExceeded) String)))

/-- The five parts of the error in which an outcome ends, `none` for a result. -/
private meta def failure {A : Type} : Outcome A -> Option Parts
  | .ok _ => none
  | .error e => some (e.kind, e.span, e.frames, e.exceeded, e.message)

/-- An exhausted limit, with a span and without cause frames. -/
private meta def exhausted : Error :=
  { cause := .request (.resourceLimit (.field .work) none 10 (.required 11))
    span := some { start := 0, stop := 3 }
    frames := []
    message := "resource limit exceeded: max_work" }

private meta def exhaustedParts : Parts :=
  (.resourceLimit, some { start := 0, stop := 3 }, [],
    some { id := .field .work, scope := none, allowed := 10, amount := .required 11 },
    "resource limit exceeded: max_work")

/-- A cancellation, with a span. -/
private meta def cancelled : Error :=
  { cause := .request .cancelled
    span := some { start := 1, stop := 2 }
    frames := []
    message := "computation cancelled" }

private meta def cancelledParts : Parts :=
  (.cancelled, some { start := 1, stop := 2 }, [], none, "computation cancelled")

/-- A passed deadline, without a span. -/
private meta def expired : Error :=
  { cause := .request .deadlineExceeded
    span := none
    frames := []
    message := "deadline exceeded" }

private meta def expiredParts : Parts :=
  (.deadlineExceeded, none, [], none, "deadline exceeded")

/-- A domain error, with a span and two cause frames. -/
private meta def zeroDivision : Error :=
  { cause := .fault .divisionByZero
    span := some { start := 0, stop := 7 }
    frames := [{ name := "alg-at", operandIndex := 1 },
      { name := "algebraic-evaluation", operandIndex := 0 }]
    message := "division by zero" }

private meta def zeroDivisionParts : Parts :=
  (.fault .divisionByZero, some { start := 0, stop := 7 },
    [{ name := "alg-at", operandIndex := 1 },
      { name := "algebraic-evaluation", operandIndex := 0 }],
    none, "division by zero")

/-- An invalid input, with a span. -/
private meta def badInput : Error :=
  { cause := .fault .syntax
    span := some { start := 0, stop := 1 }
    frames := []
    message := "unexpected character" }

private meta def badInputParts : Parts :=
  (.fault .syntax, some { start := 0, stop := 1 }, [], none, "unexpected character")

/-! ## `settle`: values, states and errors -/

-- 1. A value is the answer.
#guard settle (.ok 7) == .ok (.value 7)

-- 2 to 6. A stop is the state that it carries, for each of the five states.
#guard settle (A := Nat) (stop .notConverged) == .ok (.state .notConverged)
#guard settle (A := Nat) (stop .unevaluated) == .ok (.state .unevaluated)
#guard settle (A := Nat) (stop .notApplicable) == .ok (.state .notApplicable)
#guard settle (A := Nat) (stop .undecided) == .ok (.state .undecided)
#guard settle (A := Nat) (stop .iterationLimit) == .ok (.state .iterationLimit)

-- 7 to 11. An error is the same error in its five parts, a request failure as
-- well as a fault, and never a state.
#guard failure (settle (A := Nat) (fail exhausted)) == some exhaustedParts
#guard failure (settle (A := Nat) (fail cancelled)) == some cancelledParts
#guard failure (settle (A := Nat) (fail expired)) == some expiredParts
#guard failure (settle (A := Nat) (fail zeroDivision)) == some zeroDivisionParts
#guard failure (settle (A := Nat) (fail badInput)) == some badInputParts

/-! ## `evaluation_stop`: own stops, stops of evaluations and errors -/

-- 12. The stop that the method reached itself is kept.
#guard evaluationStop (.ok "decided") "capped" == .ok "decided"

-- 13 to 17. A stop of an evaluation is `capped`, whatever its state is.
#guard evaluationStop (stop .notConverged) "capped" == .ok "capped"
#guard evaluationStop (stop .unevaluated) "capped" == .ok "capped"
#guard evaluationStop (stop .notApplicable) "capped" == .ok "capped"
#guard evaluationStop (stop .undecided) "capped" == .ok "capped"
#guard evaluationStop (stop .iterationLimit) "capped" == .ok "capped"

-- 18 to 22. An error is the same error in its five parts and never `capped`.
#guard failure (evaluationStop (fail exhausted) "capped") == some exhaustedParts
#guard failure (evaluationStop (fail cancelled) "capped") == some cancelledParts
#guard failure (evaluationStop (fail expired) "capped") == some expiredParts
#guard failure (evaluationStop (fail zeroDivision) "capped") == some zeroDivisionParts
#guard failure (evaluationStop (fail badInput) "capped") == some badInputParts

/-! ## `Cap::message` and `From<Error> for Halt` -/

-- 23. The diagnostic text of the cap is the fixed text of the contract.
#guard Cap.elementarySeries.message ==
  "elementary series did not reach its error target within the iteration bound"

-- 24. An error is the halt with that error, and comes back from the boundary.
#guard [exhausted, cancelled, expired, zeroDivision, badInput].all fun e =>
  Halt.ofError e == .error e
#guard [exhausted, cancelled, expired, zeroDivision, badInput].map (fun e =>
    failure (settle (A := Nat) (.error (Halt.ofError e)))) ==
  [some exhaustedParts, some cancelledParts, some expiredParts, some zeroDivisionParts,
    some badInputParts]

/-! ## Sequencing: the first halt ends the computation -/

/-- A part of a computation that notes its name and ends as `run`. -/
private meta def part (name : String) (run : Run Nat) : Step (List String) Nat :=
  fun done => (run, done ++ [name])

-- 25. A stop before an error is the state of the stop, and the part with the
-- error does not run; after a value it does.
#guard
  let failing := fun _ : Nat => part "failing" (fail zeroDivision)
  let (stopped, done) := (part "series" (.error Cap.elementarySeries.halt)).andThen failing []
  let (failed, all) := (part "series" (.ok 3)).andThen failing []
  settle stopped == .ok (.state .iterationLimit) && done == ["series"] &&
    failure (settle failed) == some zeroDivisionParts && all == ["series", "failing"]

-- 26. A request failure before a stop is that failure, and the part that would
-- stop does not run.
#guard
  let stopping := fun _ : Nat => part "series" (.error Cap.elementarySeries.halt)
  let (run, done) := (part "charge" (fail cancelled)).andThen stopping []
  failure (settle run) == some cancelledParts && done == ["charge"]

end Kalyx.SpecTests.ResultStates
