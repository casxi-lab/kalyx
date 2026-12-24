module

public meta import Kalyx.Statements.SeriesSummer.Vectors

/-!
# Executable tests of the extracted summation loop

Evaluates the 14 vectors of `SummerVectorWitnesses` on `sum_series`, as Aeneas
extracts it from `src/numerical/summer.rs`, and those without a halt of a hook on
`sumSeries` of the specification. The expected calls are written out here.
-/

open Aeneas Aeneas.Std Result
open KalyxGen.SeriesSummer
open Kalyx.Spec.Enclosures (sumSeries threshold small)
open Kalyx.Statements.SeriesSummer

namespace Kalyx.SpecTests.SeriesSummer.VectorTests

/-! ## Results as data that can be compared -/

/-- A result of the loop: a partial sum with its tail bound, or a halt by the name
of its constructor and of the state. -/
inductive Shown where
  | sum (sum tail : Rat)
  | error (cause : String)
  | stop (state : String)
  deriving DecidableEq

/-- The name of a state. -/
meta def stateName : error.MathState -> String
  | .NotConverged => "NotConverged"
  | .Unevaluated => "Unevaluated"
  | .NotApplicable => "NotApplicable"
  | .Undecided => "Undecided"
  | .IterationLimit => "IterationLimit"

/-- The name of a cause. -/
meta def causeName : error.ErrorCause -> String
  | .ResourceLimit _ => "ResourceLimit"
  | .Cancelled => "Cancelled"
  | .DeadlineExceeded => "DeadlineExceeded"
  | .Fault _ => "Fault"

/-- A halt as data. -/
meta def shownHalt : error.Halt -> Shown
  | .Error e => .error (causeName e.cause)
  | .Stop state .ElementarySeries => .stop (stateName state)

/-- The result, the number of advances, the calls and the open frames that
`summed` returns; `none` for a failure. -/
meta def shown (s : Script) (bits : U32) (maximum : Usize) (c : Log := {}) :
    Option (Prod Shown (Prod Nat (Prod (List Call) Nat))) :=
  match (summed s bits maximum c).match with
  | .ok (.Ok p, s, c) => some (.sum p.sum p.tail, s.advanced, c.calls, c.frames.val)
  | .ok (.Err h, s, c) => some (shownHalt h, s.advanced, c.calls, c.frames.val)
  | _ => none

#guard [error.MathState.NotConverged, .Unevaluated, .NotApplicable, .Undecided,
    .IterationLimit].map stateName ==
  ["NotConverged", "Unevaluated", "NotApplicable", "Undecided", "IterationLimit"]
#guard [error.ErrorCause.ResourceLimit
      { id := .Field .Work, scope := none, allowed := 0#u64, amount := .Used 1#u64 },
    .Cancelled, .DeadlineExceeded, .Fault .Internal].map causeName ==
  ["ResourceLimit", "Cancelled", "DeadlineExceeded", "Fault"]

/-- An error. -/
meta def cancelled : error.Halt :=
  .Error { cause := .Cancelled, span := none, message := "", frames := Slice.new _ }

/-- A halt that is no error and no iteration limit. -/
meta def notConverged : error.Halt := .Stop .NotConverged .ElementarySeries

#guard shownHalt cancelled == .error "Cancelled"
#guard shownHalt notConverged == .stop "NotConverged"

/-- The five calls of step 0 with the tail bound `t`. -/
meta def first (t : Rat) : List Call :=
  [.term 0, .tail 0 1, .stops t 0, .accumulate 0 10 1, .advance 0 1]

/-! ## The bound is reached: V01, V02, V05, V07 -/

#guard shown { tails := [] } 0#u32 0#usize == some (.stop "IterationLimit", 0, [.restore 5], 5)
#guard shown { tails := [1] } 0#u32 1#usize ==
  some (.stop "IterationLimit", 1, first 1 ++ [.restore 5], 5)
#guard shown { tails := [1 / 8, 1 / 8] } 0#u32 2#usize ==
  some (.stop "IterationLimit", 2, first (1 / 8) ++ [.term 1, .tail 1 2, .stops (1 / 8) 0,
    .accumulate 1 11 2, .advance 1 2, .restore 5], 5)
#guard shown { tails := [65537 / 1048576] } 0#u32 1#usize ==
  some (.stop "IterationLimit", 1, first (65537 / 1048576) ++ [.restore 5], 5)

/-! ## The loop stops: V03, V04, V06, V08, V14 -/

#guard shown { tails := [1 / 16] } 0#u32 1#usize ==
  some (.sum 10 (1 / 16), 0, [.term 0, .tail 0 1, .stops (1 / 16) 0], 9)
#guard shown { tails := [1 / 8, 1 / 16] } 0#u32 2#usize ==
  some (.sum 11 (1 / 16), 1, first (1 / 8) ++ [.term 1, .tail 1 2, .stops (1 / 16) 0], 9)
#guard shown { tails := [1 / 8, 1 / 8, 1 / 32] } 0#u32 3#usize ==
  some (.sum 13 (1 / 32), 2, first (1 / 8) ++ [.term 1, .tail 1 2, .stops (1 / 8) 0,
    .accumulate 1 11 2, .advance 1 2, .term 2, .tail 2 3, .stops (1 / 32) 0], 9)
#guard shown { tails := [1 / 4096] } 8#u32 1#usize ==
  some (.sum 10 (1 / 4096), 0, [.term 0, .tail 0 1, .stops (1 / 4096) 8], 9)
#guard shown { tails := [1 / 16, 1] } 0#u32 2#usize ==
  some (.sum 10 (1 / 16), 0, [.term 0, .tail 0 1, .stops (1 / 16) 0], 9)

/-! ## A hook halts: V09 to V13 -/

#guard [cancelled, notConverged].all fun h =>
  shown { tails := [1, 1], halts := some (.term, 1, h) } 0#u32 2#usize ==
      some (shownHalt h, 1, first 1 ++ [.term 1, .restore 5], 5) &&
    shown { tails := [1, 1], halts := some (.tail, 0, h) } 0#u32 2#usize ==
      some (shownHalt h, 0, [.term 0, .tail 0 1, .restore 5], 5) &&
    shown { tails := [1, 1] } 0#u32 2#usize { halt := some h } ==
      some (shownHalt h, 0, [.term 0, .tail 0 1, .stops 1 0, .restore 5], 5) &&
    shown { tails := [1, 1], halts := some (.accumulate, 0, h) } 0#u32 2#usize ==
      some (shownHalt h, 0, [.term 0, .tail 0 1, .stops 1 0, .accumulate 0 10 1, .restore 5], 5) &&
    shown { tails := [1, 1], halts := some (.advance, 0, h) } 0#u32 2#usize ==
      some (shownHalt h, 0, first 1 ++ [.restore 5], 5)

/-! ## The specification: V01 to V08 and V14 -/

/-- `sumSeries` on a list of tail bounds. -/
meta def specified (tails : List Rat) (bits maximum : Nat) :=
  sumSeries (fun n => tails.getD n 1) bits maximum

#guard specified [] 0 0 == .state .iterationLimit
#guard specified [1] 0 1 == .state .iterationLimit
#guard specified [1 / 16] 0 1 == .ok 0
#guard specified [1 / 8, 1 / 16] 0 2 == .ok 1
#guard specified [1 / 8, 1 / 8] 0 2 == .state .iterationLimit
#guard specified [1 / 8, 1 / 8, 1 / 32] 0 3 == .ok 2
#guard specified [65537 / 1048576] 0 1 == .state .iterationLimit
#guard specified [1 / 4096] 8 1 == .ok 0
#guard specified [1 / 16, 1] 0 2 == .ok 0

end Kalyx.SpecTests.SeriesSummer.VectorTests
