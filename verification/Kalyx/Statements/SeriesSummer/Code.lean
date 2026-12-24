module

public import KalyxGen.SeriesSummer.Funs

/-!
# The extracted summation loop: runs of its hooks

`sum_series_steps` of `src/numerical/summer.rs` is generic: it calls the four
hooks of a `Series` and the stop rule of a `SummationContext`, which may be any
functions. A statement about it therefore speaks of a `Trace`: for each step, the
series and the context that a hook was called with, and what it returned. The
predicates below say that the hooks of a step did return this. They are
hypotheses about the hooks, and nothing is said of a step that the loop does not
reach.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KalyxGen.SeriesSummer
open numerical.summer

namespace Kalyx.Statements.SeriesSummer

/-- The states of a run of the loop, by step. Before step `n` the loop holds
`series n`, `context n` and the partial sum `sum n`. In the step, `term` returns
`candidate n` and leaves `termed n` and `afterTerm n`; `tail` returns `bound n`
and leaves `afterTail n`; the stop rule leaves `afterStops n`; `accumulate`
returns `sum (n + 1)` and leaves `afterAccumulate n`; and `advance` leaves
`series (n + 1)` and `context (n + 1)`. -/
structure Trace (S B R C : Type) where
  series : Nat -> S
  context : Nat -> C
  sum : Nat -> B
  candidate : Nat -> B
  termed : Nat -> S
  afterTerm : Nat -> C
  bound : Nat -> R
  afterTail : Nat -> C
  afterStops : Nat -> C
  afterAccumulate : Nat -> C

variable {S B R C : Type}

/-- `sum_series_steps` from the start of the trace. -/
def Trace.run (t : Trace S B R C) (contexts : SummationContext C R) (hooks : Series S B R C)
    (bits : U32) (maximum : Usize) :
    Result (Prod (core.result.Result (PartialSum B R) error.Halt) (Prod S C)) :=
  sum_series_steps contexts hooks (t.series 0) (t.sum 0) bits maximum (t.context 0)

section Steps

variable (t : Trace S B R C) (contexts : SummationContext C R) (hooks : Series S B R C)
  (bits : U32) (i : Usize)

/-- In step `i`, `term` returns the candidate term. -/
def Trace.Proposes : Prop :=
  hooks.term (t.series i.val) i bits (t.context i.val) =
    ok (.Ok (t.candidate i.val), t.termed i.val, t.afterTerm i.val)

/-- In step `i`, `tail` returns the tail bound. -/
def Trace.Bounds : Prop :=
  hooks.tail (t.termed i.val) i (t.candidate i.val) (t.afterTerm i.val) =
    ok (.Ok (t.bound i.val), t.afterTail i.val)

/-- In step `i`, the stop rule answers `answer`. -/
def Trace.Answers (answer : Bool) : Prop :=
  contexts.stops (t.afterTail i.val) (t.bound i.val) bits = ok (.Ok answer, t.afterStops i.val)

/-- In step `i`, `accumulate` returns the next partial sum. -/
def Trace.Accumulates : Prop :=
  hooks.accumulate (t.termed i.val) i (t.sum i.val) (t.candidate i.val) bits
      (t.afterStops i.val) =
    ok (.Ok (t.sum (i.val + 1)), t.afterAccumulate i.val)

/-- In step `i`, `advance` returns normally. -/
def Trace.Advances : Prop :=
  hooks.advance (t.termed i.val) i (t.candidate i.val) bits (t.afterAccumulate i.val) =
    ok (.Ok (), t.series (i.val + 1), t.context (i.val + 1))

/-- Step `i` does not stop and does not halt. -/
def Trace.Passes : Prop :=
  t.Proposes hooks bits i /\ t.Bounds hooks i /\ t.Answers contexts bits i false /\
    t.Accumulates hooks bits i /\ t.Advances hooks bits i

end Steps

end Kalyx.Statements.SeriesSummer

end
