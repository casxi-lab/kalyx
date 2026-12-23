module

public import Kalyx.Statements.SeriesSummer.Code
public import Kalyx.Spec.Enclosures.Accounting

/-!
# The extracted summation loop refines the specification

`sum_series_steps` and `sum_series` of `src/numerical/summer.rs`, as Aeneas
translates them into `KalyxGen.SeriesSummer`, for any types of series, sums,
tail bounds and contexts and any implementation of the two traits.

The extraction cuts nothing, so the statements have no premises about cut
functions. What they assume of the hooks stands in each of them.
`SummerLoopRefines`, `SummerHaltsPassThrough` and, for a bound other than 0,
`SummerBoundVerbatim` use a `Trace`, which says what the hooks of the steps that
the loop reaches returned. `SummerRollbackRefines` assumes instead what
`sum_series_steps` returned, and that `mark`, and after a halt `restore`, return.
Under these assumptions the functions return normally.

That the hooks of the elementary kernels, and the stop rule of the request
context, meet the hypotheses about a `Trace` is said by the statements of
`Kalyx.Statements.SeriesKernels`, about the extraction of another target. No
theorem joins the two extractions.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KalyxGen.SeriesSummer
open numerical.summer
open Kalyx.Spec.Context (FullState Mark)
open Kalyx.Spec.Enclosures (Outcome sumSeries sumSeriesWithRollback)

namespace Kalyx.Statements.SeriesSummer

/-- The halt of a loop that reaches its bound. -/
def iterationLimit : error.Halt := .Stop .IterationLimit .ElementarySeries

/-- The loop is `sumSeries` of the specification. Let `tail n` be the value of
the tail bound of step `n`, and let the stop rule answer as the specification,
`small (tail n) bits`, in every step that the loop reaches. If `sumSeries` stops
at step `n`, the code returns the sum of the first `n` candidate terms, without
the one of step `n`, and the tail bound of step `n`; the series is the one after
`term`, and the context the one after the stop rule. If `sumSeries` reaches the
bound, the code returns `IterationLimit` for `ElementarySeries`, with the series
and the context after exactly `maximum` steps.

The hypothesis has two parts: the first is about `term`, `tail` and the stop rule
in a step that the loop reaches, and the second about `accumulate` and `advance`
in a step that does not stop, so nothing is asked of these two at the step that
stops. The last conjunct says that what is asked of the stop rule excludes no run:
the values of a suitable `tail` make the specification answer in any way whatever.

It rejects a loop that returns the sum with the candidate term of the step at
which it stops, one that advances the series before it accumulates the term, and
one that makes a step more or less. -/
def SummerLoopRefines : Prop :=
  (forall (S B R C : Type) (contexts : SummationContext C R) (hooks : Series S B R C)
    (bits : U32) (maximum : Usize) (t : Trace S B R C) (tail : Nat -> Rat),
    (forall i : Usize, i < maximum ->
      (forall m, m < i.val -> Kalyx.Spec.Enclosures.small (tail m) bits.val = false) ->
      t.Proposes hooks bits i /\ t.Bounds hooks i /\
      t.Answers contexts bits i (Kalyx.Spec.Enclosures.small (tail i.val) bits.val) /\
      (Kalyx.Spec.Enclosures.small (tail i.val) bits.val = false ->
        t.Accumulates hooks bits i /\ t.Advances hooks bits i)) ->
    (forall n, sumSeries tail bits.val maximum.val = .ok n ->
      t.run contexts hooks bits maximum =
        ok (.Ok { sum := t.sum n, tail := t.bound n }, t.termed n, t.afterStops n)) /\
    (sumSeries tail bits.val maximum.val = .state .iterationLimit ->
      t.run contexts hooks bits maximum =
        ok (.Err iterationLimit, t.series maximum.val, t.context maximum.val))) /\
  forall (answers : Nat -> Bool) (bits : Nat),
    exists tail : Nat -> Rat, forall n, Kalyx.Spec.Enclosures.small (tail n) bits = answers n

/-- A halt of a hook or of the stop rule comes back as it is. Let the steps before
step `i` pass, and let the calls of step `i` before the one that halts return.
Then the code returns the same halt, a `Stop` as well as an `Error`, with the
context that this call returned and the series after `term`; if `term` or
`advance` halts, the series is the one that this call returned. Since the state
returned is that of the call that halted, no hook is called after it. The
specification has no hooks that fail, so the statement says this directly.

It rejects a halt of the stop rule that is taken for an answer or reported as
`IterationLimit`, and a loop that calls another hook after a halt. -/
def SummerHaltsPassThrough : Prop :=
  forall (S B R C : Type) (contexts : SummationContext C R) (hooks : Series S B R C)
    (bits : U32) (maximum : Usize) (t : Trace S B R C) (i : Usize),
    i < maximum -> (forall m : Usize, m < i -> t.Passes contexts hooks bits m) ->
    forall (h : error.Halt) (s : S) (c : C),
      (hooks.term (t.series i.val) i bits (t.context i.val) = ok (.Err h, s, c) ->
        t.run contexts hooks bits maximum = ok (.Err h, s, c)) /\
      (t.Proposes hooks bits i ->
        (hooks.tail (t.termed i.val) i (t.candidate i.val) (t.afterTerm i.val) = ok (.Err h, c) ->
          t.run contexts hooks bits maximum = ok (.Err h, t.termed i.val, c)) /\
        (t.Bounds hooks i ->
          (contexts.stops (t.afterTail i.val) (t.bound i.val) bits = ok (.Err h, c) ->
            t.run contexts hooks bits maximum = ok (.Err h, t.termed i.val, c)) /\
          (t.Answers contexts bits i false ->
            (hooks.accumulate (t.termed i.val) i (t.sum i.val) (t.candidate i.val) bits
                (t.afterStops i.val) = ok (.Err h, c) ->
              t.run contexts hooks bits maximum = ok (.Err h, t.termed i.val, c)) /\
            (t.Accumulates hooks bits i ->
              hooks.advance (t.termed i.val) i (t.candidate i.val) bits
                  (t.afterAccumulate i.val) = ok (.Err h, s, c) ->
              t.run contexts hooks bits maximum = ok (.Err h, s, c)))))

/-- `sum_series` takes the mark of the context before the first step. If the steps
return a partial sum, it returns it with their context, and never calls
`restore`. If they halt, for whatever reason, reaching the bound included, it
restores their context to that mark, and returns the same halt and series.
Nothing is assumed of `mark` and `restore` but that they return.

The last part says the same through `sumSeriesWithRollback`. If `state` and
`markOf` read the contexts and marks of the code as those of the specification,
in agreement with its `mark` and `restore`, then `sum_series` is the rollback of
the specification around the steps. The outcome of a halt is any that is not a
value.

It rejects a halt after which the context is not restored, a restore after a
partial sum, and a mark that is taken after a step. -/
def SummerRollbackRefines : Prop :=
  forall (S B R C : Type) (contexts : SummationContext C R) (hooks : Series S B R C)
    (series : S) (initial : B) (bits : U32) (maximum : Usize) (c c1 : C) (s : S)
    (m : context.Mark),
    contexts.mark c = ok m ->
    (forall p, sum_series_steps contexts hooks series initial bits maximum c = ok (.Ok p, s, c1) ->
      sum_series contexts hooks series initial bits maximum c = ok (.Ok p, s, c1)) /\
    (forall h c2, sum_series_steps contexts hooks series initial bits maximum c =
        ok (.Err h, s, c1) -> contexts.restore c1 m = ok c2 ->
      sum_series contexts hooks series initial bits maximum c = ok (.Err h, s, c2)) /\
    (forall (state : C -> FullState) (markOf : context.Mark -> Mark)
      (outcome : core.result.Result (PartialSum B R) error.Halt -> Outcome (PartialSum B R))
      (r r1 : core.result.Result (PartialSum B R) error.Halt) (s1 : S) (c2 : C),
      (forall x k, contexts.mark x = ok k -> markOf k = FullState.mark (state x)) ->
      (forall x k y, contexts.restore x k = ok y ->
        state y = FullState.restore (state x) (markOf k)) ->
      (forall p, outcome (.Ok p) = .ok p) -> (forall h p, Ne (outcome (.Err h)) (.ok p)) ->
      sum_series_steps contexts hooks series initial bits maximum c = ok (r, s, c1) ->
      sum_series contexts hooks series initial bits maximum c = ok (r1, s1, c2) ->
      sumSeriesWithRollback (state c) (fun _ => (outcome r, state c1)) = (outcome r1, state c2))

/-- The loop takes the bound of its caller as it is. With the bound 0 it calls no
hook, whatever the hooks do, and returns `IterationLimit` with the series and the
context it was given. For any other bound, if the hooks return in the first
`maximum` steps and none of these stops, the loop makes exactly these steps and
then returns `IterationLimit`. The condition is part of the conclusion, and
nothing is assumed of the hooks beyond it, in particular nothing about the values
of the tail bounds.

This is about `sum_series_steps`. `sum_series` restores its context to the mark
also with the bound 0. It rejects a loop that calls a hook at the bound 0, one
that makes a step more, and one that cuts a large bound off at some constant. -/
def SummerBoundVerbatim : Prop :=
  forall (S B R C : Type) (contexts : SummationContext C R) (hooks : Series S B R C)
    (bits : U32) (maximum : Usize),
    (maximum.val = 0 -> forall (series : S) (initial : B) (c : C),
      sum_series_steps contexts hooks series initial bits maximum c =
        ok (.Err iterationLimit, series, c)) /\
    (forall t : Trace S B R C,
      (forall i : Usize, i < maximum -> t.Passes contexts hooks bits i) ->
      t.run contexts hooks bits maximum =
        ok (.Err iterationLimit, t.series maximum.val, t.context maximum.val))

end Kalyx.Statements.SeriesSummer

end
