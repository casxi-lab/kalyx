module

public import Kalyx.Statements.SeriesSummer.Code
public import Kalyx.Spec.Enclosures.Series

/-!
# Vectors of the extracted summation loop

A series and a context over the rational numbers whose hooks record their calls,
and what `sum_series` returns on them. The candidate term of step `i` is `i + 1`,
and the tail bounds and at most one halt come from a script.
`Kalyx.SpecTests.SeriesSummer.VectorTests` evaluates the same vectors.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KalyxGen.SeriesSummer
open numerical.summer

namespace Kalyx.Statements.SeriesSummer

/-- A call of a hook, with the numbers it was given except `bits`, which only the
stop rule records, or of `restore`, with the frames of the mark. -/
inductive Call where
  | term (index : Nat)
  | tail (index : Nat) (term : Rat)
  | stops (tail : Rat) (bits : Nat)
  | accumulate (index : Nat) (sum term : Rat)
  | advance (index : Nat) (term : Rat)
  | restore (frames : Nat)
  deriving DecidableEq, Repr

/-- The hooks of a series. -/
inductive Hook where
  | term
  | tail
  | accumulate
  | advance
  deriving DecidableEq, Repr

/-- The series: the tail bounds by step, the hook and the step that halt, if any,
and how many times the series was advanced. -/
structure Script where
  tails : List Rat
  halts : Option (Prod Hook (Prod Nat error.Halt)) := none
  advanced : Nat := 0

/-- The context: the calls so far, the number of open frames, which is 5 at the
start and 9 after any hook, and the halt of the stop rule, if any. -/
structure Log where
  calls : List Call := []
  frames : Usize := 5#usize
  halt : Option error.Halt := none

/-- The context after `call`. -/
def Log.after (c : Log) (call : Call) : Log :=
  { c with calls := c.calls ++ [call], frames := 9#usize }

/-- What `hook` returns at step `index`: its scripted halt, or `a`. -/
def Script.answer {A : Type} (s : Script) (hook : Hook) (index : Nat) (a : A) :
    core.result.Result A error.Halt :=
  match s.halts with
  | some (failing, step, h) => if failing = hook /\ step = index then .Err h else .Ok a
  | none => .Ok a

/-- The hooks of the series. A step for which the script has no tail bound fails. -/
def scripted : Series Script Rat Rat Log where
  term s i _ c := ok (s.answer .term i.val (i.val + 1), s, c.after (.term i.val))
  tail s i t c := match s.tails[i.val]? with
    | some bound => ok (s.answer .tail i.val bound, c.after (.tail i.val t))
    | none => fail .panic
  accumulate s i sum t _ c :=
    ok (s.answer .accumulate i.val (sum + t), c.after (.accumulate i.val sum t))
  advance s i t _ c :=
    let r := s.answer .advance i.val ()
    ok (r, { s with advanced := if r matches .Ok _ then s.advanced + 1 else s.advanced },
      c.after (.advance i.val t))

/-- The context, with the stop rule of the specification. -/
def logged : SummationContext Log Rat where
  mark c := ok { frames := c.frames, generation := 0#u64,
                 temporaries := { nodes := 0#u64, bytes := 0#u64 } }
  restore c m := ok { c.after (.restore m.frames.val) with frames := m.frames }
  stops c tail bits :=
    ok (match c.halt with
      | some h => .Err h
      | none => .Ok (Kalyx.Spec.Enclosures.small tail bits.val), c.after (.stops tail bits.val))

/-- `sum_series` on a script, from the partial sum 10. -/
def summed (s : Script) (bits : U32) (maximum : Usize) (c : Log := {}) :
    Result (Prod (core.result.Result (PartialSum Rat Rat) error.Halt) (Prod Script Log)) :=
  sum_series logged scripted s 10 bits maximum c

/-- The calls of a step up to the stop rule. -/
def asked (index : Nat) (tail : Rat) (bits : Nat := 0) : List Call :=
  [.term index, .tail index (index + 1), .stops tail bits]

/-- The calls of a step that passes, with the partial sum `sum` before it. -/
def passed (index : Nat) (sum tail : Rat) : List Call :=
  asked index tail ++ [.accumulate index sum (index + 1), .advance index (index + 1)]

/-- The vectors V01 to V14 of `sum_series`. Each gives the whole result: the
partial sum or the halt, the series, and the context with every call except that
of `mark`, in order.

- V01, V02, V05 and V07 reach the bound, after exactly 0, 1, 2 and 1 steps. V03,
  V04, V06, V08 and V14 stop at step 0, 1, 2, 0 and 0, with the sums 10, 11, 13,
  10 and 10: the candidate term of the step that stops is not added. In V03 and
  V08 the tail bound equals the threshold, and in V07 it is greater by `2 ^ -20`.
- In V09 to V13 one hook halts, in this order: `term`, `tail`, the stop rule,
  `accumulate`, `advance`. The same halt comes back, for every halt or error, and
  the calls end with it.
- `restore` is called once, last and with the frames of the start, if and only if
  the result is a halt.

It rejects a halt that is swallowed, a hook that is called after a halt, and hooks
called in another order. -/
def SummerVectorWitnesses : Prop :=
  -- V01, V02, V05, V07
  summed { tails := [] } 0#u32 0#usize =
    ok (.Err (.Stop .IterationLimit .ElementarySeries), { tails := [] },
      { calls := [.restore 5] }) /\
  summed { tails := [1] } 0#u32 1#usize =
    ok (.Err (.Stop .IterationLimit .ElementarySeries), { tails := [1], advanced := 1 },
      { calls := passed 0 10 1 ++ [.restore 5] }) /\
  summed { tails := [1 / 8, 1 / 8] } 0#u32 2#usize =
    ok (.Err (.Stop .IterationLimit .ElementarySeries), { tails := [1 / 8, 1 / 8], advanced := 2 },
      { calls := passed 0 10 (1 / 8) ++ passed 1 11 (1 / 8) ++ [.restore 5] }) /\
  summed { tails := [65537 / 1048576] } 0#u32 1#usize =
    ok (.Err (.Stop .IterationLimit .ElementarySeries),
      { tails := [65537 / 1048576], advanced := 1 },
      { calls := passed 0 10 (65537 / 1048576) ++ [.restore 5] }) /\
  -- V03, V04, V06, V08, V14
  summed { tails := [1 / 16] } 0#u32 1#usize =
    ok (.Ok { sum := 10, tail := 1 / 16 }, { tails := [1 / 16] },
      { calls := asked 0 (1 / 16), frames := 9#usize }) /\
  summed { tails := [1 / 8, 1 / 16] } 0#u32 2#usize =
    ok (.Ok { sum := 11, tail := 1 / 16 }, { tails := [1 / 8, 1 / 16], advanced := 1 },
      { calls := passed 0 10 (1 / 8) ++ asked 1 (1 / 16), frames := 9#usize }) /\
  summed { tails := [1 / 8, 1 / 8, 1 / 32] } 0#u32 3#usize =
    ok (.Ok { sum := 13, tail := 1 / 32 }, { tails := [1 / 8, 1 / 8, 1 / 32], advanced := 2 },
      { calls := passed 0 10 (1 / 8) ++ passed 1 11 (1 / 8) ++ asked 2 (1 / 32),
        frames := 9#usize }) /\
  summed { tails := [1 / 4096] } 8#u32 1#usize =
    ok (.Ok { sum := 10, tail := 1 / 4096 }, { tails := [1 / 4096] },
      { calls := asked 0 (1 / 4096) 8, frames := 9#usize }) /\
  summed { tails := [1 / 16, 1] } 0#u32 2#usize =
    ok (.Ok { sum := 10, tail := 1 / 16 }, { tails := [1 / 16, 1] },
      { calls := asked 0 (1 / 16), frames := 9#usize }) /\
  -- V09 to V13
  (forall h : error.Halt,
    summed { tails := [1, 1], halts := some (.term, 1, h) } 0#u32 2#usize =
      ok (.Err h, { tails := [1, 1], halts := some (.term, 1, h), advanced := 1 },
        { calls := passed 0 10 1 ++ [.term 1, .restore 5] }) /\
    summed { tails := [1, 1], halts := some (.tail, 0, h) } 0#u32 2#usize =
      ok (.Err h, { tails := [1, 1], halts := some (.tail, 0, h) },
        { calls := [.term 0, .tail 0 1, .restore 5] }) /\
    summed { tails := [1, 1] } 0#u32 2#usize { halt := some h } =
      ok (.Err h, { tails := [1, 1] },
        { calls := asked 0 1 ++ [.restore 5], halt := some h }) /\
    summed { tails := [1, 1], halts := some (.accumulate, 0, h) } 0#u32 2#usize =
      ok (.Err h, { tails := [1, 1], halts := some (.accumulate, 0, h) },
        { calls := asked 0 1 ++ [.accumulate 0 10 1, .restore 5] }) /\
    summed { tails := [1, 1], halts := some (.advance, 0, h) } 0#u32 2#usize =
      ok (.Err h, { tails := [1, 1], halts := some (.advance, 0, h) },
        { calls := passed 0 10 1 ++ [.restore 5] }))

end Kalyx.Statements.SeriesSummer

end
