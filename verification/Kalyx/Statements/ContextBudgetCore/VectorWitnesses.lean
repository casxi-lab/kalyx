module

public import Kalyx.Statements.ContextBudgetCore.Representation

/-!
# Accounting core of the request context: the frozen vectors

44 inputs of the extracted functions with their written-out results. Most are in the tables
below, and the others stand in `ContextVectorWitnesses`, which says that the extracted
functions give these results. `Kalyx.SpecTests.ContextBudgetCore.Vectors` runs all of them
through the specification.

A context holds the handles of its clock and of its probe, which are declared types
without content, so no context can be written out and no call that takes one can be run.
A vector therefore speaks of every context in the state that it names. Where the call
reads the clock or the probe, the vector supposes what the handles return in that call,
so it is a conditional: Lean proves neither that such a context exists nor that such
readings do. A vector that lists no reading says that the clock was not read.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KalyxGen.ContextBudgetCore
open Kalyx.Spec.Context

namespace Kalyx.Statements.ContextBudgetCore

namespace Vectors

/-! ## States -/

def small : Limits :=
  { maxWork := 10, maxInputBytes := 16, maxOutputBytes := 6, maxDepth := 4, maxNodes := 5
    maxStorageBytes := 20, maxIntegerBits := 8, maxExponent := 8, maxFrames := 2 }
def large : Limits := { small with maxWork := 10000 }
def wide : Limits :=
  { small with maxDepth := 257, maxFrames := 257, maxIntegerBits := 1099511627776
               maxExponent := 1099511627776 }

/-- Without a deadline, nothing used. -/
def idle (limits : Limits) : CoreState := CoreState.initial limits false
/-- With a deadline, just after a small charge has read the clock. -/
def timed (limits : Limits) : CoreState := { CoreState.initial limits true with credit := 63 }
/-- After an exhausted charge has found the deadline passed. -/
def passed : CoreState := { timed small with credit := 62, expired := true }
/-- After 5 bytes of output. -/
def written : CoreState := { timed small with work := 5, output := 5, credit := 62 }
/-- With a reservation of 3 nodes and 12 bytes. -/
def held : CoreState := { idle small with temporaries := { nodes := 3, bytes := 12 } }

def overWork (amount : LimitAmount) : Option Failure := some (fieldExceeded .work 10 amount)
def overOutput (amount : LimitAmount) : Option Failure := some (fieldExceeded .outputBytes 6 amount)

/-! ## The tables -/

/-- A charge: the state before it, its amount, the observations of the specification, the
clock readings that it makes in their order (whether each has reached the deadline), its
failure if any, and the state after it. -/
structure ChargeCase where
  before : CoreState
  amount : U64
  observed : Observations
  reads : List Bool
  failure : Option Failure
  after : CoreState

def calm : Observations := { cancelled := false, firstReading := false, secondReading := false }
def lateSecond : Observations := { calm with secondReading := true }

/-- Vectors 5 to 11 and 13 to 15. -/
def charges : List ChargeCase :=
  [ChargeCase.mk (idle small) 4#u64 calm [] none { idle small with work := 4 },
    ChargeCase.mk { idle small with work := 4 } 6#u64 calm [] none { idle small with work := 10 },
    ChargeCase.mk { idle small with work := 8 } 3#u64 calm [] (overWork (.required 11))
      { idle small with work := 8 },
    ChargeCase.mk { idle small with work := 8 } 18446744073709551615#u64 calm []
      (overWork (.bound 18446744073709551615)) { idle small with work := 8 },
    ChargeCase.mk (timed small) 100#u64
      { cancelled := true, firstReading := true, secondReading := true } []
      (some .cancelled) (timed small),
    ChargeCase.mk (timed small) 11#u64 lateSecond [true] (some .deadlineExceeded) passed,
    ChargeCase.mk passed 1#u64 calm [] (some .deadlineExceeded) passed,
    ChargeCase.mk { timed small with credit := 0 } 1#u64 calm [false] none
      { timed small with work := 1 },
    ChargeCase.mk { timed large with credit := 0 } 1#u64 calm [false] none
      { timed large with work := 1 },
    ChargeCase.mk { timed large with work := 1 } 64#u64 calm [false] none
      { timed large with work := 65, credit := 0 }]

/-- Vectors 18 to 22. The amount of the last is large, so its charge reads the clock once
before it checks the output. -/
def outputs : List ChargeCase :=
  [ChargeCase.mk (timed small) 7#u64 lateSecond [] (overOutput (.required 7))
      { timed small with credit := 62 },
    ChargeCase.mk (timed small) 5#u64 calm [] none written,
    ChargeCase.mk written 2#u64 calm [] (overOutput (.required 7)) { written with credit := 61 },
    ChargeCase.mk { timed small with work := 8, credit := 62 } 4#u64 lateSecond [true]
      (some .deadlineExceeded) { timed small with work := 8, credit := 61, expired := true },
    ChargeCase.mk written 18446744073709551615#u64 lateSecond [false]
      (overOutput (.bound 18446744073709551615)) { written with credit := 0 }]

/-- Vectors 23 to 26, 34 and 35: a field, a value and the failure. -/
def checks : List (Prod error.LimitField (Prod U64 (Option Failure))) :=
  [(.Depth, 257#u64, none),
    (.Depth, 258#u64, some (fieldExceeded .depth 257 (.required 258))),
    (.IntegerBits, 1099511627776#u64, none),
    (.IntegerBits, 1099511627777#u64,
      some (fieldExceeded .integerBits 1099511627776 (.required 1099511627777))),
    (.Nodes, 6#u64, some (retainedExceeded false 5 (.required 6) .value)),
    (.StorageBytes, 21#u64, some (retainedExceeded true 20 (.required 21) .value))]

/-- Vectors 27 to 29 and 33: a field, a width, a value and the failure. -/
def widths : List (Prod error.LimitField (Prod U64 (Prod (Option U64) (Option Failure)))) :=
  [(.Exponent, 100#u64, some 100#u64, none),
    (.Exponent, 100#u64, some 101#u64, some (fieldExceeded .exponent 100 (.required 101))),
    (.Nodes, 1#u64, some 5#u64, none),
    (.Exponent, 100#u64, none,
      some (fieldExceeded .exponent 100 (.bound 18446744073709551615)))]

/-- Vectors 30 to 32: a field and the failure of an amount that no `u64` holds. -/
def bounds : List (Prod error.LimitField Failure) :=
  [(.Nodes, retainedExceeded false 5 (.bound 18446744073709551615) .value),
    (.StorageBytes, retainedExceeded true 20 (.bound 18446744073709551615) .value),
    (.Work, fieldExceeded .work 10 (.bound 18446744073709551615))]

/-- Vectors 38 to 41: the state before a reservation, its cost, its token or its failure,
and the state after it. -/
def reservations : List (Prod CoreState
    (Prod context.storage.Storage (Prod (Except Failure Reserved) CoreState))) :=
  [(idle small, { nodes := 0#u64, bytes := 0#u64 }, .ok { cost := { nodes := 0, bytes := 0 } },
      idle small),
    (idle small, { nodes := 3#u64, bytes := 12#u64 }, .ok { cost := { nodes := 3, bytes := 12 } },
      held),
    (held, { nodes := 3#u64, bytes := 1#u64 },
      .error (retainedExceeded false 5 (.required 6) .temporary), held),
    (held, { nodes := 1#u64, bytes := 9#u64 },
      .error (retainedExceeded true 20 (.required 21) .temporary), held)]

/-! ## Reading a table -/

/-- `c` is in the state `s`, with the deadline `deadline` if `s` has one. -/
def At (deadline : U64) (s : CoreState) (c : Ctx) : Prop :=
  coreOf c = s /\ c.deadline = if s.hasDeadline then some deadline else none

/-- The frame table and the count of frames entered are the same. -/
def KeepsFrames (c next : Ctx) : Prop :=
  next.frames = c.frames /\ next.entered = c.entered

/-- `before` returns one reading after another, `after` is the handle after them, and each
reading has reached `deadline` or not as `reads` lists it. A reading equal to the deadline
has reached it. -/
def ClockReads (deadline : U64) : ClockHandle -> List Bool -> ClockHandle -> Prop
  | before, [], after => after = before
  | before, reached :: rest, after =>
    exists time next, readClock before = ok (time, next) /\
      reached = decide (deadline.val <= time.val) /\ ClockReads deadline next rest after

/-- From every context in the state before the vector, with every deadline, and for handles
that return the readings of the vector, `call` returns its result and leaves the state after
it, the frame table as it was, and exactly the handles after one poll of the probe and
those readings. -/
def ChargeCase.Holds (v : ChargeCase)
    (call : Ctx -> U64 -> Result (Prod (core.result.Result Unit Err) Ctx)) : Prop :=
  forall deadline c clock probe, At deadline v.before c ->
    pollProbe c.observer.probe = ok (v.observed.cancelled, probe) ->
    ClockReads deadline c.observer.clock v.reads clock ->
    exists r next, call c v.amount = ok (r, next) /\ Ends none r v.failure /\
      At deadline v.after next /\ KeepsFrames c next /\
      next.observer = { clock := clock, probe := probe }

/-- The context after `count` polls of a charge of one unit, if none observes an expiry. -/
noncomputable def polled : Nat -> Ctx -> Result Ctx
  | 0, c => ok c
  | count + 1, c => do
    let (seen, next) <- context.Context.poll_deadline c 1#u64
    if seen then fail .panic else polled count next

end Vectors

open Vectors

/-- The extracted functions return normally with the written-out results of the 44 vectors.
A vector without a failure takes no premise, and one with a failure takes `Reportable`,
since a failure builds its message. Where a vector reads the clock or the probe, the
answers of those readings are its hypotheses, so it says nothing of a context whose
handles answer otherwise. A vector that charges fixes the whole state after the call, the
frame table and the number of readings.

The results are written in the types of the specification, some of them with its
`CoreState.initial`, `fieldExceeded` and `retainedExceeded`, and not computed by its
operations, so the statement also fixes which constructor each one of the code stands for,
on these inputs.
It rejects a cancellation that is reported after the deadline, and a reading equal to the
deadline that does not count as reached. It says nothing of the name in the limit of a
parameter but that `text` returned it. -/
def ContextVectorWitnesses : Prop :=
  -- 1 to 4
  (forall v, List.Mem v [(0#u64, 4032), (64#u64, 4032), (4032#u64, 4032), (50000#u64, 50000)] ->
    ReturnsAs (fun n : U64 => n.val) (context.overrun_bound v.1) v.2) /\
  -- 5 to 11 and 13 to 15; 18 to 22
  (forall v, List.Mem v charges -> ReportableOnFailure v.failure ->
    v.Holds context.Context.charge) /\
  (forall v, List.Mem v outputs -> ReportableOnFailure v.failure ->
    v.Holds context.Context.charge_output) /\
  -- 12
  (forall (c : Ctx) (due : U64), coreOf c = passed ->
    exists next, context.Context.with_deadline c due = ok next /\
      At due { timed small with credit := 0 } next /\ KeepsFrames c next /\
      next.observer = c.observer) /\
  -- 16 and 17
  (forall deadline c, At deadline (timed large) c ->
    exists next, polled 63 c = ok next /\ At deadline { timed large with credit := 0 } next /\
      KeepsFrames c next /\ next.observer = c.observer) /\
  (forall deadline c clock, At deadline { timed large with credit := 0 } c ->
    ClockReads deadline c.observer.clock [false] clock ->
    exists next, polled 1 c = ok next /\ At deadline (timed large) next /\
      KeepsFrames c next /\ next.observer = { c.observer with clock := clock }) /\
  -- 23 to 26, 34 and 35; 27 to 29 and 33; 30 to 32
  (forall c, coreOf c = idle wide ->
    (forall v, List.Mem v checks -> ReportableOnFailure v.2.2 ->
      exists r, context.Context.check c v.1 v.2.1 = ok r /\ Ends none r v.2.2) /\
    (forall v, List.Mem v widths -> ReportableOnFailure v.2.2.2 ->
      exists r, context.Context.check_width_at c v.1 v.2.1 v.2.2.1 none = ok r /\
        Ends none r v.2.2.2) /\
    (forall v, List.Mem v bounds -> Reportable ->
      exists r, context.Context.check_bound_at c v.1 none none = ok r /\
        Ends none r (some v.2))) /\
  -- 36 and 37
  (Reportable -> forall c : Ctx,
    exists label r, error.text (toStr "rows") = ok label /\
      context.Context.check_parameter c (toStr "rows") 4#u64 5#u64 = ok r /\
      Ends none r (some (.resourceLimit (.parameter label) none 4 (.required 5)))) /\
  (Reportable -> forall c, coreOf c = idle small ->
    exists r, context.Context.check_storage c { nodes := 6#u64, bytes := 25#u64 } .Value = ok r /\
      Ends none r (some (retainedExceeded false 5 (.required 6) .value))) /\
  -- 38 to 41
  (forall v, List.Mem v reservations -> ReportableOnFailure (refusal v.2.2.1) ->
    forall c, coreOf c = v.1 ->
      exists r next, context.Context.reserve c v.2.1 = ok (r, next) /\
        Answers none reservedOf r v.2.2.1 /\ coreOf next = v.2.2.2 /\ OnlyReserved c next) /\
  -- 39, the retained total, and 42
  (forall c, coreOf c = held ->
    ReturnsAs storageOf (context.Context.retained c) { nodes := 3, bytes := 12 } /\
    exists next,
      context.Context.release c { cost := { nodes := 3#u64, bytes := 12#u64 } } = ok next /\
      coreOf next = idle small /\ OnlyReserved c next) /\
  -- 43
  ReturnsAs storageOf
    (context.lower { nodes := 4#u64, bytes := 12#u64 } { nodes := 1#u64, bytes := 20#u64 })
    { nodes := 1, bytes := 12 } /\
  -- 44
  (forall c clock, coreOf c = idle small ->
    readClock c.observer.clock = ok (18446744073709551614#u64, clock) ->
    exists next, context.Context.with_timeout c 5#u64 = ok next /\
      At 18446744073709551615#u64 { timed small with credit := 0 } next /\ KeepsFrames c next /\
      next.observer = { c.observer with clock := clock })

end Kalyx.Statements.ContextBudgetCore

end
