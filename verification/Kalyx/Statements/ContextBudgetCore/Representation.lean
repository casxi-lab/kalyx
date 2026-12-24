module

public import KalyxGen.ContextBudgetCore.Funs
public import Kalyx.Spec.Context.Core

/-!
# Accounting core of the request context: representation

How the values of the accounting core (`src/context.rs`, the files below
`src/context/` and the request failures of `src/error.rs`), as Aeneas translates them
into `KalyxGen.ContextBudgetCore`, stand for values of `Kalyx.Spec.Context`. A type
written with the module name of the source, such as `context.Context`, is the extracted
Rust type, and the plain name is the type of the specification.

- `coreOf` gives the state of the specification for a context of the code, and
  `failureOf` the request failure that an error reports. Constructors go to the
  constructors of the same names, fields to the fields of the same names, and a machine
  integer to its value.
- `coreOf` leaves out four parts of a context on purpose, since the specification has no
  place for them: the value of the deadline, of which it keeps only whether there is one,
  the frame table, the number of the frames entered, and the observer. The statements
  speak of these four themselves, with `OnlyCharged`, `OnlyReserved` and `Observes`.
- `Reports`, `Ends` and `Answers` say which failure an error or a result holds, and
  `ReturnsAs` that a call returns normally with a given value.
- `ReadingsReturn` and `TextReturns` are the two premises about the four functions that
  the extraction leaves without a definition.
- `ClockRead` and `Observes` say which readings of the clock and of the probe a step
  makes.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KalyxGen.ContextBudgetCore
open Kalyx.Spec.Context

namespace Kalyx.Statements.ContextBudgetCore

/-! ## Values -/

abbrev Ctx := context.Context
abbrev Err := error.Error
abbrev Observer := context.observer.Observer
abbrev ClockHandle := context.handle.ClockHandle
abbrev ProbeHandle := context.handle.ProbeHandle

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

/-- Which of the two retained totals a check measures. -/
def measuresBytes : context.Retained -> Bool
  | .Nodes => false
  | .StorageBytes => true

/-- A storage cost, component by component. -/
def storageOf (cost : context.storage.Storage) : Storage :=
  { nodes := cost.nodes.val, bytes := cost.bytes.val }

/-- A reservation, by the cost that it holds. -/
def reservedOf (token : context.Reserved) : Reserved :=
  { cost := storageOf token.cost }

/-- The result of the check of one retained total. -/
def fitOf : context.Fit -> Fit
  | .Within total => .within total.val
  | .Over amount => .over (limitAmountOf amount)

/-- The nine limits, field by field. -/
def limitsOf (limits : context.limits.Limits) : Limits :=
  { maxWork := limits.max_work.val
    maxInputBytes := limits.max_input_bytes.val
    maxOutputBytes := limits.max_output_bytes.val
    maxDepth := limits.max_depth.val
    maxNodes := limits.max_nodes.val
    maxStorageBytes := limits.max_storage_bytes.val
    maxIntegerBits := limits.max_integer_bits.val
    maxExponent := limits.max_exponent.val
    maxFrames := limits.max_frames.val }

/-- The state of the specification for a context of the code. It keeps whether a
deadline is set and not which one, and leaves out the frame table, the number of the
frames entered and the observer. -/
def coreOf (c : Ctx) : CoreState :=
  { limits := limitsOf c.limits
    work := c.work.val
    output := c.output.val
    hasDeadline := c.deadline.isSome
    expired := c.expired
    credit := c.credit.val
    framesTotal := storageOf c.frames_total
    temporaries := storageOf c.temporaries }

/-- The failure of an exceeded limit. -/
def exceededOf (exceeded : error.LimitExceeded) : Failure :=
  .resourceLimit (limitIdOf exceeded.id) (exceeded.scope.map limitScopeOf)
    exceeded.allowed.val (limitAmountOf exceeded.amount)

/-- The request failure that an error reports, and `none` for a fault. -/
def failureOf (e : Err) : Option Failure :=
  match e.cause with
  | .ResourceLimit exceeded => some (exceededOf exceeded)
  | .Cancelled => some .cancelled
  | .DeadlineExceeded => some .deadlineExceeded
  | .Fault _ => none

/-! ## Results -/

/-- `e` reports the failure `f` with the span `span` and has no cause frames. Its
message is not said. -/
def Reports (span : Option error.Span) (e : Err) (f : Failure) : Prop :=
  failureOf e = some f /\ e.span = span /\ e.frames.val = []

/-- A result without a value ends in `outcome`: it is a success exactly for `none`, and
otherwise an error that reports the failure with the span `span`. -/
def Ends (span : Option error.Span) :
    core.result.Result Unit Err -> Option Failure -> Prop
  | .Ok _, none => True
  | .Err e, some f => Reports span e f
  | _, _ => False

/-- A result is `expected`: the value under `of` on success, and on failure an error that
reports the failure with the span `span`. -/
def Answers {A B : Type} (span : Option error.Span) (of : A -> B) :
    core.result.Result A Err -> Except Failure B -> Prop
  | .Ok a, .ok b => of a = b
  | .Err e, .error f => Reports span e f
  | _, _ => False

/-- `call` returns normally, neither panicking nor running forever, and its value stands
under `of` for `expected`. -/
def ReturnsAs {A B : Type} (of : A -> B) (call : Result A) (expected : B) : Prop :=
  exists a, call = ok a /\ of a = expected

/-- `call` returns normally, whatever its value. -/
def Returns {A : Type} (call : Result A) : Prop :=
  exists a, call = ok a

/-! ## Premises -/

/-- Every reading of a clock and every poll of a probe returns normally, with an answer
and the handle for the next reading. It says neither what the answer is, nor that the
readings of a clock never decrease, nor that a probe that has answered `true` keeps
answering `true`.

`Clock` and `Probe` are the types of the handles. The statements take the premise for
the declared types and functions of the code. A handle there holds any implementation
of the traits `Clock` and `CancelProbe`, those that a caller writes included, so for
them as well the premise assumes that each call returns. kalyx cannot check that of the
implementation of a caller, so there the premise is a condition on the caller. -/
def ReadingsReturn {Clock Probe : Type} (now : Clock -> Result (Prod U64 Clock))
    (cancelled : Probe -> Result (Prod Bool Probe)) : Prop :=
  (forall clock, exists time next, now clock = ok (time, next)) /\
  (forall probe, exists answer next, cancelled probe = ok (answer, next))

/-- Copying a text into a string, and making the message of an exceeded limit, return
normally. It does not say which string comes back. -/
def TextReturns (text : Str -> Result String) (message : error.LimitId -> Result String) :
    Prop :=
  (forall source, exists copy, text source = ok copy) /\
  (forall limit, exists words, message limit = ok words)

/-- One reading of the clock, a function that the extraction leaves without a
definition. -/
noncomputable abbrev readClock := context.handle.ClockHandle.now

/-- One poll of the cancellation probe, likewise. -/
noncomputable abbrev pollProbe := context.handle.ProbeHandle.cancelled

/-- The first premise, of the code. -/
abbrev Observable : Prop := ReadingsReturn readClock pollProbe

/-- The second premise, of the code. -/
abbrev Reportable : Prop := TextReturns error.text error.limit_message

/-- The second premise for a call that has the outcome `outcome`. Only an error builds a
text, so a call that succeeds needs nothing. -/
def ReportableOnFailure (outcome : Option Failure) : Prop :=
  Ne outcome none -> Reportable

/-- The failure of an answer, and `none` for a value. -/
def refusal {B : Type} : Except Failure B -> Option Failure
  | .ok _ => none
  | .error f => some f

/-! ## Readings -/

/-- If `made` holds, the clock is read once: the reading returns a time and leaves the
clock `after`, and `reached` says whether the time is at least the deadline, so a time
equal to the deadline reaches it. Otherwise the clock is not read: `after` is `clock`,
and `reached` is recorded as `false`. -/
def ClockRead (made : Bool) (deadline : Option U64) (clock : ClockHandle) (reached : Bool)
    (after : ClockHandle) : Prop :=
  if made then
    (exists time due, readClock clock = ok (time, after) /\ deadline = some due /\
      reached = decide (due.val <= time.val))
  else
    (reached = false /\ after = clock)

/-- The step from `c` to `c'` polls the probe of `c` once and reads its clock as
`schedule` says, first and second reading, the second one on the clock that the first
one left; `o` holds the answers; and `c'` holds the probe and the clock after the last
of these. So the step makes no other reading.

That the probe is polled before the clock is read does not show here: the two are
separate values, and a step that read the clock first, whatever the probe answers, would
give a clock that has been read although the probe answered `true`. -/
def Observes (c : Ctx) (schedule : Prod Bool Bool) (o : Observations) (c' : Ctx) : Prop :=
  pollProbe c.observer.probe = ok (o.cancelled, c'.observer.probe) /\
  (exists between,
    ClockRead schedule.1 c.deadline c.observer.clock o.firstReading between /\
    ClockRead schedule.2 c.deadline between o.secondReading c'.observer.clock)

/-- `c'` differs from `c` at most in the work, the output, the polling state and the
observer: the limits, the deadline, the frame table, the number of the frames entered
and the retained totals are the same. -/
def OnlyCharged (c c' : Ctx) : Prop :=
  c' = { c with
    work := c'.work, output := c'.output, credit := c'.credit, expired := c'.expired,
    observer := c'.observer }

/-- `c'` differs from `c` at most in the reserved temporaries. -/
def OnlyReserved (c c' : Ctx) : Prop :=
  c' = { c with temporaries := c'.temporaries }

/-! ## The representation -/

/-- Two contexts stand for the same state exactly when they agree in every field that
the state holds, and two errors report the same failure exactly when they have the same
cause or are both faults. Two reservations stand for the same one only if they are the
same, and each field and each scope of the specification is one of the code.

The state leaves out four parts of a context on purpose: the value of the deadline,
`frames`, `entered` and `observer`. The statements speak of these themselves.

It rejects a state that leaves out the polling credit, an observed expiry or the
reserved temporaries: under it the other statements would hold for code that forgets
them. It allows a representation that exchanges two constructors, such as two fields of
the limits; the specification tests compare those by name. -/
def ContextAbstractionFaithful : Prop :=
  (forall c d : Ctx, coreOf c = coreOf d <->
    c.limits = d.limits /\ c.work = d.work /\ c.output = d.output /\
    c.deadline.isSome = d.deadline.isSome /\ c.expired = d.expired /\ c.credit = d.credit /\
    c.frames_total = d.frames_total /\ c.temporaries = d.temporaries) /\
  (forall e1 e2 : Err, failureOf e1 = failureOf e2 <->
    e1.cause = e2.cause \/ (exists k1 k2, e1.cause = .Fault k1 /\ e2.cause = .Fault k2)) /\
  (forall r1 r2 : context.Reserved, reservedOf r1 = reservedOf r2 <-> r1 = r2) /\
  (forall field : LimitField, exists code, limitFieldOf code = field) /\
  (forall scope : LimitScope, exists code, limitScopeOf code = scope)

/-! ## The premises -/

/-- The premises can hold together, and each of them excludes something.

1. There are types of clocks and probes with functions that meet both premises, among
   them a clock whose second reading is less than its first and a probe that answers
   `true` and then `false`. So the premises do not say that time never decreases or that
   a cancellation lasts.
2. There are such functions on the generated types of the handles as well.
3. A clock, a probe or a text function that panics does not meet them.

It does not say that the declared functions of the code meet the premises: they have no
bodies, so Lean cannot prove it, and it stays an assumption of every clause that takes
them. Nor can Lean prove that the generated types of the handles have an element, so
that there is a context at all.

It rejects premises that contradict each other, under which every clause that takes them
would hold for want of a case. -/
def PremisesSatisfiable : Prop :=
  (exists (Clock Probe : Type) (now : Clock -> Result (Prod U64 Clock))
      (cancelled : Probe -> Result (Prod Bool Probe)) (text : Str -> Result String)
      (message : error.LimitId -> Result String)
      (clock1 clock2 clock3 : Clock) (probe1 probe2 probe3 : Probe),
    ReadingsReturn now cancelled /\ TextReturns text message /\
    now clock1 = ok (2#u64, clock2) /\ now clock2 = ok (1#u64, clock3) /\
    cancelled probe1 = ok (true, probe2) /\ cancelled probe2 = ok (false, probe3)) /\
  (exists (now : ClockHandle -> Result (Prod U64 ClockHandle))
      (cancelled : ProbeHandle -> Result (Prod Bool ProbeHandle)) (text : Str -> Result String)
      (message : error.LimitId -> Result String),
    ReadingsReturn now cancelled /\ TextReturns text message) /\
  (forall (Clock Probe : Type) (_ : Clock) (cancelled : Probe -> Result (Prod Bool Probe)),
    Not (ReadingsReturn (fun _ : Clock => fail .panic) cancelled)) /\
  (forall (Clock Probe : Type) (_ : Probe) (now : Clock -> Result (Prod U64 Clock)),
    Not (ReadingsReturn now (fun _ : Probe => fail .panic))) /\
  (forall message : error.LimitId -> Result String,
    Not (TextReturns (fun _ => fail .panic) message)) /\
  (forall text : Str -> Result String, Not (TextReturns text (fun _ => fail .panic)))

end Kalyx.Statements.ContextBudgetCore

end
