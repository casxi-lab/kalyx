module

public import Kalyx.Statements.ContextBudgetCore.Representation

/-!
# Accounting core of the request context: refinement

What the extracted functions of `KalyxGen.ContextBudgetCore` compute, in the terms of
`Kalyx.Spec.Context`: the 16 statements after the two of
`Kalyx.Statements.ContextBudgetCore.Representation`. Every statement speaks of every
context, also of one that is over its limits, except `CoreInvariantHolds`.

The premises stand only in the clauses that say that a call returns. For a function of the
context that reads the clock or the probe, another clause takes no premise and says that
every call that returns has the result and the state of the specification, so it speaks of
a clock or a probe that does not always return as well; for `charge_at` that clause is in
`ChargeLawsHold`. A function that reads neither the clock nor the probe, and builds an
error only when it fails, needs the premise about the texts only for a call that fails.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KalyxGen.ContextBudgetCore
open Kalyx.Spec.Context

namespace Kalyx.Statements.ContextBudgetCore

/-! ## The observer -/

/-- Under the premise about the readings, each method of the observer makes one reading,
returns normally, and gives the answer and the observer with the handle after that
reading; the other handle is as it was. `reached` compares the time with the deadline,
and a time equal to it reaches it.

It rejects a comparison that does not count the deadline itself as reached, and a method
that reads twice. -/
def ReadingsRefine : Prop :=
  Observable ->
  (forall b : Observer, exists answer probe,
    pollProbe b.probe = ok (answer, probe) /\
    context.observer.Observer.cancelled b = ok (answer, { b with probe := probe })) /\
  (forall (b : Observer) (deadline : U64), exists time clock,
    readClock b.clock = ok (time, clock) /\
    context.observer.Observer.reached b deadline =
      ok (decide (deadline.val <= time.val), { b with clock := clock })) /\
  (forall b : Observer, exists time clock,
    readClock b.clock = ok (time, clock) /\
    context.observer.Observer.now b = ok (time, { b with clock := clock }))

/-! ## The errors -/

/-- A record of an exceeded limit holds the four given parts, and `id` reads its limit.
Under the premise about the texts, the constructors of the request failures return normally
with an error of the failure that they are named after, the given span and no cause frames.
`field_exceeded` reports the given field without a scope, and `retained_exceeded` reports
one of the two retained totals with the given scope.

It rejects another cause, field, scope, limit or amount, a dropped span and a cause
frame. The message is not said. -/
def ErrorConstructorsRefine : Prop :=
  (forall id scope allowed amount, error.LimitExceeded.new id scope allowed amount =
    ok { id := id, scope := scope, allowed := allowed, amount := amount }) /\
  (forall exceeded, error.LimitExceeded.impl.id exceeded = ok exceeded.id) /\
  (Reportable ->
    (forall span, exists e, error.Error.cancelled span = ok e /\ Reports span e .cancelled) /\
    (forall span, exists e,
      error.Error.deadline_exceeded span = ok e /\ Reports span e .deadlineExceeded) /\
    (forall exceeded span, exists e,
      error.Error.resource_limit exceeded span = ok e /\
      Reports span e (exceededOf exceeded)) /\
    (forall field allowed amount span, exists e,
      context.field_exceeded field allowed amount span = ok e /\
      Reports span e
        (fieldExceeded (limitFieldOf field) allowed.val (limitAmountOf amount))) /\
    (forall measure allowed amount scope span, exists e,
      context.retained_exceeded measure allowed amount scope span = ok e /\
      Reports span e (retainedExceeded (measuresBytes measure) allowed.val
        (limitAmountOf amount) (limitScopeOf scope))))

/-! ## Storage costs -/

/-- The arithmetic of the storage costs returns normally for all costs with the results
of the specification: both operations stop at the ends of `u64` instead of wrapping, and
`lower` takes the smaller amount of each component. Two costs are equal exactly when both
components are.

It rejects wrapping, exchanged components, and a `lower` that takes the larger. -/
def StorageArithmeticRefines : Prop :=
  (forall nodes bytes, context.storage.Storage.new nodes bytes =
    ok { nodes := nodes, bytes := bytes }) /\
  (forall a b : context.storage.Storage,
    ReturnsAs storageOf (context.storage.Storage.saturating_add a b)
      ((storageOf a).satAdd (storageOf b)) /\
    ReturnsAs storageOf (context.storage.Storage.saturating_sub a b)
      ((storageOf a).satSub (storageOf b)) /\
    ReturnsAs storageOf (context.lower a b) ((storageOf a).lower (storageOf b)) /\
    context.storage.Storage.Insts.CoreCmpPartialEqStorage.eq a b =
      ok (decide (storageOf a = storageOf b)))

/-! ## The readers -/

/-- The readers return normally, for every context, the fields that they name; `retained`
is the sum of the frame costs and the reserved temporaries, stopping at `u64::MAX`; and
`Limits::get` reads the limit of the given field.

It rejects a `retained` without the temporaries and a `get` that reads the limit of
another field. -/
def AccessorsRefine : Prop :=
  (forall token : context.Reserved, context.Reserved.impl.cost token = ok token.cost) /\
  (forall c : Ctx,
    context.Context.impl.limits c = ok c.limits /\
    context.Context.work_used c = ok c.work /\
    context.Context.output_used c = ok c.output /\
    ReturnsAs storageOf (context.Context.retained c) (coreOf c).retained) /\
  (forall (limits : context.limits.Limits) (field : error.LimitField),
    ReturnsAs (fun n : U64 => n.val) (context.limits.Limits.get limits field)
      ((limitsOf limits).get (limitFieldOf field)))

/-! ## The overrun bound -/

/-- The two public constants have the values of the specification, and `overrun_bound`
returns normally, for every amount, the bound of the specification, the larger of the
amount and 4032. That a sequence of charges keeps this bound is not said here.

It rejects a reversed comparison and another constant. -/
def OverrunBoundRefines : Prop :=
  context.POLL_WINDOW.val = pollWindow /\ context.LARGE_CHARGE.val = largeCharge /\
  (forall lastLarge : U64,
    ReturnsAs (fun n : U64 => n.val) (context.overrun_bound lastLarge)
      (overrunBound lastLarge.val))

/-! ## The deadline -/

/-- `with_deadline` sets the given deadline. `with_timeout` reads the clock once and sets
the time that it read plus the timeout, stopping at `u64::MAX`. Both forget an observed
expiry and leave no credit, so that the next charge reads the clock, and change nothing
else. `with_deadline` returns normally for every context. What is said of `with_timeout`
holds of every call that returns, and under the premise every call returns.

It rejects one that keeps the credit or the observed expiry, and a sum that wraps. -/
def DeadlineRefines : Prop :=
  (forall (c : Ctx) (due : U64), exists c',
    context.Context.with_deadline c due = ok c' /\
    coreOf c' = (coreOf c).withDeadline /\
    c' = { c with deadline := some due, credit := c'.credit, expired := c'.expired }) /\
  (forall (c : Ctx) (nanos : U64) (c' : Ctx), context.Context.with_timeout c nanos = ok c' ->
    exists time clock due,
      readClock c.observer.clock = ok (time, clock) /\
      due.val = CoreState.timeoutDeadline time.val nanos.val /\
      coreOf c' = (coreOf c).withTimeout /\
      c' = { c with
        deadline := some due, credit := c'.credit, expired := c'.expired,
        observer := { c.observer with clock := clock } }) /\
  (Observable -> forall (c : Ctx) (nanos : U64), Returns (context.Context.with_timeout c nanos))

/-! ## The polling step -/

/-- The first step of every charge, in the terms of the specification: a cancellation
ends it and changes nothing; otherwise the deadline is polled, and an expiry, observed
now or before, ends it. -/
def observeStep (s : CoreState) (amount : Nat) (o : Observations) :
    Prod (Option Failure) CoreState :=
  if o.cancelled then (some .cancelled, s)
  else
    let p := CoreState.poll s amount o.firstReading
    (if p.hasDeadline && p.expired then some .deadlineExceeded else none, p)

/-- What `poll_deadline` and `observe` do in every call that returns, for every context
and every amount.
- `poll_deadline` reads the clock exactly when `readsClock` says so, answers whether an
  expiry has been observed while a deadline is set, and leaves the state of `poll`.
- `observe` polls the probe first: a cancellation ends it with `Cancelled`, without a
  reading of the clock and with the state as it was; otherwise it does as `poll_deadline`,
  and an expiry ends it with `DeadlineExceeded`.

Under the premises both return normally; `poll_deadline` builds no text and takes only
the first.

It rejects a step that looks at the deadline before the cancellation, one that leaves a
credit after a large charge, one that does not record an expiry, and one that omits a
reading. -/
def PollRefines : Prop :=
  (forall (c : Ctx) (amount : U64) (b : Bool) (c' : Ctx),
    context.Context.poll_deadline c amount = ok (b, c') ->
    exists first,
      ClockRead (CoreState.readsClock (coreOf c) amount.val) c.deadline c.observer.clock first
        c'.observer.clock /\
      c'.observer.probe = c.observer.probe /\
      coreOf c' = CoreState.poll (coreOf c) amount.val first /\
      b = ((coreOf c').hasDeadline && (coreOf c').expired) /\
      OnlyCharged c c') /\
  (forall (c : Ctx) (amount : U64) (span : Option error.Span) r (c' : Ctx),
    context.Context.observe c amount span = ok (r, c') ->
    exists o,
      Observes c (!o.cancelled && CoreState.readsClock (coreOf c) amount.val, false) o c' /\
      Ends span r (observeStep (coreOf c) amount.val o).1 /\
      coreOf c' = (observeStep (coreOf c) amount.val o).2 /\
      OnlyCharged c c') /\
  (Observable ->
    (forall (c : Ctx) (amount : U64), Returns (context.Context.poll_deadline c amount)) /\
    (Reportable -> forall (c : Ctx) (amount : U64) (span : Option error.Span),
      Returns (context.Context.observe c amount span)))

/-! ## The work limit -/

/-- The work of `c` with `amount` more is within its limit. The limit is a `u64`, so the
sum then fits in one. -/
def workFits (c : Ctx) (amount : U64) : Bool :=
  decide (c.work.val + amount.val <= c.limits.max_work.val)

/-- What the three steps of the work limit do in every call that returns, for every
context.
- `deadline_reached` reads the clock once when a deadline is set, and not otherwise, and
  changes nothing but the clock.
- `exhausted` makes that reading and reports `DeadlineExceeded`, which it records, when
  the deadline is reached, and otherwise the exceeded work limit with the given amount.
- `admit_work` returns the sum when it is within the limit, without a reading, and
  otherwise ends as `exhausted` does, with the exact sum or, when it does not fit in a
  `u64`, with `u64::MAX` as a bound.

Under the premises all three return normally; `deadline_reached` builds no text and takes
only the first.

The reading does not depend on an expiry observed before. A charge never gets here with
a deadline and an observed expiry, since its polling step ends it.

It rejects one that refuses a sum equal to the limit, a sum that wraps, and exhausted
work that is reported without the reading. -/
def WorkAdmissionRefines : Prop :=
  (forall (c : Ctx) (b : Bool) (c' : Ctx), context.Context.deadline_reached c = ok (b, c') ->
    ClockRead c.deadline.isSome c.deadline c.observer.clock b c'.observer.clock /\
    c' = { c with observer := { c.observer with clock := c'.observer.clock } }) /\
  (forall (c : Ctx) (amount : error.LimitAmount) (span : Option error.Span) (e : Err) (c' : Ctx),
    context.Context.exhausted c amount span = ok (e, c') ->
    exists second,
      ClockRead c.deadline.isSome c.deadline c.observer.clock second c'.observer.clock /\
      Reports span e (if second then .deadlineExceeded
        else fieldExceeded .work c.limits.max_work.val (limitAmountOf amount)) /\
      c' = { c with
        expired := c.expired || second,
        observer := { c.observer with clock := c'.observer.clock } }) /\
  (forall (c : Ctx) (amount : U64) (span : Option error.Span) r (c' : Ctx),
    context.Context.admit_work c amount span = ok (r, c') ->
    exists second,
      ClockRead (c.deadline.isSome && !workFits c amount) c.deadline c.observer.clock second
        c'.observer.clock /\
      c'.observer.probe = c.observer.probe /\
      Answers span (fun n : U64 => n.val) r (CoreState.admitWork (coreOf c) amount.val second).1 /\
      coreOf c' = (CoreState.admitWork (coreOf c) amount.val second).2 /\
      OnlyCharged c c') /\
  (Observable ->
    (forall c : Ctx, Returns (context.Context.deadline_reached c)) /\
    (Reportable ->
      (forall (c : Ctx) (amount : error.LimitAmount) (span : Option error.Span),
        Returns (context.Context.exhausted c amount span)) /\
      (forall (c : Ctx) (amount : U64) (span : Option error.Span),
        Returns (context.Context.admit_work c amount span))))

/-! ## A charge -/

/-- `charge` is `charge_at` without a span. Under the premises, `charge_at` returns
normally, for every context, every amount and every span, with the outcome and the state
of `charge` of the specification for what the probe and the clock answered. It polls the
probe once and reads the clock exactly as `clockReadings` says. Its error carries the
given span, and the deadline, the frame table and the number of the frames entered stay
as they were. `ChargeLawsHold` says the same of every charge that returns, without the
premises.

It rejects a charge that counts its work although it fails, one that reports exhausted
work before an expiry, and one that reads the clock at another time or another number of
times. -/
def ChargeRefines : Prop :=
  (forall (c : Ctx) (units : U64),
    context.Context.charge c units = context.Context.charge_at c units none) /\
  (Observable -> Reportable ->
    forall (c : Ctx) (units : U64) (span : Option error.Span), exists r c' o,
      context.Context.charge_at c units span = ok (r, c') /\
      Observes c (CoreState.clockReadings (coreOf c) units.val o) o c' /\
      Ends span r (CoreState.charge (coreOf c) units.val o).1 /\
      coreOf c' = (CoreState.charge (coreOf c) units.val o).2 /\
      OnlyCharged c c')

/-! ## A charge of output -/

/-- The clock readings of `charge_output`: those of a charge of the same amount, but
without the second one when the output does not fit, since the output limit is checked
before the work. -/
def outputReadings (s : CoreState) (bytes : Nat) (o : Observations) : Prod Bool Bool :=
  ((CoreState.clockReadings s bytes o).1,
    (CoreState.clockReadings s bytes o).2 && (CoreState.admitOutput s bytes).isOk)

/-- `admit_output` returns normally the output with `bytes` more, or the exceeded output
limit; only the second takes the premise about the texts. `charge_output` has, in every
call that returns, the outcome and the state of `chargeOutput` of the specification for
what the probe and the clock answered, and reads the clock exactly as `outputReadings`
says; under the premises every call returns. No error of the two has a span.

It rejects one that checks the work before the output, one that reads the clock once more
for exceeded output, and one that records only one of the two amounts. -/
def ChargeOutputRefines : Prop :=
  (forall (c : Ctx) (bytes : U64),
    ReportableOnFailure (refusal (CoreState.admitOutput (coreOf c) bytes.val)) ->
    exists r, context.Context.admit_output c bytes = ok r /\
      Answers none (fun n : U64 => n.val) r (CoreState.admitOutput (coreOf c) bytes.val)) /\
  (forall (c : Ctx) (bytes : U64) r (c' : Ctx),
    context.Context.charge_output c bytes = ok (r, c') ->
    exists o,
      Observes c (outputReadings (coreOf c) bytes.val o) o c' /\
      Ends none r (CoreState.chargeOutput (coreOf c) bytes.val o).1 /\
      coreOf c' = (CoreState.chargeOutput (coreOf c) bytes.val o).2 /\
      OnlyCharged c c') /\
  (Observable -> Reportable -> forall (c : Ctx) (bytes : U64),
    Returns (context.Context.charge_output c bytes))

/-! ## The charge laws -/

/-- The machine word of a number, which is meant for one that fits. -/
def word (n : Nat) : U64 := UScalar.mk (BitVec.ofNat _ n)

/-- What a call returns, `none` when it does not return normally. -/
def returned {A : Type} (call : Result A) : Option A :=
  match call.match with
  | .ok a => some a
  | _ => none

/-- A charge of `amount` with the span `span`, as a step of `ChargeLaws` and
`observedSeq`. An amount that does not fit in a `u64` cannot be charged, so there is no
step for it. -/
noncomputable def chargeStep (span : Option error.Span) (c : Ctx) (amount : Nat) :
    Option (Prod (core.result.Result Unit Err) Ctx) :=
  if amount <= counterMax then returned (context.Context.charge_at c (word amount) span)
  else none

/-- What a charge keeps and the state does not hold: the deadline, the frame table and the
number of the frames entered. -/
def chargeFrame (c : Ctx) :
    Prod (Option U64) (Prod (Option (alloc.vec.Vec context.FrameEntry)) U64) :=
  (c.deadline, c.frames, c.entered)

/-- `c` with the work limit `budget`. -/
def setBudget (c : Ctx) (budget : Nat) : Ctx :=
  { c with limits := { c.limits with max_work := word budget } }

/-- The charge of the code obeys `ChargeLaws`, with every span, so the four laws about
`ChargeLaws` hold for it. The parameters are: `coreOf` for the state, `chargeFrame` for
what stays the same, `Ends span` for the result, `setBudget` for the limit, `chargeStep`
for the charge, and `readings` for the answers of the probe and the clock, which are those
that the charge gets.

- When the readings and the messages return, every amount that fits in a `u64` has a
  step, the one that `charge_at` returns.
- The rest takes no premise, since it speaks only of charges that return. It holds as
  well for a clock or a probe that does not always return.
- `readings c amount` are the answers that this charge gets, under the schedule of
  `clockReadings`.

It rejects a charge that changes the limits, the frame table, the deadline or the
retained totals, and one that refuses an amount that fits because little of the limit
would be left after it. -/
def ChargeLawsHold : Prop :=
  forall span : Option error.Span,
  (Observable -> Reportable -> forall (c : Ctx) (units : U64), exists r c',
    context.Context.charge_at c units span = ok (r, c') /\
    chargeStep span c units.val = some (r, c')) /\
  (exists readings : Ctx -> Nat -> Observations,
    (forall c amount r c', chargeStep span c amount = some (r, c') ->
      Observes c (CoreState.clockReadings (coreOf c) amount (readings c amount))
        (readings c amount) c') /\
    ChargeLaws coreOf chargeFrame (Ends span) setBudget readings
      (fun c amount r c' => chargeStep span c amount = some (r, c')))

/-! ## Storage checks -/

/-- `fit` returns normally, for every three amounts, their exact sum when it is within the
limit, and otherwise the amount that was needed. `admit`, `check_storage_at` and
`check_storage` return normally for every context with the results of the specification: the
frame costs, the reserved temporaries and the given cost are added exactly, the nodes are
checked before the bytes, a sum that does not fit in a `u64` is over every limit and is
reported with `u64::MAX` as a bound, and the error has the given scope and span. Only a cost
that does not fit takes the premise about the texts.

It rejects a sum that saturates, one that leaves out the frames or the temporaries, and
one that checks the bytes first. -/
def StorageAdmissionRefines : Prop :=
  (forall a b c allowed : U64,
    ReturnsAs fitOf (context.fit a b c allowed)
      (CoreState.fit a.val b.val c.val allowed.val)) /\
  (forall (c : Ctx) (cost : context.storage.Storage) (scope : error.LimitScope),
    context.Context.check_storage c cost scope =
      context.Context.check_storage_at c cost scope none) /\
  (forall (c : Ctx) (frames cost : context.storage.Storage) (scope : error.LimitScope)
      (span : Option error.Span),
    ReportableOnFailure (refusal (CoreState.admit (coreOf c) (storageOf frames) (storageOf cost)
      (limitScopeOf scope))) ->
    exists r, context.Context.admit c frames cost scope span = ok r /\
      Answers span storageOf r (CoreState.admit (coreOf c) (storageOf frames) (storageOf cost)
        (limitScopeOf scope))) /\
  (forall (c : Ctx) (cost : context.storage.Storage) (scope : error.LimitScope)
      (span : Option error.Span),
    ReportableOnFailure (CoreState.checkStorage (coreOf c) (storageOf cost)
      (limitScopeOf scope)) ->
    exists r, context.Context.check_storage_at c cost scope span = ok r /\
      Ends span r (CoreState.checkStorage (coreOf c) (storageOf cost) (limitScopeOf scope)))

/-! ## Checks of a field -/

/-- `check` is `check_at` without a span, and the three checks return normally, for every
context, field, amount and span, with the outcome of the specification. A value equal to
the limit passes for the seven fields that are compared directly; for the two retained
totals the sum with the frame costs and the reserved temporaries is what is compared, and
the other total is checked too. An amount that is not given, one greater than `u64::MAX`,
passes no limit; and a width lowers the limit of every field but the two retained totals.
Only a check that fails takes the premise about the texts.

It rejects one that refuses a value equal to the limit, one that takes the larger of the
limit and the width, one that lets an amount beyond `u64` pass, and one that reports
bytes as nodes. -/
def ChecksRefine : Prop :=
  (forall (c : Ctx) (field : error.LimitField) (value : U64),
    context.Context.check c field value = context.Context.check_at c field value none) /\
  (forall (c : Ctx) (field : error.LimitField) (span : Option error.Span),
    (forall value : U64,
      ReportableOnFailure (CoreState.check (coreOf c) (limitFieldOf field) value.val) ->
      exists r, context.Context.check_at c field value span = ok r /\
        Ends span r (CoreState.check (coreOf c) (limitFieldOf field) value.val)) /\
    (forall value : Option U64,
      ReportableOnFailure (CoreState.checkBound (coreOf c) (limitFieldOf field)
        (value.map fun n => n.val)) ->
      exists r, context.Context.check_bound_at c field value span = ok r /\
        Ends span r (CoreState.checkBound (coreOf c) (limitFieldOf field)
          (value.map fun n => n.val))) /\
    (forall (width : U64) (value : Option U64),
      ReportableOnFailure (CoreState.checkWidth (coreOf c) (limitFieldOf field) width.val
        (value.map fun n => n.val)) ->
      exists r, context.Context.check_width_at c field width value span = ok r /\
        Ends span r (CoreState.checkWidth (coreOf c) (limitFieldOf field) width.val
          (value.map fun n => n.val))))

/-! ## Checks of a parameter -/

/-- `check_parameter` returns normally, for every name and every two amounts, and reports
a value greater than the allowed one with both amounts and without a scope or a span. The
name in the error is the string that `text` returns for the given name; that this string
is the given name is not said. A value that is allowed passes without the premise.

It rejects one that reports the value as the limit. -/
def CheckParameterRefines : Prop :=
  (Reportable ->
    forall (c : Ctx) (parameter : Str) (allowed value : U64), exists copy r,
      error.text parameter = ok copy /\
      context.Context.check_parameter c parameter allowed value = ok r /\
      Ends none r (CoreState.checkParameter copy allowed.val value.val)) /\
  (forall (c : Ctx) (parameter : Str) (allowed value : U64), value.val <= allowed.val ->
    context.Context.check_parameter c parameter allowed value = ok (.Ok ()))

/-! ## Reservations -/

/-- `reserve` and `release` return normally, for every context, also for one whose
retained totals are over the limits, with the results and the states of the
specification, and change at most the reserved temporaries. A reservation of nothing
succeeds without a check, a failed one changes nothing, and a release does not go below
zero. Only a reservation that fails takes the premise about the texts.

It rejects a `reserve` that writes before it checks, one that replaces what was reserved
before, one that charges work, and a `release` that sets the temporaries to zero. -/
def ReservationsRefine : Prop :=
  (forall (c : Ctx) (cost : context.storage.Storage),
    ReportableOnFailure (refusal (CoreState.reserve (coreOf c) (storageOf cost)).1) ->
    exists r c', context.Context.reserve c cost = ok (r, c') /\
      Answers none reservedOf r (CoreState.reserve (coreOf c) (storageOf cost)).1 /\
      coreOf c' = (CoreState.reserve (coreOf c) (storageOf cost)).2 /\
      OnlyReserved c c') /\
  (forall (c : Ctx) (token : context.Reserved), exists c',
    context.Context.release c token = ok c' /\
    coreOf c' = CoreState.release (coreOf c) (reservedOf token) /\
    OnlyReserved c c')

/-! ## The invariant -/

/-- From a context whose work, output, credit and retained totals are within their
limits, every call of `charge_at`, `charge_output`, `reserve`, `release`,
`with_deadline` and `with_timeout` that returns leaves one of which the same holds,
whether it succeeds or fails and whatever the probe and the clock answer. The other
statements say when the calls return. That a new context is within its limits is a
property of the constructors, of which this does not speak.

It rejects an operation that lets the work, the output or a retained total pass its
limit. -/
def CoreInvariantHolds : Prop :=
  forall c : Ctx, (coreOf c).Valid ->
    (forall (units : U64) (span : Option error.Span) r (c' : Ctx),
      context.Context.charge_at c units span = ok (r, c') -> (coreOf c').Valid) /\
    (forall (bytes : U64) r (c' : Ctx),
      context.Context.charge_output c bytes = ok (r, c') -> (coreOf c').Valid) /\
    (forall (cost : context.storage.Storage) r (c' : Ctx),
      context.Context.reserve c cost = ok (r, c') -> (coreOf c').Valid) /\
    (forall (token : context.Reserved) (c' : Ctx),
      context.Context.release c token = ok c' -> (coreOf c').Valid) /\
    (forall (due : U64) (c' : Ctx),
      context.Context.with_deadline c due = ok c' -> (coreOf c').Valid) /\
    (forall (nanos : U64) (c' : Ctx),
      context.Context.with_timeout c nanos = ok c' -> (coreOf c').Valid)

end Kalyx.Statements.ContextBudgetCore

end
