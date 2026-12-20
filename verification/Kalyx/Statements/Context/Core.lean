module

public import Kalyx.Spec.Context.Core

/-!
# Statements about the request-context accounting core

Registered A2 statements for the accounting-core half (`context-budget-core`)
of the request context (`Kalyx.Spec.Context.Core`), anchored to
`docs/components/context/contract.md`:

* `WorkChargeAccounting` (CTX-R01): exact work addition within `max_work`,
  unchanged work on failure, and `u64` overflow reporting.
* `FailurePriority` (CTX-R02, CTX-R04): cancellation before expiry before
  exhausted work, finality of observed expiry, second clock reading only on
  failed work checks, and `max_output_bytes` before `max_work` in
  `charge_output`.
* `ClockScheduleAndOverrun` (CTX-R03): rewritten polling schedule (zero,
  large >= 64 resetting credit to 0, post-deadline reset, at most 63 unread
  non-cancelled small charges), reading relevance, and the `overrun_bound`
  work overrun theorem (`max 4032 L`).
* `OutputAccounting`: atomic check-then-write output and work accounting in
  `charge_output`.
* `LimitsAndChecks` (CTX-R07, limits, checks): exact default limits, no
  hidden caps, scope validity (`Nodes`/`StorageBytes` only), `Nodes` over
  `StorageBytes` priority, `checkBound`/`checkWidth`/`checkParameter`, and
  three-variant request failures (CTX-R09).
* `ReservationsAndRetained` (CTX-R08): zero-reservation bypass, exact
  check-then-write temporary reservations, saturating release, roundtrip
  release, and exact `retained` total under `CoreState.Valid`.
* `CoreInvariantsPreserved`: `CoreState.initial` and every core operation
  preserve `CoreState.Valid`.
* `ChargeLawsAccounting`, `ChargeLawsExhaustedWithoutDeadline`,
  `ChargeLawsBudgetMonotonicity`, `ChargeLawsSequence`: named charging-law
  statements over `ChargeLaws` and `observedSeq` for downstream charging
  targets (including prime-field charging paths).

None of these statements references `Vec`/`Box` library models or
`Box<dyn Clock>`/`Box<dyn CancelProbe>`.
-/

@[expose] public section

namespace Kalyx.Statements.Context

open Kalyx.Spec.Context

/-! ## Work charging and failure priority (CTX-R01, CTX-R02, CTX-R04) -/

/-- CTX-R01: every charge either observes cancellation without changing state,
succeeds by adding `amount` within `min counterMax maxWork`, or fails leaving
`work` unchanged; `work <= maxWork` is preserved; and a `u64`-overflowing sum
without cancellation or a deadline fails with `Bound(u64::MAX)`. -/
def WorkChargeAccounting : Prop :=
  (forall (s : CoreState) (amount : Nat) (o : Observations),
    CoreState.charge s amount o = (some .cancelled, s) \/
    ((CoreState.charge s amount o).1 = none /\
      (CoreState.charge s amount o).2.work = s.work + amount /\
      s.work + amount <= counterMax /\
      s.work + amount <= s.limits.maxWork) \/
    (exists f, (CoreState.charge s amount o).1 = some f /\
      (CoreState.charge s amount o).2.work = s.work)) /\
  (forall (s : CoreState) (amount : Nat) (o : Observations),
    o.cancelled = false ->
    ((CoreState.poll s amount o.firstReading).hasDeadline = false \/
      (CoreState.poll s amount o.firstReading).expired = false) ->
    s.work + amount <= counterMax -> s.work + amount <= s.limits.maxWork ->
    CoreState.charge s amount o =
      (none, { CoreState.poll s amount o.firstReading with work := s.work + amount })) /\
  (forall (s : CoreState) (amount : Nat) (o : Observations),
    s.work <= s.limits.maxWork ->
    (CoreState.charge s amount o).2.work <= s.limits.maxWork) /\
  (forall (s : CoreState) (amount : Nat) (o : Observations),
    s.hasDeadline = false -> o.cancelled = false -> counterMax < s.work + amount ->
    CoreState.charge s amount o =
      (some (fieldExceeded .work s.limits.maxWork (.bound counterMax)), s))

/-- CTX-R02 and CTX-R04: cancellation is reported first without reading the
clock or changing state; an observed expiry is final until a deadline is armed
again; without a deadline the outcome depends only on work; with a deadline
and exhausted work the clock is read once more without changing credit and an
expiry takes precedence over `ResourceLimit`; and `charge_output` checks
`max_output_bytes` before `max_work` without a second clock reading. -/
def FailurePriority : Prop :=
  (forall (s : CoreState) (amount : Nat) (o : Observations),
    o.cancelled = true ->
    CoreState.charge s amount o = (some .cancelled, s) /\
    CoreState.chargeOutput s amount o = (some .cancelled, s) /\
    CoreState.clockReadings s amount o = (false, false)) /\
  (forall (s : CoreState) (amount : Nat) (o : Observations),
    s.hasDeadline = true -> s.expired = true -> o.cancelled = false ->
    CoreState.charge s amount o = (some .deadlineExceeded, s) /\
    CoreState.chargeOutput s amount o = (some .deadlineExceeded, s)) /\
  (forall (s : CoreState) (amount : Nat) (o : Observations),
    o.cancelled = false ->
    (CoreState.poll s amount o.firstReading).hasDeadline = true ->
    (CoreState.poll s amount o.firstReading).expired = true ->
    CoreState.charge s amount o =
      (some .deadlineExceeded, CoreState.poll s amount o.firstReading) /\
    CoreState.chargeOutput s amount o =
      (some .deadlineExceeded, CoreState.poll s amount o.firstReading)) /\
  (forall (s : CoreState) (amount : Nat) (o : Observations),
    s.hasDeadline = false -> o.cancelled = false ->
    CoreState.charge s amount o =
      if s.work + amount <= counterMax && s.work + amount <= s.limits.maxWork then
        (none, { s with work := s.work + amount })
      else
        (some (fieldExceeded .work s.limits.maxWork (amountOf (s.work + amount))), s)) /\
  (forall (s : CoreState) (amount : Nat) (o : Observations),
    s.hasDeadline = true -> o.cancelled = false ->
    (CoreState.poll s amount o.firstReading).expired = false ->
    (counterMax < s.work + amount \/ s.limits.maxWork < s.work + amount) ->
    CoreState.charge s amount o =
      if o.secondReading then
        (some .deadlineExceeded, { CoreState.poll s amount o.firstReading with expired := true })
      else
        (some (fieldExceeded .work s.limits.maxWork (amountOf (s.work + amount))),
          CoreState.poll s amount o.firstReading)) /\
  (forall (s : CoreState) (bytes : Nat) (o : Observations),
    o.cancelled = false ->
    ((CoreState.poll s bytes o.firstReading).hasDeadline = false \/
      (CoreState.poll s bytes o.firstReading).expired = false) ->
    (counterMax < s.output + bytes \/ s.limits.maxOutputBytes < s.output + bytes) ->
    CoreState.chargeOutput s bytes o =
      (some (fieldExceeded .outputBytes s.limits.maxOutputBytes (amountOf (s.output + bytes))),
        CoreState.poll s bytes o.firstReading))

/-! ## Clock polling schedule and overrun bound (CTX-R03) -/

/-- Rewritten CTX-R03: arming a deadline forces the next charge to read the
clock; zero and large (`>= 64`) charges read the clock immediately; a large
charge resets credit to `0` so the immediately following charge reads the clock
as well; a small or zero reading resets credit to `pollWindow - 1` (63); at
most 63 consecutive non-cancelled charges pass without a clock reading (even
with cancelled charges interleaved); work charged after a small reading before
the next reading is at most `smallOverrun = 4032`, and after a large charge `L`
no unread charge follows so work is at most `overrunBound L = max 4032 L`; and
readings not made by `clockReadings` are never consulted. -/
def ClockScheduleAndOverrun : Prop :=
  (forall (s : CoreState) (amount : Nat),
    CoreState.readsClock (CoreState.withDeadline s) amount = true) /\
  (forall (s : CoreState) (amount : Nat),
    s.hasDeadline = true -> s.expired = false -> (amount = 0 \/ largeCharge <= amount) ->
    CoreState.readsClock s amount = true) /\
  (forall (s : CoreState) (amount nextAmount : Nat),
    s.hasDeadline = true -> s.expired = false -> largeCharge <= amount ->
    (CoreState.poll s amount false).credit = 0 /\
    CoreState.readsClock (CoreState.poll s amount false) nextAmount = true) /\
  (forall (s : CoreState) (amount : Nat) (r : Bool),
    CoreState.readsClock s amount = true -> amount < largeCharge ->
    (CoreState.poll s amount r).credit = pollWindow - 1 /\
    (CoreState.poll s amount r).expired = r) /\
  (forall (s : CoreState) (l : List (Prod Nat Observations)),
    s.Valid -> s.hasDeadline = true -> s.expired = false -> CoreState.Unread s l ->
    l.length <= pollWindow - 1 /\
    CoreState.chargedWork s l <= (pollWindow - 1) * (largeCharge - 1) /\
    forall a0 lastLarge : Nat, a0 < largeCharge ->
      a0 + CoreState.chargedWork s l <= overrunBound lastLarge) /\
  (forall (s : CoreState) (l : List (Prod Nat Observations)),
    s.Valid -> s.hasDeadline = true -> s.expired = false -> CoreState.UnreadSkipping s l ->
    CoreState.passing l <= pollWindow - 1) /\
  (forall (s : CoreState) (amount : Nat) (o : Observations),
    s.hasDeadline = false -> CoreState.clockReadings s amount o = (false, false)) /\
  (forall (s : CoreState) (amount : Nat) (o : Observations),
    s.expired = true -> CoreState.clockReadings s amount o = (false, false)) /\
  (forall (s : CoreState) (amount : Nat) (o : Observations),
    s.work + amount <= counterMax -> s.work + amount <= s.limits.maxWork ->
    (CoreState.clockReadings s amount o).2 = false) /\
  (forall (s : CoreState) (amount : Nat) (r : Bool),
    CoreState.readsClock s amount = false ->
    (CoreState.poll s amount r).expired = s.expired) /\
  (forall (s : CoreState) (amount : Nat) (o : Observations),
    CoreState.charge s amount o =
      CoreState.charge s amount
        { cancelled := o.cancelled
          firstReading := (CoreState.clockReadings s amount o).1 && o.firstReading
          secondReading := (CoreState.clockReadings s amount o).2 && o.secondReading })

/-! ## Bounded output, limits, checks and reservations (CTX-R07, CTX-R08) -/

/-- Bounded output: `charge_output` updates both `output` and `work` by `bytes`
only when both fit within `counterMax` and their limits, leaves both unchanged
on any failure, and preserves `limits`, `framesTotal`, `temporaries` and
`hasDeadline`. -/
def OutputAccounting : Prop :=
  (forall (s : CoreState) (bytes : Nat) (o : Observations),
    ((CoreState.chargeOutput s bytes o).1 = none /\
      (CoreState.chargeOutput s bytes o).2.output = s.output + bytes /\
      (CoreState.chargeOutput s bytes o).2.work = s.work + bytes /\
      s.output + bytes <= counterMax /\
      s.output + bytes <= s.limits.maxOutputBytes /\
      s.work + bytes <= counterMax /\
      s.work + bytes <= s.limits.maxWork) \/
    (exists f, (CoreState.chargeOutput s bytes o).1 = some f /\
      (CoreState.chargeOutput s bytes o).2.output = s.output /\
      (CoreState.chargeOutput s bytes o).2.work = s.work)) /\
  (forall (s : CoreState) (bytes : Nat) (o : Observations),
    o.cancelled = false ->
    ((CoreState.poll s bytes o.firstReading).hasDeadline = false \/
      (CoreState.poll s bytes o.firstReading).expired = false) ->
    s.output + bytes <= counterMax -> s.output + bytes <= s.limits.maxOutputBytes ->
    s.work + bytes <= counterMax -> s.work + bytes <= s.limits.maxWork ->
    CoreState.chargeOutput s bytes o =
      (none, { CoreState.poll s bytes o.firstReading with
        work := s.work + bytes, output := s.output + bytes })) /\
  (forall (s : CoreState) (bytes : Nat) (o : Observations),
    o.cancelled = false ->
    ((CoreState.poll s bytes o.firstReading).hasDeadline = false \/
      (CoreState.poll s bytes o.firstReading).expired = false) ->
    s.output + bytes <= counterMax -> s.output + bytes <= s.limits.maxOutputBytes ->
    (counterMax < s.work + bytes \/ s.limits.maxWork < s.work + bytes) ->
    CoreState.chargeOutput s bytes o =
      if s.hasDeadline && o.secondReading then
        (some .deadlineExceeded, { CoreState.poll s bytes o.firstReading with expired := true })
      else
        (some (fieldExceeded .work s.limits.maxWork (amountOf (s.work + bytes))),
          CoreState.poll s bytes o.firstReading)) /\
  (forall (s : CoreState) (bytes : Nat) (o : Observations),
    (CoreState.chargeOutput s bytes o).2.limits = s.limits /\
    (CoreState.chargeOutput s bytes o).2.framesTotal = s.framesTotal /\
    (CoreState.chargeOutput s bytes o).2.temporaries = s.temporaries /\
    (CoreState.chargeOutput s bytes o).2.hasDeadline = s.hasDeadline)

/-- Limits, checks and error-scope contract (CTX-R07, CTX-R09): default
limits are bounded with `maxOutputBytes <= maxWork`; no hidden cap restricts
any non-storage field; `check` delegates `Nodes` and `StorageBytes` to
`checkStorage` at scope `Value`; `admit` prioritizes `Nodes` over
`StorageBytes`; `checkBound` rejects `none` with `Bound(u64::MAX)`;
`checkWidth` ignores `width` on `Nodes`/`StorageBytes` and uses `min width limit`
on the other seven fields; `checkParameter` compares directly against `allowed`;
every failure produced by any core operation satisfies `Failure.ScopeValid`;
and every `Failure` is one of the three request failures. -/
def LimitsAndChecks : Prop :=
  Limits.default =
    { maxWork := 100000
      maxInputBytes := 65536
      maxOutputBytes := 65536
      maxDepth := 128
      maxNodes := 8192
      maxStorageBytes := 262144
      maxIntegerBits := 4096
      maxExponent := 4096
      maxFrames := 32 } /\
  Limits.default.Bounded /\
  Limits.default.maxOutputBytes <= Limits.default.maxWork /\
  (forall (s : CoreState) (f : LimitField) (v : Nat),
    f != .nodes -> f != .storageBytes ->
    (CoreState.check s f v = none <-> v <= s.limits.get f)) /\
  (forall (s : CoreState) (v : Nat),
    CoreState.check s .nodes v = CoreState.checkStorage s { nodes := v, bytes := 0 } .value /\
    CoreState.check s .storageBytes v = CoreState.checkStorage s { nodes := 0, bytes := v } .value) /\
  (forall (s : CoreState) (frames cost : Storage) (scope : LimitScope),
    (counterMax < frames.nodes + s.temporaries.nodes + cost.nodes \/
      s.limits.maxNodes < frames.nodes + s.temporaries.nodes + cost.nodes) ->
    CoreState.admit s frames cost scope =
      .error (retainedExceeded false s.limits.maxNodes
        (amountOf (frames.nodes + s.temporaries.nodes + cost.nodes)) scope)) /\
  (forall (s : CoreState) (f : LimitField),
    CoreState.checkBound s f none =
      match f with
      | .nodes => some (retainedExceeded false s.limits.maxNodes (.bound counterMax) .value)
      | .storageBytes =>
        some (retainedExceeded true s.limits.maxStorageBytes (.bound counterMax) .value)
      | _ => some (fieldExceeded f (s.limits.get f) (.bound counterMax))) /\
  (forall (s : CoreState) (f : LimitField) (width : Nat) (v : Option Nat),
    ((f = .nodes \/ f = .storageBytes) ->
      CoreState.checkWidth s f width v = CoreState.checkBound s f v) /\
    (f != .nodes -> f != .storageBytes ->
      (forall x : Nat, CoreState.checkWidth s f width (some x) = none <->
        x <= min width (s.limits.get f)) /\
      CoreState.checkWidth s f width none =
        some (fieldExceeded f (min width (s.limits.get f)) (.bound counterMax)))) /\
  (forall (name : String) (allowed v : Nat),
    CoreState.checkParameter name allowed v = none <-> v <= allowed) /\
  (forall (s : CoreState) (amount : Nat) (o : Observations) (err : Failure),
    ((CoreState.charge s amount o).1 = some err -> err.ScopeValid) /\
    ((CoreState.chargeOutput s amount o).1 = some err -> err.ScopeValid) /\
    (forall f, CoreState.check s f amount = some err -> err.ScopeValid) /\
    (forall f v, CoreState.checkBound s f v = some err -> err.ScopeValid) /\
    (forall f w v, CoreState.checkWidth s f w v = some err -> err.ScopeValid) /\
    (forall name allowed, CoreState.checkParameter name allowed amount = some err -> err.ScopeValid) /\
    (forall cost scope, CoreState.checkStorage s cost scope = some err -> err.ScopeValid) /\
    (forall cost, (CoreState.reserve s cost).1 = .error err -> err.ScopeValid)) /\
  (forall err : Failure,
    err = .cancelled \/ err = .deadlineExceeded \/
    exists id scope allowed amount, err = .resourceLimit id scope allowed amount)

/-- Temporary reservations and `retained` (CTX-R08): zero reservation always
succeeds without changing state; nonzero reservation succeeds iff
`checkStorage` at scope `Temporary` passes, adding exact cost to `temporaries`
and leaving all other fields unchanged, and leaving the entire state unchanged
on failure (including `u64` overflow); `release` restores `s` right after any
successful `reserve`; and under `CoreState.Valid`, `retained` is the exact sum
of `framesTotal` and `temporaries`. -/
def ReservationsAndRetained : Prop :=
  (forall s : CoreState,
    CoreState.reserve s Storage.zero = (.ok { cost := Storage.zero }, s)) /\
  (forall (s : CoreState) (cost : Storage),
    cost != Storage.zero ->
    ((CoreState.reserve s cost).1.isOk = true <->
      CoreState.checkStorage s cost .temporary = none) /\
    (forall r s', CoreState.reserve s cost = (.ok r, s') ->
      r.cost = cost /\
      s' = { s with
        temporaries :=
          { nodes := s.temporaries.nodes + cost.nodes
            bytes := s.temporaries.bytes + cost.bytes } }) /\
    (forall err s', CoreState.reserve s cost = (.error err, s') -> s' = s)) /\
  (forall (s : CoreState) (cost : Storage) (r : Reserved) (s' : CoreState),
    CoreState.reserve s cost = (.ok r, s') -> CoreState.release s' r = s) /\
  (forall s : CoreState, s.Valid ->
    s.retained =
      { nodes := s.framesTotal.nodes + s.temporaries.nodes
        bytes := s.framesTotal.bytes + s.temporaries.bytes })

/-- Core invariant preservation: `CoreState.initial` satisfies `Valid` for all
bounded limits, and `withDeadline`, `withTimeout`, `charge`, `chargeOutput`,
`reserve` and `release` all preserve `CoreState.Valid`. -/
def CoreInvariantsPreserved : Prop :=
  (forall (limits : Limits) (hasDeadline : Bool),
    limits.Bounded -> (CoreState.initial limits hasDeadline).Valid) /\
  (forall (s : CoreState) (amount : Nat) (o : Observations) (cost : Storage) (r : Reserved),
    s.Valid ->
    (CoreState.withDeadline s).Valid /\
    (CoreState.withTimeout s).Valid /\
    (CoreState.charge s amount o).2.Valid /\
    (CoreState.chargeOutput s amount o).2.Valid /\
    (CoreState.reserve s cost).2.Valid /\
    (CoreState.release s r).Valid)

/-! ## Charge laws for downstream charging targets -/

/-- Named charging law 1 (for downstream charging targets such as prime-field
operations): under `ChargeLaws`, any returned charge obeys exact work
accounting (adds `amount` within `min counterMax maxWork` on success, keeps
`work` unchanged on failure), never lowers `work`, and preserves `limits` and
`frame`. -/
def ChargeLawsAccounting : Prop :=
  forall {C R F : Type} (abs : C -> CoreState) (frame : C -> F)
    (reports : R -> Option Failure -> Prop) (setBudget : C -> Nat -> C)
    (readings : C -> Nat -> Observations) (step : C -> Nat -> R -> C -> Prop),
    ChargeLaws abs frame reports setBudget readings step ->
    forall c amount r c', step c amount r c' ->
      reports r (CoreState.charge (abs c) amount (readings c amount)).1 /\
      (((CoreState.charge (abs c) amount (readings c amount)).1 = none /\
          (abs c').work = (abs c).work + amount /\
          (abs c').work <= counterMax /\
          (abs c').work <= (abs c).limits.maxWork) \/
        (exists f,
          (CoreState.charge (abs c) amount (readings c amount)).1 = some f /\
          (abs c').work = (abs c).work)) /\
      (abs c).work <= (abs c').work /\
      (abs c').limits = (abs c).limits /\
      frame c' = frame c

/-- Named charging law 2 (for downstream charging targets): under `ChargeLaws`,
when no deadline is armed and `work + amount` exceeds `min counterMax maxWork`,
any returned charge reports cancellation or a work `ResourceLimit` and leaves
`abs c' = abs c`. -/
def ChargeLawsExhaustedWithoutDeadline : Prop :=
  forall {C R F : Type} (abs : C -> CoreState) (frame : C -> F)
    (reports : R -> Option Failure -> Prop) (setBudget : C -> Nat -> C)
    (readings : C -> Nat -> Observations) (step : C -> Nat -> R -> C -> Prop),
    ChargeLaws abs frame reports setBudget readings step ->
    forall c amount r c', step c amount r c' ->
      (abs c).hasDeadline = false ->
      (counterMax < (abs c).work + amount \/ (abs c).limits.maxWork < (abs c).work + amount) ->
      (reports r (some .cancelled) \/
        reports r (some (fieldExceeded .work (abs c).limits.maxWork
          (amountOf ((abs c).work + amount))))) /\
      abs c' = abs c

/-- Named charging law 3 (for downstream charging targets): budget
monotonicity of `CoreState.charge` with `withBudget`, and its transfer through
`ChargeLaws` to `setBudget`. -/
def ChargeLawsBudgetMonotonicity : Prop :=
  (forall (s : CoreState) (amount w : Nat) (o : Observations),
    (CoreState.charge s amount o).1 = none ->
    w <= counterMax ->
    (CoreState.charge s amount o).2.work <= w ->
    CoreState.charge (s.withBudget w) amount o =
      (none, (CoreState.charge s amount o).2.withBudget w)) /\
  (forall {C R F : Type} (abs : C -> CoreState) (frame : C -> F)
    (reports : R -> Option Failure -> Prop) (setBudget : C -> Nat -> C)
    (readings : C -> Nat -> Observations) (step : C -> Nat -> R -> C -> Prop),
    ChargeLaws abs frame reports setBudget readings step ->
    forall c amount r c' w, w <= counterMax -> step c amount r c' -> reports r none ->
      (abs c').work <= w ->
      step (setBudget c w) amount r (setBudget c' w) /\
      abs (setBudget c' w) = (abs c').withBudget w)

/-- Named charging law 4 (for downstream charging targets): sequential
`chargeAll` composition, failure characterization, calm no-deadline sum, and
step-by-step unfolding under `ChargeLaws` with `observedSeq`. -/
def ChargeLawsSequence : Prop :=
  (forall (obs : Nat -> Observations) (l l' : List Nat) (i : Nat) (s : CoreState),
    CoreState.chargeAll obs (l ++ l') i s =
      match CoreState.chargeAll obs l i s with
      | (some f, s') => (some f, s')
      | (none, s') => CoreState.chargeAll obs l' (i + l.length) s') /\
  (forall (obs : Nat -> Observations) (l : List Nat) (i : Nat) (s : CoreState)
    (f : Failure) (s' : CoreState),
    CoreState.chargeAll obs l i s = (some f, s') <->
      exists m, exists hm : m < l.length, exists t,
        CoreState.chargeAll obs (l.take m) i s = (none, t) /\
        CoreState.charge t l[m] (obs (i + m)) = (some f, s')) /\
  (forall (obs : Nat -> Observations) (l : List Nat) (i : Nat) (s : CoreState),
    s.hasDeadline = false -> (forall j, (obs j).cancelled = false) ->
    s.work + l.sum <= counterMax -> s.work + l.sum <= s.limits.maxWork ->
    CoreState.chargeAll obs l i s = (none, { s with work := s.work + l.sum })) /\
  (forall {C R F : Type} (abs : C -> CoreState) (frame : C -> F)
    (reports : R -> Option Failure -> Prop) (setBudget : C -> Nat -> C)
    (readings : C -> Nat -> Observations) (exec : C -> Nat -> Option (Prod R C)),
    ChargeLaws abs frame reports setBudget readings (fun c a r c' => exec c a = some (r, c')) ->
    forall c a r c' rest l, exec c a = some (r, c') ->
      (forall f, (CoreState.charge (abs c) a (readings c a)).1 = some f ->
        CoreState.chargeAll (observedSeq exec readings (a :: rest) c) (a :: l) 0 (abs c) =
          (some f, abs c')) /\
      ((CoreState.charge (abs c) a (readings c a)).1 = none ->
        CoreState.chargeAll (observedSeq exec readings (a :: rest) c) (a :: l) 0 (abs c) =
          CoreState.chargeAll (observedSeq exec readings rest c') l 0 (abs c')))

end Kalyx.Statements.Context

end
