module

/-!
# Request context: accounting core specification

A2 specification of the request-context accounting core of kalyx, anchored to
`docs/components/context/contract.md` (CTX-R01, CTX-R02, CTX-R03, CTX-R04,
CTX-R07, CTX-R08, and the contract rules on limits, storage costs, charging,
clock readings, bounded output, and temporary reservations).

## Two-target boundary (`context-budget-core` vs `context-budget-frames`)

This module specifies the accounting-core half (`context-budget-core`) without
any reference to heap-allocated `Vec`/`Box` library models or to the dynamic
trait-object observer boundary (`Box<dyn Clock>`, `Box<dyn CancelProbe>`).
The frame-table half (`context-budget-frames`) is layered separately in
`Kalyx.Spec.Context.Frames`.

Split of the 47 functions of `src/context.rs`:

* `context-budget-core` (31 functions):
  `overrun_bound`, `Reserved::cost`, `Context::with_deadline`,
  `Context::with_timeout`, `Context::limits`, `Context::work_used`,
  `Context::output_used`, `Context::retained`, `Context::charge`,
  `Context::charge_at`, `Context::charge_output`, `Context::observe`,
  `Context::poll_deadline`, `Context::admit_work`, `Context::exhausted`,
  `Context::deadline_reached`, `Context::admit_output`, `Context::check`,
  `Context::check_at`, `Context::check_bound_at`, `Context::check_width_at`,
  `Context::check_parameter`, `Context::check_storage`,
  `Context::check_storage_at`, `Context::admit`, `Context::reserve`,
  `Context::release`, `lower`, `fit`, `retained_exceeded`, `field_exceeded`.
* `context-budget-frames` (15 functions, specified in `Kalyx.Spec.Context.Frames`):
  13 frame-table functions (`Context::open_frames`, `Context::frame_cost`,
  `Context::enter_frame`, `Context::push_frame`, `Context::set_frame_cost`,
  `Context::write_frame_cost`, `Context::leave_frame`,
  `Context::truncate_frames`, `Context::mark`, `Context::restore`,
  `Context::frame_count`, `without_frames`, `opened_since`) plus 2 observer
  constructors (`Context::new`, `Context::with_observers`).
* `Context::fmt` is in neither half; its proof is deferred to release 0.4.

Frozen mutant split across the 31 carried context mutants (each half <= 30):

* `context-budget-core` (18 mutants):
  - charging, clock and bits (6): `poll-constant-65`, `bits-rejects-the-limit`,
    `deadline-keeps-credit`, `cancellation-after-deadline`,
    `no-clock-read-before-exhaustion`, `charge-rejects-the-budget`;
  - storage and reservations (11): `temporary-without-frames`,
    `temporary-ignores-reserved-nodes`, `temporary-ignores-reserved-bytes`,
    `reservation-overwrites-outer`, `reservation-node-overflow-saturates`,
    `reservation-byte-overflow-saturates`, `reservation-writes-before-admission`,
    `reservation-zero-extra-check`, `reservation-changes-work`,
    `reservation-drop-clears-outer`, `reservation-reborrow-loses-outer`;
  - request error kinds (1): `error-kind-iteration-limit`.
* `context-budget-frames` (13 mutants, listed in `Kalyx.Spec.Context.Frames`).

The registered target adds mutants of its own to the 18 of its half.

## Contract notes on CTX-R05, CTX-R06 and CTX-R09

* The generic part of CTX-R06 (user-function frames) is the generic frame
  accounting in `Kalyx.Spec.Context.Frames`, bounded by `max_frames` with no
  hidden caps. CTX-R05 (nested calculation commands) is not carried over:
  entering a nested operation opens no frame and does not count against
  `max_frames`. The frames that the nested steps open themselves count.
* CTX-R09 (iteration caps are result states) belongs to the errors and
  numerical contracts; this specification records that request context
  failures have only the three request kinds (`cancelled`,
  `deadlineExceeded`, `resourceLimit`) and never an iteration limit.
-/

@[expose] public section

namespace Kalyx.Spec.Context

/-! ## Constants and overrun bound -/

/-- While a deadline is set and no expiry has been observed, at most
`pollWindow - 1` consecutive small charges read no clock (`POLL_WINDOW`). -/
def pollWindow : Nat := 64

/-- A charge of at least this many units is large: it reads the clock before
its work and leaves zero credit so the next charge reads the clock too
(`LARGE_CHARGE`). -/
def largeCharge : Nat := 64

/-- The largest value representable by a `u64` counter (`u64::MAX`). -/
def counterMax : Nat := 2 ^ 64 - 1

/-- The largest overrun of a small reading: the charge that read the clock and
the `pollWindow - 1` small charges after it, each below `largeCharge`
(`SMALL_OVERRUN = 64 * 63 = 4032`). -/
def smallOverrun : Nat := pollWindow * (largeCharge - 1)

/-- The contract bound on work charged after a deadline passes before a charge
fails with `DeadlineExceeded`: `max 4032 lastLarge` (`overrun_bound`). -/
def overrunBound (lastLarge : Nat) : Nat :=
  if lastLarge > smallOverrun then lastLarge else smallOverrun

/-! ## Limits, storage costs and failures -/

/-- The nine fields of `Limits`, matching `LimitField`. -/
inductive LimitField where
  | work
  | inputBytes
  | outputBytes
  | depth
  | nodes
  | storageBytes
  | integerBits
  | exponent
  | frames
  deriving DecidableEq, Repr

/-- Identifier of an exceeded limit: a field of `Limits` or an explicit
request parameter (`LimitId`). -/
inductive LimitId where
  | field (f : LimitField)
  | parameter (name : String)
  deriving DecidableEq, Repr

/-- Scope of a retained storage limit error (`LimitScope`). Only `nodes` and
`storageBytes` carry a scope. -/
inductive LimitScope where
  | value
  | frame
  | temporary
  deriving DecidableEq, Repr

/-- Amount reported with a resource limit error (`LimitAmount`). -/
inductive LimitAmount where
  | used (v : Nat)
  | required (v : Nat)
  | bound (v : Nat)
  deriving DecidableEq, Repr

/-- Exact `LimitAmount` for a computed total `total`: `required total` when it
fits in `u64`, otherwise `bound u64::MAX`. -/
def amountOf (total : Nat) : LimitAmount :=
  if total <= counterMax then .required total else .bound counterMax

/-- Logical storage cost: retained nodes and retained logical bytes
(`Storage`). -/
structure Storage where
  nodes : Nat
  bytes : Nat
  deriving DecidableEq, Repr

namespace Storage

/-- Zero storage cost (`Storage::ZERO`). -/
def zero : Storage := { nodes := 0, bytes := 0 }

/-- Componentwise saturating addition at `u64::MAX` (`Storage::saturating_add`). -/
def satAdd (a b : Storage) : Storage :=
  { nodes := min (a.nodes + b.nodes) counterMax
    bytes := min (a.bytes + b.bytes) counterMax }

/-- Componentwise saturating subtraction at zero (`Storage::saturating_sub`). -/
def satSub (a b : Storage) : Storage :=
  { nodes := a.nodes - b.nodes
    bytes := a.bytes - b.bytes }

/-- Componentwise minimum of `current` and `bound` (`lower`). -/
def lower (current bound : Storage) : Storage :=
  { nodes := min current.nodes bound.nodes
    bytes := min current.bytes bound.bytes }

end Storage

/-- The nine limits of a request (`Limits`). Each field bounds one quantity
and is applied as given with no hidden caps. -/
structure Limits where
  maxWork : Nat
  maxInputBytes : Nat
  maxOutputBytes : Nat
  maxDepth : Nat
  maxNodes : Nat
  maxStorageBytes : Nat
  maxIntegerBits : Nat
  maxExponent : Nat
  maxFrames : Nat
  deriving DecidableEq, Repr

namespace Limits

/-- The contract defaults (`Limits::new` and `Limits::default`). -/
def default : Limits :=
  { maxWork := 100000
    maxInputBytes := 65536
    maxOutputBytes := 65536
    maxDepth := 128
    maxNodes := 8192
    maxStorageBytes := 262144
    maxIntegerBits := 4096
    maxExponent := 4096
    maxFrames := 32 }

/-- Reads the limit for `field` (`Limits::get`). -/
def get (l : Limits) : LimitField -> Nat
  | .work => l.maxWork
  | .inputBytes => l.maxInputBytes
  | .outputBytes => l.maxOutputBytes
  | .depth => l.maxDepth
  | .nodes => l.maxNodes
  | .storageBytes => l.maxStorageBytes
  | .integerBits => l.maxIntegerBits
  | .exponent => l.maxExponent
  | .frames => l.maxFrames

/-- Every field of `Limits` fits in `u64`. -/
def Bounded (l : Limits) : Prop :=
  l.maxWork <= counterMax /\
  l.maxInputBytes <= counterMax /\
  l.maxOutputBytes <= counterMax /\
  l.maxDepth <= counterMax /\
  l.maxNodes <= counterMax /\
  l.maxStorageBytes <= counterMax /\
  l.maxIntegerBits <= counterMax /\
  l.maxExponent <= counterMax /\
  l.maxFrames <= counterMax

end Limits

/-- The three request failures that a `Context` can report. An iteration cap is
never a context failure (CTX-R09). -/
inductive Failure where
  | cancelled
  | deadlineExceeded
  | resourceLimit (id : LimitId) (scope : Option LimitScope) (allowed : Nat) (amount : LimitAmount)
  deriving DecidableEq, Repr

/-- Contract scope rule: a `ResourceLimit` carries `some scope` if and only if
its identifier is `LimitField::Nodes` or `LimitField::StorageBytes`. -/
def Failure.ScopeValid : Failure -> Prop
  | .cancelled => True
  | .deadlineExceeded => True
  | .resourceLimit id scope _ _ =>
      scope.isSome = true <-> (id = .field .nodes \/ id = .field .storageBytes)

/-- Helper matching `field_exceeded` (unscoped field limit error). -/
def fieldExceeded (field : LimitField) (allowed : Nat) (amount : LimitAmount) : Failure :=
  .resourceLimit (.field field) none allowed amount

/-- Helper matching `retained_exceeded` (scoped `Nodes` or `StorageBytes` error). -/
def retainedExceeded (isBytes : Bool) (allowed : Nat) (amount : LimitAmount)
    (scope : LimitScope) : Failure :=
  .resourceLimit (.field (if isBytes then .storageBytes else .nodes)) (some scope) allowed amount

/-- Observations made by one charge point: the cancellation probe (polled
first) and up to two clock readings (`true` means the deadline is reached). -/
structure Observations where
  cancelled : Bool
  firstReading : Bool
  secondReading : Bool
  deriving DecidableEq, Repr

/-- A reserved temporary token (`Reserved`). -/
structure Reserved where
  cost : Storage
  deriving DecidableEq, Repr

/-- Result of checking one component of a retained total (`Fit`). -/
inductive Fit where
  | within (total : Nat)
  | over (amount : LimitAmount)
  deriving DecidableEq, Repr

/-! ## Core state and accounting operations -/

/-- Abstract state of the accounting core (`context-budget-core`): the limits,
the work and the output charged, whether a deadline is set, whether an expiry
was observed, the polling credit and the two retained totals. The value of the
deadline, the frame table, the number of the frames entered and the observer
are not part of it. -/
structure CoreState where
  limits : Limits
  work : Nat
  output : Nat
  hasDeadline : Bool
  expired : Bool
  credit : Nat
  framesTotal : Storage
  temporaries : Storage
  deriving DecidableEq, Repr

namespace CoreState

/-- Well-formedness invariant of the accounting core: bounded limits, work and
output within their limits, polling credit below `pollWindow`, and retained
totals within `maxNodes` and `maxStorageBytes`. -/
def Valid (s : CoreState) : Prop :=
  s.limits.Bounded /\
  s.work <= s.limits.maxWork /\
  s.output <= s.limits.maxOutputBytes /\
  s.credit < pollWindow /\
  s.framesTotal.nodes + s.temporaries.nodes <= s.limits.maxNodes /\
  s.framesTotal.bytes + s.temporaries.bytes <= s.limits.maxStorageBytes

/-- Fresh accounting-core state with zero usage and no retained costs. -/
def initial (limits : Limits) (hasDeadline : Bool) : CoreState :=
  { limits
    work := 0
    output := 0
    hasDeadline
    expired := false
    credit := 0
    framesTotal := Storage.zero
    temporaries := Storage.zero }

/-- Arming or replacing a deadline (`with_deadline`): resets `credit` to `0`
and clears `expired` so the next non-cancelled charge reads the clock. -/
def withDeadline (s : CoreState) : CoreState :=
  { s with hasDeadline := true, expired := false, credit := 0 }

/-- Saturating deadline computed by `with_timeout(nanos)` from clock reading
`now`: stops at `u64::MAX`. -/
def timeoutDeadline (now nanos : Nat) : Nat :=
  min (now + nanos) counterMax

/-- Abstract transition of `with_timeout`: reads the clock once to compute
`timeoutDeadline` and arms the deadline identically to `withDeadline`. -/
def withTimeout (s : CoreState) : CoreState :=
  s.withDeadline

/-- The state with `limits.maxWork` replaced by `w` and all other fields kept. -/
def withBudget (s : CoreState) (w : Nat) : CoreState :=
  { s with limits := { s.limits with maxWork := w } }

/-- Everything retained: open-frame total plus reserved temporaries
(`Context::retained`). Exact whenever `Valid` holds. -/
def retained (s : CoreState) : Storage :=
  s.framesTotal.satAdd s.temporaries

/-! ### Clock schedule and charging -/

/-- Whether a non-cancelled charge of `amount` makes a polling clock reading
before checking its limits (rewritten CTX-R03). -/
def readsClock (s : CoreState) (amount : Nat) : Bool :=
  s.hasDeadline && !s.expired && (amount == 0 || amount >= largeCharge || s.credit == 0)

/-- The polling step (`poll_deadline`): when `readsClock` holds, records the
clock reading in `expired` and sets `credit` to `0` for a large charge
(`>= largeCharge`) or `pollWindow - 1` (63) for a small or zero charge;
otherwise decrements `credit` while a deadline is active and unexpired. -/
def poll (s : CoreState) (amount : Nat) (reading : Bool) : CoreState :=
  if readsClock s amount then
    { s with
      credit := if amount >= largeCharge then 0 else pollWindow - 1
      expired := reading }
  else if s.hasDeadline && !s.expired then
    { s with credit := s.credit - 1 }
  else s

/-- Which clock readings `charge` makes after polling cancellation: the polling
reading (first) and the exhaustion reading (second). -/
def clockReadings (s : CoreState) (amount : Nat) (o : Observations) : Prod Bool Bool :=
  if o.cancelled then (false, false)
  else
    let p := poll s amount o.firstReading
    let fitsWork := decide (p.work + amount <= counterMax /\ p.work + amount <= p.limits.maxWork)
    (readsClock s amount, p.hasDeadline && !p.expired && !fitsWork)

/-- Work admission step (`admit_work` + `exhausted`): checks `work + amount`
against `counterMax` and `maxWork`; on failure, reads the clock once more if a
deadline is set without changing `credit`, recording an observed expiry. -/
def admitWork (s : CoreState) (amount : Nat) (secondReading : Bool) :
    Prod (Except Failure Nat) CoreState :=
  let total := s.work + amount
  if total <= counterMax && total <= s.limits.maxWork then
    (.ok total, s)
  else if s.hasDeadline && secondReading then
    (.error .deadlineExceeded, { s with expired := true })
  else
    (.error (fieldExceeded .work s.limits.maxWork (amountOf total)), s)

/-- Output admission step (`admit_output`): checks `output + bytes` against
`counterMax` and `maxOutputBytes`, without reading the clock or writing state. -/
def admitOutput (s : CoreState) (bytes : Nat) : Except Failure Nat :=
  let total := s.output + bytes
  if total <= counterMax && total <= s.limits.maxOutputBytes then
    .ok total
  else
    .error (fieldExceeded .outputBytes s.limits.maxOutputBytes (amountOf total))

/-- `Context::charge` / `Context::charge_at`: polls cancellation, polls the
deadline, then checks `max_work` (with a second clock reading on failure),
writing `work` only when all checks pass (CTX-R01, CTX-R02, CTX-R03, CTX-R04). -/
def charge (s : CoreState) (amount : Nat) (o : Observations) :
    Prod (Option Failure) CoreState :=
  if o.cancelled then (some .cancelled, s)
  else
    let p := poll s amount o.firstReading
    if p.hasDeadline && p.expired then (some .deadlineExceeded, p)
    else
      match admitWork p amount o.secondReading with
      | (.error f, p') => (some f, p')
      | (.ok newWork, p') => (none, { p' with work := newWork })

/-- `Context::charge_output`: polls as a charge of `bytes` units, checks
`max_output_bytes` (without a second clock reading), then checks `max_work`
(with a second clock reading on failure), writing both `work` and `output`
only when every check passes. -/
def chargeOutput (s : CoreState) (bytes : Nat) (o : Observations) :
    Prod (Option Failure) CoreState :=
  if o.cancelled then (some .cancelled, s)
  else
    let p := poll s bytes o.firstReading
    if p.hasDeadline && p.expired then (some .deadlineExceeded, p)
    else
      match admitOutput p bytes with
      | .error f => (some f, p)
      | .ok newOutput =>
        match admitWork p bytes o.secondReading with
        | (.error f, p') => (some f, p')
        | (.ok newWork, p') => (none, { p' with work := newWork, output := newOutput })

/-! ### Limit checks, storage admission and temporary reservations -/

/-- Exact sum `a + b + c` checked against `counterMax` and `allowed` (`fit`). -/
def fit (a b c allowed : Nat) : Fit :=
  let total := a + b + c
  if total > counterMax then .over (.bound counterMax)
  else if total > allowed then .over (.required total)
  else .within total

/-- Checks `frames + temporaries + cost` against `maxNodes`, then
`maxStorageBytes`, at `scope` (`Context::admit`). When both exceed, `Nodes` is
reported. Writes nothing. -/
def admit (s : CoreState) (frames cost : Storage) (scope : LimitScope) :
    Except Failure Storage :=
  match fit frames.nodes s.temporaries.nodes cost.nodes s.limits.maxNodes with
  | .over amount => .error (retainedExceeded false s.limits.maxNodes amount scope)
  | .within nodes =>
    match fit frames.bytes s.temporaries.bytes cost.bytes s.limits.maxStorageBytes with
    | .over amount => .error (retainedExceeded true s.limits.maxStorageBytes amount scope)
    | .within bytes => .ok { nodes := nodes, bytes := bytes }

/-- Checks that `cost` fits alongside `framesTotal` and `temporaries` at
`scope` (`check_storage` / `check_storage_at`). Not a charge point. -/
def checkStorage (s : CoreState) (cost : Storage) (scope : LimitScope) : Option Failure :=
  match admit s s.framesTotal cost scope with
  | .error f => some f
  | .ok _ => none

/-- Checks `value` against `field` (`check` / `check_at`, CTX-R07). Delegates
`Nodes` and `StorageBytes` to `checkStorage` at scope `Value`; compares all
other fields directly with no scope. -/
def check (s : CoreState) (field : LimitField) (value : Nat) : Option Failure :=
  match field with
  | .nodes => checkStorage s { nodes := value, bytes := 0 } .value
  | .storageBytes => checkStorage s { nodes := 0, bytes := value } .value
  | _ =>
    let allowed := s.limits.get field
    if value > allowed then some (fieldExceeded field allowed (.required value))
    else none

/-- `check` for an amount that may exceed `u64::MAX` (`check_bound_at`): `some v`
behaves as `check`, and `none` fails under every limit with `Bound(u64::MAX)`. -/
def checkBound (s : CoreState) (field : LimitField) (value : Option Nat) : Option Failure :=
  match value with
  | some v => check s field v
  | none =>
    let allowed := s.limits.get field
    let amount := LimitAmount.bound counterMax
    match field with
    | .nodes => some (retainedExceeded false allowed amount .value)
    | .storageBytes => some (retainedExceeded true allowed amount .value)
    | _ => some (fieldExceeded field allowed amount)

/-- `checkBound` bounded additionally by a machine width `width`
(`check_width_at`). For `Nodes` and `StorageBytes`, `width` does not apply. -/
def checkWidth (s : CoreState) (field : LimitField) (width : Nat) (value : Option Nat) :
    Option Failure :=
  match field with
  | .nodes | .storageBytes => checkBound s field value
  | _ =>
    let allowed := min width (s.limits.get field)
    match value with
    | some v =>
      if v <= allowed then none
      else some (fieldExceeded field allowed (.required v))
    | none => some (fieldExceeded field allowed (.bound counterMax))

/-- Checks `value` against an explicit request parameter (`check_parameter`). -/
def checkParameter (name : String) (allowed value : Nat) : Option Failure :=
  if value > allowed then
    some (.resourceLimit (.parameter name) none allowed (.required value))
  else none

/-- Reserves a temporary of cost `cost` (`Context::reserve`). Not a charge
point. A zero reservation succeeds unconditionally without checking limits. -/
def reserve (s : CoreState) (cost : Storage) : Prod (Except Failure Reserved) CoreState :=
  if cost == Storage.zero then
    (.ok { cost := cost }, s)
  else
    match admit s s.framesTotal cost .temporary with
    | .error f => (.error f, s)
    | .ok total => (.ok { cost := cost }, { s with temporaries := total.satSub s.framesTotal })

/-- Releases a reservation (`Context::release`), saturating at zero. -/
def release (s : CoreState) (r : Reserved) : CoreState :=
  { s with temporaries := s.temporaries.satSub r.cost }

/-! ### Sequential charges and polling windows -/

/-- Executes `amounts` in order from `s`, charging the `k`-th amount with
`obs (i + k)` up to the first failure. -/
def chargeAll (obs : Nat -> Observations) : List Nat -> Nat -> CoreState ->
    Prod (Option Failure) CoreState
  | [], _, s => (none, s)
  | a :: rest, i, s =>
    match charge s a (obs i) with
    | (some f, s') => (some f, s')
    | (none, s') => chargeAll obs rest (i + 1) s'

/-- Whether any charge in `l` makes a clock reading (first or second). -/
def readsAny : CoreState -> List (Prod Nat Observations) -> Bool
  | _, [] => false
  | s, (a, o) :: rest =>
    (clockReadings s a o).1 || (clockReadings s a o).2 || readsAny (charge s a o).2 rest

/-- Every charge in `l` observes no cancellation and makes no clock reading. -/
def Unread : CoreState -> List (Prod Nat Observations) -> Prop
  | _, [] => True
  | s, (a, o) :: rest =>
    o.cancelled = false /\ clockReadings s a o = (false, false) /\ Unread (charge s a o).2 rest

/-- Every charge in `l` either observes cancellation or makes no clock reading. -/
def UnreadSkipping : CoreState -> List (Prod Nat Observations) -> Prop
  | _, [] => True
  | s, (a, o) :: rest =>
    (o.cancelled = true \/ (o.cancelled = false /\ clockReadings s a o = (false, false))) /\
      UnreadSkipping (charge s a o).2 rest

/-- Number of charges in `l` that pass the cancellation check. -/
def passing (l : List (Prod Nat Observations)) : Nat :=
  (l.filter fun x => !x.2.cancelled).length

/-- Total work actually charged by a sequence of charges from `s`. -/
def chargedWork : CoreState -> List (Prod Nat Observations) -> Nat
  | _, [] => 0
  | s, (a, o) :: rest =>
    let r := charge s a o
    (if r.1.isNone then a else 0) + chargedWork r.2 rest

end CoreState

/-! ## Abstract charge laws for downstream charging targets

Stated without extracted types so that downstream targets cutting
`Context::charge` (such as prime-field charging paths) can take `ChargeLaws`
as a premise over their own types, while the context-core refinement proves
`ChargeLaws` once for the extracted `Context::charge`. -/

/-- Abstract laws of a `Context::charge` implementation over context type `C`,
result type `R`, and preserved-fields projection `frame : C -> F`.
`step c amount r c'` holds when charging `amount` on `c` returns `(r, c')`. -/
structure ChargeLaws {C R F : Type} (abs : C -> CoreState) (frame : C -> F)
    (reports : R -> Option Failure -> Prop) (setBudget : C -> Nat -> C)
    (readings : C -> Nat -> Observations) (step : C -> Nat -> R -> C -> Prop) : Prop where
  /-- Every returned charge refines `CoreState.charge` under `readings c amount`
  and preserves `frame`. -/
  refines : forall c amount r c', step c amount r c' ->
    reports r (CoreState.charge (abs c) amount (readings c amount)).1 /\
    abs c' = (CoreState.charge (abs c) amount (readings c amount)).2 /\
    frame c' = frame c
  /-- A successful charge succeeds identically under every representable work
  budget at least the work after it, preserving the context under that budget. -/
  budget : forall c amount r c' w, w <= counterMax -> step c amount r c' -> reports r none ->
    (abs c').work <= w -> step (setBudget c w) amount r (setBudget c' w)
  /-- Changing the work budget to one that fits in a `u64` changes only
  `limits.maxWork` in the abstraction. -/
  abs_setBudget : forall c w, w <= counterMax -> abs (setBudget c w) = (abs c).withBudget w

/-- Observations read by a sequential execution of `amounts` starting from `c`,
given the deterministic partial step function `exec : C -> Nat -> Option (Prod R C)`
and per-call `readings`. Entries past a missing step or the list end are unused. -/
def observedSeq {C R : Type} (exec : C -> Nat -> Option (Prod R C))
    (readings : C -> Nat -> Observations) : List Nat -> C -> Nat -> Observations
  | [], _, _ => { cancelled := false, firstReading := false, secondReading := false }
  | a :: _, c, 0 => readings c a
  | a :: rest, c, i + 1 =>
    match exec c a with
    | some (_, c') => observedSeq exec readings rest c' i
    | none => { cancelled := false, firstReading := false, secondReading := false }

end Kalyx.Spec.Context

end
