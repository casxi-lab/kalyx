module

public import Kalyx.Spec.Context.Core

/-!
# Request context: frame-table specification

A2 specification of the frame-table half (`context-budget-frames`) of kalyx's
request context, anchored to `docs/components/context/contract.md` (generic
frame accounting, which is the generic part of CTX-R06, plus CTX-R08 and the
contract's four frame invariants and `mark`/`restore` rules). Entering a nested
operation is no step of this model, since it opens no frame; the frames that
the nested steps open themselves count like any other.

## Two-target boundary (`context-budget-frames`)

This module models the open-frame table as a pure Lean `List FrameEntry`,
without relying on `Vec`/`Box` library models or `Box<dyn Clock>`/`Box<dyn CancelProbe>`.
In proof-target registration, the 15 functions specified here form the
`context-budget-frames` half (13 frame-table functions plus the 2 observer
constructors `Context::new` and `Context::with_observers`):

* 13 frame-table functions: `Context::open_frames`, `Context::frame_cost`,
  `Context::enter_frame`, `Context::push_frame`, `Context::set_frame_cost`,
  `Context::write_frame_cost`, `Context::leave_frame`,
  `Context::truncate_frames`, `Context::mark`, `Context::restore`,
  `Context::frame_count`, `without_frames`, `opened_since`;
* 2 observer constructors: `Context::new`, `Context::with_observers`.

Frozen mutant split for `context-budget-frames` (13 mutants, <= 30):

* frame table (6): `end-frame-clears-all`, `frame-cost-without-outer-frames`,
  `frame-cost-written-before-check`, `frame-cost-written-first`,
  `frame-cap-without-min`, `frame-pushed-with-cost`;
* generic frame accounting and constructors (7): `leave-underflows`,
  `default-starts-with-work`, `command-cap-without-min`, `command-cap-admits-the-cap`,
  `command-depth-checked-before-charge`, `execute-leaves-only-on-success`,
  `execute-runs-rejected-command`.
-/

@[expose] public section

namespace Kalyx.Spec.Context

/-! ## Frame entries, tokens and marks -/

/-- One open frame in the frame table: its recorded cost and its generation
number (`FrameEntry`). -/
structure FrameEntry where
  cost : Storage
  generation : Nat
  deriving DecidableEq, Repr

/-- Token identifying an open frame by its index and generation number
(`Frame`). -/
structure Frame where
  index : Nat
  generation : Nat
  deriving DecidableEq, Repr

/-- Snapshot of open-frame count, next generation number and reserved
temporaries (`Mark`). -/
structure Mark where
  frames : Nat
  generation : Nat
  temporaries : Storage
  deriving DecidableEq, Repr

/-- Exact node total across a list of open frame entries. -/
def frameNodes (fs : List FrameEntry) : Nat :=
  (fs.map fun e => e.cost.nodes).sum

/-- Exact logical byte total across a list of open frame entries. -/
def frameBytes (fs : List FrameEntry) : Nat :=
  (fs.map fun e => e.cost.bytes).sum

/-- Exact aggregate `Storage` cost of a list of open frame entries. -/
def framesSum (fs : List FrameEntry) : Storage :=
  { nodes := frameNodes fs, bytes := frameBytes fs }

/-! ## Full context state and invariants -/

/-- Full abstract state of a `Context`, pairing `CoreState` with the open
frame table (innermost last) and the monotonic count of frames entered so far. -/
structure FullState where
  core : CoreState
  frames : List FrameEntry
  entered : Nat
  deriving DecidableEq, Repr

namespace FullState

/-- The four contract invariants plus the `max_frames` length bound:
1. `core.Valid` (includes invariant 2: `framesTotal + temporaries <= (maxNodes, maxStorageBytes)`);
2. `core.framesTotal = framesSum frames` (invariant 1);
3. `entered <= core.work` (invariant 3);
4. generations strictly increase and are all `< entered` (invariant 4);
5. `frames.length <= core.limits.maxFrames`. -/
def Valid (s : FullState) : Prop :=
  s.core.Valid /\
  s.core.framesTotal = framesSum s.frames /\
  s.entered <= s.core.work /\
  (s.frames.map FrameEntry.generation).Pairwise (fun a b => a < b) /\
  (forall e, List.Mem e s.frames -> e.generation < s.entered) /\
  s.frames.length <= s.core.limits.maxFrames

/-- Initial state created by `Context::new` or `Context::with_observers`
(no deadline, empty frame table, zero entered frames, zero usage). -/
def initial (limits : Limits) (hasDeadline : Bool) : FullState :=
  { core := CoreState.initial limits hasDeadline
    frames := []
    entered := 0 }

/-- Lifts a pure core state transition without altering `frames` or `entered`. -/
def liftCore (f : CoreState -> CoreState) (s : FullState) : FullState :=
  { s with core := f s.core }

/-- Lifts a core operation returning an outcome and a new core state. -/
def liftCoreResult {A : Type} (f : CoreState -> Prod A CoreState) (s : FullState) :
    Prod A FullState :=
  let r := f s.core
  (r.1, { s with core := r.2 })

/-- Number of open frames (`Context::open_frames` / `frame_count`). -/
def openFrames (s : FullState) : Nat :=
  s.frames.length

/-- Cost of `frame`, or `none` when `frame` is stale (`Context::frame_cost`). -/
def frameCost (s : FullState) (f : Frame) : Option Storage :=
  match s.frames[f.index]? with
  | some entry => if entry.generation == f.generation then some entry.cost else none
  | none => none

/-- Opens a zero-cost frame (`Context::enter_frame` + `push_frame`):
polls as a charge of 1 unit, checks `max_work` (with a second clock reading on
failure), then checks `openFrames < max_frames` (without a second clock reading).
Writes `work`, `entered` and pushes the frame only when every check passes. -/
def enterFrame (s : FullState) (o : Observations) : Prod (Except Failure Frame) FullState :=
  if o.cancelled then (.error .cancelled, s)
  else
    let p := CoreState.poll s.core 1 o.firstReading
    if p.hasDeadline && p.expired then (.error .deadlineExceeded, { s with core := p })
    else
      match CoreState.admitWork p 1 o.secondReading with
      | (.error f, p') => (.error f, { s with core := p' })
      | (.ok newWork, p') =>
        let openCount := s.frames.length
        if openCount >= p'.limits.maxFrames then
          let needed := LimitAmount.required (min (openCount + 1) counterMax)
          (.error (fieldExceeded .frames p'.limits.maxFrames needed), { s with core := p' })
        else
          let gen := s.entered
          let entry : FrameEntry := { cost := Storage.zero, generation := gen }
          let core' := { p' with work := newWork }
          let entered' := min (gen + 1) counterMax
          (.ok { index := openCount, generation := gen },
            { core := core', frames := s.frames ++ [entry], entered := entered' })

/-- Records `cost` for `frame` (`Context::set_frame_cost` + `write_frame_cost`):
polls as 1 unit, checks `max_work`; if `frame` is stale, charges 1 unit and
writes nothing; if `frame` is open, checks `(framesTotal - old) + temporaries + cost`
at scope `Frame` (without a second clock reading) before writing `work`, the
frame entry and `framesTotal`. -/
def setFrameCost (s : FullState) (f : Frame) (cost : Storage) (o : Observations) :
    Prod (Option Failure) FullState :=
  if o.cancelled then (some .cancelled, s)
  else
    let p := CoreState.poll s.core 1 o.firstReading
    if p.hasDeadline && p.expired then (some .deadlineExceeded, { s with core := p })
    else
      match CoreState.admitWork p 1 o.secondReading with
      | (.error err, p') => (some err, { s with core := p' })
      | (.ok newWork, p') =>
        match frameCost s f with
        | none => (none, { s with core := { p' with work := newWork } })
        | some old =>
          let others := p'.framesTotal.satSub old
          match CoreState.admit p' others cost .frame with
          | .error err => (some err, { s with core := p' })
          | .ok total =>
            let frames' := s.frames.set f.index { cost := cost, generation := f.generation }
            let core' := { p' with work := newWork, framesTotal := total.satSub p'.temporaries }
            (none, { s with core := core', frames := frames' })

/-- Subtracts the costs of `fs` from index `fromIdx` onward from `total`,
saturating at zero (`without_frames`). -/
def withoutFrames (fs : List FrameEntry) (fromIdx : Nat) (total : Storage) : Storage :=
  (fs.drop fromIdx).foldl (fun acc e => acc.satSub e.cost) total

/-- Closes `frame` and every frame opened after it (`Context::leave_frame` +
`truncate_frames`). Stale tokens close nothing. Never fails or polls. -/
def leaveFrame (s : FullState) (f : Frame) : FullState :=
  match s.frames[f.index]? with
  | some entry =>
    if entry.generation == f.generation then
      let rest := withoutFrames s.frames f.index s.core.framesTotal
      { s with core := { s.core with framesTotal := rest }, frames := s.frames.take f.index }
    else s
  | none => s

/-- Takes a mark of open frames, next generation and temporaries (`Context::mark`).
Never fails, charges or polls. -/
def mark (s : FullState) : Mark :=
  { frames := s.frames.length
    generation := s.entered
    temporaries := s.core.temporaries }

/-- Helper scanning downward from `k` for the first frame with generation
at least `generation`. -/
def openedSinceAux (fs : List FrameEntry) (generation : Nat) : Nat -> Nat
  | 0 => 0
  | k + 1 =>
    match fs[k]? with
    | some e => if e.generation < generation then k + 1 else openedSinceAux fs generation k
    | none => openedSinceAux fs generation k

/-- Index of the first frame opened at or after `generation`, scanning downward
from `min count fs.length` (`opened_since`). -/
def openedSince (fs : List FrameEntry) (count generation : Nat) : Nat :=
  openedSinceAux fs generation (min count fs.length)

/-- Predicate stating that a mark's recorded frame count is at least the number
of currently open frames with generation below `m.generation` (true for every
mark taken from `s` or an earlier state of `s`). -/
def MarkConsistent (s : FullState) (m : Mark) : Prop :=
  (s.frames.takeWhile fun e => e.generation < m.generation).length <= m.frames

/-- Restores `s` to `m` (`Context::restore`): closes every frame opened since
`m` (from `openedSince` onward) and lowers each component of `temporaries` to
at most `m.temporaries`. Leaves `entered`, `work`, `output` and polling state
unchanged. Never fails or polls. -/
def restore (s : FullState) (m : Mark) : FullState :=
  let fromIdx := openedSince s.frames m.frames m.generation
  let rest := withoutFrames s.frames fromIdx s.core.framesTotal
  { s with
    core :=
      { s.core with
        framesTotal := rest
        temporaries := Storage.lower s.core.temporaries m.temporaries }
    frames := s.frames.take fromIdx }

end FullState

end Kalyx.Spec.Context

end
