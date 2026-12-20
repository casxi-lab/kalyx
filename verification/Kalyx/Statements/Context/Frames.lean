module

public import Kalyx.Spec.Context.Frames

/-!
# Statements about the request-context frame table

Registered A2 statements for the frame-table half (`context-budget-frames`)
of the request context (`Kalyx.Spec.Context.Frames`), anchored to
`docs/components/context/contract.md`:

* `FrameEnterAndLimits`: check-then-write frame opening, exact `max_frames`
  bound with no hidden cap, generation assignment, and failure non-charging.
* `FrameCostAndStaleTokens`: check-then-write frame cost replacement for any
  open frame (not only innermost), stale-token charging without mutation, and
  `ScopeValid` on failures.
* `FrameLeaveAndTruncation`: closing a frame and every frame opened after it,
  stale-token no-op, and permanent staleness via generation numbers.
* `MarkAndRestoreSemantics`: zero-charge/zero-poll `mark` and `restore`,
  idempotent temporaries lowering, exact closure of frames opened since the
  mark, and clean-scope restoration of `retained` and `openFrames`.
* `FrameInvariantsPreserved`: `FullState.initial` and every lifted core and
  frame operation preserve all four contract invariants plus
  `frames.length <= maxFrames`.

All statements operate on the pure Lean `List FrameEntry` model with zero
references to `Vec`/`Box` library models or `Box<dyn Clock>`/`Box<dyn CancelProbe>`.
-/

@[expose] public section

namespace Kalyx.Statements.Context

open Kalyx.Spec.Context

/-! ## Frame entry, cost recording and closure -/

/-- `enter_frame`: cancellation comes first; any failure leaves `work`,
`frames` and `entered` unchanged (a rejected frame is not charged work) and
reports a scope-valid failure; a frame is opened iff the 1-unit work check
passes and `openFrames < maxFrames` (no hidden cap); and an admitted frame
starts at zero cost with generation `s.entered`. -/
def FrameEnterAndLimits : Prop :=
  (forall (s : FullState) (o : Observations),
    o.cancelled = true -> FullState.enterFrame s o = (.error .cancelled, s)) /\
  (forall (s : FullState) (o : Observations) (err : Failure) (s' : FullState),
    FullState.enterFrame s o = (.error err, s') ->
    s'.core.work = s.core.work /\
    s'.frames = s.frames /\
    s'.entered = s.entered /\
    err.ScopeValid) /\
  (forall (s : FullState) (o : Observations),
    (FullState.enterFrame s o).1.isOk = true <->
      (CoreState.charge s.core 1 o).1 = none /\ s.frames.length < s.core.limits.maxFrames) /\
  (forall (s : FullState) (o : Observations),
    (CoreState.charge s.core 1 o).1 = none -> s.core.limits.maxFrames <= s.frames.length ->
    FullState.enterFrame s o =
      (.error (fieldExceeded .frames s.core.limits.maxFrames
        (.required (min (s.frames.length + 1) counterMax))),
        { s with core := CoreState.poll s.core 1 o.firstReading })) /\
  (forall (s : FullState) (o : Observations) (f : Frame) (s' : FullState),
    FullState.enterFrame s o = (.ok f, s') ->
    f = { index := s.frames.length, generation := s.entered } /\
    s'.core.work = s.core.work + 1 /\
    s'.entered = min (s.entered + 1) counterMax /\
    (s.Valid -> s'.entered = s.entered + 1) /\
    s'.frames = s.frames ++ [{ cost := Storage.zero, generation := s.entered }] /\
    s'.openFrames = s.openFrames + 1 /\
    s'.openFrames <= s.core.limits.maxFrames /\
    s'.frameCost f = some Storage.zero)

/-- `set_frame_cost`: cancellation comes first; any failure leaves `work`,
`frames` and `framesTotal` unchanged (a rejected cost is not charged work) and
reports a scope-valid failure; a stale token charges 1 unit and writes nothing;
and an open frame (at any index, not only the innermost) is updated iff the
1-unit work check and `admit` at scope `Frame` pass, preserving every other
open frame entry and maintaining `framesTotal = framesSum frames`. -/
def FrameCostAndStaleTokens : Prop :=
  (forall (s : FullState) (f : Frame) (cost : Storage) (o : Observations),
    o.cancelled = true -> FullState.setFrameCost s f cost o = (some .cancelled, s)) /\
  (forall (s : FullState) (f : Frame) (cost : Storage) (o : Observations)
    (err : Failure) (s' : FullState),
    FullState.setFrameCost s f cost o = (some err, s') ->
    s'.core.work = s.core.work /\
    s'.frames = s.frames /\
    s'.core.framesTotal = s.core.framesTotal /\
    err.ScopeValid) /\
  (forall (s : FullState) (f : Frame) (cost : Storage) (o : Observations),
    (CoreState.charge s.core 1 o).1 = none -> s.frameCost f = none ->
    FullState.setFrameCost s f cost o =
      (none, { s with core := (CoreState.charge s.core 1 o).2 })) /\
  (forall (s : FullState) (f : Frame) (old cost : Storage) (o : Observations),
    (CoreState.charge s.core 1 o).1 = none -> s.frameCost f = some old ->
    ((FullState.setFrameCost s f cost o).1 = none <->
      (CoreState.admit s.core (s.core.framesTotal.satSub old) cost .frame).isOk = true) /\
    (forall err, CoreState.admit s.core (s.core.framesTotal.satSub old) cost .frame = .error err ->
      FullState.setFrameCost s f cost o =
        (some err, { s with core := CoreState.poll s.core 1 o.firstReading })) /\
    (forall s', FullState.setFrameCost s f cost o = (none, s') ->
      s'.core.work = s.core.work + 1 /\
      s'.frameCost f = some cost /\
      s'.frames.length = s.frames.length /\
      (forall j, j != f.index -> s'.frames[j]? = s.frames[j]?) /\
      (s.Valid -> s'.core.framesTotal = framesSum s'.frames)))

/-- `leave_frame`: never changes `work`, `output`, polling state,
`temporaries`, `entered` or `limits`; is a no-op on a stale token; on an open
frame truncates the table to `f.index`, makes `f` stale, and updates
`framesTotal` to `framesSum`; and after closing `f`, opening a new frame gives
a strictly larger generation so `f` stays stale even at the same index. -/
def FrameLeaveAndTruncation : Prop :=
  (forall (s : FullState) (f : Frame),
    (s.leaveFrame f).core.limits = s.core.limits /\
    (s.leaveFrame f).core.work = s.core.work /\
    (s.leaveFrame f).core.output = s.core.output /\
    (s.leaveFrame f).core.hasDeadline = s.core.hasDeadline /\
    (s.leaveFrame f).core.expired = s.core.expired /\
    (s.leaveFrame f).core.credit = s.core.credit /\
    (s.leaveFrame f).core.temporaries = s.core.temporaries /\
    (s.leaveFrame f).entered = s.entered) /\
  (forall (s : FullState) (f : Frame),
    s.frameCost f = none -> s.leaveFrame f = s) /\
  (forall (s : FullState) (f : Frame) (old : Storage),
    s.frameCost f = some old ->
    (s.leaveFrame f).frames = s.frames.take f.index /\
    (s.leaveFrame f).frameCost f = none /\
    (s.Valid -> (s.leaveFrame f).core.framesTotal = framesSum (s.leaveFrame f).frames)) /\
  (forall (s : FullState) (f f' : Frame) (old : Storage) (o : Observations) (s2 : FullState),
    s.Valid -> s.frameCost f = some old ->
    FullState.enterFrame (s.leaveFrame f) o = (.ok f', s2) ->
    f.generation < f'.generation /\ s2.frameCost f = none)

/-! ## Marks, restoration and full invariants -/

/-- `mark` and `restore`: `restore` charges and polls nothing (preserving
`limits`, `work`, `output`, `hasDeadline`, `expired`, `credit` and `entered`),
lowers each component of `temporaries` to `min current mark.temporaries`
without ever raising it, and is idempotent (`(s.restore m).restore m = s.restore m`);
on a valid state with a consistent mark, `restore` keeps exactly the frames
with generation below `m.generation`, makes every frame issued since `m`
permanently stale, and preserves `framesTotal = framesSum frames`; and under
clean nesting, `openFrames`, `framesTotal`, `temporaries` and `retained` return
to their values at the mark. -/
def MarkAndRestoreSemantics : Prop :=
  (forall (s : FullState) (m : Mark),
    (s.restore m).core.limits = s.core.limits /\
    (s.restore m).core.work = s.core.work /\
    (s.restore m).core.output = s.core.output /\
    (s.restore m).core.hasDeadline = s.core.hasDeadline /\
    (s.restore m).core.expired = s.core.expired /\
    (s.restore m).core.credit = s.core.credit /\
    (s.restore m).entered = s.entered /\
    (s.restore m).core.temporaries = Storage.lower s.core.temporaries m.temporaries /\
    (s.restore m).restore m = s.restore m) /\
  (forall (s : FullState) (m : Mark),
    s.Valid -> s.MarkConsistent m ->
    (s.restore m).frames = s.frames.takeWhile (fun e => e.generation < m.generation) /\
    (forall e, List.Mem e (s.restore m).frames -> e.generation < m.generation) /\
    (forall f : Frame, m.generation <= f.generation -> (s.restore m).frameCost f = none) /\
    (s.restore m).core.framesTotal = framesSum (s.restore m).frames) /\
  (forall (s0 s1 : FullState) (extra : List FrameEntry),
    s0.Valid -> s1.Valid ->
    let m := s0.mark
    s1.frames = s0.frames ++ extra ->
    (forall e, List.Mem e extra -> m.generation <= e.generation) ->
    m.temporaries.nodes <= s1.core.temporaries.nodes ->
    m.temporaries.bytes <= s1.core.temporaries.bytes ->
    (s1.restore m).frames = s0.frames /\
    (s1.restore m).openFrames = s0.openFrames /\
    (s1.restore m).core.framesTotal = s0.core.framesTotal /\
    (s1.restore m).core.temporaries = s0.core.temporaries /\
    (s1.restore m).core.retained = s0.core.retained)

/-- Full invariant preservation: `FullState.initial` satisfies `FullState.Valid`
for every bounded `Limits`, and every lifted core operation and frame-table
operation preserves `FullState.Valid`. -/
def FrameInvariantsPreserved : Prop :=
  (forall (limits : Limits) (hasDeadline : Bool),
    limits.Bounded -> (FullState.initial limits hasDeadline).Valid) /\
  (forall (s : FullState) (amount : Nat) (o : Observations) (cost : Storage)
    (r : Reserved) (f : Frame) (m : Mark),
    s.Valid ->
    (s.liftCore CoreState.withDeadline).Valid /\
    (s.liftCore CoreState.withTimeout).Valid /\
    (s.liftCoreResult (fun c => CoreState.charge c amount o)).2.Valid /\
    (s.liftCoreResult (fun c => CoreState.chargeOutput c amount o)).2.Valid /\
    (s.liftCoreResult (fun c => CoreState.reserve c cost)).2.Valid /\
    (s.liftCore (fun c => CoreState.release c r)).Valid /\
    (s.enterFrame o).2.Valid /\
    (s.setFrameCost f cost o).2.Valid /\
    (s.leaveFrame f).Valid /\
    (s.restore m).Valid)

end Kalyx.Statements.Context

end
