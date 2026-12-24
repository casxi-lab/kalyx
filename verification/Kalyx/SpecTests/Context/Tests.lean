module

public meta import Kalyx.Spec.Context.Frames

/-!
# Specification tests for the request context

Executable `#guard` checks over `Kalyx.Spec.Context.Core` and
`Kalyx.Spec.Context.Frames`, exercising positive and negative scenarios across
CTX-R01 to CTX-R04, CTX-R07 and CTX-R08 and the frame accounting: rewritten
CTX-R03 polling and `overrunBound`, `chargeOutput`, no-hidden-caps limit
checks, scopes and priorities, temporary reservations, non-innermost frame
costs, stale generation tokens, and `mark`/`restore` edge cases.
-/

namespace Kalyx.SpecTests.Context

open Kalyx.Spec.Context

private meta instance [BEq E] [BEq A] : BEq (Except E A) where
  beq
    | .ok a, .ok b => a == b
    | .error e1, .error e2 => e1 == e2
    | _, _ => false

private meta def calm : Observations :=
  { cancelled := false, firstReading := false, secondReading := false }

private meta def secondExpiredObs : Observations :=
  { cancelled := false, firstReading := false, secondReading := true }

private meta def smallLimits : Limits :=
  { maxWork := 10
    maxInputBytes := 16
    maxOutputBytes := 6
    maxDepth := 4
    maxNodes := 5
    maxStorageBytes := 20
    maxIntegerBits := 8
    maxExponent := 8
    maxFrames := 2 }

/-! ## Overrun bound and default limits -/

#guard overrunBound 0 == 4032
#guard overrunBound 64 == 4032
#guard overrunBound 4032 == 4032
#guard overrunBound 50000 == 50000
#guard Limits.default.maxWork == 100000
#guard Limits.default.maxInputBytes == 65536
#guard Limits.default.maxOutputBytes == 65536
#guard Limits.default.maxDepth == 128
#guard Limits.default.maxNodes == 8192
#guard Limits.default.maxStorageBytes == 262144
#guard Limits.default.maxIntegerBits == 4096
#guard Limits.default.maxExponent == 4096
#guard Limits.default.maxFrames == 32

/-! ## CTX-R01 and CTX-R02: work charging and failure priority -/

-- Positive: charges accumulate exactly to max_work.
#guard
  let s0 := CoreState.initial smallLimits false
  let (r1, s1) := CoreState.charge s0 4 calm
  let (r2, s2) := CoreState.charge s1 6 calm
  r1 == none && r2 == none && s2.work == 10

-- Negative: failed charge leaves work unchanged; u64 overflow reports Bound(u64::MAX).
#guard
  let s0 := CoreState.initial smallLimits false
  let (_, s1) := CoreState.charge s0 8 calm
  let (r2, s2) := CoreState.charge s1 3 calm
  let (r3, s3) := CoreState.charge s1 counterMax calm
  r2 == some (fieldExceeded .work 10 (.required 11)) && s2.work == 8 &&
  r3 == some (fieldExceeded .work 10 (.bound counterMax)) && s3.work == 8

-- Priority: cancellation beats expiry and exhaustion; second reading beats work limit.
#guard
  let s0 := CoreState.initial smallLimits true
  let (_, s1) := CoreState.charge s0 0 calm
  let (rc, sc) := CoreState.charge s1 100 { cancelled := true, firstReading := true, secondReading := true }
  let (re, se) := CoreState.charge s1 11 secondExpiredObs
  let (rf, sf) := CoreState.charge se 1 calm
  rc == some .cancelled && sc == s1 &&
  re == some .deadlineExceeded && se.expired == true && se.work == 0 && se.credit == 62 &&
  rf == some .deadlineExceeded && sf == se &&
  -- withDeadline clears observed expiry and forces next charge to read the clock.
  let sr := CoreState.withDeadline se
  sr.expired == false && sr.credit == 0 && CoreState.readsClock sr 1 == true &&
  (CoreState.charge sr 1 calm).1 == none && (CoreState.charge sr 1 calm).2.work == 1

/-! ## Rewritten CTX-R03: large charge resets credit to 0; 63 small charges unread -/

#guard
  let bigLimits := { smallLimits with maxWork := 10000 }
  let s0 := CoreState.initial bigLimits true
  -- First small reading leaves credit = 63.
  let (_, s1) := CoreState.charge s0 1 calm
  -- Large charge (>= 64) reads immediately and leaves credit = 0 so next charge reads too.
  let (_, sLarge) := CoreState.charge s1 64 calm
  -- 63 small charges after s1 make no clock reading; the 64th reads the clock.
  let unread63 := List.replicate 63 (1, calm)
  s1.credit == 63 &&
  CoreState.readsClock s1 64 == true &&
  sLarge.credit == 0 &&
  CoreState.readsClock sLarge 1 == true &&
  CoreState.readsAny s1 unread63 == false &&
  CoreState.readsAny s1 (unread63 ++ [(1, calm)]) == true

/-! ## Bounded output: max_output_bytes checked before max_work, no second reading -/

#guard
  let s0 := CoreState.initial smallLimits true
  let (_, s1) := CoreState.charge s0 0 calm
  -- Output limit is 6, work limit is 10: 7 bytes exceeds output limit without consulting secondReading.
  let (r1, s2) := CoreState.chargeOutput s1 7 secondExpiredObs
  -- Within output limit (5 <= 6) and work limit (5 <= 10): both update together.
  let (r2, s3) := CoreState.chargeOutput s1 5 calm
  -- Next 1 byte fits output (6 <= 6), then 5 more work (already at 5) fits; 1 more output fails.
  let (r3, s4) := CoreState.chargeOutput s3 2 calm
  r1 == some (fieldExceeded .outputBytes 6 (.required 7)) && s2.expired == false &&
    s2.work == 0 && s2.output == 0 &&
  r2 == none && s3.work == 5 && s3.output == 5 &&
  r3 == some (fieldExceeded .outputBytes 6 (.required 7)) && s4.work == 5 && s4.output == 5 &&
  -- Output fits (4 <= 6) but work overflows (8 + 4 > 10): second clock reading takes precedence.
  let (_, sw8) := CoreState.charge s1 8 calm
  let (r4, s5) := CoreState.chargeOutput sw8 4 secondExpiredObs
  -- u64 output overflow reports Bound(u64::MAX) without reading clock.
  let (r5, s6) := CoreState.chargeOutput s3 counterMax secondExpiredObs
  r4 == some .deadlineExceeded && s5.expired == true && s5.work == 8 && s5.output == 0 &&
  r5 == some (fieldExceeded .outputBytes 6 (.bound counterMax)) && s6.expired == false && s6.output == 5

/-! ## CTX-R07, no hidden caps, scopes and reservations -/

#guard
  let wideLimits :=
    { smallLimits with maxDepth := 257, maxFrames := 257, maxIntegerBits := 2 ^ 40, maxExponent := 2 ^ 40 }
  let sw := CoreState.initial wideLimits false
  CoreState.check sw .depth 257 == none &&
  CoreState.check sw .depth 258 == some (fieldExceeded .depth 257 (.required 258)) &&
  CoreState.check sw .integerBits (2 ^ 40) == none &&
  CoreState.check sw .integerBits (2 ^ 40 + 1) == some (fieldExceeded .integerBits (2 ^ 40) (.required (2 ^ 40 + 1))) &&
  CoreState.checkWidth sw .exponent 100 (some 100) == none &&
  CoreState.checkWidth sw .exponent 100 (some 101) == some (fieldExceeded .exponent 100 (.required 101)) &&
  CoreState.checkWidth sw .nodes 1 (some 5) == none &&
  CoreState.checkBound sw .nodes none == some (retainedExceeded false 5 (.bound counterMax) .value) &&
  CoreState.checkBound sw .storageBytes none == some (retainedExceeded true 20 (.bound counterMax) .value) &&
  CoreState.checkBound sw .work none == some (fieldExceeded .work 10 (.bound counterMax)) &&
  CoreState.checkWidth sw .exponent 100 none == some (fieldExceeded .exponent 100 (.bound counterMax)) &&
  CoreState.check sw .nodes 6 == some (retainedExceeded false 5 (.required 6) .value) &&
  CoreState.check sw .storageBytes 21 == some (retainedExceeded true 20 (.required 21) .value) &&
  CoreState.checkParameter "rows" 4 5 == some (.resourceLimit (.parameter "rows") none 4 (.required 5))

-- Nodes takes priority over StorageBytes; zero reservation bypasses checks; reserve/release roundtrips.
#guard
  let s0 := CoreState.initial smallLimits false
  let bothOver := CoreState.checkStorage s0 { nodes := 6, bytes := 25 } .value
  let (rz, sz) := CoreState.reserve s0 Storage.zero
  let (r1, s1) := CoreState.reserve s0 { nodes := 3, bytes := 12 }
  let (r2, s2) := CoreState.reserve s1 { nodes := 3, bytes := 1 }
  let (r3, s3) := CoreState.reserve s1 { nodes := 1, bytes := 9 }
  bothOver == some (retainedExceeded false 5 (.required 6) .value) &&
  rz == .ok { cost := Storage.zero } && sz == s0 &&
  r1 == .ok { cost := { nodes := 3, bytes := 12 } } && s1.retained == { nodes := 3, bytes := 12 } &&
  r2 == .error (retainedExceeded false 5 (.required 6) .temporary) && s2 == s1 &&
  r3 == .error (retainedExceeded true 20 (.required 21) .temporary) && s3 == s1 &&
  CoreState.release s1 { cost := { nodes := 3, bytes := 12 } } == s0

/-! ## Frame-table half: enter, non-innermost cost, stale tokens, leave, mark/restore -/

-- Check-then-write: rejected frame or frame cost charges NO work.
#guard
  let s0 := FullState.initial smallLimits false
  let (rf1, s1) := s0.enterFrame calm
  let (rf2, s2) := s1.enterFrame calm
  let (rf3, s3) := s2.enterFrame calm
  match rf1, rf2 with
  | .ok f1, .ok f2 =>
    -- Rejected 3rd frame (max_frames = 2) charges no work.
    let rejectFrameOk :=
      rf3 == .error (fieldExceeded .frames 2 (.required 3)) && s3.core.work == 2 && s3.openFrames == 2
    -- Set cost on outer (non-innermost!) frame f1, then reject overflowing cost on f2 without charging.
    let (rc1, s4) := s2.setFrameCost f1 { nodes := 3, bytes := 10 } calm
    let (rc2, s5) := s4.setFrameCost f2 { nodes := 3, bytes := 1 } calm
    let setCostOk :=
      rc1 == none && s4.core.work == 3 && s4.frameCost f1 == some { nodes := 3, bytes := 10 } &&
      rc2 == some (retainedExceeded false 5 (.required 6) .frame) && s5.core.work == 3 &&
        s5.core.framesTotal == { nodes := 3, bytes := 10 }
    -- Closing outer frame f1 also closes inner frame f2; reopening reuses index 0 with generation 2,
    -- leaving f1 stale; setting cost on stale f1 charges 1 unit and writes nothing.
    let s6 := s4.leaveFrame f1
    let (rf4, s7) := s6.enterFrame calm
    let (rcStale, s8) := s7.setFrameCost f1 { nodes := 1, bytes := 1 } calm
    let leaveAndStaleOk :=
      s6.openFrames == 0 && s6.core.framesTotal == Storage.zero && s6.frameCost f2 == none &&
      rf4 == .ok { index := 0, generation := 2 } && s7.frameCost f1 == none &&
      rcStale == none && s8.core.work == s7.core.work + 1 && s8.core.framesTotal == Storage.zero
    -- Own-limit failures on enterFrame and setFrameCost do not consult secondReading.
    let sd0 := FullState.initial smallLimits true
    let (_, sd1) := sd0.liftCoreResult (fun c => CoreState.charge c 0 calm)
    let (df1, sd2) := sd1.enterFrame calm
    let (df2, sd3) := sd2.enterFrame calm
    let (df3, sd4) := sd3.enterFrame secondExpiredObs
    let ownLimitNoReadOk := match df1, df2 with
      | .ok a1, .ok _ =>
        let (dc1, sd5) := sd3.setFrameCost a1 { nodes := 6, bytes := 0 } secondExpiredObs
        df3 == .error (fieldExceeded .frames 2 (.required 3)) && sd4.core.expired == false &&
        dc1 == some (retainedExceeded false 5 (.required 6) .frame) && sd5.core.expired == false
      | _, _ => false
    rejectFrameOk && setCostOk && leaveAndStaleOk && ownLimitNoReadOk
  | _, _ => false

-- Mark and restore: clean restore, reopened frame below mark count, crossing marks, double restore.
#guard
  let s0 := FullState.initial { smallLimits with maxWork := 50, maxFrames := 5, maxNodes := 20, maxStorageBytes := 100 } false
  let (_, s1) := s0.liftCoreResult (fun c => CoreState.reserve c { nodes := 1, bytes := 8 })
  let (rfOuter, s2) := s1.enterFrame calm
  match rfOuter with
  | .ok fOuter =>
    let (_, s3) := s2.setFrameCost fOuter { nodes := 2, bytes := 10 } calm
    let m1 := s3.mark
    let (rfInner, s4) := s3.enterFrame calm
    let (_, s5) := s4.liftCoreResult (fun c => CoreState.reserve c { nodes := 2, bytes := 6 })
    let m2 := s5.mark
    -- Close fOuter (drops below m1.frames = 1), reopen a new frame at index 0 with generation 2 >= m1.generation (1).
    let s6 := s5.leaveFrame fOuter
    let (rfReopened, s7) := s6.enterFrame calm
    let (_, s8) := s7.setFrameCost (match rfReopened with | .ok f => f | .error _ => fOuter) { nodes := 4, bytes := 12 } calm
    -- Restore m1: closes the reopened frame at index 0 (generation 2 >= 1) and lowers temporaries to (1, 8).
    let s9 := s8.restore m1
    -- Double restore is idempotent; crossing restore of m2 after m1 never raises temporaries.
    let s10 := s9.restore m1
    let s11 := s9.restore m2
    let workBefore := s8.core.work
    -- Mark and restore work identically even after an observed expiry (never fails, keeps expired).
    let sExp := { s8 with core := { s8.core with hasDeadline := true, expired := true } }
    let sExpRestored := sExp.restore m1
    s9.openFrames == 0 &&
    s9.core.framesTotal == Storage.zero &&
    s9.core.temporaries == { nodes := 1, bytes := 8 } &&
    s9.core.work == workBefore &&
    s9.entered == s8.entered &&
    s10 == s9 &&
    s11.core.temporaries == { nodes := 1, bytes := 8 } &&
    sExpRestored.core.expired == true &&
    sExpRestored.openFrames == 0 &&
    sExpRestored.core.temporaries == { nodes := 1, bytes := 8 } &&
    (match rfInner with | .ok fInner => s9.frameCost fInner == none | .error _ => false)
  | .error _ => false

end Kalyx.SpecTests.Context
