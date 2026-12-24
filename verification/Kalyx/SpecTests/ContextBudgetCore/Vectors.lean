module

public import Kalyx.Statements.ContextBudgetCore.VectorWitnesses
public meta import Kalyx.Statements.ContextBudgetCore.VectorWitnesses
public meta import Kalyx.Statements.ContextBudgetCore.Refinement

/-!
# Accounting core of the request context: the frozen vectors, run

The 44 vectors of `Kalyx.Statements.ContextBudgetCore.VectorWitnesses`, checked when this
module is built, so that they are checked whether `ContextVectorWitnesses` is proved yet or
not. The tables are taken from there, and the vectors outside a table are written out again.
`overrun_bound` and `lower` run through the extracted functions and through those of the
specification. The others take a context, whose handles have no value that can be written
out, or build a message, so they run through the specification only. The last section
compares the names of the representation, constructor by constructor and field by field.
-/

namespace Kalyx.SpecTests.ContextBudgetCore.Vectors

open Aeneas.Std hiding Error
open KalyxGen.ContextBudgetCore
open Kalyx.Spec.Context
open Kalyx.Statements.ContextBudgetCore
open Kalyx.Statements.ContextBudgetCore.Vectors

private meta instance [BEq E] [BEq A] : BEq (Except E A) where
  beq
    | .ok a, .ok b => a == b
    | .error e1, .error e2 => e1 == e2
    | _, _ => false

-- 4 for `overrun_bound`; 8 for the deadline, the two runs of polls, a parameter, a storage
-- check, the release, the minimum and the timeout.
#guard 4 + charges.length + outputs.length + checks.length + widths.length + bounds.length +
  reservations.length + 8 == 44

/-! ## On the extracted functions -/

#guard [(0#u64, 4032), (64#u64, 4032), (4032#u64, 4032), (50000#u64, 50000)].all fun v =>
  (returned (context.overrun_bound v.1)).map (fun n => n.val) == some v.2
#guard (returned (context.lower { nodes := 4#u64, bytes := 12#u64 }
  { nodes := 1#u64, bytes := 20#u64 })).map storageOf == some { nodes := 1, bytes := 12 }

/-! ## On the specification -/

/-- The clock readings that the table lists are the ones that the call makes: the polling
reading, and the second one if work is what does not fit. -/
private meta def lists (v : ChargeCase) (schedule : Prod Bool Bool) : Bool :=
  v.reads == (if schedule.1 then [v.observed.firstReading] else []) ++
    (if schedule.2 then [v.observed.secondReading] else [])

#guard charges.all fun v =>
  CoreState.charge v.before v.amount.val v.observed == (v.failure, v.after) &&
    lists v (CoreState.clockReadings v.before v.amount.val v.observed)
#guard outputs.all fun v =>
  CoreState.chargeOutput v.before v.amount.val v.observed == (v.failure, v.after) &&
    lists v (outputReadings v.before v.amount.val v.observed)
#guard checks.all fun v =>
  CoreState.check (idle wide) (limitFieldOf v.1) v.2.1.val == v.2.2
#guard widths.all fun v =>
  CoreState.checkWidth (idle wide) (limitFieldOf v.1) v.2.1.val (v.2.2.1.map fun n => n.val) ==
    v.2.2.2
#guard bounds.all fun v => CoreState.checkBound (idle wide) (limitFieldOf v.1) none == some v.2
#guard reservations.all fun v =>
  CoreState.reserve v.1 (storageOf v.2.1) == (v.2.2.1, v.2.2.2)

-- 1 to 4, 12, 16, 17, 36, 37, 39, 42, 43 and 44.
#guard [(0, 4032), (64, 4032), (4032, 4032), (50000, 50000)].all fun v => overrunBound v.1 == v.2
#guard CoreState.withDeadline passed == { timed small with credit := 0 }
#guard (List.range 63).foldl (fun s _ => if CoreState.readsClock s 1 then passed
  else CoreState.poll s 1 true) (timed large) == { timed large with credit := 0 }
#guard CoreState.readsClock { timed large with credit := 0 } 1 &&
  CoreState.poll { timed large with credit := 0 } 1 false == timed large
#guard CoreState.checkParameter "rows" 4 5 ==
  some (.resourceLimit (.parameter "rows") none 4 (.required 5))
#guard CoreState.checkStorage (idle small) { nodes := 6, bytes := 25 } .value ==
  some (retainedExceeded false 5 (.required 6) .value)
#guard held.retained == { nodes := 3, bytes := 12 }
#guard CoreState.release held { cost := { nodes := 3, bytes := 12 } } == idle small
#guard Storage.lower { nodes := 4, bytes := 12 } { nodes := 1, bytes := 20 } ==
  { nodes := 1, bytes := 12 }
#guard CoreState.timeoutDeadline 18446744073709551614 5 == 18446744073709551615 &&
  CoreState.withTimeout (idle small) == { timed small with credit := 0 }

/-! ## Rules that no vector separates -/

-- The polling reading of a small charge finds the deadline passed.
#guard CoreState.charge { timed small with credit := 0 } 1 { calm with firstReading := true } ==
  (some .deadlineExceeded, { timed small with expired := true })
-- Output that reaches its limit exactly.
#guard CoreState.chargeOutput (timed small) 6 calm ==
  (none, { timed small with work := 6, output := 6, credit := 62 })
-- The open frames count, and an outer reservation is kept by a further one and by a release.
#guard CoreState.checkStorage { idle small with framesTotal := { nodes := 3, bytes := 0 } }
  { nodes := 3, bytes := 0 } .value == some (retainedExceeded false 5 (.required 6) .value)
#guard (CoreState.reserve held { nodes := 1, bytes := 2 }).2 ==
  { held with temporaries := { nodes := 4, bytes := 14 } }
#guard CoreState.release { held with temporaries := { nodes := 4, bytes := 14 } }
  { cost := { nodes := 1, bytes := 2 } } == held
-- Either of the two sums that does not fit in a `u64`.
#guard CoreState.fit counterMax 1 0 5 == .over (.bound counterMax)
#guard CoreState.fit 0 1 counterMax 5 == .over (.bound counterMax)
-- A zero reservation is not checked, also where the retained total is over the limits.
#guard (CoreState.reserve { held with temporaries := { nodes := 6, bytes := 21 } }
  Storage.zero).2 == { held with temporaries := { nodes := 6, bytes := 21 } }

/-! ## Each name stands for the one written like it

A representation that exchanges two constructors, or two fields of the limits, loses
nothing, so `ContextAbstractionFaithful` allows it, and a vector finds it only in the names
that it meets. The checks below list every constructor of the types that the representation
translates and compare each with the one of the specification written out for it. Where the
two names differ, the one of the code begins with a capital letter or has underscores, but
for `hasDeadline`, which says whether `deadline` is set. -/

/-- The values `code` stand under `of` for the values `spec`, in that order. -/
private meta def named {A B : Type} [BEq B] (of : A -> B) (code : List A) (spec : List B) : Bool :=
  code.map of == spec

-- The 9 fields of the limits, by name and as the fields of a record.
#guard named limitFieldOf
  [.Work, .InputBytes, .OutputBytes, .Depth, .Nodes, .StorageBytes, .IntegerBits, .Exponent,
    .Frames]
  [.work, .inputBytes, .outputBytes, .depth, .nodes, .storageBytes, .integerBits, .exponent,
    .frames]
#guard limitsOf
  { max_work := 1#u64, max_input_bytes := 2#u64, max_output_bytes := 3#u64, max_depth := 4#u64
    max_nodes := 5#u64, max_storage_bytes := 6#u64, max_integer_bits := 7#u64
    max_exponent := 8#u64, max_frames := 9#u64 } ==
  { maxWork := 1, maxInputBytes := 2, maxOutputBytes := 3, maxDepth := 4, maxNodes := 5
    maxStorageBytes := 6, maxIntegerBits := 7, maxExponent := 8, maxFrames := 9 }

-- The 2 forms of a limit, the 3 scopes, the 3 forms of an amount, the 2 results of the check
-- of a retained total and the 2 totals.
#guard named limitIdOf [.Field .Depth, .Parameter "terms"] [.field .depth, .parameter "terms"]
#guard named limitScopeOf [.Value, .Frame, .Temporary] [.value, .frame, .temporary]
#guard named limitAmountOf [.Used 1#u64, .Required 2#u64, .Bound 3#u64]
  [.used 1, .required 2, .bound 3]
#guard named fitOf [.Within 1#u64, .Over (.Bound 2#u64)] [.within 1, .over (.bound 2)]
#guard named measuresBytes [.Nodes, .StorageBytes] [false, true]

-- The 4 causes of an error, of which a fault is no request failure, and the parts of an
-- exceeded limit.
private meta def exceeded : error.LimitExceeded :=
  { id := .Field .Exponent, scope := some .Frame, allowed := 1#u64, amount := .Used 2#u64 }
#guard named (fun cause => failureOf
    { cause := cause, span := none, message := "", frames := Slice.new _ })
  [.ResourceLimit exceeded, .Cancelled, .DeadlineExceeded, .Fault .Internal]
  [some (.resourceLimit (.field .exponent) (some .frame) 1 (.used 2)), some .cancelled,
    some .deadlineExceeded, none]

-- The parts of a storage cost and of a reservation.
#guard storageOf { nodes := 1#u64, bytes := 2#u64 } == { nodes := 1, bytes := 2 }
#guard reservedOf { cost := { nodes := 1#u64, bytes := 2#u64 } } ==
  { cost := { nodes := 1, bytes := 2 } }

-- The 8 fields of the state. No context can be written out, so these hold for every one.
example (c : Ctx) : (coreOf c).limits = limitsOf c.limits := rfl
example (c : Ctx) : (coreOf c).work = c.work.val := rfl
example (c : Ctx) : (coreOf c).output = c.output.val := rfl
example (c : Ctx) : (coreOf c).hasDeadline = c.deadline.isSome := rfl
example (c : Ctx) : (coreOf c).expired = c.expired := rfl
example (c : Ctx) : (coreOf c).credit = c.credit.val := rfl
example (c : Ctx) : (coreOf c).framesTotal = storageOf c.frames_total := rfl
example (c : Ctx) : (coreOf c).temporaries = storageOf c.temporaries := rfl

end Kalyx.SpecTests.ContextBudgetCore.Vectors
