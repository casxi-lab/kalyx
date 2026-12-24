module

public import Kalyx.Statements.ContextBudgetCore.Refinement
import Kalyx.Proofs.ContextBudgetCore.Basics
import Mathlib.Util.CountHeartbeats

/-!
# Accounting core of the request context: proofs, charges

One theorem for each of `PollRefines`, `WorkAdmissionRefines`, `ChargeRefines` and
`ChargeOutputRefines`, whose type is exactly that statement. What a function does is proved
in the theorem about it or in its `where`.

`Observable` speaks of every clock and every probe. The proofs here take less: a call returns
if the readings that it makes itself return, in the order that the schedule of the
specification gives, and if the texts do when it fails. The statements follow, and so do the
public lemmas `poll_deadline_given`, `charge_at_given` and `charge_output_given`, which the
charge laws and the vectors take for one clock and one probe. `charge_at_ret` says what
`charge_at` does in every call that returns, which `ChargeRefines` says only under its
premises. The other public lemmas are about the specification: its charges as a polling step
and the checks after it, and the readings of a charge that passes.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.ContextBudgetCore.Charging

open Aeneas Aeneas.Std Result
open KalyxGen.ContextBudgetCore
open Kalyx.Spec.Context
open Kalyx.Statements.ContextBudgetCore
open Kalyx.Proofs.ContextBudgetCore.Basics

/-! ## Readings -/

private theorem clockRead_returns {deadline : Option U64} {clock after : ClockHandle}
    {reached : Bool} (h : ClockRead true deadline clock reached after) :
    Returns (readClock clock) := by
  obtain ⟨time, _, hk, _⟩ := h
  exact ⟨_, hk⟩

private theorem clockRead_exists (hR : Observable) {made : Bool} {deadline : Option U64}
    (clock : ClockHandle) (hd : made = true -> deadline.isSome = true) :
    exists reached after, ClockRead made deadline clock reached after := by
  cases made with
  | false => exact ⟨false, clock, rfl, rfl⟩
  | true =>
    obtain ⟨due, hdue⟩ := Option.isSome_iff_exists.mp (hd rfl)
    obtain ⟨time, next, h⟩ := hR.1 clock
    exact ⟨_, next, time, due, h, hdue, rfl⟩

private theorem clockRead_unique {made : Bool} {deadline : Option U64} {clock : ClockHandle}
    {reached1 reached2 : Bool} {after1 after2 : ClockHandle}
    (h1 : ClockRead made deadline clock reached1 after1)
    (h2 : ClockRead made deadline clock reached2 after2) :
    reached1 = reached2 /\ after1 = after2 := by
  cases made with
  | false =>
    obtain ⟨hr1, ha1⟩ := h1
    obtain ⟨hr2, ha2⟩ := h2
    exact ⟨hr1.trans hr2.symm, ha1.trans ha2.symm⟩
  | true =>
    obtain ⟨t1, d1, hk1, hd1, hr1⟩ := h1
    obtain ⟨t2, d2, hk2, hd2, hr2⟩ := h2
    have hk := Result.ok_injective (hk1.symm.trans hk2)
    have ht : t1 = t2 := congrArg Prod.fst hk
    have hd : d1 = d2 := Option.some.inj (hd1.symm.trans hd2)
    refine ⟨?_, congrArg Prod.snd hk⟩
    rw [hr1, hr2, ht, hd]

/-- Each reading of the schedule depends only on the answers before it, and there is none
without a deadline. So the handles of a context settle the observations of a step. -/
private structure Sequential (hasDeadline : Bool)
    (schedule : Observations -> Prod Bool Bool) : Prop where
  first : forall o1 o2 : Observations, o1.cancelled = o2.cancelled ->
    (schedule o1).1 = (schedule o2).1
  second : forall o1 o2 : Observations, o1.cancelled = o2.cancelled ->
    o1.firstReading = o2.firstReading -> (schedule o1).2 = (schedule o2).2
  due : forall o, (schedule o).1 = true \/ (schedule o).2 = true -> hasDeadline = true

private theorem observes_exists (hR : Observable) {c : Ctx}
    {schedule : Observations -> Prod Bool Bool} (hs : Sequential c.deadline.isSome schedule) :
    exists o last, Observes c (schedule o) o last := by
  obtain ⟨cancelled, probe, hp⟩ := hR.2 c.observer.probe
  obtain ⟨first, between, h1⟩ := clockRead_exists hR (deadline := c.deadline)
    c.observer.clock fun h => hs.due ⟨cancelled, false, false⟩ (Or.inl h)
  obtain ⟨second, clock, h2⟩ := clockRead_exists hR (deadline := c.deadline)
    between fun h => hs.due ⟨cancelled, first, false⟩ (Or.inr h)
  refine ⟨⟨cancelled, first, second⟩,
    { c with observer := { clock := clock, probe := probe } }, hp, between, ?_, ?_⟩
  · rw [hs.first ⟨cancelled, first, second⟩ ⟨cancelled, false, false⟩ rfl]; exact h1
  · rw [hs.second ⟨cancelled, first, second⟩ ⟨cancelled, first, false⟩ rfl rfl]; exact h2

private theorem observer_eq {b b' : Observer} (hk : b'.clock = b.clock)
    (hp : b'.probe = b.probe) : b' = b := by
  obtain ⟨clock, probe⟩ := b
  obtain ⟨clock', probe'⟩ := b'
  obtain rfl : clock' = clock := hk
  obtain rfl : probe' = probe := hp
  rfl

private theorem observes_unique {c c1 c2 : Ctx} {schedule : Observations -> Prod Bool Bool}
    (hs : Sequential c.deadline.isSome schedule) {o1 o2 : Observations}
    (h1 : Observes c (schedule o1) o1 c1) (h2 : Observes c (schedule o2) o2 c2) :
    o1 = o2 /\ c1.observer = c2.observer := by
  obtain ⟨hp1, b1, hf1, hg1⟩ := h1
  obtain ⟨hp2, b2, hf2, hg2⟩ := h2
  have hp := Result.ok_injective (hp1.symm.trans hp2)
  have hc : o1.cancelled = o2.cancelled := congrArg Prod.fst hp
  rw [hs.first _ _ hc] at hf1
  obtain ⟨hf, hb⟩ := clockRead_unique hf1 hf2
  rw [hs.second _ _ hc hf, hb] at hg1
  obtain ⟨hg, hk⟩ := clockRead_unique hg1 hg2
  refine ⟨?_, observer_eq hk (congrArg Prod.snd hp)⟩
  show Observations.mk o1.cancelled o1.firstReading o1.secondReading = o2
  rw [hc, hf, hg]

/-! ## A step that observes

`observe`, `charge_at` and `charge_output` each have a schedule and a result of the
specification, so what is said of the three has one shape. -/

/-- `x` is the result and the state of `spec` for the observations that the step made under
`schedule`. -/
private abbrev Charged (c : Ctx) (span : Option error.Span)
    (schedule : Observations -> Prod Bool Bool)
    (spec : Observations -> Prod (Option Failure) CoreState)
    (x : Prod (core.result.Result Unit Err) Ctx) : Prop :=
  exists o, Observes c (schedule o) o x.2 /\ Ends span x.1 (spec o).1 /\
    coreOf x.2 = (spec o).2 /\ OnlyCharged c x.2

/-- The readings of the step return, and the texts do if `spec` fails for them. -/
private abbrev Served (c : Ctx) (schedule : Observations -> Prod Bool Bool)
    (spec : Observations -> Prod (Option Failure) CoreState) : Prop :=
  exists o last, Observes c (schedule o) o last /\ ReportableOnFailure (spec o).1

private theorem served_of (hR : Observable) (hT : Reportable) {c : Ctx}
    {schedule : Observations -> Prod Bool Bool}
    {spec : Observations -> Prod (Option Failure) CoreState}
    (hs : Sequential c.deadline.isSome schedule) : Served c schedule spec := by
  obtain ⟨o, last, h⟩ := observes_exists hR hs
  exact ⟨o, last, h, fun _ => hT⟩

/-- A step that has observed a failure may build its text. -/
private theorem served_fails {c c1 : Ctx} {schedule : Observations -> Prod Bool Bool}
    {spec : Observations -> Prod (Option Failure) CoreState} {o : Observations} (f : Failure)
    (hs : Sequential c.deadline.isSome schedule) (h : Observes c (schedule o) o c1)
    (hf : (spec o).1 = some f) : Served c schedule spec -> Reportable := by
  rintro ⟨o1, last, h1, hT⟩
  obtain ⟨rfl, _⟩ := observes_unique hs h h1
  exact hT (by rw [hf]; exact Option.some_ne_none f)

private theorem given_of {c last : Ctx} {span : Option error.Span}
    {schedule : Observations -> Prod Bool Bool}
    {spec : Observations -> Prod (Option Failure) CoreState}
    {call : Result (Prod (core.result.Result Unit Err) Ctx)} {o : Observations}
    (hs : Sequential c.deadline.isSome schedule)
    (m : Meets (Charged c span schedule spec) (Served c schedule spec) call)
    (h : Observes c (schedule o) o last) (hT : ReportableOnFailure (spec o).1) :
    exists r next, call = ok (r, next) /\ Ends span r (spec o).1 /\
      coreOf next = (spec o).2 /\ OnlyCharged c next /\ next.observer = last.observer := by
  obtain ⟨⟨r, next⟩, hq, o1, hobs, hend, hcore, honly⟩ := m.holds ⟨o, last, h, hT⟩
  obtain ⟨rfl, hob⟩ := observes_unique hs hobs h
  exact ⟨r, next, hq, hend, hcore, honly, hob⟩

/-! ## The schedules of the specification -/

private theorem readsClock_due {s : CoreState} {amount : Nat}
    (h : CoreState.readsClock s amount = true) : s.hasDeadline = true := by
  simp only [CoreState.readsClock, Bool.and_eq_true] at h
  exact h.1.1

private theorem poll_keeps (s : CoreState) (amount : Nat) (reading : Bool) :
    (CoreState.poll s amount reading).output = s.output /\
      (CoreState.poll s amount reading).limits = s.limits /\
      (CoreState.poll s amount reading).hasDeadline = s.hasDeadline := by
  unfold CoreState.poll
  cases CoreState.readsClock s amount with
  | true => exact ⟨rfl, rfl, rfl⟩
  | false => cases s.hasDeadline && !s.expired <;> exact ⟨rfl, rfl, rfl⟩

/-- The readings of `observe`. -/
private abbrev observeReadings (s : CoreState) (amount : Nat) (o : Observations) :
    Prod Bool Bool :=
  (!o.cancelled && CoreState.readsClock s amount, false)

private theorem observeReadings_sequential (s : CoreState) (amount : Nat) :
    Sequential s.hasDeadline (observeReadings s amount) where
  first _ _ h := congrArg (fun b => !b && CoreState.readsClock s amount) h
  second _ _ _ _ := rfl
  due o h := by
    rcases h with h | h
    · simp only [Bool.and_eq_true] at h
      exact readsClock_due h.2
    · exact absurd h Bool.false_ne_true

private theorem clockReadings_first (s : CoreState) (amount : Nat) (o : Observations) :
    (CoreState.clockReadings s amount o).1 = (!o.cancelled && CoreState.readsClock s amount) := by
  unfold CoreState.clockReadings
  cases o.cancelled <;> rfl

private theorem clockReadings_sequential (s : CoreState) (amount : Nat) :
    Sequential s.hasDeadline (CoreState.clockReadings s amount) where
  first _ _ h := by rw [clockReadings_first, clockReadings_first, h]
  second _ _ hc hf := by unfold CoreState.clockReadings; rw [hc, hf]
  due o h := by
    rcases h with h | h
    · rw [clockReadings_first, Bool.and_eq_true] at h
      exact readsClock_due h.2
    · unfold CoreState.clockReadings at h
      cases hc : o.cancelled with
      | true => rw [hc] at h; exact absurd h Bool.false_ne_true
      | false =>
        rw [hc, ite_eq_right Bool.false_ne_true] at h
        simp only [Bool.and_eq_true] at h
        rw [← (poll_keeps s amount o.firstReading).2.2]
        exact h.1.1

private theorem outputReadings_sequential (s : CoreState) (bytes : Nat) :
    Sequential s.hasDeadline (outputReadings s bytes) where
  first := (clockReadings_sequential s bytes).first
  second o1 o2 hc hf := by
    unfold outputReadings
    rw [(clockReadings_sequential s bytes).second o1 o2 hc hf]
  due o h := by
    refine (clockReadings_sequential s bytes).due o (h.imp id fun h => ?_)
    simp only [outputReadings, Bool.and_eq_true] at h
    exact h.1

/-! ## The polling credit -/

private theorem u32_pred {x : U32} (h : 1 <= x.val) :
    ReturnsAs (fun n : U32 => n.val) (x - 1#u32) (x.val - 1) := by
  have h1 : (1#u32 : U32).val = 1 := by simp
  have hs := U32.sub_spec (x := x) (y := 1#u32) (by rw [h1]; exact h)
  cases hr : x - 1#u32 with
  | ret z =>
    rw [hr] at hs
    exact ⟨z, rfl, ((WP.spec_ok _).mp hs).1.trans (congrArg (fun n => x.val - n) h1)⟩
  | vis e k => rw [hr] at hs; exact absurd hs (by simp)
  | div => rw [hr] at hs; exact absurd hs (by simp)

private theorem large_charge_iff (amount : U64) :
    amount >= context.LARGE_CHARGE <-> amount.val >= largeCharge := by
  rw [ge_iff_le, UScalar.le_equiv, overrunBoundRefines.2.1]

/-- The credit that a reading leaves. -/
private theorem window_credit (amount : U64) :
    ReturnsAs (fun n : U32 => n.val)
      (if amount >= context.LARGE_CHARGE then ok 0#u32 else context.POLL_WINDOW - 1#u32)
      (if amount.val >= largeCharge then 0 else pollWindow - 1) := by
  by_cases h : amount >= context.LARGE_CHARGE
  · rw [ite_eq_left h, ite_eq_left ((large_charge_iff amount).mp h)]
    exact ⟨0#u32, rfl, by simp⟩
  · rw [ite_eq_right h, ite_eq_right (mt (large_charge_iff amount).mpr h)]
    obtain ⟨z, hz, hv⟩ := u32_pred (x := context.POLL_WINDOW)
      (by rw [overrunBoundRefines.1]; decide)
    exact ⟨z, hz, hv.trans (congrArg (fun n => n - 1) overrunBoundRefines.1)⟩

/-- When `poll_deadline` reads the clock, in the comparisons of the code. -/
private theorem readsClock_eq {c : Ctx} (amount : U64) (hd : c.deadline.isSome = true)
    (he : c.expired = false) :
    CoreState.readsClock (coreOf c) amount.val =
      decide ((amount = 0#u64 \/ amount >= context.LARGE_CHARGE) \/ c.credit = 0#u32) := by
  have h0 : amount = 0#u64 <-> amount.val = 0 := by rw [UScalar.eq_equiv]; simp
  have hc : c.credit = 0#u32 <-> c.credit.val = 0 := by rw [UScalar.eq_equiv]; simp
  rw [Bool.eq_iff_iff, decide_eq_true_iff, h0, hc, large_charge_iff]
  simp [CoreState.readsClock, coreOf, hd, he]

/-! ## The polling step -/

/-- Proves `PollRefines`. -/
public theorem pollRefines : PollRefines :=
  ⟨fun c amount b c' => (poll_deadline_meets c amount).1 (b, c'),
    fun c amount span r c' => (observe_meets c amount span).1 (r, c'),
    fun hR => ⟨fun c amount => (poll_deadline_meets c amount).2
        (clockRead_exists hR _ fun h => readsClock_due h),
      fun hT c amount span => (observe_meets c amount span).2
        (served_of hR hT (observeReadings_sequential (coreOf c) amount.val))⟩⟩
where
  poll_deadline_meets (c : Ctx) (amount : U64) :
      Meets (fun x : Prod Bool Ctx => exists first,
          ClockRead (CoreState.readsClock (coreOf c) amount.val) c.deadline c.observer.clock
            first x.2.observer.clock /\
          x.2.observer.probe = c.observer.probe /\
          coreOf x.2 = CoreState.poll (coreOf c) amount.val first /\
          x.1 = ((coreOf x.2).hasDeadline && (coreOf x.2).expired) /\
          OnlyCharged c x.2)
        (exists first after, ClockRead (CoreState.readsClock (coreOf c) amount.val) c.deadline
          c.observer.clock first after)
        (context.Context.poll_deadline c amount) := by
    obtain ⟨limits, work, output, deadline, credit, expired, frames, entered, ft, tp, ob⟩ := c
    unfold context.Context.poll_deadline
    cases deadline with
    | none => exact meets_ok ⟨false, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
    | some due =>
      cases expired with
      | true => exact meets_ok ⟨false, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
      | false =>
        have hr := readsClock_eq (c := ⟨limits, work, output, some due, credit, false, frames,
          entered, ft, tp, ob⟩) amount rfl rfl
        dsimp only at hr ⊢
        -- the three branches that read the clock are the same
        rw [ite_eq_right Bool.false_ne_true, ← ite_or, ← ite_or]
        by_cases hm : (amount = 0#u64 \/ amount >= context.LARGE_CHARGE) \/ credit = 0#u32
        · rw [decide_eq_true hm] at hr
          obtain ⟨i, hi, hv⟩ := window_credit amount
          rw [ite_eq_left hm, hi, Std.bind_ok]
          refine meets_bind (observer_reached_meets ob due) ?_ ?_
          · rintro ⟨_, _, h⟩
            rw [hr] at h
            exact clockRead_returns h
          rintro _ ⟨time, clock, hk, rfl⟩
          rw [uncurry_apply_pair]
          refine meets_ok ⟨decide (due.val <= time.val), ?_, rfl, ?_, rfl, rfl⟩
          · rw [hr]; exact ⟨time, due, hk, rfl, rfl⟩
          · rw [CoreState.poll, hr, ite_eq_left rfl, ← hv]; rfl
        · rw [decide_eq_false hm] at hr
          have h1 : 1 <= credit.val := by
            refine Nat.one_le_iff_ne_zero.mpr fun h => hm (Or.inr ?_)
            rw [UScalar.eq_equiv]; simpa using h
          obtain ⟨i, hi, hv⟩ := u32_pred h1
          have hv : i.val = credit.val - 1 := hv
          rw [ite_eq_right hm, hi, Std.bind_ok]
          refine meets_ok ⟨false, ?_, rfl, ?_, rfl, rfl⟩
          · rw [hr]; exact ⟨rfl, rfl⟩
          · rw [CoreState.poll, hr]
            simp [coreOf, hv]
  observe_meets (c : Ctx) (amount : U64) (span : Option error.Span) :
      Meets
        (Charged c span (observeReadings (coreOf c) amount.val) (observeStep (coreOf c) amount.val))
        (Served c (observeReadings (coreOf c) amount.val) (observeStep (coreOf c) amount.val))
        (context.Context.observe c amount span) := by
    have hseq := observeReadings_sequential (coreOf c) amount.val
    unfold context.Context.observe
    refine meets_bind (observer_cancelled_meets c.observer) ?_ ?_
    · rintro ⟨_, _, h, _⟩
      exact ⟨_, h.1⟩
    rintro _ ⟨answer, probe, hp, rfl⟩
    rw [uncurry_apply_pair]
    cases answer with
    | true =>
      have hobs : Observes c
          (observeReadings (coreOf c) amount.val
            { cancelled := true, firstReading := false, secondReading := false })
          { cancelled := true, firstReading := false, secondReading := false }
          { c with observer := { c.observer with probe := probe } } :=
        ⟨hp, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      rw [ite_eq_left rfl]
      refine meets_bind (error_cancelled_meets span)
        (served_fails .cancelled hseq hobs rfl) fun e he => ?_
      exact meets_ok ⟨_, hobs, he, rfl, rfl⟩
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      refine meets_bind (poll_deadline_meets _ amount) ?_ ?_
      · rintro ⟨o, _, ⟨hp1, between, hk, _⟩, _⟩
        have hc : o.cancelled = false :=
          congrArg Prod.fst (Result.ok_injective (hp1.symm.trans hp))
        have hk : ClockRead (!o.cancelled && CoreState.readsClock (coreOf c) amount.val)
          c.deadline c.observer.clock o.firstReading between := hk
        rw [hc] at hk
        exact ⟨o.firstReading, between, hk⟩
      rintro ⟨b, c1⟩ ⟨first, hk, hp1, hs, hb, ho⟩
      have hs : coreOf c1 = CoreState.poll (coreOf c) amount.val first := hs
      have hb : b = ((coreOf c1).hasDeadline && (coreOf c1).expired) := hb
      have hp1 : c1.observer.probe = probe := hp1
      have hobs : Observes c
          (observeReadings (coreOf c) amount.val
            { cancelled := false, firstReading := first, secondReading := false })
          { cancelled := false, firstReading := first, secondReading := false } c1 :=
        ⟨by rw [hp1]; exact hp, _, hk, rfl, rfl⟩
      have hstep : observeStep (coreOf c) amount.val
          { cancelled := false, firstReading := first, secondReading := false } =
            (if b then some .deadlineExceeded else none, coreOf c1) := by
        rw [hb, hs]; rfl
      rw [uncurry_apply_pair]
      cases b with
      | true =>
        rw [ite_eq_left rfl]
        refine meets_bind (error_deadline_exceeded_meets span)
          (served_fails .deadlineExceeded hseq hobs ((congrArg Prod.fst hstep).trans rfl))
          fun e he => ?_
        exact meets_ok ⟨_, hobs, by rw [hstep]; exact he, (congrArg Prod.snd hstep).symm, ho⟩
      | false =>
        rw [ite_eq_right Bool.false_ne_true]
        exact meets_ok ⟨_, hobs, by rw [hstep]; exact trivial, (congrArg Prod.snd hstep).symm,
          ho⟩

/-- A polling step whose own reading returns. -/
public theorem poll_deadline_given {c : Ctx} {amount : U64} {first : Bool} {after : ClockHandle}
    (h : ClockRead (CoreState.readsClock (coreOf c) amount.val) c.deadline c.observer.clock first
      after) :
    exists b next, context.Context.poll_deadline c amount = ok (b, next) /\
      coreOf next = CoreState.poll (coreOf c) amount.val first /\
      b = ((coreOf next).hasDeadline && (coreOf next).expired) /\ OnlyCharged c next /\
      next.observer = { c.observer with clock := after } := by
  obtain ⟨⟨b, next⟩, hq, first1, hk, hp, hs, hb, ho⟩ :=
    (pollRefines.poll_deadline_meets c amount).holds ⟨_, _, h⟩
  obtain ⟨rfl, hc⟩ := clockRead_unique h hk
  exact ⟨b, next, hq, hs, hb, ho, observer_eq hc.symm hp⟩

/-! ## The work limit -/

private theorem workFits_eq (c : Ctx) (amount : U64) :
    (decide ((coreOf c).work + amount.val <= counterMax) &&
      decide ((coreOf c).work + amount.val <= (coreOf c).limits.maxWork)) =
        workFits c amount := by
  show (decide (c.work.val + amount.val <= counterMax) &&
    decide (c.work.val + amount.val <= c.limits.max_work.val)) = _
  have := u64_le c.limits.max_work
  unfold workFits
  by_cases h : c.work.val + amount.val <= c.limits.max_work.val <;> simp [h]
  omega

private theorem admitWork_eq (c : Ctx) (amount : U64) (second : Bool) :
    CoreState.admitWork (coreOf c) amount.val second =
      if workFits c amount then (.ok (c.work.val + amount.val), coreOf c)
      else if c.deadline.isSome && second then
        (.error .deadlineExceeded, { coreOf c with expired := true })
      else (.error (fieldExceeded .work c.limits.max_work.val
        (amountOf (c.work.val + amount.val))), coreOf c) := by
  rw [← workFits_eq]; rfl

/-- Proves `WorkAdmissionRefines`. -/
public theorem workAdmissionRefines : WorkAdmissionRefines :=
  ⟨fun c b c' => (deadline_reached_meets c).1 (b, c'),
    fun c amount span e c' => (exhausted_meets c amount span).1 (e, c'),
    fun c amount span r c' => (admit_work_meets c amount span).1 (r, c'),
    fun hR => ⟨fun c => (deadline_reached_meets c).2 (clockRead_exists hR _ id),
      fun hT => ⟨fun c amount span => (exhausted_meets c amount span).2
          ⟨clockRead_exists hR _ id, hT⟩,
        fun c amount span => (admit_work_meets c amount span).2
          fun _ => ⟨clockRead_exists hR _ id, hT⟩⟩⟩⟩
where
  deadline_reached_meets (c : Ctx) :
      Meets (fun x : Prod Bool Ctx =>
          ClockRead c.deadline.isSome c.deadline c.observer.clock x.1 x.2.observer.clock /\
          x.2 = { c with observer := { c.observer with clock := x.2.observer.clock } })
        (exists second after, ClockRead c.deadline.isSome c.deadline c.observer.clock second after)
        (context.Context.deadline_reached c) := by
    obtain ⟨limits, work, output, deadline, credit, expired, frames, entered, ft, tp, ob⟩ := c
    unfold context.Context.deadline_reached
    cases deadline with
    | none => exact meets_ok ⟨⟨rfl, rfl⟩, rfl⟩
    | some due =>
      refine meets_bind (observer_reached_meets ob due) ?_ ?_
      · rintro ⟨_, _, h⟩
        exact clockRead_returns h
      rintro _ ⟨time, clock, hk, rfl⟩
      rw [uncurry_apply_pair]
      exact meets_ok ⟨⟨time, due, hk, rfl, rfl⟩, rfl⟩
  exhausted_meets (c : Ctx) (amount : error.LimitAmount) (span : Option error.Span) :
      Meets (fun x : Prod Err Ctx => exists second,
          ClockRead c.deadline.isSome c.deadline c.observer.clock second x.2.observer.clock /\
          Reports span x.1 (if second then .deadlineExceeded
            else fieldExceeded .work c.limits.max_work.val (limitAmountOf amount)) /\
          x.2 = { c with
            expired := c.expired || second,
            observer := { c.observer with clock := x.2.observer.clock } })
        ((exists second after,
          ClockRead c.deadline.isSome c.deadline c.observer.clock second after) /\ Reportable)
        (context.Context.exhausted c amount span) := by
    unfold context.Context.exhausted
    refine meets_bind (deadline_reached_meets c) And.left ?_
    rintro ⟨b, c1⟩ ⟨hk, hc⟩
    dsimp only at hk hc
    have hl : c1.limits = c.limits := by rw [hc]
    rw [uncurry_apply_pair]
    cases b with
    | true =>
      rw [ite_eq_left rfl]
      refine meets_bind (error_deadline_exceeded_meets span) And.right fun e he => ?_
      refine meets_ok ⟨true, hk, he, ?_⟩
      rw [hc]; simp
    | false =>
      rw [ite_eq_right Bool.false_ne_true, hl]
      refine meets_bind (field_exceeded_meets .Work _ amount span) And.right fun e he => ?_
      refine meets_ok ⟨false, hk, he, ?_⟩
      rw [Bool.or_false]; exact hc
  admit_work_cases (c : Ctx) (amount : U64) (span : Option error.Span) :
      (exists total, total.val = c.work.val + amount.val /\ workFits c amount = true /\
        context.Context.admit_work c amount span = ok (.Ok total, c)) \/
      (exists needed, limitAmountOf needed = amountOf (c.work.val + amount.val) /\
        workFits c amount = false /\
        context.Context.admit_work c amount span =
          Std.bind (context.Context.exhausted c needed span)
            (uncurry fun e c1 => ok (.Err e, c1))) := by
    have hmax := u64_le c.limits.max_work
    unfold context.Context.admit_work
    rcases checked_add_cases c.work amount with ⟨total, ht, hv, hle⟩ | ⟨hn, hlt⟩
    · rw [ht, lift_bind]
      dsimp only
      by_cases hg : total > c.limits.max_work
      · have hg1 : c.limits.max_work.val < total.val := (UScalar.lt_equiv _ _).mp hg
        refine Or.inr ⟨.Required total, ?_, ?_, ite_eq_left hg⟩
        · simp only [limitAmountOf, amountOf, hv, ite_eq_left hle]
        · simp only [workFits, decide_eq_false_iff_not]; omega
      · have hg1 : total.val <= c.limits.max_work.val :=
          Nat.not_lt.mp (mt (UScalar.lt_equiv _ _).mpr hg)
        refine Or.inl ⟨total, hv, ?_, ite_eq_right hg⟩
        simp only [workFits, decide_eq_true_eq]; omega
    · rw [hn, lift_bind]
      refine Or.inr ⟨.Bound core.num.U64.MAX, ?_, ?_, rfl⟩
      · simp only [limitAmountOf, amountOf, max_val]
        rw [ite_eq_right (by omega)]
      · simp only [workFits, decide_eq_false_iff_not]; omega
  admit_work_meets (c : Ctx) (amount : U64) (span : Option error.Span) :
      Meets (fun x : Prod (core.result.Result U64 Err) Ctx => exists second,
          ClockRead (c.deadline.isSome && !workFits c amount) c.deadline c.observer.clock
            second x.2.observer.clock /\
          x.2.observer.probe = c.observer.probe /\
          Answers span (fun n : U64 => n.val) x.1
            (CoreState.admitWork (coreOf c) amount.val second).1 /\
          coreOf x.2 = (CoreState.admitWork (coreOf c) amount.val second).2 /\
          OnlyCharged c x.2)
        (workFits c amount = false -> (exists second after,
          ClockRead c.deadline.isSome c.deadline c.observer.clock second after) /\ Reportable)
        (context.Context.admit_work c amount span) := by
    rcases admit_work_cases c amount span with ⟨total, hv, hf, hq⟩ | ⟨needed, hm, hf, hq⟩
    · rw [hq]
      refine meets_ok ⟨false, by simp [ClockRead, hf], rfl, ?_, ?_, rfl⟩ <;>
        rw [admitWork_eq, hf]
      · exact hv
      · rfl
    · rw [hq]
      refine meets_bind (exhausted_meets c needed span) (fun h => h hf) ?_
      rintro ⟨e, c1⟩ ⟨second, hk, he, hc⟩
      dsimp only at hk he hc
      have hsome : second = true -> c.deadline.isSome = true := by
        intro hs
        cases hd : c.deadline.isSome with
        | true => rfl
        | false => rw [hd] at hk; exact absurd (hs.symm.trans hk.1) (by simp)
      rw [uncurry_apply_pair]
      refine meets_ok ⟨second, by simpa [hf] using hk, by rw [hc], ?_, ?_, by rw [hc]; rfl⟩ <;>
        rw [admitWork_eq, hf]
      · cases second with
        | true => simpa [Answers, hsome rfl] using he
        | false => simpa [Answers, hm] using he
      · rw [hc]
        cases second with
        | true => simp [coreOf, hsome rfl]
        | false => simp [coreOf]

/-! ## The charges of the specification, step by step -/

public theorem charge_eq (s : CoreState) (amount : Nat) (o : Observations) :
    CoreState.charge s amount o =
      match observeStep s amount o with
      | (some f, s') => (some f, s')
      | (none, p) =>
        match CoreState.admitWork p amount o.secondReading with
        | (.error f, p') => (some f, p')
        | (.ok work, p') => (none, { p' with work := work }) := by
  unfold CoreState.charge observeStep
  cases o.cancelled with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases (CoreState.poll s amount o.firstReading).hasDeadline &&
      (CoreState.poll s amount o.firstReading).expired <;> rfl

public theorem chargeOutput_eq (s : CoreState) (bytes : Nat) (o : Observations) :
    CoreState.chargeOutput s bytes o =
      match observeStep s bytes o with
      | (some f, s') => (some f, s')
      | (none, p) =>
        match CoreState.admitOutput p bytes with
        | .error f => (some f, p)
        | .ok output =>
          match CoreState.admitWork p bytes o.secondReading with
          | (.error f, p') => (some f, p')
          | (.ok work, p') => (none, { p' with work := work, output := output }) := by
  unfold CoreState.chargeOutput observeStep
  cases o.cancelled with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases (CoreState.poll s bytes o.firstReading).hasDeadline &&
      (CoreState.poll s bytes o.firstReading).expired <;> rfl

/-- The readings after a polling step that ends the charge. -/
private theorem clockReadings_ended {s : CoreState} {amount : Nat} {o : Observations}
    {f : Failure} (h : (observeStep s amount o).1 = some f) :
    CoreState.clockReadings s amount o =
      (!o.cancelled && CoreState.readsClock s amount, false) := by
  unfold CoreState.clockReadings
  unfold observeStep at h
  cases hc : o.cancelled with
  | true => rfl
  | false =>
    rw [hc, ite_eq_right (by simp)] at h
    rw [ite_eq_right (by simp)]
    dsimp only at h
    cases hd : (CoreState.poll s amount o.firstReading).hasDeadline <;>
      cases hx : (CoreState.poll s amount o.firstReading).expired <;> simp_all

/-- The readings after a polling step that lets the charge go on. -/
private theorem clockReadings_passed {s p : CoreState} {amount : Nat} {o : Observations}
    (h : observeStep s amount o = (none, p)) :
    CoreState.clockReadings s amount o = (CoreState.readsClock s amount,
      p.hasDeadline && !(decide (p.work + amount <= counterMax) &&
        decide (p.work + amount <= p.limits.maxWork))) /\ o.cancelled = false := by
  unfold observeStep at h
  cases hc : o.cancelled with
  | true => rw [hc] at h; simp at h
  | false =>
    rw [hc, ite_eq_right (by simp)] at h
    simp only [Prod.mk.injEq, ite_eq_right_iff, reduceCtorEq, imp_false] at h
    obtain ⟨he, hp⟩ := h
    refine ⟨?_, rfl⟩
    unfold CoreState.clockReadings
    rw [hc, ite_eq_right (by simp), hp]
    rw [hp] at he
    cases hd : p.hasDeadline <;> cases hx : p.expired <;> simp_all

private theorem admitWork_passes {s q : CoreState} {amount work : Nat} {second : Bool}
    (h : CoreState.admitWork s amount second = (.ok work, q)) :
    (decide (s.work + amount <= counterMax) &&
      decide (s.work + amount <= s.limits.maxWork)) = true := by
  cases hf : (decide (s.work + amount <= counterMax) &&
      decide (s.work + amount <= s.limits.maxWork)) with
  | true => rfl
  | false =>
    unfold CoreState.admitWork at h
    dsimp only at h
    rw [hf] at h
    cases hd : (s.hasDeadline && second) <;> rw [hd] at h <;> simp at h

private theorem charge_passes {s : CoreState} {amount : Nat} {o : Observations}
    (h : (CoreState.charge s amount o).1 = none) :
    exists p work q, observeStep s amount o = (none, p) /\
      CoreState.admitWork p amount o.secondReading = (.ok work, q) := by
  rw [charge_eq] at h
  cases hx : observeStep s amount o with
  | mk x p =>
    rw [hx] at h
    cases x with
    | some f => exact absurd h (Option.some_ne_none f)
    | none =>
      dsimp only at h
      cases ha : CoreState.admitWork p amount o.secondReading with
      | mk y q =>
        rw [ha] at h
        cases y with
        | error f => exact absurd h (Option.some_ne_none f)
        | ok work => exact ⟨p, work, q, rfl, ha⟩

private theorem chargeOutput_passes {s : CoreState} {bytes : Nat} {o : Observations}
    (h : (CoreState.chargeOutput s bytes o).1 = none) :
    exists p output work q, observeStep s bytes o = (none, p) /\
      CoreState.admitOutput p bytes = .ok output /\
      CoreState.admitWork p bytes o.secondReading = (.ok work, q) := by
  rw [chargeOutput_eq] at h
  cases hx : observeStep s bytes o with
  | mk x p =>
    rw [hx] at h
    cases x with
    | some f => exact absurd h (Option.some_ne_none f)
    | none =>
      dsimp only at h
      cases ho : CoreState.admitOutput p bytes with
      | error f => rw [ho] at h; exact absurd h (Option.some_ne_none f)
      | ok output =>
        rw [ho] at h
        dsimp only at h
        cases ha : CoreState.admitWork p bytes o.secondReading with
        | mk y q =>
          rw [ha] at h
          cases y with
          | error f => exact absurd h (Option.some_ne_none f)
          | ok work => exact ⟨p, output, work, q, rfl, ho, ha⟩

/-- A charge that passes makes no second reading. -/
public theorem clockReadings_charged {s : CoreState} {amount : Nat} {o : Observations}
    (h : (CoreState.charge s amount o).1 = none) :
    CoreState.clockReadings s amount o = (CoreState.readsClock s amount, false) := by
  obtain ⟨p, _, _, hp, ha⟩ := charge_passes h
  rw [(clockReadings_passed hp).1, admitWork_passes ha, Bool.not_true, Bool.and_false]

/-! ## The calls of `observe` and `admit_work` in a charge -/

private theorem observe_err_ret {c c1 : Ctx} {amount : U64} {span : Option error.Span} {e : Err}
    (h : context.Context.observe c amount span = ok (.Err e, c1)) :
    exists o f, observeStep (coreOf c) amount.val o = (some f, coreOf c1) /\
      (CoreState.clockReadings (coreOf c) amount.val o).2 = false /\
      Observes c (CoreState.clockReadings (coreOf c) amount.val o) o c1 /\
      Reports span e f /\ OnlyCharged c c1 := by
  obtain ⟨o, hobs, hend, hcore, honly⟩ := pollRefines.2.1 _ _ _ _ _ h
  cases hf : (observeStep (coreOf c) amount.val o).1 with
  | none => rw [hf] at hend; exact hend.elim
  | some f =>
    rw [hf] at hend
    have hr := clockReadings_ended hf
    exact ⟨o, f, Prod.ext hf hcore.symm, by rw [hr], by rw [hr]; exact hobs, hend, honly⟩

private theorem observe_ok_ret {c c1 : Ctx} {amount : U64} {span : Option error.Span} {u : Unit}
    (h : context.Context.observe c amount span = ok (.Ok u, c1)) :
    exists o, observeStep (coreOf c) amount.val o = (none, coreOf c1) /\
      Observes c (CoreState.readsClock (coreOf c) amount.val, false) o c1 /\
      OnlyCharged c c1 := by
  obtain ⟨o, hobs, hend, hcore, honly⟩ := pollRefines.2.1 _ _ _ _ _ h
  cases hf : (observeStep (coreOf c) amount.val o).1 with
  | some f => rw [hf] at hend; exact hend.elim
  | none =>
    have hstep : observeStep (coreOf c) amount.val o = (none, coreOf c1) :=
      Prod.ext hf hcore.symm
    rw [(clockReadings_passed hstep).2] at hobs
    exact ⟨o, hstep, hobs, honly⟩

/-- The readings of a charge serve the polling step that begins it. -/
private theorem served_observe {c : Ctx} {amount : U64}
    {schedule : Observations -> Prod Bool Bool}
    {spec : Observations -> Prod (Option Failure) CoreState}
    (hfirst : forall o,
      (schedule o).1 = (!o.cancelled && CoreState.readsClock (coreOf c) amount.val))
    (hpass : forall o, (spec o).1 = none -> (observeStep (coreOf c) amount.val o).1 = none) :
    Served c schedule spec ->
      Served c (observeReadings (coreOf c) amount.val) (observeStep (coreOf c) amount.val) := by
  rintro ⟨o, last, ⟨hp, between, hk, _⟩, hT⟩
  rw [hfirst] at hk
  exact ⟨{ o with secondReading := false },
    { c with observer := { clock := between, probe := last.observer.probe } },
    ⟨hp, between, hk, rfl, rfl⟩, fun hn => hT fun h => hn (hpass o h)⟩

/-- When `observe` has let the charge go on, the readings of the charge that are left. -/
private theorem observe_ok_rest {c c1 last : Ctx} {amount : U64} {span : Option error.Span}
    {u : Unit} {schedule : Observations -> Prod Bool Bool} {o : Observations}
    (h : context.Context.observe c amount span = ok (.Ok u, c1))
    (hfirst : (schedule o).1 = (!o.cancelled && CoreState.readsClock (coreOf c) amount.val))
    (hobs : Observes c (schedule o) o last) :
    observeStep (coreOf c) amount.val o = (none, coreOf c1) /\
      ClockRead (schedule o).2 c1.deadline c1.observer.clock o.secondReading
        last.observer.clock := by
  obtain ⟨o1, hstep1, ⟨hp1, between1, hk1, hlast⟩, honly⟩ := observe_ok_ret h
  obtain ⟨hp, between, hk, hk2⟩ := hobs
  have hc1 := (clockReadings_passed hstep1).2
  have hc : o.cancelled = false :=
    (congrArg Prod.fst (Result.ok_injective (hp.symm.trans hp1))).trans hc1
  rw [hfirst, hc] at hk
  obtain ⟨hr, hb⟩ := clockRead_unique hk hk1
  have hb1 : between1 = c1.observer.clock := hlast.2.symm
  have hdue : c1.deadline = c.deadline := by rw [honly]
  constructor
  · rw [← hstep1]
    unfold observeStep
    rw [hc, hc1, hr]
  · rw [hdue, ← hb1, ← hb]
    exact hk2

/-- The readings of a charge that are left serve the check of the work. -/
private theorem served_admit_work {c c1 : Ctx} {amount : U64} {span : Option error.Span}
    {u : Unit} {schedule : Observations -> Prod Bool Bool}
    {spec : Observations -> Prod (Option Failure) CoreState}
    (h : context.Context.observe c amount span = ok (.Ok u, c1))
    (hfirst : forall o,
      (schedule o).1 = (!o.cancelled && CoreState.readsClock (coreOf c) amount.val))
    (hsecond : forall o, observeStep (coreOf c) amount.val o = (none, coreOf c1) ->
      (schedule o).2 = (CoreState.clockReadings (coreOf c) amount.val o).2)
    (hpass : forall o, (spec o).1 = none ->
      exists p work q, observeStep (coreOf c) amount.val o = (none, p) /\
        CoreState.admitWork p amount.val o.secondReading = (.ok work, q)) :
    Served c schedule spec -> workFits c1 amount = false ->
      (exists second after,
        ClockRead c1.deadline.isSome c1.deadline c1.observer.clock second after) /\
      Reportable := by
  rintro ⟨o, last, hobs, hT⟩ hf
  obtain ⟨hstep, hk⟩ := observe_ok_rest h (hfirst o) hobs
  constructor
  · rw [hsecond o hstep, (clockReadings_passed hstep).1, workFits_eq, hf] at hk
    have hk : ClockRead (c1.deadline.isSome && !false) c1.deadline c1.observer.clock
      o.secondReading last.observer.clock := hk
    rw [Bool.not_false, Bool.and_true] at hk
    exact ⟨_, _, hk⟩
  · refine hT fun hn => ?_
    obtain ⟨p, work, q, hp, ha⟩ := hpass o hn
    obtain rfl : coreOf c1 = p := congrArg Prod.snd (hstep.symm.trans hp)
    have hfits := admitWork_passes ha
    rw [workFits_eq, hf] at hfits
    exact Bool.false_ne_true hfits

/-- What `observe`, when it lets the charge go on, and `admit_work` after it do together.
The charge may still write the work and the output, so the observations are given for every
context with the observer that the two calls leave. -/
private theorem observe_admit_ret {c c1 c2 : Ctx} {amount : U64} {span : Option error.Span}
    {u : Unit} {r : core.result.Result U64 Err}
    (h1 : context.Context.observe c amount span = ok (.Ok u, c1))
    (h2 : context.Context.admit_work c1 amount span = ok (r, c2)) :
    exists o, observeStep (coreOf c) amount.val o = (none, coreOf c1) /\
      (forall c3 : Ctx, c3.observer = c2.observer ->
        Observes c (CoreState.clockReadings (coreOf c) amount.val o) o c3) /\
      Answers span (fun n : U64 => n.val) r
        (CoreState.admitWork (coreOf c1) amount.val o.secondReading).1 /\
      coreOf c2 = (CoreState.admitWork (coreOf c1) amount.val o.secondReading).2 /\
      OnlyCharged c c2 := by
  obtain ⟨o, hstep, ⟨hp, between, hk, hk'⟩, honly⟩ := observe_ok_ret h1
  obtain ⟨second, hk2, hp2, hans, hcore2, honly2⟩ :=
    workAdmissionRefines.2.2.1 _ _ _ _ _ h2
  have hstep : observeStep (coreOf c) amount.val { o with secondReading := second } =
      (none, coreOf c1) := hstep
  have hb : between = c1.observer.clock := hk'.2.symm
  have hdue : c1.deadline = c.deadline := by rw [honly]
  refine ⟨{ o with secondReading := second }, hstep, fun c3 h3 => ?_, hans, hcore2, ?_⟩
  · rw [(clockReadings_passed hstep).1, workFits_eq]
    refine ⟨by rw [h3, hp2]; exact hp, between, hk, ?_⟩
    rw [h3, hb, ← hdue]
    exact hk2
  · unfold OnlyCharged at *
    rw [honly2, honly]

/-! ## A charge -/

/-- Proves `ChargeRefines`. -/
public theorem chargeRefines : ChargeRefines := by
  refine ⟨fun _ _ => rfl, fun hR hT c units span => ?_⟩
  obtain ⟨⟨r, c'⟩, h, o, ho⟩ := (charge_at_meets c units span).holds
    (served_of hR hT (clockReadings_sequential (coreOf c) units.val))
  exact ⟨r, c', o, h, ho⟩
where
  charge_at_meets (c : Ctx) (units : U64) (span : Option error.Span) :
      Meets (Charged c span (CoreState.clockReadings (coreOf c) units.val)
          (CoreState.charge (coreOf c) units.val))
        (Served c (CoreState.clockReadings (coreOf c) units.val)
          (CoreState.charge (coreOf c) units.val))
        (context.Context.charge_at c units span) := by
    unfold context.Context.charge_at
    refine meets_bind (meets_call (pollRefines.observe_meets c units span).2) ?_ ?_
    · refine served_observe (clockReadings_first _ _) fun o h => ?_
      obtain ⟨p, _, _, hp, _⟩ := charge_passes h
      rw [hp]
    rintro ⟨r1, c1⟩ h1
    rw [uncurry_apply_pair]
    cases r1 with
    | Err e =>
      obtain ⟨o, f, hstep, _, hobs, hrep, honly⟩ := observe_err_ret h1
      have hspec : CoreState.charge (coreOf c) units.val o = (some f, coreOf c1) := by
        rw [charge_eq, hstep]
      simp only [branch_err, Std.bind_ok, residual_same]
      exact meets_ok ⟨o, hobs, by rw [hspec]; exact hrep, by rw [hspec], honly⟩
    | Ok u =>
      simp only [branch_ok, Std.bind_ok]
      refine meets_bind (meets_call (workAdmissionRefines.admit_work_meets c1 units span).2)
        (served_admit_work h1 (clockReadings_first _ _) (fun _ _ => rfl)
          fun _ => charge_passes) ?_
      rintro ⟨r2, c2⟩ h2
      obtain ⟨o, hstep, hobs, hans, hcore, honly⟩ := observe_admit_ret h1 h2
      rw [uncurry_apply_pair]
      cases ha : CoreState.admitWork (coreOf c1) units.val o.secondReading with
      | mk x p =>
        rw [ha] at hans hcore
        dsimp only at hcore
        cases x with
        | error f =>
          have hspec : CoreState.charge (coreOf c) units.val o = (some f, p) := by
            rw [charge_eq, hstep]
            dsimp only
            rw [ha]
          cases r2 with
          | Ok v => exact hans.elim
          | Err e =>
            simp only [branch_err, Std.bind_ok, residual_same]
            exact meets_ok ⟨o, hobs _ rfl, by rw [hspec]; exact hans, by rw [hspec]; exact hcore,
              honly⟩
        | ok work =>
          have hspec : CoreState.charge (coreOf c) units.val o =
              (none, { p with work := work }) := by
            rw [charge_eq, hstep]
            dsimp only
            rw [ha]
          cases r2 with
          | Err e => exact hans.elim
          | Ok v =>
            have hv : v.val = work := hans
            simp only [branch_ok, Std.bind_ok]
            refine meets_ok ⟨o, hobs _ rfl, by rw [hspec]; exact trivial, ?_, ?_⟩
            · rw [hspec, ← hcore, ← hv]; rfl
            · unfold OnlyCharged at *
              rw [honly]

public theorem charge_at_ret {c : Ctx} {units : U64} {span : Option error.Span}
    {r : core.result.Result Unit Err} {c' : Ctx}
    (h : context.Context.charge_at c units span = ok (r, c')) :
    exists o,
      Observes c (CoreState.clockReadings (coreOf c) units.val o) o c' /\
      Ends span r (CoreState.charge (coreOf c) units.val o).1 /\
      coreOf c' = (CoreState.charge (coreOf c) units.val o).2 /\
      OnlyCharged c c' :=
  (chargeRefines.charge_at_meets c units span).1 (r, c') h

/-- A charge whose own readings return. -/
public theorem charge_at_given {c : Ctx} {units : U64} {o : Observations} {last : Ctx}
    (span : Option error.Span)
    (h : Observes c (CoreState.clockReadings (coreOf c) units.val o) o last)
    (hT : ReportableOnFailure (CoreState.charge (coreOf c) units.val o).1) :
    exists r next, context.Context.charge_at c units span = ok (r, next) /\
      Ends span r (CoreState.charge (coreOf c) units.val o).1 /\
      coreOf next = (CoreState.charge (coreOf c) units.val o).2 /\ OnlyCharged c next /\
      next.observer = last.observer :=
  given_of (clockReadings_sequential (coreOf c) units.val)
    (chargeRefines.charge_at_meets c units span) h hT

/-! ## The output limit -/

/-- The limit fits in a `u64`, so a sum that is within it does too. -/
private theorem admitOutput_eq (c : Ctx) (bytes : U64) :
    CoreState.admitOutput (coreOf c) bytes.val =
      if c.output.val + bytes.val <= c.limits.max_output_bytes.val then
        .ok (c.output.val + bytes.val)
      else .error (fieldExceeded .outputBytes c.limits.max_output_bytes.val
        (amountOf (c.output.val + bytes.val))) := by
  have hmax := u64_le c.limits.max_output_bytes
  by_cases h : c.output.val + bytes.val <= c.limits.max_output_bytes.val
  · rw [ite_eq_left h]
    exact ite_eq_left (by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨Nat.le_trans h hmax, h⟩)
  · rw [ite_eq_right h]
    exact ite_eq_right (by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact fun hx => h hx.2)

/-- The polling step changes neither the output nor the limits. -/
private theorem admitOutput_step {s p : CoreState} {amount : Nat} {o : Observations}
    (h : observeStep s amount o = (none, p)) (bytes : Nat) :
    CoreState.admitOutput p bytes = CoreState.admitOutput s bytes := by
  have hc := (clockReadings_passed h).2
  have hp : CoreState.poll s amount o.firstReading = p := by
    unfold observeStep at h
    rw [hc, ite_eq_right Bool.false_ne_true] at h
    exact congrArg Prod.snd h
  obtain ⟨h1, h2, _⟩ := poll_keeps s amount o.firstReading
  unfold CoreState.admitOutput
  rw [← hp, h1, h2]

/-- A charge of output reads the clock as a charge does, if that makes no second reading or
the output fits. -/
private theorem outputReadings_eq {s : CoreState} {bytes : Nat} {o : Observations}
    (h : (CoreState.clockReadings s bytes o).2 = false \/
      (CoreState.admitOutput s bytes).isOk = true) :
    outputReadings s bytes o = CoreState.clockReadings s bytes o := by
  refine Prod.ext rfl ?_
  rcases h with h | h <;> simp [outputReadings, h]

/-! ## A charge of output -/

/-- Proves `ChargeOutputRefines`. -/
public theorem chargeOutputRefines : ChargeOutputRefines :=
  ⟨fun c bytes => (admit_output_meets c bytes).holds,
    fun c bytes r c' => (charge_output_meets c bytes).1 (r, c'),
    fun hR hT c bytes => (charge_output_meets c bytes).2
      (served_of hR hT (outputReadings_sequential (coreOf c) bytes.val))⟩
where
  admit_output_meets (c : Ctx) (bytes : U64) :
      Meets (fun r => Answers none (fun n : U64 => n.val) r
          (CoreState.admitOutput (coreOf c) bytes.val))
        (ReportableOnFailure (refusal (CoreState.admitOutput (coreOf c) bytes.val)))
        (context.Context.admit_output c bytes) := by
    have hmax := u64_le c.limits.max_output_bytes
    rw [admitOutput_eq]
    unfold context.Context.admit_output
    rcases checked_add_cases c.output bytes with ⟨t, ht, hv, hle⟩ | ⟨hn, hlt⟩
    · rw [ht, lift_bind]
      dsimp only
      by_cases hg : t > c.limits.max_output_bytes
      · have h1 : c.limits.max_output_bytes.val < t.val := (UScalar.lt_equiv _ _).mp hg
        have hm : limitAmountOf (.Required t) = amountOf (c.output.val + bytes.val) := by
          simp only [limitAmountOf, amountOf, hv, ite_eq_left hle]
        rw [ite_eq_left hg, ite_eq_right (by omega), ← hm]
        exact meets_err (field_exceeded_meets _ _ _ _) fun _ h => h
      · have h1 : t.val <= c.limits.max_output_bytes.val :=
          Nat.not_lt.mp (mt (UScalar.lt_equiv _ _).mpr hg)
        rw [ite_eq_right hg, ite_eq_left (by omega)]
        exact meets_ok hv
    · rw [hn, lift_bind]
      dsimp only
      have hm : limitAmountOf (.Bound core.num.U64.MAX) =
          amountOf (c.output.val + bytes.val) := by
        simp only [limitAmountOf, amountOf, max_val]
        rw [ite_eq_right (by omega)]
      rw [ite_eq_right (by omega), ← hm]
      exact meets_err (field_exceeded_meets _ _ _ _) fun _ h => h
  charge_output_meets (c : Ctx) (bytes : U64) :
      Meets (Charged c none (outputReadings (coreOf c) bytes.val)
          (CoreState.chargeOutput (coreOf c) bytes.val))
        (Served c (outputReadings (coreOf c) bytes.val)
          (CoreState.chargeOutput (coreOf c) bytes.val))
        (context.Context.charge_output c bytes) := by
    have hfirst : forall o, (outputReadings (coreOf c) bytes.val o).1 =
        (!o.cancelled && CoreState.readsClock (coreOf c) bytes.val) :=
      clockReadings_first _ _
    unfold context.Context.charge_output
    refine meets_bind (meets_call (pollRefines.observe_meets c bytes none).2) ?_ ?_
    · refine served_observe hfirst fun o h => ?_
      obtain ⟨p, _, _, _, hp, _, _⟩ := chargeOutput_passes h
      rw [hp]
    rintro ⟨r1, c1⟩ h1
    rw [uncurry_apply_pair]
    cases r1 with
    | Err e =>
      obtain ⟨o, f, hstep, hlast, hobs, hrep, honly⟩ := observe_err_ret h1
      have hspec : CoreState.chargeOutput (coreOf c) bytes.val o = (some f, coreOf c1) := by
        rw [chargeOutput_eq, hstep]
      simp only [branch_err, Std.bind_ok, residual_same]
      exact meets_ok ⟨o, by rw [outputReadings_eq (Or.inl hlast)]; exact hobs,
        by rw [hspec]; exact hrep, by rw [hspec], honly⟩
    | Ok u =>
      simp only [branch_ok, Std.bind_ok]
      refine meets_bind (admit_output_meets c1 bytes) ?_ fun r2 hout => ?_
      · rintro ⟨o, last, hobs, hT⟩ hn
        refine hT fun h => hn ?_
        obtain ⟨p, _, _, _, hp, ho, _⟩ := chargeOutput_passes h
        have hstep := (observe_ok_rest h1 (hfirst o) hobs).1
        obtain rfl : coreOf c1 = p := congrArg Prod.snd (hstep.symm.trans hp)
        exact (congrArg refusal ho).trans rfl
      cases ho : CoreState.admitOutput (coreOf c1) bytes.val with
      | error f =>
        -- the work is not checked, so the clock is not read again
        rw [ho] at hout
        cases r2 with
        | Ok v => exact hout.elim
        | Err e =>
          obtain ⟨o, hstep, hobs, honly⟩ := observe_ok_ret h1
          have hspec : CoreState.chargeOutput (coreOf c) bytes.val o = (some f, coreOf c1) := by
            rw [chargeOutput_eq, hstep]
            dsimp only
            rw [ho]
          have hr : outputReadings (coreOf c) bytes.val o =
              (CoreState.readsClock (coreOf c) bytes.val, false) := by
            rw [outputReadings, ← admitOutput_step hstep, ho, (clockReadings_passed hstep).1]
            exact Prod.ext rfl (Bool.and_false _)
          simp only [branch_err, Std.bind_ok, residual_same]
          exact meets_ok ⟨o, by rw [hr]; exact hobs, by rw [hspec]; exact hout, by rw [hspec],
            honly⟩
      | ok out =>
        rw [ho] at hout
        cases r2 with
        | Err e => exact hout.elim
        | Ok v =>
          have hout : v.val = out := hout
          simp only [branch_ok, Std.bind_ok]
          have hreads : forall o, observeStep (coreOf c) bytes.val o = (none, coreOf c1) ->
              outputReadings (coreOf c) bytes.val o =
                CoreState.clockReadings (coreOf c) bytes.val o := fun o hstep =>
            outputReadings_eq (Or.inr
              ((congrArg Except.isOk ((admitOutput_step hstep _).symm.trans ho)).trans rfl))
          refine meets_bind
            (meets_call (workAdmissionRefines.admit_work_meets c1 bytes none).2)
            (served_admit_work h1 hfirst (fun o hstep => congrArg Prod.snd (hreads o hstep))
              fun _ h => ?_) ?_
          · obtain ⟨p, _, work, q, hp, _, ha⟩ := chargeOutput_passes h
            exact ⟨p, work, q, hp, ha⟩
          rintro ⟨r3, c2⟩ h3
          obtain ⟨o, hstep, hobs, hans, hcore, honly⟩ := observe_admit_ret h1 h3
          have hr := hreads o hstep
          rw [uncurry_apply_pair]
          cases ha : CoreState.admitWork (coreOf c1) bytes.val o.secondReading with
          | mk x p =>
            rw [ha] at hans hcore
            dsimp only at hcore
            cases x with
            | error f =>
              have hspec : CoreState.chargeOutput (coreOf c) bytes.val o = (some f, p) := by
                rw [chargeOutput_eq, hstep]
                dsimp only
                rw [ho]
                dsimp only
                rw [ha]
              cases r3 with
              | Ok w => exact hans.elim
              | Err e =>
                simp only [branch_err, Std.bind_ok, residual_same]
                exact meets_ok ⟨o, by rw [hr]; exact hobs _ rfl, by rw [hspec]; exact hans,
                  by rw [hspec]; exact hcore, honly⟩
            | ok work =>
              have hspec : CoreState.chargeOutput (coreOf c) bytes.val o =
                  (none, { p with work := work, output := out }) := by
                rw [chargeOutput_eq, hstep]
                dsimp only
                rw [ho]
                dsimp only
                rw [ha]
              cases r3 with
              | Err e => exact hans.elim
              | Ok w =>
                have hw : w.val = work := hans
                simp only [branch_ok, Std.bind_ok]
                refine meets_ok ⟨o, by rw [hr]; exact hobs _ rfl, by rw [hspec]; exact trivial,
                  ?_, ?_⟩
                · rw [hspec, ← hcore, ← hw, ← hout]; rfl
                · unfold OnlyCharged at *
                  rw [honly]

/-- A charge of output whose own readings return. -/
public theorem charge_output_given {c : Ctx} {bytes : U64} {o : Observations} {last : Ctx}
    (h : Observes c (outputReadings (coreOf c) bytes.val o) o last)
    (hT : ReportableOnFailure (CoreState.chargeOutput (coreOf c) bytes.val o).1) :
    exists r next, context.Context.charge_output c bytes = ok (r, next) /\
      Ends none r (CoreState.chargeOutput (coreOf c) bytes.val o).1 /\
      coreOf next = (CoreState.chargeOutput (coreOf c) bytes.val o).2 /\ OnlyCharged c next /\
      next.observer = last.observer :=
  given_of (outputReadings_sequential (coreOf c) bytes.val)
    (chargeOutputRefines.charge_output_meets c bytes) h hT

end Kalyx.Proofs.ContextBudgetCore.Charging
