module

public import Kalyx.Statements.ContextBudgetCore.VectorWitnesses
import Kalyx.Proofs.ContextBudgetCore.Basics
import Kalyx.Proofs.ContextBudgetCore.Charging
import Kalyx.Proofs.ContextBudgetCore.Admission
import Mathlib.Util.CountHeartbeats

/-!
# Accounting core of the request context: proofs, frozen vectors

The theorem of `ContextVectorWitnesses`, whose type is exactly that statement.

No function of the code is unfolded here. Each vector is a result of the specification, and
the refinement theorems, or the public lemmas beside them, say that the code gives the same.
A vector names the readings of one clock and one probe, so a call that reads them comes from
the lemmas that ask for no readings but its own, and not from the statements that take
`Observable`.

Mathlib is imported so that the gate counts the heartbeats of the theorem.
-/

namespace Kalyx.Proofs.ContextBudgetCore.VectorWitnesses

open Aeneas Aeneas.Std Result
open KalyxGen.ContextBudgetCore
open Kalyx.Spec.Context
open Kalyx.Statements.ContextBudgetCore
open Kalyx.Statements.ContextBudgetCore.Vectors
open Kalyx.Proofs.ContextBudgetCore.Basics Kalyx.Proofs.ContextBudgetCore.Charging
open Kalyx.Proofs.ContextBudgetCore.Admission

/-! ## A table, row by row -/

private theorem mem_nil {A : Type} {P : A -> Prop} : forall v, List.Mem v [] -> P v := by
  intro v h
  cases h

private theorem mem_cons {A : Type} {P : A -> Prop} {a : A} {l : List A} (h : P a)
    (t : forall v, List.Mem v l -> P v) : forall v, List.Mem v (a :: l) -> P v := by
  intro v hv
  cases hv with
  | head => exact h
  | tail _ hv => exact t v hv

/-! ## The charges, on the specification -/

/-- The specification gives the result of `v` for the observations `o`, and the readings that
it makes are those that `v` lists. A reading that is not made counts as `false`. -/
private structure Follows (schedule : CoreState -> Nat -> Observations -> Prod Bool Bool)
    (spec : CoreState -> Nat -> Observations -> Prod (Option Failure) CoreState)
    (v : ChargeCase) (o : Observations) : Prop where
  cancelled : o.cancelled = v.observed.cancelled
  result : spec v.before v.amount.val o = (v.failure, v.after)
  reads : v.reads =
    (if (schedule v.before v.amount.val o).1 then [o.firstReading] else []) ++
      ((if (schedule v.before v.amount.val o).2 then [o.secondReading] else []) ++ [])
  first : (schedule v.before v.amount.val o).1 = false -> o.firstReading = false
  second : (schedule v.before v.amount.val o).2 = false -> o.secondReading = false
  deadline : (schedule v.before v.amount.val o).1 = true \/
    (schedule v.before v.amount.val o).2 = true -> v.before.hasDeadline = true
  kept : v.after.hasDeadline = v.before.hasDeadline

private theorem follows_of {schedule : CoreState -> Nat -> Observations -> Prod Bool Bool}
    {spec : CoreState -> Nat -> Observations -> Prod (Option Failure) CoreState}
    {v : ChargeCase} {o : Observations} (n : Nat) (m1 m2 : Bool) (hv : v.amount.val = n)
    (hc : o.cancelled = v.observed.cancelled) (hr : spec v.before n o = (v.failure, v.after))
    (hs : schedule v.before n o = (m1, m2))
    (hl : v.reads = (if m1 then [o.firstReading] else []) ++
      ((if m2 then [o.secondReading] else []) ++ []))
    (hk : v.after.hasDeadline = v.before.hasDeadline)
    (h1 : m1 = false -> o.firstReading = false) (h2 : m2 = false -> o.secondReading = false)
    (hd : m1 = true \/ m2 = true -> v.before.hasDeadline = true) :
    Follows schedule spec v o := by
  subst hv
  constructor
  · exact hc
  · exact hr
  · rw [hs]; exact hl
  · rw [hs]; exact h1
  · rw [hs]; exact h2
  · rw [hs]; exact hd
  · exact hk

/-! A sum that no `u64` holds is reported with the largest one as a bound. The two vectors
next to `2 ^ 64` take these equations, so that no number is unfolded. -/

private theorem amountOf_overflow {total : Nat} (h : counterMax < total) :
    amountOf total = .bound counterMax := by
  unfold amountOf
  exact ite_eq_right (Nat.not_le.mpr h)

private theorem charge_overflow {s p : CoreState} {amount : Nat} {o : Observations}
    (h : observeStep s amount o = (none, p)) (hd : (p.hasDeadline && o.secondReading) = false)
    (hn : counterMax < p.work + amount) :
    CoreState.charge s amount o =
      (some (fieldExceeded .work p.limits.maxWork (.bound counterMax)), p) := by
  have h1 : Not (p.work + amount <= counterMax) := Nat.not_le.mpr hn
  have ha : CoreState.admitWork p amount o.secondReading =
      (.error (fieldExceeded .work p.limits.maxWork (.bound counterMax)), p) := by
    rw [← amountOf_overflow hn]
    unfold CoreState.admitWork
    exact (ite_eq_right (by simp [h1])).trans (ite_eq_right (by simp [hd]))
  rw [charge_eq, h]
  dsimp only
  rw [ha]

private theorem chargeOutput_overflow {s p : CoreState} {bytes : Nat} {o : Observations}
    (h : observeStep s bytes o = (none, p)) (hn : counterMax < p.output + bytes) :
    CoreState.chargeOutput s bytes o =
      (some (fieldExceeded .outputBytes p.limits.maxOutputBytes (.bound counterMax)), p) := by
  have h1 : Not (p.output + bytes <= counterMax) := Nat.not_le.mpr hn
  have ha : CoreState.admitOutput p bytes =
      .error (fieldExceeded .outputBytes p.limits.maxOutputBytes (.bound counterMax)) := by
    rw [← amountOf_overflow hn]
    unfold CoreState.admitOutput
    exact ite_eq_right (by simp [h1])
  rw [chargeOutput_eq, h]
  dsimp only
  rw [ha]

/-- The probe has answered `true`, and nothing else is observed. -/
private def stopped : Observations := { calm with cancelled := true }

private theorem charges_follow : forall v, List.Mem v charges ->
    exists o, Follows CoreState.clockReadings CoreState.charge v o := by
  refine mem_cons ?_ (mem_cons ?_ (mem_cons ?_ (mem_cons ?_ (mem_cons ?_ (mem_cons ?_
    (mem_cons ?_ (mem_cons ?_ (mem_cons ?_ (mem_cons ?_ mem_nil)))))))))
  · refine ⟨calm, follows_of 4 false false (by simp) rfl rfl rfl rfl rfl ?_ ?_ ?_⟩ <;> decide
  · refine ⟨calm, follows_of 6 false false (by simp) rfl rfl rfl rfl rfl ?_ ?_ ?_⟩ <;> decide
  · refine ⟨calm, follows_of 3 false false (by simp) rfl rfl rfl rfl rfl ?_ ?_ ?_⟩ <;> decide
  · have hr := charge_overflow (s := { idle small with work := 8 })
      (p := { idle small with work := 8 }) (amount := 18446744073709551615) (o := calm) rfl rfl (by
        show counterMax < 8 + 18446744073709551615
        rw [counterMax_eq]; norm_num)
    refine ⟨calm, follows_of 18446744073709551615 false false (by simp) rfl (hr.trans rfl)
      rfl rfl rfl ?_ ?_ ?_⟩ <;> decide
  · refine ⟨stopped, follows_of 100 false false (by simp) rfl rfl rfl rfl rfl ?_ ?_ ?_⟩ <;>
      decide
  · refine ⟨lateSecond, follows_of 11 false true (by simp) rfl rfl rfl rfl rfl ?_ ?_ ?_⟩ <;>
      decide
  · refine ⟨calm, follows_of 1 false false (by simp) rfl rfl rfl rfl rfl ?_ ?_ ?_⟩ <;> decide
  · refine ⟨calm, follows_of 1 true false (by simp) rfl rfl rfl rfl rfl ?_ ?_ ?_⟩ <;> decide
  · refine ⟨calm, follows_of 1 true false (by simp) rfl rfl rfl rfl rfl ?_ ?_ ?_⟩ <;> decide
  · refine ⟨calm, follows_of 64 true false (by simp) rfl rfl rfl rfl rfl ?_ ?_ ?_⟩ <;> decide

private theorem outputs_follow : forall v, List.Mem v outputs ->
    exists o, Follows outputReadings CoreState.chargeOutput v o := by
  refine mem_cons ?_ (mem_cons ?_ (mem_cons ?_ (mem_cons ?_ (mem_cons ?_ mem_nil))))
  · refine ⟨calm, follows_of 7 false false (by simp) rfl rfl rfl rfl rfl ?_ ?_ ?_⟩ <;> decide
  · refine ⟨calm, follows_of 5 false false (by simp) rfl rfl rfl rfl rfl ?_ ?_ ?_⟩ <;> decide
  · refine ⟨calm, follows_of 2 false false (by simp) rfl rfl rfl rfl rfl ?_ ?_ ?_⟩ <;> decide
  · refine ⟨lateSecond, follows_of 4 false true (by simp) rfl rfl rfl rfl rfl ?_ ?_ ?_⟩ <;>
      decide
  · have hr := chargeOutput_overflow (s := written) (p := { written with credit := 0 })
      (bytes := 18446744073709551615) (o := calm) rfl (by
        show counterMax < 5 + 18446744073709551615
        rw [counterMax_eq]; norm_num)
    refine ⟨calm, follows_of 18446744073709551615 true false (by simp) rfl (hr.trans rfl)
      rfl rfl rfl ?_ ?_ ?_⟩ <;> decide

/-! ## The readings of a table, as the statements about charges take them -/

private theorem clockReads_split {made : Bool} {deadline : U64} {due : Option U64}
    {clock : ClockHandle} {reached : Bool} {rest : List Bool} {after : ClockHandle}
    (hd : made = true -> due = some deadline) (hn : made = false -> reached = false)
    (h : ClockReads deadline clock ((if made then [reached] else []) ++ rest) after) :
    exists between, ClockRead made due clock reached between /\
      ClockReads deadline between rest after := by
  cases made with
  | false => exact ⟨clock, ⟨hn rfl, rfl⟩, h⟩
  | true =>
    obtain ⟨time, next, hk, hr, h⟩ := h
    exact ⟨next, ⟨time, deadline, hk, hd rfl, hr⟩, h⟩

private theorem observes_of {c : Ctx} {deadline : U64} {clock : ClockHandle} {probe : ProbeHandle}
    {o : Observations} {schedule : Prod Bool Bool} {reads : List Bool}
    (hp : pollProbe c.observer.probe = ok (o.cancelled, probe))
    (hk : ClockReads deadline c.observer.clock reads clock)
    (hr : reads = (if schedule.1 then [o.firstReading] else []) ++
      ((if schedule.2 then [o.secondReading] else []) ++ []))
    (h1 : schedule.1 = false -> o.firstReading = false)
    (h2 : schedule.2 = false -> o.secondReading = false)
    (hd : schedule.1 = true \/ schedule.2 = true -> c.deadline = some deadline) :
    Observes c schedule o { c with observer := { clock := clock, probe := probe } } := by
  subst hr
  obtain ⟨between, hk1, hk⟩ := clockReads_split (fun h => hd (Or.inl h)) h1 hk
  obtain ⟨last, hk2, hk⟩ := clockReads_split (fun h => hd (Or.inr h)) h2 hk
  obtain rfl : clock = last := hk
  exact ⟨hp, between, hk1, hk2⟩

/-- A charge that does as the specification for the readings that it gets has every vector on
which the specification gives the result. -/
private theorem holds_of {schedule : CoreState -> Nat -> Observations -> Prod Bool Bool}
    {spec : CoreState -> Nat -> Observations -> Prod (Option Failure) CoreState}
    {call : Ctx -> U64 -> Result (Prod (core.result.Result Unit Err) Ctx)}
    (hcall : forall (c : Ctx) (amount : U64) (o : Observations) (last : Ctx),
      Observes c (schedule (coreOf c) amount.val o) o last ->
      ReportableOnFailure (spec (coreOf c) amount.val o).1 ->
      exists r next, call c amount = ok (r, next) /\
        Ends none r (spec (coreOf c) amount.val o).1 /\
        coreOf next = (spec (coreOf c) amount.val o).2 /\ OnlyCharged c next /\
        next.observer = last.observer)
    {v : ChargeCase} {o : Observations} (h : Follows schedule spec v o)
    (hT : ReportableOnFailure v.failure) : v.Holds call := by
  rintro deadline c clock probe ⟨hs, hd⟩ hp hk
  rw [← h.cancelled] at hp
  have hobs := observes_of hp hk h.reads h.first h.second
    fun hm => hd.trans (ite_eq_left (h.deadline hm))
  have hr := h.result
  rw [← hs] at hobs hr
  obtain ⟨r, next, hq, hend, hcore, honly, hob⟩ :=
    hcall c v.amount o _ hobs (by rw [hr]; exact hT)
  rw [hr] at hend hcore
  have hdue : next.deadline = c.deadline := by rw [honly]
  exact ⟨r, next, hq, hend, ⟨hcore, hdue.trans (hd.trans (by rw [h.kept]))⟩,
    ⟨by rw [honly], by rw [honly]⟩, hob⟩

/-! ## Vectors 1 to 4, 12, 16 and 17 -/

private theorem overrun_vectors :
    forall v, List.Mem v [(0#u64, 4032), (64#u64, 4032), (4032#u64, 4032), (50000#u64, 50000)] ->
      ReturnsAs (fun n : U64 => n.val) (context.overrun_bound v.1) v.2 := by
  have row : forall (x : U64) (n out : Nat), x.val = n -> overrunBound n = out ->
      ReturnsAs (fun n : U64 => n.val) (context.overrun_bound x) out := by
    intro x n out hx h
    subst hx
    subst h
    exact overrunBoundRefines.2.2 x
  refine mem_cons ?_ (mem_cons ?_ (mem_cons ?_ (mem_cons ?_ mem_nil)))
  · exact row _ 0 _ (by simp) rfl
  · exact row _ 64 _ (by simp) rfl
  · exact row _ 4032 _ (by simp) rfl
  · exact row _ 50000 _ (by simp) rfl

private theorem deadline_vector : forall (c : Ctx) (due : U64), coreOf c = passed ->
    exists next, context.Context.with_deadline c due = ok next /\
      At due { timed small with credit := 0 } next /\ KeepsFrames c next /\
      next.observer = c.observer := by
  intro c due hc
  obtain ⟨next, h, hs, hn⟩ := deadlineRefines.1 c due
  rw [hc] at hs
  exact ⟨next, h, ⟨hs, (congrArg context.Context.deadline hn).trans rfl⟩,
    ⟨(congrArg context.Context.frames hn).trans rfl,
      (congrArg context.Context.entered hn).trans rfl⟩,
    (congrArg context.Context.observer hn).trans rfl⟩

private theorem polled_succ {n : Nat} {c c1 : Ctx}
    (h : context.Context.poll_deadline c 1#u64 = ok (false, c1)) :
    polled (n + 1) c = polled n c1 := by
  rw [polled]
  refine (bind_of_ok h _).trans ?_
  rfl

private theorem onlyCharged_trans {a b c : Ctx} (h1 : OnlyCharged a b) (h2 : OnlyCharged b c) :
    OnlyCharged a c := by
  unfold OnlyCharged at *
  rw [h2, h1]

/-- The polls that the credit covers do not read the clock. -/
private theorem polled_counts : forall (n : Nat) (c : Ctx), c.deadline.isSome = true ->
    c.expired = false -> n <= c.credit.val ->
    exists next, polled n c = ok next /\
      coreOf next = { coreOf c with credit := c.credit.val - n } /\ OnlyCharged c next /\
      next.observer = c.observer := by
  intro n
  induction n with
  | zero =>
    intro c _ _ _
    exact ⟨c, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    intro c hd he hn
    have h1 : (1#u64 : U64).val = 1 := by simp
    have h0 : Ne c.credit.val 0 := by omega
    have hr : CoreState.readsClock (coreOf c) (1#u64 : U64).val = false := by
      rw [h1]
      simp [CoreState.readsClock, coreOf, h0, largeCharge]
    obtain ⟨b, c1, hq, hs, hb, ho, hob⟩ := poll_deadline_given (c := c) (amount := 1#u64)
      (first := false) (after := c.observer.clock) (by rw [hr]; exact ⟨rfl, rfl⟩)
    have hs : coreOf c1 = { coreOf c with credit := c.credit.val - 1 } := by
      rw [hs, CoreState.poll, hr]
      simp [coreOf, hd, he]
    have hb : b = false := by
      rw [hb, hs]
      simp [coreOf, he]
    subst hb
    have hc : c1.credit.val = c.credit.val - 1 := congrArg CoreState.credit hs
    obtain ⟨next, hp, hs1, ho1, hob1⟩ := ih c1 ((congrArg CoreState.hasDeadline hs).trans hd)
      ((congrArg CoreState.expired hs).trans he) (by omega)
    have hn1 : c1.credit.val - n = c.credit.val - (n + 1) := by omega
    refine ⟨next, (polled_succ hq).trans hp, ?_, onlyCharged_trans ho ho1, hob1.trans hob⟩
    rw [hs1, hn1]
    exact congrArg (fun s => ({ s with credit := c.credit.val - (n + 1) } : CoreState)) hs

private theorem credit_vector : forall deadline c, At deadline (timed large) c ->
    exists next, polled 63 c = ok next /\ At deadline { timed large with credit := 0 } next /\
      KeepsFrames c next /\ next.observer = c.observer := by
  rintro deadline c ⟨hs, hd⟩
  have hc : c.credit.val = 63 := congrArg CoreState.credit hs
  obtain ⟨next, hq, hs1, ho, hob⟩ := polled_counts 63 c (congrArg CoreState.hasDeadline hs)
    (congrArg CoreState.expired hs) (Nat.le_of_eq hc.symm)
  have h0 : c.credit.val - 63 = 0 := by omega
  have hdue : next.deadline = c.deadline := by rw [ho]
  refine ⟨next, hq, ⟨?_, hdue.trans hd⟩, ⟨by rw [ho], by rw [ho]⟩, hob⟩
  rw [hs1, h0]
  exact congrArg (fun s => ({ s with credit := 0 } : CoreState)) hs

private theorem read_vector : forall deadline c clock,
    At deadline { timed large with credit := 0 } c ->
    ClockReads deadline c.observer.clock [false] clock ->
    exists next, polled 1 c = ok next /\ At deadline (timed large) next /\
      KeepsFrames c next /\ next.observer = { c.observer with clock := clock } := by
  rintro deadline c clock ⟨hs, hd⟩ ⟨time, clock1, ht, hl, hk⟩
  obtain rfl : clock = clock1 := hk
  have h1 : (1#u64 : U64).val = 1 := by simp
  have hr : CoreState.readsClock (coreOf c) (1#u64 : U64).val = true := by rw [h1, hs]; rfl
  obtain ⟨b, next, hq, hs1, hb, ho, hob⟩ := poll_deadline_given (c := c) (amount := 1#u64)
    (first := false) (after := clock) (by rw [hr]; exact ⟨time, deadline, ht, hd, hl⟩)
  have hs1 : coreOf next = timed large := by rw [hs1, h1, hs]; rfl
  have hb : b = false := by rw [hb, hs1]; rfl
  subst hb
  have hdue : next.deadline = c.deadline := by rw [ho]
  exact ⟨next, (polled_succ (n := 0) hq).trans rfl, ⟨hs1, hdue.trans hd⟩,
    ⟨by rw [ho], by rw [ho]⟩, hob⟩

/-! ## Vectors 23 to 37 -/

private theorem check_vectors (c : Ctx) (hc : coreOf c = idle wide) :
    forall v, List.Mem v checks -> ReportableOnFailure v.2.2 ->
      exists r, context.Context.check c v.1 v.2.1 = ok r /\ Ends none r v.2.2 := by
  have row : forall (field : LimitField) (x : U64) (n : Nat) (out : Option Failure),
      x.val = n -> CoreState.check (idle wide) field n = out ->
      CoreState.check (idle wide) field x.val = out := by
    intro field x n out hx h
    rw [hx]; exact h
  have key : forall v, List.Mem v checks ->
      CoreState.check (idle wide) (limitFieldOf v.1) v.2.1.val = v.2.2 := by
    refine mem_cons ?_ (mem_cons ?_ (mem_cons ?_ (mem_cons ?_ (mem_cons ?_ (mem_cons ?_
      mem_nil)))))
    · exact row _ _ 257 _ (by simp) rfl
    · exact row _ _ 258 _ (by simp) rfl
    · exact row _ _ 1099511627776 _ (by simp) rfl
    · exact row _ _ 1099511627777 _ (by simp) rfl
    · exact row _ _ 6 _ (by simp) rfl
    · exact row _ _ 21 _ (by simp) rfl
  intro v hv hT
  have m := (checksRefine.2 c v.1 none).1 v.2.1
  rw [hc, key v hv] at m
  exact m hT

private theorem width_vectors (c : Ctx) (hc : coreOf c = idle wide) :
    forall v, List.Mem v widths -> ReportableOnFailure v.2.2.2 ->
      exists r, context.Context.check_width_at c v.1 v.2.1 v.2.2.1 none = ok r /\
        Ends none r v.2.2.2 := by
  have row : forall (field : LimitField) (x : U64) (y : Option U64) (n : Nat) (m : Option Nat)
      (out : Option Failure), x.val = n -> (y.map fun n => n.val) = m ->
      CoreState.checkWidth (idle wide) field n m = out ->
      CoreState.checkWidth (idle wide) field x.val (y.map fun n => n.val) = out := by
    intro field x y n m out hx hy h
    rw [hx, hy]; exact h
  have key : forall v, List.Mem v widths ->
      CoreState.checkWidth (idle wide) (limitFieldOf v.1) v.2.1.val
        (v.2.2.1.map fun n => n.val) = v.2.2.2 := by
    refine mem_cons ?_ (mem_cons ?_ (mem_cons ?_ (mem_cons ?_ mem_nil)))
    · exact row _ _ _ 100 (some 100) _ (by simp) (by simp) rfl
    · exact row _ _ _ 100 (some 101) _ (by simp) (by simp) rfl
    · exact row _ _ _ 1 (some 5) _ (by simp) (by simp) rfl
    · exact row _ _ _ 100 none _ (by simp) (by simp) rfl
  intro v hv hT
  have m := (checksRefine.2 c v.1 none).2.2 v.2.1 v.2.2.1
  rw [hc, key v hv] at m
  exact m hT

private theorem bound_vectors (c : Ctx) (hc : coreOf c = idle wide) :
    forall v, List.Mem v bounds -> Reportable ->
      exists r, context.Context.check_bound_at c v.1 none none = ok r /\
        Ends none r (some v.2) := by
  have key : forall v, List.Mem v bounds ->
      CoreState.checkBound (idle wide) (limitFieldOf v.1) none = some v.2 := by
    refine mem_cons ?_ (mem_cons ?_ (mem_cons ?_ mem_nil)) <;> rfl
  intro v hv hT
  have m := (checksRefine.2 c v.1 none).2.1 none
  have hs : CoreState.checkBound (coreOf c) (limitFieldOf v.1)
      ((none : Option U64).map fun n => n.val) = some v.2 := by
    rw [hc]; exact key v hv
  rw [hs] at m
  exact m fun _ => hT

private theorem parameter_vector : Reportable -> forall c : Ctx,
    exists label r, error.text (toStr "rows") = ok label /\
      context.Context.check_parameter c (toStr "rows") 4#u64 5#u64 = ok r /\
      Ends none r (some (.resourceLimit (.parameter label) none 4 (.required 5))) := by
  intro hT c
  obtain ⟨label, r, hl, h, he⟩ := checkParameterRefines.1 hT c (toStr "rows") 4#u64 5#u64
  have h4 : (4#u64 : U64).val = 4 := by simp
  have h5 : (5#u64 : U64).val = 5 := by simp
  rw [h4, h5] at he
  exact ⟨label, r, hl, h, he⟩

private theorem storage_vector : Reportable -> forall c, coreOf c = idle small ->
    exists r, context.Context.check_storage c { nodes := 6#u64, bytes := 25#u64 } .Value = ok r /\
      Ends none r (some (retainedExceeded false 5 (.required 6) .value)) := by
  intro hT c hc
  have hs : storageOf { nodes := 6#u64, bytes := 25#u64 } = { nodes := 6, bytes := 25 } := by
    simp [storageOf]
  have m := storageAdmissionRefines.2.2.2 c { nodes := 6#u64, bytes := 25#u64 } .Value none
  have ho : CoreState.checkStorage (coreOf c) (storageOf { nodes := 6#u64, bytes := 25#u64 })
      (limitScopeOf .Value) = some (retainedExceeded false 5 (.required 6) .value) := by
    rw [hc, hs]; rfl
  rw [ho] at m
  exact m fun _ => hT

/-! ## Vectors 38 to 44 -/

private theorem reservation_vectors : forall v, List.Mem v reservations ->
    ReportableOnFailure (refusal v.2.2.1) -> forall c, coreOf c = v.1 ->
      exists r next, context.Context.reserve c v.2.1 = ok (r, next) /\
        Answers none reservedOf r v.2.2.1 /\ coreOf next = v.2.2.2 /\ OnlyReserved c next := by
  have row : forall (s : CoreState) (x : context.storage.Storage) (cost : Storage)
      (out : Prod (Except Failure Reserved) CoreState), storageOf x = cost ->
      CoreState.reserve s cost = out -> CoreState.reserve s (storageOf x) = out := by
    intro s x cost out hx h
    rw [hx]; exact h
  have three : Not (({ nodes := 3, bytes := 12 } : Storage) = Storage.zero) :=
    fun h => absurd (congrArg Storage.nodes h) (by decide)
  have three1 : Not (({ nodes := 3, bytes := 1 } : Storage) = Storage.zero) :=
    fun h => absurd (congrArg Storage.nodes h) (by decide)
  have one : Not (({ nodes := 1, bytes := 9 } : Storage) = Storage.zero) :=
    fun h => absurd (congrArg Storage.nodes h) (by decide)
  have key : forall v, List.Mem v reservations ->
      CoreState.reserve v.1 (storageOf v.2.1) = (v.2.2.1, v.2.2.2) := by
    refine mem_cons ?_ (mem_cons ?_ (mem_cons ?_ (mem_cons ?_ mem_nil)))
    · refine row _ _ { nodes := 0, bytes := 0 } _ (by simp [storageOf]) ?_
      exact reserve_zero rfl
    · refine row _ _ { nodes := 3, bytes := 12 } _ (by simp [storageOf]) ?_
      exact reserve_admitted (total := { nodes := 3, bytes := 12 }) three rfl
    · refine row _ _ { nodes := 3, bytes := 1 } _ (by simp [storageOf]) ?_
      exact reserve_refused three1 rfl
    · refine row _ _ { nodes := 1, bytes := 9 } _ (by simp [storageOf]) ?_
      exact reserve_refused one rfl
  intro v hv hT c hc
  have hs : CoreState.reserve (coreOf c) (storageOf v.2.1) = (v.2.2.1, v.2.2.2) := by
    rw [hc]; exact key v hv
  obtain ⟨r, next, h, ha, hn, ho⟩ := reservationsRefine.1 c v.2.1 (by rw [hs]; exact hT)
  rw [hs] at ha hn
  exact ⟨r, next, h, ha, hn, ho⟩

private theorem release_vector : forall c, coreOf c = held ->
    ReturnsAs storageOf (context.Context.retained c) { nodes := 3, bytes := 12 } /\
    exists next,
      context.Context.release c { cost := { nodes := 3#u64, bytes := 12#u64 } } = ok next /\
      coreOf next = idle small /\ OnlyReserved c next := by
  intro c hc
  constructor
  · have h := (accessorsRefine.2.1 c).2.2.2
    rw [hc] at h
    exact h
  · obtain ⟨next, h, hs, ho⟩ :=
      reservationsRefine.2 c { cost := { nodes := 3#u64, bytes := 12#u64 } }
    have hr : reservedOf { cost := { nodes := 3#u64, bytes := 12#u64 } } =
        { cost := { nodes := 3, bytes := 12 } } := by simp [reservedOf, storageOf]
    rw [hc, hr] at hs
    exact ⟨next, h, hs, ho⟩

private theorem lower_vector : ReturnsAs storageOf
    (context.lower { nodes := 4#u64, bytes := 12#u64 } { nodes := 1#u64, bytes := 20#u64 })
    { nodes := 1, bytes := 12 } := by
  have h := (storageArithmeticRefines.2 { nodes := 4#u64, bytes := 12#u64 }
    { nodes := 1#u64, bytes := 20#u64 }).2.2.1
  have h1 : storageOf { nodes := 4#u64, bytes := 12#u64 } = { nodes := 4, bytes := 12 } := by
    simp [storageOf]
  have h2 : storageOf { nodes := 1#u64, bytes := 20#u64 } = { nodes := 1, bytes := 20 } := by
    simp [storageOf]
  rw [h1, h2] at h
  exact h

private theorem timeout_vector : forall c clock, coreOf c = idle small ->
    readClock c.observer.clock = ok (18446744073709551614#u64, clock) ->
    exists next, context.Context.with_timeout c 5#u64 = ok next /\
      At 18446744073709551615#u64 { timed small with credit := 0 } next /\ KeepsFrames c next /\
      next.observer = { c.observer with clock := clock } := by
  intro c clock hs hk
  obtain ⟨next, h, time, clock1, due, hk1, hdue, hs1, hn⟩ :=
    (with_timeout_meets c 5#u64).holds ⟨_, hk⟩
  have hread := Result.ok_injective (hk1.symm.trans hk)
  obtain rfl : time = 18446744073709551614#u64 := congrArg Prod.fst hread
  obtain rfl : clock1 = clock := congrArg Prod.snd hread
  obtain rfl : due = 18446744073709551615#u64 := by
    apply UScalar.eq_of_val_eq
    rw [hdue, CoreState.timeoutDeadline, counterMax_eq]
    simp
  refine ⟨next, h, ⟨?_, (congrArg context.Context.deadline hn).trans rfl⟩,
    ⟨(congrArg context.Context.frames hn).trans rfl,
      (congrArg context.Context.entered hn).trans rfl⟩,
    (congrArg context.Context.observer hn).trans rfl⟩
  rw [hs1, hs]; rfl

/-! ## The statement -/

/-- Proves `ContextVectorWitnesses`. -/
public theorem contextVectorWitnesses : ContextVectorWitnesses := by
  refine ⟨overrun_vectors, fun v hv hT => ?_, fun v hv hT => ?_, deadline_vector, credit_vector,
    read_vector, fun c hc => ⟨check_vectors c hc, width_vectors c hc, bound_vectors c hc⟩,
    parameter_vector, storage_vector, reservation_vectors, release_vector, lower_vector,
    timeout_vector⟩
  · obtain ⟨o, h⟩ := charges_follow v hv
    exact holds_of (fun _ _ _ _ hobs hT => charge_at_given none hobs hT) h hT
  · obtain ⟨o, h⟩ := outputs_follow v hv
    exact holds_of (fun _ _ _ _ hobs hT => charge_output_given hobs hT) h hT

end Kalyx.Proofs.ContextBudgetCore.VectorWitnesses
