module

public import Kalyx.Statements.Context.Core
import Mathlib.Util.CountHeartbeats

/-!
# Request context accounting core: proofs

One theorem for each registered statement of `Kalyx.Statements.Context.Core`,
whose type is exactly that statement. Mathlib is imported so that the gate
counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.Context.Core

open Kalyx.Spec.Context Kalyx.Statements.Context

/-! ## Private helpers for polling, admission, limits and scopes -/

private theorem poll_fields (s : CoreState) (amount : Nat) (r : Bool) :
    (CoreState.poll s amount r).limits = s.limits /\
    (CoreState.poll s amount r).work = s.work /\
    (CoreState.poll s amount r).output = s.output /\
    (CoreState.poll s amount r).hasDeadline = s.hasDeadline /\
    (CoreState.poll s amount r).framesTotal = s.framesTotal /\
    (CoreState.poll s amount r).temporaries = s.temporaries := by
  unfold CoreState.poll; split; simp; split <;> simp

private theorem poll_of_not_hasDeadline (s : CoreState) (amount : Nat) (r : Bool)
    (h : s.hasDeadline = false) : CoreState.poll s amount r = s := by
  simp [CoreState.poll, CoreState.readsClock, h]

private theorem poll_of_expired (s : CoreState) (amount : Nat) (r : Bool)
    (h : s.expired = true) : CoreState.poll s amount r = s := by
  simp [CoreState.poll, CoreState.readsClock, h]

private theorem poll_of_readsClock_false (s : CoreState) (amount : Nat) (r1 r2 : Bool)
    (h : CoreState.readsClock s amount = false) :
    CoreState.poll s amount r1 = CoreState.poll s amount r2 := by
  simp [CoreState.poll, h]

private theorem poll_withBudget (s : CoreState) (w amount : Nat) (r : Bool) :
    CoreState.poll (s.withBudget w) amount r = (CoreState.poll s amount r).withBudget w := by
  have hrc : CoreState.readsClock (s.withBudget w) amount = CoreState.readsClock s amount := rfl
  unfold CoreState.poll; rw [hrc]; split
  { rfl }
  { by_cases h : s.hasDeadline && !s.expired <;> simp [CoreState.withBudget, h] }

private theorem poll_valid (s : CoreState) (amount : Nat) (r : Bool) (h : s.Valid) :
    (CoreState.poll s amount r).Valid := by
  have pf := poll_fields s amount r
  have hcr : (CoreState.poll s amount r).credit < pollWindow := by
    unfold CoreState.poll; split
    { split <;> simp [pollWindow] }
    { split; { dsimp; have := h.2.2.2.1; omega }; exact h.2.2.2.1 }
  exact And.intro (by rw [pf.1]; exact h.1)
    (And.intro (by rw [pf.2.1, pf.1]; exact h.2.1)
      (And.intro (by rw [pf.2.2.1, pf.1]; exact h.2.2.1)
        (And.intro hcr (And.intro (by rw [pf.2.2.2.2.1, pf.2.2.2.2.2, pf.1]; exact h.2.2.2.2.1)
          (by rw [pf.2.2.2.2.1, pf.2.2.2.2.2, pf.1]; exact h.2.2.2.2.2)))))

private theorem fit_within_spec (a b c allowed n : Nat)
    (h : CoreState.fit a b c allowed = .within n) :
    n = a + b + c /\ a + b + c <= counterMax /\ a + b + c <= allowed := by
  unfold CoreState.fit at h
  by_cases h1 : a + b + c > counterMax
  { simp [h1] at h }
  { by_cases h2 : a + b + c > allowed
    { simp [h1, h2] at h }
    { simp only [h1, h2, ite_false, Fit.within.injEq] at h
      exact And.intro h.symm (And.intro (by omega) (by omega)) } }

private theorem admit_ok_spec (s : CoreState) (frames cost total : Storage)
    (scope : LimitScope) (h : CoreState.admit s frames cost scope = .ok total) :
    total.nodes = frames.nodes + s.temporaries.nodes + cost.nodes /\
    total.bytes = frames.bytes + s.temporaries.bytes + cost.bytes /\
    total.nodes <= s.limits.maxNodes /\ total.bytes <= s.limits.maxStorageBytes := by
  unfold CoreState.admit at h
  cases hf1 : CoreState.fit frames.nodes s.temporaries.nodes cost.nodes s.limits.maxNodes with
  | over _ => rw [hf1] at h; cases h
  | within n =>
    rw [hf1] at h
    cases hf2 : CoreState.fit frames.bytes s.temporaries.bytes cost.bytes s.limits.maxStorageBytes with
    | over _ => rw [hf2] at h; cases h
    | within b =>
      rw [hf2] at h; injection h with heq; rw [<- heq]
      have h1 := fit_within_spec _ _ _ _ _ hf1
      have h2 := fit_within_spec _ _ _ _ _ hf2
      exact And.intro h1.1 (And.intro h2.1
        (And.intro (by rw [h1.1]; exact h1.2.2) (by rw [h2.1]; exact h2.2.2)))

private theorem bool_and_le_false {x a b : Nat} (h : a < x \/ b < x) :
    (decide (x <= a) && decide (x <= b)) = false := by
  cases h with
  | inl h1 =>
    have hn : Not (x <= a) := by omega
    simp [hn]
  | inr h2 =>
    have hn : Not (x <= b) := by omega
    simp [hn]

private theorem scopeValid_fieldExceeded (f : LimitField) (a : Nat) (m : LimitAmount)
    (h1 : f != .nodes) (h2 : f != .storageBytes) : (fieldExceeded f a m).ScopeValid := by
  cases f <;> first | exact absurd h1 (by decide) | exact absurd h2 (by decide) |
    simp [fieldExceeded, Failure.ScopeValid]

private theorem admit_error_scopeValid (s : CoreState) (frames cost : Storage)
    (scope : LimitScope) (err : Failure)
    (h : CoreState.admit s frames cost scope = .error err) : err.ScopeValid := by
  unfold CoreState.admit at h
  cases hf1 : CoreState.fit frames.nodes s.temporaries.nodes cost.nodes s.limits.maxNodes with
  | over _ => rw [hf1] at h; injection h with heq; rw [<- heq]; simp [retainedExceeded, Failure.ScopeValid]
  | within _ =>
    rw [hf1] at h
    cases hf2 : CoreState.fit frames.bytes s.temporaries.bytes cost.bytes s.limits.maxStorageBytes with
    | over _ => rw [hf2] at h; injection h with heq; rw [<- heq]; simp [retainedExceeded, Failure.ScopeValid]
    | within _ => rw [hf2] at h; cases h

private theorem admitWork_error_spec (s : CoreState) (amount : Nat) (r : Bool)
    (err : Failure) (s' : CoreState)
    (h : CoreState.admitWork s amount r = (.error err, s')) :
    s'.limits = s.limits /\ s'.work = s.work /\ s'.output = s.output /\
    s'.framesTotal = s.framesTotal /\ s'.temporaries = s.temporaries /\
    s'.hasDeadline = s.hasDeadline /\ err.ScopeValid /\ (s.Valid -> s'.Valid) := by
  unfold CoreState.admitWork at h
  by_cases h1 : s.work + amount <= counterMax && s.work + amount <= s.limits.maxWork
  { simp [h1] at h }
  { by_cases h2 : s.hasDeadline && r
    { simp only [h1, h2, Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq,
        Except.error.injEq] at h
      rw [<- h.1, <- h.2]
      exact And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
        (And.intro rfl (And.intro trivial (fun hv => And.intro hv.1 (And.intro hv.2.1
          (And.intro hv.2.2.1 (And.intro hv.2.2.2.1 (And.intro hv.2.2.2.2.1 hv.2.2.2.2.2))))))))))) }
    { simp only [h1, h2, Bool.false_eq_true, ite_false, Prod.mk.injEq, Except.error.injEq] at h
      rw [<- h.1, <- h.2]
      exact And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
        (And.intro rfl (And.intro (scopeValid_fieldExceeded .work _ _ (by decide) (by decide)) id)))))) } }

private theorem admitWork_ok_spec (s : CoreState) (amount : Nat) (r : Bool)
    (nw : Nat) (s' : CoreState) (h : CoreState.admitWork s amount r = (.ok nw, s')) :
    nw = s.work + amount /\ s' = s /\
    s.work + amount <= counterMax /\ s.work + amount <= s.limits.maxWork := by
  unfold CoreState.admitWork at h
  by_cases h1 : s.work + amount <= counterMax && s.work + amount <= s.limits.maxWork
  { simp only [h1, ite_true, Prod.mk.injEq, Except.ok.injEq] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact And.intro h.1.symm (And.intro h.2.symm (And.intro h1.1 h1.2)) }
  { by_cases h2 : s.hasDeadline && r <;> simp [h1, h2] at h }

private theorem check_scopeValid (s : CoreState) (f : LimitField) (v : Nat) (err : Failure)
    (h : CoreState.check s f v = some err) : err.ScopeValid := by
  cases f with
  | nodes =>
    unfold CoreState.check CoreState.checkStorage at h
    cases ha : CoreState.admit s s.framesTotal { nodes := v, bytes := 0 } .value with
    | ok _ => simp [ha] at h
    | error e => simp [ha] at h; rw [<- h]; exact admit_error_scopeValid _ _ _ _ e ha
  | storageBytes =>
    unfold CoreState.check CoreState.checkStorage at h
    cases ha : CoreState.admit s s.framesTotal { nodes := 0, bytes := v } .value with
    | ok _ => simp [ha] at h
    | error e => simp [ha] at h; rw [<- h]; exact admit_error_scopeValid _ _ _ _ e ha
  | work | inputBytes | outputBytes | depth | integerBits | exponent | frames =>
    dsimp only [CoreState.check] at h; split at h
    { injection h with heq; rw [<- heq]; exact scopeValid_fieldExceeded _ _ _ (by decide) (by decide) }
    { cases h }

private theorem checkBound_scopeValid (s : CoreState) (f : LimitField) (v : Option Nat)
    (err : Failure) (h : CoreState.checkBound s f v = some err) : err.ScopeValid := by
  cases v with
  | some x => exact check_scopeValid s f x err h
  | none =>
    cases f <;> simp [CoreState.checkBound] at h <;> rw [<- h] <;>
      first | exact scopeValid_fieldExceeded _ _ _ (by decide) (by decide)
            | simp [retainedExceeded, Failure.ScopeValid]

/-- Unified characterization of `CoreState.charge`: fields, validity, and failure scope. -/
private theorem charge_spec (s : CoreState) (amount : Nat) (o : Observations) :
    (CoreState.charge s amount o).2.limits = s.limits /\
    (s.Valid -> (CoreState.charge s amount o).2.Valid) /\
    (forall err, (CoreState.charge s amount o).1 = some err -> err.ScopeValid) /\
    (CoreState.charge s amount o = (some .cancelled, s) \/
      ((CoreState.charge s amount o).1 = none /\
        (CoreState.charge s amount o).2.work = s.work + amount /\
        s.work + amount <= counterMax /\ s.work + amount <= s.limits.maxWork) \/
      (exists f, (CoreState.charge s amount o).1 = some f /\
        (CoreState.charge s amount o).2.work = s.work)) := by
  unfold CoreState.charge
  by_cases hc : o.cancelled
  { simp [hc, Failure.ScopeValid] }
  { simp only [hc, Bool.false_eq_true, ite_false]
    have pf := poll_fields s amount o.firstReading
    by_cases he : (CoreState.poll s amount o.firstReading).hasDeadline &&
        (CoreState.poll s amount o.firstReading).expired
    { simp only [he, ite_true]
      exact And.intro pf.1 (And.intro (poll_valid s amount o.firstReading)
        (And.intro (fun _ h => by injection h with e; rw [<- e]; exact trivial)
          (Or.inr (Or.inr (Exists.intro .deadlineExceeded (And.intro rfl pf.2.1)))))) }
    { simp only [he, Bool.false_eq_true, ite_false]
      cases haw : CoreState.admitWork (CoreState.poll s amount o.firstReading) amount o.secondReading with
      | mk res p' =>
        cases res with
        | error f =>
          have hs := admitWork_error_spec _ _ _ _ _ haw
          exact And.intro (Eq.trans hs.1 pf.1)
            (And.intro (fun hv => hs.2.2.2.2.2.2.2 (poll_valid s amount o.firstReading hv))
              (And.intro (fun _ h => by injection h with e; rw [<- e]; exact hs.2.2.2.2.2.2.1)
                (Or.inr (Or.inr (Exists.intro f (And.intro rfl (Eq.trans hs.2.1 pf.2.1)))))))
        | ok nw =>
          have hs := admitWork_ok_spec _ _ _ _ _ haw
          rw [hs.2.1, hs.1, pf.2.1]
          dsimp only
          rw [pf.2.1, pf.1] at hs
          refine And.intro pf.1 (And.intro ?_ (And.intro (fun _ h => by cases h)
            (Or.inr (Or.inl (And.intro rfl (And.intro rfl (And.intro hs.2.2.1 hs.2.2.2)))))))
          intro hv
          have hpv := poll_valid s amount o.firstReading hv
          exact And.intro hpv.1 (And.intro (by rw [pf.1]; exact hs.2.2.2)
            (And.intro hpv.2.2.1 (And.intro hpv.2.2.2.1 (And.intro hpv.2.2.2.2.1 hpv.2.2.2.2.2)))) } }

/-- Unified characterization of `CoreState.chargeOutput`: fields, validity, and failure scope. -/
private theorem chargeOutput_spec (s : CoreState) (bytes : Nat) (o : Observations) :
    ((CoreState.chargeOutput s bytes o).2.limits = s.limits /\
      (CoreState.chargeOutput s bytes o).2.framesTotal = s.framesTotal /\
      (CoreState.chargeOutput s bytes o).2.temporaries = s.temporaries /\
      (CoreState.chargeOutput s bytes o).2.hasDeadline = s.hasDeadline) /\
    (s.Valid -> (CoreState.chargeOutput s bytes o).2.Valid) /\
    (forall err, (CoreState.chargeOutput s bytes o).1 = some err -> err.ScopeValid) /\
    (((CoreState.chargeOutput s bytes o).1 = none /\
        (CoreState.chargeOutput s bytes o).2.output = s.output + bytes /\
        (CoreState.chargeOutput s bytes o).2.work = s.work + bytes /\
        s.output + bytes <= counterMax /\ s.output + bytes <= s.limits.maxOutputBytes /\
        s.work + bytes <= counterMax /\ s.work + bytes <= s.limits.maxWork) \/
      (exists f, (CoreState.chargeOutput s bytes o).1 = some f /\
        (CoreState.chargeOutput s bytes o).2.output = s.output /\
        (CoreState.chargeOutput s bytes o).2.work = s.work)) := by
  unfold CoreState.chargeOutput
  by_cases hc : o.cancelled
  { simp [hc, Failure.ScopeValid] }
  { simp only [hc, Bool.false_eq_true, ite_false]
    have pf := poll_fields s bytes o.firstReading
    have hall : (CoreState.poll s bytes o.firstReading).limits = s.limits /\
        (CoreState.poll s bytes o.firstReading).framesTotal = s.framesTotal /\
        (CoreState.poll s bytes o.firstReading).temporaries = s.temporaries /\
        (CoreState.poll s bytes o.firstReading).hasDeadline = s.hasDeadline :=
      And.intro pf.1 (And.intro pf.2.2.2.2.1 (And.intro pf.2.2.2.2.2 pf.2.2.2.1))
    by_cases he : (CoreState.poll s bytes o.firstReading).hasDeadline &&
        (CoreState.poll s bytes o.firstReading).expired
    { simp only [he, ite_true]
      exact And.intro hall (And.intro (poll_valid s bytes o.firstReading)
        (And.intro (fun _ h => by injection h with e; rw [<- e]; exact trivial)
          (Or.inr (Exists.intro .deadlineExceeded (And.intro rfl (And.intro pf.2.2.1 pf.2.1)))))) }
    { simp only [he, Bool.false_eq_true, ite_false]
      cases hao : CoreState.admitOutput (CoreState.poll s bytes o.firstReading) bytes with
      | error f =>
        have hsv : f.ScopeValid := by
          dsimp only [CoreState.admitOutput] at hao
          by_cases hfo : (CoreState.poll s bytes o.firstReading).output + bytes <= counterMax &&
              (CoreState.poll s bytes o.firstReading).output + bytes <=
              (CoreState.poll s bytes o.firstReading).limits.maxOutputBytes
          { simp [hfo] at hao }
          { simp only [hfo, Bool.false_eq_true, ite_false, Except.error.injEq] at hao
            rw [<- hao]; exact scopeValid_fieldExceeded .outputBytes _ _ (by decide) (by decide) }
        exact And.intro hall (And.intro (poll_valid s bytes o.firstReading)
          (And.intro (fun _ h => by injection h with e; rw [<- e]; exact hsv)
            (Or.inr (Exists.intro f (And.intro rfl (And.intro pf.2.2.1 pf.2.1))))))
      | ok newOut =>
        have ho : newOut = s.output + bytes /\
            s.output + bytes <= counterMax /\ s.output + bytes <= s.limits.maxOutputBytes := by
          dsimp only [CoreState.admitOutput] at hao
          rw [pf.2.2.1, pf.1] at hao
          by_cases hfo : s.output + bytes <= counterMax && s.output + bytes <= s.limits.maxOutputBytes
          { simp only [hfo, ite_true, Except.ok.injEq] at hao
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hfo
            exact And.intro hao.symm hfo }
          { simp [hfo] at hao }
        cases haw : CoreState.admitWork (CoreState.poll s bytes o.firstReading) bytes o.secondReading with
        | mk res p' =>
          cases res with
          | error f =>
            have hs := admitWork_error_spec _ _ _ _ _ haw
            exact And.intro (And.intro (Eq.trans hs.1 pf.1) (And.intro (Eq.trans hs.2.2.2.1 pf.2.2.2.2.1)
                (And.intro (Eq.trans hs.2.2.2.2.1 pf.2.2.2.2.2) (Eq.trans hs.2.2.2.2.2.1 pf.2.2.2.1))))
              (And.intro (fun hv => hs.2.2.2.2.2.2.2 (poll_valid s bytes o.firstReading hv))
                (And.intro (fun _ h => by injection h with e; rw [<- e]; exact hs.2.2.2.2.2.2.1)
                  (Or.inr (Exists.intro f (And.intro rfl
                    (And.intro (Eq.trans hs.2.2.1 pf.2.2.1) (Eq.trans hs.2.1 pf.2.1)))))))
          | ok nw =>
            have hs := admitWork_ok_spec _ _ _ _ _ haw
            rw [hs.2.1, hs.1, ho.1, pf.2.1]
            rw [pf.2.1, pf.1] at hs
            refine And.intro hall (And.intro ?_ (And.intro (fun _ h => by cases h)
              (Or.inl (And.intro rfl (And.intro rfl (And.intro rfl
                (And.intro ho.2.1 (And.intro ho.2.2 (And.intro hs.2.2.1 hs.2.2.2)))))))))
            intro hv
            have hpv := poll_valid s bytes o.firstReading hv
            exact And.intro hpv.1 (And.intro (by rw [pf.1]; exact hs.2.2.2)
              (And.intro (by rw [pf.1]; exact ho.2.2) (And.intro hpv.2.2.2.1
                (And.intro hpv.2.2.2.2.1 hpv.2.2.2.2.2)))) } }

private theorem unread_step (s : CoreState) (a : Nat) (o : Observations)
    (hd : s.hasDeadline = true) (he : s.expired = false)
    (hc : o.cancelled = false) (hcr : CoreState.clockReadings s a o = (false, false)) :
    a < largeCharge /\ 0 < s.credit /\
    (CoreState.charge s a o).1 = none /\
    (CoreState.charge s a o).2.hasDeadline = true /\
    (CoreState.charge s a o).2.expired = false /\
    (CoreState.charge s a o).2.credit = s.credit - 1 := by
  unfold CoreState.clockReadings at hcr
  simp only [hc, Bool.false_eq_true, ite_false, Prod.mk.injEq] at hcr
  have hrc : CoreState.readsClock s a = false := hcr.1
  have hlt : a < largeCharge /\ 0 < s.credit := by
    unfold CoreState.readsClock at hrc; simp [hd, he] at hrc; omega
  have hp : CoreState.poll s a o.firstReading = { s with credit := s.credit - 1 } := by
    simp [CoreState.poll, hrc, hd, he]
  have hfits : s.work + a <= counterMax /\ s.work + a <= s.limits.maxWork := by
    have h2 := hcr.2; rw [hp] at h2; simp [hd, he] at h2; exact h2
  have hchg : CoreState.charge s a o =
      (none, { s with work := s.work + a, credit := s.credit - 1 }) := by
    unfold CoreState.charge
    simp only [hc, Bool.false_eq_true, ite_false, hp, hd, he, Bool.and_false]
    unfold CoreState.admitWork; simp [hfits.1, hfits.2]
  refine And.intro hlt.1 (And.intro hlt.2 ?_)
  rw [hchg]; exact And.intro rfl (And.intro hd (And.intro he rfl))

private theorem unread_bounds (l : List (Prod Nat Observations)) (s : CoreState)
    (hd : s.hasDeadline = true) (he : s.expired = false) (hu : CoreState.Unread s l) :
    l.length <= s.credit /\ CoreState.chargedWork s l <= s.credit * (largeCharge - 1) := by
  induction l generalizing s with
  | nil => simp [CoreState.chargedWork]
  | cons head tail ih =>
    cases head with
    | mk a o =>
      have hs := unread_step s a o hd he hu.1 hu.2.1
      have hih := ih (CoreState.charge s a o).2 hs.2.2.2.1 hs.2.2.2.2.1 hu.2.2
      rw [hs.2.2.2.2.2] at hih
      refine And.intro (by simp only [List.length_cons]; omega) ?_
      unfold CoreState.chargedWork
      simp only [hs.2.2.1, Option.isNone_none, ite_true]
      have hmul : (s.credit - 1) * (largeCharge - 1) + (largeCharge - 1) =
          s.credit * (largeCharge - 1) := by
        cases hsc : s.credit with
        | zero => omega
        | succ k => simp [Nat.succ_mul]
      omega

private theorem unreadSkipping_bound (l : List (Prod Nat Observations)) (s : CoreState)
    (hd : s.hasDeadline = true) (he : s.expired = false) (hu : CoreState.UnreadSkipping s l) :
    CoreState.passing l <= s.credit := by
  induction l generalizing s with
  | nil => simp [CoreState.passing]
  | cons head tail ih =>
    cases head with
    | mk a o =>
      cases hu.1 with
      | inl hc =>
        have hrest := hu.2
        rw [show (CoreState.charge s a o).2 = s by simp [CoreState.charge, hc]] at hrest
        have hih := ih s hd he hrest
        unfold CoreState.passing at hih; unfold CoreState.passing; simp [hc]; exact hih
      | inr hnc =>
        have hs := unread_step s a o hd he hnc.1 hnc.2
        have hih := ih (CoreState.charge s a o).2 hs.2.2.2.1 hs.2.2.2.2.1 hu.2
        rw [hs.2.2.2.2.2] at hih
        unfold CoreState.passing at hih; unfold CoreState.passing; simp [hnc.1]; omega

private theorem chargeAll_shift (obs : Nat -> Observations) (l : List Nat) (i : Nat)
    (s : CoreState) :
    CoreState.chargeAll (fun k => obs (k + 1)) l i s = CoreState.chargeAll obs l (i + 1) s := by
  induction l generalizing i s with
  | nil => rfl
  | cons a rest ih =>
    simp only [CoreState.chargeAll]
    cases CoreState.charge s a (obs (i + 1)) with
    | mk res s' => cases res with | some _ => rfl | none => exact ih (i + 1) s'

/-! ## Registered theorems -/

/-- Proves `WorkChargeAccounting`. -/
public theorem workChargeAccounting : WorkChargeAccounting := by
  refine And.intro (fun s a o => (charge_spec s a o).2.2.2) (And.intro ?_ (And.intro ?_ ?_))
  { intro s amount o hc hne hcm hmw
    have pf := poll_fields s amount o.firstReading
    have hnotexp : ((CoreState.poll s amount o.firstReading).hasDeadline &&
        (CoreState.poll s amount o.firstReading).expired) = false := by
      cases hne with | inl hd => simp [hd] | inr he => simp [he]
    unfold CoreState.charge
    simp only [hc, hnotexp, Bool.false_eq_true, ite_false]
    unfold CoreState.admitWork; simp [pf.2.1, pf.1, hcm, hmw] }
  { intro s amount o hw
    cases (charge_spec s amount o).2.2.2 with
    | inl h => rw [h]; exact hw
    | inr h =>
      cases h with
      | inl h => rw [h.2.1]; exact h.2.2.2
      | inr h => cases h with | intro _ hf => rw [hf.2]; exact hw }
  { intro s amount o hd hc hgt
    have hp := poll_of_not_hasDeadline s amount o.firstReading hd
    have hle : Not (s.work + amount <= counterMax) := by omega
    unfold CoreState.charge
    simp only [hc, Bool.false_eq_true, ite_false, hp, hd, Bool.false_and]
    unfold CoreState.admitWork; simp [hle, hd, amountOf] }

/-- Proves `FailurePriority`. -/
public theorem failurePriority : FailurePriority := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  { intro s amount o hc; simp [CoreState.charge, CoreState.chargeOutput, CoreState.clockReadings, hc] }
  { intro s amount o hd he hc
    simp [CoreState.charge, CoreState.chargeOutput, hc, poll_of_expired s amount o.firstReading he, hd, he] }
  { intro s amount o hc hd he; simp [CoreState.charge, CoreState.chargeOutput, hc, hd, he] }
  { intro s amount o hd hc
    have hp := poll_of_not_hasDeadline s amount o.firstReading hd
    unfold CoreState.charge; simp only [hc, Bool.false_eq_true, ite_false, hp, hd, Bool.false_and]
    unfold CoreState.admitWork
    by_cases hf : s.work + amount <= counterMax && s.work + amount <= s.limits.maxWork <;> simp [hf, hd] }
  { intro s amount o hd hc hpe hover
    have pf := poll_fields s amount o.firstReading
    have hpd : (CoreState.poll s amount o.firstReading).hasDeadline = true := by rw [pf.2.2.2.1]; exact hd
    have hnf := bool_and_le_false hover
    unfold CoreState.charge
    simp only [hc, hpd, hpe, Bool.and_false, Bool.false_eq_true, ite_false]
    unfold CoreState.admitWork
    simp only [pf.2.1, pf.1, hnf, Bool.false_eq_true, ite_false, hpd, Bool.true_and]
    cases o.secondReading <;> simp }
  { intro s bytes o hc hne hover
    have pf := poll_fields s bytes o.firstReading
    have hnotexp : ((CoreState.poll s bytes o.firstReading).hasDeadline &&
        (CoreState.poll s bytes o.firstReading).expired) = false := by
      cases hne with | inl hd => simp [hd] | inr he => simp [he]
    have hnf := bool_and_le_false hover
    unfold CoreState.chargeOutput
    simp only [hc, hnotexp, Bool.false_eq_true, ite_false]
    unfold CoreState.admitOutput; simp [pf.2.2.1, pf.1, hnf] }

/-- Proves `ClockScheduleAndOverrun`. -/
public theorem clockScheduleAndOverrun : ClockScheduleAndOverrun := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))))
  { intro s amount; simp [CoreState.readsClock, CoreState.withDeadline] }
  { intro s amount hd he hcond
    unfold CoreState.readsClock
    cases hcond with | inl h0 => simp [hd, he, h0] | inr hl => simp [hd, he, hl] }
  { intro s amount nextAmount hd he hl
    have hrc : CoreState.readsClock s amount = true := by simp [CoreState.readsClock, hd, he, hl]
    have hp : CoreState.poll s amount false = { s with credit := 0, expired := false } := by
      simp [CoreState.poll, hrc, hl]
    rw [hp]; exact And.intro rfl (by simp [CoreState.readsClock, hd]) }
  { intro s amount r hrc hlt
    have hge : Not (amount >= largeCharge) := by omega
    simp [CoreState.poll, hrc, hge] }
  { intro s l hv hd he hu
    have hb := unread_bounds l s hd he hu
    have hcr : s.credit <= pollWindow - 1 := by have := hv.2.2.2.1; omega
    have hcw : CoreState.chargedWork s l <= (pollWindow - 1) * (largeCharge - 1) :=
      Nat.le_trans hb.2 (Nat.mul_le_mul_right (largeCharge - 1) hcr)
    refine And.intro (Nat.le_trans hb.1 hcr) (And.intro hcw ?_)
    intro a0 lastLarge ha0
    unfold overrunBound smallOverrun pollWindow largeCharge at *
    split <;> omega }
  { intro s l hv hd he hu
    exact Nat.le_trans (unreadSkipping_bound l s hd he hu) (by have := hv.2.2.2.1; omega) }
  { intro s amount o hd
    unfold CoreState.clockReadings
    by_cases hc : o.cancelled
    { simp [hc] }
    { simp [hc, CoreState.readsClock, (poll_fields s amount o.firstReading).2.2.2.1, hd] } }
  { intro s amount o he
    unfold CoreState.clockReadings
    by_cases hc : o.cancelled
    { simp [hc] }
    { simp [hc, CoreState.readsClock, poll_of_expired s amount o.firstReading he, he] } }
  { intro s amount o hcm hmw
    unfold CoreState.clockReadings
    by_cases hc : o.cancelled
    { simp [hc] }
    { have pf := poll_fields s amount o.firstReading; simp [hc, pf.2.1, pf.1, hcm, hmw] } }
  { intro s amount r hrc
    unfold CoreState.poll; simp only [hrc, Bool.false_eq_true, ite_false]; split <;> rfl }
  { intro s amount o
    unfold CoreState.charge
    by_cases hc : o.cancelled
    { simp [hc] }
    { simp only [hc, Bool.false_eq_true, ite_false]
      have hcr1 : (CoreState.clockReadings s amount o).1 = CoreState.readsClock s amount := by
        simp [CoreState.clockReadings, hc]
      have hp : CoreState.poll s amount o.firstReading =
          CoreState.poll s amount ((CoreState.clockReadings s amount o).1 && o.firstReading) := by
        rw [hcr1]
        cases hrc : CoreState.readsClock s amount with
        | true => simp
        | false => exact poll_of_readsClock_false s amount o.firstReading false hrc
      rw [<- hp]
      have hcr2_def : (CoreState.clockReadings s amount o).2 =
          ((CoreState.poll s amount o.firstReading).hasDeadline &&
           !(CoreState.poll s amount o.firstReading).expired &&
           !decide ((CoreState.poll s amount o.firstReading).work + amount <= counterMax /\
                    (CoreState.poll s amount o.firstReading).work + amount <=
                    (CoreState.poll s amount o.firstReading).limits.maxWork)) := by
        simp [CoreState.clockReadings, hc]
      rw [hcr2_def]
      generalize CoreState.poll s amount o.firstReading = p
      by_cases hexp : p.hasDeadline && p.expired
      { simp [hexp] }
      { simp only [hexp, Bool.false_eq_true, ite_false]
        unfold CoreState.admitWork
        by_cases hf : p.work + amount <= counterMax && p.work + amount <= p.limits.maxWork
        { simp [hf] }
        { simp only [hf, Bool.false_eq_true, ite_false]
          by_cases hpd : p.hasDeadline
          { have hpe : p.expired = false := by
              cases h : p.expired; rfl; simp [hpd, h] at hexp
            have hnot : Not (p.work + amount <= counterMax /\ p.work + amount <= p.limits.maxWork) := by
              intro hboth; simp [hboth.1, hboth.2] at hf
            simp [hpd, hpe, hnot] }
          { simp [hpd] } } } } }

/-- Proves `OutputAccounting`. -/
public theorem outputAccounting : OutputAccounting := by
  refine And.intro (fun s b o => (chargeOutput_spec s b o).2.2.2)
    (And.intro ?_ (And.intro ?_ (fun s b o => (chargeOutput_spec s b o).1)))
  { intro s bytes o hc hne hoc hom hwc hwm
    have pf := poll_fields s bytes o.firstReading
    have hnotexp : ((CoreState.poll s bytes o.firstReading).hasDeadline &&
        (CoreState.poll s bytes o.firstReading).expired) = false := by
      cases hne with | inl hd => simp [hd] | inr he => simp [he]
    unfold CoreState.chargeOutput
    simp only [hc, hnotexp, Bool.false_eq_true, ite_false]
    unfold CoreState.admitOutput CoreState.admitWork
    simp [pf.2.2.1, pf.2.1, pf.1, hoc, hom, hwc, hwm] }
  { intro s bytes o hc hne hoc hom hover
    have pf := poll_fields s bytes o.firstReading
    have hnotexp : ((CoreState.poll s bytes o.firstReading).hasDeadline &&
        (CoreState.poll s bytes o.firstReading).expired) = false := by
      cases hne with | inl hd => simp [hd] | inr he => simp [he]
    have hnf := bool_and_le_false hover
    unfold CoreState.chargeOutput
    simp only [hc, hnotexp, Bool.false_eq_true, ite_false]
    unfold CoreState.admitOutput CoreState.admitWork
    simp only [pf.2.2.1, pf.1, hoc, hom, decide_true, Bool.and_self, ite_true,
      pf.2.1, hnf, Bool.false_eq_true, ite_false, pf.2.2.2.1]
    cases (s.hasDeadline && o.secondReading) <;> simp }

/-- Proves `LimitsAndChecks`. -/
public theorem limitsAndChecks : LimitsAndChecks := by
  refine And.intro rfl (And.intro ?_ (And.intro (by decide) (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))))
  { simp [Limits.default, Limits.Bounded, counterMax] }
  { intro s f v h1 h2
    cases f <;> first | exact absurd h1 (by decide) | exact absurd h2 (by decide) |
      simp [CoreState.check] }
  { intro s v; exact And.intro rfl rfl }
  { intro s frames cost scope hover
    unfold CoreState.admit CoreState.fit amountOf
    cases hover with
    | inl hcm =>
      have hle : Not (frames.nodes + s.temporaries.nodes + cost.nodes <= counterMax) := by omega
      simp [hcm, hle]
    | inr hmn =>
      by_cases hcm : frames.nodes + s.temporaries.nodes + cost.nodes > counterMax
      { have hle : Not (frames.nodes + s.temporaries.nodes + cost.nodes <= counterMax) := by omega
        simp [hcm, hle] }
      { have hle : frames.nodes + s.temporaries.nodes + cost.nodes <= counterMax := by omega
        simp [hcm, hle, hmn] } }
  { intro s f; cases f <;> rfl }
  { intro s f width v
    refine And.intro (fun hf => by cases hf with | inl h => rw [h]; rfl | inr h => rw [h]; rfl) ?_
    intro h1 h2
    refine And.intro ?_ ?_
    { intro x; cases f <;> first | exact absurd h1 (by decide) | exact absurd h2 (by decide) |
        simp [CoreState.checkWidth] }
    { cases f <;> first | exact absurd h1 (by decide) | exact absurd h2 (by decide) |
        simp [CoreState.checkWidth] } }
  { intro name allowed v; simp [CoreState.checkParameter] }
  { intro s amount o err
    refine And.intro ((charge_spec s amount o).2.2.1 err)
      (And.intro ((chargeOutput_spec s amount o).2.2.1 err)
        (And.intro (fun f h => check_scopeValid s f amount err h)
          (And.intro (fun f v h => checkBound_scopeValid s f v err h)
            (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))
    { intro f w v h
      cases f with
      | nodes => exact checkBound_scopeValid s .nodes v err h
      | storageBytes => exact checkBound_scopeValid s .storageBytes v err h
      | work | inputBytes | outputBytes | depth | integerBits | exponent | frames =>
        dsimp only [CoreState.checkWidth] at h
        cases v with
        | none => injection h with heq; rw [<- heq]; exact scopeValid_fieldExceeded _ _ _ (by decide) (by decide)
        | some _ =>
          dsimp only at h; split at h
          { cases h }
          { injection h with heq; rw [<- heq]; exact scopeValid_fieldExceeded _ _ _ (by decide) (by decide) } }
    { intro name allowed h
      unfold CoreState.checkParameter at h; split at h
      { injection h with heq; rw [<- heq]; simp [Failure.ScopeValid] }
      { cases h } }
    { intro cost scope h
      unfold CoreState.checkStorage at h
      cases ha : CoreState.admit s s.framesTotal cost scope with
      | ok _ => simp [ha] at h
      | error e => simp [ha] at h; rw [<- h]; exact admit_error_scopeValid s s.framesTotal cost scope e ha }
    { intro cost h
      unfold CoreState.reserve at h
      by_cases hz : cost == Storage.zero
      { simp [hz] at h }
      { simp only [hz, Bool.false_eq_true, ite_false] at h
        cases ha : CoreState.admit s s.framesTotal cost .temporary with
        | ok _ => simp [ha] at h
        | error e => simp [ha] at h; rw [<- h]; exact admit_error_scopeValid s s.framesTotal cost .temporary e ha } } }
  { intro err
    cases err with
    | cancelled => left; rfl
    | deadlineExceeded => right; left; rfl
    | resourceLimit id scope allowed amount =>
      right; right
      exact Exists.intro id (Exists.intro scope (Exists.intro allowed (Exists.intro amount rfl))) }

/-- Proves `ReservationsAndRetained`. -/
public theorem reservationsAndRetained : ReservationsAndRetained := by
  refine And.intro (fun s => by simp [CoreState.reserve]) (And.intro ?_ (And.intro ?_ ?_))
  { intro s cost hnz
    have hne : (cost == Storage.zero) = false := by simp [bne] at hnz; exact beq_false_of_ne hnz
    refine And.intro ?_ (And.intro ?_ ?_)
    { unfold CoreState.reserve CoreState.checkStorage
      simp only [hne, Bool.false_eq_true, ite_false]
      cases CoreState.admit s s.framesTotal cost .temporary <;> simp [Except.isOk, Except.toBool] }
    { intro r s' hr
      unfold CoreState.reserve at hr; simp only [hne, Bool.false_eq_true, ite_false] at hr
      cases ha : CoreState.admit s s.framesTotal cost .temporary with
      | error _ => simp [ha] at hr
      | ok total =>
        simp only [ha, Prod.mk.injEq, Except.ok.injEq] at hr
        have ht := admit_ok_spec s s.framesTotal cost total .temporary ha
        refine And.intro (by rw [<- hr.1]) ?_
        rw [<- hr.2]; congr 1; simp only [Storage.satSub, ht.1, ht.2.1]; congr 1 <;> omega }
    { intro err s' hr
      unfold CoreState.reserve at hr; simp only [hne, Bool.false_eq_true, ite_false] at hr
      cases ha : CoreState.admit s s.framesTotal cost .temporary with
      | ok _ => simp [ha] at hr
      | error _ => simp only [ha, Prod.mk.injEq] at hr; exact hr.2.symm } }
  { intro s cost r s' hr
    by_cases hz : cost == Storage.zero
    { rw [beq_iff_eq.mp hz] at hr
      simp only [CoreState.reserve, beq_self_eq_true, ite_true, Prod.mk.injEq, Except.ok.injEq] at hr
      rw [<- hr.2, <- hr.1]
      cases s with | mk l w o hd e c ft t => cases t; simp [CoreState.release, Storage.satSub, Storage.zero] }
    { unfold CoreState.reserve at hr; simp only [hz, Bool.false_eq_true, ite_false] at hr
      cases ha : CoreState.admit s s.framesTotal cost .temporary with
      | error _ => simp [ha] at hr
      | ok total =>
        simp only [ha, Prod.mk.injEq, Except.ok.injEq] at hr
        have ht := admit_ok_spec s s.framesTotal cost total .temporary ha
        rw [<- hr.2, <- hr.1]
        cases s with
        | mk l w o hd e c ft t =>
          cases t; simp only [CoreState.release, Storage.satSub, ht.1, ht.2.1]
          congr 1; congr 1 <;> omega } }
  { intro s hv
    have hn := Nat.le_trans hv.2.2.2.2.1 hv.1.2.2.2.2.1
    have hb := Nat.le_trans hv.2.2.2.2.2 hv.1.2.2.2.2.2.1
    simp [CoreState.retained, Storage.satAdd, Nat.min_eq_left hn, Nat.min_eq_left hb] }

/-- Proves `CoreInvariantsPreserved`. -/
public theorem coreInvariantsPreserved : CoreInvariantsPreserved := by
  have hpw0 : 0 < pollWindow := by decide
  refine And.intro ?_ ?_
  { intro limits hasDeadline hb
    exact And.intro hb (And.intro (Nat.zero_le _) (And.intro (Nat.zero_le _)
      (And.intro hpw0 (And.intro (Nat.zero_le _) (Nat.zero_le _))))) }
  { intro s amount o cost r hv
    refine And.intro ?_ (And.intro ?_ (And.intro ((charge_spec s amount o).2.1 hv)
      (And.intro ((chargeOutput_spec s amount o).2.1 hv) (And.intro ?_ ?_))))
    { exact And.intro hv.1 (And.intro hv.2.1 (And.intro hv.2.2.1
        (And.intro hpw0 (And.intro hv.2.2.2.2.1 hv.2.2.2.2.2)))) }
    { exact And.intro hv.1 (And.intro hv.2.1 (And.intro hv.2.2.1
        (And.intro hpw0 (And.intro hv.2.2.2.2.1 hv.2.2.2.2.2)))) }
    { unfold CoreState.reserve
      by_cases hz : cost == Storage.zero
      { simp [hz, hv] }
      { simp only [hz, Bool.false_eq_true, ite_false]
        cases ha : CoreState.admit s s.framesTotal cost .temporary with
        | error _ => simp [hv]
        | ok total =>
          have ht := admit_ok_spec s s.framesTotal cost total .temporary ha
          exact And.intro hv.1 (And.intro hv.2.1 (And.intro hv.2.2.1 (And.intro hv.2.2.2.1
            (And.intro (by dsimp [Storage.satSub]; omega) (by dsimp [Storage.satSub]; omega))))) } }
    { exact And.intro hv.1 (And.intro hv.2.1 (And.intro hv.2.2.1 (And.intro hv.2.2.2.1
        (And.intro (by dsimp [CoreState.release, Storage.satSub]; have := hv.2.2.2.2.1; omega)
          (by dsimp [CoreState.release, Storage.satSub]; have := hv.2.2.2.2.2; omega))))) } }

/-- Proves `ChargeLawsAccounting`. -/
public theorem chargeLawsAccounting : ChargeLawsAccounting := by
  intro C R F abs frame reports setBudget readings step hlaws c amount r c' hstep
  have href := hlaws.refines c amount r c' hstep
  have hcs := charge_spec (abs c) amount (readings c amount)
  refine And.intro href.1 (And.intro ?_ (And.intro ?_ (And.intro (by rw [href.2.1, hcs.1]) href.2.2)))
  { cases hcs.2.2.2 with
    | inl hc => right; exact Exists.intro .cancelled (And.intro (by rw [hc]) (by rw [href.2.1, hc]))
    | inr h =>
      cases h with
      | inl hok =>
        left; rw [href.2.1, hok.2.1]
        exact And.intro hok.1 (And.intro rfl (And.intro hok.2.2.1 hok.2.2.2))
      | inr herr =>
        right; cases herr with | intro f hf => exact Exists.intro f (And.intro hf.1 (by rw [href.2.1, hf.2])) }
  { cases hcs.2.2.2 with
    | inl hc => rw [href.2.1, hc]; exact Nat.le_refl _
    | inr h =>
      cases h with
      | inl hok => rw [href.2.1, hok.2.1]; exact Nat.le_add_right _ _
      | inr herr => cases herr with | intro _ hf => rw [href.2.1, hf.2]; exact Nat.le_refl _ }

/-- Proves `ChargeLawsExhaustedWithoutDeadline`. -/
public theorem chargeLawsExhaustedWithoutDeadline : ChargeLawsExhaustedWithoutDeadline := by
  intro C R F abs frame reports setBudget readings step hlaws c amount r c' hstep hd hover
  have href := hlaws.refines c amount r c' hstep
  cases hc : (readings c amount).cancelled with
  | true =>
    rw [(failurePriority.1 (abs c) amount (readings c amount) hc).1] at href
    exact And.intro (Or.inl href.1) href.2.1
  | false =>
    have hchg := failurePriority.2.2.2.1 (abs c) amount (readings c amount) hd hc
    rw [bool_and_le_false hover] at hchg
    simp only [Bool.false_eq_true, ite_false] at hchg
    rw [hchg] at href
    exact And.intro (Or.inr href.1) href.2.1

/-- Proves `ChargeLawsBudgetMonotonicity`. -/
public theorem chargeLawsBudgetMonotonicity : ChargeLawsBudgetMonotonicity := by
  refine And.intro ?_ (fun _ _ _ _ _ _ hlaws c amount r c' w hw hstep hrep hle =>
    And.intro (hlaws.budget c amount r c' w hw hstep hrep hle) (hlaws.abs_setBudget c' w))
  intro s amount w o hok hw hle
  unfold CoreState.charge at hok hle; unfold CoreState.charge
  by_cases hc : o.cancelled
  { simp [hc] at hok }
  { simp only [hc, Bool.false_eq_true, ite_false] at hok hle
    simp only [hc, Bool.false_eq_true, ite_false]
    rw [poll_withBudget]
    generalize CoreState.poll s amount o.firstReading = p at hok hle
    by_cases he : p.hasDeadline && p.expired
    { simp [he] at hok }
    { simp only [he, Bool.false_eq_true, ite_false] at hok hle
      simp only [he, Bool.false_eq_true, ite_false]
      have hew : ((p.withBudget w).hasDeadline && (p.withBudget w).expired) = false := by
        simpa [CoreState.withBudget] using he
      simp only [hew, Bool.false_eq_true, ite_false]
      unfold CoreState.admitWork at hok hle; unfold CoreState.admitWork
      by_cases hf : p.work + amount <= counterMax && p.work + amount <= p.limits.maxWork
      { simp only [hf, ite_true] at hok hle; simp only [hf, ite_true]
        have hfw : ((p.withBudget w).work + amount <= counterMax &&
            (p.withBudget w).work + amount <= (p.withBudget w).limits.maxWork) = true := by
          simp [CoreState.withBudget, Nat.le_trans hle hw, hle]
        simp only [hfw, ite_true]; rfl }
      { simp only [hf, Bool.false_eq_true, ite_false] at hok
        by_cases h2 : p.hasDeadline && o.secondReading <;> simp [h2] at hok } } }

/-- Proves `ChargeLawsSequence`. -/
public theorem chargeLawsSequence : ChargeLawsSequence := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  { intro obs l l' i s
    induction l generalizing i s with
    | nil => simp [CoreState.chargeAll]
    | cons a rest ih =>
      simp only [List.cons_append, CoreState.chargeAll, List.length_cons]
      cases CoreState.charge s a (obs i) with
      | mk res s' =>
        cases res with
        | some _ => rfl
        | none => rw [show i + (rest.length + 1) = (i + 1) + rest.length by omega]; exact ih (i + 1) s' }
  { intro obs l i s f s'
    induction l generalizing i s with
    | nil => simp [CoreState.chargeAll]
    | cons a rest ih =>
      constructor
      { intro h
        simp only [CoreState.chargeAll] at h
        cases hc : CoreState.charge s a (obs i) with
        | mk res t =>
          rw [hc] at h
          cases res with
          | some _ =>
            injection h with hf ht; rw [hf, ht] at hc
            exact Exists.intro 0 (Exists.intro (Nat.zero_lt_succ _) (Exists.intro s (by simp [CoreState.chargeAll, hc])))
          | none =>
            cases (ih (i + 1) t).mp h with
            | intro m hm => cases hm with | intro hml ht' => cases ht' with | intro t' hboth =>
              refine Exists.intro (m + 1) (Exists.intro (Nat.succ_lt_succ hml) (Exists.intro t' ?_))
              refine And.intro (by simp only [List.take_succ_cons, CoreState.chargeAll, hc]; exact hboth.1) ?_
              have hidx : i + (m + 1) = (i + 1) + m := by omega
              simp only [List.getElem_cons_succ, hidx]; exact hboth.2 }
      { intro h
        cases h with
        | intro m hm => cases hm with | intro hml ht => cases ht with | intro t hboth =>
          cases m with
          | zero =>
            simp only [List.take_zero, CoreState.chargeAll, Prod.mk.injEq,
              Nat.add_zero, List.getElem_cons_zero] at hboth
            rw [hboth.1.2]; simp only [CoreState.chargeAll, hboth.2]
          | succ k =>
            have htake := hboth.1
            simp only [List.take_succ_cons, CoreState.chargeAll] at htake
            cases hc : CoreState.charge s a (obs i) with
            | mk res s1 =>
              rw [hc] at htake
              cases res with
              | some _ => cases htake
              | none =>
                simp only [CoreState.chargeAll, hc]
                apply (ih (i + 1) s1).mpr
                refine Exists.intro k (Exists.intro (Nat.lt_of_succ_lt_succ hml) (Exists.intro t ?_))
                rw [show (i + 1) + k = i + (k + 1) by omega]; exact And.intro htake hboth.2 } }
  { intro obs l i s hd hnc hcm hmw
    induction l generalizing i s with
    | nil => simp [CoreState.chargeAll]
    | cons a rest ih =>
      simp only [List.sum_cons] at hcm hmw
      have hchg := failurePriority.2.2.2.1 s a (obs i) hd (hnc i)
      have ha1 : s.work + a <= counterMax := by omega
      have ha2 : s.work + a <= s.limits.maxWork := by omega
      simp only [ha1, ha2, decide_true, Bool.and_self, ite_true] at hchg
      simp only [CoreState.chargeAll, hchg]
      rw [ih (i + 1) { s with work := s.work + a } hd (by dsimp; omega) (by dsimp; omega)]
      simp [Nat.add_assoc] }
  { intro C R F abs frame reports setBudget readings exec hlaws c a r c' rest l hexec
    have href := hlaws.refines c a r c' hexec
    have hobs0 : observedSeq exec readings (a :: rest) c 0 = readings c a := rfl
    have hobsS : (fun k => observedSeq exec readings (a :: rest) c (k + 1)) =
        observedSeq exec readings rest c' := by funext k; simp [observedSeq, hexec]
    refine And.intro ?_ ?_
    { intro f hf
      simp only [CoreState.chargeAll, hobs0]
      cases hchg : CoreState.charge (abs c) a (readings c a) with
      | mk res s' => rw [hchg] at hf href; dsimp only at hf href; rw [hf, <- href.2.1] }
    { intro hnone
      simp only [CoreState.chargeAll, hobs0]
      cases hchg : CoreState.charge (abs c) a (readings c a) with
      | mk res s' =>
        rw [hchg] at hnone href; dsimp only at hnone href; rw [hnone, <- href.2.1]; dsimp only
        rw [<- chargeAll_shift (observedSeq exec readings (a :: rest) c) l 0 (abs c'), hobsS] } }

end Kalyx.Proofs.Context.Core
