module

public import Kalyx.Statements.ContextBudgetCore.Refinement
import Kalyx.Proofs.Context.Budget
import Kalyx.Proofs.Context.Core
import Kalyx.Proofs.ContextBudgetCore.Basics
import Kalyx.Proofs.ContextBudgetCore.Charging
import Kalyx.Proofs.ContextBudgetCore.Admission
import Mathlib.Util.CountHeartbeats

/-!
# Accounting core of the request context: proofs, charge laws and invariant

One theorem for each of `ChargeLawsHold` and `CoreInvariantHolds`, whose type is exactly that
statement.

No function of the code is unfolded here. The answers of the probe and the clock that a
charge gets come from what `charge_at` does in every call that returns. That a successful
charge does the same under another work limit follows from the same law of the specification,
which `Kalyx.Proofs.Context.Budget` proves, for the clock and the probe of that charge. The
invariant follows from the invariant of the specification, which `Kalyx.Proofs.Context.Core`
proves.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.ContextBudgetCore.Laws

open Aeneas Aeneas.Std Result
open KalyxGen.ContextBudgetCore
open Kalyx.Spec.Context
open Kalyx.Statements.ContextBudgetCore
open Kalyx.Proofs.ContextBudgetCore.Basics Kalyx.Proofs.ContextBudgetCore.Charging
open Kalyx.Proofs.ContextBudgetCore.Admission

/-! ## The charge as a step -/

private theorem word_val {n : Nat} (h : n <= counterMax) : (word n).val = n := by
  unfold word
  show (BitVec.ofNat _ n).toNat = n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  rw [counterMax_eq] at h
  simp only [UScalarTy.numBits]
  omega

private theorem word_of_val (x : U64) : word x.val = x :=
  UScalar.eq_of_val_eq (word_val (u64_le x))

private theorem returned_iff {A : Type} (call : Result A) (a : A) :
    returned call = some a <-> call = ok a := by
  unfold returned
  constructor
  · intro h
    cases call with
    | ret b => simp at h; rw [h]
    | vis e k => simp at h
    | div => simp at h
  · intro h; rw [h]; simp

private theorem chargeStep_iff {span : Option error.Span} {c : Ctx} {amount : Nat}
    {x : Prod (core.result.Result Unit Err) Ctx} :
    chargeStep span c amount = some x <->
      amount <= counterMax /\ context.Context.charge_at c (word amount) span = ok x := by
  unfold chargeStep
  by_cases h : amount <= counterMax
  · rw [ite_eq_left h, returned_iff]; exact (and_iff_right h).symm
  · rw [ite_eq_right h]; exact ⟨(nomatch ·), fun e => absurd e.1 h⟩

/-- One set of answers for whatever the step returns, and any for one that does not
return. -/
private theorem chargeStep_answers (span : Option error.Span) (c : Ctx) (amount : Nat) :
    exists o, forall r c', chargeStep span c amount = some (r, c') ->
      Observes c (CoreState.clockReadings (coreOf c) amount o) o c' /\
      Ends span r (CoreState.charge (coreOf c) amount o).1 /\
      coreOf c' = (CoreState.charge (coreOf c) amount o).2 /\
      OnlyCharged c c' := by
  cases h : chargeStep span c amount with
  | none =>
    exact ⟨{ cancelled := false, firstReading := false, secondReading := false },
      fun _ _ h => nomatch h⟩
  | some x =>
    obtain ⟨r, c'⟩ := x
    obtain ⟨ha, h⟩ := chargeStep_iff.mp h
    obtain ⟨o, ho⟩ := charge_at_ret h
    rw [word_val ha] at ho
    refine ⟨o, fun r1 c1 h1 => ?_⟩
    cases h1
    exact ho

/-! ## Another work limit -/

private theorem setBudget_core (c : Ctx) (w : Nat) (hw : w <= counterMax) :
    coreOf (setBudget c w) = (coreOf c).withBudget w := by
  show CoreState.mk _ _ _ _ _ _ _ _ = _
  simp [setBudget, coreOf, CoreState.withBudget, limitsOf, word_val hw]

/-- A charge that succeeds does the same under every limit that is at least the work after
it. The charge of the specification does, and with it the readings of the charge are the same,
so the same clock and the same probe serve it. -/
private theorem charge_at_budget {c : Ctx} {units : U64} {span : Option error.Span} {u : Unit}
    {c' : Ctx} (w : Nat) (hw : w <= counterMax)
    (h : context.Context.charge_at c units span = ok (.Ok u, c')) (hle : c'.work.val <= w) :
    context.Context.charge_at (setBudget c w) units span = ok (.Ok u, setBudget c' w) := by
  obtain ⟨o, hobs, hend, hcore, honly⟩ := charge_at_ret h
  have hnone : (CoreState.charge (coreOf c) units.val o).1 = none := by
    cases hx : (CoreState.charge (coreOf c) units.val o).1 with
    | none => rfl
    | some f => rw [hx] at hend; exact hend.elim
  have hs := Kalyx.Proofs.Context.Budget.chargeLawsBudgetMonotonicity.1 (coreOf c) units.val w o
    hnone hw (by rw [← hcore]; exact hle)
  have hnone1 : (CoreState.charge ((coreOf c).withBudget w) units.val o).1 = none := by rw [hs]
  have habs := setBudget_core c w hw
  have hreads : CoreState.clockReadings ((coreOf c).withBudget w) units.val o =
      CoreState.clockReadings (coreOf c) units.val o := by
    rw [clockReadings_charged hnone1, clockReadings_charged hnone]; rfl
  have hobs1 : Observes (setBudget c w)
      (CoreState.clockReadings (coreOf (setBudget c w)) units.val o) o (setBudget c' w) := by
    rw [habs, hreads]; exact hobs
  obtain ⟨r, next, hq, hend1, hcore1, honly1, hob⟩ :=
    charge_at_given span hobs1 (by rw [habs, hs]; exact fun hn => (hn rfl).elim)
  rw [habs, hs] at hend1 hcore1
  rw [← hcore] at hcore1
  cases r with
  | Err e => exact hend1.elim
  | Ok v =>
    have h1 : next.work = c'.work := UScalar.eq_of_val_eq (congrArg CoreState.work hcore1)
    have h2 : next.output = c'.output := UScalar.eq_of_val_eq (congrArg CoreState.output hcore1)
    have h3 : next.credit = c'.credit := UScalar.eq_of_val_eq (congrArg CoreState.credit hcore1)
    have h4 : next.expired = c'.expired := congrArg CoreState.expired hcore1
    have h5 : next.observer = c'.observer := hob
    have e1 : next = { setBudget c w with
        work := c'.work, output := c'.output, credit := c'.credit, expired := c'.expired,
        observer := c'.observer } := by
      rw [← h1, ← h2, ← h3, ← h4, ← h5]; exact honly1
    have e2 : setBudget c' w = { setBudget c w with
        work := c'.work, output := c'.output, credit := c'.credit, expired := c'.expired,
        observer := c'.observer } := (congrArg (fun d => setBudget d w) honly).trans rfl
    have hn := e1.trans e2.symm
    subst hn
    exact hq

/-! ## The laws -/

/-- Proves `ChargeLawsHold`. -/
public theorem chargeLawsHold : ChargeLawsHold := by
  intro span
  have answers := fun c => Classical.skolem.mp (chargeStep_answers span c)
  obtain ⟨readings, answers⟩ := Classical.skolem.mp answers
  refine ⟨?_, readings, fun c amount r c' h => (answers c amount r c' h).1, ?_, ?_, ?_⟩
  · intro hR hT c units
    obtain ⟨r, c', _, h, _⟩ := chargeRefines.2 hR hT c units span
    refine ⟨r, c', h, chargeStep_iff.mpr ⟨u64_le units, ?_⟩⟩
    rw [word_of_val]; exact h
  · intro c amount r c' h
    obtain ⟨_, he, hc, ho⟩ := answers c amount r c' h
    refine ⟨he, hc, ?_⟩
    unfold chargeFrame
    rw [ho]
  · intro c amount r c' w hw h hr hle
    obtain ⟨ha, h⟩ := chargeStep_iff.mp h
    cases r with
    | Err e => exact hr.elim
    | Ok u => exact chargeStep_iff.mpr ⟨ha, charge_at_budget w hw h hle⟩
  · exact fun c w hw => setBudget_core c w hw

/-! ## The invariant -/

/-- Proves `CoreInvariantHolds`. -/
public theorem coreInvariantHolds : CoreInvariantHolds := by
  intro c hv
  have keeps := fun (amount : Nat) (o : Observations) (cost : Storage) (token : Reserved) =>
    Kalyx.Proofs.Context.Core.coreInvariantsPreserved.2 (coreOf c) amount o cost token hv
  have o : Observations := { cancelled := false, firstReading := false, secondReading := false }
  refine ⟨fun units span r c' h => ?_, fun bytes r c' h => ?_, fun cost r c' h => ?_,
    fun token c' h => ?_, fun due c' h => ?_, fun nanos c' h => ?_⟩
  · obtain ⟨o, _, _, hc, _⟩ := charge_at_ret h
    rw [hc]
    exact (keeps units.val o Storage.zero { cost := Storage.zero }).2.2.1
  · obtain ⟨o, _, _, hc, _⟩ := chargeOutputRefines.2.1 _ _ _ _ h
    rw [hc]
    exact (keeps bytes.val o Storage.zero { cost := Storage.zero }).2.2.2.1
  · rw [(reserve_ret h).2.1]
    exact (keeps 0 o (storageOf cost) { cost := Storage.zero }).2.2.2.2.1
  · obtain ⟨c1, h1, hc, _⟩ := reservationsRefine.2 c token
    cases Result.ok_injective (h.symm.trans h1)
    rw [hc]
    exact (keeps 0 o Storage.zero (reservedOf token)).2.2.2.2.2
  · obtain ⟨c1, h1, hc, _⟩ := deadlineRefines.1 c due
    cases Result.ok_injective (h.symm.trans h1)
    rw [hc]
    exact (keeps 0 o Storage.zero { cost := Storage.zero }).1
  · obtain ⟨_, _, _, _, _, hc, _⟩ := deadlineRefines.2.1 _ _ _ h
    rw [hc]
    exact (keeps 0 o Storage.zero { cost := Storage.zero }).2.1

end Kalyx.Proofs.ContextBudgetCore.Laws
