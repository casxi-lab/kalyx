module

public import Kalyx.Statements.Context.Core
import Mathlib.Util.CountHeartbeats

/-!
# Request context accounting core: planned proof, the charge laws under another budget

The theorem for the statement `ChargeLawsBudgetMonotonicity` of
`Kalyx.Statements.Context.Core`, whose type is exactly that statement.

It is planned: one step of its proof is `sorry` until a proof pull request proves it, and
`verification/statements.json` registers it as `planned`. The proof is complete but for the
use of `ChargeLaws.abs_setBudget`, which holds for the budgets that fit in a `u64`. It is in a
module of its own that no other module imports, since a warning of an imported module fails
the build of the modules that import it. Mathlib is imported so that the gate counts the
heartbeats of the theorem.
-/

namespace Kalyx.Proofs.Context.Budget

open Kalyx.Spec.Context Kalyx.Statements.Context

private theorem poll_withBudget (s : CoreState) (w amount : Nat) (r : Bool) :
    CoreState.poll (s.withBudget w) amount r = (CoreState.poll s amount r).withBudget w := by
  have hrc : CoreState.readsClock (s.withBudget w) amount = CoreState.readsClock s amount := rfl
  unfold CoreState.poll; rw [hrc]; split
  { rfl }
  { by_cases h : s.hasDeadline && !s.expired <;> simp [CoreState.withBudget, h] }

/-- Proves `ChargeLawsBudgetMonotonicity`. -/
public theorem chargeLawsBudgetMonotonicity : ChargeLawsBudgetMonotonicity := by
  refine And.intro ?_ (fun _ _ _ _ _ _ hlaws c amount r c' w hw hstep hrep hle =>
    And.intro (hlaws.budget c amount r c' w hw hstep hrep hle) sorry)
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

end Kalyx.Proofs.Context.Budget
