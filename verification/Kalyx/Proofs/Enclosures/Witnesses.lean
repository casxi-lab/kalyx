module

public import Kalyx.Statements.Enclosures.Witnesses
import Kalyx.Proofs.Enclosures.Series
import Mathlib.Util.CountHeartbeats

/-!
# Enclosures specification: proofs for concrete witnesses

Proves `ArithmeticAndKernelWitnesses` and `SeriesAndAccountingWitnesses` of
`Kalyx.Statements.Enclosures.Witnesses`.
-/

namespace Kalyx.Proofs.Enclosures.Witnesses

open Kalyx.Spec.Context
  (CoreState Limits LimitField LimitAmount Observations fieldExceeded)
open Kalyx.Spec.Enclosures
open Kalyx.Statements.Enclosures
open Kalyx.Proofs.Enclosures.Series

/-! ## Concrete arithmetic and kernel witnesses -/

private theorem exp_one_mem_ofRadius :
    (Ball.ofRadius (8 / 3) (5 / 96) (by norm_num)).Mem (Real.exp 1) := by
  have h := seriesRemainderAndTaylorBounds.2.2.2.2.2.1 (1 : Real) (by norm_num) 4 (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  simp only [Ball.Mem, Ball.ofRadius]
  push_cast
  exact And.intro (by linarith) (by linarith)

/-- Proves `ArithmeticAndKernelWitnesses`. -/
public theorem arithmeticAndKernelWitnesses : ArithmeticAndKernelWitnesses := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))
  . exact Exists.intro 181 (Exists.intro (-7) (And.intro (by norm_num) (by norm_num)))
  . unfold gridDown
    rw [show Int.floor ((1 / 3 : Rat) * (2 : Rat) ^ 7) = 42 by rw [Int.floor_eq_iff]; norm_num]
    norm_num
  . norm_num [Ball.mul, min_def, max_def]
  . norm_num [Ball.reciprocal]
  . norm_num [Ball.square, max_def]
  . norm_num [Rect.mul, Rect.point, Ball.mul, Ball.sub, Ball.add, Ball.point]
  . simp only [KernelResult, Ball.point]
    push_cast
    refine And.intro ?_ ?_
    . rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    . rw [Real.sqrt_le_left (by norm_num)]
      norm_num
  . norm_num [rootPlacement, logPlacement, asinPlacement, placement]
  . refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
    . norm_num [expOutcome, expPoint, Ball.point, Kalyx.Spec.Context.amountOf,
        Kalyx.Spec.Context.counterMax]
    . norm_num [expOutcome, expPoint]
    . norm_num [expOutcome, expPoint, Kalyx.Spec.Context.amountOf,
        Kalyx.Spec.Context.counterMax]
    . norm_num [expOutcome, expPoint]
    . norm_num [expOutcome, expPoint, Ball.point, Ball.ofBounds]
    . intro x hx
      have h1 : (1 : Real) <= Real.exp x := by
        have := Real.exp_monotone hx.1
        simpa using this
      have h2 : Real.exp x <= Real.exp 1 := by
        have := Real.exp_monotone hx.2
        simpa using this
      have he1 := exp_one_mem_ofRadius.2
      simp only [Ball.ofRadius] at he1
      push_cast at he1
      simp only [Ball.Mem]
      push_cast
      exact And.intro h1 (by linarith)

/-! ## Concrete series and accounting witnesses -/

private theorem half_pow_sumSeries_add_five (k : Nat) :
    sumSeries (fun n => 1 / (2 : Rat) ^ n) 0 (k + 5) = .ok 4 := by
  norm_num [sumSeries, summation, threshold]

private theorem half_pow_sumSeries_four :
    sumSeries (fun n => 1 / (2 : Rat) ^ n) 0 4 = .state .iterationLimit := by
  norm_num [sumSeries, summation, threshold]

/-- Proves `SeriesAndAccountingWitnesses`. -/
public theorem seriesAndAccountingWitnesses : SeriesAndAccountingWitnesses := by
  refine And.intro ?_ (And.intro exp_one_mem_ofRadius (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ ?_))))))))))
  . refine And.intro ?_ rfl
    norm_num [Ball.Mem, Ball.add, Ball.point, Remainder.ball, Remainder.lower]
  . have h := seriesRemainderAndTaylorBounds.2.2.2.2.2.2.2.1 (1 / 2 : Real)
      (by norm_num) 2
    norm_num [Finset.sum_range_succ] at h
    have hlog : Real.log (1 / 2 : Real) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    rw [hlog] at h
    simp only [Ball.Mem, Ball.ofRadius]
    push_cast
    exact And.intro (by linarith) (by linarith)
  . norm_num [Finset.sum_range_succ]
  . norm_num [Finset.sum_range_succ]
  . intro n
    have hfa : Antitone (fun i : Nat => (1 / 2 : Real) ^ i) :=
      antitone_nat_of_succ_le (fun i => by
        rw [pow_succ]
        exact mul_le_of_le_one_right (by positivity) (by norm_num))
    have hsum : HasSum (fun i : Nat => (-1 / 2 : Real) ^ i) (2 / 3) := by
      have h := hasSum_geometric_of_abs_lt_one (r := (-1 / 2 : Real)) (by norm_num)
      convert h using 1
      norm_num
    have hl : Filter.Tendsto
        (fun m => (Finset.range m).sum (fun i => (-1 : Real) ^ i * (1 / 2 : Real) ^ i))
        Filter.atTop (nhds (2 / 3)) := by
      refine Filter.Tendsto.congr (fun m => Finset.sum_congr rfl (fun i _ => ?_))
        hsum.tendsto_sum_nat
      rw [<- mul_pow]
      norm_num
    exact evaluatorErrorBounds.2.2.2.1 _ hfa _ hl n
  . refine And.intro (half_pow_sumSeries_add_five 5)
      (And.intro (half_pow_sumSeries_add_five 0)
      (And.intro half_pow_sumSeries_four
      (And.intro (by norm_num [sumSeries, summation, threshold])
      (And.intro (half_pow_sumSeries_add_five 4995)
        (half_pow_sumSeries_add_five 1518500245)))))
  . norm_num [Ball.Mem, Ball.add, Ball.point, Remainder.ball, Remainder.lower, threshold]
  . refine And.intro ?_ ?_
    . exact summationLoopAndProgress.2.2.2.2.2.2.2.2.2.2.2
        (fun n => (1 : Rat) / (2 : Rat) ^ n) (1 / 2)
        (fun _ => by positivity) (by norm_num) (by norm_num)
        (fun n => le_of_eq (by ring))
    . intro maximum hm
      have hge : 5 <= maximum := by omega
      cases Nat.exists_eq_add_of_le' hge with
      | intro k hk =>
        rw [hk]
        exact half_pow_sumSeries_add_five k
  . decide
  . simp only [sumSeriesCharged, half_pow_sumSeries_add_five 5, stepsTaken]
    decide
  . refine And.intro ?_ (And.intro ?_ ?_)
    . simp only [sumSeriesCharged, half_pow_sumSeries_add_five 5, stepsTaken]
      decide
    . simp only [sumSeriesCharged, half_pow_sumSeries_four, stepsTaken]
      decide
    . simp only [sumSeriesCharged, half_pow_sumSeries_add_five 5, stepsTaken]
      decide

end Kalyx.Proofs.Enclosures.Witnesses
