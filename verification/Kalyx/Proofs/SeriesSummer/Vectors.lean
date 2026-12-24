module

public import Kalyx.Statements.SeriesSummer.Vectors
import Kalyx.Proofs.SeriesSummer.Refinement
import Mathlib.Util.CountHeartbeats

/-!
# The vectors of the summation loop: proof

The theorem of the registered statement of
`Kalyx.Statements.SeriesSummer.Vectors`, whose type is exactly that statement. It
runs `sum_series` on each script round by round, with `loop_unfold` of
`Kalyx.Proofs.SeriesSummer.Refinement`. Mathlib is imported so that the gate
counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.SeriesSummer.Vectors

open Aeneas Aeneas.Std Result
open KalyxGen.SeriesSummer
open numerical.summer
open Kalyx.Statements.SeriesSummer
open Kalyx.Spec.Enclosures (small threshold)
open Kalyx.Proofs.SeriesSummer.Refinement (loop_unfold)

private theorem index_succ (i j : Usize) (h : j.val = i.val + 1) : i + 1#usize = ok j := by
  have hs := Usize.add_bv_spec (x := i) (y := 1#usize) (by scalar_tac)
  cases hk : i + 1#usize with
  | ret k =>
    rw [hk] at hs
    have hv := ((WP.spec_ok k).mp hs).1
    exact congrArg ok (UScalar.eq_of_val_eq (by simp [hv, h]))
  | vis _ _ => simp [hk] at hs
  | div => simp [hk] at hs

private theorem zero_succ : 0#usize + 1#usize = ok 1#usize := index_succ _ _ (by simp)

private theorem one_succ : 1#usize + 1#usize = ok 2#usize := index_succ _ _ (by simp)

/-- Proves `SummerVectorWitnesses`. -/
public theorem summerVectorWitnesses : SummerVectorWitnesses := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals
    unfold summed sum_series sum_series_steps
    norm_num [logged]
  -- One round of the loop on each script whose run has not ended.
  iterate 3
    all_goals
      rw [loop_unfold]
      norm_num [sum_series_steps_loop.body, scripted, logged, Script.answer, Log.after, small,
        threshold, zero_succ, one_succ, asked, passed,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

end Kalyx.Proofs.SeriesSummer.Vectors
