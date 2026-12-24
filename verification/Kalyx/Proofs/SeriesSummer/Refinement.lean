module

public import Kalyx.Statements.SeriesSummer.Refinement
import Kalyx.Proofs.Enclosures.Series
import Mathlib.Util.CountHeartbeats

/-!
# The summation loop: refinement proofs

One theorem for each registered statement of
`Kalyx.Statements.SeriesSummer.Refinement`, whose type is exactly that statement.

`loop_unfold` unfolds one round of the extracted loop, `loop_passes` says what a
step does that neither stops nor halts, `loop_bound` what the loop does at its
bound, and `loop_reaches` follows a trace through the steps that pass. A theorem
about a certain step of the loop unfolds that step itself: `summerLoopRefines`
the step that stops and the step that goes on, `summerHaltsPassThrough` each of
the five calls that may halt, and `summerBoundVerbatim` the bound 0.

What `summation` of the specification returns is taken from
`Kalyx.Proofs.Enclosures.Series`. Mathlib is imported so that the gate counts the
heartbeats of each theorem.
-/

namespace Kalyx.Proofs.SeriesSummer.Refinement

open Aeneas Aeneas.Std Result
open KalyxGen.SeriesSummer
open numerical.summer
open Kalyx.Statements.SeriesSummer
open Kalyx.Spec.Enclosures (small sumSeries threshold sumSeriesWithRollback)
open Kalyx.Proofs.Enclosures.Series (summationLoopAndProgress)

variable {S B R C : Type}

/-! ## The question mark, and the next index -/

private theorem branch_ok {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (E := E) (.Ok v) = ok (.Continue v) := rfl

private theorem branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (T := T) (.Err e) = ok (.Break (.Err e)) := rfl

private theorem residual_same {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

private theorem ok_of_spec {A : Type} {m : Result A} {p : A → Prop} (h : WP.spec m p) :
    ∃ v, m = ok v ∧ p v := by
  cases m with
  | ret v => exact ⟨v, rfl, by simpa using h⟩
  | vis _ _ => simp at h
  | div => simp at h

private theorem usize_succ (i maximum : Usize) (h : i < maximum) :
    ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  obtain ⟨j, hj, hv⟩ := ok_of_spec (Usize.add_bv_spec (x := i) (y := 1#usize) (by scalar_tac))
  exact ⟨j, hj, by simpa using hv.1⟩

/-! ## The rounds of the loop -/

/-- One round of the loop of `sum_series_steps`, and then the loop again or its
result. -/
public theorem loop_unfold (contexts : SummationContext C R) (hooks : Series S B R C)
    (bits : U32) (maximum : Usize) (s : S) (c : C) (sum : B) (i : Usize) :
    sum_series_steps_loop contexts hooks s bits maximum c sum i =
      (do
        let r ← sum_series_steps_loop.body contexts hooks bits maximum s c sum i
        match r with
        | .cont x => sum_series_steps_loop contexts hooks x.1 bits maximum x.2.1 x.2.2.1 x.2.2.2
        | .done y => ok y) := by
  unfold sum_series_steps_loop
  rw [loop]
  simp only
  congr 1
  funext r
  cases r <;> rfl

/-- A step that neither stops nor halts hands its series, its context and the next
partial sum to the next step. -/
public theorem loop_passes (t : Trace S B R C) (contexts : SummationContext C R)
    (hooks : Series S B R C) (bits : U32) (maximum i : Usize) (hi : i < maximum)
    (h : t.Passes contexts hooks bits i) :
    ∃ j : Usize, j.val = i.val + 1 ∧
      sum_series_steps_loop contexts hooks (t.series i.val) bits maximum (t.context i.val)
          (t.sum i.val) i =
        sum_series_steps_loop contexts hooks (t.series j.val) bits maximum (t.context j.val)
          (t.sum j.val) j := by
  obtain ⟨hterm, htail, hstops, hacc, hadv⟩ := h
  unfold Trace.Proposes at hterm
  unfold Trace.Bounds at htail
  unfold Trace.Answers at hstops
  unfold Trace.Accumulates at hacc
  unfold Trace.Advances at hadv
  obtain ⟨j, hj, hv⟩ := usize_succ i maximum hi
  refine ⟨j, hv, ?_⟩
  rw [loop_unfold]
  simp [sum_series_steps_loop.body, hi, hterm, htail, hstops, hacc, hadv, hj, hv, branch_ok]

/-- At the bound the loop calls no hook and returns `IterationLimit`. -/
public theorem loop_bound (contexts : SummationContext C R) (hooks : Series S B R C)
    (bits : U32) (maximum : Usize) (s : S) (c : C) (sum : B) (i : Usize)
    (hi : ¬ i < maximum) :
    sum_series_steps_loop contexts hooks s bits maximum c sum i =
      ok (.Err iterationLimit, s, c) := by
  rw [loop_unfold]
  simp [sum_series_steps_loop.body, hi, iterationLimit]

/-- If the first `n` steps pass, the loop reaches step `n`. -/
public theorem loop_reaches (t : Trace S B R C) (contexts : SummationContext C R)
    (hooks : Series S B R C) (bits : U32) (maximum : Usize) (n : Nat) (hn : n ≤ maximum.val)
    (h : ∀ m : Usize, m.val < n → t.Passes contexts hooks bits m) :
    ∃ i : Usize, i.val = n ∧ t.run contexts hooks bits maximum =
      sum_series_steps_loop contexts hooks (t.series n) bits maximum (t.context n)
        (t.sum n) i := by
  induction n with
  | zero => exact ⟨0#usize, by simp, rfl⟩
  | succ n ih =>
    obtain ⟨i, hi, hrun⟩ := ih (by omega) fun m hm => h m (by omega)
    obtain ⟨j, hj, hstep⟩ :=
      loop_passes t contexts hooks bits maximum i (by scalar_tac) (h i (by omega))
    subst hi
    exact ⟨j, hj, by rw [hrun, hstep, hj]⟩

/-! ## The registered statements -/

/-- Proves `SummerLoopRefines`. -/
public theorem summerLoopRefines : SummerLoopRefines := by
  obtain ⟨-, -, -, hsummed, hlimit, -⟩ := summationLoopAndProgress
  refine ⟨?_, ?_⟩
  · intro S B R C contexts hooks bits maximum t tail h
    have notSmall : ∀ q : Rat, threshold bits.val < q → small q bits.val = false :=
      fun q hq => decide_eq_false (not_le.mpr hq)
    -- A step that does not stop: it accumulates the candidate, then it advances.
    have step : ∀ i : Usize, i < maximum → (∀ m, m ≤ i.val → threshold bits.val < tail m) →
        ∃ j : Usize, j.val = i.val + 1 ∧
          sum_series_steps_loop contexts hooks (t.series i.val) bits maximum (t.context i.val)
              (t.sum i.val) i =
            sum_series_steps_loop contexts hooks (t.series j.val) bits maximum (t.context j.val)
              (t.sum j.val) j := by
      intro i hi habove
      have hs := notSmall _ (habove i.val le_rfl)
      obtain ⟨hterm, htail, hstops, hrest⟩ := h i hi fun m hm => notSmall _ (habove m hm.le)
      obtain ⟨hacc, hadv⟩ := hrest hs
      rw [hs] at hstops
      unfold Trace.Proposes at hterm
      unfold Trace.Bounds at htail
      unfold Trace.Answers at hstops
      unfold Trace.Accumulates at hacc
      unfold Trace.Advances at hadv
      obtain ⟨j, hj, hv⟩ := usize_succ i maximum hi
      refine ⟨j, hv, ?_⟩
      rw [loop_unfold]
      simp [sum_series_steps_loop.body, hi, hterm, htail, hstops, hacc, hadv, hj, hv, branch_ok]
    -- The steps whose tail bounds are above the threshold.
    have reach : ∀ n, n ≤ maximum.val → (∀ m, m < n → threshold bits.val < tail m) →
        ∃ i : Usize, i.val = n ∧ t.run contexts hooks bits maximum =
          sum_series_steps_loop contexts hooks (t.series n) bits maximum (t.context n)
            (t.sum n) i := by
      intro n
      induction n with
      | zero => exact fun _ _ => ⟨0#usize, by simp, rfl⟩
      | succ n ih =>
        intro hn habove
        obtain ⟨i, hi, hrun⟩ := ih (by omega) fun m hm => habove m (by omega)
        obtain ⟨j, hj, hstep⟩ := step i (by scalar_tac) fun m hm => habove m (by omega)
        subst hi
        exact ⟨j, hj, by rw [hrun, hstep, hj]⟩
    refine ⟨fun n hn => ?_, fun hn => ?_⟩
    · -- The step that stops: the partial sum is the one before this step.
      obtain ⟨-, hlt, hstop, habove⟩ := hsummed tail _ _ _ _ hn
      obtain ⟨i, hi, hrun⟩ := reach n (by omega) fun m hm => habove m (Nat.zero_le m) hm
      subst hi
      have hlt' : i < maximum := by scalar_tac
      have hs : small (tail i.val) bits.val = true := decide_eq_true hstop
      obtain ⟨hterm, htail, hstops, -⟩ :=
        h i hlt' fun m hm => notSmall _ (habove m (Nat.zero_le m) hm)
      rw [hs] at hstops
      unfold Trace.Proposes at hterm
      unfold Trace.Bounds at htail
      unfold Trace.Answers at hstops
      rw [hrun, loop_unfold]
      simp [sum_series_steps_loop.body, hlt', hterm, htail, hstops, branch_ok]
    · -- The bound.
      have habove := (hlimit tail _ _ _).mp hn
      obtain ⟨i, hi, hrun⟩ := reach maximum.val le_rfl
        fun m hm => habove m (Nat.zero_le m) (by omega)
      rw [hrun]
      exact loop_bound contexts hooks bits maximum _ _ _ i (by scalar_tac)
  · intro answers bits
    refine ⟨fun n => if answers n then threshold bits else threshold bits + 1, fun n => ?_⟩
    cases h : answers n <;> simp [small, h]

/-- Proves `SummerHaltsPassThrough`. -/
public theorem summerHaltsPassThrough : SummerHaltsPassThrough := by
  intro S B R C contexts hooks bits maximum t i hi hp h s c
  obtain ⟨j, hj, hrun⟩ := loop_reaches t contexts hooks bits maximum i.val (by scalar_tac)
    fun m hm => hp m (by scalar_tac)
  have hij : j = i := by scalar_tac
  subst hij
  rw [hrun, loop_unfold]
  refine ⟨fun hterm => ?_, fun hterm => ?_⟩
  · -- `term` halts.
    simp [sum_series_steps_loop.body, hi, hterm, branch_err, residual_same]
  unfold Trace.Proposes at hterm
  refine ⟨fun htail => ?_, fun htail => ?_⟩
  · -- `tail` halts.
    simp [sum_series_steps_loop.body, hi, hterm, htail, branch_ok, branch_err, residual_same]
  unfold Trace.Bounds at htail
  refine ⟨fun hstops => ?_, fun hstops => ?_⟩
  · -- The stop rule halts.
    simp [sum_series_steps_loop.body, hi, hterm, htail, hstops, branch_ok, branch_err,
      residual_same]
  unfold Trace.Answers at hstops
  refine ⟨fun hacc => ?_, fun hacc hadv => ?_⟩
  · -- `accumulate` halts.
    simp [sum_series_steps_loop.body, hi, hterm, htail, hstops, hacc, branch_ok, branch_err,
      residual_same]
  · -- `advance` halts.
    unfold Trace.Accumulates at hacc
    simp [sum_series_steps_loop.body, hi, hterm, htail, hstops, hacc, hadv, branch_ok, branch_err,
      residual_same]

/-- Proves `SummerRollbackRefines`. -/
public theorem summerRollbackRefines : SummerRollbackRefines := by
  intro S B R C contexts hooks series initial bits maximum c c1 s m hm
  refine ⟨fun p h => ?_, fun h c2 hs hr => ?_, ?_⟩
  · -- A partial sum: the context is that of the steps.
    unfold sum_series
    simp [hm, h]
  · -- A halt: the context is restored to the mark.
    unfold sum_series
    simp [hm, hs, hr]
  · intro state markOf outcome r r1 s1 c2 hmark hrestore hok herr hs hsum
    unfold sum_series at hsum
    simp only [hm, hs] at hsum
    unfold sumSeriesWithRollback
    cases r with
    | Ok _ =>
      simp at hsum
      obtain ⟨rfl, rfl, rfl⟩ := hsum
      simp [hok]
    | Err h =>
      cases hq : contexts.restore c1 m with
      | ret _ =>
        simp [hq] at hsum
        obtain ⟨rfl, rfl, rfl⟩ := hsum
        have hy := hrestore _ _ _ hq
        rw [hmark _ _ hm] at hy
        cases ho : outcome (.Err h) with
        | ok p => exact absurd ho (herr h p)
        | err _ => simp [hy]
        | state _ => simp [hy]
      | vis _ _ => simp [hq] at hsum
      | div => simp [hq] at hsum

/-- Proves `SummerBoundVerbatim`. -/
public theorem summerBoundVerbatim : SummerBoundVerbatim := by
  intro S B R C contexts hooks bits maximum
  refine ⟨fun h0 series initial c => ?_, fun t h => ?_⟩
  · -- The bound 0: the first round calls no hook.
    have hi : ¬ (0#usize : Usize) < maximum := by scalar_tac
    change sum_series_steps_loop contexts hooks series bits maximum c initial 0#usize = _
    rw [loop_unfold]
    simp [sum_series_steps_loop.body, hi, iterationLimit]
  · -- Any other bound: exactly `maximum` steps.
    obtain ⟨i, hi, hrun⟩ := loop_reaches t contexts hooks bits maximum maximum.val le_rfl
      fun m hm => h m (by scalar_tac)
    rw [hrun]
    exact loop_bound contexts hooks bits maximum _ _ _ i (by scalar_tac)

end Kalyx.Proofs.SeriesSummer.Refinement
