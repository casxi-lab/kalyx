module

public import Kalyx.Statements.SeriesKernels.Hooks
import Kalyx.Proofs.SeriesKernels.Reductions
import Kalyx.Proofs.SeriesKernels.Scalars
import Mathlib.Util.CountHeartbeats

/-!
# The hooks of the summation loop: refinement proofs

The theorems of the five registered statements of
`Kalyx.Statements.SeriesKernels.Hooks`, whose types are exactly those statements.
Each of them unfolds the functions that it is about and follows their calls, one
branch after the other. The rest is taken from lemmas: the power of two in
`stopRuleRefines` from `power_two_returns`, and the divisor and the division of a
`term` hook, as well as the absolute value of an exponent, from
`Kalyx.Proofs.SeriesKernels.Reductions`.

The other public theorems say what the kernels need of the same functions, from
fewer premises than the statements:

- `power_two_runs` and `small_runs` need no `WidthBounded`. For a shift that does not
  fit a `usize`, `power_two_runs` names the power that the code makes, and
  `small_runs` says only that the tail bound is compared with what `power_two`
  returned;
- `power_two_returns` says only that the call returns, and what a result is;
- the theorems whose names end in `_inverts` start from a result, and need neither
  `ContextReturns` nor `FaultReturns`.
-/

namespace Kalyx.Proofs.SeriesKernels.Hooks

open Aeneas Aeneas.Std Result
open KalyxGen.SeriesKernels
open number context numerical.interval numerical.elementary
open Kalyx.Statements.SeriesKernels
open Kalyx.Proofs.SeriesKernels.Scalars
open Kalyx.Proofs.SeriesKernels.Reductions
open Kalyx.Spec.Enclosures (ElementarySeriesKind threshold tailMultiplier subtractsAtStep
  stepDivisor)

variable {read : Integer → Int}

/-- Closes the branch of an error that `?` passes on, unchanged or as a halt. -/
local macro "wrapsimp" : tactic => `(tactic| simp [Done, Gives,
  core.result.Result.Insts.CoreOpsTry.branch,
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
  core.convert.FromSame, error.Halt.Insts.CoreConvertFromError.from])

/-- Takes the branch of a `?` whose argument is known. -/
local macro "br" : tactic => `(tactic| simp only [
  core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry_apply_pair, lift])

/-- Refutes that the branch of an error returned a value. -/
local macro "noerr" : tactic => `(tactic| (intros; simp [
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
  core.convert.FromSame, error.Halt.Insts.CoreConvertFromError.from]))

/-! ## The power of two -/

/-- The exponent of the power that `power_two` makes at `exponent` and the absolute
value `shift` of it: the shift is cut off to a `usize`. -/
@[expose] public def CutExponent (exponent : I64) (shift : U64) : Int :=
  if 0 ≤ exponent.val then ((UScalar.cast .Usize shift : Usize).val : Int)
  else -((UScalar.cast .Usize shift : Usize).val : Int)

/-- Nothing is cut off a shift that a `usize` holds. -/
public theorem cutExponent_eq {e : I64} {s : U64} (hs : s.val = e.val.natAbs)
    (h : s.val ≤ 2 ^ System.Platform.numBits - 1) : CutExponent e s = e.val := by
  unfold CutExponent
  rw [cast_u64_usize s h, hs]
  split_ifs <;> omega

/-- The power that `power_two` makes, for any shift. -/
private theorem power_made (hN : NumberDelivers codeOps read) {e : I64} {s : U64} {y : Rational}
    (hs : s.val ≤ 2 ^ 63)
    (h : Rational.power_of_two_unchecked (e ≥ 0#i64) (UScalar.cast .Usize s) = ok y) :
    Reads codeOps read y ((2 : Rat) ^ CutExponent e s) := by
  obtain ⟨h1, h2⟩ := returns_ok
    (hN.powerOfTwoUnchecked (decide (e ≥ 0#i64)) (UScalar.cast .Usize s)) h
  have hle := cast_u64_usize_le s
  refine ⟨h2 (by omega), ?_⟩
  rw [h1]
  congr 1
  unfold CutExponent
  by_cases h0 : e ≥ 0#i64
  · have h3 : 0 ≤ e.val := by scalar_tac
    simp [h0, h3]
  · have h3 : ¬ 0 ≤ e.val := by scalar_tac
    simp [h0, h3]

/-- The end of `power_two`, the charge and the power, as a code of its own. -/
private theorem power_charged (hN : NumberDelivers codeOps read) (hC : ContextReturns codeOps)
    (e : I64) (s amount : U64) (hs : s.val ≤ 2 ^ 63) (c : Context) :
    PowerCharged read (CutExponent e s) amount c (do
      let (r1, c2) ← Context.charge c amount
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let shift1 ← lift (UScalar.cast .Usize s)
        let r2 ← Rational.power_of_two_unchecked (e >= 0#i64) shift1
        ok (core.result.Result.Ok r2, c2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Rational (core.convert.FromSame error.Error) residual
        ok (r2, c2)) := by
  obtain ⟨⟨r1, c2⟩, h, -⟩ := hC.charge c amount
  have h' : Context.charge c amount = ok (r1, c2) := h
  refine ⟨(r1, c2), h', ?_⟩
  rw [h']
  cases r1 with
  | Err err => wrapsimp
  | Ok u =>
    obtain ⟨y, hy, -⟩ := hN.powerOfTwoUnchecked (decide (e ≥ 0#i64)) (UScalar.cast .Usize s)
    have hy' : Rational.power_of_two_unchecked (e ≥ 0#i64) (UScalar.cast .Usize s) = ok y := hy
    refine ⟨y, power_made hN hs hy', ?_⟩
    br
    simp only [hy', bind_ok]
    rfl

/-- `power_two` without `WidthBounded`: its calls, and the power of the exponent that
is left if a check of the width admits a shift that a `usize` does not hold. -/
public theorem power_two_runs (hN : NumberDelivers codeOps read) (hC : ContextReturns codeOps)
    (e : I64) (c : Context) :
    ∃ shift amount width : U64, shift.val = e.val.natAbs ∧ amount.val = shift.val + 1 ∧
      width.val = 2 ^ System.Platform.numBits - 1 ∧
      Checked (Context.check c .IntegerBits amount) id c
        (if width.val < shift.val then
          Checked (Context.check_width_at c .IntegerBits width (some shift) none) id c
            (PowerCharged read (CutExponent e shift) amount c)
        else PowerCharged read e.val amount c)
        (numerical.power_two e c) := by
  obtain ⟨s, hs, hs2⟩ := magnitude_eq e
  have hb : s.val ≤ 2 ^ 63 := by rw [hs2]; scalar_tac
  refine ⟨s, core.num.U64.saturating_add s 1#u64, UScalar.cast .U64 core.num.Usize.MAX, hs2,
    saturating_succ s hb, cast_usize_max, ?_⟩
  obtain ⟨r, hr, -⟩ := hC.check c .IntegerBits (core.num.U64.saturating_add s 1#u64)
  have hr' : Context.check c .IntegerBits (core.num.U64.saturating_add s 1#u64) = ok r := hr
  refine ⟨r, hr', ?_⟩
  unfold numerical.power_two
  simp only [hs, bind_ok, lift, hr']
  cases r with
  | Err err => wrapsimp
  | Ok u =>
    br
    have hcharged := power_charged hN hC e s (core.num.U64.saturating_add s 1#u64) hb c
    simp only [lift, bind_ok] at hcharged
    by_cases hbig : (UScalar.cast .U64 core.num.Usize.MAX : U64).val < s.val
    · have hbig' : s > (UScalar.cast .U64 core.num.Usize.MAX : U64) :=
        (UScalar.lt_equiv _ _).mpr hbig
      simp only [hbig, hbig', ite_true]
      obtain ⟨r1, hr1, -⟩ := hC.checkWidthAt c .IntegerBits
        (UScalar.cast .U64 core.num.Usize.MAX) (some s) none
      have hr1' : Context.check_width_at c .IntegerBits
        (UScalar.cast .U64 core.num.Usize.MAX) (some s) none = ok r1 := hr1
      refine ⟨r1, hr1', ?_⟩
      rw [hr1']
      cases r1 with
      | Err err => wrapsimp
      | Ok u =>
        br
        exact hcharged
    · have hbig' : ¬ s > (UScalar.cast .U64 core.num.Usize.MAX : U64) := fun h =>
        hbig ((UScalar.lt_equiv _ _).mp h)
      simp only [hbig, hbig', ite_false]
      rw [cutExponent_eq hs2 (by rw [cast_usize_max] at hbig; omega)] at hcharged
      exact hcharged

/-- If `power_two` returned a power, it is a valid number, and the exact power if the
checks bound the width or if a `usize` holds the shift. -/
public theorem power_two_inverts (hN : NumberDelivers codeOps read) {e : I64} {t : Rational}
    {c c1 : Context} (h : numerical.power_two e c = ok (.Ok t, c1)) :
    ValidRational codeOps read t ∧
      (WidthBounded codeOps ∨ e.val.natAbs ≤ 2 ^ System.Platform.numBits - 1 →
        value codeOps read t = 2 ^ e.val) := by
  obtain ⟨s, hs, hs2⟩ := magnitude_eq e
  have hb : s.val ≤ 2 ^ 63 := by rw [hs2]; scalar_tac
  unfold numerical.power_two at h
  simp only [hs, bind_ok, lift] at h
  obtain ⟨r, -, h⟩ := ok_of_bind h
  cases r with
  | Err err =>
    exfalso
    revert h
    wrapsimp
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    split_ifs at h with hbig
    · obtain ⟨r1, hr1, h⟩ := ok_of_bind h
      cases r1 with
      | Err err =>
        exfalso
        revert h
        wrapsimp
      | Ok u =>
        simp only [bind_ok] at h
        obtain ⟨_, c2, -, h⟩ := try_ok h (by noerr)
        obtain ⟨y, hy, h⟩ := ok_of_bind h
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        have hy' := power_made hN hb hy
        refine ⟨hy'.1, fun hw => ?_⟩
        have hfit : s.val ≤ 2 ^ System.Platform.numBits - 1 := by
          rcases hw with hw | hw
          · have h1 := hw c _ s none hr1
            rwa [cast_usize_max] at h1
          · rwa [hs2]
        rw [hy'.2, cutExponent_eq hs2 hfit]
    · obtain ⟨_, c2, -, h⟩ := try_ok h (by noerr)
      obtain ⟨y, hy, h⟩ := ok_of_bind h
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      have hy' := power_made hN hb hy
      refine ⟨hy'.1, fun _ => ?_⟩
      have hfit : s.val ≤ (UScalar.cast .U64 core.num.Usize.MAX : U64).val :=
        not_lt.mp fun h => hbig ((UScalar.lt_equiv _ _).mpr h)
      rw [cast_usize_max] at hfit
      rw [hy'.2, cutExponent_eq hs2 hfit]

/-- `power_two` returns, and a result is that of `power_two_inverts`. -/
public theorem power_two_returns (hN : NumberDelivers codeOps read)
    (hC : ContextReturns codeOps) (e : I64) (c : Context) :
    ∃ r c1, numerical.power_two e c = ok (r, c1) ∧ ∀ t, r = .Ok t →
      ValidRational codeOps read t ∧
        (WidthBounded codeOps ∨ e.val.natAbs ≤ 2 ^ System.Platform.numBits - 1 →
          value codeOps read t = 2 ^ e.val) := by
  have hcharged : ∀ (v : Int) (amount : U64) (code : Run Rational error.Error Context),
      PowerCharged read v amount c code → Ret code := fun v amount code h =>
    after_ret h fun _ _ h => by
      obtain ⟨p, -, h⟩ := h
      exact gives_ret h
  obtain ⟨r, c1, h⟩ : Ret (numerical.power_two e c) := by
    obtain ⟨s, amount, width, -, -, -, h⟩ := power_two_runs hN hC e c
    refine checked_ret h fun h => ?_
    split_ifs at h
    · exact checked_ret h fun h => hcharged _ _ _ h
    · exact hcharged _ _ _ h
  exact ⟨r, c1, h, by rintro t rfl; exact power_two_inverts hN h⟩

/-- Proves `PowerTwoRefines`. -/
public theorem powerTwoRefines : PowerTwoRefines := by
  intro read hN hC hW e c
  obtain ⟨s, hs, hs2⟩ := magnitude_eq e
  have hb : s.val ≤ 2 ^ 63 := by rw [hs2]; scalar_tac
  refine ⟨s, core.num.U64.saturating_add s 1#u64, UScalar.cast .U64 core.num.Usize.MAX, hs2,
    saturating_succ s hb, cast_usize_max, ?_⟩
  -- The first call checks the bits.
  obtain ⟨r, hr, -⟩ := hC.check c .IntegerBits (core.num.U64.saturating_add s 1#u64)
  have hr' : Context.check c .IntegerBits (core.num.U64.saturating_add s 1#u64) = ok r := hr
  refine ⟨r, hr', ?_⟩
  unfold numerical.power_two
  simp only [hs, bind_ok, lift, hr']
  cases r with
  | Err err => wrapsimp
  | Ok u =>
    br
    by_cases hbig : (UScalar.cast .U64 core.num.Usize.MAX : U64).val < s.val
    · -- The check of the width cannot admit the shift.
      have hbig' : s > (UScalar.cast .U64 core.num.Usize.MAX : U64) :=
        (UScalar.lt_equiv _ _).mpr hbig
      simp only [hbig, hbig', ite_true]
      obtain ⟨r1, hr1, -⟩ := hC.checkWidthAt c .IntegerBits
        (UScalar.cast .U64 core.num.Usize.MAX) (some s) none
      have hr1' : Context.check_width_at c .IntegerBits
        (UScalar.cast .U64 core.num.Usize.MAX) (some s) none = ok r1 := hr1
      refine ⟨r1, hr1', ?_⟩
      rw [hr1']
      cases r1 with
      | Err err => wrapsimp
      | Ok u => exact absurd (hW c _ s none hr1) (not_le.mpr hbig)
    · have hbig' : ¬ s > (UScalar.cast .U64 core.num.Usize.MAX : U64) := fun h =>
        hbig ((UScalar.lt_equiv _ _).mp h)
      simp only [hbig, hbig', ite_false]
      -- The charge, with both of its results, and the power.
      obtain ⟨⟨r2, c2⟩, h2, -⟩ := hC.charge c (core.num.U64.saturating_add s 1#u64)
      have h2' : Context.charge c (core.num.U64.saturating_add s 1#u64) = ok (r2, c2) := h2
      refine ⟨(r2, c2), h2', ?_⟩
      rw [h2']
      cases r2 with
      | Err err => wrapsimp
      | Ok u =>
        obtain ⟨y, hy, -⟩ := hN.powerOfTwoUnchecked (decide (e ≥ 0#i64)) (UScalar.cast .Usize s)
        have hy' : Rational.power_of_two_unchecked (e ≥ 0#i64) (UScalar.cast .Usize s) =
          ok y := hy
        have hmade := power_made hN hb hy'
        rw [cutExponent_eq hs2 (by rw [cast_usize_max] at hbig; omega)] at hmade
        refine ⟨y, hmade, ?_⟩
        br
        simp only [hy', bind_ok]
        rfl

/-! ## The stop rule -/

/-- The answer of the stop rule in terms of the values. -/
private theorem contract_small (q t : Rational) :
    (contract codeOps read).small q t =
      decide (value codeOps read q ≤ value codeOps read t) := by
  unfold Kalyx.Spec.Enclosures.ValuationContract.small contract
  rcases lt_trichotomy (value codeOps read q) (value codeOps read t) with h | h | h
  · simp [compare_lt_iff_lt.mpr h, h.le]
  · simp [h]
  · simp [compare_gt_iff_gt.mpr h, not_le.mpr h]

/-- `small` without `WidthBounded`: it compares the tail bound with what `power_two`
returned for the exponent `-(bits) - 4`, and is true exactly if the bound is not greater. -/
public theorem small_runs (hN : NumberDelivers codeOps read) (hC : ContextReturns codeOps)
    (q : Rational) (bits : U32) (c : Context) (hq : ValidRational codeOps read q) :
    ∃ exponent : I64, exponent.val = -(bits.val : Int) - 4 ∧
      After (numerical.power_two exponent c) id
        (fun t c1 => After (Rational.compare q t c1) id fun _ =>
          Gives (decide (value codeOps read q ≤ value codeOps read t)))
        (numerical.summer.small q bits c) := by
  obtain ⟨i, e, hi, he, hev⟩ := stop_exponent bits
  obtain ⟨r, c1, hr, ht⟩ := power_two_returns hN hC e c
  refine ⟨e, hev, (r, c1), hr, ?_⟩
  unfold numerical.summer.small
  simp only [lift, bind_ok, hi, he, hr, uncurry_apply_pair]
  cases r with
  | Err err => wrapsimp
  | Ok t =>
    obtain ⟨⟨r1, c2⟩, h, hP⟩ := hN.compare q t c1
    have h' : Rational.compare q t c1 = ok (r1, c2) := h
    refine ⟨(r1, c2), h', ?_⟩
    br
    simp only [numerical.compare, h', bind_ok, uncurry_apply_pair]
    cases r1 with
    | Err err => wrapsimp
    | Ok o =>
      have ho := hP o rfl hq (ht t rfl).1
      subst ho
      br
      rcases lt_trichotomy (value codeOps read q) (value codeOps read t) with h1 | h1 | h1
      · simp [Gives, Done, compare_lt_iff_lt.mpr h1, h1.le]
      · simp [Gives, Done, h1]
      · simp [Gives, Done, compare_gt_iff_gt.mpr h1, not_le.mpr h1]

/-- Proves `StopRuleRefines`. -/
public theorem stopRuleRefines : StopRuleRefines := by
  intro read hN hC hW
  have hsmall : ∀ (q : Rational) (bits : U32) (c : Context), ValidRational codeOps read q →
      ∃ exponent : I64, exponent.val = -(bits.val : Int) - 4 ∧
        After (numerical.power_two exponent c) id
          (fun t c1 code =>
            value codeOps read t = threshold bits.val ∧
            (contract codeOps read).small q t =
              Kalyx.Spec.Enclosures.small (value codeOps read q) bits.val ∧
            After (Rational.compare q t c1) id
              (fun _ => Gives ((contract codeOps read).small q t)) code)
          (numerical.summer.small q bits c) := by
    intro q bits c hq
    obtain ⟨i, e, hi, he, hev⟩ := stop_exponent bits
    obtain ⟨r, c1, hr, ht⟩ := power_two_returns hN hC e c
    refine ⟨e, hev, (r, c1), hr, ?_⟩
    unfold numerical.summer.small
    -- The power is that of the exponent `-(bits) - 4`.
    simp only [lift, bind_ok, hi, he, hr, uncurry_apply_pair]
    cases r with
    | Err err => wrapsimp
    | Ok t =>
      obtain ⟨hv, hval⟩ := ht t rfl
      have hth : value codeOps read t = threshold bits.val := by
        rw [hval (.inl hW), hev]
        rfl
      refine ⟨hth, by rw [contract_small, hth]; rfl, ?_⟩
      rw [contract_small]
      obtain ⟨⟨r1, c2⟩, h, hP⟩ := hN.compare q t c1
      have h' : Rational.compare q t c1 = ok (r1, c2) := h
      refine ⟨(r1, c2), h', ?_⟩
      br
      simp only [numerical.compare, h', bind_ok, uncurry_apply_pair]
      cases r1 with
      | Err err => wrapsimp
      | Ok o =>
        have ho := hP o rfl hq hv
        subst ho
        br
        -- The three results of the comparison.
        rcases lt_trichotomy (value codeOps read q) (value codeOps read t) with h1 | h1 | h1
        · simp [Gives, Done, compare_lt_iff_lt.mpr h1, h1.le]
        · simp [Gives, Done, h1]
        · simp [Gives, Done, compare_gt_iff_gt.mpr h1, not_le.mpr h1]
  refine ⟨fun q bits c hq => ⟨hsmall q bits c hq, ?_⟩, fun c => ?_, fun c m => ?_⟩
  · obtain ⟨e, -, h⟩ := hsmall q bits c hq
    obtain ⟨r, c1, h⟩ := after_ret h fun _ _ h => after_ret h.2.2 fun _ _ h => gives_ret h
    refine ⟨(r, c1), h, ?_⟩
    simp only [Context.Insts.KalyxNumericalSummerSummationContextRational.stops, h, bind_ok,
      uncurry_apply_pair]
    cases r <;> wrapsimp
  · obtain ⟨k, hk, -⟩ := hC.mark c
    exact ⟨k, hk, hk⟩
  · obtain ⟨k, hk, -⟩ := hC.restore c m
    exact ⟨k, hk, hk⟩

/-! ## The hooks of the series -/

/-- The end of a `term` hook, the divisor and the division, as a code of its own. -/
private theorem step_divided {S : Type} (hB : BallReturns codeOps read)
    (hF : FaultReturns codeOps) (kind : ElementarySeriesKind) (i : Usize)
    (step : Usize → U32 → Context → Run RealBall error.Error Context) (self : S) (x : RealBall)
    (bits : U32) (c : Context)
    (hstep : ∃ q, Reads codeOps read q ((stepDivisor kind i.val : Nat) : Rat) ∧
      step i bits c = RealBall.from_rational q bits c) :
    Keeps self (StepDivided read kind i x bits c) (do
      let (r, c2) ← step i bits c
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (r1, c3) ← numerical.elementary.divide_positive x val bits c2
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          ok (core.result.Result.Ok val1, self, c3)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            RealBall error.Halt.Insts.CoreConvertFromError residual
          ok (r2, self, c3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          RealBall error.Halt.Insts.CoreConvertFromError residual
        ok (r1, self, c2)) := by
  obtain ⟨q, hq, hs⟩ := hstep
  obtain ⟨⟨r, c1⟩, h, hP⟩ := hB.fromRational q bits c
  have h' : RealBall.from_rational q bits c = ok (r, c1) := h
  rw [hs, h']
  cases r with
  | Err e => exact ⟨(.Err (.Error e), self, c1), by wrapsimp, rfl, q, hq, _, h', rfl⟩
  | Ok v =>
    obtain ⟨r2, c2, h2, h3⟩ := divided hB hF x v bits c1 (hP v rfl hq.1)
    br
    simp only [h2, bind_ok, uncurry_apply_pair]
    cases r2 with
    | Err e =>
      refine ⟨(.Err (.Error e), self, c2), by wrapsimp, rfl, q, hq, _, h', ?_⟩
      exact h3 _ _ (by rintro _ ⟨⟩; rfl) (by rintro _ ⟨⟩)
    | Ok w =>
      refine ⟨(.Ok w, self, c2), by wrapsimp, rfl, q, hq, _, h', ?_⟩
      exact h3 _ _ (by rintro _ ⟨⟩) (by rintro _ ⟨⟩; rfl)

/-- The factor and the product of a `tail` hook. -/
private theorem tail_bound (hN : NumberDelivers codeOps read) (k : I64)
    (kind : ElementarySeriesKind) (hk : ((k.val : Int) : Rat) = tailMultiplier kind)
    (term : RealBall) (c : Context) :
    ∃ q, numerical.elementary.integer k = ok q ∧
      ∃ r c1, Rational.multiply term.upper q c = ok (r, c1) ∧
        ∀ code, code = ok ((match r with | .Ok a => .Ok a | .Err e => .Err (.Error e)), c1) →
          TailBound read kind term c code := by
  obtain ⟨q, hq, hq2⟩ := hN.integer k
  obtain ⟨⟨r, c1⟩, h, -⟩ := hN.multiply term.upper q c
  refine ⟨q, hq, r, c1, h, ?_⟩
  rintro code rfl
  refine ⟨q, by rw [← hk]; exact hq2, _, h, ?_⟩
  cases r <;> rfl

/-- Proves `ExpHooksRefine`. -/
public theorem expHooksRefine : ExpHooksRefine := by
  intro read hN hB hC hF self i bits c
  refine ⟨?_, fun term => ⟨?_, fun sum => ?_, rfl⟩⟩
  · -- The charge comes first, and then the product.
    obtain ⟨⟨r, c1⟩, h, -⟩ := hC.charge c 1#u64
    have h' : Context.charge c 1#u64 = ok (r, c1) := h
    unfold expHooks
    simp only [ExpSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.term, h', bind_ok,
      uncurry_apply_pair]
    cases r with
    | Err e => exact ⟨(.Err (.Error e), self, c1), by wrapsimp, rfl, _, rfl, rfl⟩
    | Ok u =>
      obtain ⟨⟨r1, c2⟩, h1, -⟩ := hB.multiply self.term self.x bits c1
      have h1' : RealBall.multiply self.term self.x bits c1 = ok (r1, c2) := h1
      br
      simp only [h1', bind_ok, uncurry_apply_pair]
      cases r1 with
      | Err e => exact ⟨(.Err (.Error e), self, c2), by wrapsimp, rfl, _, rfl, _, h1', rfl⟩
      | Ok p =>
        br
        obtain ⟨⟨r, s, c3⟩, he, hs, hd⟩ := step_divided hB hF .expSeries i
          numerical.elementary.step_plus_one self p bits c2 (step_plus_one_eq hN i bits c2)
        exact ⟨(r, s, c3), he, hs, _, rfl, _, h1', hd⟩
  · -- The factor is 2.
    obtain ⟨q, hq, r, c1, h, hc⟩ :=
      tail_bound hN 2#i64 .expSeries (by simp [tailMultiplier]) term c
    refine hc _ ?_
    unfold expHooks
    simp only [ExpSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.tail,
      RealBall.impl.upper, bind_ok, hq, h, uncurry_apply_pair]
    cases r <;> wrapsimp
  · obtain ⟨⟨r, c1⟩, h, -⟩ := hB.add sum term bits c
    have h' : RealBall.add sum term bits c = ok (r, c1) := h
    refine ⟨(r, c1), by simp [subtractsAtStep, h'], ?_⟩
    unfold expHooks
    simp only [ExpSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.accumulate,
      bind_ok, h', uncurry_apply_pair]
    cases r <;> wrapsimp

/-- Proves `LogHooksRefine`. -/
public theorem logHooksRefine : LogHooksRefine := by
  intro read hN hB hF self i bits c
  refine ⟨?_, fun term => ⟨?_, fun sum => ?_, ?_⟩⟩
  · unfold logHooks
    simp only [LogSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.term]
    exact step_divided hB hF .logSeries i numerical.elementary.step_odd self self.term bits c
      (step_odd_eq hN i bits c)
  · -- The factor is 3.
    obtain ⟨q, hq, r, c1, h, hc⟩ :=
      tail_bound hN 3#i64 .logSeries (by simp [tailMultiplier]) term c
    refine hc _ ?_
    unfold logHooks
    simp only [LogSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.tail,
      RealBall.impl.upper, bind_ok, hq, h, uncurry_apply_pair]
    cases r <;> wrapsimp
  · obtain ⟨⟨r, c1⟩, h, -⟩ := hB.add sum term bits c
    have h' : RealBall.add sum term bits c = ok (r, c1) := h
    refine ⟨(r, c1), by simp [subtractsAtStep, h'], ?_⟩
    unfold logHooks
    simp only [LogSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.accumulate,
      bind_ok, h', uncurry_apply_pair]
    cases r <;> wrapsimp
  · obtain ⟨⟨r, c1⟩, h, -⟩ := hB.multiply self.term self.square bits c
    have h' : RealBall.multiply self.term self.square bits c = ok (r, c1) := h
    refine ⟨(r, c1), h', ?_⟩
    unfold logHooks
    simp only [LogSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.advance, h',
      bind_ok, uncurry_apply_pair]
    cases r <;> wrapsimp

/-- Proves `AtanHooksRefine`. -/
public theorem atanHooksRefine : AtanHooksRefine := by
  intro read hN hB hF self i bits c
  refine ⟨?_, fun term => ⟨?_, fun sum => ?_, ?_⟩⟩
  · unfold atanHooks
    simp only [AtanSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.term]
    exact step_divided hB hF .atanSeries i numerical.elementary.step_odd self self.term bits c
      (step_odd_eq hN i bits c)
  · -- The factor is 2.
    obtain ⟨q, hq, r, c1, h, hc⟩ :=
      tail_bound hN 2#i64 .atanSeries (by simp [tailMultiplier]) term c
    refine hc _ ?_
    unfold atanHooks
    simp only [AtanSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.tail,
      RealBall.impl.upper, bind_ok, hq, h, uncurry_apply_pair]
    cases r <;> wrapsimp
  · obtain ⟨m, hm, hiff⟩ := usize_odd i
    unfold atanHooks
    simp only [AtanSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.accumulate,
      bind_ok, hm]
    by_cases hodd : i.val % 2 = 1
    · -- An odd step subtracts.
      obtain ⟨⟨r, c1⟩, h, -⟩ := hB.subtract sum term bits c
      have h' : RealBall.subtract sum term bits c = ok (r, c1) := h
      refine ⟨(r, c1), by simp [subtractsAtStep, hodd, h'], ?_⟩
      simp only [hiff.mpr hodd, ite_true, h', bind_ok, uncurry_apply_pair]
      cases r <;> wrapsimp
    · -- An even step adds.
      obtain ⟨⟨r, c1⟩, h, -⟩ := hB.add sum term bits c
      have h' : RealBall.add sum term bits c = ok (r, c1) := h
      have hne : ¬ m = 1#usize := fun h => hodd (hiff.mp h)
      refine ⟨(r, c1), by simp [subtractsAtStep, hodd, h'], ?_⟩
      simp only [hne, ite_false, h', bind_ok, uncurry_apply_pair]
      cases r <;> wrapsimp
  · obtain ⟨⟨r, c1⟩, h, -⟩ := hB.multiply self.term self.square bits c
    have h' : RealBall.multiply self.term self.square bits c = ok (r, c1) := h
    refine ⟨(r, c1), h', ?_⟩
    unfold atanHooks
    simp only [AtanSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.advance, h',
      bind_ok, uncurry_apply_pair]
    cases r <;> wrapsimp

/-! ## What a hook did if it returned -/

/-- A candidate term of the exponential is the product divided by `index + 1`. -/
public theorem exp_term_inverts (hN : NumberDelivers codeOps read) {self s : ExpSeries}
    {i : Usize} {bits : U32} {c c1 : Context} {t : RealBall}
    (h : expHooks.term self i bits c = ok (.Ok t, s, c1)) :
    s = self ∧ ∃ p d q c2 c3 c4,
      RealBall.multiply self.term self.x bits c2 = ok (.Ok p, c3) ∧
      Reads codeOps read q ((i.val + 1 : Nat) : Rat) ∧
      RealBall.from_rational q bits c3 = ok (.Ok d, c4) ∧
      RealBall.divide p d bits c4 = ok (.Ok (.Value t), c1) := by
  unfold expHooks at h
  simp only [ExpSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.term] at h
  obtain ⟨_, c2, -, h⟩ := try_ok h (by noerr)
  obtain ⟨p, c3, h1, h⟩ := try_ok h (by noerr)
  obtain ⟨d, c4, h2, h⟩ := try_ok h (by noerr)
  obtain ⟨w, c5, h3, h⟩ := try_ok h (by noerr)
  obtain ⟨q, hq, hs⟩ := step_plus_one_eq hN i bits c3
  rw [hs] at h2
  simp at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨rfl, p, d, q, c2, c3, c4, h1, hq, h2, divide_positive_inverts h3⟩

/-- A candidate term of the logarithm is the power divided by `2 * index + 1`. -/
public theorem log_term_inverts (hN : NumberDelivers codeOps read) {self s : LogSeries}
    {i : Usize} {bits : U32} {c c1 : Context} {t : RealBall}
    (h : logHooks.term self i bits c = ok (.Ok t, s, c1)) :
    s = self ∧ ∃ d q c2, Reads codeOps read q ((2 * i.val + 1 : Nat) : Rat) ∧
      RealBall.from_rational q bits c = ok (.Ok d, c2) ∧
      RealBall.divide self.term d bits c2 = ok (.Ok (.Value t), c1) := by
  unfold logHooks at h
  simp only [LogSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.term] at h
  obtain ⟨d, c2, h2, h⟩ := try_ok h (by noerr)
  obtain ⟨w, c3, h3, h⟩ := try_ok h (by noerr)
  obtain ⟨q, hq, hs⟩ := step_odd_eq hN i bits c
  rw [hs] at h2
  simp at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨rfl, d, q, c2, hq, h2, divide_positive_inverts h3⟩

/-- A candidate term of the arctangent is the power divided by `2 * index + 1`. -/
public theorem atan_term_inverts (hN : NumberDelivers codeOps read) {self s : AtanSeries}
    {i : Usize} {bits : U32} {c c1 : Context} {t : RealBall}
    (h : atanHooks.term self i bits c = ok (.Ok t, s, c1)) :
    s = self ∧ ∃ d q c2, Reads codeOps read q ((2 * i.val + 1 : Nat) : Rat) ∧
      RealBall.from_rational q bits c = ok (.Ok d, c2) ∧
      RealBall.divide self.term d bits c2 = ok (.Ok (.Value t), c1) := by
  unfold atanHooks at h
  simp only [AtanSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.term] at h
  obtain ⟨d, c2, h2, h⟩ := try_ok h (by noerr)
  obtain ⟨w, c3, h3, h⟩ := try_ok h (by noerr)
  obtain ⟨q, hq, hs⟩ := step_odd_eq hN i bits c
  rw [hs] at h2
  simp at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨rfl, d, q, c2, hq, h2, divide_positive_inverts h3⟩

/-- A tail bound of the exponential, for a valid term, is exact. -/
public theorem exp_tail_inverts (hN : NumberDelivers codeOps read) {self : ExpSeries} {i : Usize}
    {term : RealBall} {c c1 : Context} {q : Rational} (ht : ValidBall codeOps read term)
    (h : expHooks.tail self i term c = ok (.Ok q, c1)) :
    Reads codeOps read q (value codeOps read term.upper * tailMultiplier .expSeries) := by
  obtain ⟨k, hk, hk2⟩ := hN.integer 2#i64
  have hk' : numerical.elementary.integer 2#i64 = ok k := hk
  unfold expHooks at h
  simp only [ExpSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.tail,
    RealBall.impl.upper, bind_ok, hk'] at h
  obtain ⟨w, c2, h1, h⟩ := try_ok h (by noerr)
  simp at h
  obtain ⟨rfl, rfl⟩ := h
  have hw := yields_ok (hN.multiply term.upper k c) h1 ht.upper hk2.1
  rw [hk2.2] at hw
  simpa [tailMultiplier] using hw

/-- A tail bound of the logarithm, for a valid term, is exact. -/
public theorem log_tail_inverts (hN : NumberDelivers codeOps read) {self : LogSeries} {i : Usize}
    {term : RealBall} {c c1 : Context} {q : Rational} (ht : ValidBall codeOps read term)
    (h : logHooks.tail self i term c = ok (.Ok q, c1)) :
    Reads codeOps read q (value codeOps read term.upper * tailMultiplier .logSeries) := by
  obtain ⟨k, hk, hk2⟩ := hN.integer 3#i64
  have hk' : numerical.elementary.integer 3#i64 = ok k := hk
  unfold logHooks at h
  simp only [LogSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.tail,
    RealBall.impl.upper, bind_ok, hk'] at h
  obtain ⟨w, c2, h1, h⟩ := try_ok h (by noerr)
  simp at h
  obtain ⟨rfl, rfl⟩ := h
  have hw := yields_ok (hN.multiply term.upper k c) h1 ht.upper hk2.1
  rw [hk2.2] at hw
  simpa [tailMultiplier] using hw

/-- A tail bound of the arctangent, for a valid term, is exact. -/
public theorem atan_tail_inverts (hN : NumberDelivers codeOps read) {self : AtanSeries}
    {i : Usize} {term : RealBall} {c c1 : Context} {q : Rational}
    (ht : ValidBall codeOps read term) (h : atanHooks.tail self i term c = ok (.Ok q, c1)) :
    Reads codeOps read q (value codeOps read term.upper * tailMultiplier .atanSeries) := by
  obtain ⟨k, hk, hk2⟩ := hN.integer 2#i64
  have hk' : numerical.elementary.integer 2#i64 = ok k := hk
  unfold atanHooks at h
  simp only [AtanSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.tail,
    RealBall.impl.upper, bind_ok, hk'] at h
  obtain ⟨w, c2, h1, h⟩ := try_ok h (by noerr)
  simp at h
  obtain ⟨rfl, rfl⟩ := h
  have hw := yields_ok (hN.multiply term.upper k c) h1 ht.upper hk2.1
  rw [hk2.2] at hw
  simpa [tailMultiplier] using hw

/-- A partial sum of the exponential is a sum. -/
public theorem exp_accumulate_inverts {self : ExpSeries} {i : Usize} {sum term b : RealBall}
    {bits : U32} {c c1 : Context}
    (h : expHooks.accumulate self i sum term bits c = ok (.Ok b, c1)) :
    RealBall.add sum term bits c = ok (.Ok b, c1) := by
  unfold expHooks at h
  simp only [ExpSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.accumulate] at h
  obtain ⟨w, c2, h1, h⟩ := try_ok h (by noerr)
  simp at h
  obtain ⟨rfl, rfl⟩ := h
  exact h1

/-- A partial sum of the logarithm is a sum. -/
public theorem log_accumulate_inverts {self : LogSeries} {i : Usize} {sum term b : RealBall}
    {bits : U32} {c c1 : Context}
    (h : logHooks.accumulate self i sum term bits c = ok (.Ok b, c1)) :
    RealBall.add sum term bits c = ok (.Ok b, c1) := by
  unfold logHooks at h
  simp only [LogSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.accumulate] at h
  obtain ⟨w, c2, h1, h⟩ := try_ok h (by noerr)
  simp at h
  obtain ⟨rfl, rfl⟩ := h
  exact h1

/-- A partial sum of the arctangent is a difference at an odd step, and a sum at any
other. -/
public theorem atan_accumulate_inverts {self : AtanSeries} {i : Usize} {sum term b : RealBall}
    {bits : U32} {c c1 : Context}
    (h : atanHooks.accumulate self i sum term bits c = ok (.Ok b, c1)) :
    (if i.val % 2 = 1 then RealBall.subtract sum term bits c
      else RealBall.add sum term bits c) = ok (.Ok b, c1) := by
  obtain ⟨m, hm, hiff⟩ := usize_odd i
  unfold atanHooks at h
  simp only [AtanSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.accumulate,
    bind_ok, hm, hiff] at h
  split_ifs at h ⊢
  all_goals
    obtain ⟨w, c2, h1, h⟩ := try_ok h (by noerr)
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact h1

/-- After an advance of the logarithm, the power is the old one times the square. -/
public theorem log_advance_inverts {self s : LogSeries} {i : Usize} {term : RealBall}
    {bits : U32} {c c1 : Context} {u : Unit}
    (h : logHooks.advance self i term bits c = ok (.Ok u, s, c1)) :
    s.square = self.square ∧
      RealBall.multiply self.term self.square bits c = ok (.Ok s.term, c1) := by
  unfold logHooks at h
  simp only [LogSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.advance] at h
  obtain ⟨w, c2, h1, h⟩ := try_ok h (by noerr)
  simp at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, h1⟩

/-- After an advance of the arctangent, the power is the old one times the square. -/
public theorem atan_advance_inverts {self s : AtanSeries} {i : Usize} {term : RealBall}
    {bits : U32} {c c1 : Context} {u : Unit}
    (h : atanHooks.advance self i term bits c = ok (.Ok u, s, c1)) :
    s.square = self.square ∧
      RealBall.multiply self.term self.square bits c = ok (.Ok s.term, c1) := by
  unfold atanHooks at h
  simp only [AtanSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.advance] at h
  obtain ⟨w, c2, h1, h⟩ := try_ok h (by noerr)
  simp at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, h1⟩

end Kalyx.Proofs.SeriesKernels.Hooks
