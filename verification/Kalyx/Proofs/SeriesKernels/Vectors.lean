module

public import Kalyx.Statements.SeriesKernels.Vectors
import Kalyx.Proofs.SeriesKernels.Hooks
import Kalyx.Proofs.SeriesKernels.Reductions
import Kalyx.Proofs.SeriesKernels.Refinement
import Kalyx.Proofs.SeriesKernels.Scalars
import Mathlib.Util.CountHeartbeats

/-!
# The vectors of the elementary kernels: proof

The theorem of the registered statement of
`Kalyx.Statements.SeriesKernels.Vectors`, whose type is exactly that statement.

Each group of vectors has a lemma that puts numbers into a theorem about the function.
Where such a theorem needs to know that the power of two or the exponent is exact, the
numbers show it: the shifts fit the `usize`, and the parts of the arguments of the
logarithm are less than 4. So no vector assumes `WidthBounded`.
-/

namespace Kalyx.Proofs.SeriesKernels.Vectors

open Aeneas Aeneas.Std Result
open KalyxGen.SeriesKernels
open number context numerical.interval numerical.elementary
open Kalyx.Statements.SeriesKernels
open Kalyx.Proofs.SeriesKernels.Scalars
open Kalyx.Proofs.SeriesKernels.Reductions
open Kalyx.Proofs.SeriesKernels.Hooks
open Kalyx.Proofs.SeriesKernels.Refinement
open Kalyx.Spec.Enclosures (ElementarySeriesKind threshold tailMultiplier subtractsAtStep
  atanUnitArg logAtanhArg)

variable {read : Integer → Int}

/-! ## The power of two and the stop rule -/

private theorem power_vector (hN : NumberDelivers codeOps read) (hC : ContextReturns codeOps)
    (e : I64) (amount : U64) (p : Rat) (ha : amount.val = e.val.natAbs + 1)
    (hs : e.val.natAbs ≤ 2 ^ System.Platform.numBits - 1) (hp : (2 : Rat) ^ e.val = p) :
    PowerVector read e amount p := by
  intro c
  obtain ⟨s, a, w, h1, h2, h3, h⟩ := power_two_runs hN hC e c
  obtain rfl : a = amount := u64_ext (by rw [h2, h1, ha])
  have hn : ¬ w.val < s.val := by rw [h3, h1]; omega
  rw [ite_eq_right hn] at h
  unfold PowerCharged at h
  rw [hp] at h
  exact h

private theorem stop_vector (hN : NumberDelivers codeOps read) (hC : ContextReturns codeOps)
    (bits : U32) (amount : U64) (t : Rat) (ha : amount.val = bits.val + 5)
    (hs : bits.val + 4 ≤ 2 ^ System.Platform.numBits - 1) (ht : threshold bits.val = t) :
    StopVector read bits amount t := by
  intro q c hq
  obtain ⟨e, he, ⟨r, c1⟩, hr, h⟩ := small_runs hN hC q bits c hq
  obtain ⟨r1, h1, hp⟩ := power_vector hN hC e amount _ (by rw [ha, he]; omega)
    (by rw [he]; omega) rfl c
  refine ⟨r1, h1, ?_⟩
  cases r1 with
  | Err e1 =>
    have h2 : (ok (r, c1) : Run Rational error.Error Context) = ok (.Err e1, c) :=
      hr.symm.trans hp
    simp at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact h
  | Ok u =>
    obtain ⟨⟨r2, c2⟩, h2, hp⟩ := hp
    refine ⟨(r2, c2), h2, ?_⟩
    cases r2 with
    | Err e1 =>
      have h3 : (ok (r, c1) : Run Rational error.Error Context) = ok (.Err e1, c2) :=
        hr.symm.trans hp
      simp at h3
      obtain ⟨rfl, rfl⟩ := h3
      exact h
    | Ok u =>
      obtain ⟨p, hv, hp⟩ := hp
      have h3 : (ok (r, c1) : Run Rational error.Error Context) = ok (.Ok p, c2) :=
        hr.symm.trans hp
      simp at h3
      obtain ⟨rfl, rfl⟩ := h3
      obtain rfl : value codeOps read p = t := by
        rw [hv.2, he]
        exact ht
      exact ⟨p, ⟨hv.1, rfl⟩, h⟩

/-! ## The hooks and the halving -/

/-- The divisor of a step, `f` of the index. -/
private theorem step_vector (f : Nat → Nat) {index divisor : Nat}
    {step : Usize → U32 → Context → Run RealBall error.Error Context}
    (h : ∀ i bits c, ∃ q, Reads codeOps read q ((f i.val : Nat) : Rat) ∧
      step i bits c = RealBall.from_rational q bits c)
    (hd : f index = divisor) : StepVector read step index divisor := by
  intro i bits c hi
  obtain ⟨q, h1, h2⟩ := h i bits c
  rw [hi, hd] at h1
  exact ⟨q, h1, h2⟩

private theorem tail_vector (hN : NumberDelivers codeOps read) (kind : ElementarySeriesKind)
    {k b : Rat} (hk : tailMultiplier kind = k) (hb : 1 / 8 * k = b)
    {call : RealBall → Context → Run Rational error.Halt Context}
    (h : ∀ t c, TailBound read kind t c (call t c)) : TailVector read k b call := by
  intro t c ht
  obtain ⟨f, hf, ⟨r, c1⟩, hm, h⟩ := h t c
  rw [hk] at hf
  refine ⟨f, hf, (r, c1), hm, ?_⟩
  cases r with
  | Err e => exact h
  | Ok v =>
    have hv := (yields_ok (hN.multiply t.upper f c) hm ht.1 hf.1).2
    exact ⟨by rw [hv, ht.2, hf.2, hb], h⟩

/-- `halve` at `a`, for the count `n` that is the least one after which `|a|` is at most
1/2. -/
private theorem halve_vector (hN : NumberDelivers codeOps read) (a r : Rat) (n : Nat)
    (hn : n < 2 ^ 32) (hr : |a| / 2 ^ n = r) (hle : r ≤ 1 / 2)
    (hlt : 0 < n → (2 : Rat) ^ n < 4 * |a|) : HalveVector read a r n := by
  intro q c hq
  obtain ⟨x, half, two, hx, hh, ht, he⟩ := halve_eq hN q hq.1
  rw [hq.2] at hx
  refine ⟨x, hx, half, hh, two, ht, ?_⟩
  rw [he c]
  have hlt : ∀ m, m < n → 1 / 2 < |a| / 2 ^ m := by
    intro m hm
    have h1 : (2 : Rat) ^ (m + 1) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hm
    have h2 := hlt (by omega)
    rw [lt_div_iff₀ (by positivity)]
    rw [pow_succ] at h1
    linarith
  have h := halve_rounds hN hh ht |a| n hn (by rw [hr]; exact hle) hlt n 0 (by omega) 0#u32
    (by simp) x c (by simpa using hx)
  rw [hr] at h
  exact h

/-! ## The logarithm -/

private theorem log2_eq {q : Rat} (e : Int) (h1 : (2 : Rat) ^ e ≤ q) (h2 : q < 2 ^ (e + 1)) :
    Int.log 2 q = e := by
  have hq : 0 < q := lt_of_lt_of_le (by positivity) h1
  apply le_antisymm
  · have h := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) (x := e + 1) hq).mp
      (by exact_mod_cast h2)
    omega
  · exact (Int.zpow_le_iff_le_log (b := 2) (by norm_num) hq).mp (by exact_mod_cast h1)

private theorem log_vector (hN : NumberDelivers codeOps read) (hB : BallReturns codeOps read)
    (hC : ContextReturns codeOps) (hF : FaultReturns codeOps) {a : Rat} {e : Int} {z : Rat}
    (n d : Nat) (h : 0 < d ∧ Nat.gcd n d = 1 ∧ n < 4 ∧ d < 4) (ha : (n : Rat) / d = a)
    (h1 : (2 : Rat) ^ e ≤ a) (h2 : a < 2 ^ (e + 1)) (hz : logAtanhArg (a / 2 ^ e) = z) :
    LogVector read a e z := by
  intro q bits maximum c hq
  have hpos : 0 < value codeOps read q := by
    rw [hq.2]
    exact lt_of_lt_of_le (by positivity) h1
  have h := log_point_runs hN hB hC hF q bits maximum c hq.1 hpos (.inr (narrow_of n d h ha hq))
  rw [hq.2, log2_eq e h1 h2, hz] at h
  exact h

/-! ## The arctangent and the exponential -/

private theorem atan_vector (hN : NumberDelivers codeOps read) (hB : BallReturns codeOps read)
    (hC : ContextReturns codeOps) (hF : FaultReturns codeOps) {a : Rat}
    {inverse reduced : Option Rat} (h0 : 0 ≤ a)
    (h1 : (if 1 < a then some (1 / a) else none) = inverse)
    (h2 : (if 1 / 2 < inverse.getD a then some (atanUnitArg (inverse.getD a)) else none) =
      reduced) : AtanVector read a inverse reduced := by
  intro q bits maximum c hq
  obtain ⟨-, -, h3, h4⟩ := atanKernelsRefine read hN hB hC hF q bits maximum c hq.1
  rw [hq.2] at h3
  rw [hq.2, ite_eq_right (not_lt.mpr h0)] at h4
  refine ⟨h4, by rw [← h1]; exact h3, fun unit half one hu hh ho => ?_⟩
  have h := (atanKernelsRefine read hN hB hC hF unit bits maximum c hu.1).2.1 half one hh.1 ho
  rw [hu.2, hh.2, h2] at h
  exact h

/-- The exponential at an argument that is not 0, with the limits of the context. -/
public theorem exp_point_at (hN : NumberDelivers codeOps read) (hB : BallReturns codeOps read)
    (hC : ContextReturns codeOps) (hF : FaultReturns codeOps) (q : Rational) (bits : U32)
    (maximum : Usize) (c : Context) {limits : context.limits.Limits}
    (hl : Context.limits c = ok limits) {v : Rat} (hq : Reads codeOps read q v) (hv : v ≠ 0) :
    ExpCompared read |v| limits.max_integer_bits c
      (if (limits.max_integer_bits.val : Rat) < |v| then ExpOversized v limits.max_integer_bits
        else ExpReduced read q bits maximum)
      (numerical.elementary.exp_point q bits maximum c) := by
  have h := expPointRefines read hN hB hC hF q bits maximum c hq.1
  rw [hq.2, ite_eq_right hv] at h
  obtain ⟨l, hl', h⟩ := h
  obtain rfl : l = limits := Result.ok_injective (hl'.symm.trans hl)
  exact h

/-- The amount that a check reports at 1/2 past the limit is the limit plus 1, or none if
no `u64` holds it. -/
private theorem requested_past {limit : Nat} {v : Rat} (hv : |v| = limit + 1 / 2)
    {o : Option U64}
    (h : ∀ eval, Kalyx.Spec.Enclosures.expPoint limit v eval = .err (.resource
      (Kalyx.Spec.Context.fieldExceeded .integerBits limit (requested o)))) :
    (limit < 18446744073709551615 → ∃ n, o = some n ∧ n.val = limit + 1) ∧
      (limit = 18446744073709551615 → o = none) := by
  have hc : (Int.ceil |v|).toNat = limit + 1 := by
    have h : Int.ceil |v| = (limit : Int) + 1 := by
      rw [hv, Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    rw [h]
    omega
  have h1 := h (.state .undecided)
  unfold Kalyx.Spec.Enclosures.expPoint at h1
  rw [ite_eq_left (by rw [hv]; linarith), hc] at h1
  have h2 : Kalyx.Spec.Context.amountOf (limit + 1) = requested o := by
    simpa [Kalyx.Spec.Context.fieldExceeded] using h1
  unfold Kalyx.Spec.Context.amountOf Kalyx.Spec.Context.counterMax at h2
  cases o with
  | none =>
    refine ⟨fun hn => ?_, fun _ => rfl⟩
    rw [ite_eq_left (by omega)] at h2
    simp [requested] at h2
  | some u =>
    refine ⟨fun hn => ⟨u, rfl, ?_⟩, fun hn => ?_⟩
    · rw [ite_eq_left (by omega)] at h2
      simpa [requested] using h2.symm
    · rw [ite_eq_right (by omega)] at h2
      simp [requested] at h2

/-- V57: the exponential at 1/2 past the limit of the context. -/
public theorem exp_point_past (hN : NumberDelivers codeOps read) (hB : BallReturns codeOps read)
    (hC : ContextReturns codeOps) (hF : FaultReturns codeOps) (q : Rational) (bits : U32)
    (maximum : Usize) (c : Context) {limits : context.limits.Limits}
    (hl : Context.limits c = ok limits) {v : Rat}
    (hv : |v| = limits.max_integer_bits.val + 1 / 2) (hq : Reads codeOps read q v) :
    ∃ needed : Option U64,
      (limits.max_integer_bits.val < 18446744073709551615 →
        ∃ n, needed = some n ∧ n.val = limits.max_integer_bits.val + 1) ∧
      (limits.max_integer_bits.val = 18446744073709551615 → needed = none) ∧
      ExpCompared read (limits.max_integer_bits.val + 1 / 2) limits.max_integer_bits c
        (fun c1 => Checked (Context.check_bound_at c1 .IntegerBits needed none) .Error c1
          (Faulted .Internal
            (toStr "numeric exponential magnitude check did not reject oversized argument") c1))
        (numerical.elementary.exp_point q bits maximum c) := by
  have h0 : (0 : Rat) ≤ limits.max_integer_bits.val := by positivity
  have hne : v ≠ 0 := by
    rintro rfl
    rw [abs_zero] at hv
    linarith
  have h := exp_point_at hN hB hC hF q bits maximum c hl hq hne
  rw [ite_eq_left (by rw [hv]; linarith), hv] at h
  obtain ⟨a, ha, b, hb, ⟨r, c1⟩, hr, h⟩ := h
  cases r with
  | Err e =>
    by_cases hm : limits.max_integer_bits.val < 18446744073709551615
    · obtain ⟨u, hu⟩ : ∃ u : U64, u.val = limits.max_integer_bits.val + 1 :=
        ⟨UScalar.ofNatCore (limits.max_integer_bits.val + 1) (by simp; omega), by simp⟩
      exact ⟨some u, fun _ => ⟨u, rfl, hu⟩, fun h => absurd h hm.ne, a, ha, b, hb, _, hr, h⟩
    · exact ⟨none, fun h => absurd h hm, fun _ => rfl, a, ha, b, hb, _, hr, h⟩
  | Ok o =>
    obtain ⟨needed, h1, h2⟩ := h
    obtain ⟨h3, h4⟩ := requested_past hv h1
    exact ⟨needed, h3, h4, a, ha, b, hb, _, hr, h2⟩

/-! ## The statement -/

/-- Proves `KernelVectorWitnesses`. -/
public theorem kernelVectorWitnesses : KernelVectorWitnesses := by
  intro read hN hB hC hF
  have hw := u32_max_le_usize
  refine ⟨
    -- V15 to V21
    stop_vector hN hC _ _ _ (by simp) (by simp; omega) (by norm_num [threshold]),
    stop_vector hN hC _ _ _ (by simp) (by simp; omega) (by norm_num [threshold]),
    fun h => stop_vector hN hC _ _ _ (by simp) (by simp [h]) (by unfold threshold; congr 1),
    power_vector hN hC _ _ _ (by simp) (by simp) (by simp),
    power_vector hN hC _ _ _ (by simp) (by simp; omega) (by norm_num),
    power_vector hN hC _ _ _ (by simp) (by simp; omega) (by norm_num),
    fun h => power_vector hN hC _ _ _ (by simp) (by simp [h]) (by congr 1),
    -- V22 to V27
    step_vector (fun n => n + 1) (step_plus_one_eq hN) (by norm_num),
    step_vector (fun n => n + 1) (step_plus_one_eq hN) (by norm_num),
    step_vector (fun n => n + 1) (step_plus_one_eq hN) (by norm_num),
    step_vector (fun n => 2 * n + 1) (step_odd_eq hN) (by norm_num),
    step_vector (fun n => 2 * n + 1) (step_odd_eq hN) (by norm_num),
    step_vector (fun n => 2 * n + 1) (step_odd_eq hN) (by norm_num),
    ?_,
    -- V32 to V34
    fun self index => tail_vector hN .expSeries rfl (by norm_num [tailMultiplier])
      fun t c => ((expHooksRefine read hN hB hC hF self index 0#u32 c).2 t).1,
    fun self index => tail_vector hN .logSeries rfl (by norm_num [tailMultiplier])
      fun t c => ((logHooksRefine read hN hB hF self index 0#u32 c).2 t).1,
    fun self index => tail_vector hN .atanSeries rfl (by norm_num [tailMultiplier])
      fun t c => ((atanHooksRefine read hN hB hF self index 0#u32 c).2 t).1,
    -- V35 to V39
    halve_vector hN _ _ _ (by norm_num) (by norm_num) (by norm_num) (by simp),
    halve_vector hN _ _ _ (by norm_num) (by norm_num) (by norm_num) (by simp),
    halve_vector hN _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    halve_vector hN _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    halve_vector hN _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    -- V40 to V43
    log_vector hN hB hC hF 1 1 (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logAtanhArg]),
    log_vector hN hB hC hF 2 1 (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logAtanhArg]),
    log_vector hN hB hC hF 3 1 (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logAtanhArg]),
    log_vector hN hB hC hF 1 3 (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logAtanhArg]),
    -- V46 to V51
    atan_vector hN hB hC hF (by norm_num) (by norm_num) (by norm_num),
    atan_vector hN hB hC hF (by norm_num) (by norm_num) (by norm_num),
    atan_vector hN hB hC hF (by norm_num) (by norm_num) (by norm_num [atanUnitArg]),
    atan_vector hN hB hC hF (by norm_num) (by norm_num) (by norm_num [atanUnitArg]),
    atan_vector hN hB hC hF (by norm_num) (by norm_num) (by norm_num),
    atan_vector hN hB hC hF (by norm_num) (by norm_num) (by norm_num [atanUnitArg]),
    fun q bits maximum c => ⟨fun h0 => ⟨?_, ?_⟩, fun h => ?_, fun h => ?_,
      fun h0 => ?_, fun limits hl => ⟨fun v hv hq => ?_,
        fun v hv hq => exp_point_past hN hB hC hF q bits maximum c hl hv hq⟩⟩,
    log_run_vectors hN hB hC hF,
    fun bits maximum c c1 x => ⟨piRunRefines read hN hB hC hF bits maximum c, fun h => ?_,
      fun h => ?_⟩⟩
  -- V28 to V31
  · intro self index sum term bits c
    have h := ((atanHooksRefine read hN hB hF self index bits c).2 term).2.1 sum
    unfold Accumulated at h
    refine ⟨fun hi => ?_, fun hi => ?_⟩
    · have hs : subtractsAtStep .atanSeries index.val = false := by
        rcases hi with hi | hi <;> rw [hi] <;> rfl
      rw [hs] at h
      exact h
    · have hs : subtractsAtStep .atanSeries index.val = true := by
        rcases hi with hi | hi <;> rw [hi] <;> rfl
      rw [hs] at h
      exact h
  -- The two series at 0
  · have h := log_series_runs hN hB hC hF q bits maximum c h0.1
    unfold LogSeriesRuns at h
    rw [ite_eq_left h0.2] at h
    exact h
  · have h := atan_series_runs hN hB hC hF q bits maximum c h0.1
    unfold AtanSeriesRuns at h
    rw [ite_eq_left h0.2] at h
    exact h
  -- V44 and V45
  · rcases h with h | h <;>
      exact log_point_outside hN hF q bits maximum c h.1 (by rw [h.2]; norm_num)
  -- V52
  · have h1 := (atanKernelsRefine read hN hB hC hF q bits maximum c h.1).2.2.2
    rw [h.2, ite_eq_left (by norm_num),
      show |(-(3 / 4) : Rat)| = 3 / 4 by norm_num [abs_of_neg]] at h1
    exact h1
  -- V53
  · have h := expPointRefines read hN hB hC hF q bits maximum c h0.1
    rw [ite_eq_left h0.2] at h
    exact h
  -- V54 to V56
  · obtain ⟨hne, hle⟩ : v ≠ 0 ∧ |v| ≤ limits.max_integer_bits.val := by
      rcases hv with ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩
      · have h : (1 : Rat) ≤ limits.max_integer_bits.val := by exact_mod_cast hv
        exact ⟨by norm_num, by rw [abs_of_pos (by norm_num)]; linarith⟩
      · have h : (3 : Rat) ≤ limits.max_integer_bits.val := by exact_mod_cast hv
        exact ⟨by norm_num, by rw [abs_of_neg (by norm_num)]; linarith⟩
      · have h : (1 : Rat) ≤ limits.max_integer_bits.val := by exact_mod_cast hv
        exact ⟨by linarith, by rw [abs_of_nonneg (by linarith)]⟩
    have h := exp_point_at hN hB hC hF q bits maximum c hl hq hne
    rw [ite_eq_right (not_lt.mpr hle)] at h
    exact h
  -- V62
  · simpa using (yields_ok (hN.fraction 1#i64 5#i64 c) h).2.2
  · simpa using (yields_ok (hN.fraction 1#i64 239#i64 c) h).2.2

end Kalyx.Proofs.SeriesKernels.Vectors
