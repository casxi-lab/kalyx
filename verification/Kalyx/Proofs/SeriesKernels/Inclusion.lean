module

public import Kalyx.Statements.SeriesKernels.Inclusion
public import Kalyx.Statements.SeriesKernels.Reductions
import Kalyx.Proofs.SeriesKernels.Hooks
import Kalyx.Proofs.SeriesKernels.RealBounds
import Kalyx.Proofs.SeriesKernels.Reductions
import Kalyx.Proofs.SeriesKernels.Scalars
import Mathlib.Util.CountHeartbeats

/-!
# The inclusion of the elementary kernels: refinement proof

The theorem of the registered statement of
`Kalyx.Statements.SeriesKernels.Inclusion`, whose type is exactly that statement.

The statement speaks only of a call that returned a result, and it has no premise
that the calls return. So each proof starts from the result and goes through the
function call by call: as the result is not an error, every `?` took the branch of
its value, and the premises say what that value encloses. There is one public
theorem for each function, and the parts are:

- the summation, for any series whose hooks keep an invariant, by induction on the
  steps that are left. Whether the stop rule tells the truth does not matter, since
  the tail bound is good at every step;
- the comparison and the binary logarithm, where `WidthBounded` makes the bit lengths
  fit an `i64`;
- the constants, the division, the inverse, the remainder and the squares;
- the three series. Before step `n` the current term of the exponential encloses
  `x ^ n / n!`, and that of the other two `x ^ (2 * n + 1)`;
- the kernels of a point, where the remainder and the reductions of
  `Kalyx.Proofs.SeriesKernels.RealBounds` give the function itself;
- the three runs, which join the two endpoints.
-/

namespace Kalyx.Proofs.SeriesKernels.Inclusion

open Aeneas Aeneas.Std Result
open KalyxGen.SeriesKernels
open number context numerical.interval numerical.elementary
open Kalyx.Statements.SeriesKernels
open Kalyx.Proofs.SeriesKernels.Scalars
open Kalyx.Proofs.SeriesKernels.Reductions
open Kalyx.Proofs.SeriesKernels.Hooks
open Kalyx.Proofs.SeriesKernels.RealBounds
open Kalyx.Spec.Enclosures
  (ElementarySeriesKind KernelResult tailMultiplier expSeriesTerm logSeriesTerm atanSeriesTerm
   machinPi logPlacement)

variable {read : Integer → Int} (hN : NumberDelivers codeOps read)
  (hB : BallDelivers codeOps read)

/-! ## Following a result back through the calls -/

/-- Refutes that the branch of an error returned a value. -/
local macro "noerr" : tactic => `(tactic| (intros; simp [
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
  core.convert.FromSame, error.Halt.Insts.CoreConvertFromError.from]))

/-- A call whose result is known: the rest returned the result. -/
private theorem known_ok {A B : Type} {m : Result A} {f : A → Result B} {a : A} {y : B}
    (e : m = ok a) (h : Std.bind m f = ok y) : f a = ok y := by
  rw [e, bind_ok] at h
  exact h

/-- The branch that a condition took. -/
private theorem ite_ok {B : Type} {p : Prop} [Decidable p] {a b : Result B} {y : B}
    (h : (if p then a else b) = ok y) : (p ∧ a = ok y) ∨ (¬ p ∧ b = ok y) := by
  by_cases hp : p
  · rw [ite_eq_left hp] at h
    exact .inl ⟨hp, h⟩
  · rw [ite_eq_right hp] at h
    exact .inr ⟨hp, h⟩

/-- The value at the end of the code is the one that was returned. -/
private theorem value_ok {A E C : Type} {a b : A} {c c1 : C}
    (h : (ok (.Ok a, c) : Run A E C) = ok (.Ok b, c1)) : a = b := by
  cases Result.ok_injective h
  rfl

/-- A property of the values of a call that returns, at the value that it returned. -/
private theorem ran_ok {A E C : Type} {call : Run A E C} {P : A → Prop} {a : A} {c : C}
    (h : ∃ r c1, call = ok (r, c1) ∧ ∀ v, r = .Ok v → P v) (e : call = ok (.Ok a, c)) : P a := by
  obtain ⟨r, c1, hr, hP⟩ := h
  exact hP a (congrArg Prod.fst (Result.ok_injective (hr.symm.trans e)))

/-- `try_ok` for a check, which returns no context. -/
private theorem check_ok {A B E : Type} {call : Result (core.result.Result A E)} {y : B}
    {f : core.ops.control_flow.ControlFlow (core.result.Result Never E) A → Result B}
    (h : Std.bind call (fun r =>
      Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) fun cf => f cf) = ok y)
    (herr : ∀ e, f (.Break (.Err e)) ≠ ok y) :
    ∃ a, call = ok (.Ok a) ∧ f (.Continue a) = ok y := by
  obtain ⟨r, h1, h⟩ := ok_of_bind h
  cases r with
  | Ok a =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    exact ⟨a, h1, h⟩
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    exact absurd h (herr e)

/-- `try_ok` for a call that also returns a series. -/
private theorem series_ok {A B E S : Type} {call : Run A E (Prod S Context)} {y : B}
    {f : core.ops.control_flow.ControlFlow (core.result.Result Never E) A → S → Context →
      Result B}
    (h : Std.bind call (uncurry fun r => uncurry fun s c =>
      Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) fun cf => f cf s c) = ok y)
    (herr : ∀ e s c, f (.Break (.Err e)) s c ≠ ok y) :
    ∃ a s c, call = ok (.Ok a, s, c) ∧ f (.Continue a) s c = ok y := by
  obtain ⟨⟨r, s, c⟩, h1, h⟩ := ok_of_bind h
  cases r with
  | Ok a =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry_apply_pair] at h
    exact ⟨a, s, c, h1, h⟩
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry_apply_pair] at h
    exact absurd h (herr e s c)

/-- The difference of two `i64`, if it returned. -/
private theorem i64_sub_ok {x y z : I64} (h : x - y = ok z) : z.val = x.val - y.val := by
  have hs := IScalar.sub_equiv x y
  rw [h] at hs
  simp only [Result.match.ok] at hs
  exact hs.2.1

/-- The index after `x`, if it returned. -/
private theorem usize_succ_ok {x y : Usize} (h : x + 1#usize = ok y) : y.val = x.val + 1 := by
  have hs := UScalar.add_equiv x 1#usize
  rw [h] at hs
  simp only [Result.match.ok] at hs
  simpa using hs.2.1

/-! ## The summation -/

section Summation

variable {S : Type} {hooks : numerical.summer.Series S RealBall Rational Context} {bits : U32}
  {maximum : Usize}

/-- The end of a round at an error, which is not the round that is looked at. -/
private theorem round_error {A E F X W : Type} {conv : core.convert.From F E} {e : E}
    {r : ControlFlow X (Prod (core.result.Result A F) W)} {w : W}
    (hr : ∀ e w, r ≠ .done (.Err e, w)) :
    Std.bind (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual A conv
      (.Err e)) (fun v => ok (.done (v, w))) ≠ ok r := by
  intro h
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  obtain ⟨v, hv, h⟩ := ok_of_bind h
  obtain ⟨f, -, hf⟩ := ok_of_bind hv
  rw [← Result.ok_injective hf] at h
  exact hr f w (Result.ok_injective h).symm

/-- One round of the loop of `sum_series` that ends without an error: it is below the
bound and makes a candidate term and its tail bound. Then it stops with the sum before
it, or it accumulates the candidate, advances, and goes on at the next index. -/
public theorem summation_round_inverts {s : S} {c : Context} {sum : RealBall} {i : Usize}
    {r : ControlFlow (Prod S (Prod Context (Prod RealBall Usize)))
      (Prod (core.result.Result (numerical.summer.PartialSum RealBall Rational) error.Halt)
        (Prod S Context))}
    (h : numerical.summer.sum_series_steps_loop.body contextHooks hooks bits maximum s c sum i =
      ok r)
    (hr : ∀ e w, r ≠ .done (.Err e, w)) :
    i.val < maximum.val ∧ ∃ (t : RealBall) (q : Rational) (s1 : S) (c1 c2 : Context),
      hooks.term s i bits c = ok (.Ok t, s1, c1) ∧ hooks.tail s1 i t c1 = ok (.Ok q, c2) ∧
      ((∃ c3, r = .done (.Ok { sum := sum, tail := q }, s1, c3)) ∨
        ∃ (sum1 : RealBall) (u : Unit) (s2 : S) (c3 c4 c5 : Context) (j : Usize),
          hooks.accumulate s1 i sum t bits c3 = ok (.Ok sum1, c4) ∧
          hooks.advance s1 i t bits c4 = ok (.Ok u, s2, c5) ∧ j.val = i.val + 1 ∧
          r = .cont (s2, c5, sum1, j)) := by
  unfold numerical.summer.sum_series_steps_loop.body at h
  rcases ite_ok h with ⟨hi, h⟩ | ⟨-, h⟩
  · obtain ⟨t, s1, c1, h1, h⟩ := series_ok h fun _ _ _ => round_error hr
    obtain ⟨q, c2, h2, h⟩ := try_ok h fun _ _ => round_error hr
    obtain ⟨stop, c3, -, h⟩ := try_ok h fun _ _ => round_error hr
    refine ⟨(UScalar.lt_equiv _ _).mp hi, t, q, s1, c1, c2, h1, h2, ?_⟩
    rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
    · exact .inl ⟨c3, (Result.ok_injective h).symm⟩
    · obtain ⟨sum1, c4, h3, h⟩ := try_ok h fun _ _ => round_error hr
      obtain ⟨u, s2, c5, h4, h⟩ := series_ok h fun _ _ _ => round_error hr
      obtain ⟨j, hj, h⟩ := ok_of_bind h
      exact .inr ⟨sum1, u, s2, c3, c4, c5, j, h3, h4, usize_succ_ok hj,
        (Result.ok_injective h).symm⟩
  · exact absurd (Result.ok_injective h).symm (hr _ _)

/-- The partial sum `p` belongs to some step `n` below the bound: its sum encloses the exact
sum `sums n` before that step, and its tail bound is good for the exact next term `next n`. -/
public def Stopped (read : Integer → Int) (kind : ElementarySeriesKind) (maximum : Usize)
    (sums next : ℕ → ℝ) (p : numerical.summer.PartialSum RealBall Rational) : Prop :=
  ∃ n, n < maximum.val ∧ Encloses codeOps read p.sum (sums n) ∧
    ValidRational codeOps read p.tail ∧
    (tailMultiplier kind : ℝ) * next n ≤ (value codeOps read p.tail : ℝ)

/-- A summation that returned a partial sum stopped at some step `n` below the bound.
`Inv n s` says that the series `s` stands before step `n`, `next n` is the exact candidate
term of step `n`, and `sums n` the exact sum before it. If the hooks keep to these, the
sum encloses `sums n`, and the tail bound is good for `next n`. The answer of the stop rule
is not used. -/
public theorem sum_series_inverts {kind : ElementarySeriesKind} {sums next : ℕ → ℝ}
    {Inv : ℕ → S → Prop}
    (hterm : ∀ (s s1 : S) (i : Usize) (t : RealBall) (c c1 : Context), Inv i.val s →
      hooks.term s i bits c = ok (.Ok t, s1, c1) →
      s1 = s ∧ Encloses codeOps read t (next i.val))
    (htail : ∀ (s : S) (i : Usize) (t : RealBall) (q : Rational) (c c1 : Context),
      Encloses codeOps read t (next i.val) → hooks.tail s i t c = ok (.Ok q, c1) →
      ValidRational codeOps read q ∧
        (tailMultiplier kind : ℝ) * next i.val ≤ (value codeOps read q : ℝ))
    (haccumulate : ∀ (s : S) (i : Usize) (sum t b : RealBall) (c c1 : Context),
      Encloses codeOps read sum (sums i.val) → Encloses codeOps read t (next i.val) →
      hooks.accumulate s i sum t bits c = ok (.Ok b, c1) →
      Encloses codeOps read b (sums (i.val + 1)))
    (hadvance : ∀ (s s1 : S) (i : Usize) (t : RealBall) (u : Unit) (c c1 : Context),
      Inv i.val s → Encloses codeOps read t (next i.val) →
      hooks.advance s i t bits c = ok (.Ok u, s1, c1) → Inv (i.val + 1) s1)
    {s s1 : S} {initial : RealBall} {p : numerical.summer.PartialSum RealBall Rational}
    {c c1 : Context} (hs : Inv 0 s) (hinitial : Encloses codeOps read initial (sums 0))
    (h : numerical.summer.sum_series contextHooks hooks s initial bits maximum c =
      ok (.Ok p, s1, c1)) :
    Stopped read kind maximum sums next p := by
  have steps : ∀ (fuel : ℕ) (s : S) (sum : RealBall) (i : Usize) (c : Context),
      i.val ≤ maximum.val → maximum.val < i.val + fuel → Inv i.val s →
      Encloses codeOps read sum (sums i.val) →
      numerical.summer.sum_series_steps_loop contextHooks hooks s bits maximum c sum i =
        ok (.Ok p, s1, c1) → Stopped read kind maximum sums next p := by
    intro fuel
    induction fuel with
    | zero =>
      intro s sum i c h1 h2
      exact absurd h2 (by omega)
    | succ fuel ih =>
      intro s sum i c _ hfuel hinv hsum h
      unfold numerical.summer.sum_series_steps_loop at h
      unfold loop at h
      obtain ⟨r, hr, h⟩ := ok_of_bind h
      have herr : ∀ e w, r ≠ .done (.Err e, w) := by
        rintro e w rfl
        cases Result.ok_injective h
      obtain ⟨hi, t, q, s2, c2, c3, h1, h2, hend⟩ := summation_round_inverts hr herr
      obtain ⟨hsame, ht⟩ := hterm s s2 i t c c2 hinv h1
      rw [hsame] at h2 hend
      have hq := htail s i t q c2 c3 ht h2
      rcases hend with ⟨c4, rfl⟩ | ⟨sum1, u, s3, c4, c5, c6, j, h3, h4, hj, rfl⟩
      · -- The step that stops returns the sum before it.
        have hp := value_ok h
        rw [← hp]
        exact ⟨i.val, hi, hsum, hq.1, hq.2⟩
      · -- The step that goes on keeps the invariant.
        refine ih s3 sum1 j c6 (by omega) (by omega) ?_ ?_ h
        · rw [hj]
          exact hadvance s s3 i t u c5 c6 hinv ht h4
        · rw [hj]
          exact haccumulate s i sum t sum1 c4 c5 hsum ht h3
  unfold numerical.summer.sum_series at h
  obtain ⟨mark, -, h⟩ := ok_of_bind h
  obtain ⟨⟨r, s2, c2⟩, h1, h⟩ := ok_of_bind h
  simp only [uncurry_apply_pair] at h
  have zero : (0#usize : Usize).val = 0 := by simp
  cases r with
  | Ok p1 =>
    exact steps (maximum.val + 1) s initial 0#usize c (by omega) (by omega)
      (by rw [zero]; exact hs) (by rw [zero]; exact hinitial) (h1.trans h)
  | Err e =>
    obtain ⟨c3, -, h⟩ := ok_of_bind h
    simp at h

end Summation

/-! ## The numbers -/

section Numbers

include hN

/-- `above` tells the truth. -/
public theorem above_tells {x bound : Rational} {big : Bool} {c c1 : Context}
    (h : numerical.elementary.above x bound c = ok (.Ok big, c1))
    (hx : ValidRational codeOps read x) (hb : ValidRational codeOps read bound) :
    big = true ↔ value codeOps read bound < value codeOps read x := by
  obtain ⟨r, c2, -, e⟩ := above_eq hN x bound c hx hb
  rw [e] at h
  cases r with
  | Err err => simp at h
  | Ok o =>
    rw [← value_ok h]
    exact decide_eq_true_iff

/-- A clone encloses what the original encloses. -/
public theorem clone_encloses {x b : RealBall} {u : ℝ}
    (h : RealBall.Insts.CoreCloneClone.clone x = ok b) (hx : Encloses codeOps read x u) :
    Encloses codeOps read b u := by
  obtain ⟨valid, lower, upper⟩ := hx
  unfold RealBall.Insts.CoreCloneClone.clone at h
  obtain ⟨lo, h1, h⟩ := ok_of_bind h
  obtain ⟨hi, h2, h⟩ := ok_of_bind h
  obtain ⟨p, -, h⟩ := ok_of_bind h
  have hlo := returns_ok (hN.clone x.lower) h1 valid.lower
  have hhi := returns_ok (hN.clone x.upper) h2 valid.upper
  have lower' : (value codeOps read lo : ℝ) ≤ u := by
    rw [hlo.2]
    exact lower
  have upper' : u ≤ (value codeOps read hi : ℝ) := by
    rw [hhi.2]
    exact upper
  rw [← Result.ok_injective h]
  exact ⟨⟨hlo.1, hhi.1, Rat.cast_le.mp (lower'.trans upper')⟩, lower', upper'⟩

/-- `floor_log2` returns the exponent `e` with `2 ^ e ≤ q < 2 ^ (e + 1)`: both checks of
the width admitted, so the bit lengths fit an `i64`, and one comparison decides between the
two exponents that are left. -/
public theorem floor_log2_inverts (hW : WidthBounded codeOps) {q : Rational} {e : I64}
    {c c1 : Context} (hq : ValidRational codeOps read q)
    (hpos : 0 < value codeOps read q) (h : numerical.floor_log2 q c = ok (.Ok e, c1)) :
    (2 : ℚ) ^ e.val ≤ value codeOps read q ∧ value codeOps read q < (2 : ℚ) ^ (e.val + 1) := by
  have hd : (0 : ℤ) < read q.denominator := hq.positive
  have hd' : (0 : ℚ) < (read q.denominator : ℚ) := by exact_mod_cast hd
  have hn : (0 : ℤ) < read q.numerator := by
    have h1 : (0 : ℚ) < (read q.numerator : ℚ) / (read q.denominator : ℚ) := hpos
    exact_mod_cast (div_pos_iff_of_pos_right hd').mp h1
  unfold numerical.floor_log2 at h
  simp only [isPositive_eq hN hq, Rational.impl.numerator, Rational.impl.denominator, lift,
    bind_ok] at h
  obtain ⟨_, -, h⟩ := ok_of_bind h
  obtain ⟨nb, hnb, h⟩ := ok_of_bind h
  obtain ⟨db, hdb, h⟩ := ok_of_bind h
  replace hnb := returns_ok (hN.bits q.numerator) hnb hq.numerator
  replace hdb := returns_ok (hN.bits q.denominator) hdb hq.denominator
  obtain ⟨_, h1, h⟩ := check_ok h (by noerr)
  have wn : nb.val ≤ 2 ^ 63 - 1 := (hW c _ nb none h1).trans cast_i64_max.le
  obtain ⟨_, h2, h⟩ := check_ok h (by noerr)
  have wd : db.val ≤ 2 ^ 63 - 1 := (hW c _ db none h2).trans cast_i64_max.le
  obtain ⟨guess, hguess, h⟩ := ok_of_bind h
  replace hguess := i64_sub_ok hguess
  rw [hcast_u64 nb wn, hcast_u64 db wd, hnb, hdb] at hguess
  have bounds : (2 : ℚ) ^ (guess.val - 1) ≤ value codeOps read q ∧
      value codeOps read q < (2 : ℚ) ^ (guess.val + 1) := fraction_bounds hn hd hguess
  obtain ⟨t, c2, ht, h⟩ := try_ok h (by noerr)
  replace ht := power_two_inverts hN ht
  obtain ⟨o, c3, ho, h⟩ := try_ok h (by noerr)
  replace ho := yields_ok (hN.compare q t c2) ho hq ht.1
  rw [ht.2 (.inl hW)] at ho
  cases o with
  | lt =>
    obtain ⟨g, hg, h⟩ := ok_of_bind h
    have hv : g.val = guess.val - 1 := by simpa using i64_sub_ok hg
    rw [← value_ok h, hv, sub_add_cancel]
    exact ⟨bounds.1, compare_lt_iff_lt.mp ho.symm⟩
  | eq =>
    rw [← value_ok h]
    exact ⟨(compare_eq_iff_eq.mp ho.symm).ge, bounds.2⟩
  | gt =>
    rw [← value_ok h]
    exact ⟨(compare_gt_iff_gt.mp ho.symm).le, bounds.2⟩

end Numbers

/-! ## The operations of the enclosures -/

section Operations

include hB

variable {x y b : RealBall} {u v : ℝ} {bits : U32} {c c1 : Context}

private theorem add_encloses (h : RealBall.add x y bits c = ok (.Ok b, c1))
    (hx : Encloses codeOps read x u) (hy : Encloses codeOps read y v) :
    Encloses codeOps read b (u + v) :=
  yields_ok (hB.2.add x y bits c) h u v hx hy

private theorem subtract_encloses (h : RealBall.subtract x y bits c = ok (.Ok b, c1))
    (hx : Encloses codeOps read x u) (hy : Encloses codeOps read y v) :
    Encloses codeOps read b (u - v) :=
  yields_ok (hB.2.subtract x y bits c) h u v hx hy

private theorem multiply_encloses (h : RealBall.multiply x y bits c = ok (.Ok b, c1))
    (hx : Encloses codeOps read x u) (hy : Encloses codeOps read y v) :
    Encloses codeOps read b (u * v) :=
  yields_ok (hB.2.multiply x y bits c) h u v hx hy

private theorem divide_encloses (h : RealBall.divide x y bits c = ok (.Ok (.Value b), c1))
    (hx : Encloses codeOps read x u) (hy : Encloses codeOps read y v) :
    Encloses codeOps read b (u / v) :=
  (yields_ok (hB.2.divide x y bits c b) h rfl u v hx hy).2

private theorem square_encloses (h : RealBall.square x bits c = ok (.Ok b, c1))
    (hx : Encloses codeOps read x u) :
    Encloses codeOps read b (u ^ 2) :=
  yields_ok (hB.2.square x bits c) h u hx

private theorem negate_encloses (h : RealBall.negate x c = ok (.Ok b, c1))
    (hx : Encloses codeOps read x u) :
    Encloses codeOps read b (-u) :=
  yields_ok (hB.2.negate x c) h u hx

private theorem bounds_enclose {lo hi : Rational}
    (h : RealBall.from_bounds lo hi bits c = ok (.Ok b, c1))
    (hlo : ValidRational codeOps read lo) (hhi : ValidRational codeOps read hi) :
    ValidBall codeOps read b ∧
      (value codeOps read b.lower : ℝ) ≤ (value codeOps read lo : ℝ) ∧
      (value codeOps read hi : ℝ) ≤ (value codeOps read b.upper : ℝ) := by
  have hb := yields_ok (hB.2.fromBounds lo hi bits c) h hlo hhi
  exact ⟨yields_ok (hB.1.fromBounds lo hi bits c) h hlo hhi, Rat.cast_le.mpr hb.1,
    Rat.cast_le.mpr hb.2⟩

/-- The outer endpoints of the results at the two endpoints, rounded outward, make a result
for the enclosure. -/
private theorem bounds_join {f : ℝ → ℝ} {self lo hi : RealBall}
    (h : RealBall.from_bounds lo.lower hi.upper bits c = ok (.Ok b, c1))
    (valid : ValidBall codeOps read self)
    (hlo : Encloses codeOps read lo (f (value codeOps read self.lower)))
    (hhi : Encloses codeOps read hi (f (value codeOps read self.upper))) :
    ∃ hb, KernelResult f (ballOf codeOps read self valid) (ballOf codeOps read b hb) := by
  obtain ⟨validLo, lower, -⟩ := hlo
  obtain ⟨validHi, -, upper⟩ := hhi
  obtain ⟨hb, h1, h2⟩ := bounds_enclose hB h validLo.lower validHi.upper
  exact ⟨hb, h1.trans lower, upper.trans h2⟩

/-- `point` encloses the value of its argument. -/
public theorem point_encloses {q : Rational} {w : ℚ}
    (h : numerical.elementary.point q bits c = ok (.Ok b, c1)) (hq : Reads codeOps read q w) :
    Encloses codeOps read b w := by
  rw [← hq.2]
  exact yields_ok (hB.2.fromRational q bits c) h hq.1

/-- `divide_positive` encloses the quotient. -/
public theorem divide_positive_encloses
    (h : numerical.elementary.divide_positive x y bits c = ok (.Ok b, c1))
    (hx : Encloses codeOps read x u) (hy : Encloses codeOps read y v) :
    Encloses codeOps read b (u / v) :=
  divide_encloses hB (divide_positive_inverts h) hx hy

/-- `reciprocal_positive` encloses the inverse. -/
public theorem reciprocal_positive_encloses
    (h : numerical.elementary.reciprocal_positive x bits c = ok (.Ok b, c1))
    (hx : Encloses codeOps read x u) : Encloses codeOps read b (1 / u) :=
  (yields_ok (hB.2.reciprocal x bits c b) (reciprocal_positive_inverts h) rfl u hx).2

/-- `square_repeatedly` encloses the power of two of its argument. -/
public theorem square_repeatedly_encloses {squares : U32}
    (h : numerical.elementary.square_repeatedly x squares bits c = ok (.Ok b, c1))
    (hx : Encloses codeOps read x u) : Encloses codeOps read b (u ^ 2 ^ squares.val) := by
  have hstep : ∀ n b c b' c', Encloses codeOps read b (u ^ 2 ^ n) →
      RealBall.square b bits c = ok (.Ok b', c') → Encloses codeOps read b' (u ^ 2 ^ (n + 1)) := by
    intro n b c b' c' hb h
    have hb' := square_encloses hB h hb
    rwa [← pow_mul, ← pow_succ] at hb'
  have hb := ran_ok (squares_return (P := fun n b => Encloses codeOps read b (u ^ 2 ^ n)) hB.1
    bits hstep squares x c (by simpa using hx)) h
  exact hb

include hN

/-- `int` encloses its argument. -/
public theorem int_encloses {n : I64}
    (h : numerical.elementary.int n bits c = ok (.Ok b, c1)) (hn : (n.val : ℝ) = u) :
    Encloses codeOps read b u := by
  unfold numerical.elementary.int at h
  obtain ⟨q, hq, h⟩ := ok_of_bind h
  replace hq := returns_ok (hN.integer n) hq
  have hb := point_encloses hB h hq
  rwa [Rat.cast_intCast, hn] at hb

/-- `enclose` encloses every number whose distance from the sum the tail bound covers,
on the side or on both sides that the shape of the remainder names. -/
public theorem enclose_encloses (rem : Kalyx.Spec.Enclosures.Remainder) {tail : Rational}
    (h : numerical.elementary.enclose x tail (remainderCode rem) bits c = ok (.Ok b, c1))
    (hx : Encloses codeOps read x u) (ht : ValidRational codeOps read tail)
    (hv : (rem.lower (value codeOps read tail) : ℝ) ≤ v - u ∧
      v - u ≤ (value codeOps read tail : ℝ)) : Encloses codeOps read b v := by
  obtain ⟨valid, lower, upper⟩ := hx
  have lower' : (value codeOps read x.lower : ℝ) ≤ u := lower
  have upper' : u ≤ (value codeOps read x.upper : ℝ) := upper
  obtain ⟨lo, hi, c2, hlo, hhi, h⟩ := enclose_inverts hN valid ht h
  obtain ⟨hb, h1, h2⟩ := bounds_enclose hB h hlo.1 hhi.1
  rw [hlo.2, Rat.cast_add] at h1
  rw [hhi.2, Rat.cast_add] at h2
  have low : (value codeOps read b.lower : ℝ) ≤ v := by linarith [hv.1]
  have high : v ≤ (value codeOps read b.upper : ℝ) := by linarith [hv.2]
  exact ⟨hb, low, high⟩

end Operations

/-! ## The three series -/

/-- A tail bound that is `m` times the upper endpoint of a term is at least `m` times what
the term encloses. -/
private theorem tail_encloses {t : RealBall} {q : Rational} {u : ℝ} {m : ℚ} (hm : 0 ≤ m)
    (ht : Encloses codeOps read t u)
    (h : ValidBall codeOps read t → Reads codeOps read q (value codeOps read t.upper * m)) :
    ValidRational codeOps read q ∧ (m : ℝ) * u ≤ (value codeOps read q : ℝ) := by
  obtain ⟨valid, -, upper⟩ := ht
  obtain ⟨hq, hv⟩ := h valid
  refine ⟨hq, ?_⟩
  rw [hv, Rat.cast_mul, mul_comm (m : ℝ) u]
  exact mul_le_mul_of_nonneg_right upper (Rat.cast_nonneg.mpr hm)

section Series

include hN hB

variable {power factor square initial : RealBall} {x : ℝ} {bits : U32} {maximum : Usize}
  {p : numerical.summer.PartialSum RealBall Rational} {c c1 : Context}

/-- The summation of the exponential series stops with an enclosure of the partial sum, and
its tail bound is good for the next term. -/
public theorem exp_series_encloses {after : ExpSeries}
    (h : numerical.summer.sum_series contextHooks expHooks { x := factor, term := power }
      initial bits maximum c = ok (.Ok p, after, c1))
    (hx : Encloses codeOps read factor x) (hpower : Encloses codeOps read power 1)
    (hinitial : Encloses codeOps read initial 1) :
    Stopped read .expSeries maximum (fun n => (Finset.range (n + 1)).sum (expSeriesTerm x))
      (fun n => expSeriesTerm x (n + 1)) p := by
  refine sum_series_inverts (hooks := expHooks)
    (Inv := fun n s => Encloses codeOps read s.term (expSeriesTerm x n) ∧
      Encloses codeOps read s.x x) (s := { x := factor, term := power })
    ?_ ?_ ?_ ?_ ⟨?_, hx⟩ ?_ h
  · intro s s1 i t c c1 hinv h
    obtain ⟨hsame, a, d, q, c2, c3, c4, h1, hq, h2, h3⟩ := exp_term_inverts hN h
    have ht := divide_encloses hB h3 (multiply_encloses hB h1 hinv.1 hinv.2)
      (point_encloses hB h2 hq)
    rw [exp_term_succ] at ht
    exact ⟨hsame, ht⟩
  · intro s i t q c c1 ht h
    exact tail_encloses (by norm_num [tailMultiplier]) ht fun valid => exp_tail_inverts hN valid h
  · intro s i sum t b c c1 hsum ht h
    rw [Finset.sum_range_succ]
    exact add_encloses hB (exp_accumulate_inverts h) hsum ht
  · intro s s1 i t u c c1 hinv ht h
    have h' : (ok (.Ok (), { s with term := t }, c) :
      Run Unit error.Halt (Prod ExpSeries Context)) = ok (.Ok u, s1, c1) := h
    cases Result.ok_injective h'
    exact ⟨ht, hinv.2⟩
  · change Encloses codeOps read power (expSeriesTerm x 0)
    rwa [exp_term_zero]
  · rwa [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, exp_term_zero]

/-- The same for the logarithm series, where the sum and the terms are halved. -/
public theorem log_series_sum_encloses {after : LogSeries}
    (h : numerical.summer.sum_series contextHooks logHooks { square := square, term := power }
      initial bits maximum c = ok (.Ok p, after, c1))
    (hpower : Encloses codeOps read power x) (hsquare : Encloses codeOps read square (x ^ 2))
    (hinitial : Encloses codeOps read initial 0) :
    Stopped read .logSeries maximum (fun n => (Finset.range n).sum (logSeriesTerm x) / 2)
      (fun n => logSeriesTerm x n / 2) p := by
  refine sum_series_inverts (hooks := logHooks)
    (Inv := fun n s => Encloses codeOps read s.term (x ^ (2 * n + 1)) ∧
      Encloses codeOps read s.square (x ^ 2)) (s := { square := square, term := power })
    ?_ ?_ ?_ ?_ ⟨?_, hsquare⟩ ?_ h
  · intro s s1 i t c c1 hinv h
    obtain ⟨hsame, d, q, c2, hq, h1, h2⟩ := log_term_inverts hN h
    have ht := divide_encloses hB h2 hinv.1 (point_encloses hB h1 hq)
    rw [log_term_half] at ht
    exact ⟨hsame, ht⟩
  · intro s i t q c c1 ht h
    exact tail_encloses (by norm_num [tailMultiplier]) ht fun valid => log_tail_inverts hN valid h
  · intro s i sum t b c c1 hsum ht h
    rw [← log_sum_succ]
    exact add_encloses hB (log_accumulate_inverts h) hsum ht
  · intro s s1 i t u c c1 hinv _ h
    obtain ⟨hsame, h1⟩ := log_advance_inverts h
    have hterm := multiply_encloses hB h1 hinv.1 hinv.2
    rw [odd_power_succ] at hterm
    exact ⟨hterm, by rw [hsame]; exact hinv.2⟩
  · change Encloses codeOps read power (x ^ (2 * 0 + 1))
    rwa [mul_zero, zero_add, pow_one]
  · rwa [Finset.sum_range_zero, zero_div]

/-- The same for the arctangent series, whose terms alternate in sign. -/
public theorem atan_series_sum_encloses {after : AtanSeries}
    (h : numerical.summer.sum_series contextHooks atanHooks { square := square, term := power }
      initial bits maximum c = ok (.Ok p, after, c1))
    (hpower : Encloses codeOps read power x) (hsquare : Encloses codeOps read square (x ^ 2))
    (hinitial : Encloses codeOps read initial 0) :
    Stopped read .atanSeries maximum
      (fun n => (Finset.range n).sum fun k => (-1 : ℝ) ^ k * atanSeriesTerm x k)
      (atanSeriesTerm x) p := by
  refine sum_series_inverts (hooks := atanHooks)
    (Inv := fun n s => Encloses codeOps read s.term (x ^ (2 * n + 1)) ∧
      Encloses codeOps read s.square (x ^ 2)) (s := { square := square, term := power })
    ?_ ?_ ?_ ?_ ⟨?_, hsquare⟩ ?_ h
  · intro s s1 i t c c1 hinv h
    obtain ⟨hsame, d, q, c2, hq, h1, h2⟩ := atan_term_inverts hN h
    have ht := divide_encloses hB h2 hinv.1 (point_encloses hB h1 hq)
    rw [atan_term] at ht
    exact ⟨hsame, ht⟩
  · intro s i t q c c1 ht h
    exact tail_encloses (by norm_num [tailMultiplier]) ht fun valid => atan_tail_inverts hN valid h
  · intro s i sum t b c c1 hsum ht h
    rcases ite_ok (atan_accumulate_inverts h) with ⟨hodd, h⟩ | ⟨heven, h⟩
    · rw [← (atan_sum_succ x i.val).1 hodd]
      exact subtract_encloses hB h hsum ht
    · rw [← (atan_sum_succ x i.val).2 heven]
      exact add_encloses hB h hsum ht
  · intro s s1 i t u c c1 hinv _ h
    obtain ⟨hsame, h1⟩ := atan_advance_inverts h
    have hterm := multiply_encloses hB h1 hinv.1 hinv.2
    rw [odd_power_succ] at hterm
    exact ⟨hterm, by rw [hsame]; exact hinv.2⟩
  · change Encloses codeOps read power (x ^ (2 * 0 + 1))
    rwa [mul_zero, zero_add, pow_one]
  · rwa [Finset.sum_range_zero]

end Series

/-! ## The kernels of a point -/

section Points

include hN hB

variable {q : Rational} {b : RealBall} {bits : U32} {maximum : Usize} {c c1 : Context}

/-- `exp_point` encloses the exponential. -/
public theorem exp_point_encloses (hq : ValidRational codeOps read q)
    (h : numerical.elementary.exp_point q bits maximum c = ok (.Ok b, c1)) :
    Encloses codeOps read b (Real.exp (value codeOps read q)) := by
  unfold numerical.elementary.exp_point at h
  replace h := known_ok (isZero_eq hN hq) h
  rcases ite_ok h with ⟨hzero, h⟩ | ⟨-, h⟩
  · -- The exponential of 0 is 1.
    obtain ⟨one, c2, h1, h⟩ := try_ok h (by noerr)
    rw [← value_ok h, of_decide_eq_true hzero, Rat.cast_zero, Real.exp_zero]
    exact int_encloses hN hB h1 (by simp)
  · obtain ⟨a, ha, h⟩ := ok_of_bind h
    replace ha := returns_ok (hN.absUnchecked q) ha hq
    obtain ⟨limits, -, h⟩ := ok_of_bind h
    obtain ⟨n, hn, h⟩ := ok_of_bind h
    replace hn := returns_ok (hN.natural limits.max_integer_bits) hn
    have hbits : limits.max_integer_bits.val < 2 ^ 64 := by scalar_tac
    obtain ⟨limit, hlimit, hl⟩ := whole_reads hN n _ (by omega) hn
    replace h := known_ok hlimit h
    obtain ⟨big, c2, hbig, h⟩ := try_ok h (by noerr)
    replace hbig := above_tells hN hbig ha.1 hl.1
    rcases ite_ok h with ⟨-, h⟩ | ⟨hsmall, h⟩
    · -- Above the limit the code returns only errors.
      simp only [Rational.impl.numerator, Rational.impl.denominator, bind_ok] at h
      obtain ⟨⟨quotient, rest⟩, -, h⟩ := check_ok h (by noerr)
      simp only [uncurry_apply_pair] at h
      obtain ⟨_, -, h⟩ := ok_of_bind h
      obtain ⟨_, -, h⟩ := ok_of_bind h
      obtain ⟨_, -, h⟩ := ok_of_bind h
      obtain ⟨_, -, h⟩ := check_ok h (by noerr)
      obtain ⟨_, -, h⟩ := ok_of_bind h
      obtain ⟨_, -, h⟩ := ok_of_bind h
      simp at h
    · -- Within it, the argument is halved, summed, squared and, if negative, inverted.
      have bound : |value codeOps read q| < 2 ^ 64 := by
        have h1 := not_lt.mp fun h1 => hsmall (hbig.mpr h1)
        rw [ha.2, hl.2] at h1
        exact h1.trans_lt (by exact_mod_cast hbits)
      obtain ⟨⟨x, squares⟩, c3, h1, h⟩ := try_ok h (by noerr)
      obtain ⟨hx, hhalf⟩ := ran_ok (halve_returns hN q c2 hq bound) h1
      change Reads codeOps read x (|value codeOps read q| / 2 ^ squares.val) at hx
      change value codeOps read x ≤ 1 / 2 at hhalf
      rw [hx.2] at hhalf
      simp only [uncurry_apply_pair] at h
      obtain ⟨factor, c4, h2, h⟩ := try_ok h (by noerr)
      obtain ⟨one, c5, h3, h⟩ := try_ok h (by noerr)
      have hone : Encloses codeOps read one 1 := int_encloses hN hB h3 (by simp)
      obtain ⟨initial, h4, h⟩ := ok_of_bind h
      obtain ⟨p, after, c6, h5, h⟩ := series_ok h (by noerr)
      obtain ⟨n, -, hsum, htail, hnext⟩ := exp_series_encloses hN hB h5
        (point_encloses hB h2 hx) hone (clone_encloses hN h4 hone)
      obtain ⟨e, c7, h6, h⟩ := try_ok h (by noerr)
      have he := enclose_encloses hN hB .nonnegative h6 hsum htail
        (exp_remainder (by positivity) hhalf hnext)
      obtain ⟨power, c8, h7, h⟩ := try_ok h (by noerr)
      have hpower := square_repeatedly_encloses hB h7 he
      rw [exp_of_halved] at hpower
      replace h := known_ok (isNegative_eq hN hq) h
      rcases ite_ok h with ⟨hneg, h⟩ | ⟨hneg, h⟩
      · obtain ⟨r, c9, h8, h⟩ := try_ok h (by noerr)
        rw [← value_ok h, ← exp_of_negative (of_decide_eq_true hneg)]
        exact reciprocal_positive_encloses hB h8 hpower
      · rw [abs_of_nonneg (not_lt.mp (mt decide_eq_true hneg))] at hpower
        rwa [← value_ok h]

/-- `log_series` at `q` in `[0, 1/3]` encloses `log ((1 + q) / (1 - q))`. -/
public theorem log_series_encloses (hq : ValidRational codeOps read q)
    (h0 : 0 ≤ value codeOps read q) (hthird : value codeOps read q ≤ 1 / 3)
    (h : numerical.elementary.log_series q bits maximum c = ok (.Ok b, c1)) :
    Encloses codeOps read b
      (Real.log (1 + value codeOps read q) - Real.log (1 - value codeOps read q)) := by
  unfold numerical.elementary.log_series at h
  replace h := known_ok (isZero_eq hN hq) h
  rcases ite_ok h with ⟨hzero, h⟩ | ⟨-, h⟩
  · obtain ⟨zero, c2, h1, h⟩ := try_ok h (by noerr)
    rw [← value_ok h, of_decide_eq_true hzero]
    exact int_encloses hN hB h1 (by simp)
  · obtain ⟨power, c2, h1, h⟩ := try_ok h (by noerr)
    have hpower := point_encloses hB h1 ⟨hq, rfl⟩
    obtain ⟨square, c3, h2, h⟩ := try_ok h (by noerr)
    obtain ⟨zero, c4, h3, h⟩ := try_ok h (by noerr)
    obtain ⟨p, after, c5, h4, h⟩ := series_ok h (by noerr)
    obtain ⟨n, -, hsum, htail, hnext⟩ := log_series_sum_encloses hN hB h4 hpower
      (square_encloses hB h2 hpower) (int_encloses hN hB h3 (by simp))
    obtain ⟨two, c6, h5, h⟩ := try_ok h (by noerr)
    have htwo : Encloses codeOps read two 2 := int_encloses hN hB h5 (by simp)
    obtain ⟨sum, c7, h6, h⟩ := try_ok h (by noerr)
    obtain ⟨e, c8, h7, h⟩ := try_ok h (by noerr)
    rw [← value_ok h]
    exact enclose_encloses hN hB .nonnegative h7 (multiply_encloses hB h6 hsum htwo) htail
      (log_remainder h0 hthird hnext)

/-- `log_point` returns a result only for a positive argument, and encloses its
logarithm. -/
public theorem log_point_encloses (hW : WidthBounded codeOps)
    (hq : ValidRational codeOps read q)
    (h : numerical.elementary.log_point q bits maximum c = ok (.Ok b, c1)) :
    0 < value codeOps read q ∧ Encloses codeOps read b (Real.log (value codeOps read q)) := by
  unfold numerical.elementary.log_point at h
  replace h := known_ok (isPositive_eq hN hq) h
  rcases ite_ok h with ⟨hpos, h⟩ | ⟨-, h⟩
  · replace hpos := of_decide_eq_true hpos
    refine ⟨hpos, ?_⟩
    obtain ⟨e, c2, h1, h⟩ := try_ok h (by noerr)
    have he := floor_log2_inverts hN hW hq hpos h1
    obtain ⟨t, c3, h2, h⟩ := try_ok h (by noerr)
    have ht := power_two_inverts hN h2
    obtain ⟨m, c4, h3, h⟩ := try_ok h (by noerr)
    have hm := (yields_ok (hN.divide q t c3) h3 hq ht.1).2
    obtain ⟨one, h4, h⟩ := ok_of_bind h
    have hone := returns_ok (hN.integer 1#i64) h4
    obtain ⟨num, c5, h5, h⟩ := try_ok h (by noerr)
    have hnum := yields_ok (hN.subtract m one c4) h5 hm.1 hone.1
    obtain ⟨den, c6, h6, h⟩ := try_ok h (by noerr)
    have hden := yields_ok (hN.add m one c5) h6 hm.1 hone.1
    obtain ⟨z, c7, h7, h⟩ := try_ok h (by noerr)
    have hz := (yields_ok (hN.divide num den c6) h7 hnum.1 hden.1).2
    have reduced := log_reduced he.1 he.2 (z := value codeOps read z) (by
      rw [hz.2, hnum.2, hden.2, hm.2, ht.2 (.inl hW), hone.2]
      simp)
    obtain ⟨main, c8, h8, h⟩ := try_ok h (by noerr)
    have hmain := log_series_encloses hN hB hz.1 reduced.1.1 reduced.1.2 h8
    rcases ite_ok h with ⟨hexp, h⟩ | ⟨-, h⟩
    · -- The exponent is 0, so the argument was not reduced.
      have hexp' : (e.val : ℝ) = 0 := by
        rw [hexp]
        simp
      have hlog := reduced.2
      rw [hexp', mul_zero, add_zero] at hlog
      rw [hlog] at hmain
      rwa [← value_ok h]
    · obtain ⟨third, c9, h9, h⟩ := try_ok h (by noerr)
      have hthird : Reads codeOps read third (1 / 3) := by
        simpa using (yields_ok (hN.fraction 1#i64 3#i64 c8) h9).2
      obtain ⟨two, c10, h10, h⟩ := try_ok h (by noerr)
      have htwo := log_series_encloses hN hB hthird.1 (by rw [hthird.2]; norm_num)
        hthird.2.le h10
      rw [hthird.2] at htwo
      obtain ⟨factor, c11, h11, h⟩ := try_ok h (by noerr)
      have hfactor := int_encloses hN hB h11 rfl
      obtain ⟨scaled, c12, h12, h⟩ := try_ok h (by noerr)
      obtain ⟨r, c13, h13, h⟩ := try_ok h (by noerr)
      rw [← value_ok h, ← reduced.2]
      exact add_encloses hB h13 hmain (multiply_encloses hB h12 htwo hfactor)
  · obtain ⟨_, -, h⟩ := ok_of_bind h
    obtain ⟨_, -, h⟩ := ok_of_bind h
    simp at h

/-- `atan_series` at `q` in `[-1/2, 1/2]` encloses the arctangent. -/
public theorem atan_series_encloses (hq : ValidRational codeOps read q)
    (hhalf : |value codeOps read q| ≤ 1 / 2)
    (h : numerical.elementary.atan_series q bits maximum c = ok (.Ok b, c1)) :
    Encloses codeOps read b (Real.arctan (value codeOps read q)) := by
  unfold numerical.elementary.atan_series at h
  replace h := known_ok (isZero_eq hN hq) h
  rcases ite_ok h with ⟨hzero, h⟩ | ⟨-, h⟩
  · obtain ⟨zero, c2, h1, h⟩ := try_ok h (by noerr)
    rw [← value_ok h, of_decide_eq_true hzero]
    exact int_encloses hN hB h1 (by simp)
  · obtain ⟨a, ha, h⟩ := ok_of_bind h
    replace ha := returns_ok (hN.absUnchecked q) ha hq
    obtain ⟨power, c2, h1, h⟩ := try_ok h (by noerr)
    have hpower := point_encloses hB h1 ha
    obtain ⟨square, c3, h2, h⟩ := try_ok h (by noerr)
    obtain ⟨zero, c4, h3, h⟩ := try_ok h (by noerr)
    obtain ⟨p, after, c5, h4, h⟩ := series_ok h (by noerr)
    obtain ⟨n, -, hsum, htail, hnext⟩ := atan_series_sum_encloses hN hB h4 hpower
      (square_encloses hB h2 hpower) (int_encloses hN hB h3 (by simp))
    obtain ⟨e, c6, h5, h⟩ := try_ok h (by noerr)
    have he := enclose_encloses hN hB .symmetric h5 hsum htail
      (atan_remainder (abs_nonneg _) hhalf hnext)
    replace h := known_ok (isNegative_eq hN hq) h
    rcases ite_ok h with ⟨hneg, h⟩ | ⟨hneg, h⟩
    · obtain ⟨r, c7, h6, h⟩ := try_ok h (by noerr)
      rw [← value_ok h, ← atan_of_negative (of_decide_eq_true hneg)]
      exact negate_encloses hB h6 he
    · rw [abs_of_nonneg (not_lt.mp (mt decide_eq_true hneg))] at he
      rwa [← value_ok h]

/-- `pi_run` encloses the number of Machin's formula. -/
public theorem pi_run_encloses
    (h : numerical.elementary.RealBall.pi_run bits maximum c = ok (.Ok b, c1)) :
    Encloses codeOps read b machinPi := by
  unfold numerical.elementary.RealBall.pi_run at h
  obtain ⟨_, c2, -, h⟩ := try_ok h (by noerr)
  obtain ⟨fifth, c3, h1, h⟩ := try_ok h (by noerr)
  have hfifth : Reads codeOps read fifth (1 / 5) := by
    simpa using (yields_ok (hN.fraction 1#i64 5#i64 c2) h1).2
  obtain ⟨small, c4, h2, h⟩ := try_ok h (by noerr)
  have hsmall : Reads codeOps read small (1 / 239) := by
    simpa using (yields_ok (hN.fraction 1#i64 239#i64 c3) h2).2
  obtain ⟨first, c5, h3, h⟩ := try_ok h (by noerr)
  have hfirst := atan_series_encloses hN hB hfifth.1
    (by rw [hfifth.2, abs_of_pos (by norm_num)]; norm_num) h3
  obtain ⟨second, c6, h4, h⟩ := try_ok h (by noerr)
  have hsecond := atan_series_encloses hN hB hsmall.1
    (by rw [hsmall.2, abs_of_pos (by norm_num)]; norm_num) h4
  obtain ⟨sixteen, c7, h5, h⟩ := try_ok h (by noerr)
  have hsixteen : Encloses codeOps read sixteen 16 := int_encloses hN hB h5 (by simp)
  obtain ⟨left, c8, h6, h⟩ := try_ok h (by noerr)
  obtain ⟨four, c9, h7, h⟩ := try_ok h (by noerr)
  have hfour : Encloses codeOps read four 4 := int_encloses hN hB h7 (by simp)
  obtain ⟨right, c10, h8, h⟩ := try_ok h (by noerr)
  obtain ⟨r, c11, h9, h⟩ := try_ok h (by noerr)
  rw [hfifth.2] at hfirst
  rw [hsmall.2] at hsecond
  rw [← value_ok h, ← machin_sum]
  exact subtract_encloses hB h9 (multiply_encloses hB h6 hfirst hsixteen)
    (multiply_encloses hB h8 hsecond hfour)

/-- `atan_unit` at `q` in `[0, 1]` encloses the arctangent, above 1/2 as a quarter of pi
plus that of `(q - 1) / (q + 1)`. -/
public theorem atan_unit_encloses {half one : Rational} (hq : ValidRational codeOps read q)
    (hhalf : Reads codeOps read half (1 / 2)) (hone : Reads codeOps read one 1)
    (h0 : 0 ≤ value codeOps read q) (h1 : value codeOps read q ≤ 1)
    (h : numerical.elementary.atan_unit q half one bits maximum c = ok (.Ok b, c1)) :
    Encloses codeOps read b (Real.arctan (value codeOps read q)) := by
  unfold numerical.elementary.atan_unit at h
  obtain ⟨big, c2, hbig, h⟩ := try_ok h (by noerr)
  replace hbig := above_tells hN hbig hq hhalf.1
  rw [hhalf.2] at hbig
  rcases ite_ok h with ⟨hlarge, h⟩ | ⟨hsmall, h⟩
  · have reduced := atan_unit_reduced (hbig.mp hlarge) h1
    obtain ⟨pi, c3, h2, h⟩ := try_ok h (by noerr)
    obtain ⟨four, c4, h3, h⟩ := try_ok h (by noerr)
    have hfour : Encloses codeOps read four 4 := int_encloses hN hB h3 (by simp)
    obtain ⟨quarter, c5, h4, h⟩ := try_ok h (by noerr)
    have hquarter := divide_positive_encloses hB h4 (pi_run_encloses hN hB h2) hfour
    obtain ⟨num, c6, h5, h⟩ := try_ok h (by noerr)
    have hnum := yields_ok (hN.subtract q one c5) h5 hq hone.1
    obtain ⟨den, c7, h6, h⟩ := try_ok h (by noerr)
    have hden := yields_ok (hN.add q one c6) h6 hq hone.1
    obtain ⟨z, c8, h7, h⟩ := try_ok h (by noerr)
    have hz := (yields_ok (hN.divide num den c7) h7 hnum.1 hden.1).2
    rw [hnum.2, hden.2, hone.2] at hz
    obtain ⟨part, c9, h8, h⟩ := try_ok h (by noerr)
    have hpart := atan_series_encloses hN hB hz.1 (by rw [hz.2]; exact reduced.1) h8
    rw [hz.2] at hpart
    obtain ⟨r, c10, h9, h⟩ := try_ok h (by noerr)
    rw [← value_ok h, ← reduced.2]
    exact add_encloses hB h9 hquarter hpart
  · refine atan_series_encloses hN hB hq ?_ h
    rw [abs_of_nonneg h0]
    exact not_lt.mp fun h2 => hsmall (hbig.mpr h2)

/-- `atan_positive` at `q` not below 0 encloses the arctangent, above 1 as half of pi less
that of the inverse. -/
public theorem atan_positive_encloses (hq : ValidRational codeOps read q)
    (h0 : 0 ≤ value codeOps read q)
    (h : numerical.elementary.atan_positive q bits maximum c = ok (.Ok b, c1)) :
    Encloses codeOps read b (Real.arctan (value codeOps read q)) := by
  unfold numerical.elementary.atan_positive at h
  obtain ⟨half, h1, h⟩ := ok_of_bind h
  have hhalf := returns_ok hN.half h1
  obtain ⟨one, h2, h⟩ := ok_of_bind h
  have hone : Reads codeOps read one 1 := by simpa using returns_ok (hN.integer 1#i64) h2
  obtain ⟨big, c2, hbig, h⟩ := try_ok h (by noerr)
  replace hbig := above_tells hN hbig hq hone.1
  rw [hone.2] at hbig
  rcases ite_ok h with ⟨hlarge, h⟩ | ⟨hsmall, h⟩
  · have reduced := atan_inverse_reduced (hbig.mp hlarge)
    obtain ⟨pi, c3, h3, h⟩ := try_ok h (by noerr)
    obtain ⟨two, c4, h4, h⟩ := try_ok h (by noerr)
    have htwo : Encloses codeOps read two 2 := int_encloses hN hB h4 (by simp)
    obtain ⟨right, c5, h5, h⟩ := try_ok h (by noerr)
    have hright := divide_positive_encloses hB h5 (pi_run_encloses hN hB h3) htwo
    obtain ⟨z, c6, h6, h⟩ := try_ok h (by noerr)
    have hz := (yields_ok (hN.divide one q c5) h6 hone.1 hq).2
    rw [hone.2] at hz
    obtain ⟨part, c7, h7, h⟩ := try_ok h (by noerr)
    have hpart := atan_unit_encloses hN hB hz.1 hhalf hone (by rw [hz.2]; exact reduced.1.1)
      (by rw [hz.2]; exact reduced.1.2) h7
    rw [hz.2] at hpart
    obtain ⟨r, c8, h8, h⟩ := try_ok h (by noerr)
    rw [← value_ok h, ← reduced.2]
    exact subtract_encloses hB h8 hright hpart
  · exact atan_unit_encloses hN hB hq hhalf hone h0
      (not_lt.mp fun h3 => hsmall (hbig.mpr h3)) h

/-- `atan_point` encloses the arctangent. -/
public theorem atan_point_encloses (hq : ValidRational codeOps read q)
    (h : numerical.elementary.atan_point q bits maximum c = ok (.Ok b, c1)) :
    Encloses codeOps read b (Real.arctan (value codeOps read q)) := by
  unfold numerical.elementary.atan_point at h
  replace h := known_ok (isNegative_eq hN hq) h
  rcases ite_ok h with ⟨hneg, h⟩ | ⟨hneg, h⟩
  · obtain ⟨a, ha, h⟩ := ok_of_bind h
    replace ha := returns_ok (hN.absUnchecked q) ha hq
    obtain ⟨positive, c2, h1, h⟩ := try_ok h (by noerr)
    have hpositive := atan_positive_encloses hN hB ha.1 (by rw [ha.2]; exact abs_nonneg _) h1
    rw [ha.2] at hpositive
    obtain ⟨r, c3, h2, h⟩ := try_ok h (by noerr)
    rw [← value_ok h, ← atan_of_negative (of_decide_eq_true hneg)]
    exact negate_encloses hB h2 hpositive
  · exact atan_positive_encloses hN hB hq (not_lt.mp (mt decide_eq_true hneg)) h

end Points

/-! ## The runs -/

section Runs

include hN hB

variable {self : RealBall} {bits : U32} {maximum : Usize} {c c1 : Context}

/-- `exp_run` gives a result for the exponential. -/
public theorem exp_run_encloses {b : RealBall} (valid : ValidBall codeOps read self)
    (h : numerical.elementary.RealBall.exp_run self bits maximum c = ok (.Ok b, c1)) :
    ∃ hb, KernelResult Real.exp (ballOf codeOps read self valid) (ballOf codeOps read b hb) := by
  unfold numerical.elementary.RealBall.exp_run at h
  simp only [RealBall.impl.lower, RealBall.impl.upper, bind_ok] at h
  obtain ⟨_, -, h⟩ := check_ok h (by noerr)
  obtain ⟨_, c2, -, h⟩ := try_ok h (by noerr)
  obtain ⟨_, c3, -, h⟩ := try_ok h (by noerr)
  obtain ⟨lo, c4, h1, h⟩ := try_ok h (by noerr)
  obtain ⟨hi, c5, h2, h⟩ := try_ok h (by noerr)
  obtain ⟨r, c6, h3, h⟩ := try_ok h (by noerr)
  rw [← value_ok h]
  exact bounds_join hB h3 valid (exp_point_encloses hN hB valid.lower h1)
    (exp_point_encloses hN hB valid.upper h2)

/-- `atan_run` gives a result for the arctangent. -/
public theorem atan_run_encloses {b : RealBall} (valid : ValidBall codeOps read self)
    (h : numerical.elementary.RealBall.atan_run self bits maximum c = ok (.Ok b, c1)) :
    ∃ hb, KernelResult Real.arctan (ballOf codeOps read self valid)
      (ballOf codeOps read b hb) := by
  unfold numerical.elementary.RealBall.atan_run at h
  simp only [RealBall.impl.lower, RealBall.impl.upper, bind_ok] at h
  obtain ⟨_, -, h⟩ := check_ok h (by noerr)
  obtain ⟨_, c2, -, h⟩ := try_ok h (by noerr)
  obtain ⟨_, c3, -, h⟩ := try_ok h (by noerr)
  obtain ⟨lo, c4, h1, h⟩ := try_ok h (by noerr)
  obtain ⟨hi, c5, h2, h⟩ := try_ok h (by noerr)
  obtain ⟨r, c6, h3, h⟩ := try_ok h (by noerr)
  rw [← value_ok h]
  exact bounds_join hB h3 valid (atan_point_encloses hN hB valid.lower h1)
    (atan_point_encloses hN hB valid.upper h2)

/-- `log_run` returns a value only for an enclosure of positive numbers, and gives a result
for the logarithm. -/
public theorem log_run_encloses (hW : WidthBounded codeOps) {b : RealBall}
    (valid : ValidBall codeOps read self)
    (h : numerical.elementary.RealBall.log_run self bits maximum c = ok (.Ok (.Value b), c1)) :
    logPlacement (ballOf codeOps read self valid) = .inside ∧
      ∃ hb, KernelResult Real.log (ballOf codeOps read self valid)
        (ballOf codeOps read b hb) := by
  unfold numerical.elementary.RealBall.log_run at h
  simp only [RealBall.impl.lower, RealBall.impl.upper, bind_ok] at h
  obtain ⟨_, -, h⟩ := check_ok h (by noerr)
  obtain ⟨_, -, h⟩ := ok_of_bind h
  rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
  · obtain ⟨_, c2, -, h⟩ := try_ok h (by noerr)
    obtain ⟨_, c3, -, h⟩ := try_ok h (by noerr)
    obtain ⟨_, -, h⟩ := ok_of_bind h
    rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨lo, c4, h1, h⟩ := try_ok h (by noerr)
      obtain ⟨hi, c5, h2, h⟩ := try_ok h (by noerr)
      obtain ⟨r, c6, h3, h⟩ := try_ok h (by noerr)
      obtain ⟨hpos, hlo⟩ := log_point_encloses hN hB hW valid.lower h1
      cases value_ok h
      refine ⟨?_, bounds_join hB h3 valid hlo (log_point_encloses hN hB hW valid.upper h2).2⟩
      have inside : 0 < (ballOf codeOps read self valid).lo := hpos
      unfold logPlacement Kalyx.Spec.Enclosures.placement
      exact ite_eq_left inside
    · -- The interval holds zero or less: the result is a state.
      cases value_ok h
  · obtain ⟨_, -, h⟩ := ok_of_bind h
    obtain ⟨_, -, h⟩ := ok_of_bind h
    simp at h

end Runs

/-! ## The registered statement -/

/-- Proves `KernelInclusion`. -/
public theorem kernelInclusion : KernelInclusion := by
  intro read hN hB hW bits maximum c c1
  refine ⟨fun q b hq => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, fun b h => ?_,
    fun self b valid => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩,
    fun power factor initial x => ⟨fun hx hpower hinitial => ?_,
      fun hx hsquare hinitial => ⟨?_, ?_⟩⟩⟩
  · exact exp_point_encloses hN hB hq h
  · exact log_point_encloses hN hB hW hq h
  · exact atan_point_encloses hN hB hq h
  · exact pi_run_encloses hN hB h
  · exact exp_run_encloses hN hB valid h
  · exact log_run_encloses hN hB hW valid h
  · exact atan_run_encloses hN hB valid h
  · intro p after c1 h
    obtain ⟨n, hn, hsum, -, htail⟩ := exp_series_encloses hN hB h hx hpower hinitial
    exact ⟨n, hn, hsum, htail⟩
  · intro p after c1 h
    obtain ⟨n, hn, hsum, -, htail⟩ := log_series_sum_encloses hN hB h hx hsquare hinitial
    exact ⟨n, hn, hsum, htail⟩
  · intro p after c1 h
    obtain ⟨n, hn, hsum, -, htail⟩ := atan_series_sum_encloses hN hB h hx hsquare hinitial
    exact ⟨n, hn, hsum, htail⟩

end Kalyx.Proofs.SeriesKernels.Inclusion
