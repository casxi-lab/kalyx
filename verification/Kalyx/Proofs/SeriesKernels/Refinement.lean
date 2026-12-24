module

public import Kalyx.Statements.SeriesKernels.Refinement
public import Kalyx.Proofs.SeriesKernels.Reductions
import Kalyx.Proofs.SeriesKernels.RealBounds
import Kalyx.Proofs.SeriesKernels.Scalars
import Mathlib.Util.CountHeartbeats

/-!
# The elementary kernels: refinement proofs

The theorems of the five registered statements of
`Kalyx.Statements.SeriesKernels.Refinement`, whose types are exactly those
statements.

A kernel is a sequence of calls, each followed by a `?`. One lemma for each kind of
call (`after_try` and those after it) matches the call and its `?` with one link of
the chain, so a proof names the calls of the function in their order. The registered
theorems unfold the kernels of a point and the runs themselves, and the steps are
theirs: a change of a call, an argument or a branch of these fails there. The two
series and `floor_log2` are unfolded in `log_series_runs`, `atan_series_runs` and
`floor_log2_runs`. Where a call and its link differ, Lean does not name the difference:
it reports that it could not synthesize the default value of `herr`. The call of that
step is then to be compared with the link of the chain in the statement.

- Of the power of two, the stop rule and the hooks of the three series, the kernels
  need only that they return, the value of the power, and that the hooks keep the
  enclosures valid (`Sound`). This is proved here and not taken from
  `Kalyx.Proofs.SeriesKernels.Hooks`, on which this module does not depend, so a
  change of the conversion of an error into a halt fails in `logKernelsRefine` too.
- `sum_series` returns for a series with such hooks, by induction on the steps left.
- `logKernelsRefine` stands before the other registered theorems, behind the two series
  and `floor_log2` alone. A change of the conversion of an error into a halt breaks
  nearly every call with a `?`, and Lean stops reading a file at 100 errors, so it has
  to reach this theorem before that.
- `floor_log2_runs` and `log_point_runs` need of the width only that its checks bound it
  (`WidthBounded`) or that the two parts of the argument are short (`Narrow`). The
  registered theorems have the first, and the vectors the second.
- The theorems whose names end in `_returns` say that a function returns normally, and
  some of them what a result is.
-/

namespace Kalyx.Proofs.SeriesKernels.Refinement

open Aeneas Aeneas.Std Result
open KalyxGen.SeriesKernels
open number context numerical.interval numerical.elementary
open Kalyx.Statements.SeriesKernels
open Kalyx.Proofs.SeriesKernels.RealBounds (fraction_bounds)
open Kalyx.Proofs.SeriesKernels.Scalars
open Kalyx.Proofs.SeriesKernels.Reductions
open Kalyx.Spec.Enclosures (seriesRemainder atanUnitArg logAtanhArg logPlacement)

variable {read : Integer → Int}

/-- Closes the branch of an error that `?` passes on, unchanged or as a halt. -/
local macro "wrapsimp" : tactic => `(tactic| simp [Done, Gives,
  core.result.Result.Insts.CoreOpsTry.branch,
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
  core.convert.FromSame, core.convert.IntoFrom.into,
  error.Halt.Insts.CoreConvertFromError.from, Returns])

/-- Takes the branch of a `?` whose argument is known. -/
local macro "br" : tactic => `(tactic| simp only [
  core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry_apply_pair])

/-- Follows the chain `h` to each of its ends, where the code returned. -/
local macro "follow " h:ident : tactic => `(tactic| repeat' first
  | exact gives_ret $h
  | exact faulted_ret $h
  | refine divided_ret $h fun _ _ $h => ?_
  | refine inverted_ret $h fun _ _ $h => ?_
  | refine after_ret $h fun _ _ $h => ?_
  | refine point_ret $h fun _ _ $h => ?_
  | refine summed_ret $h fun _ _ $h => ?_
  | refine checked_ret $h fun $h => ?_
  | split_ifs at $h:ident
  | obtain ⟨_, $h⟩ := $h)

/-! ## One call and its `?` -/

/-- A call with a context and its `?`: the code passes on the error of the call as
`wrap` makes it, and goes on with `next` at its value. -/
private theorem after_try {A B E F : Type} {call : Run A E Context} {wrap : E → F}
    {next : A → Context → Chain B F} {P : A → Prop}
    {f : core.ops.control_flow.ControlFlow (core.result.Result Never E) A → Context →
      Run B F Context}
    (hcall : Returns call fun r => ∀ a, r.1 = .Ok a → P a)
    (hok : ∀ a c1, P a → next a c1 (f (.Continue a) c1))
    (herr : ∀ e c1, f (.Break (.Err e)) c1 = ok (.Err (wrap e), c1) := by intros; wrapsimp) :
    After call wrap next (Std.bind call (uncurry fun r c1 =>
      Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) fun cf => f cf c1)) := by
  obtain ⟨⟨r, c1⟩, rfl, hP⟩ := hcall
  refine ⟨(r, c1), rfl, ?_⟩
  cases r with
  | Err e =>
    br
    exact herr e c1
  | Ok a =>
    br
    exact hok a c1 (hP a rfl)

/-- The form of a return that `after_try` takes. -/
private theorem yields_of {A E : Type} {call : Run A E Context} {P : A → Prop}
    (h : ∃ r c1, call = ok (r, c1) ∧ ∀ a, r = .Ok a → P a) :
    Returns call fun r => ∀ a, r.1 = .Ok a → P a := by
  obtain ⟨r, c1, h, hP⟩ := h
  exact ⟨(r, c1), h, hP⟩

/-- `after_try` for a call of which only the return is known. -/
private theorem after_call {A B E F : Type} {call : Run A E Context} {wrap : E → F}
    {next : A → Context → Chain B F}
    {f : core.ops.control_flow.ControlFlow (core.result.Result Never E) A → Context →
      Run B F Context}
    (hcall : Ret call) (hok : ∀ a c1, next a c1 (f (.Continue a) c1))
    (herr : ∀ e c1, f (.Break (.Err e)) c1 = ok (.Err (wrap e), c1) := by intros; wrapsimp) :
    After call wrap next (Std.bind call (uncurry fun r c1 =>
      Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) fun cf => f cf c1)) := by
  obtain ⟨r, c1, h⟩ := hcall
  exact after_try (P := fun _ => True) ⟨(r, c1), h, fun _ _ => trivial⟩
    (fun a c1 _ => hok a c1) herr

/-- A call at the end of the code, which returns what the call returns. -/
private theorem tail_call {A E : Type} {call : Run A E Context} (h : Ret call) :
    After call id Gives call := by
  obtain ⟨r, c1, rfl⟩ := h
  exact ⟨(r, c1), rfl, by cases r <;> rfl⟩

/-- `after_try` for a check, which returns no context. -/
private theorem checked_try {B E F : Type} {check : Result (core.result.Result Unit E)}
    {wrap : E → F} {c : Context} {next : Chain B F}
    {f : core.ops.control_flow.ControlFlow (core.result.Result Never E) Unit → Run B F Context}
    (hcheck : Returns check fun _ => True)
    (hok : check = ok (.Ok ()) → next (f (.Continue ())))
    (herr : ∀ e, f (.Break (.Err e)) = ok (.Err (wrap e), c) := by intros; wrapsimp) :
    Checked check wrap c next (Std.bind check fun r =>
      Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) fun cf => f cf) := by
  obtain ⟨r, h, -⟩ := hcheck
  refine ⟨r, h, ?_⟩
  rw [h]
  cases r with
  | Err e =>
    br
    exact herr e
  | Ok u =>
    br
    exact hok h

/-- `after_try` for a summation, which also returns the series. -/
private theorem summed_try {B D S : Type}
    {call : Result (Prod (core.result.Result D error.Halt) (Prod S Context))}
    {next : D → Context → Chain B error.Halt} {P : D → Prop}
    {f : core.ops.control_flow.ControlFlow (core.result.Result Never error.Halt) D → Context →
      Run B error.Halt Context}
    (hcall : Returns call fun r => ∀ a, r.1 = .Ok a → P a)
    (hok : ∀ a c1, P a → next a c1 (f (.Continue a) c1))
    (herr : ∀ e c1, f (.Break (.Err e)) c1 = ok (.Err e, c1) := by intros; wrapsimp) :
    Summed call next (Std.bind call (uncurry fun r => uncurry fun _ c1 =>
      Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) fun cf => f cf c1)) := by
  obtain ⟨⟨r, s, c1⟩, rfl, hP⟩ := hcall
  refine ⟨(r, s, c1), rfl, ?_⟩
  cases r with
  | Err e =>
    br
    exact herr e c1
  | Ok a =>
    br
    exact hok a c1 (hP a rfl)

/-- `int` at the integer `v`. -/
public theorem after_int (hN : NumberDelivers codeOps read) (hB : BallReturns codeOps read)
    {v : Rat} (k : I64) (hk : ((k.val : Int) : Rat) = v) {B : Type} {bits : U32} {c : Context}
    {next : RealBall → Context → Chain B error.Halt}
    {f : core.ops.control_flow.ControlFlow (core.result.Result Never error.Error) RealBall →
      Context → Run B error.Halt Context}
    (hok : ∀ b c1, ValidBall codeOps read b → next b c1 (f (.Continue b) c1))
    (herr : ∀ e c1, f (.Break (.Err e)) c1 = ok (.Err (.Error e), c1) := by
      intros; wrapsimp) :
    Point read v bits c next (Std.bind (numerical.elementary.int k bits c) (uncurry fun r c1 =>
      Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) fun cf => f cf c1)) := by
  obtain ⟨q, hq, hv, hcall⟩ := int_steps hN hB k bits c
  have h : numerical.elementary.int k bits c = RealBall.from_rational q bits c := by
    simp only [numerical.elementary.int, numerical.elementary.point, hq, bind_ok]
  rw [h]
  exact ⟨q, by rw [← hk]; exact hv, after_try (yields_of hcall) hok herr⟩

/-- `above` in a chain, which names the comparison that it makes. -/
public theorem after_above (hN : NumberDelivers codeOps read) {x bound : Rational}
    (hx : ValidRational codeOps read x) (hb : ValidRational codeOps read bound) {B F : Type}
    {wrap : error.Error → F} {c : Context} {next : Ordering → Context → Chain B F}
    {f : core.ops.control_flow.ControlFlow (core.result.Result Never error.Error) Bool →
      Context → Run B F Context}
    (hok : ∀ o c1,
      next o c1 (f (.Continue (decide (value codeOps read bound < value codeOps read x))) c1))
    (herr : ∀ e c1, f (.Break (.Err e)) c1 = ok (.Err (wrap e), c1) := by intros; wrapsimp) :
    After (Rational.compare x bound c) wrap next
      (Std.bind (numerical.elementary.above x bound c) (uncurry fun r c1 =>
        Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) fun cf => f cf c1)) := by
  obtain ⟨r, c1, h, h2⟩ := above_eq hN x bound c hx hb
  refine ⟨(r, c1), h, ?_⟩
  rw [h2]
  cases r with
  | Err e =>
    br
    exact herr e c1
  | Ok o =>
    br
    exact hok o c1

/-- `divide_positive` in a chain. -/
public theorem divided_try (hB : BallReturns codeOps read) (hF : FaultReturns codeOps)
    {x y : RealBall} {bits : U32} {c : Context} (hy : ValidBall codeOps read y) {B : Type}
    {next : RealBall → Context → Chain B error.Halt}
    {f : core.ops.control_flow.ControlFlow (core.result.Result Never error.Error) RealBall →
      Context → Run B error.Halt Context}
    (hok : ∀ b c1, next b c1 (f (.Continue b) c1))
    (herr : ∀ e c1, f (.Break (.Err e)) c1 = ok (.Err (.Error e), c1) := by
      intros; wrapsimp) :
    Divided read x y bits c next
      (Std.bind (numerical.elementary.divide_positive x y bits c) (uncurry fun r c1 =>
        Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) fun cf => f cf c1)) := by
  obtain ⟨r, c1, h, h2⟩ := divided hB hF x y bits c hy
  rw [h]
  refine h2 _ _ ?_ ?_
  · rintro e rfl
    br
    exact herr e c1
  · rintro b rfl
    br
    exact hok b c1

/-- `reciprocal_positive` in a chain. -/
public theorem inverted_try (hB : BallReturns codeOps read) (hF : FaultReturns codeOps)
    {x : RealBall} {bits : U32} {c : Context} (hx : ValidBall codeOps read x) {B : Type}
    {next : RealBall → Context → Chain B error.Halt}
    {f : core.ops.control_flow.ControlFlow (core.result.Result Never error.Error) RealBall →
      Context → Run B error.Halt Context}
    (hok : ∀ b c1, next b c1 (f (.Continue b) c1))
    (herr : ∀ e c1, f (.Break (.Err e)) c1 = ok (.Err (.Error e), c1) := by
      intros; wrapsimp) :
    Inverted read x bits c next
      (Std.bind (numerical.elementary.reciprocal_positive x bits c) (uncurry fun r c1 =>
        Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) fun cf => f cf c1)) := by
  obtain ⟨r, c1, h, h2⟩ := inverted hB hF x bits c hx
  rw [h]
  refine h2 _ _ ?_ ?_
  · rintro e rfl
    br
    exact herr e c1
  · rintro b rfl
    br
    exact hok b c1

/-- A code that returns the error of `fault`. -/
private theorem fault_ends (hF : FaultReturns codeOps) {B : Type} {kind : error.FaultKind}
    {message : Str} {c : Context} {code : Run B error.Halt Context}
    (h : ∀ e, numerical.fault kind message = ok e → code = ok (.Err (.Error e), c)) :
    Faulted kind message c code := by
  obtain ⟨e, he, h1, h2⟩ := hF kind message
  exact ⟨e, he, h1, h2, h e he⟩

/-- `check_precision_bits` in a chain. -/
public theorem validated_try (hC : ContextReturns codeOps) (hF : FaultReturns codeOps)
    (bits : U32) (c : Context) {B : Type} {next : Chain B error.Halt}
    {f : core.ops.control_flow.ControlFlow (core.result.Result Never error.Error) Unit →
      Run B error.Halt Context}
    (hok : next (f (.Continue ())))
    (herr : ∀ e, f (.Break (.Err e)) = ok (.Err (.Error e), c) := by intros; wrapsimp) :
    Validated bits c next (Std.bind (numerical.check_precision_bits bits c) fun r =>
      Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) fun cf => f cf) := by
  unfold Validated numerical.check_precision_bits
  by_cases h0 : bits.val = 0
  · have hb : bits = 0#u32 := by scalar_tac
    rw [ite_eq_left h0]
    refine fault_ends hF fun e he => ?_
    simp only [hb, ite_true, he, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    exact herr e
  · have hb : ¬ bits = 0#u32 := fun h => h0 (by rw [h]; rfl)
    rw [ite_eq_right h0]
    simp only [hb, ite_false, lift, bind_ok]
    exact ⟨UScalar.cast .U64 bits, by simp, checked_try (hC.check _ _ _) (fun _ => hok) herr⟩

/-- `precision_bits` in a chain. -/
public theorem precise_try (hC : ContextReturns codeOps) (hF : FaultReturns codeOps)
    (bits : U32) (c : Context) {B : Type} {next : Context → Chain B error.Halt}
    {f : core.ops.control_flow.ControlFlow (core.result.Result Never error.Error) Unit →
      Context → Run B error.Halt Context}
    (hok : ∀ c1, next c1 (f (.Continue ()) c1))
    (herr : ∀ e c1, f (.Break (.Err e)) c1 = ok (.Err (.Error e), c1) := by
      intros; wrapsimp) :
    Precise bits c next (Std.bind (numerical.precision_bits bits c) (uncurry fun r c1 =>
      Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) fun cf => f cf c1)) := by
  unfold Precise numerical.precision_bits
  simp only [Std.bind_assoc]
  obtain ⟨⟨r, c1⟩, h, -⟩ := hC.charge c 1#u64
  refine validated_try hC hF bits c (after_call ⟨r, c1, h⟩ (fun _ c1 => hok c1) herr)
    fun e => ?_
  simpa [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame] using herr e c

/-! ## Constants, absolute values and copies -/

private theorem one_reads (hN : NumberDelivers codeOps read) :
    ∃ one, numerical.elementary.integer 1#i64 = ok one ∧ Reads codeOps read one 1 := by
  obtain ⟨one, h, ho⟩ := hN.integer 1#i64
  exact ⟨one, h, by simpa using ho⟩

private theorem abs_reads (hN : NumberDelivers codeOps read) {q : Rational}
    (hq : ValidRational codeOps read q) :
    ∃ a, Rational.abs_unchecked q = ok a ∧ Reads codeOps read a |value codeOps read q| := by
  obtain ⟨a, h, ha⟩ := hN.absUnchecked q
  exact ⟨a, h, ha hq⟩

/-- The clone of a valid enclosure is a valid copy of it. -/
public theorem clone_copies (hN : NumberDelivers codeOps read) {b : RealBall}
    (hb : ValidBall codeOps read b) :
    ∃ copy, RealBall.Insts.CoreCloneClone.clone b = ok copy ∧ Copies read b copy ∧
      ValidBall codeOps read copy := by
  obtain ⟨lo, hlo', h1⟩ := hN.clone b.lower
  obtain ⟨hi, hhi', h2⟩ := hN.clone b.upper
  have hlo : Rational.Insts.CoreCloneClone.clone b.lower = ok lo := hlo'
  have hhi : Rational.Insts.CoreCloneClone.clone b.upper = ok hi := hhi'
  have h1 := h1 hb.lower
  have h2 := h2 hb.upper
  refine ⟨⟨lo, hi, b.bits⟩, ?_, ⟨h1, h2, rfl⟩, h1.1, h2.1, ?_⟩
  · unfold RealBall.Insts.CoreCloneClone.clone
    simp [hlo, hhi, lift]
  · change value codeOps read lo ≤ value codeOps read hi
    rw [h1.2, h2.2]
    exact hb.ordered

/-! ## The same steps where only the result is wanted -/

private theorem returns_bind {A B : Type} {m : Result A} {f : A → Result B} {P : A → Prop}
    {Q : B → Prop} (h : Returns m P) (hf : ∀ a, P a → Returns (f a) Q) :
    Returns (Std.bind m f) Q := by
  obtain ⟨a, rfl, hP⟩ := h
  rw [bind_ok]
  exact hf a hP

private theorem returns_try {A B E : Type} {call : Run A E Context} {P : A → Prop}
    {Q : B → Prop}
    {f : core.ops.control_flow.ControlFlow (core.result.Result Never E) A → Context → Result B}
    (hcall : Returns call fun r => ∀ a, r.1 = .Ok a → P a)
    (hok : ∀ a c1, P a → Returns (f (.Continue a) c1) Q)
    (herr : ∀ e c1, Returns (f (.Break (.Err e)) c1) Q := by intros; wrapsimp) :
    Returns (Std.bind call (uncurry fun r c1 =>
      Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) fun cf => f cf c1)) Q := by
  refine returns_bind hcall ?_
  rintro ⟨r, c1⟩ hP
  cases r with
  | Err e =>
    br
    exact herr e c1
  | Ok a =>
    br
    exact hok a c1 (hP a rfl)

/-- `returns_try` for a hook that also returns the series. -/
private theorem returns_series {A B S : Type} {P : A → S → Prop} {Q : B → Prop}
    {call : Result (Prod (core.result.Result A error.Halt) (Prod S Context))}
    {f : core.ops.control_flow.ControlFlow (core.result.Result Never error.Halt) A → S →
      Context → Result B}
    (hcall : Returns call fun r => ∀ a, r.1 = .Ok a → P a r.2.1)
    (hok : ∀ a s c1, P a s → Returns (f (.Continue a) s c1) Q)
    (herr : ∀ e s c1, Returns (f (.Break (.Err e)) s c1) Q := by intros; wrapsimp) :
    Returns (Std.bind call (uncurry fun r => uncurry fun s c1 =>
      Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) fun cf => f cf s c1)) Q := by
  refine returns_bind hcall ?_
  rintro ⟨r, s, c1⟩ hP
  cases r with
  | Err e =>
    br
    exact herr e s c1
  | Ok a =>
    br
    exact hok a s c1 (hP a rfl)

/-- `returns_try` for a check, which returns no context. -/
private theorem returns_check {B E : Type} {check : Result (core.result.Result Unit E)}
    {Q : B → Prop}
    {f : core.ops.control_flow.ControlFlow (core.result.Result Never E) Unit → Result B}
    (hcheck : Returns check fun _ => True)
    (hok : check = ok (.Ok ()) → Returns (f (.Continue ())) Q)
    (herr : ∀ e, Returns (f (.Break (.Err e))) Q := by intros; wrapsimp) :
    Returns (Std.bind check fun r =>
      Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) fun cf => f cf) Q := by
  obtain ⟨r, h, -⟩ := hcheck
  rw [h]
  cases r with
  | Err e =>
    br
    exact herr e
  | Ok u =>
    br
    exact hok h

private theorem charge_returns (hC : ContextReturns codeOps) (c : Context) (n : U64) :
    Returns (Context.charge c n) fun r => ∀ a, r.1 = .Ok a → True := by
  obtain ⟨r, h, -⟩ := hC.charge c n
  exact ⟨r, h, fun _ _ => trivial⟩

/-! ## The power of two and the stop rule -/

/-- `power_two` returns, and a result is a valid number, and the exact power if the checks
bound the width or if a `usize` holds the shift. -/
public theorem pow_two_value (hN : NumberDelivers codeOps read) (hC : ContextReturns codeOps)
    (e : I64) (c : Context) :
    Yields (numerical.power_two e c) fun t => ValidRational codeOps read t ∧
      (WidthBounded codeOps ∨ e.val.natAbs ≤ 2 ^ System.Platform.numBits - 1 →
        value codeOps read t = 2 ^ e.val) := by
  obtain ⟨s, hs, hv⟩ := magnitude_eq e
  have hb : s.val ≤ 2 ^ 63 := by rw [hv]; scalar_tac
  obtain ⟨y, hy', h1, h2⟩ :=
    hN.powerOfTwoUnchecked (decide (e ≥ 0#i64)) (UScalar.cast .Usize s)
  have hy : Rational.power_of_two_unchecked (e ≥ 0#i64) (UScalar.cast .Usize s) = ok y := hy'
  have hvalid : ValidRational codeOps read y := h2 (by have h := cast_u64_usize_le s; omega)
  have hvalue : s.val ≤ 2 ^ System.Platform.numBits - 1 → value codeOps read y = 2 ^ e.val := by
    intro h
    rw [h1, cast_u64_usize s h, hv]
    congr 1
    by_cases h0 : e ≥ 0#i64
    · have h3 : 0 ≤ e.val := by scalar_tac
      simp only [h0, decide_true, ite_true]
      omega
    · have h3 : e.val < 0 := by scalar_tac
      simp only [h0, decide_false, Bool.false_eq_true, ite_false]
      omega
  unfold numerical.power_two
  simp only [hs, bind_ok, lift]
  refine returns_check (hC.check _ _ _) fun _ => ?_
  by_cases hbig : s > (UScalar.cast .U64 core.num.Usize.MAX : U64)
  · simp only [hbig, ite_true]
    refine returns_check (hC.checkWidthAt _ _ _ _ _) fun h => ?_
    refine returns_try (charge_returns hC _ _) fun _ c1 _ => ?_
    simp only [hy, bind_ok]
    refine ⟨_, rfl, ?_⟩
    rintro _ ⟨⟩
    refine ⟨hvalid, fun hw => hvalue ?_⟩
    rcases hw with hw | hw
    · have h := hw c _ s none h
      rwa [cast_usize_max] at h
    · rwa [hv]
  · simp only [hbig, ite_false]
    refine returns_try (charge_returns hC _ _) fun _ c1 _ => ?_
    simp only [hy, bind_ok]
    refine ⟨_, rfl, ?_⟩
    rintro _ ⟨⟩
    have h : s.val ≤ (UScalar.cast .U64 core.num.Usize.MAX : U64).val :=
      not_lt.mp fun h => hbig ((UScalar.lt_equiv _ _).mpr h)
    rw [cast_usize_max] at h
    exact ⟨hvalid, fun _ => hvalue h⟩

/-- The stop rule of the loop returns. -/
public theorem stop_returns (hN : NumberDelivers codeOps read) (hC : ContextReturns codeOps)
    (q : Rational) (bits : U32) (c : Context) :
    Returns (contextHooks.stops c q bits) fun r => ∀ a, r.1 = .Ok a → True := by
  have hsmall : Returns (numerical.summer.small q bits c) fun r => ∀ a, r.1 = .Ok a → True := by
    obtain ⟨i, e, hi, he, -⟩ := stop_exponent bits
    unfold numerical.summer.small
    simp only [lift, bind_ok, hi, he, numerical.compare]
    refine returns_try (pow_two_value hN hC e c) fun t c1 _ => ?_
    refine returns_try (hN.compare q t c1) fun o c2 _ => ?_
    cases o <;> exact ⟨_, rfl, fun _ _ => trivial⟩
  simp only [Context.Insts.KalyxNumericalSummerSummationContextRational.stops]
  exact returns_try hsmall fun b c1 _ => ⟨_, rfl, fun _ _ => trivial⟩

/-! ## The summation of a series returns -/

/-- What the loop of the summation needs of the hooks of a series. For valid arguments,
and for `term` and `advance` also a series that meets `inv`, they return normally, a
result without an error is valid, and the series after `term` and `advance` meets `inv`
again. -/
@[expose] public def Sound (read : Integer → Int) {S : Type}
    (hooks : numerical.summer.Series S RealBall Rational Context) (inv : S → Prop) : Prop :=
  (∀ s i bits c, inv s → Returns (hooks.term s i bits c) fun r =>
    ∀ v, r.1 = .Ok v → ValidBall codeOps read v ∧ inv r.2.1) ∧
  (∀ s i t c, ValidBall codeOps read t → Returns (hooks.tail s i t c) fun r =>
    ∀ v, r.1 = .Ok v → ValidRational codeOps read v) ∧
  (∀ s i sum t bits c, ValidBall codeOps read sum → ValidBall codeOps read t →
    Returns (hooks.accumulate s i sum t bits c) fun r =>
      ∀ v, r.1 = .Ok v → ValidBall codeOps read v) ∧
  ∀ s i t bits c, inv s → ValidBall codeOps read t →
    Returns (hooks.advance s i t bits c) fun r => ∀ v, r.1 = .Ok v → inv r.2.1

/-- One round of the loop of `sum_series_steps`. -/
public theorem steps_unfold {S : Type}
    (hooks : numerical.summer.Series S RealBall Rational Context) (s : S) (bits : U32)
    (maximum : Usize) (c : Context) (sum : RealBall) (i : Usize) :
    numerical.summer.sum_series_steps_loop contextHooks hooks s bits maximum c sum i = (do
      let r ← numerical.summer.sum_series_steps_loop.body contextHooks hooks bits maximum s c sum i
      match r with
      | .cont x =>
        numerical.summer.sum_series_steps_loop contextHooks hooks x.1 bits maximum
          x.2.1 x.2.2.1 x.2.2.2
      | .done y => ok y) := by
  unfold numerical.summer.sum_series_steps_loop
  rw [loop]
  simp only
  congr 1
  funext r
  cases r <;> rfl

/-- The loop returns from every step, by induction on the number of steps left, and the
parts of a result are valid. -/
public theorem sum_steps_return (hN : NumberDelivers codeOps read) (hC : ContextReturns codeOps)
    {S : Type} {hooks : numerical.summer.Series S RealBall Rational Context} {inv : S → Prop}
    (hS : Sound read hooks inv) (bits : U32) (maximum : Usize) :
    ∀ (n : Nat) (s : S) (sum : RealBall) (i : Usize) (c : Context), i.val + n = maximum.val →
      inv s → ValidBall codeOps read sum →
      Returns (numerical.summer.sum_series_steps_loop contextHooks hooks s bits maximum c sum i)
        fun r => ∀ p, r.1 = .Ok p →
          ValidBall codeOps read p.sum ∧ ValidRational codeOps read p.tail := by
  obtain ⟨hterm, htail, haccumulate, hadvance⟩ := hS
  intro n
  induction n with
  | zero =>
    intro s sum i c hi hs hsum
    have hn : ¬ i < maximum := by scalar_tac
    rw [steps_unfold]
    unfold numerical.summer.sum_series_steps_loop.body
    simp only [hn, ite_false, bind_ok]
    exact ⟨_, rfl, by rintro p ⟨⟩⟩
  | succ n ih =>
    intro s sum i c hi hs hsum
    have hlt : i < maximum := by scalar_tac
    rw [steps_unfold]
    refine returns_bind (P := fun
      | .cont x => inv x.1 ∧ ValidBall codeOps read x.2.2.1 ∧ x.2.2.2.val = i.val + 1
      | .done y => ∀ p, y.1 = .Ok p →
          ValidBall codeOps read p.sum ∧ ValidRational codeOps read p.tail) ?_ ?_
    · unfold numerical.summer.sum_series_steps_loop.body
      simp only [hlt, ite_true]
      refine returns_series (P := fun t s => ValidBall codeOps read t ∧ inv s)
        (hterm s i bits c hs) fun t s1 c1 ht => ?_
      refine returns_try (htail s1 i t c1 ht.1) fun q c2 hq => ?_
      refine returns_try (stop_returns hN hC q bits c2) fun b c3 _ => ?_
      cases b with
      | true =>
        simp only [ite_true]
        exact ⟨_, rfl, by rintro _ ⟨⟩; exact ⟨hsum, hq⟩⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        refine returns_try (haccumulate s1 i sum t bits c3 hsum ht.1) fun sum1 c4 hsum1 => ?_
        refine returns_series (P := fun _ s => inv s) (hadvance s1 i t bits c4 ht.2 ht.1)
          fun _ s2 c5 hs2 => ?_
        obtain ⟨i1, h1, h2⟩ := ok_of_spec
          (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        simp only [h1, bind_ok]
        exact ⟨_, rfl, hs2, hsum1, by simpa using h2⟩
    · rintro (⟨s1, c1, sum1, i1⟩ | y) h
      · obtain ⟨h1, h2, h3⟩ := h
        have h3 : i1.val = i.val + 1 := h3
        exact ih s1 sum1 i1 c1 (by omega) h1 h2
      · exact ⟨y, rfl, h⟩

/-- `sum_series` returns, and the parts of a result are valid. -/
public theorem sum_series_returns (hN : NumberDelivers codeOps read)
    (hC : ContextReturns codeOps) {S : Type}
    {hooks : numerical.summer.Series S RealBall Rational Context} {inv : S → Prop}
    (hS : Sound read hooks inv) (bits : U32) (maximum : Usize) (s : S) (initial : RealBall)
    (c : Context) (hs : inv s) (hi : ValidBall codeOps read initial) :
    Returns (numerical.summer.sum_series contextHooks hooks s initial bits maximum c)
      fun r => ∀ p, r.1 = .Ok p →
        ValidBall codeOps read p.sum ∧ ValidRational codeOps read p.tail := by
  unfold numerical.summer.sum_series
  refine returns_bind (P := fun _ => True) (hC.mark c) fun m _ => ?_
  refine returns_bind (sum_steps_return hN hC hS bits maximum maximum.val s initial 0#usize c
    (by simp) hs hi) ?_
  rintro ⟨r, s1, c1⟩ hp
  simp only [uncurry_apply_pair]
  cases r with
  | Ok p => exact ⟨_, rfl, hp⟩
  | Err e =>
    exact returns_bind (P := fun _ => True) (hC.restore c1 m) fun c2 _ =>
      ⟨_, rfl, by rintro p ⟨⟩⟩

/-! ## The hooks of the three series keep the enclosures valid -/

private theorem divisor_returns (hB : BallReturns codeOps read) {v : Rat} {bits : U32}
    {c : Context} {call : Run RealBall error.Error Context}
    (h : ∃ q, Reads codeOps read q v ∧ call = RealBall.from_rational q bits c) :
    Yields call fun b => ValidBall codeOps read b := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨r, hr, hP⟩ := hB.fromRational q bits c
  exact ⟨r, hr, fun b hb => hP b hb hq.1⟩

private theorem quotient_returns (hB : BallReturns codeOps read) (hF : FaultReturns codeOps)
    {x y : RealBall} (bits : U32) (c : Context) (hx : ValidBall codeOps read x)
    (hy : ValidBall codeOps read y) :
    Yields (numerical.elementary.divide_positive x y bits c) fun b =>
      ValidBall codeOps read b := by
  obtain ⟨r, c1, h, -⟩ := divided hB hF x y bits c hy
  refine yields_of ⟨r, c1, h, ?_⟩
  rintro b rfl
  exact yields_ok (hB.divide x y bits c) (divide_positive_inverts h) hy hx

/-- The hooks of the exponential keep the enclosures valid. -/
public theorem exp_hooks_return (hN : NumberDelivers codeOps read)
    (hB : BallReturns codeOps read) (hC : ContextReturns codeOps) (hF : FaultReturns codeOps) :
    Sound read expHooks fun s => ValidBall codeOps read s.term ∧ ValidBall codeOps read s.x := by
  obtain ⟨k, hk', hkv⟩ := hN.integer 2#i64
  have hk : numerical.elementary.integer 2#i64 = ok k := hk'
  unfold Sound expHooks
  simp only [ExpSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.term,
    ExpSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.tail,
    ExpSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.accumulate,
    ExpSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.advance,
    RealBall.impl.upper, hk, bind_ok]
  refine ⟨fun s i bits c hs => ?_, fun s i t c ht => ?_, fun s i sum t bits c hs ht => ?_,
    fun s i t bits c hs ht => ⟨_, rfl, fun _ _ => ⟨ht, hs.2⟩⟩⟩
  · refine returns_try (charge_returns hC c 1#u64) fun _ c1 _ => ?_
    refine returns_try (hB.multiply s.term s.x bits c1) fun p c2 hp => ?_
    refine returns_try (divisor_returns hB (step_plus_one_eq hN i bits c2)) fun d c3 hd => ?_
    exact returns_try (quotient_returns hB hF bits c3 (hp hs.1 hs.2) hd) fun w c4 hw =>
      ⟨_, rfl, by rintro _ ⟨⟩; exact ⟨hw, hs⟩⟩
  · exact returns_try (hN.multiply t.upper k c) fun w c1 hw =>
      ⟨_, rfl, by rintro _ ⟨⟩; exact (hw ht.upper hkv.1).1⟩
  · exact returns_try (hB.add sum t bits c) fun w c1 hw =>
      ⟨_, rfl, by rintro _ ⟨⟩; exact hw hs ht⟩

/-- The hooks of the logarithm keep the enclosures valid. -/
public theorem log_hooks_return (hN : NumberDelivers codeOps read)
    (hB : BallReturns codeOps read) (hF : FaultReturns codeOps) :
    Sound read logHooks fun s =>
      ValidBall codeOps read s.term ∧ ValidBall codeOps read s.square := by
  obtain ⟨k, hk', hkv⟩ := hN.integer 3#i64
  have hk : numerical.elementary.integer 3#i64 = ok k := hk'
  unfold Sound logHooks
  simp only [LogSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.term,
    LogSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.tail,
    LogSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.accumulate,
    LogSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.advance,
    RealBall.impl.upper, hk, bind_ok]
  refine ⟨fun s i bits c hs => ?_, fun s i t c ht => ?_, fun s i sum t bits c hs ht => ?_,
    fun s i t bits c hs _ => ?_⟩
  · refine returns_try (divisor_returns hB (step_odd_eq hN i bits c)) fun d c1 hd => ?_
    exact returns_try (quotient_returns hB hF bits c1 hs.1 hd) fun w c2 hw =>
      ⟨_, rfl, by rintro _ ⟨⟩; exact ⟨hw, hs⟩⟩
  · exact returns_try (hN.multiply t.upper k c) fun w c1 hw =>
      ⟨_, rfl, by rintro _ ⟨⟩; exact (hw ht.upper hkv.1).1⟩
  · exact returns_try (hB.add sum t bits c) fun w c1 hw =>
      ⟨_, rfl, by rintro _ ⟨⟩; exact hw hs ht⟩
  · exact returns_try (hB.multiply s.term s.square bits c) fun w c1 hw =>
      ⟨_, rfl, fun _ _ => ⟨hw hs.1 hs.2, hs.2⟩⟩

/-- The hooks of the arctangent keep the enclosures valid. -/
public theorem atan_hooks_return (hN : NumberDelivers codeOps read)
    (hB : BallReturns codeOps read) (hF : FaultReturns codeOps) :
    Sound read atanHooks fun s =>
      ValidBall codeOps read s.term ∧ ValidBall codeOps read s.square := by
  obtain ⟨k, hk', hkv⟩ := hN.integer 2#i64
  have hk : numerical.elementary.integer 2#i64 = ok k := hk'
  unfold Sound atanHooks
  simp only [AtanSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.term,
    AtanSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.tail,
    AtanSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.accumulate,
    AtanSeries.Insts.KalyxNumericalSummerSeriesRealBallRationalContext.advance,
    RealBall.impl.upper, hk, bind_ok]
  refine ⟨fun s i bits c hs => ?_, fun s i t c ht => ?_, fun s i sum t bits c hs ht => ?_,
    fun s i t bits c hs _ => ?_⟩
  · refine returns_try (divisor_returns hB (step_odd_eq hN i bits c)) fun d c1 hd => ?_
    exact returns_try (quotient_returns hB hF bits c1 hs.1 hd) fun w c2 hw =>
      ⟨_, rfl, by rintro _ ⟨⟩; exact ⟨hw, hs⟩⟩
  · exact returns_try (hN.multiply t.upper k c) fun w c1 hw =>
      ⟨_, rfl, by rintro _ ⟨⟩; exact (hw ht.upper hkv.1).1⟩
  · obtain ⟨m, hm, -⟩ := usize_odd i
    simp only [hm, bind_ok]
    split_ifs
    · exact returns_try (hB.subtract sum t bits c) fun w c1 hw =>
        ⟨_, rfl, by rintro _ ⟨⟩; exact hw hs ht⟩
    · exact returns_try (hB.add sum t bits c) fun w c1 hw =>
        ⟨_, rfl, by rintro _ ⟨⟩; exact hw hs ht⟩
  · exact returns_try (hB.multiply s.term s.square bits c) fun w c1 hw =>
      ⟨_, rfl, fun _ _ => ⟨hw hs.1 hs.2, hs.2⟩⟩

/-! ## The series of the logarithm and of the arctangent -/

/-- `log_series`, call by call. -/
public theorem log_series_runs (hN : NumberDelivers codeOps read) (hB : BallReturns codeOps read)
    (hC : ContextReturns codeOps) (hF : FaultReturns codeOps) (z : Rational) (bits : U32)
    (maximum : Usize) (c : Context) (hz : ValidRational codeOps read z) :
    LogSeriesRuns read z bits maximum c (numerical.elementary.log_series z bits maximum c) := by
  unfold numerical.elementary.log_series LogSeriesRuns
  simp only [isZero_eq hN hz, bind_ok, numerical.elementary.point]
  by_cases h0 : value codeOps read z = 0
  · simp only [h0, decide_true, ite_true]
    exact after_int hN hB 0#i64 (by simp) fun _ _ _ => rfl
  · simp only [h0, decide_false, ite_false, Bool.false_eq_true]
    refine after_try (hB.fromRational z bits c) fun power c1 h1 => ?_
    refine after_try (hB.square power bits c1) fun square c2 h2 => ?_
    refine after_int hN hB 0#i64 (by simp) fun initial c3 h3 => ?_
    refine summed_try (sum_series_returns hN hC (log_hooks_return hN hB hF) bits maximum _
      initial c3 ⟨h1 hz, h2 (h1 hz)⟩ h3) fun p c4 h4 => ?_
    refine after_int hN hB 2#i64 (by simp) fun two c5 h5 => ?_
    refine after_try (hB.multiply p.sum two bits c5) fun sum c6 h6 => ?_
    exact after_try (yields_of (enclose_returns hN hB sum p.tail (seriesRemainder .logSeries)
      bits c6 (h6 h4.1 h5) h4.2)) fun _ _ _ => rfl

/-- `log_series` returns. -/
public theorem log_series_returns (hN : NumberDelivers codeOps read)
    (hB : BallReturns codeOps read) (hC : ContextReturns codeOps) (hF : FaultReturns codeOps)
    (z : Rational) (bits : U32) (maximum : Usize) (c : Context)
    (hz : ValidRational codeOps read z) :
    Ret (numerical.elementary.log_series z bits maximum c) := by
  have h := log_series_runs hN hB hC hF z bits maximum c hz
  unfold LogSeriesRuns at h
  follow h

/-- `atan_series`, call by call. -/
public theorem atan_series_runs (hN : NumberDelivers codeOps read)
    (hB : BallReturns codeOps read) (hC : ContextReturns codeOps) (hF : FaultReturns codeOps)
    (q : Rational) (bits : U32) (maximum : Usize) (c : Context)
    (hq : ValidRational codeOps read q) :
    AtanSeriesRuns read q bits maximum c (numerical.elementary.atan_series q bits maximum c) := by
  unfold numerical.elementary.atan_series AtanSeriesRuns
  simp only [isZero_eq hN hq, bind_ok, numerical.elementary.point]
  by_cases h0 : value codeOps read q = 0
  · simp only [h0, decide_true, ite_true]
    exact after_int hN hB 0#i64 (by simp) fun _ _ _ => rfl
  · obtain ⟨a, ha, hv⟩ := abs_reads hN hq
    simp only [h0, decide_false, ite_false, Bool.false_eq_true, ha, bind_ok]
    refine ⟨a, hv, ?_⟩
    refine after_try (hB.fromRational a bits c) fun power c1 h1 => ?_
    refine after_try (hB.square power bits c1) fun square c2 h2 => ?_
    refine after_int hN hB 0#i64 (by simp) fun initial c3 h3 => ?_
    refine summed_try (sum_series_returns hN hC (atan_hooks_return hN hB hF) bits maximum _
      initial c3 ⟨h1 hv.1, h2 (h1 hv.1)⟩ h3) fun p c4 h4 => ?_
    refine after_try (yields_of (enclose_returns hN hB p.sum p.tail (seriesRemainder .atanSeries)
      bits c4 h4.1 h4.2)) fun b c5 _ => ?_
    simp only [isNegative_eq hN hq, bind_ok]
    by_cases hneg : value codeOps read q < 0
    · simp only [hneg, decide_true, ite_true]
      exact after_try (hB.negate b c5) fun _ _ _ => rfl
    · simp only [hneg, decide_false, ite_false, Bool.false_eq_true]
      rfl

/-- `atan_series` returns. -/
public theorem atan_series_returns (hN : NumberDelivers codeOps read)
    (hB : BallReturns codeOps read) (hC : ContextReturns codeOps) (hF : FaultReturns codeOps)
    (q : Rational) (bits : U32) (maximum : Usize) (c : Context)
    (hq : ValidRational codeOps read q) :
    Ret (numerical.elementary.atan_series q bits maximum c) := by
  have h := atan_series_runs hN hB hC hF q bits maximum c hq
  unfold AtanSeriesRuns at h
  follow h

/-! ## The logarithm to the base 2 -/

/-- The bit lengths of the two parts of `q` are less than `2 ^ 32`, so a `usize` of
either width holds the absolute values of their difference and of the floor of the
logarithm of `q`. -/
@[expose] public def Narrow (read : Integer → Int) (q : Rational) : Prop :=
  Nat.size (read q.numerator).natAbs < 2 ^ 32 ∧ Nat.size (read q.denominator).natAbs < 2 ^ 32

/-- The floor of the logarithm of `q`, from the two powers of two around `q`. -/
public theorem log2_eq {q : Rat} (e : Int) (h1 : (2 : Rat) ^ e ≤ q) (h2 : q < 2 ^ (e + 1)) :
    Int.log 2 q = e := by
  have hq : 0 < q := lt_of_lt_of_le (by positivity) h1
  apply le_antisymm
  · have h := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) (x := e + 1) hq).mp
      (by exact_mod_cast h2)
    omega
  · exact (Int.zpow_le_iff_le_log (b := 2) (by norm_num) hq).mp (by exact_mod_cast h1)

/-- The floor of the logarithm of `q` is the difference of the bit lengths, or one less
if `q` is below the power of two of the difference. -/
private theorem log_guess {q : Rational} (hq : ValidRational codeOps read q)
    (hpos : 0 < value codeOps read q) (g : Int)
    (hg : g = (Nat.size (read q.numerator).natAbs : Int) - Nat.size (read q.denominator).natAbs) :
    (value codeOps read q < 2 ^ g → Int.log 2 (value codeOps read q) = g - 1) ∧
    (2 ^ g ≤ value codeOps read q → Int.log 2 (value codeOps read q) = g) := by
  have bounds : (2 : Rat) ^ (g - 1) ≤ value codeOps read q ∧
      value codeOps read q < 2 ^ (g + 1) := fraction_bounds (numerator_pos hq hpos) hq.positive hg
  exact ⟨fun h => log2_eq (g - 1) bounds.1 (by rwa [sub_add_cancel]),
    fun h => log2_eq g h bounds.2⟩

private theorem log_narrow {q : Rational} (hq : ValidRational codeOps read q)
    (hpos : 0 < value codeOps read q) (hs : Narrow read q) :
    (Int.log 2 (value codeOps read q)).natAbs ≤ 2 ^ System.Platform.numBits - 1 := by
  have hd : (0 : Int) < read q.denominator := hq.positive
  have h1 := Nat.size_pos.mpr (Int.natAbs_pos.mpr (numerator_pos hq hpos).ne')
  have h2 := Nat.size_pos.mpr (Int.natAbs_pos.mpr hd.ne')
  have hw := u32_max_le_usize
  obtain ⟨h3, h4⟩ := hs
  obtain ⟨h5, h6⟩ := log_guess hq hpos _ rfl
  rcases lt_or_ge (value codeOps read q) (2 ^ ((Nat.size (read q.numerator).natAbs : Int) -
    Nat.size (read q.denominator).natAbs)) with h | h
  · rw [h5 h]
    omega
  · rw [h6 h]
    omega

/-- A rational that reads as `n / d` in lowest terms, both less than 4, is narrow: its
parts are `n` and `d`. -/
public theorem narrow_of {q : Rational} {a : Rat} (n d : Nat)
    (h : 0 < d ∧ Nat.gcd n d = 1 ∧ n < 4 ∧ d < 4) (ha : (n : Rat) / d = a)
    (hq : Reads codeOps read q a) : Narrow read q := by
  obtain ⟨hd0, hc, hn, hd⟩ := h
  have h0 : (0 : Int) < read q.denominator := hq.1.positive
  have h1 : Nat.Coprime (read q.numerator).natAbs (read q.denominator).natAbs := hq.1.coprime
  have h2 : (0 : Int) < (d : Int) := by exact_mod_cast hd0
  have h3 : Nat.Coprime (n : Int).natAbs (d : Int).natAbs := by
    rw [Int.natAbs_natCast, Int.natAbs_natCast]
    exact hc
  have he : (read q.numerator : Rat) / (read q.denominator : Rat) =
      ((n : Int) : Rat) / ((d : Int) : Rat) := by
    refine Eq.trans hq.2 ?_
    rw [← ha, Int.cast_natCast, Int.cast_natCast]
  have hnum : read q.numerator = (n : Int) :=
    (Rat.num_div_eq_of_coprime h0 h1).symm.trans
      ((congrArg Rat.num he).trans (Rat.num_div_eq_of_coprime h2 h3))
  have hden : read q.denominator = (d : Int) :=
    (Rat.den_div_eq_of_coprime h0 h1).symm.trans
      ((congrArg (fun r : Rat => (r.den : Int)) he).trans (Rat.den_div_eq_of_coprime h2 h3))
  have hsize : ∀ m : Nat, m < 4 → Nat.size m < 2 ^ 32 := fun m hm =>
    lt_of_le_of_lt (Nat.size_le.mpr (by omega : m < 2 ^ 2)) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [hnum, Int.natAbs_natCast]
    exact hsize n hn
  · rw [hden, Int.natAbs_natCast]
    exact hsize d hd

/-- `floor_log2`, call by call, for a positive argument whose bit lengths the checks
bound or which is narrow. -/
public theorem floor_log2_runs (hN : NumberDelivers codeOps read) (hC : ContextReturns codeOps)
    (q : Rational) (c : Context) (hq : ValidRational codeOps read q)
    (hpos : 0 < value codeOps read q) (hw : WidthBounded codeOps ∨ Narrow read q) :
    FloorLogRuns read q c (numerical.floor_log2 q c) := by
  have hb : Rational.is_positive q = ok true := by
    rw [isPositive_eq hN hq, decide_eq_true hpos]
  obtain ⟨nb, hnb', hn⟩ := hN.bits q.numerator
  obtain ⟨db, hdb', hd⟩ := hN.bits q.denominator
  have hnb : Integer.bits q.numerator = ok nb := hnb'
  have hdb : Integer.bits q.denominator = ok db := hdb'
  have hn : nb.val = Nat.size (read q.numerator).natAbs := hn hq.numerator
  have hd : db.val = Nat.size (read q.denominator).natAbs := hd hq.denominator
  -- The guess that the statement names, also where a check fails.
  obtain ⟨g, hg⟩ : ∃ g : I64, nb.val ≤ 2 ^ 63 - 1 → db.val ≤ 2 ^ 63 - 1 →
      (UScalar.hcast .I64 nb : I64) - (UScalar.hcast .I64 db : I64) = ok g ∧
        g.val = (nb.val : Int) - db.val := by
    by_cases h : nb.val ≤ 2 ^ 63 - 1 ∧ db.val ≤ 2 ^ 63 - 1
    · obtain ⟨g, h1, h2⟩ := ok_of_spec (I64.sub_spec (x := (UScalar.hcast .I64 nb : I64))
        (y := (UScalar.hcast .I64 db : I64))
        (by rw [hcast_u64 _ h.1, hcast_u64 _ h.2, I64.min_eq]; omega)
        (by rw [hcast_u64 _ h.1, hcast_u64 _ h.2, I64.max_eq]; omega))
      exact ⟨g, fun _ _ => ⟨h1, by rw [h2, hcast_u64 _ h.1, hcast_u64 _ h.2]⟩⟩
    · exact ⟨0#i64, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  refine ⟨_, nb, db, g, cast_i64_max, hn, hd, ?_⟩
  unfold numerical.floor_log2
  simp only [hb, massert, ite_true, Rational.impl.numerator, Rational.impl.denominator, hnb, hdb,
    lift, bind_ok]
  refine checked_try (hC.checkWidthAt _ _ _ _ _) fun h1 =>
    checked_try (hC.checkWidthAt _ _ _ _ _) fun h2 => ?_
  -- Past both checks, an `i64` holds the bit lengths.
  have w1 : nb.val ≤ 2 ^ 63 - 1 := by
    rcases hw with hw | hw
    · have h := hw c _ nb none h1
      rwa [cast_i64_max] at h
    · rw [hn]
      exact hw.1.le.trans (by norm_num)
  have w2 : db.val ≤ 2 ^ 63 - 1 := by
    rcases hw with hw | hw
    · have h := hw c _ db none h2
      rwa [cast_i64_max] at h
    · rw [hd]
      exact hw.2.le.trans (by norm_num)
  obtain ⟨hg1, hg2⟩ := hg w1 w2
  have hfit : WidthBounded codeOps ∨ g.val.natAbs ≤ 2 ^ System.Platform.numBits - 1 := by
    refine hw.imp id fun hw => ?_
    have h := u32_max_le_usize
    obtain ⟨h3, h4⟩ := hw
    rw [hg2, hn, hd]
    omega
  refine ⟨hg2, ?_⟩
  simp only [hg1, bind_ok, numerical.compare]
  refine after_try (pow_two_value hN hC g c) fun power c1 hp => ?_
  refine after_try (hN.compare q power c1) fun o c2 ho => ?_
  -- The three results of the comparison.
  have ho := ho hq hp.1
  rw [hp.2 hfit] at ho
  have hL := log_guess hq hpos g.val (by rw [hg2, hn, hd])
  rcases lt_trichotomy (value codeOps read q) (2 ^ g.val) with h | h | h
  · rw [compare_lt_iff_lt.mpr h] at ho
    subst ho
    obtain ⟨g1, h3, h4⟩ := ok_of_spec (I64.sub_spec (x := g) (y := 1#i64)
      (by rw [hg2, I64.min_eq]; simp; omega) (by rw [hg2, I64.max_eq]; simp; omega))
    refine ⟨g1, by rw [hL.1 h, h4]; simp, ?_⟩
    simp only [h3, bind_ok]
    rfl
  · rw [compare_eq_iff_eq.mpr h] at ho
    subst ho
    exact ⟨g, (hL.2 h.ge).symm, rfl⟩
  · rw [compare_gt_iff_gt.mpr h] at ho
    subst ho
    exact ⟨g, (hL.2 h.le).symm, rfl⟩

/-- `floor_log2` returns, and a result is the floor of the logarithm. -/
public theorem floor_log2_returns (hN : NumberDelivers codeOps read)
    (hC : ContextReturns codeOps) (q : Rational) (c : Context)
    (hq : ValidRational codeOps read q) (hpos : 0 < value codeOps read q)
    (hw : WidthBounded codeOps ∨ Narrow read q) :
    Yields (numerical.floor_log2 q c) fun e => e.val = Int.log 2 (value codeOps read q) := by
  obtain ⟨width, nb, db, guess, -, -, -, r, -, h⟩ := floor_log2_runs hN hC q c hq hpos hw
  cases r with
  | Err e => exact ⟨_, h, by rintro _ ⟨⟩⟩
  | Ok u =>
    obtain ⟨r, -, h⟩ := h
    cases r with
    | Err e => exact ⟨_, h, by rintro _ ⟨⟩⟩
    | Ok u =>
      obtain ⟨-, ⟨r, c1⟩, -, h⟩ := h
      cases r with
      | Err e => exact ⟨_, h, by rintro _ ⟨⟩⟩
      | Ok p =>
        obtain ⟨⟨r, c2⟩, -, h⟩ := h
        cases r with
        | Err e => exact ⟨_, h, by rintro _ ⟨⟩⟩
        | Ok o =>
          obtain ⟨e, he, h⟩ := h
          exact ⟨_, h, by rintro _ ⟨⟩; exact he⟩

/-! ## The logarithm of a point -/

/-- Proves `LogKernelsRefine`. -/
public theorem logKernelsRefine : LogKernelsRefine := by
  intro read hN hB hC hF hW q bits maximum c hq
  refine ⟨log_series_runs hN hB hC hF q bits maximum c hq,
    fun hpos => floor_log2_runs hN hC q c hq hpos (.inl hW), ?_⟩
  by_cases hpos : 0 < value codeOps read q
  · rw [ite_eq_left hpos]
    obtain ⟨one, hone, ho⟩ := one_reads hN
    unfold numerical.elementary.log_point LogReduced
    simp only [isPositive_eq hN hq, hpos, decide_true, ite_true, hone, bind_ok]
    -- The exponent, whose error comes back, and its power, by which `q` is divided.
    refine after_try (floor_log2_returns hN hC q c hq hpos (.inl hW)) fun e c1 he => ⟨he, ?_⟩
    refine after_try (pow_two_value hN hC e c1) fun power c2 hp => ?_
    refine after_try (hN.divide q power c2) fun m c3 hm => ⟨one, ho, ?_⟩
    -- The argument of the series.
    refine after_try (hN.subtract m one c3) fun num c4 hnum => ?_
    refine after_try (hN.add m one c4) fun den c5 hden => ?_
    refine after_try (hN.divide num den c5) fun z c6 hz => ?_
    have hm := (hm hq hp.1).2
    have hnum := hnum hm.1 ho.1
    have hden := hden hm.1 ho.1
    have hz := (hz hnum.1 hden.1).2
    refine ⟨by rw [hz.2, hnum.2, hden.2, ho.2, hm.2, hp.2 (.inl hW), he]; rfl, ?_⟩
    refine after_call (log_series_returns hN hB hC hF z bits maximum c6 hz.1) fun main c7 => ?_
    by_cases h0 : Int.log 2 (value codeOps read q) = 0
    · -- Only at the exponent 0 is that the result.
      have he0 : e = 0#i64 := by
        have h := he.trans h0
        scalar_tac
      simp only [h0, he0, ite_true]
      rfl
    · -- At any other exponent, `log 2` is added, from the series at 1/3.
      have he0 : ¬ e = 0#i64 := fun h => h0 (by rw [← he, h]; rfl)
      simp only [h0, he0, ite_false]
      refine after_try (hN.fraction 1#i64 3#i64 c7) fun third c8 h3 => ?_
      refine after_call (log_series_returns hN hB hC hF third bits maximum c8 h3.2.1)
        fun logTwo c9 => ?_
      refine after_int hN hB e (by rw [he]) fun factor c10 _ => ?_
      refine after_try (hB.multiply logTwo factor bits c10) fun scaled c11 _ => ?_
      exact after_try (hB.add main scaled bits c11) fun _ _ _ => rfl
  · -- An argument that is not positive is a fault of the domain.
    rw [ite_eq_right hpos]
    refine fault_ends hF fun e he => ?_
    unfold numerical.elementary.log_point
    simp only [isPositive_eq hN hq, hpos, decide_false, ite_false, Bool.false_eq_true,
      numerical.elementary.outside, he, bind_ok]
    wrapsimp

/-- `log_point` at a positive argument whose bit lengths the checks bound or which is
narrow. `logKernelsRefine` goes through the same calls itself. -/
public theorem log_point_runs (hN : NumberDelivers codeOps read) (hB : BallReturns codeOps read)
    (hC : ContextReturns codeOps) (hF : FaultReturns codeOps) (q : Rational) (bits : U32)
    (maximum : Usize) (c : Context) (hq : ValidRational codeOps read q)
    (hpos : 0 < value codeOps read q) (hw : WidthBounded codeOps ∨ Narrow read q) :
    LogReduced read q (Int.log 2 (value codeOps read q))
      (logAtanhArg (value codeOps read q / 2 ^ Int.log 2 (value codeOps read q))) bits maximum c
      (numerical.elementary.log_point q bits maximum c) := by
  obtain ⟨one, hone, ho⟩ := one_reads hN
  unfold numerical.elementary.log_point LogReduced
  simp only [isPositive_eq hN hq, hpos, decide_true, ite_true, hone, bind_ok]
  refine after_try (floor_log2_returns hN hC q c hq hpos hw) fun e c1 he => ⟨he, ?_⟩
  refine after_try (pow_two_value hN hC e c1) fun power c2 hp => ?_
  have hp2 := hp.2 (hw.imp id fun h => by rw [he]; exact log_narrow hq hpos h)
  refine after_try (hN.divide q power c2) fun m c3 hm => ⟨one, ho, ?_⟩
  refine after_try (hN.subtract m one c3) fun num c4 hnum => ?_
  refine after_try (hN.add m one c4) fun den c5 hden => ?_
  refine after_try (hN.divide num den c5) fun z c6 hz => ?_
  have hm := (hm hq hp.1).2
  have hnum := hnum hm.1 ho.1
  have hden := hden hm.1 ho.1
  have hz := (hz hnum.1 hden.1).2
  refine ⟨by rw [hz.2, hnum.2, hden.2, ho.2, hm.2, hp2, he]; rfl, ?_⟩
  refine after_call (log_series_returns hN hB hC hF z bits maximum c6 hz.1) fun main c7 => ?_
  by_cases h0 : Int.log 2 (value codeOps read q) = 0
  · have he0 : e = 0#i64 := by
      have h := he.trans h0
      scalar_tac
    simp only [h0, he0, ite_true]
    rfl
  · have he0 : ¬ e = 0#i64 := fun h => h0 (by rw [← he, h]; rfl)
    simp only [h0, he0, ite_false]
    refine after_try (hN.fraction 1#i64 3#i64 c7) fun third c8 h3 => ?_
    refine after_call (log_series_returns hN hB hC hF third bits maximum c8 h3.2.1)
      fun logTwo c9 => ?_
    refine after_int hN hB e (by rw [he]) fun factor c10 _ => ?_
    refine after_try (hB.multiply logTwo factor bits c10) fun scaled c11 _ => ?_
    exact after_try (hB.add main scaled bits c11) fun _ _ _ => rfl

/-- `log_point` returns at a positive argument whose bit lengths the checks bound or which
is narrow. -/
public theorem log_point_returns (hN : NumberDelivers codeOps read)
    (hB : BallReturns codeOps read) (hC : ContextReturns codeOps) (hF : FaultReturns codeOps)
    (q : Rational) (bits : U32) (maximum : Usize) (c : Context)
    (hq : ValidRational codeOps read q) (hpos : 0 < value codeOps read q)
    (hw : WidthBounded codeOps ∨ Narrow read q) :
    Ret (numerical.elementary.log_point q bits maximum c) := by
  have h := log_point_runs hN hB hC hF q bits maximum c hq hpos hw
  unfold LogReduced at h
  follow h

/-- `log_point` at an argument that is not positive. -/
public theorem log_point_outside (hN : NumberDelivers codeOps read) (hF : FaultReturns codeOps)
    (q : Rational) (bits : U32) (maximum : Usize) (c : Context)
    (hq : ValidRational codeOps read q) (hpos : ¬ 0 < value codeOps read q) :
    Faulted .OutsideDomain (toStr "real logarithm requires a positive value") c
      (numerical.elementary.log_point q bits maximum c) := by
  refine fault_ends hF fun e he => ?_
  unfold numerical.elementary.log_point
  simp only [isPositive_eq hN hq, hpos, decide_false, ite_false, Bool.false_eq_true,
    numerical.elementary.outside, he, bind_ok]
  wrapsimp

/-! ## Pi -/

/-- Proves `PiRunRefines`. -/
public theorem piRunRefines : PiRunRefines := by
  intro read hN hB hC hF bits maximum c
  unfold numerical.elementary.RealBall.pi_run PiRuns
  refine precise_try hC hF bits c fun c1 => ?_
  -- The two arguments, and the series at each of them.
  refine after_try (hN.fraction 1#i64 5#i64 c1) fun fifth c2 h5 => ?_
  refine after_try (hN.fraction 1#i64 239#i64 c2) fun small c3 hs => ?_
  refine after_call (atan_series_returns hN hB hC hF fifth bits maximum c3 h5.2.1) fun a c4 => ?_
  refine after_call (atan_series_returns hN hB hC hF small bits maximum c4 hs.2.1) fun b c5 => ?_
  -- Machin's formula.
  refine after_int hN hB 16#i64 (by simp) fun sixteen c6 _ => ?_
  refine after_try (hB.multiply a sixteen bits c6) fun first c7 _ => ?_
  refine after_int hN hB 4#i64 (by simp) fun four c8 _ => ?_
  refine after_try (hB.multiply b four bits c8) fun second c9 _ => ?_
  exact after_try (hB.subtract first second bits c9) fun _ _ _ => rfl

/-- `pi_run` returns. -/
public theorem pi_run_returns (hN : NumberDelivers codeOps read) (hB : BallReturns codeOps read)
    (hC : ContextReturns codeOps) (hF : FaultReturns codeOps) (bits : U32) (maximum : Usize)
    (c : Context) : Ret (numerical.elementary.RealBall.pi_run bits maximum c) := by
  have h := piRunRefines read hN hB hC hF bits maximum c
  unfold PiRuns Precise Validated at h
  follow h

/-! ## The exponential of a point -/

/-- The end of `exp_point` above the limit: the amount that the code computes is the
one that the specification requires. -/
private theorem oversized_amount (hN : NumberDelivers codeOps read) (q : Rational) (limit : U64)
    (hq : ValidRational codeOps read q) (hgt : (limit.val : Rat) < value codeOps read q) :
    ∃ quot rem needed o,
      Integer.div_rem_rounded q.numerator q.denominator = ok (.Ok (quot, rem)) ∧
      (do
        let b ← Integer.is_zero rem
        if b then ok quot else Integer.increment quot) = ok needed ∧
      Integer.magnitude_u64 needed = ok o ∧
      ∀ eval, Kalyx.Spec.Enclosures.expPoint limit.val (value codeOps read q) eval =
        .err (.resource (Kalyx.Spec.Context.fieldExceeded .integerBits limit.val
          (requested o))) := by
  obtain ⟨r, hr, hr2⟩ := hN.divRemRounded q.numerator q.denominator
  have hd : (0 : Int) < read q.denominator := hq.positive
  obtain ⟨quot, rem, rfl, h1, h2⟩ := hr2 hq.numerator hq.denominator hd.ne'
  have hv : value codeOps read q = (read q.numerator : Rat) / (read q.denominator : Rat) := rfl
  have hd' : (0 : Rat) < read q.denominator := by exact_mod_cast hd
  have hvpos : 0 < value codeOps read q := lt_of_le_of_lt (by positivity) hgt
  have hn := numerator_pos hq hvpos
  have hz : Integer.is_zero rem = ok (decide (read rem = 0)) := hN.integerIsZero rem
  obtain ⟨needed, hn1, hn2⟩ : ∃ needed, (do
      let b ← Integer.is_zero rem
      if b then ok quot else Integer.increment quot) = ok needed ∧
      read needed = Int.ceil (value codeOps read q) := by
    rw [hz]
    have e1 : (read q.numerator) = read q.denominator * (read quot) + read rem := by
      rw [h1, h2]
      exact (Int.mul_tdiv_add_tmod _ _).symm
    have e2 : 0 ≤ read rem ∧ read rem < read q.denominator := by
      rw [h2]
      exact ⟨Int.tmod_nonneg _ hn.le, Int.tmod_lt_of_pos _ hd⟩
    have e3 : value codeOps read q = read quot + (read rem : Rat) / read q.denominator := by
      rw [hv, show (read q.numerator : Rat) = read q.denominator * (read quot) + read rem by
        exact_mod_cast e1]
      field_simp
    by_cases h0 : read rem = 0
    · refine ⟨quot, by simp [h0], ?_⟩
      rw [e3, h0]
      simp
    · obtain ⟨m, hm, hm2⟩ := hN.increment quot
      have hm' : Integer.increment quot = ok m := hm
      refine ⟨m, by simp [h0, hm'], ?_⟩
      rw [hm2, e3, Int.ceil_intCast_add]
      have : Int.ceil ((read rem : Rat) / read q.denominator) = 1 := by
        rw [Int.ceil_eq_iff]
        constructor
        · simp only [Int.cast_one, sub_self]
          have : (0 : Rat) < read rem := by exact_mod_cast lt_of_le_of_ne e2.1 (Ne.symm h0)
          positivity
        · rw [div_le_iff₀ hd']
          simp
          exact_mod_cast e2.2.le
      omega
  obtain ⟨o, ho, ho2⟩ := hN.magnitudeU64 needed
  refine ⟨quot, rem, needed, o, hr, hn1, ho, fun eval => ?_⟩
  have habs : |value codeOps read q| = value codeOps read q := abs_of_pos hvpos
  unfold Kalyx.Spec.Enclosures.expPoint
  rw [habs, ite_eq_left hgt]
  congr 3
  have hc0 : 0 ≤ Int.ceil (value codeOps read q) := Int.ceil_nonneg hvpos.le
  unfold Kalyx.Spec.Context.amountOf
  cases o with
  | none =>
    have hb : 2 ^ 64 ≤ (read needed).natAbs := ho2
    rw [ite_eq_right]
    · rfl
    · unfold Kalyx.Spec.Context.counterMax
      rw [hn2] at hb
      omega
  | some u =>
    have hb : u.val = (read needed).natAbs := ho2
    have hu : u.val < 2 ^ 64 := by scalar_tac
    rw [ite_eq_left]
    · unfold requested
      congr 1
      rw [hb, hn2]
      omega
    · unfold Kalyx.Spec.Context.counterMax
      rw [hn2] at hb
      omega

/-- Proves `ExpPointRefines`. -/
public theorem expPointRefines : ExpPointRefines := by
  intro read hN hB hC hF q bits maximum c hq
  unfold numerical.elementary.exp_point
  simp only [isZero_eq hN hq, bind_ok, numerical.elementary.point]
  by_cases h0 : value codeOps read q = 0
  · simp only [h0, decide_true, ite_true]
    exact after_int hN hB 1#i64 (by simp) fun _ _ _ => rfl
  simp only [h0, decide_false, ite_false, Bool.false_eq_true]
  -- The absolute value is compared with the limit of the context.
  obtain ⟨limits, hl', -⟩ := hC.limits c
  have hl : Context.limits c = ok limits := hl'
  refine ⟨limits, hl, ?_⟩
  obtain ⟨a, ha, hav⟩ := abs_reads hN hq
  obtain ⟨n, hn', hnv⟩ := hN.natural limits.max_integer_bits
  have hn : numerical.elementary.natural limits.max_integer_bits = ok n := hn'
  obtain ⟨b, hb, hbv⟩ := whole_reads hN n limits.max_integer_bits.val (by scalar_tac) hnv
  refine ⟨a, hav, b, hbv, ?_⟩
  simp only [hl, ha, hn, hb, bind_ok]
  refine after_above hN hav.1 hbv.1 fun _ c1 => ?_
  rw [hbv.2, hav.2]
  by_cases hgt : (limits.max_integer_bits.val : Rat) < |value codeOps read q|
  · -- Above the limit, the amount is checked against the field `IntegerBits`.
    simp only [hgt, decide_true, ite_true]
    obtain ⟨quot, rem, needed, o, h1, h2, h3, h4⟩ := oversized_amount hN a
      limits.max_integer_bits hav.1 (by rw [hav.2]; exact hgt)
    refine ⟨o, fun eval => ?_, ?_⟩
    · rw [← h4 eval, hav.2]
      unfold Kalyx.Spec.Enclosures.expPoint
      rw [abs_abs]
    obtain ⟨z, hz⟩ : ∃ z, Integer.is_zero rem = ok z := ⟨_, hN.integerIsZero rem⟩
    rw [hz, bind_ok] at h2
    simp only [Rational.impl.numerator, Rational.impl.denominator, bind_ok, h1]
    br
    simp only [hz, h2, h3, bind_ok]
    refine checked_try (hC.checkBoundAt c1 .IntegerBits o none) fun _ => ?_
    refine fault_ends hF fun e he => ?_
    simp only [he, bind_ok]
    wrapsimp
  · -- Within the limit, the argument is halved, and the result squared as often.
    simp only [hgt, decide_false, ite_false, Bool.false_eq_true]
    have hlim : |value codeOps read q| < 2 ^ 64 := by
      have h : limits.max_integer_bits.val < 2 ^ 64 := by scalar_tac
      exact lt_of_le_of_lt (not_lt.mp hgt) (by exact_mod_cast h)
    unfold ExpReduced
    refine after_try (yields_of (halve_returns hN q c1 hq hlim)) fun v c2 hv => ?_
    obtain ⟨y, squares⟩ := v
    simp only [uncurry_apply_pair]
    refine after_try (hB.fromRational y bits c2) fun x c3 hx => ?_
    refine after_int hN hB 1#i64 (by simp) fun one c4 ho => ?_
    obtain ⟨copy, hcopy, hcopies, hvalid⟩ := clone_copies hN ho
    refine ⟨copy, hcopies, ?_⟩
    simp only [hcopy, bind_ok]
    refine summed_try (sum_series_returns hN hC (exp_hooks_return hN hB hC hF) bits maximum _
      copy c4 ⟨ho, hx hv.1.1⟩ hvalid) fun p c5 hp => ?_
    refine after_try (yields_of (enclose_returns hN hB p.sum p.tail (seriesRemainder .expSeries)
      bits c5 hp.1 hp.2)) fun b c6 hb => ?_
    refine after_try (yields_of (squares_return hB (P := fun _ b => ValidBall codeOps read b) bits
      (fun _ b c _ _ h1 h2 => yields_ok (hB.square b bits c) h2 h1) squares b c6 hb))
      fun power c7 hpower => ?_
    simp only [isNegative_eq hN hq, bind_ok]
    by_cases hneg : value codeOps read q < 0
    · simp only [hneg, decide_true, ite_true]
      exact inverted_try hB hF hpower fun _ _ => rfl
    · simp only [hneg, decide_false, ite_false, Bool.false_eq_true]
      rfl

/-- `exp_point` returns. -/
public theorem exp_point_returns (hN : NumberDelivers codeOps read)
    (hB : BallReturns codeOps read) (hC : ContextReturns codeOps) (hF : FaultReturns codeOps)
    (q : Rational) (bits : U32) (maximum : Usize) (c : Context)
    (hq : ValidRational codeOps read q) :
    Ret (numerical.elementary.exp_point q bits maximum c) := by
  have h := expPointRefines read hN hB hC hF q bits maximum c hq
  unfold ExpCompared ExpOversized ExpReduced at h
  follow h

/-! ## The arctangent of a point -/

private theorem atan_unit_ret {q half one : Rational} {reduced : Option Rat} {bits : U32}
    {maximum : Usize} {c : Context} {code : Run RealBall error.Halt Context}
    (h : AtanUnitRuns read q half one reduced bits maximum c code) : Ret code := by
  unfold AtanUnitRuns PiOver at h
  cases reduced <;> follow h

private theorem atan_positive_ret {q : Rational} {inverse : Option Rat} {bits : U32}
    {maximum : Usize} {c : Context} {code : Run RealBall error.Halt Context}
    (h : AtanPositiveRuns read q inverse bits maximum c code) : Ret code := by
  unfold AtanPositiveRuns PiOver at h
  cases inverse <;> follow h

/-- Proves `AtanKernelsRefine`. -/
public theorem atanKernelsRefine : AtanKernelsRefine := by
  intro read hN hB hC hF q bits maximum c hq
  -- `atan_unit`: above its bound, pi/4 plus the series at the reduced argument.
  have hunit : ∀ (q half one : Rational) (c : Context), ValidRational codeOps read q →
      ValidRational codeOps read half → Reads codeOps read one 1 →
      AtanUnitRuns read q half one
        (if value codeOps read half < value codeOps read q then
          some (atanUnitArg (value codeOps read q)) else none) bits maximum c
        (numerical.elementary.atan_unit q half one bits maximum c) := by
    intro q half one c hq hh ho
    unfold numerical.elementary.atan_unit AtanUnitRuns PiOver
    refine after_above hN hq hh fun _ c1 => ?_
    by_cases hlt : value codeOps read half < value codeOps read q
    · simp only [hlt, decide_true, ite_true]
      refine after_call (pi_run_returns hN hB hC hF bits maximum c1) fun pi c2 => ?_
      refine after_int hN hB 4#i64 (by simp) fun four c3 h4 => ?_
      refine divided_try hB hF h4 fun quarter c4 => ?_
      refine after_try (hN.subtract q one c4) fun num c5 hnum => ?_
      refine after_try (hN.add q one c5) fun den c6 hden => ?_
      refine after_try (hN.divide num den c6) fun z c7 hz => ?_
      have hnum := hnum hq ho.1
      have hden := hden hq ho.1
      have hz := (hz hnum.1 hden.1).2
      refine ⟨by rw [hz.2, hnum.2, hden.2, ho.2]; rfl, ?_⟩
      refine after_call (atan_series_returns hN hB hC hF z bits maximum c7 hz.1) fun tail c8 => ?_
      exact after_try (hB.add quarter tail bits c8) fun _ _ _ => rfl
    · simp only [hlt, decide_false, ite_false, Bool.false_eq_true]
      exact tail_call (atan_series_returns hN hB hC hF q bits maximum c1 hq)
  -- `atan_positive`: above 1, pi/2 minus the arctangent of the inverse.
  have hpositive : ∀ (q : Rational) (c : Context), ValidRational codeOps read q →
      AtanPositiveRuns read q
        (if 1 < value codeOps read q then some (1 / value codeOps read q) else none) bits maximum c
        (numerical.elementary.atan_positive q bits maximum c) := by
    intro q c hq
    unfold numerical.elementary.atan_positive AtanPositiveRuns PiOver
    -- The bound is 1/2, and the unit is 1.
    obtain ⟨half, hhalf', hh⟩ := hN.half
    have hhalf : numerical.elementary.half = ok half := hhalf'
    obtain ⟨one, hone, ho⟩ := one_reads hN
    refine ⟨half, hh, one, ho, ?_⟩
    simp only [hhalf, hone, bind_ok]
    refine after_above hN hq ho.1 fun _ c1 => ?_
    rw [ho.2]
    by_cases hlt : 1 < value codeOps read q
    · simp only [hlt, decide_true, ite_true]
      refine after_call (pi_run_returns hN hB hC hF bits maximum c1) fun pi c2 => ?_
      refine after_int hN hB 2#i64 (by simp) fun two c3 h2 => ?_
      refine divided_try hB hF h2 fun halfPi c4 => ?_
      refine after_try (hN.divide one q c4) fun z c5 hz => ?_
      have hz := (hz ho.1 hq).2
      refine ⟨by rw [hz.2, ho.2], ?_⟩
      refine after_call (atan_unit_ret (hunit z half one c5 hz.1 hh.1 ho)) fun inner c6 => ?_
      exact after_try (hB.subtract halfPi inner bits c6) fun _ _ _ => rfl
    · simp only [hlt, decide_false, ite_false, Bool.false_eq_true]
      exact tail_call (atan_unit_ret (hunit q half one c1 hq hh.1 ho))
  refine ⟨atan_series_runs hN hB hC hF q bits maximum c hq,
    fun half one hh ho => hunit q half one c hq hh ho, hpositive q c hq, ?_⟩
  -- `atan_point`: the result of a negative argument is negated.
  unfold numerical.elementary.atan_point
  by_cases hneg : value codeOps read q < 0
  · obtain ⟨a, ha, hav⟩ := abs_reads hN hq
    simp only [isNegative_eq hN hq, hneg, decide_true, ite_true, ha, bind_ok]
    refine ⟨a, hav, ?_⟩
    refine after_call (atan_positive_ret (hpositive a c hav.1)) fun positive c1 => ?_
    exact after_try (hB.negate positive c1) fun _ _ _ => rfl
  · simp only [isNegative_eq hN hq, hneg, decide_false, ite_false, Bool.false_eq_true, bind_ok]
    exact tail_call (atan_positive_ret (hpositive q c hq))

/-- `atan_point` returns. -/
public theorem atan_point_returns (hN : NumberDelivers codeOps read)
    (hB : BallReturns codeOps read) (hC : ContextReturns codeOps) (hF : FaultReturns codeOps)
    (q : Rational) (bits : U32) (maximum : Usize) (c : Context)
    (hq : ValidRational codeOps read q) :
    Ret (numerical.elementary.atan_point q bits maximum c) := by
  have h := (atanKernelsRefine read hN hB hC hF q bits maximum c hq).2.2.2
  follow h

/-! ## The runs of an enclosure -/

/-- The run of the logarithm on [1, 2], [-1, 1], [0, 1] and [-2, 0], as the vectors V58
to V61 name it. The numbers take the place of `WidthBounded`. -/
public theorem log_run_vectors (hN : NumberDelivers codeOps read) (hB : BallReturns codeOps read)
    (hC : ContextReturns codeOps) (hF : FaultReturns codeOps) (self : RealBall) (bits : U32)
    (maximum : Usize) (c : Context) :
    (Reads codeOps read self.lower 1 → Reads codeOps read self.upper 2 →
      Prepared self bits c
        (Endpoints numerical.elementary.log_point self bits maximum
          fun b => Gives (error.Settled.Value b))
        (numerical.elementary.RealBall.log_run self bits maximum c)) ∧
    (Reads codeOps read self.lower (-1) ∨ Reads codeOps read self.lower 0 →
      Reads codeOps read self.upper 1 →
      Prepared self bits c (Gives (error.Settled.State .Undecided))
        (numerical.elementary.RealBall.log_run self bits maximum c)) ∧
    (Reads codeOps read self.lower (-2) → Reads codeOps read self.upper 0 → bits.val ≠ 0 →
      (∀ n : U64, n.val = bits.val → Context.check c .IntegerBits n = ok (.Ok ())) →
      Faulted .OutsideDomain (toStr "real logarithm requires positive values") c
        (numerical.elementary.RealBall.log_run self bits maximum c)) := by
  have hsign : ∀ {q : Rational} {v : Rat}, Reads codeOps read q v →
      Rational.is_positive q = ok (decide (0 < v)) := fun h => by rw [isPositive_eq hN h.1, h.2]
  unfold numerical.elementary.RealBall.log_run
  simp only [RealBall.impl.lower, RealBall.impl.upper, bind_ok]
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun _ h2 hb hc => ?_⟩
  · have hl : Rational.is_positive self.lower = ok true := by rw [hsign h1]; norm_num
    have hu : Rational.is_positive self.upper = ok true := by rw [hsign h2]; norm_num
    unfold Prepared Endpoints
    simp only [hl, hu, bind_ok, ite_true]
    refine validated_try hC hF bits c (after_try (hB.storageCost self c) fun _ c1 _ => ?_)
    refine precise_try hC hF bits c1 fun c2 => ?_
    refine after_call (log_point_returns hN hB hC hF self.lower bits maximum c2 h1.1
      (by rw [h1.2]; norm_num) (.inr (narrow_of 1 1 (by decide) (by norm_num) h1)))
      fun lo c3 => ?_
    refine after_call (log_point_returns hN hB hC hF self.upper bits maximum c3 h2.1
      (by rw [h2.2]; norm_num) (.inr (narrow_of 2 1 (by decide) (by norm_num) h2)))
      fun hi c4 => ?_
    exact after_try (hB.fromBounds lo.lower hi.upper bits c4) fun _ _ _ => rfl
  · have hl : Rational.is_positive self.lower = ok false := by
      rcases h1 with h1 | h1 <;> rw [hsign h1] <;> norm_num
    have hu : Rational.is_positive self.upper = ok true := by rw [hsign h2]; norm_num
    unfold Prepared
    simp only [hl, hu, bind_ok, ite_true, ite_false, Bool.false_eq_true]
    refine validated_try hC hF bits c (after_try (hB.storageCost self c) fun _ c1 _ => ?_)
    exact precise_try hC hF bits c1 fun _ => rfl
  · have hu : Rational.is_positive self.upper = ok false := by rw [hsign h2]; norm_num
    have h0 : ¬ bits = 0#u32 := fun h => hb (by rw [h]; rfl)
    have hcheck : Context.check c .IntegerBits (UScalar.cast .U64 bits) = ok (.Ok ()) :=
      hc _ (by simp)
    refine fault_ends hF fun e he => ?_
    simp only [numerical.check_precision_bits, h0, hcheck, hu, numerical.elementary.outside, he,
      lift, bind_ok, ite_false, Bool.false_eq_true]
    wrapsimp

/-- Proves `KernelRunsRefine`. -/
public theorem kernelRunsRefine : KernelRunsRefine := by
  intro read hN hB hC hF hW self bits maximum c valid
  refine ⟨?_, ?_, ?_⟩
  · -- `exp_run`: the lower endpoint first.
    unfold numerical.elementary.RealBall.exp_run Prepared Endpoints
    simp only [RealBall.impl.lower, RealBall.impl.upper, bind_ok]
    refine validated_try hC hF bits c ?_
    refine after_try (hB.storageCost self c) fun _ c1 _ => ?_
    refine precise_try hC hF bits c1 fun c2 => ?_
    refine after_call (exp_point_returns hN hB hC hF self.lower bits maximum c2 valid.lower)
      fun lo c3 => ?_
    refine after_call (exp_point_returns hN hB hC hF self.upper bits maximum c3 valid.upper)
      fun hi c4 => ?_
    exact after_try (hB.fromBounds lo.lower hi.upper bits c4) fun _ _ _ => rfl
  · -- `atan_run`: the lower endpoint first.
    unfold numerical.elementary.RealBall.atan_run Prepared Endpoints
    simp only [RealBall.impl.lower, RealBall.impl.upper, bind_ok]
    refine validated_try hC hF bits c ?_
    refine after_try (hB.storageCost self c) fun _ c1 _ => ?_
    refine precise_try hC hF bits c1 fun c2 => ?_
    refine after_call (atan_point_returns hN hB hC hF self.lower bits maximum c2 valid.lower)
      fun lo c3 => ?_
    refine after_call (atan_point_returns hN hB hC hF self.upper bits maximum c3 valid.upper)
      fun hi c4 => ?_
    exact after_try (hB.fromBounds lo.lower hi.upper bits c4) fun _ _ _ => rfl
  · -- `log_run`, by the placement of the enclosure.
    have hl : Rational.is_positive self.lower = ok (decide (0 < value codeOps read self.lower)) :=
      isPositive_eq hN valid.lower
    have hu : Rational.is_positive self.upper = ok (decide (0 < value codeOps read self.upper)) :=
      isPositive_eq hN valid.upper
    unfold logPlacement Kalyx.Spec.Enclosures.placement
    unfold numerical.elementary.RealBall.log_run
    simp only [RealBall.impl.lower, RealBall.impl.upper, hl, hu, bind_ok]
    by_cases hlo : 0 < value codeOps read self.lower
    · -- Both endpoints are positive.
      have hup : 0 < value codeOps read self.upper := lt_of_lt_of_le hlo valid.ordered
      have h1 : 0 < (ballOf codeOps read self valid).lo := hlo
      unfold Prepared Endpoints
      simp only [h1, hlo, hup, decide_true, ite_true]
      refine validated_try hC hF bits c ?_
      refine after_try (hB.storageCost self c) fun _ c1 _ => ?_
      refine precise_try hC hF bits c1 fun c2 => ?_
      refine after_call (log_point_returns hN hB hC hF self.lower bits maximum c2 valid.lower hlo
        (.inl hW)) fun lo c3 => ?_
      refine after_call (log_point_returns hN hB hC hF self.upper bits maximum c3 valid.upper hup
        (.inl hW)) fun hi c4 => ?_
      exact after_try (hB.fromBounds lo.lower hi.upper bits c4) fun _ _ _ => rfl
    have h1 : ¬ 0 < (ballOf codeOps read self valid).lo := hlo
    by_cases hup : 0 < value codeOps read self.upper
    · -- The enclosure contains zero and positive numbers: a state, and no error.
      have h2 : ¬ (ballOf codeOps read self valid).hi ≤ 0 := not_le.mpr hup
      unfold Prepared
      simp only [h1, h2, hlo, hup, decide_true, decide_false, ite_true, ite_false,
        Bool.false_eq_true]
      refine validated_try hC hF bits c ?_
      refine after_try (hB.storageCost self c) fun _ c1 _ => ?_
      exact precise_try hC hF bits c1 fun _ => rfl
    · -- No positive number: a fault of the domain.
      have h2 : (ballOf codeOps read self valid).hi ≤ 0 := not_lt.mp hup
      simp only [h1, h2, hup, decide_false, ite_true, ite_false, Bool.false_eq_true]
      refine validated_try hC hF bits c (fault_ends hF fun e he => ?_)
      simp only [numerical.elementary.outside, he, bind_ok]
      wrapsimp

end Kalyx.Proofs.SeriesKernels.Refinement
