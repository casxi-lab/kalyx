module

public import Kalyx.Statements.SeriesKernels.Reductions
public import Kalyx.Statements.SeriesKernels.Refinement
import Kalyx.Proofs.SeriesKernels.Scalars
import Mathlib.Data.Nat.Size
import Mathlib.Util.CountHeartbeats

/-!
# The remainder and the reduction loops: refinement proofs

The theorems of the two registered statements of
`Kalyx.Statements.SeriesKernels.Reductions`, whose types are exactly those
statements, and what the proofs about the other functions share.

- A code that meets a chain returns normally (`Ret` and the lemmas after it),
  also through the rounds of a loop, which may carry an invariant (`rounds_ret`).
- In the other direction, a code that returned a value without an error took the
  branch of the value at every `?` (`try_ok`), so its calls are known without a
  premise that they return. The theorems whose names end in `_inverts` say this
  of a function.
- `halve_loop` and `square_repeatedly_loop` are unfolded one round at a time. The
  loop of `halve` ends because the absolute value, halved often enough, is at
  most 1/2; its counter overflows only after `2 ^ 32` rounds, which an argument
  below `2 ^ 64` does not reach.

Nothing here depends on the power of two, the stop rule, the hooks of the series
or the conversion of an error into a halt.
-/

namespace Kalyx.Proofs.SeriesKernels.Reductions

open Aeneas Aeneas.Std Result
open KalyxGen.SeriesKernels
open number context numerical.interval numerical.elementary
open Kalyx.Statements.SeriesKernels
open Kalyx.Proofs.SeriesKernels.Scalars

variable {read : Integer → Int}

/-- Closes the branch of an error that `?` passes on unchanged. -/
local macro "wrapsimp" : tactic => `(tactic| simp [Done, Gives,
  core.result.Result.Insts.CoreOpsTry.branch,
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
  core.convert.FromSame])

/-- Takes the branch of a `?` whose argument is known. -/
local macro "br" : tactic => `(tactic| simp only [
  core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry_apply_pair])

/-- Refutes that the branch of an error returned a value. -/
local macro "noerr" : tactic => `(tactic| (intros; simp [
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
  core.convert.FromSame]))

/-! ## A code that meets a chain returns -/

/-- The code returns normally. -/
@[expose] public def Ret {A E : Type} (code : Run A E Context) : Prop :=
  ∃ r c1, code = ok (r, c1)

public theorem after_ret {A B E F : Type} {call : Run A E Context} {wrap : E → F}
    {next : A → Context → Chain B F} {code : Run B F Context} (h : After call wrap next code)
    (hn : ∀ a c, next a c code → Ret code) : Ret code := by
  obtain ⟨⟨r, c⟩, -, h⟩ := h
  cases r with
  | Err e => exact ⟨_, _, h⟩
  | Ok a => exact hn a c h

public theorem point_ret {B : Type} {v : Rat} {bits : U32} {c : Context}
    {next : RealBall → Context → Chain B error.Halt} {code : Run B error.Halt Context}
    (h : Point read v bits c next code) (hn : ∀ a c, next a c code → Ret code) : Ret code := by
  obtain ⟨q, -, h⟩ := h
  exact after_ret h hn

public theorem summed_ret {B D S : Type}
    {call : Result (Prod (core.result.Result D error.Halt) (Prod S Context))}
    {next : D → Context → Chain B error.Halt} {code : Run B error.Halt Context}
    (h : Summed call next code) (hn : ∀ a c, next a c code → Ret code) : Ret code := by
  obtain ⟨⟨r, s, c⟩, -, h⟩ := h
  cases r with
  | Err e => exact ⟨_, _, h⟩
  | Ok a => exact hn a c h

public theorem gives_ret {A E : Type} {a : A} {c : Context} {code : Run A E Context}
    (h : Gives a c code) : Ret code :=
  ⟨_, _, h⟩

public theorem checked_ret {A E F : Type} {check : Result (core.result.Result Unit E)}
    {wrap : E → F} {c : Context} {next : Chain A F} {code : Run A F Context}
    (h : Checked check wrap c next code) (hn : next code → Ret code) : Ret code := by
  obtain ⟨r, -, h⟩ := h
  cases r with
  | Err e => exact ⟨_, _, h⟩
  | Ok u => exact hn h

public theorem faulted_ret {B : Type} {kind : error.FaultKind} {message : Str} {c : Context}
    {code : Run B error.Halt Context} (h : Faulted kind message c code) : Ret code := by
  obtain ⟨e, -, -, -, h⟩ := h
  exact ⟨_, _, h⟩

public theorem divided_ret {B : Type} {x y : RealBall} {bits : U32} {c : Context}
    {next : RealBall → Context → Chain B error.Halt} {code : Run B error.Halt Context}
    (h : Divided read x y bits c next code) (hn : ∀ a c, next a c code → Ret code) :
    Ret code := by
  refine after_ret h fun s c h => ?_
  cases s with
  | Value v => exact hn v c h
  | State st => exact faulted_ret h.2

public theorem inverted_ret {B : Type} {x : RealBall} {bits : U32} {c : Context}
    {next : RealBall → Context → Chain B error.Halt} {code : Run B error.Halt Context}
    (h : Inverted read x bits c next code) (hn : ∀ a c, next a c code → Ret code) :
    Ret code := by
  refine after_ret h fun s c h => ?_
  cases s with
  | Value v => exact hn v c h
  | State st => exact faulted_ret h.2

/-- Rounds that keep an invariant, which may name the number of the round: the code
returns normally, and a value that it returns without an error meets `P`. -/
public theorem rounds_ret {A B F : Type}
    {step : A → Context → (A → Context → Chain B F) → Chain B F}
    {next : A → Context → Chain B F} {V : Nat → A → Prop} {P : B → Prop} {count : Nat}
    (hstep : ∀ k a c (rest : A → Context → Chain B F) code, V k a → step a c rest code →
      (∃ e c1, code = ok (.Err e, c1)) ∨ ∃ a' c', V (k + 1) a' ∧ rest a' c' code)
    (hnext : ∀ a c code, V count a → next a c code →
      ∃ r c1, code = ok (r, c1) ∧ ∀ v, r = .Ok v → P v) :
    ∀ n k a c code, k + n = count → V k a → Rounds step next n a c code →
      ∃ r c1, code = ok (r, c1) ∧ ∀ v, r = .Ok v → P v := by
  intro n
  induction n with
  | zero =>
    intro k a c code hk hv h
    obtain rfl : k = count := by omega
    exact hnext a c code hv h
  | succ n ih =>
    intro k a c code hk hv h
    rcases hstep k a c _ code hv h with ⟨e, c1, he⟩ | ⟨a', c', hv', h'⟩
    · exact ⟨_, _, he, by rintro v ⟨⟩⟩
    · exact ih (k + 1) a' c' code (by omega) hv' h'

/-! ## A code that returned -/

/-- What a premise says of a call holds of the value that the call returned. -/
public theorem returns_ok {A : Type} {call : Result A} {P : A → Prop} {a : A}
    (h : Returns call P) (e : call = ok a) : P a := by
  obtain ⟨b, hb, p⟩ := h
  obtain rfl : b = a := Result.ok_injective (hb.symm.trans e)
  exact p

/-- The same for a call that returned a value without an error. -/
public theorem yields_ok {A C : Type} {call : Run A error.Error C} {P : A → Prop} {a : A} {c : C}
    (h : Yields call P) (e : call = ok (.Ok a, c)) : P a :=
  returns_ok h e a rfl

/-- A `?` on a call with a context: if the branch of an error does not return `y`,
the call returned a value, and the rest returned `y`. -/
public theorem try_ok {A B E : Type} {call : Run A E Context} {y : B}
    {f : core.ops.control_flow.ControlFlow (core.result.Result Never E) A → Context → Result B}
    (h : Std.bind call (uncurry fun r c1 =>
      Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) fun cf => f cf c1) = ok y)
    (herr : ∀ e c1, f (.Break (.Err e)) c1 ≠ ok y) :
    ∃ a c1, call = ok (.Ok a, c1) ∧ f (.Continue a) c1 = ok y := by
  obtain ⟨⟨r, c1⟩, h1, h⟩ := ok_of_bind h
  cases r with
  | Ok a =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry_apply_pair] at h
    exact ⟨a, c1, h1, h⟩
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry_apply_pair] at h
    exact absurd h (herr e c1)

/-! ## The exact numbers and the enclosures of constants -/

public theorem isZero_eq (hN : NumberDelivers codeOps read) {q : Rational}
    (hq : ValidRational codeOps read q) :
    Rational.is_zero q = ok (decide (value codeOps read q = 0)) := by
  obtain ⟨b, hb, hb2⟩ := hN.isZero q
  rw [← hb2 hq]
  exact hb

public theorem isNegative_eq (hN : NumberDelivers codeOps read) {q : Rational}
    (hq : ValidRational codeOps read q) :
    Rational.is_negative q = ok (decide (value codeOps read q < 0)) := by
  obtain ⟨b, hb, hb2⟩ := hN.isNegative q
  rw [← hb2 hq]
  exact hb

public theorem isPositive_eq (hN : NumberDelivers codeOps read) {q : Rational}
    (hq : ValidRational codeOps read q) :
    Rational.is_positive q = ok (decide (0 < value codeOps read q)) := by
  obtain ⟨b, hb, hb2⟩ := hN.isPositive q
  rw [← hb2 hq]
  exact hb

/-- A natural number of fewer than 71 bits, as a rational. -/
public theorem whole_reads (hN : NumberDelivers codeOps read) (n : Integer) (k : Nat)
    (hk : k < 2 ^ 70) (h : read n = k) :
    ∃ y, numerical.elementary.whole n = ok y ∧ Reads codeOps read y (k : Rat) := by
  obtain ⟨y, hy, h1, h2⟩ := hN.whole n
  have hs : (k : Int).natAbs < 2 ^ 70 := by simpa using hk
  refine ⟨y, hy, h2 ?_, by rw [h1, h]; simp⟩
  rw [h]
  exact lt_of_le_of_lt (Nat.size_le.mpr hs) (by norm_num)

/-- The enclosure of a constant, in the form in which the kernels make it. -/
public theorem kint (hN : NumberDelivers codeOps read) (hB : BallReturns codeOps read) (k : I64)
    (bits : U32) (c : Context) :
    ∃ q, numerical.elementary.integer k = ok q ∧ Reads codeOps read q ((k.val : Int) : Rat) ∧
      ∃ r c1, RealBall.from_rational q bits c = ok (r, c1) ∧
        ∀ v, r = .Ok v → ValidBall codeOps read v := by
  obtain ⟨q, hq, hq2⟩ := hN.integer k
  obtain ⟨⟨r, c1⟩, h, hP⟩ := hB.fromRational q bits c
  exact ⟨q, hq, hq2, r, c1, h, fun v hv => hP v hv hq2.1⟩

/-! ## Division by a positive enclosure, and its inverse -/

/-- `divide_positive` returns, and a code that goes on with its result, or passes on
its error as a halt, meets the chain `Divided`. -/
public theorem divided (hB : BallReturns codeOps read) (hF : FaultReturns codeOps)
    (x y : RealBall) (bits : U32) (c : Context) (hy : ValidBall codeOps read y) :
    ∃ r c1, numerical.elementary.divide_positive x y bits c = ok (r, c1) ∧
      ∀ {B : Type} (next : RealBall → Context → Chain B error.Halt)
        (code : Run B error.Halt Context),
        (∀ e, r = .Err e → code = ok (.Err (.Error e), c1)) →
        (∀ v, r = .Ok v → next v c1 code) → Divided read x y bits c next code := by
  obtain ⟨⟨r, c1⟩, h, hP⟩ := hB.divide x y bits c
  have h' : RealBall.divide x y bits c = ok (r, c1) := h
  unfold numerical.elementary.divide_positive
  rw [h']
  cases r with
  | Err e => exact ⟨.Err e, c1, by wrapsimp, fun next code h1 _ => ⟨_, h', h1 e rfl⟩⟩
  | Ok s =>
    cases s with
    | Value v => exact ⟨.Ok v, c1, by wrapsimp, fun next code _ h2 => ⟨_, h', h2 v rfl⟩⟩
    | State st =>
      obtain ⟨e, he, he2⟩ := hF .Internal (toStr "positive divisor enclosure contained zero")
      have he' : numerical.fault .Internal
        (toStr "positive divisor enclosure contained zero") = ok e := he
      refine ⟨.Err e, c1, ?_, fun next code h1 _ =>
        ⟨_, h', hP _ rfl hy, e, he', he2.1, he2.2, h1 e rfl⟩⟩
      br
      simp only [he', bind_ok]

/-- The same for `reciprocal_positive` and the chain `Inverted`. -/
public theorem inverted (hB : BallReturns codeOps read) (hF : FaultReturns codeOps)
    (x : RealBall) (bits : U32) (c : Context) (hx : ValidBall codeOps read x) :
    ∃ r c1, numerical.elementary.reciprocal_positive x bits c = ok (r, c1) ∧
      ∀ {B : Type} (next : RealBall → Context → Chain B error.Halt)
        (code : Run B error.Halt Context),
        (∀ e, r = .Err e → code = ok (.Err (.Error e), c1)) →
        (∀ v, r = .Ok v → next v c1 code) → Inverted read x bits c next code := by
  obtain ⟨⟨r, c1⟩, h, hP⟩ := hB.reciprocal x bits c
  have h' : RealBall.reciprocal x bits c = ok (r, c1) := h
  unfold numerical.elementary.reciprocal_positive
  rw [h']
  cases r with
  | Err e => exact ⟨.Err e, c1, by wrapsimp, fun next code h1 _ => ⟨_, h', h1 e rfl⟩⟩
  | Ok s =>
    cases s with
    | Value v => exact ⟨.Ok v, c1, by wrapsimp, fun next code _ h2 => ⟨_, h', h2 v rfl⟩⟩
    | State st =>
      obtain ⟨e, he, he2⟩ := hF .Internal (toStr "positive enclosure contained zero")
      have he' : numerical.fault .Internal
        (toStr "positive enclosure contained zero") = ok e := he
      refine ⟨.Err e, c1, ?_, fun next code h1 _ =>
        ⟨_, h', hP _ rfl hx, e, he', he2.1, he2.2, h1 e rfl⟩⟩
      br
      simp only [he', bind_ok]

/-- If `divide_positive` returned an enclosure, it is the value that `divide`
returned. -/
public theorem divide_positive_inverts {x y b : RealBall} {bits : U32} {c c1 : Context}
    (h : numerical.elementary.divide_positive x y bits c = ok (.Ok b, c1)) :
    RealBall.divide x y bits c = ok (.Ok (.Value b), c1) := by
  unfold numerical.elementary.divide_positive at h
  obtain ⟨s, c2, h1, h⟩ := try_ok h (by noerr)
  cases s with
  | Value v =>
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact h1
  | State st =>
    obtain ⟨e, -, h⟩ := ok_of_bind h
    simp at h

/-- If `reciprocal_positive` returned an enclosure, it is the value that `reciprocal`
returned. -/
public theorem reciprocal_positive_inverts {x b : RealBall} {bits : U32} {c c1 : Context}
    (h : numerical.elementary.reciprocal_positive x bits c = ok (.Ok b, c1)) :
    RealBall.reciprocal x bits c = ok (.Ok (.Value b), c1) := by
  unfold numerical.elementary.reciprocal_positive at h
  obtain ⟨s, c2, h1, h⟩ := try_ok h (by noerr)
  cases s with
  | Value v =>
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact h1
  | State st =>
    obtain ⟨e, -, h⟩ := ok_of_bind h
    simp at h

/-! ## The absolute value of an exponent -/

/-- `magnitude` returns the absolute value, also of the least `i64`. -/
public theorem magnitude_eq (e : I64) :
    ∃ s : U64, numerical.magnitude e = ok s ∧ s.val = e.val.natAbs := by
  unfold numerical.magnitude
  by_cases h : e ≥ 0#i64
  · simp only [h, ite_true]
    refine ⟨_, rfl, ?_⟩
    have h0 : 0 ≤ e.val := by scalar_tac
    have h1 : e.val < 2 ^ 63 := by scalar_tac
    simp only [IScalar.hcast_val_eq, UScalarTy.U64_numBits_eq]
    rw [Int.emod_eq_of_lt h0 (by omega)]
    omega
  · simp only [h, ite_false]
    have h0 : e.val < 0 := by scalar_tac
    have h1 : -2 ^ 63 ≤ e.val := by scalar_tac
    obtain ⟨i, hi, hi2⟩ := ok_of_spec (I64.add_spec (x := e) (y := 1#i64)
      (by scalar_tac) (by scalar_tac))
    have hi3 : i.val = e.val + 1 := by simpa using hi2
    obtain ⟨j, hj, hj2⟩ := neg_ok i (by rw [hi3]; omega)
    have hk : (IScalar.hcast .U64 j : U64).val = (-(e.val + 1)).toNat := by
      simp only [IScalar.hcast_val_eq, UScalarTy.U64_numBits_eq]
      rw [Int.emod_eq_of_lt (by omega) (by omega), hj2, hi3]
    obtain ⟨r, hr, hr2⟩ := ok_of_spec (U64.add_spec (x := (IScalar.hcast .U64 j : U64))
      (y := 1#u64) (by rw [hk]; scalar_tac))
    refine ⟨r, ?_, ?_⟩
    · simp only [hi, hj, bind_ok, lift]
      exact hr
    · have h2 : r.val = (IScalar.hcast .U64 j : U64).val + 1 := by simpa using hr2
      rw [h2, hk]
      omega

/-! ## The divisor of a step -/

/-- `step_plus_one` encloses `index + 1`, also where that overflows a `u64`. -/
public theorem step_plus_one_eq (hN : NumberDelivers codeOps read) (i : Usize) (bits : U32)
    (c : Context) :
    ∃ q, Reads codeOps read q ((i.val + 1 : Nat) : Rat) ∧
      numerical.elementary.step_plus_one i bits c = RealBall.from_rational q bits c := by
  unfold numerical.elementary.step_plus_one numerical.elementary.point
  simp only [lift, bind_ok]
  have hadd := U64.checked_add_bv_spec (UScalar.cast .U64 i : U64) 1#u64
  have hi := usize_lt i
  obtain ⟨n, hn, hn2⟩ : ∃ n, (match U64.checked_add (UScalar.cast .U64 i : U64) 1#u64 with
        | none => do
          let i1 ← numerical.elementary.natural core.num.U64.MAX
          Integer.increment i1
        | some value => numerical.elementary.natural value) = ok n ∧
      read n = ((i.val + 1 : Nat) : Int) := by
    cases h : U64.checked_add (UScalar.cast .U64 i : U64) 1#u64 with
    | none =>
      rw [h] at hadd
      obtain ⟨a, ha, ha2⟩ := hN.natural core.num.U64.MAX
      obtain ⟨b, hb, hb2⟩ := hN.increment a
      have ha' : numerical.elementary.natural core.num.U64.MAX = ok a := ha
      have hb' : Integer.increment a = ok b := hb
      refine ⟨b, by simp [ha', hb'], ?_⟩
      have h1 : (core.num.U64.MAX : U64).val = 2 ^ 64 - 1 := by rfl
      rw [hb2, ha2, h1]
      simp only [cast_usize] at hadd
      scalar_tac
    | some v =>
      rw [h] at hadd
      obtain ⟨a, ha, ha2⟩ := hN.natural v
      refine ⟨a, ha, ?_⟩
      simp only [cast_usize] at hadd
      have h1 := hadd.2.1
      simp at h1
      rw [ha2, h1]
  obtain ⟨y, hy, hy2⟩ := whole_reads hN n (i.val + 1) (by omega) hn2
  refine ⟨y, hy2, ?_⟩
  exact (congrArg (fun m => Std.bind m (fun n => Std.bind (numerical.elementary.whole n) fun r =>
    RealBall.from_rational r bits c)) hn).trans (by simp [hy])

/-- `step_odd` encloses `2 * index + 1`, also where that overflows a `u64`. -/
public theorem step_odd_eq (hN : NumberDelivers codeOps read) (i : Usize) (bits : U32)
    (c : Context) :
    ∃ q, Reads codeOps read q ((2 * i.val + 1 : Nat) : Rat) ∧
      numerical.elementary.step_odd i bits c = RealBall.from_rational q bits c := by
  unfold numerical.elementary.step_odd numerical.elementary.point
  simp only [lift, bind_ok]
  have hi := usize_lt i
  -- The path without machine integers is exact whenever it is taken.
  obtain ⟨a, ha, ha2⟩ := hN.natural (UScalar.cast .U64 i : U64)
  obtain ⟨b, hb, hb2⟩ := hN.shlBits a 1#usize
  obtain ⟨d, hd, hd2⟩ := hN.increment b
  have ha' : numerical.elementary.natural (UScalar.cast .U64 i : U64) = ok a := ha
  have hb' : Integer.shl_bits a 1#usize = ok b := hb
  have hd' : Integer.increment b = ok d := hd
  have slow : read d = ((2 * i.val + 1 : Nat) : Int) := by
    rw [hd2, hb2, ha2, cast_usize]
    simp
    ring
  have hmul := U64.checked_mul_bv_spec (UScalar.cast .U64 i : U64) 2#u64
  obtain ⟨n, hn, hn2⟩ : ∃ n, (match U64.checked_mul (UScalar.cast .U64 i : U64) 2#u64 with
        | none => do
          let i2 ← numerical.elementary.natural (UScalar.cast .U64 i : U64)
          let i3 ← Integer.shl_bits i2 1#usize
          Integer.increment i3
        | some twice =>
          match U64.checked_add twice 1#u64 with
          | none => do
            let i2 ← numerical.elementary.natural (UScalar.cast .U64 i : U64)
            let i3 ← Integer.shl_bits i2 1#usize
            Integer.increment i3
          | some value => numerical.elementary.natural value) = ok n ∧
      read n = ((2 * i.val + 1 : Nat) : Int) := by
    cases h : U64.checked_mul (UScalar.cast .U64 i : U64) 2#u64 with
    | none => exact ⟨d, by simp [ha', hb', hd'], slow⟩
    | some t =>
      rw [h] at hmul
      have hadd := U64.checked_add_bv_spec t 1#u64
      simp only
      cases h2 : U64.checked_add t 1#u64 with
      | none => exact ⟨d, by simp [ha', hb', hd'], slow⟩
      | some v =>
        rw [h2] at hadd
        obtain ⟨a, ha, ha2⟩ := hN.natural v
        refine ⟨a, ha, ?_⟩
        simp only [cast_usize] at hmul
        have h3 := hmul.2.1
        have h4 := hadd.2.1
        simp at h3 h4
        rw [ha2, h4, h3]
        push_cast
        ring
  obtain ⟨y, hy, hy2⟩ := whole_reads hN n (2 * i.val + 1) (by omega) hn2
  refine ⟨y, hy2, ?_⟩
  exact (congrArg (fun m => Std.bind m (fun n => Std.bind (numerical.elementary.whole n) fun r =>
    RealBall.from_rational r bits c)) hn).trans (by simp [hy])

/-! ## The remainder -/

/-- Proves `EncloseRefines`. -/
public theorem encloseRefines : EncloseRefines := by
  intro read hN hB sum tail bits c valid ht
  constructor
  · obtain ⟨⟨r, c1⟩, h, hP⟩ := hN.add sum.upper tail c
    have h' : Rational.add sum.upper tail c = ok (r, c1) := h
    refine ⟨(r, c1), h', ?_⟩
    unfold numerical.elementary.enclose remainderCode
    simp only [RealBall.impl.upper, RealBall.impl.lower, bind_ok, h', uncurry_apply_pair]
    cases r with
    | Err e => wrapsimp
    | Ok hi =>
      have hh := hP hi rfl valid.upper ht
      refine ⟨fun nn => ⟨?_, ?_⟩, ?_⟩
      · simp [Kalyx.Spec.Enclosures.Ball.enclose, Kalyx.Spec.Enclosures.Ball.add, ballOf,
          Kalyx.Spec.Enclosures.Remainder.ball, Kalyx.Spec.Enclosures.Remainder.lower]
        rfl
      · rw [hh.2]
        rfl
      · obtain ⟨⟨r2, c2⟩, h2, -⟩ := hB.fromBounds sum.lower hi bits c1
        have h2' : RealBall.from_bounds sum.lower hi bits c1 = ok (r2, c2) := h2
        refine ⟨_, h2', ?_⟩
        br
        rw [h2']
        cases r2 <;> rfl
  · obtain ⟨⟨r, c1⟩, h, hP⟩ := hN.subtract sum.lower tail c
    have h' : Rational.subtract sum.lower tail c = ok (r, c1) := h
    refine ⟨(r, c1), h', ?_⟩
    unfold numerical.elementary.enclose remainderCode numerical.elementary.widen
    simp only [RealBall.impl.upper, RealBall.impl.lower, bind_ok, h', uncurry_apply_pair]
    cases r with
    | Err e => wrapsimp
    | Ok lo =>
      have hl := hP lo rfl valid.lower ht
      obtain ⟨⟨r2, c2⟩, h2, hP2⟩ := hN.add sum.upper tail c1
      have h2' : Rational.add sum.upper tail c1 = ok (r2, c2) := h2
      refine ⟨_, h2', ?_⟩
      br
      simp only [h2', bind_ok, uncurry_apply_pair]
      cases r2 with
      | Err e => wrapsimp
      | Ok hi =>
        have hh := hP2 hi rfl valid.upper ht
        refine ⟨fun nn => ⟨?_, ?_⟩, ?_⟩
        · rw [hl.2]
          simp [Kalyx.Spec.Enclosures.Ball.enclose, Kalyx.Spec.Enclosures.Ball.add, ballOf,
            Kalyx.Spec.Enclosures.Remainder.ball, Kalyx.Spec.Enclosures.Remainder.lower,
            sub_eq_add_neg]
          rfl
        · rw [hh.2]
          rfl
        · obtain ⟨⟨r3, c3⟩, h3, -⟩ := hB.fromBounds lo hi bits c2
          have h3' : RealBall.from_bounds lo hi bits c2 = ok (r3, c3) := h3
          refine ⟨_, h3', ?_⟩
          br
          rw [h3']
          cases r3 <;> rfl

/-- If `enclose` returned an enclosure, it rounded the exact endpoints outward. -/
public theorem enclose_inverts (hN : NumberDelivers codeOps read) {sum b : RealBall}
    {tail : Rational} {rem : Kalyx.Spec.Enclosures.Remainder} {bits : U32} {c c1 : Context}
    (hs : ValidBall codeOps read sum) (ht : ValidRational codeOps read tail)
    (h : numerical.elementary.enclose sum tail (remainderCode rem) bits c = ok (.Ok b, c1)) :
    ∃ lo hi c2,
      Reads codeOps read lo
        (value codeOps read sum.lower + rem.lower (value codeOps read tail)) ∧
      Reads codeOps read hi (value codeOps read sum.upper + value codeOps read tail) ∧
      RealBall.from_bounds lo hi bits c2 = ok (.Ok b, c1) := by
  unfold numerical.elementary.enclose at h
  cases rem with
  | nonnegative =>
    simp only [remainderCode, RealBall.impl.upper, RealBall.impl.lower, bind_ok] at h
    obtain ⟨hi, c2, h1, h⟩ := try_ok h (by noerr)
    exact ⟨sum.lower, hi, c2, ⟨hs.lower, (add_zero _).symm⟩,
      yields_ok (hN.add sum.upper tail c) h1 hs.upper ht, h⟩
  | symmetric =>
    simp only [remainderCode, numerical.elementary.widen, RealBall.impl.upper,
      RealBall.impl.lower, bind_ok] at h
    obtain ⟨lo, c2, h1, h⟩ := try_ok h (by noerr)
    obtain ⟨hi, c3, h2, h⟩ := try_ok h (by noerr)
    have hl := yields_ok (hN.subtract sum.lower tail c) h1 hs.lower ht
    exact ⟨lo, hi, c3,
      ⟨hl.1, by rw [hl.2]; exact sub_eq_add_neg _ _⟩,
      yields_ok (hN.add sum.upper tail c2) h2 hs.upper ht, h⟩

/-- `enclose` returns, and a result is a valid enclosure. -/
public theorem enclose_returns (hN : NumberDelivers codeOps read) (hB : BallReturns codeOps read)
    (sum : RealBall) (tail : Rational) (rem : Kalyx.Spec.Enclosures.Remainder) (bits : U32)
    (c : Context) (hs : ValidBall codeOps read sum) (ht : ValidRational codeOps read tail) :
    ∃ r c1, numerical.elementary.enclose sum tail (remainderCode rem) bits c = ok (r, c1) ∧
      ∀ v, r = .Ok v → ValidBall codeOps read v := by
  have hret : Ret (numerical.elementary.enclose sum tail (remainderCode rem) bits c) := by
    have h := encloseRefines read hN hB sum tail bits c hs ht
    cases rem with
    | nonnegative => exact after_ret h.1 fun _ _ h => after_ret h.2 fun _ _ h => gives_ret h
    | symmetric =>
      exact after_ret h.2 fun _ _ h => after_ret h fun _ _ h => after_ret h.2 fun _ _ h =>
        gives_ret h
  obtain ⟨r, c1, h⟩ := hret
  refine ⟨r, c1, h, ?_⟩
  rintro v rfl
  obtain ⟨lo, hi, c2, hl, hh, h⟩ := enclose_inverts hN hs ht h
  exact yields_ok (hB.fromBounds lo hi bits c2) h hl.1 hh.1

/-! ## The comparison and the halving -/

/-- `above` in terms of what `compare` returned. -/
public theorem above_eq (hN : NumberDelivers codeOps read) (x b : Rational) (c : Context)
    (hx : ValidRational codeOps read x) (hb : ValidRational codeOps read b) :
    ∃ r c1, Rational.compare x b c = ok (r, c1) ∧
      numerical.elementary.above x b c =
        ok (match r with
          | .Ok _ => .Ok (decide (value codeOps read b < value codeOps read x))
          | .Err e => .Err e, c1) := by
  obtain ⟨⟨r, c1⟩, h, hP⟩ := hN.compare x b c
  refine ⟨r, c1, h, ?_⟩
  have h' : Rational.compare x b c = ok (r, c1) := h
  unfold numerical.elementary.above numerical.compare
  rw [h']
  cases r with
  | Err e => wrapsimp
  | Ok o =>
    have ho := hP o rfl hx hb
    subst ho
    br
    rcases lt_trichotomy (value codeOps read x) (value codeOps read b) with h1 | h1 | h1
    · simp [compare_lt_iff_lt.mpr h1, not_lt.mpr h1.le]
    · simp [h1]
    · simp [compare_gt_iff_gt.mpr h1, h1]

/-- One unfolding of the loop of `halve`, in terms of what `compare` returned. -/
public theorem halve_unfold (hN : NumberDelivers codeOps read) {half two y : Rational}
    (c : Context) (sq : U32) (hy : ValidRational codeOps read y)
    (hh : ValidRational codeOps read half) :
    ∃ r c1, Rational.compare y half c = ok (r, c1) ∧
      numerical.elementary.halve_loop c y half two sq =
        match r with
        | .Err e => ok (.Err e, c1)
        | .Ok _ =>
          if value codeOps read half < value codeOps read y then
            (do
              let (r1, c3) ← Rational.divide y two c1
              match r1 with
              | .Err e => ok (.Err e, c3)
              | .Ok v => do
                let s1 ← sq + 1#u32
                numerical.elementary.halve_loop c3 v half two s1)
          else ok (.Ok (y, sq), c1) := by
  obtain ⟨r, c1, h, h2⟩ := above_eq hN y half c hy hh
  refine ⟨r, c1, h, ?_⟩
  unfold numerical.elementary.halve_loop
  rw [loop]
  simp only
  unfold numerical.elementary.halve_loop.body
  rw [h2]
  cases r with
  | Err e => wrapsimp
  | Ok o =>
    br
    simp only [decide_eq_true_eq]
    split_ifs with hd
    · obtain ⟨⟨r1, c3⟩, hdiv, -⟩ := hN.divide y two c1
      have hdiv' : Rational.divide y two c1 = ok (r1, c3) := hdiv
      rw [hdiv']
      cases r1 with
      | Err e => wrapsimp
      | Ok v =>
        br
        cases sq + 1#u32 <;> simp
    · simp

/-- One round of `halve` above 1/2. -/
public theorem halving_step (hN : NumberDelivers codeOps read) {half two : Rational}
    (hh : Reads codeOps read half (1 / 2)) (ht : Reads codeOps read two 2) (v : Rat)
    (hv : 1 / 2 < v) (y : Rational) (hy : Reads codeOps read y v) (c : Context) (sq : U32)
    (next : Rational → Context → Chain (Prod Rational U32) error.Error)
    (hnext : ∀ z c3, Reads codeOps read z (v / 2) →
      next z c3 (do
        let s1 ← sq + 1#u32
        numerical.elementary.halve_loop c3 z half two s1)) :
    Halving half two y c next (numerical.elementary.halve_loop c y half two sq) := by
  obtain ⟨r, c1, h, h2⟩ := halve_unfold hN (two := two) c sq hy.1 hh.1
  refine ⟨(r, c1), h, ?_⟩
  cases r with
  | Err e => simpa [Done] using h2
  | Ok o =>
    have hlt : value codeOps read half < value codeOps read y := by
      rw [hh.2, hy.2]
      exact hv
    simp only [hlt, ite_true] at h2
    obtain ⟨⟨r1, c3⟩, hdiv, hD⟩ := hN.divide y two c1
    refine ⟨(r1, c3), hdiv, ?_⟩
    have hdiv' : Rational.divide y two c1 = ok (r1, c3) := hdiv
    rw [hdiv'] at h2
    cases r1 with
    | Err e => simpa [Done] using h2
    | Ok z =>
      have hz := (hD z rfl hy.1 ht.1).2
      rw [hy.2, ht.2] at hz
      have h3 := hnext z c3 hz
      simp only [bind_ok, uncurry_apply_pair] at h2
      change next z c3 _
      rw [h2]
      exact h3

/-- The loop of `halve` while a `u32` holds the count. -/
public theorem halve_rounds (hN : NumberDelivers codeOps read) {half two : Rational}
    (hh : Reads codeOps read half (1 / 2)) (ht : Reads codeOps read two 2) (a : Rat)
    (count : Nat) (hc : count < 2 ^ 32) (hle : a / 2 ^ count ≤ 1 / 2)
    (hlt : ∀ m, m < count → 1 / 2 < a / 2 ^ m) :
    ∀ (n s : Nat), s + n = count → ∀ sq : U32, sq.val = s → ∀ (y : Rational) (c : Context),
      Reads codeOps read y (a / 2 ^ s) →
      Rounds (Halving half two)
        (fun y c1 => After (Rational.compare y half c1) id fun _ c2 code =>
          value codeOps read y = a / 2 ^ count ∧
          ∃ squares : U32, squares.val = count ∧ Gives (y, squares) c2 code)
        n y c (numerical.elementary.halve_loop c y half two sq) := by
  intro n
  induction n with
  | zero =>
    intro s hs sq hsq y c hy
    obtain rfl : s = count := by omega
    obtain ⟨r, c1, h, h2⟩ := halve_unfold hN (two := two) c sq hy.1 hh.1
    refine ⟨(r, c1), h, ?_⟩
    cases r with
    | Err e => simpa [Done] using h2
    | Ok o =>
      have hn : ¬ value codeOps read half < value codeOps read y := by
        rw [hh.2, hy.2]
        exact not_lt.mpr hle
      simp only [hn, ite_false] at h2
      exact ⟨hy.2, sq, hsq, h2⟩
  | succ n ih =>
    intro s hs sq hsq y c hy
    refine halving_step hN hh ht (a / 2 ^ s) (hlt s (by omega)) y hy c sq _ ?_
    intro z c3 hz
    obtain ⟨s1, h1, h2⟩ := u32_succ sq (by omega)
    simp only [h1, bind_ok]
    refine ih (s + 1) (by omega) s1 (by omega) z c3 ?_
    rw [pow_succ, ← div_div]
    exact hz

/-- Past it, the count overflows after `2 ^ 32` rounds. -/
public theorem halve_overflows (hN : NumberDelivers codeOps read) {half two : Rational}
    (hh : Reads codeOps read half (1 / 2)) (ht : Reads codeOps read two 2) (a : Rat)
    (hlt : ∀ m, m < 2 ^ 32 → 1 / 2 < a / 2 ^ m) :
    ∀ (n s : Nat), s + (n + 1) = 2 ^ 32 → ∀ sq : U32, sq.val = s →
      ∀ (y : Rational) (c : Context), Reads codeOps read y (a / 2 ^ s) →
      Rounds (Halving half two) (fun _ _ => Overflows)
        (n + 1) y c (numerical.elementary.halve_loop c y half two sq) := by
  intro n
  induction n with
  | zero =>
    intro s hs sq hsq y c hy
    refine halving_step hN hh ht (a / 2 ^ s) (hlt s (by omega)) y hy c sq _ ?_
    intro z c3 hz
    have h1 := u32_succ_overflow sq (by omega)
    simp [Rounds, Overflows, h1]
  | succ n ih =>
    intro s hs sq hsq y c hy
    refine halving_step hN hh ht (a / 2 ^ s) (hlt s (by omega)) y hy c sq _ ?_
    intro z c3 hz
    obtain ⟨s1, h1, h2⟩ := u32_succ sq (by omega)
    simp only [h1, bind_ok]
    refine ih (s + 1) (by omega) s1 (by omega) z c3 ?_
    rw [pow_succ, ← div_div]
    exact hz

/-- `halve` is its loop from the absolute value. -/
public theorem halve_eq (hN : NumberDelivers codeOps read) (q : Rational)
    (hq : ValidRational codeOps read q) :
    ∃ x half two, Reads codeOps read x |value codeOps read q| ∧
      Reads codeOps read half (1 / 2) ∧ Reads codeOps read two 2 ∧
      ∀ c, numerical.elementary.halve q c =
        numerical.elementary.halve_loop c x half two 0#u32 := by
  obtain ⟨x, hx, hx2⟩ := hN.absUnchecked q
  obtain ⟨half, hh, hh2⟩ := hN.half
  obtain ⟨two, ht, ht2⟩ := hN.integer 2#i64
  refine ⟨x, half, two, hx2 hq, hh2, by simpa using ht2, fun c => ?_⟩
  have h1 : Rational.abs_unchecked q = ok x := hx
  have h2 : numerical.elementary.half = ok half := hh
  have h3 : numerical.elementary.integer 2#i64 = ok two := ht
  unfold numerical.elementary.halve
  simp only [h1, h2, h3, bind_ok]

/-- The part of `ReductionLoopsRefine` about `halve`. -/
public theorem halve_part (hN : NumberDelivers codeOps read) (q : Rational) (c : Context)
    (hq : ValidRational codeOps read q) :
    ∃ (count : Nat) (x half two : Rational),
      Reads codeOps read x |value codeOps read q| ∧ Reads codeOps read half (1 / 2) ∧
      Reads codeOps read two 2 ∧
      |value codeOps read q| / 2 ^ count ≤ 1 / 2 ∧
      (∀ m, m < count → 1 / 2 < |value codeOps read q| / 2 ^ m) ∧
      (|value codeOps read q| < 2 ^ 64 → count ≤ 65) ∧
      (count < 2 ^ 32 →
        Rounds (Halving half two)
          (fun y c1 => After (Rational.compare y half c1) id fun _ c2 code =>
            value codeOps read y = |value codeOps read q| / 2 ^ count ∧
            ∃ squares : U32, squares.val = count ∧ Gives (y, squares) c2 code)
          count x c (numerical.elementary.halve q c)) ∧
      (2 ^ 32 ≤ count →
        Rounds (Halving half two) (fun _ _ => Overflows) (2 ^ 32) x c
          (numerical.elementary.halve q c)) := by
  obtain ⟨x, half, two, hx, hh, ht, he⟩ := halve_eq hN q hq
  set a := |value codeOps read q| with ha
  have hex : ∃ n : Nat, a / 2 ^ n ≤ 1 / 2 := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * a) (by norm_num : (1 : Rat) < 2)
    refine ⟨n, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    linarith
  classical
  refine ⟨Nat.find hex, x, half, two, hx, hh, ht, Nat.find_spec hex,
    fun m hm => not_le.mp (Nat.find_min hex hm), ?_, ?_, ?_⟩
  · intro hs
    refine Nat.find_min' hex ?_
    rw [div_le_iff₀ (by positivity)]
    norm_num at hs ⊢
    linarith
  · intro hc
    rw [he c]
    exact halve_rounds hN hh ht a _ hc (Nat.find_spec hex)
      (fun m hm => not_le.mp (Nat.find_min hex hm)) _ 0 (by omega) 0#u32 (by simp) x c
      (by simpa using hx)
  · intro hc
    rw [he c]
    exact halve_overflows hN hh ht a (fun m hm => not_le.mp (Nat.find_min hex (by omega)))
      (2 ^ 32 - 1) 0 (by norm_num) 0#u32 (by simp) x c (by simpa using hx)

/-- For an argument within the limits of a context, `halve` returns, and a result is
the absolute value halved as often as the count says, and at most 1/2. -/
public theorem halve_returns (hN : NumberDelivers codeOps read) (q : Rational) (c : Context)
    (hq : ValidRational codeOps read q) (hlim : |value codeOps read q| < 2 ^ 64) :
    ∃ r c1, numerical.elementary.halve q c = ok (r, c1) ∧ ∀ v, r = .Ok v →
      Reads codeOps read v.1 (|value codeOps read q| / 2 ^ v.2.val) ∧
        value codeOps read v.1 ≤ 1 / 2 := by
  obtain ⟨count, x, half, two, hx, hh, ht, hle, -, h1, h2, -⟩ := halve_part hN q c hq
  have h := h2 (lt_of_le_of_lt (h1 hlim) (by norm_num))
  refine rounds_ret (V := fun k y => Reads codeOps read y (|value codeOps read q| / 2 ^ k))
    (P := fun v => Reads codeOps read v.1 (|value codeOps read q| / 2 ^ v.2.val) ∧
      value codeOps read v.1 ≤ 1 / 2)
    (count := count) ?_ ?_ count 0 x c _ (by omega) (by simpa using hx) h
  · rintro k a c rest code hv ⟨⟨r, c1⟩, -, h⟩
    cases r with
    | Err e => exact .inl ⟨_, _, h⟩
    | Ok o =>
      obtain ⟨⟨r, c2⟩, h3, h⟩ := h
      cases r with
      | Err e => exact .inl ⟨_, _, h⟩
      | Ok z =>
        refine .inr ⟨z, c2, ?_, h⟩
        have h4 := (yields_ok (hN.divide a two c1) h3 hv.1 ht.1).2
        rw [hv.2, ht.2, div_div, ← pow_succ] at h4
        exact h4
  · rintro a c code hv ⟨⟨r, c1⟩, -, h⟩
    cases r with
    | Err e => exact ⟨_, _, h, by rintro v ⟨⟩⟩
    | Ok o =>
      obtain ⟨-, s, hs, hd⟩ := h
      subst hs
      refine ⟨_, _, hd, ?_⟩
      rintro _ ⟨⟩
      exact ⟨hv, hv.2.le.trans hle⟩

/-! ## The repeated squaring -/

/-- The loop of `square_repeatedly` with `n` squares left. -/
public theorem square_part (hB : BallReturns codeOps read) (squares bits : U32) :
    ∀ (n : Nat) (d : U32), d.val + n = squares.val → ∀ (b : RealBall) (c : Context),
      Rounds (fun x c1 next => After (RealBall.square x bits c1) id next) Gives n b c
        (numerical.elementary.square_repeatedly_loop b squares bits c d) := by
  intro n
  induction n with
  | zero =>
    intro d hd b c
    have hn : ¬ d < squares := by scalar_tac
    unfold numerical.elementary.square_repeatedly_loop
    rw [loop]
    simp [numerical.elementary.square_repeatedly_loop.body, hn, Rounds, Gives, Done]
  | succ n ih =>
    intro d hd b c
    have hlt : d < squares := by scalar_tac
    obtain ⟨⟨r, c1⟩, h, -⟩ := hB.square b bits c
    have h' : RealBall.square b bits c = ok (r, c1) := h
    refine ⟨(r, c1), h', ?_⟩
    have hun : numerical.elementary.square_repeatedly_loop b squares bits c d =
        match r with
        | .Err e => ok (.Err e, c1)
        | .Ok v => (do
          let d2 ← d + 1#u32
          numerical.elementary.square_repeatedly_loop v squares bits c1 d2) := by
      unfold numerical.elementary.square_repeatedly_loop
      rw [loop]
      simp only
      unfold numerical.elementary.square_repeatedly_loop.body
      simp only [hlt, ite_true, h', bind_ok, uncurry_apply_pair]
      cases r with
      | Err e => wrapsimp
      | Ok v =>
        br
        cases d + 1#u32 <;> simp
    cases r with
    | Err e => simpa [Done] using hun
    | Ok v =>
      obtain ⟨d2, h1, h2⟩ := u32_succ d (by scalar_tac)
      change Rounds _ _ n v c1 _
      rw [hun]
      simp only [h1, bind_ok]
      exact ih d2 (by omega) v c1

/-- `square_repeatedly` returns. A property of a round that every square passes on to
the next one holds of a result, at the number of squares. -/
public theorem squares_return (hB : BallReturns codeOps read) {P : Nat → RealBall → Prop}
    (bits : U32) (hstep : ∀ n b c b' c', P n b → RealBall.square b bits c = ok (.Ok b', c') →
      P (n + 1) b') (squares : U32) (b : RealBall) (c : Context) (h0 : P 0 b) :
    ∃ r c1, numerical.elementary.square_repeatedly b squares bits c = ok (r, c1) ∧
      ∀ v, r = .Ok v → P squares.val v := by
  refine rounds_ret (V := P) (P := P squares.val) (count := squares.val) ?_ ?_
    squares.val 0 b c _ (by omega) h0 (square_part hB squares bits squares.val 0#u32 (by simp) b c)
  · rintro k a c rest code hv ⟨⟨r, c1⟩, h3, h⟩
    cases r with
    | Err e => exact .inl ⟨_, _, h⟩
    | Ok z => exact .inr ⟨z, c1, hstep _ _ _ _ _ hv h3, h⟩
  · intro a c code hv h
    exact ⟨_, _, h, by rintro _ ⟨⟩; exact hv⟩

/-- Proves `ReductionLoopsRefine`. -/
public theorem reductionLoopsRefine : ReductionLoopsRefine := by
  intro read hN hB
  refine ⟨fun x b c hx hb => ?_, fun q c hq => halve_part hN q c hq,
    fun b squares bits c => square_part hB squares bits _ 0#u32 (by simp) b c⟩
  obtain ⟨r, c1, h, h2⟩ := above_eq hN x b c hx hb
  refine ⟨(r, c1), h, ?_⟩
  cases r <;> simp [h2, Gives, Done]

/-! ## The amount past the limit of the exponential -/

/-- The end of `exp_point` above the limit: the amount that the code computes is the
one that the specification requires. -/
public theorem oversized_amount (hN : NumberDelivers codeOps read) (q : Rational) (limit : U64)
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
  have hn : (0 : Int) < read q.numerator := by
    rw [hv] at hvpos
    exact_mod_cast (div_pos_iff_of_pos_right hd').mp hvpos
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

end Kalyx.Proofs.SeriesKernels.Reductions
