module

public import Kalyx.Statements.ContextBudgetCore.Refinement
import Mathlib.Util.CountHeartbeats
import all Aeneas.Std.Scalar.SaturatingOps

/-!
# Accounting core of the request context: proofs, the steps below a charge

One theorem for each of `ReadingsRefine`, `ErrorConstructorsRefine`,
`StorageArithmeticRefines`, `AccessorsRefine`, `OverrunBoundRefines` and `DeadlineRefines`,
whose type is exactly that statement. What a function does is proved in the theorem about it
or in its `where`, but for `Error::cancelled`, `Error::deadline_exceeded` and `Limits::get`:
`error_cancelled_meets`, `error_deadline_exceeded_meets` and `limits_get_eq` prove it, and
the theorems use them.

Most of the public lemmas are for the other proof modules of this target. They speak of
- the calls that a body makes one after another, those of the operator `?` among them, and
  `Meets`, which joins what a call returns with when it returns;
- the reading of the clock, which returns under `Observable`;
- machine words and the numbers that they stand for;
- the functions of this module, where other proofs need more than the statements say: what a
  call returns without the premises, that a call returns when only its own reading does, and
  the word that `Limits::get` reads.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.ContextBudgetCore.Basics

open Aeneas Aeneas.Std Result
open KalyxGen.ContextBudgetCore
open Kalyx.Spec.Context
open Kalyx.Statements.ContextBudgetCore

/-! ## Calls -/

public theorem bind_of_ok {A B : Type} {x : Result A} {a : A} (h : x = ok a)
    (f : A -> Result B) : Std.bind x f = f a := by
  rw [h, Std.bind_ok]

public theorem bind_eq_ok {A B : Type} {x : Result A} {f : A -> Result B} {b : B}
    (h : Std.bind x f = ok b) : exists a, x = ok a /\ f a = ok b := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

public theorem lift_bind {A B : Type} (a : A) (f : A -> Result B) :
    Std.bind (lift a) f = f a := by
  rw [lift, Std.bind_ok]

/-! What the two calls that the operator `?` of the code makes return. -/

public theorem branch_ok {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (E := E) (.Ok v) = ok (.Continue v) := rfl

public theorem branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (T := T) (.Err e) = ok (.Break (.Err e)) := rfl

public theorem residual_same {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-! ## What a call returns, and when -/

/-- Every value that `call` returns is as `P` says, and `call` returns if `pre` holds. -/
@[expose] public def Meets {A : Type} (P : A -> Prop) (pre : Prop) (call : Result A) : Prop :=
  (forall a, call = ok a -> P a) /\ (pre -> Returns call)

public theorem Meets.holds {A : Type} {P : A -> Prop} {pre : Prop} {call : Result A}
    (m : Meets P pre call) (h : pre) : exists a, call = ok a /\ P a := by
  obtain ⟨a, ha⟩ := m.2 h
  exact ⟨a, ha, m.1 a ha⟩

public theorem meets_call {A : Type} {pre : Prop} {call : Result A} (h : pre -> Returns call) :
    Meets (fun a => call = ok a) pre call :=
  ⟨fun _ ha => ha, h⟩

public theorem meets_ok {A : Type} {P : A -> Prop} {pre : Prop} {a : A} (h : P a) :
    Meets P pre (ok a) := by
  refine ⟨fun b hb => ?_, fun _ => ⟨a, rfl⟩⟩
  cases Result.ok_injective hb
  exact h

public theorem meets_bind {A B : Type} {P : A -> Prop} {Q : B -> Prop} {pre first : Prop}
    {x : Result A} {f : A -> Result B} (hx : Meets P first x) (hp : pre -> first)
    (hf : forall a, P a -> Meets Q pre (f a)) : Meets Q pre (Std.bind x f) := by
  refine ⟨fun b h => ?_, fun h => ?_⟩
  · obtain ⟨a, ha, hb⟩ := bind_eq_ok h
    exact (hf a (hx.1 a ha)).1 b hb
  · obtain ⟨a, ha, hP⟩ := hx.holds (hp h)
    rw [bind_of_ok ha]
    exact (hf a hP).2 h

/-- A call that builds the error of `f` and returns it. -/
public theorem meets_err {A : Type} {P : core.result.Result A Err -> Prop}
    {span : Option error.Span} {f : Failure} {call : Result Err}
    (hc : Meets (fun e => Reports span e f) Reportable call)
    (hP : forall e, Reports span e f -> P (.Err e)) :
    Meets P (ReportableOnFailure (some f)) (Std.bind call fun e => ok (.Err e)) :=
  meets_bind hc (fun h => h (Option.some_ne_none f)) fun e he => meets_ok (hP e he)

/-! ## Words -/

public theorem counterMax_eq : counterMax = 18446744073709551615 := by norm_num [counterMax]

public theorem max_val : (core.num.U64.MAX).val = counterMax := by
  rw [counterMax_eq]; rfl

public theorem u64_le (x : U64) : x.val <= counterMax := by
  have h := UScalar.hBounds x
  simp only [UScalarTy.numBits] at h
  rw [counterMax_eq]; omega

public theorem checked_add_cases (x y : U64) :
    (exists z, U64.checked_add x y = some z /\ z.val = x.val + y.val /\
      x.val + y.val <= counterMax) \/
    (U64.checked_add x y = none /\ counterMax < x.val + y.val) := by
  have h := U64.checked_add_bv_spec x y
  have hm : U64.max = counterMax := by rw [U64.max_eq, counterMax_eq]
  rw [hm] at h
  cases hc : U64.checked_add x y with
  | none => rw [hc] at h; exact Or.inr ⟨rfl, h⟩
  | some z => rw [hc] at h; exact Or.inl ⟨z, rfl, h.2.1, h.1⟩

private theorem saturating_add_val (x y : U64) :
    (core.num.U64.saturating_add x y).val = min (x.val + y.val) counterMax := by
  have hm : UScalar.max .U64 = counterMax := by
    rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq, counterMax_eq]
  show (BitVec.ofNat _ (Min.min (UScalar.max .U64) (x.val + y.val))).toNat = _
  rw [BitVec.toNat_ofNat, hm, Nat.min_comm, Nat.mod_eq_of_lt]
  simp only [UScalarTy.numBits]
  have : min (x.val + y.val) counterMax <= counterMax := Nat.min_le_right ..
  rw [counterMax_eq] at *
  omega

private theorem saturating_sub_val (x y : U64) :
    (core.num.U64.saturating_sub x y).val = x.val - y.val := by
  show (BitVec.ofNat _ (Max.max 0 (x.val - y.val))).toNat = _
  have h := UScalar.hBounds x
  rw [BitVec.toNat_ofNat, Nat.zero_max, Nat.mod_eq_of_lt (by omega)]

private theorem u64_sub {x y : U64} (h : y.val <= x.val) :
    ReturnsAs (fun n : U64 => n.val) (x - y) (x.val - y.val) := by
  have hs := U64.sub_spec (x := x) (y := y) h
  cases hr : x - y with
  | ret z => rw [hr] at hs; exact ⟨z, rfl, ((WP.spec_ok _).mp hs).1⟩
  | vis e k => rw [hr] at hs; exact absurd hs (by simp)
  | div => rw [hr] at hs; exact absurd hs (by simp)

private theorem u64_mul {x y : U64} (h : x.val * y.val <= counterMax) :
    ReturnsAs (fun n : U64 => n.val) (x * y) (x.val * y.val) := by
  have hm : x.val * y.val <= U64.max := by rw [U64.max_eq, ← counterMax_eq]; exact h
  have hs := U64.mul_spec (x := x) (y := y) hm
  cases hr : x * y with
  | ret z =>
    rw [hr] at hs
    have hv := (WP.spec_ok _).mp hs
    exact ⟨z, rfl, hv⟩
  | vis e k => rw [hr] at hs; exact absurd hs (by simp)
  | div => rw [hr] at hs; exact absurd hs (by simp)

/-- The choice of the smaller of two words, as `lower` and `check_width_at` make it. -/
public theorem smaller_returns (x y : U64) :
    ReturnsAs (fun n : U64 => n.val) (if x < y then ok x else ok y) (min x.val y.val) := by
  by_cases h : x < y
  · have h1 : x.val < y.val := (UScalar.lt_equiv _ _).mp h
    rw [ite_eq_left h]
    exact ⟨x, rfl, (Nat.min_eq_left (Nat.le_of_lt h1)).symm⟩
  · have h1 : Not (x.val < y.val) := mt (UScalar.lt_equiv _ _).mpr h
    rw [ite_eq_right h]
    exact ⟨y, rfl, (Nat.min_eq_right (Nat.not_lt.mp h1)).symm⟩

/-! ## The observer -/

public theorem read_clock_returns (hR : Observable) (clock : ClockHandle) :
    Returns (readClock clock) := by
  obtain ⟨time, next, h⟩ := hR.1 clock
  exact ⟨_, h⟩

private theorem poll_probe_returns (hR : Observable) (probe : ProbeHandle) :
    Returns (pollProbe probe) := by
  obtain ⟨answer, next, h⟩ := hR.2 probe
  exact ⟨_, h⟩

/-- Proves `ReadingsRefine`. -/
public theorem readingsRefine : ReadingsRefine := by
  intro hR
  refine ⟨fun b => ?_, fun b deadline => ?_, fun b => ?_⟩
  · obtain ⟨_, h, answer, probe, hp, rfl⟩ :=
      (cancelled_meets b).holds (poll_probe_returns hR b.probe)
    exact ⟨answer, probe, hp, h⟩
  · obtain ⟨_, h, time, clock, hk, rfl⟩ :=
      (reached_meets b deadline).holds (read_clock_returns hR b.clock)
    exact ⟨time, clock, hk, h⟩
  · obtain ⟨_, h, time, clock, hk, rfl⟩ :=
      (now_meets b).holds (read_clock_returns hR b.clock)
    exact ⟨time, clock, hk, h⟩
where
  cancelled_meets (b : Observer) :
      Meets (fun x => exists answer probe, pollProbe b.probe = ok (answer, probe) /\
          x = (answer, { b with probe := probe }))
        (Returns (pollProbe b.probe)) (context.observer.Observer.cancelled b) := by
    unfold context.observer.Observer.cancelled
    refine meets_bind (meets_call id) id ?_
    rintro ⟨answer, probe⟩ h
    rw [uncurry_apply_pair]
    exact meets_ok ⟨answer, probe, h, rfl⟩
  reached_meets (b : Observer) (deadline : U64) :
      Meets (fun x => exists time clock, readClock b.clock = ok (time, clock) /\
          x = (decide (deadline.val <= time.val), { b with clock := clock }))
        (Returns (readClock b.clock)) (context.observer.Observer.reached b deadline) := by
    unfold context.observer.Observer.reached
    refine meets_bind (meets_call id) id ?_
    rintro ⟨time, clock⟩ h
    rw [uncurry_apply_pair]
    exact meets_ok ⟨time, clock, h, rfl⟩
  now_meets (b : Observer) :
      Meets (fun x => exists time clock, readClock b.clock = ok (time, clock) /\
          x = (time, { b with clock := clock }))
        (Returns (readClock b.clock)) (context.observer.Observer.now b) := by
    unfold context.observer.Observer.now
    refine meets_bind (meets_call id) id ?_
    rintro ⟨time, clock⟩ h
    rw [uncurry_apply_pair]
    exact meets_ok ⟨time, clock, h, rfl⟩

public theorem observer_cancelled_meets (b : Observer) :
    Meets (fun x => exists answer probe, pollProbe b.probe = ok (answer, probe) /\
        x = (answer, { b with probe := probe }))
      (Returns (pollProbe b.probe)) (context.observer.Observer.cancelled b) :=
  readingsRefine.cancelled_meets b

public theorem observer_reached_meets (b : Observer) (deadline : U64) :
    Meets (fun x => exists time clock, readClock b.clock = ok (time, clock) /\
        x = (decide (deadline.val <= time.val), { b with clock := clock }))
      (Returns (readClock b.clock)) (context.observer.Observer.reached b deadline) :=
  readingsRefine.reached_meets b deadline

/-! ## The errors -/

private theorem empty_frames : (Std.Array.to_slice (Std.Array.empty error.CauseFrame :
    Array error.CauseFrame 0#usize)).val = [] := by
  rw [Array.val_to_slice]; rfl

public theorem error_cancelled_meets (span : Option error.Span) :
    Meets (fun e => Reports span e .cancelled) Reportable (error.Error.cancelled span) := by
  unfold error.Error.cancelled
  refine meets_bind (meets_call fun hT : Reportable => hT.1 _) id fun _ _ => ?_
  rw [lift_bind]
  exact meets_ok ⟨rfl, rfl, empty_frames⟩

public theorem error_deadline_exceeded_meets (span : Option error.Span) :
    Meets (fun e => Reports span e .deadlineExceeded) Reportable
      (error.Error.deadline_exceeded span) := by
  unfold error.Error.deadline_exceeded
  refine meets_bind (meets_call fun hT : Reportable => hT.1 _) id fun _ _ => ?_
  rw [lift_bind]
  exact meets_ok ⟨rfl, rfl, empty_frames⟩

/-- Proves `ErrorConstructorsRefine`. -/
public theorem errorConstructorsRefine : ErrorConstructorsRefine :=
  ⟨fun _ _ _ _ => rfl, fun _ => rfl, fun hT =>
    ⟨fun span => (error_cancelled_meets span).holds hT,
      fun span => (error_deadline_exceeded_meets span).holds hT,
      fun exceeded span => (resource_limit_meets exceeded span).holds hT,
      fun field allowed amount span => (field_exceeded_meets field allowed amount span).holds hT,
      fun measure allowed amount scope span =>
        (retained_exceeded_meets measure allowed amount scope span).holds hT⟩⟩
where
  resource_limit_meets (exceeded : error.LimitExceeded) (span : Option error.Span) :
      Meets (fun e => Reports span e (exceededOf exceeded)) Reportable
        (error.Error.resource_limit exceeded span) := by
    unfold error.Error.resource_limit error.LimitExceeded.impl.id
    rw [Std.bind_ok]
    refine meets_bind (meets_call fun hT : Reportable => hT.2 _) id fun _ _ => ?_
    rw [lift_bind]
    exact meets_ok ⟨rfl, rfl, empty_frames⟩
  field_exceeded_meets (field : error.LimitField) (allowed : U64) (amount : error.LimitAmount)
      (span : Option error.Span) :
      Meets (fun e => Reports span e
          (fieldExceeded (limitFieldOf field) allowed.val (limitAmountOf amount)))
        Reportable (context.field_exceeded field allowed amount span) := by
    unfold context.field_exceeded error.LimitExceeded.new
    rw [Std.bind_ok]
    exact resource_limit_meets _ span
  retained_exceeded_meets (measure : context.Retained) (allowed : U64)
      (amount : error.LimitAmount) (scope : error.LimitScope) (span : Option error.Span) :
      Meets (fun e => Reports span e (retainedExceeded (measuresBytes measure) allowed.val
          (limitAmountOf amount) (limitScopeOf scope)))
        Reportable (context.retained_exceeded measure allowed amount scope span) := by
    unfold context.retained_exceeded error.LimitExceeded.new
    cases measure with
    | Nodes => rw [Std.bind_ok, Std.bind_ok]; exact resource_limit_meets _ span
    | StorageBytes => rw [Std.bind_ok, Std.bind_ok]; exact resource_limit_meets _ span

public theorem resource_limit_meets (exceeded : error.LimitExceeded)
    (span : Option error.Span) :
    Meets (fun e => Reports span e (exceededOf exceeded)) Reportable
      (error.Error.resource_limit exceeded span) :=
  errorConstructorsRefine.resource_limit_meets exceeded span

public theorem field_exceeded_meets (field : error.LimitField) (allowed : U64)
    (amount : error.LimitAmount) (span : Option error.Span) :
    Meets (fun e => Reports span e
        (fieldExceeded (limitFieldOf field) allowed.val (limitAmountOf amount)))
      Reportable (context.field_exceeded field allowed amount span) :=
  errorConstructorsRefine.field_exceeded_meets field allowed amount span

public theorem retained_exceeded_meets (measure : context.Retained) (allowed : U64)
    (amount : error.LimitAmount) (scope : error.LimitScope) (span : Option error.Span) :
    Meets (fun e => Reports span e (retainedExceeded (measuresBytes measure) allowed.val
        (limitAmountOf amount) (limitScopeOf scope)))
      Reportable (context.retained_exceeded measure allowed amount scope span) :=
  errorConstructorsRefine.retained_exceeded_meets measure allowed amount scope span

/-! ## Storage costs -/

/-- Proves `StorageArithmeticRefines`. -/
public theorem storageArithmeticRefines : StorageArithmeticRefines :=
  ⟨fun _ _ => rfl, fun a b => ⟨saturating_add_returns a b, saturating_sub_returns a b,
    lower_returns a b, eq_eq a b⟩⟩
where
  saturating_add_returns (a b : context.storage.Storage) :
      ReturnsAs storageOf (context.storage.Storage.saturating_add a b)
        ((storageOf a).satAdd (storageOf b)) := by
    refine ⟨{ nodes := core.num.U64.saturating_add a.nodes b.nodes
              bytes := core.num.U64.saturating_add a.bytes b.bytes }, ?_, ?_⟩
    · simp only [context.storage.Storage.saturating_add, lift, Std.bind_ok]
    · simp only [storageOf, Storage.satAdd, saturating_add_val]
  saturating_sub_returns (a b : context.storage.Storage) :
      ReturnsAs storageOf (context.storage.Storage.saturating_sub a b)
        ((storageOf a).satSub (storageOf b)) := by
    refine ⟨{ nodes := core.num.U64.saturating_sub a.nodes b.nodes
              bytes := core.num.U64.saturating_sub a.bytes b.bytes }, ?_, ?_⟩
    · simp only [context.storage.Storage.saturating_sub, lift, Std.bind_ok]
    · simp only [storageOf, Storage.satSub, saturating_sub_val]
  lower_returns (a b : context.storage.Storage) :
      ReturnsAs storageOf (context.lower a b) ((storageOf a).lower (storageOf b)) := by
    obtain ⟨n, hn, hnv⟩ := smaller_returns a.nodes b.nodes
    obtain ⟨m, hm, hmv⟩ := smaller_returns a.bytes b.bytes
    have hnv : n.val = min a.nodes.val b.nodes.val := hnv
    have hmv : m.val = min a.bytes.val b.bytes.val := hmv
    refine ⟨{ nodes := n, bytes := m }, ?_, ?_⟩
    · unfold context.lower context.storage.Storage.new
      rw [hn, Std.bind_ok, hm, Std.bind_ok]
    · simp only [storageOf, Storage.lower, hnv, hmv]
  eq_eq (a b : context.storage.Storage) :
      context.storage.Storage.Insts.CoreCmpPartialEqStorage.eq a b =
        ok (decide (storageOf a = storageOf b)) := by
    unfold context.storage.Storage.Insts.CoreCmpPartialEqStorage.eq
    by_cases hn : a.nodes = b.nodes
    · rw [ite_eq_left hn]
      refine congrArg ok (decide_eq_decide.mpr ⟨fun hb => ?_, fun h => ?_⟩)
      · simp only [storageOf, hn, hb]
      · exact UScalar.eq_of_val_eq (congrArg Storage.bytes h)
    · rw [ite_eq_right hn]
      refine congrArg ok (decide_eq_false fun h => hn ?_).symm
      exact UScalar.eq_of_val_eq (congrArg Storage.nodes h)

/-! ## The readers -/

/-- The word that `Limits::get` reads. -/
@[expose] public def limitAt (limits : context.limits.Limits) : error.LimitField -> U64
  | .Work => limits.max_work
  | .InputBytes => limits.max_input_bytes
  | .OutputBytes => limits.max_output_bytes
  | .Depth => limits.max_depth
  | .Nodes => limits.max_nodes
  | .StorageBytes => limits.max_storage_bytes
  | .IntegerBits => limits.max_integer_bits
  | .Exponent => limits.max_exponent
  | .Frames => limits.max_frames

public theorem limits_get_eq (limits : context.limits.Limits) (field : error.LimitField) :
    context.limits.Limits.get limits field = ok (limitAt limits field) := by
  cases field <;> rfl

/-- Proves `AccessorsRefine`. -/
public theorem accessorsRefine : AccessorsRefine :=
  ⟨fun _ => rfl, fun c => ⟨rfl, rfl, rfl,
      (storageArithmeticRefines.2 c.frames_total c.temporaries).1⟩,
    fun limits field => ⟨_, limits_get_eq limits field, by cases field <;> rfl⟩⟩

/-! ## The overrun bound -/

/-- Proves `OverrunBoundRefines`. -/
public theorem overrunBoundRefines : OverrunBoundRefines :=
  ⟨poll_window_val, large_charge_val, overrun_bound_returns⟩
where
  poll_window_val : context.POLL_WINDOW.val = pollWindow := by
    simp [context.POLL_WINDOW, pollWindow]
  large_charge_val : context.LARGE_CHARGE.val = largeCharge := by
    simp [context.LARGE_CHARGE, largeCharge]
  small_overrun_returns :
      ReturnsAs (fun n : U64 => n.val) context.SMALL_OVERRUN smallOverrun := by
    have h1 : (1#u64 : U64).val = 1 := by simp
    have hc : (UScalar.cast .U64 context.POLL_WINDOW).val = pollWindow :=
      (U32.cast_U64_val_eq _).trans poll_window_val
    obtain ⟨y, hy, hyv⟩ := u64_sub (x := context.LARGE_CHARGE) (y := 1#u64)
      (by rw [large_charge_val, h1]; decide)
    have hyv : y.val = largeCharge - 1 := by rw [← large_charge_val, ← h1]; exact hyv
    obtain ⟨z, hz, hzv⟩ := u64_mul (x := UScalar.cast .U64 context.POLL_WINDOW) (y := y)
      (by rw [hc, hyv, counterMax_eq]; norm_num [pollWindow, largeCharge])
    rw [hc, hyv] at hzv
    refine ⟨z, ?_, hzv⟩
    simp only [context.SMALL_OVERRUN, lift, Std.bind_ok, hy, hz]
  overrun_bound_returns (lastLarge : U64) :
      ReturnsAs (fun n : U64 => n.val) (context.overrun_bound lastLarge)
        (overrunBound lastLarge.val) := by
    obtain ⟨z, hz, hv⟩ := small_overrun_returns
    have hv : z.val = smallOverrun := hv
    unfold context.overrun_bound overrunBound
    rw [hz, Std.bind_ok, ← hv]
    by_cases h : lastLarge > z
    · have h1 : lastLarge.val > z.val := (UScalar.lt_equiv _ _).mp h
      rw [ite_eq_left h, ite_eq_left h1]
      exact ⟨lastLarge, rfl, rfl⟩
    · have h1 : Not (lastLarge.val > z.val) := mt (UScalar.lt_equiv _ _).mpr h
      rw [ite_eq_right h, ite_eq_right h1]
      exact ⟨z, rfl, rfl⟩

/-! ## The deadline -/

private theorem forgets_expiry (c : Ctx) (due : U64) :
    coreOf { c with deadline := some due, credit := 0#u32, expired := false } =
      (coreOf c).withDeadline := by
  have h0 : (0#u32 : U32).val = 0 := by simp
  exact congrArg (fun n => ({ coreOf c with
    hasDeadline := true, expired := false, credit := n } : CoreState)) h0

/-- Proves `DeadlineRefines`. -/
public theorem deadlineRefines : DeadlineRefines :=
  ⟨with_deadline_returns, fun c nanos => (with_timeout_meets c nanos).1,
    fun hR c nanos => (with_timeout_meets c nanos).2 (read_clock_returns hR _)⟩
where
  with_deadline_returns (c : Ctx) (due : U64) :
      exists c', context.Context.with_deadline c due = ok c' /\
        coreOf c' = (coreOf c).withDeadline /\
        c' = { c with deadline := some due, credit := c'.credit, expired := c'.expired } :=
    ⟨{ c with deadline := some due, credit := 0#u32, expired := false }, rfl,
      forgets_expiry c due, rfl⟩
  with_timeout_meets (c : Ctx) (nanos : U64) :
      Meets (fun c' => exists time clock due,
          readClock c.observer.clock = ok (time, clock) /\
          due.val = CoreState.timeoutDeadline time.val nanos.val /\
          coreOf c' = (coreOf c).withTimeout /\
          c' = { c with
            deadline := some due, credit := c'.credit, expired := c'.expired,
            observer := { c.observer with clock := clock } })
        (Returns (readClock c.observer.clock)) (context.Context.with_timeout c nanos) := by
    unfold context.Context.with_timeout context.Context.with_deadline
    refine meets_bind (readingsRefine.now_meets c.observer) id ?_
    rintro _ ⟨time, clock, hk, rfl⟩
    rw [uncurry_apply_pair, lift_bind]
    exact meets_ok ⟨time, clock, _, hk, saturating_add_val time nanos,
      forgets_expiry { c with observer := { c.observer with clock := clock } } _, rfl⟩

public theorem with_timeout_meets (c : Ctx) (nanos : U64) :
    Meets (fun c' => exists time clock due,
        readClock c.observer.clock = ok (time, clock) /\
        due.val = CoreState.timeoutDeadline time.val nanos.val /\
        coreOf c' = (coreOf c).withTimeout /\
        c' = { c with
          deadline := some due, credit := c'.credit, expired := c'.expired,
          observer := { c.observer with clock := clock } })
      (Returns (readClock c.observer.clock)) (context.Context.with_timeout c nanos) :=
  deadlineRefines.with_timeout_meets c nanos

end Kalyx.Proofs.ContextBudgetCore.Basics
