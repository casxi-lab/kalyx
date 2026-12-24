module

public import Kalyx.Statements.ContextBudgetCore.Refinement
import Kalyx.Proofs.ContextBudgetCore.Basics
import Mathlib.Util.CountHeartbeats

/-!
# Accounting core of the request context: proofs, checks and reservations

One theorem for each of `StorageAdmissionRefines`, `ChecksRefine`, `CheckParameterRefines` and
`ReservationsRefine`, whose type is exactly that statement. What a function does is proved in
the theorem about it or in its `where`.

The public lemma `reserve_ret` is for the invariant: it says what `reserve` does in every call
that returns, which `ReservationsRefine` says only for calls that need no text or have the
premise about the texts. The other lemmas are
- facts about `fit`, `admit`, `checkStorage` and `reserve` of the specification, those about
  `reserve` public for the vectors;
- what the checks of a field share: the comparison with a limit, and the report of an amount
  that no `u64` holds;
- `storage_zero`, which says what the constant `Storage::ZERO` of the code stands for. It is
  public, since the four theorems do not unfold that constant themselves.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.ContextBudgetCore.Admission

open Aeneas Aeneas.Std Result
open KalyxGen.ContextBudgetCore
open Kalyx.Spec.Context
open Kalyx.Statements.ContextBudgetCore
open Kalyx.Proofs.ContextBudgetCore.Basics

/-! ## The cases of the specification -/

private theorem fit_bound {a b c allowed : Nat} (h : counterMax < a + b + c) :
    CoreState.fit a b c allowed = .over (.bound counterMax) := by
  unfold CoreState.fit
  exact ite_eq_left h

private theorem fit_required {a b c allowed : Nat} (h : a + b + c <= counterMax)
    (hl : allowed < a + b + c) :
    CoreState.fit a b c allowed = .over (.required (a + b + c)) := by
  unfold CoreState.fit
  exact (ite_eq_right (Nat.not_lt.mpr h)).trans (ite_eq_left hl)

private theorem fit_within {a b c allowed : Nat} (h : a + b + c <= counterMax)
    (hl : a + b + c <= allowed) : CoreState.fit a b c allowed = .within (a + b + c) := by
  unfold CoreState.fit
  exact (ite_eq_right (Nat.not_lt.mpr h)).trans (ite_eq_right (Nat.not_lt.mpr hl))

private theorem admit_nodes_over {s : CoreState} {frames cost : Storage} {scope : LimitScope}
    {amount : LimitAmount}
    (h : CoreState.fit frames.nodes s.temporaries.nodes cost.nodes s.limits.maxNodes =
      .over amount) :
    CoreState.admit s frames cost scope =
      .error (retainedExceeded false s.limits.maxNodes amount scope) := by
  unfold CoreState.admit
  rw [h]

private theorem admit_bytes_over {s : CoreState} {frames cost : Storage} {scope : LimitScope}
    {nodes : Nat} {amount : LimitAmount}
    (h : CoreState.fit frames.nodes s.temporaries.nodes cost.nodes s.limits.maxNodes =
      .within nodes)
    (h1 : CoreState.fit frames.bytes s.temporaries.bytes cost.bytes s.limits.maxStorageBytes =
      .over amount) :
    CoreState.admit s frames cost scope =
      .error (retainedExceeded true s.limits.maxStorageBytes amount scope) := by
  unfold CoreState.admit
  rw [h, h1]

private theorem admit_within {s : CoreState} {frames cost : Storage} {scope : LimitScope}
    {nodes bytes : Nat}
    (h : CoreState.fit frames.nodes s.temporaries.nodes cost.nodes s.limits.maxNodes =
      .within nodes)
    (h1 : CoreState.fit frames.bytes s.temporaries.bytes cost.bytes s.limits.maxStorageBytes =
      .within bytes) :
    CoreState.admit s frames cost scope = .ok { nodes := nodes, bytes := bytes } := by
  unfold CoreState.admit
  rw [h, h1]

private theorem checkStorage_eq (s : CoreState) (cost : Storage) (scope : LimitScope) :
    CoreState.checkStorage s cost scope =
      refusal (CoreState.admit s s.framesTotal cost scope) := by
  unfold CoreState.checkStorage
  cases CoreState.admit s s.framesTotal cost scope <;> rfl

public theorem reserve_zero {s : CoreState} {cost : Storage} (h : cost = Storage.zero) :
    CoreState.reserve s cost = (.ok { cost := cost }, s) := by
  unfold CoreState.reserve
  exact ite_eq_left (beq_iff_eq.mpr h)

public theorem reserve_refused {s : CoreState} {cost : Storage} {f : Failure}
    (h : Not (cost = Storage.zero))
    (ha : CoreState.admit s s.framesTotal cost .temporary = .error f) :
    CoreState.reserve s cost = (.error f, s) := by
  unfold CoreState.reserve
  rw [ite_eq_right (mt beq_iff_eq.mp h), ha]

public theorem reserve_admitted {s : CoreState} {cost total : Storage}
    (h : Not (cost = Storage.zero))
    (ha : CoreState.admit s s.framesTotal cost .temporary = .ok total) :
    CoreState.reserve s cost =
      (.ok { cost := cost }, { s with temporaries := total.satSub s.framesTotal }) := by
  unfold CoreState.reserve
  rw [ite_eq_right (mt beq_iff_eq.mp h), ha]

/-! ## Storage checks -/

/-- Proves `StorageAdmissionRefines`. -/
public theorem storageAdmissionRefines : StorageAdmissionRefines :=
  ⟨fit_returns, fun _ _ _ => rfl,
    fun c frames cost scope span => (admit_meets c frames cost scope span).holds,
    fun c cost scope span => (check_storage_at_meets c cost scope span).holds⟩
where
  fit_returns (a b c allowed : U64) :
      ReturnsAs fitOf (context.fit a b c allowed)
        (CoreState.fit a.val b.val c.val allowed.val) := by
    unfold context.fit
    rcases checked_add_cases a b with ⟨p, hp, hpv, _⟩ | ⟨hn, hlt⟩
    · rw [hp, lift_bind]
      dsimp only
      rcases checked_add_cases p c with ⟨t, ht, htv, hle⟩ | ⟨hn, hlt⟩
      · rw [ht, lift_bind]
        dsimp only
        rw [hpv] at htv hle
        by_cases hg : t > allowed
        · have hl : allowed.val < t.val := (UScalar.lt_equiv _ _).mp hg
          rw [htv] at hl
          rw [ite_eq_left hg, fit_required hle hl, ← htv]
          exact ⟨_, rfl, rfl⟩
        · have hl : t.val <= allowed.val := Nat.not_lt.mp (mt (UScalar.lt_equiv _ _).mpr hg)
          rw [htv] at hl
          rw [ite_eq_right hg, fit_within hle hl, ← htv]
          exact ⟨_, rfl, rfl⟩
      · rw [hpv] at hlt
        rw [hn, lift_bind, fit_bound hlt, ← max_val]
        exact ⟨_, rfl, rfl⟩
    · rw [hn, lift_bind, fit_bound (Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)), ← max_val]
      exact ⟨_, rfl, rfl⟩
  admit_meets (c : Ctx) (frames cost : context.storage.Storage) (scope : error.LimitScope)
      (span : Option error.Span) :
      Meets (fun r => Answers span storageOf r (CoreState.admit (coreOf c) (storageOf frames)
          (storageOf cost) (limitScopeOf scope)))
        (ReportableOnFailure (refusal (CoreState.admit (coreOf c) (storageOf frames)
          (storageOf cost) (limitScopeOf scope))))
        (context.Context.admit c frames cost scope span) := by
    obtain ⟨f, hf, hfv⟩ :=
      fit_returns frames.nodes c.temporaries.nodes cost.nodes c.limits.max_nodes
    obtain ⟨g, hg, hgv⟩ :=
      fit_returns frames.bytes c.temporaries.bytes cost.bytes c.limits.max_storage_bytes
    unfold context.Context.admit context.storage.Storage.new
    rw [hf, Std.bind_ok]
    cases f with
    | Over amount =>
      dsimp only
      rw [admit_nodes_over (s := coreOf c) (frames := storageOf frames) (cost := storageOf cost)
        (amount := limitAmountOf amount) hfv.symm]
      exact meets_err (retained_exceeded_meets _ _ _ _ _) fun _ h => h
    | Within nodes =>
      dsimp only
      rw [hg, Std.bind_ok]
      cases g with
      | Over amount =>
        dsimp only
        rw [admit_bytes_over (s := coreOf c) (frames := storageOf frames) (cost := storageOf cost)
          (nodes := nodes.val) (amount := limitAmountOf amount) hfv.symm hgv.symm]
        exact meets_err (retained_exceeded_meets _ _ _ _ _) fun _ h => h
      | Within bytes =>
        dsimp only
        rw [admit_within (s := coreOf c) (frames := storageOf frames) (cost := storageOf cost)
          (nodes := nodes.val) (bytes := bytes.val) hfv.symm hgv.symm, Std.bind_ok]
        exact meets_ok rfl
  check_storage_at_meets (c : Ctx) (cost : context.storage.Storage) (scope : error.LimitScope)
      (span : Option error.Span) :
      Meets (fun r => Ends span r (CoreState.checkStorage (coreOf c) (storageOf cost)
          (limitScopeOf scope)))
        (ReportableOnFailure (CoreState.checkStorage (coreOf c) (storageOf cost)
          (limitScopeOf scope)))
        (context.Context.check_storage_at c cost scope span) := by
    rw [checkStorage_eq]
    unfold context.Context.check_storage_at
    refine meets_bind (admit_meets c c.frames_total cost scope span) id fun r hr => ?_
    have hr : Answers span storageOf r (CoreState.admit (coreOf c) (coreOf c).framesTotal
      (storageOf cost) (limitScopeOf scope)) := hr
    cases hs : CoreState.admit (coreOf c) (coreOf c).framesTotal (storageOf cost)
        (limitScopeOf scope) with
    | ok total =>
      rw [hs] at hr
      cases r with
      | Err e => exact hr.elim
      | Ok t =>
        simp only [branch_ok, Std.bind_ok]
        exact meets_ok trivial
    | error f =>
      rw [hs] at hr
      cases r with
      | Ok t => exact hr.elim
      | Err e =>
        simp only [branch_err, Std.bind_ok, residual_same]
        exact meets_ok hr

/-! ## Comparisons with a limit -/

/-! Each takes the outcome of the specification with a proof of what it is, so that the
fields that are checked alike share one proof. -/

private theorem compare_meets {outcome : Option Failure} {field : error.LimitField}
    {allowed value : U64} {span : Option error.Span}
    (ho : outcome = if value.val > allowed.val then
      some (fieldExceeded (limitFieldOf field) allowed.val (.required value.val)) else none) :
    Meets (fun r => Ends span r outcome) (ReportableOnFailure outcome)
      (if value > allowed then
        Std.bind (context.field_exceeded field allowed (.Required value) span) fun e => ok (.Err e)
      else ok (.Ok ())) := by
  subst ho
  by_cases h : value > allowed
  · rw [ite_eq_left h, ite_eq_left ((UScalar.lt_equiv _ _).mp h)]
    exact meets_err (field_exceeded_meets _ _ _ _) fun _ h => h
  · rw [ite_eq_right h, ite_eq_right (mt (UScalar.lt_equiv _ _).mpr h)]
    exact meets_ok trivial

private theorem bound_meets {outcome : Option Failure} {field : error.LimitField} {allowed : U64}
    {span : Option error.Span}
    (ho : outcome = some (fieldExceeded (limitFieldOf field) allowed.val (.bound counterMax))) :
    Meets (fun r => Ends span r outcome) (ReportableOnFailure outcome)
      (Std.bind (context.field_exceeded field allowed (.Bound core.num.U64.MAX) span)
        fun e => ok (.Err e)) := by
  subst ho
  rw [← max_val]
  exact meets_err (field_exceeded_meets _ _ _ _) fun _ h => h

private theorem retained_bound_meets {outcome : Option Failure} {measure : context.Retained}
    {allowed : U64} {scope : error.LimitScope} {span : Option error.Span}
    (ho : outcome = some (retainedExceeded (measuresBytes measure) allowed.val
      (.bound counterMax) (limitScopeOf scope))) :
    Meets (fun r => Ends span r outcome) (ReportableOnFailure outcome)
      (Std.bind (context.retained_exceeded measure allowed (.Bound core.num.U64.MAX) scope span)
        fun e => ok (.Err e)) := by
  subst ho
  rw [← max_val]
  exact meets_err (retained_exceeded_meets _ _ _ _ _) fun _ h => h

private theorem width_none_meets {outcome : Option Failure} {field : error.LimitField}
    {width limit : U64} {span : Option error.Span}
    (ho : outcome = some (fieldExceeded (limitFieldOf field) (min width.val limit.val)
      (.bound counterMax))) :
    Meets (fun r => Ends span r outcome) (ReportableOnFailure outcome)
      (Std.bind (if width < limit then ok width else ok limit) fun allowed =>
        Std.bind (context.field_exceeded field allowed (.Bound core.num.U64.MAX) span)
          fun e => ok (.Err e)) := by
  obtain ⟨allowed, ha, hv⟩ := smaller_returns width limit
  have hv : allowed.val = min width.val limit.val := hv
  rw [ha, Std.bind_ok]
  exact bound_meets (by rw [ho, hv])

private theorem width_some_meets {outcome : Option Failure} {field : error.LimitField}
    {width limit value : U64} {span : Option error.Span}
    (ho : outcome = if value.val <= min width.val limit.val then none
      else some (fieldExceeded (limitFieldOf field) (min width.val limit.val)
        (.required value.val))) :
    Meets (fun r => Ends span r outcome) (ReportableOnFailure outcome)
      (Std.bind (if width < limit then ok width else ok limit) fun allowed =>
        if value <= allowed then ok (.Ok ())
        else Std.bind (context.field_exceeded field allowed (.Required value) span)
          fun e => ok (.Err e)) := by
  obtain ⟨allowed, ha, hv⟩ := smaller_returns width limit
  have hv : allowed.val = min width.val limit.val := hv
  subst ho
  rw [ha, Std.bind_ok, ← hv]
  by_cases h : value <= allowed
  · rw [ite_eq_left h, ite_eq_left ((UScalar.le_equiv _ _).mp h)]
    exact meets_ok trivial
  · rw [ite_eq_right h, ite_eq_right (mt (UScalar.le_equiv _ _).mpr h)]
    exact meets_err (field_exceeded_meets _ _ _ _) fun _ h => h

/-! ## Checks of a field -/

/-- Proves `ChecksRefine`. -/
public theorem checksRefine : ChecksRefine :=
  ⟨fun _ _ _ => rfl, fun c field span =>
    ⟨fun value => (check_at_meets c field value span).holds,
      fun value => (check_bound_at_meets c field value span).holds,
      fun width value => (check_width_at_meets c field width value span).holds⟩⟩
where
  check_at_meets (c : Ctx) (field : error.LimitField) (value : U64) (span : Option error.Span) :
      Meets (fun r => Ends span r (CoreState.check (coreOf c) (limitFieldOf field) value.val))
        (ReportableOnFailure (CoreState.check (coreOf c) (limitFieldOf field) value.val))
        (context.Context.check_at c field value span) := by
    have hn : storageOf { nodes := value, bytes := 0#u64 } =
        { nodes := value.val, bytes := 0 } := by simp [storageOf]
    have hb : storageOf { nodes := 0#u64, bytes := value } =
        { nodes := 0, bytes := value.val } := by simp [storageOf]
    unfold context.Context.check_at context.storage.Storage.new
    cases field <;> dsimp only
    case Nodes =>
      have h := storageAdmissionRefines.check_storage_at_meets c
        { nodes := value, bytes := 0#u64 } .Value span
      rw [hn] at h
      rw [Std.bind_ok]
      exact h
    case StorageBytes =>
      have h := storageAdmissionRefines.check_storage_at_meets c
        { nodes := 0#u64, bytes := value } .Value span
      rw [hb] at h
      rw [Std.bind_ok]
      exact h
    all_goals
      rw [limits_get_eq, Std.bind_ok]
      exact compare_meets (by rfl)
  check_bound_at_meets (c : Ctx) (field : error.LimitField) (value : Option U64)
      (span : Option error.Span) :
      Meets (fun r => Ends span r (CoreState.checkBound (coreOf c) (limitFieldOf field)
          (value.map fun n => n.val)))
        (ReportableOnFailure (CoreState.checkBound (coreOf c) (limitFieldOf field)
          (value.map fun n => n.val)))
        (context.Context.check_bound_at c field value span) := by
    unfold context.Context.check_bound_at
    cases value with
    | some v => exact check_at_meets c field v span
    | none =>
      dsimp only
      rw [limits_get_eq, Std.bind_ok]
      cases field <;> dsimp only
      case Nodes => exact retained_bound_meets (by rfl)
      case StorageBytes => exact retained_bound_meets (by rfl)
      all_goals exact bound_meets (by rfl)
  check_width_at_meets (c : Ctx) (field : error.LimitField) (width : U64) (value : Option U64)
      (span : Option error.Span) :
      Meets (fun r => Ends span r (CoreState.checkWidth (coreOf c) (limitFieldOf field) width.val
          (value.map fun n => n.val)))
        (ReportableOnFailure (CoreState.checkWidth (coreOf c) (limitFieldOf field) width.val
          (value.map fun n => n.val)))
        (context.Context.check_width_at c field width value span) := by
    unfold context.Context.check_width_at
    cases value with
    | none =>
      cases field <;> dsimp only
      case Nodes => exact check_bound_at_meets c .Nodes none span
      case StorageBytes => exact check_bound_at_meets c .StorageBytes none span
      all_goals
        rw [limits_get_eq, Std.bind_ok]
        exact width_none_meets (by rfl)
    | some v =>
      cases field <;> dsimp only
      case Nodes => exact check_bound_at_meets c .Nodes (some v) span
      case StorageBytes => exact check_bound_at_meets c .StorageBytes (some v) span
      all_goals
        rw [limits_get_eq, Std.bind_ok]
        exact width_some_meets (by rfl)

/-! ## Checks of a parameter -/

/-- Proves `CheckParameterRefines`. -/
public theorem checkParameterRefines : CheckParameterRefines := by
  refine ⟨fun hT c parameter allowed value => ?_, check_parameter_allowed⟩
  obtain ⟨copy, hc⟩ := hT.1 parameter
  obtain ⟨r, h, hr⟩ := (check_parameter_meets c allowed value hc).holds fun _ => hT
  exact ⟨copy, r, hc, h, hr⟩
where
  check_parameter_allowed (c : Ctx) (parameter : Str) (allowed value : U64)
      (h : value.val <= allowed.val) :
      context.Context.check_parameter c parameter allowed value = ok (.Ok ()) := by
    unfold context.Context.check_parameter
    exact ite_eq_right fun hg => absurd ((UScalar.lt_equiv _ _).mp hg) (Nat.not_lt.mpr h)
  check_parameter_meets (c : Ctx) {parameter : Str} {copy : String} (allowed value : U64)
      (hc : error.text parameter = ok copy) :
      Meets (fun r => Ends none r (CoreState.checkParameter copy allowed.val value.val))
        (ReportableOnFailure (CoreState.checkParameter copy allowed.val value.val))
        (context.Context.check_parameter c parameter allowed value) := by
    unfold CoreState.checkParameter
    by_cases h : value > allowed
    · unfold context.Context.check_parameter error.LimitExceeded.new
      rw [ite_eq_left h, ite_eq_left ((UScalar.lt_equiv _ _).mp h), hc, Std.bind_ok, Std.bind_ok]
      exact meets_err (resource_limit_meets _ _) fun _ h => h
    · have h1 : Not (value.val > allowed.val) := mt (UScalar.lt_equiv _ _).mpr h
      rw [check_parameter_allowed c parameter allowed value (Nat.not_lt.mp h1), ite_eq_right h1]
      exact meets_ok trivial

/-! ## Reservations -/

public theorem storage_zero : storageOf context.storage.Storage.ZERO = Storage.zero := by
  simp [context.storage.Storage.ZERO, storageOf, Storage.zero]

/-- Proves `ReservationsRefine`. -/
public theorem reservationsRefine : ReservationsRefine := by
  refine ⟨fun c cost hT => ?_, release_returns⟩
  obtain ⟨⟨r, c'⟩, h, hr⟩ := (reserve_meets c cost).holds hT
  exact ⟨r, c', h, hr⟩
where
  reserve_meets (c : Ctx) (cost : context.storage.Storage) :
      Meets (fun x : Prod (core.result.Result context.Reserved Err) Ctx =>
          Answers none reservedOf x.1 (CoreState.reserve (coreOf c) (storageOf cost)).1 /\
          coreOf x.2 = (CoreState.reserve (coreOf c) (storageOf cost)).2 /\
          OnlyReserved c x.2)
        (ReportableOnFailure (refusal (CoreState.reserve (coreOf c) (storageOf cost)).1))
        (context.Context.reserve c cost) := by
    unfold context.Context.reserve
    rw [(storageArithmeticRefines.2 cost _).2.2.2, storage_zero, Std.bind_ok]
    by_cases h0 : storageOf cost = Storage.zero
    · rw [ite_eq_left (decide_eq_true h0), reserve_zero h0]
      exact meets_ok ⟨rfl, rfl, rfl⟩
    · rw [ite_eq_right (mt of_decide_eq_true h0)]
      have ha := storageAdmissionRefines.admit_meets c c.frames_total cost .Temporary none
      cases hs : CoreState.admit (coreOf c) (storageOf c.frames_total) (storageOf cost)
          (limitScopeOf .Temporary) with
      | error f =>
        rw [hs] at ha
        rw [reserve_refused h0 hs]
        refine meets_bind ha id fun r hr => ?_
        cases r with
        | Ok total => exact hr.elim
        | Err e =>
          simp only [branch_err, Std.bind_ok, residual_same]
          exact meets_ok ⟨hr, rfl, rfl⟩
      | ok total =>
        rw [hs] at ha
        rw [reserve_admitted h0 hs]
        refine meets_bind ha id fun r hr => ?_
        cases r with
        | Err e => exact hr.elim
        | Ok t =>
          have ht : storageOf t = total := hr
          obtain ⟨rest, hrest, hv⟩ := (storageArithmeticRefines.2 t c.frames_total).2.1
          rw [ht] at hv
          simp only [branch_ok, Std.bind_ok, hrest]
          exact meets_ok
            ⟨rfl, congrArg (fun q => ({ coreOf c with temporaries := q } : CoreState)) hv, rfl⟩
  release_returns (c : Ctx) (token : context.Reserved) :
      exists c', context.Context.release c token = ok c' /\
        coreOf c' = CoreState.release (coreOf c) (reservedOf token) /\ OnlyReserved c c' := by
    obtain ⟨rest, hrest, hv⟩ := (storageArithmeticRefines.2 c.temporaries token.cost).2.1
    refine ⟨{ c with temporaries := rest }, ?_, ?_, rfl⟩
    · unfold context.Context.release
      rw [hrest, Std.bind_ok]
    · exact congrArg (fun q => ({ coreOf c with temporaries := q } : CoreState)) hv

public theorem reserve_ret {c : Ctx} {cost : context.storage.Storage}
    {r : core.result.Result context.Reserved Err} {c' : Ctx}
    (h : context.Context.reserve c cost = ok (r, c')) :
    Answers none reservedOf r (CoreState.reserve (coreOf c) (storageOf cost)).1 /\
      coreOf c' = (CoreState.reserve (coreOf c) (storageOf cost)).2 /\
      OnlyReserved c c' :=
  (reservationsRefine.reserve_meets c cost).1 (r, c') h

end Kalyx.Proofs.ContextBudgetCore.Admission
