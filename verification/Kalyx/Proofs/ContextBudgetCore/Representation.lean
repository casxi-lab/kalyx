module

public import Kalyx.Statements.ContextBudgetCore.Representation
import Mathlib.Util.CountHeartbeats

/-!
# Accounting core of the request context: proofs, representation and premises

One theorem for each of `ContextAbstractionFaithful` and `PremisesSatisfiable`, whose type is
exactly that statement. The private lemmas say that different limits, storage costs and
exceeded limits of the code, with the parts of an exceeded limit, stand for different values
of the specification.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

namespace Kalyx.Proofs.ContextBudgetCore.Representation

open Aeneas Aeneas.Std Result
open KalyxGen.ContextBudgetCore
open Kalyx.Spec.Context
open Kalyx.Statements.ContextBudgetCore

/-! ## Different values stand for different ones -/

private theorem storageOf_inj {a b : context.storage.Storage} (h : storageOf a = storageOf b) :
    a = b := by
  cases a; cases b
  simp only [storageOf, Storage.mk.injEq] at h
  rw [UScalar.eq_of_val_eq h.1, UScalar.eq_of_val_eq h.2]

private theorem limitsOf_inj {a b : context.limits.Limits} (h : limitsOf a = limitsOf b) :
    a = b := by
  cases a; cases b
  simp only [limitsOf, Limits.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  rw [UScalar.eq_of_val_eq h1, UScalar.eq_of_val_eq h2, UScalar.eq_of_val_eq h3,
    UScalar.eq_of_val_eq h4, UScalar.eq_of_val_eq h5, UScalar.eq_of_val_eq h6,
    UScalar.eq_of_val_eq h7, UScalar.eq_of_val_eq h8, UScalar.eq_of_val_eq h9]

private theorem limitFieldOf_inj {a b : error.LimitField} (h : limitFieldOf a = limitFieldOf b) :
    a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem limitIdOf_inj {a b : error.LimitId} (h : limitIdOf a = limitIdOf b) : a = b := by
  cases a <;> cases b <;> first | (injection h; done) | injection h with h
  · rw [limitFieldOf_inj h]
  · rw [h]

private theorem limitScopeOf_inj {a b : error.LimitScope} (h : limitScopeOf a = limitScopeOf b) :
    a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem limitAmountOf_inj {a b : error.LimitAmount}
    (h : limitAmountOf a = limitAmountOf b) : a = b := by
  cases a <;> cases b <;> first | (injection h; done) | injection h with h
  all_goals rw [UScalar.eq_of_val_eq h]

private theorem exceededOf_inj {a b : error.LimitExceeded} (h : exceededOf a = exceededOf b) :
    a = b := by
  cases a; cases b
  simp only [exceededOf, Failure.resourceLimit.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [limitIdOf_inj h1, limitAmountOf_inj h4, UScalar.eq_of_val_eq h3,
    Option.map_injective (fun _ _ => limitScopeOf_inj) h2]

/-! ## The two statements -/

/-- Proves `ContextAbstractionFaithful`. -/
public theorem contextAbstractionFaithful : ContextAbstractionFaithful := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  · intro c d
    constructor
    · intro h
      simp only [coreOf, CoreState.mk.injEq] at h
      obtain ⟨hl, hw, ho, hd, he, hc, hf, ht⟩ := h
      exact ⟨limitsOf_inj hl, UScalar.eq_of_val_eq hw, UScalar.eq_of_val_eq ho, hd, he,
        UScalar.eq_of_val_eq hc, storageOf_inj hf, storageOf_inj ht⟩
    · rintro ⟨hl, hw, ho, hd, he, hc, hf, ht⟩
      simp only [coreOf, hl, hw, ho, hd, he, hc, hf, ht]
  · intro e1 e2
    unfold failureOf
    constructor
    · intro h
      cases h1 : e1.cause <;> cases h2 : e2.cause <;> rw [h1, h2] at h <;> first
        | exact Or.inl (congrArg _ (exceededOf_inj (Option.some.inj h)))
        | exact Or.inl rfl
        | exact Or.inr ⟨_, _, rfl, rfl⟩
        | simp [exceededOf] at h
    · rintro (h | ⟨k1, k2, h1, h2⟩)
      · rw [h]
      · rw [h1, h2]
  · intro r1 r2
    constructor
    · intro h
      cases r1; cases r2
      simp only [reservedOf, Reserved.mk.injEq] at h
      rw [storageOf_inj h]
    · exact congrArg reservedOf
  · intro field
    cases field
    exacts [⟨.Work, rfl⟩, ⟨.InputBytes, rfl⟩, ⟨.OutputBytes, rfl⟩, ⟨.Depth, rfl⟩, ⟨.Nodes, rfl⟩,
      ⟨.StorageBytes, rfl⟩, ⟨.IntegerBits, rfl⟩, ⟨.Exponent, rfl⟩, ⟨.Frames, rfl⟩]
  · intro scope
    cases scope
    exacts [⟨.Value, rfl⟩, ⟨.Frame, rfl⟩, ⟨.Temporary, rfl⟩]

/-- Proves `PremisesSatisfiable`. -/
public theorem premisesSatisfiable : PremisesSatisfiable := by
  have texts : TextReturns (fun _ => ok "") (fun _ => ok "") :=
    ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩
  refine ⟨⟨Nat, Bool, fun n => ok (if n = 0 then 2#u64 else 1#u64, n + 1), fun b => ok (b, !b),
      fun _ => ok "", fun _ => ok "", 0, 1, 2, true, false, true,
      ⟨fun _ => ⟨_, _, rfl⟩, fun _ => ⟨_, _, rfl⟩⟩, texts, rfl, rfl, rfl, rfl⟩,
    ⟨fun h => ok (0#u64, h), fun h => ok (false, h), fun _ => ok "", fun _ => ok "",
      ⟨fun _ => ⟨_, _, rfl⟩, fun _ => ⟨_, _, rfl⟩⟩, texts⟩, ?_, ?_, ?_, ?_⟩
  · intro Clock _ clock _ h
    obtain ⟨_, _, h⟩ := h.1 clock
    simp at h
  · intro _ Probe probe _ h
    obtain ⟨_, _, h⟩ := h.2 probe
    simp at h
  · intro message h
    obtain ⟨_, h⟩ := h.1 (toStr "")
    simp at h
  · intro text h
    obtain ⟨_, h⟩ := h.2 (.Field .Work)
    simp at h

end Kalyx.Proofs.ContextBudgetCore.Representation
