module

public import Kalyx.Statements.ResultStates.Core
import Mathlib.Util.CountHeartbeats

/-!
# Errors and result states: proofs

One theorem for each registered statement of
`Kalyx.Statements.ResultStates.Core`, whose type is exactly that statement. A
run ends in a value, a stop or an error, so most proofs are one case for each
of the three. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Kalyx.Proofs.ResultStates.Core

open Kalyx.Spec.ResultStates Kalyx.Statements.ResultStates

/-! ## Errors -/

/-- The kind and the exceeded limit of an error determine its cause. -/
private theorem cause_eq {e1 e2 : Error} (kind : e1.kind = e2.kind)
    (exceeded : e1.exceeded = e2.exceeded) : e1.cause = e2.cause := by
  unfold Error.kind at kind
  unfold Error.exceeded at exceeded
  split at kind <;> split at kind <;> simp_all

/-- Proves `SameErrorHasFiveParts`. -/
public theorem sameErrorHasFiveParts : SameErrorHasFiveParts := by
  refine And.intro (fun e1 e2 => Iff.intro (fun h => ?_) (fun h => ?_)) (fun e => ?_)
  . have cause := cause_eq h.1 h.2.2.2.1
    have span := h.2.1
    have frames := h.2.2.1
    have message := h.2.2.2.2
    cases e1
    cases e2
    simp_all
  . subst h
    simp [Error.SameParts]
  . cases e with
    | mk cause =>
      cases cause with
      | request failure => cases failure <;> simp [Error.exceeded, Error.kind]
      | fault => simp [Error.exceeded, Error.kind]

/-! ## Boundaries -/

/-- Proves `BoundaryRule`. -/
public theorem boundaryRule : BoundaryRule := by
  refine And.intro (fun _ => ?_) (And.intro (fun _ _ => ?_) ?_)
  . exact { ofValue := fun _ => rfl, ofStop := fun _ _ => rfl, ofError := fun _ => rfl }
  . exact { ofValue := fun _ => rfl, ofStop := fun _ _ => rfl, ofError := fun _ => rfl }
  . intro A B finish value stopped rule
    refine And.intro (fun s c e => ?_) (And.intro (fun e b => ?_) (fun other rule' run => ?_))
    . simp [rule.ofStop]
    . simp [rule.ofError]
    . match run with
      | .ok a => rw [rule'.ofValue, rule.ofValue]
      | .error (.stop s c) => rw [rule'.ofStop, rule.ofStop]
      | .error (.error e) => rw [rule'.ofError, rule.ofError]

/-- Proves `SettleOutcomes`. -/
public theorem settleOutcomes : SettleOutcomes := by
  intro A run
  match run with
  | .ok a => simp [settle]
  | .error (.stop s c) =>
    have : Nonempty Cap := Nonempty.intro c
    simp [settle]
  | .error (.error e) => simp [settle]

/-- Proves `EvaluationStopOutcomes`. -/
public theorem evaluationStopOutcomes : EvaluationStopOutcomes := by
  refine And.intro (fun S run capped s => ?_)
    (And.intro (fun S run capped e => ?_) (fun _ _ _ _ _ _ => rfl))
  . match run with
    | .ok a => simp [evaluationStop]
    | .error (.stop s' c) =>
      have : Nonempty Cap := Nonempty.intro c
      simp [evaluationStop, eq_comm]
    | .error (.error e) => simp [evaluationStop]
  . match run with
    | .ok a => simp [evaluationStop]
    | .error (.stop s' c) => simp [evaluationStop]
    | .error (.error e') => simp [evaluationStop]

/-! ## Sequencing, conversion and the cap -/

/-- Proves `FirstHaltEndsComputation`. -/
public theorem firstHaltEndsComputation : FirstHaltEndsComputation := by
  intro W A B first next w w'
  refine And.intro (fun a h => ?_) (And.intro (fun s c h => ?_) (fun e h => ?_))
  . simp [Step.andThen, h]
  . simp [Step.andThen, h, settle, evaluationStop]
  . simp [Step.andThen, h, settle, evaluationStop]

/-- Proves `ErrorEntersUnchanged`. -/
public theorem errorEntersUnchanged : ErrorEntersUnchanged := by
  refine And.intro (fun _ => rfl) (And.intro (fun A r => ?_) (fun S r capped => ?_))
  . cases r <;> rfl
  . cases r <;> rfl

/-- Proves `CapTextAndState`. -/
public theorem capTextAndState : CapTextAndState := by
  refine And.intro rfl (And.intro (fun A c => ?_) (fun S c capped => ?_))
  . cases c; rfl
  . cases c; rfl

end Kalyx.Proofs.ResultStates.Core
