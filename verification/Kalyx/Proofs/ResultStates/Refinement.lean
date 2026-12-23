module

public import Kalyx.Statements.ResultStates.Refinement
import Kalyx.Proofs.ResultStates.Core
import Mathlib.Util.CountHeartbeats

/-!
# Errors and result states: refinement proofs

One theorem for each registered statement of
`Kalyx.Statements.ResultStates.Refinement`, whose type is exactly that
statement.

The first four sections prove, bottom up, that the representation loses
nothing. In the others, only the theorem of a statement about an extracted
function unfolds that function: for each case of its input it names the result
and then proves, one after the other, that the call returns this result and
what the result stands for. The lemmas beside them speak of the representation
alone. Mathlib is imported so that the gate counts the heartbeats of each
theorem.
-/

namespace Kalyx.Proofs.ResultStates.Refinement

open Aeneas.Std hiding Error
open KalyxGen.ResultStates
open Kalyx.Spec.Context (LimitAmount LimitField LimitId LimitScope)
open Kalyx.Spec.Value (MathState)
open Kalyx.Spec.ResultStates
open Kalyx.Statements.ResultStates

/-! ## Faithful functions -/

/-- A function that keeps different values apart is faithful. -/
private theorem faithful {A B : Type} {of : A -> B}
    (injective : forall a1 a2 : A, of a1 = of a2 -> a1 = a2) : Faithful of :=
  fun a1 a2 => Iff.intro (injective a1 a2) (congrArg of)

/-- A function that `back` undoes is faithful. -/
private theorem faithful_of_inverse {A B : Type} {of : A -> B} (back : B -> A)
    (inverse : forall a : A, back (of a) = a) : Faithful of :=
  faithful fun a1 a2 h => (inverse a1).symm.trans ((congrArg back h).trans (inverse a2))

/-- A faithful function is faithful on optional values. -/
private theorem option_map {A B : Type} {of : A -> B} (h : Faithful of) :
    Faithful (Option.map of) :=
  fun _ _ => Option.map_inj_right fun a1 a2 => (h a1 a2).mp

/-- A faithful function is faithful on lists. -/
private theorem list_map {A B : Type} {of : A -> B} (h : Faithful of) :
    Faithful (List.map of) :=
  fun _ _ => List.map_inj_right fun a1 a2 => (h a1 a2).mp

/-! ## The constructors without fields -/

/-- The fault kind of the same name in the code. -/
private def faultKindBack : FaultKind -> error.FaultKind
  | .syntax => .Syntax
  | .unknownSymbol => .UnknownSymbol
  | .divisionByZero => .DivisionByZero
  | .nonIntegerExponent => .NonIntegerExponent
  | .notPolynomial => .NotPolynomial
  | .unsupported => .Unsupported
  | .internal => .Internal
  | .outsideDomain => .OutsideDomain
  | .variableMismatch => .VariableMismatch
  | .invalidInterval => .InvalidInterval
  | .contradictoryAssumptions => .ContradictoryAssumptions
  | .invalidBinding => .InvalidBinding
  | .staleEnvironment => .StaleEnvironment
  | .dimensionMismatch => .DimensionMismatch
  | .invalidEncoding => .InvalidEncoding
  | .verificationFailure => .VerificationFailure

private theorem faultKind_faithful : Faithful faultKindOf :=
  faithful_of_inverse faultKindBack fun kind => by cases kind <;> rfl

/-- The field of the limits of the same name in the code. -/
private def limitFieldBack : LimitField -> error.LimitField
  | .work => .Work
  | .inputBytes => .InputBytes
  | .outputBytes => .OutputBytes
  | .depth => .Depth
  | .nodes => .Nodes
  | .storageBytes => .StorageBytes
  | .integerBits => .IntegerBits
  | .exponent => .Exponent
  | .frames => .Frames

private theorem limitField_faithful : Faithful limitFieldOf :=
  faithful_of_inverse limitFieldBack fun field => by cases field <;> rfl

/-- The scope of the same name in the code. -/
private def limitScopeBack : LimitScope -> error.LimitScope
  | .value => .Value
  | .frame => .Frame
  | .temporary => .Temporary

private theorem limitScope_faithful : Faithful limitScopeOf :=
  faithful_of_inverse limitScopeBack fun scope => by cases scope <;> rfl

/-- The state of the same name in the code. -/
private def mathStateBack : MathState -> error.MathState
  | .notConverged => .NotConverged
  | .unevaluated => .Unevaluated
  | .notApplicable => .NotApplicable
  | .undecided => .Undecided
  | .iterationLimit => .IterationLimit

private theorem mathState_faithful : Faithful mathStateOf :=
  faithful_of_inverse mathStateBack fun state => by cases state <;> rfl

private theorem mathState_reached (s : MathState) : mathStateOf (mathStateBack s) = s := by
  cases s <;> rfl

/-- The cap of the same name in the code. -/
private def capBack : Cap -> error.Cap
  | .elementarySeries => .ElementarySeries

private theorem cap_faithful : Faithful capOf :=
  faithful_of_inverse capBack fun cap => by cases cap; rfl

private theorem cap_reached (c : Cap) : capOf (capBack c) = c := by
  cases c; rfl

/-! ## The parts of an error

Below, `injection` closes a case in which the two values have different
constructors, and otherwise gives the equalities of their fields. -/

private theorem limitAmount_faithful : Faithful limitAmountOf := by
  refine faithful fun a1 a2 h => ?_
  cases a1 <;> cases a2 <;> first | (injection h; done) | injection h with h
  all_goals rw [UScalar.eq_of_val_eq h]

private theorem limitId_faithful : Faithful limitIdOf := by
  refine faithful fun i1 i2 h => ?_
  cases i1 <;> cases i2 <;> first | (injection h; done) | injection h with h
  . rw [(limitField_faithful _ _).mp h]
  . rw [h]

private theorem limitExceeded_faithful : Faithful limitExceededOf := by
  refine faithful fun l1 l2 h => ?_
  cases l1
  cases l2
  injection h with id scope allowed amount
  dsimp only at id scope allowed amount
  rw [(limitId_faithful _ _).mp id, (option_map limitScope_faithful _ _).mp scope,
    UScalar.eq_of_val_eq allowed, (limitAmount_faithful _ _).mp amount]

/-- An error of the specification with a cause and nothing else. -/
private def bare (cause : Cause) : Error :=
  { cause, span := none, frames := [], message := "" }

private theorem cause_faithful : Faithful causeOf := by
  refine faithful fun c1 c2 h => ?_
  cases c1 <;> cases c2
  case ResourceLimit.ResourceLimit l1 l2 =>
    have same : limitExceededOf l1 = limitExceededOf l2 :=
      Option.some.inj (congrArg (fun cause => (bare cause).exceeded) h)
    rw [(limitExceeded_faithful _ _).mp same]
  case Fault.Fault k1 k2 => rw [(faultKind_faithful _ _).mp (Cause.fault.inj h)]
  all_goals first | rfl | (simp [causeOf] at h)

private theorem span_faithful : Faithful spanOf := by
  refine faithful fun s1 s2 h => ?_
  cases s1
  cases s2
  injection h with start stop
  dsimp only at start stop
  rw [UScalar.eq_of_val_eq start, UScalar.eq_of_val_eq stop]

private theorem causeFrame_faithful : Faithful causeFrameOf := by
  refine faithful fun f1 f2 h => ?_
  cases f1
  cases f2
  injection h with operation index
  dsimp only at operation index
  rw [operation, UScalar.eq_of_val_eq index]

/-- The cause frames of two errors stand for the same frames only if they are
the same slice. -/
private theorem frames_faithful :
    Faithful fun frames : Slice error.CauseFrame => frames.val.map causeFrameOf :=
  fun f1 f2 => (list_map causeFrame_faithful _ _).trans (Slice.eq_iff f1 f2).symm

/-- The kind and the exceeded limit of two errors of the specification agree
exactly when their causes do, by `SameErrorHasFiveParts` for the two errors with
these causes and nothing else. -/
private theorem kind_exceeded_iff (e1 e2 : Error) :
    e1.kind = e2.kind /\ e1.exceeded = e2.exceeded <-> e1.cause = e2.cause := by
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  . have same : (bare e1.cause).SameParts (bare e2.cause) :=
      And.intro h.1 (And.intro rfl (And.intro rfl (And.intro h.2 rfl)))
    exact (Error.mk.inj ((Core.sameErrorHasFiveParts.1 _ _).mp same)).1
  . unfold Error.kind Error.exceeded
    rw [h]
    exact And.intro rfl rfl

private theorem error_faithful : Faithful errorOf := by
  refine faithful fun e1 e2 h => ?_
  cases e1
  cases e2
  injection h with cause span frames message
  dsimp only at cause span frames message
  rw [(cause_faithful _ _).mp cause, (option_map span_faithful _ _).mp span,
    (frames_faithful _ _).mp frames, message]

/-! ## Halts, runs and results -/

private theorem halt_faithful : Faithful haltOf := by
  refine faithful fun h1 h2 h => ?_
  cases h1 <;> cases h2 <;> try (injection h; done)
  . injection h with e
    rw [(error_faithful _ _).mp e]
  . injection h with state cap
    rw [(mathState_faithful _ _).mp state, (cap_faithful _ _).mp cap]

private theorem run_faithful (A : Type) : Faithful (runOf (A := A)) := by
  refine faithful fun r1 r2 h => ?_
  cases r1 <;> cases r2 <;> first | (injection h; done) | injection h with h
  . rw [h]
  . rw [(halt_faithful _ _).mp h]

private theorem settled_faithful (A : Type) : Faithful (settledOf (A := A)) := by
  refine faithful fun s1 s2 h => ?_
  cases s1 <;> cases s2 <;> first | (injection h; done) | injection h with h
  . rw [h]
  . rw [(mathState_faithful _ _).mp h]

private theorem outcome_faithful (A : Type) : Faithful (outcomeOf (A := A)) := by
  refine faithful fun r1 r2 h => ?_
  cases r1 <;> cases r2 <;> first | (injection h; done) | injection h with h
  . rw [h]
  . rw [(error_faithful _ _).mp h]

private theorem settledOutcome_faithful (A : Type) : Faithful (settledOutcomeOf (A := A)) := by
  refine faithful fun r1 r2 h => ?_
  cases r1 <;> cases r2 <;> first | (injection h; done) | injection h with h
  . rw [(settled_faithful A _ _).mp h]
  . rw [(error_faithful _ _).mp h]

/-- Proves `ErrorAbstractionFaithful`. -/
public theorem errorAbstractionFaithful : ErrorAbstractionFaithful := by
  refine And.intro (fun e1 e2 => ?_) (And.intro ?_ (And.intro ?_ (And.intro halt_faithful
    (And.intro run_faithful (And.intro outcome_faithful settledOutcome_faithful)))))
  . have cause := (kind_exceeded_iff (errorOf e1) (errorOf e2)).trans (cause_faithful _ _)
    have span := option_map span_faithful e1.span e2.span
    have frames := frames_faithful e1.frames e2.frames
    have parts := (Core.sameErrorHasFiveParts.1 _ _).trans (error_faithful e1 e2)
    exact And.intro cause (And.intro span (And.intro frames (And.intro Iff.rfl parts)))
  . exact And.intro mathState_faithful fun s => Exists.intro (mathStateBack s) (mathState_reached s)
  . exact And.intro cap_faithful fun c => Exists.intro (capBack c) (cap_reached c)

/-! ## The boundaries -/

/-- Proves `SettleRefines`. -/
public theorem settleRefines : SettleRefines := by
  intro T run
  match run with
  | .Ok value =>
    refine Exists.intro (.Ok (.Value value)) (And.intro ?_ ?_)
    . rfl
    . rfl
  | .Err (.Stop state cap) =>
    refine Exists.intro (.Ok (.State state)) (And.intro ?_ ?_)
    . rfl
    . rfl
  | .Err (.Error e) =>
    refine Exists.intro (.Err e) (And.intro ?_ ?_)
    . rfl
    . rfl

/-- Proves `EvaluationStopRefines`. -/
public theorem evaluationStopRefines : EvaluationStopRefines := by
  intro S run capped
  match run with
  | .Ok stop =>
    refine Exists.intro (.Ok stop) (And.intro ?_ ?_)
    . rfl
    . rfl
  | .Err (.Stop state cap) =>
    refine Exists.intro (.Ok capped) (And.intro ?_ ?_)
    . rfl
    . rfl
  | .Err (.Error e) =>
    refine Exists.intro (.Err e) (And.intro ?_ ?_)
    . rfl
    . rfl

/-! ## The conversion of an error and the text of a cap -/

/-- Proves `HaltFromRefines`. -/
public theorem haltFromRefines : HaltFromRefines := by
  intro e
  refine Exists.intro (.Error e) (And.intro ?_ ?_)
  . rfl
  . rfl

/-- The Rust `&str` of a text holds the bytes of its UTF-8 encoding. -/
private theorem utf8Of_toStr (text : String) (size : text.toByteArray.size <= U32.max) :
    utf8Of (toStr text size) = utf8 text := by
  unfold utf8Of toStr utf8
  rw [Slice.from_val, List.map_map]
  exact List.map_congr_left fun _ _ => rfl

/-- Proves `CapMessageRefines`. -/
public theorem capMessageRefines : CapMessageRefines := by
  intro cap
  match cap with
  | .ElementarySeries =>
    refine Exists.intro
      (toStr "elementary series did not reach its error target within the iteration bound")
      (And.intro ?_ ?_)
    . rw [error.Cap.message]
    . exact utf8Of_toStr _ _

/-! ## Witnesses on the frozen vectors -/

private theorem exhausted_stands : errorOf exhausted = exhaustedError := by
  simp [errorOf, exhausted, exhaustedError, causeOf, limitExceededOf, limitIdOf, limitFieldOf,
    limitAmountOf, spanOf]

private theorem zeroDivision_stands : errorOf zeroDivision = zeroDivisionError := by
  simp [errorOf, zeroDivision, zeroDivisionError, causeOf, faultKindOf, causeFrameOf, spanOf]

/-- Proves `FrozenVectorWitnesses`. -/
public theorem frozenVectorWitnesses : FrozenVectorWitnesses := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1.
  . exact Exists.intro (.Ok (.Value 7#u8)) (And.intro rfl rfl)
  -- 2 to 6.
  . exact Exists.intro (.Ok (.State .NotConverged)) (And.intro rfl rfl)
  . exact Exists.intro (.Ok (.State .Unevaluated)) (And.intro rfl rfl)
  . exact Exists.intro (.Ok (.State .NotApplicable)) (And.intro rfl rfl)
  . exact Exists.intro (.Ok (.State .Undecided)) (And.intro rfl rfl)
  . exact Exists.intro (.Ok (.State .IterationLimit)) (And.intro rfl rfl)
  -- 7 and 8.
  . exact Exists.intro (.Err exhausted) (And.intro rfl (congrArg Except.error exhausted_stands))
  . exact Exists.intro (.Err zeroDivision)
      (And.intro rfl (congrArg Except.error zeroDivision_stands))
  -- 9 to 11.
  . exact Exists.intro (.Ok "decided") (And.intro rfl rfl)
  . exact Exists.intro (.Ok "capped") (And.intro rfl rfl)
  . exact Exists.intro (.Err zeroDivision)
      (And.intro rfl (congrArg Except.error zeroDivision_stands))
  -- 12.
  . exact Exists.intro (.Error zeroDivision)
      (And.intro rfl (congrArg Halt.error zeroDivision_stands))
  -- 13.
  . exact capMessageRefines .ElementarySeries

end Kalyx.Proofs.ResultStates.Refinement
