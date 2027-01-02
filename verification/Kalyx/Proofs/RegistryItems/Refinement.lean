module

public import Kalyx.Statements.RegistryItems.Refinement
import Kalyx.Proofs.Registry.Verified
import Mathlib.Util.CountHeartbeats

/-!
# Function registry, items and identities: refinement proofs

One theorem for each registered statement of
`Kalyx.Statements.RegistryItems.Refinement`, whose type is exactly that statement.

The first sections prove that the readings lose nothing. Each enumeration of a
filled slot is undone by the function that is written in the lemma about it, and
that of an exempt slot has one constructor. The identifiers of the records are
undone by `idOf` of the statements, and the three enumerations of the identity
list each by a definition beside the lemma. So the labels of a record give back
its 39 fields.

Each of `itemsRefine` and `identityRefines` unfolds its function, and compares
every record, or every entry, of its static table with the specification by
evaluation. No lemma beside them speaks of a translated function or of a table, so
an edit of the body of one of the two functions that makes it break its statement,
and an edit that changes a value of its table, fail in the theorem about that
function. What is said of the whole table follows from the two. Mathlib is imported
so that the gate counts the heartbeats of each theorem.
-/

open Aeneas
open Aeneas.Std hiding Error
open Aeneas.Std.Result
open KalyxGen.RegistryItems
open Kalyx.Spec.Registry hiding registry items
open Kalyx.Statements.RegistryItems

namespace Kalyx.Proofs.RegistryItems.Refinement

/-! ## Faithful functions -/

/-- A function that `back` undoes is faithful. -/
private theorem faithful_of_inverse {A B : Type} {of : A → B} (back : B → A)
    (inverse : ∀ a : A, back (of a) = a) : Faithful of :=
  fun a1 a2 => ⟨fun h => (inverse a1).symm.trans ((congrArg back h).trans (inverse a2)),
    congrArg of⟩

/-- A faithful function is faithful on lists. -/
private theorem list_map {A B : Type} {of : A → B} (h : Faithful of) : Faithful (List.map of) :=
  fun _ _ => List.map_inj_right fun a1 a2 => (h a1 a2).1

/-- Arrays are the same when a faithful function gives the same lists. -/
private theorem array_map {A B : Type} {of : A → B} (h : Faithful of) (n : Usize) :
    Faithful fun a : Std.Array A n => a.val.map of :=
  fun a1 a2 => (list_map h _ _).trans (Std.Array.eq_iff a1 a2).symm

/-- The enumeration of a slot is read one to one when `back` gives for each value
of the specification the constructor that stands for it. -/
private theorem reads_slot {A B : Type} {of : A → Option B} {empty : A} (back : B → A)
    (inverse : ∀ a : A, (of a).elim empty back = a) (none : of empty = none)
    (reached : ∀ b : B, of (back b) = some b) : ReadsSlot of empty :=
  ⟨faithful_of_inverse (·.elim empty back) inverse, none, fun b => ⟨back b, reached b⟩⟩

/-! ## The identifiers and the identity list -/

private theorem key_faithful : Faithful keyOf :=
  faithful_of_inverse idOf fun id => by cases id <;> rfl

/-- The identifier of the same name in the code. -/
private def identityIdBack : IdentityId → registry.FunctionIdentityId
  | .sqrtEqRootn => .SqrtEqRootn
  | .rootnOne => .RootnOne
  | .absAbs => .AbsAbs
  | .rootPow => .RootPow
  | .sqrtSq => .SqrtSq
  | .logExp => .LogExp
  | .expLog => .ExpLog
  | .sinAsin => .SinAsin
  | .cosAcos => .CosAcos
  | .tanAtan => .TanAtan

private theorem identityId_faithful : Faithful identityIdOf :=
  faithful_of_inverse identityIdBack fun id => by cases id <;> rfl

/-- The class of the same name in the code. -/
private def identityClassBack : IdentityClass → registry.FunctionIdentityClass
  | .unconditional => .Unconditional
  | .underAssumption => .UnderAssumption
  | .keepsLeftDomain => .KeepsLeftDomain

private theorem identityClass_faithful : Faithful identityClassOf :=
  faithful_of_inverse identityClassBack fun c => by cases c <;> rfl

/-- The condition of the same name in the code. -/
private def identityConditionBack : IdentityCondition → registry.FunctionIdentityCondition
  | .noCondition => .NoCondition
  | .real => .Real
  | .principalStrip => .PrincipalStrip
  | .nonzero => .Nonzero
  | .realUnitInterval => .RealUnitInterval

private theorem identityCondition_faithful : Faithful identityConditionOf :=
  faithful_of_inverse identityConditionBack fun c => by cases c <;> rfl

private theorem identity_faithful : Faithful identityOf := by
  refine fun e1 e2 => ⟨fun h => ?_, congrArg identityOf⟩
  cases e1
  cases e2
  injection h with id cls condition records count
  dsimp only at id cls condition records count
  rw [(identityId_faithful _ _).1 id, (identityClass_faithful _ _).1 cls,
    (identityCondition_faithful _ _).1 condition, (array_map key_faithful _ _ _).1 records,
    UScalar.eq_of_val_eq count]

/-! ## The enumerations of the filled slots -/

private theorem domain_reads : ReadsSlot domainOf .Empty :=
  reads_slot (fun
      | .total => .Total | .cosineNonzero => .CosineNonzero
      | .realUnitInterval => .RealUnitInterval | .real => .Real | .nonzero => .Nonzero
      | .positiveDegree => .PositiveDegree)
    (fun a => by cases a <;> rfl) rfl fun b => by cases b <;> rfl

private theorem support_reads : ReadsSlot supportOf .Empty :=
  reads_slot (fun | .complex => .Complex | .real => .Real)
    (fun a => by cases a <;> rfl) rfl fun b => by cases b <;> rfl

private theorem cut_reads : ReadsSlot cutOf .Empty :=
  reads_slot (fun
      | .noCut => .NoCut | .logarithm => .Logarithm | .root => .Root
      | .rootFromDegreeTwo => .RootFromDegreeTwo)
    (fun a => by cases a <;> rfl) rfl fun b => by cases b <;> rfl

private theorem closedSide_reads : ReadsSlot closedSideOf .Empty :=
  reads_slot (fun | .noCut => .NoCut | .above => .Above)
    (fun a => by cases a <;> rfl) rfl fun b => by cases b <;> rfl

private theorem cutValue_reads : ReadsSlot cutValueOf .Empty :=
  reads_slot (fun | .noCut => .NoCut | .logarithm => .Logarithm | .root => .Root)
    (fun a => by cases a <;> rfl) rfl fun b => by cases b <;> rfl

private theorem principalRange_reads : ReadsSlot principalRangeOf .Empty :=
  reads_slot (fun
      | .singleValued => .SingleValued | .closedHalfPi => .ClosedHalfPi | .zeroToPi => .ZeroToPi
      | .openHalfPi => .OpenHalfPi | .logarithmStrip => .LogarithmStrip
      | .rootArgument => .RootArgument)
    (fun a => by cases a <;> rfl) rfl fun b => by cases b <;> rfl

private theorem pointValue_reads : ReadsSlot pointValueOf .Empty :=
  reads_slot (fun
      | .noValue => .NoValue | .zero => .Zero | .one => .One | .argument => .Argument
      | .zeroPi => .ZeroPi | .halfPi => .HalfPi | .minusHalfPi => .MinusHalfPi | .pi => .Pi
      | .quarterPi => .QuarterPi | .minusQuarterPi => .MinusQuarterPi)
    (fun a => by cases a <;> rfl) rfl fun b => by cases b <;> rfl

private theorem family_reads : ReadsSlot familyOf .Empty :=
  reads_slot (fun
      | .noFamily => .NoFamily | .quarterTurns => .QuarterTurns
      | .principalRoots => .PrincipalRoots | .modulus => .Modulus)
    (fun a => by cases a <;> rfl) rfl fun b => by cases b <;> rfl

private theorem quarterValue_reads : ReadsSlot quarterValueOf .Empty :=
  reads_slot (fun
      | .noQuarterTurns => .NoQuarterTurns | .zero => .Zero | .one => .One | .minusOne => .MinusOne
      | .undefined => .Undefined)
    (fun a => by cases a <;> rfl) rfl fun b => by cases b <;> rfl

private theorem undefinedPoints_reads : ReadsSlot undefinedPointsOf .Empty :=
  reads_slot (fun
      | .noPoints => .NoPoints | .oddHalfPiMultiples => .OddHalfPiMultiples
      | .beyondOneOrImaginary => .BeyondOneOrImaginary | .imaginaryMultiples => .ImaginaryMultiples
      | .zero => .Zero | .excludedDegrees => .ExcludedDegrees)
    (fun a => by cases a <;> rfl) rfl fun b => by cases b <;> rfl

private theorem period_reads : ReadsSlot periodOf .Empty :=
  reads_slot (fun | .noPeriod => .NoPeriod | .twoPi => .TwoPi | .pi => .Pi | .twoPiI => .TwoPiI)
    (fun a => by cases a <;> rfl) rfl fun b => by cases b <;> rfl

private theorem parity_reads : ReadsSlot parityOf .Empty :=
  reads_slot (fun
      | .noParity => .NoParity | .odd => .Odd | .even => .Even | .reflection => .Reflection)
    (fun a => by cases a <;> rfl) rfl fun b => by cases b <;> rfl

private theorem signRule_reads : ReadsSlot signRuleOf .Empty :=
  reads_slot (fun | .noSignRule => .NoSignRule | .modulus => .Modulus)
    (fun a => by cases a <;> rfl) rfl fun b => by cases b <;> rfl

private theorem conjugation_reads : ReadsSlot conjugationOf .Empty :=
  reads_slot (fun | .onDomain => .OnDomain | .offCut => .OffCut)
    (fun a => by cases a <;> rfl) rfl fun b => by cases b <;> rfl

private theorem zerosAndPoles_reads : ReadsSlot zerosAndPolesOf .Empty :=
  reads_slot (fun
      | .multiplesOfPi => .MultiplesOfPi | .oddHalfPiMultiples => .OddHalfPiMultiples
      | .tangentZerosAndPoles => .TangentZerosAndPoles | .zeroAtOrigin => .ZeroAtOrigin
      | .zeroAtOne => .ZeroAtOne | .noZeros => .NoZeros)
    (fun a => by cases a <;> rfl) rfl fun b => by cases b <;> rfl

private theorem derivative_reads : ReadsSlot derivativeOf .Empty :=
  reads_slot (fun
      | .cosine => .Cosine | .negativeSine => .NegativeSine
      | .inverseCosineSquared => .InverseCosineSquared | .arcsine => .Arcsine
      | .arccosine => .Arccosine | .arctangent => .Arctangent | .itself => .Itself
      | .reciprocal => .Reciprocal | .rootPower => .RootPower | .sign => .Sign)
    (fun a => by cases a <;> rfl) rfl fun b => by cases b <;> rfl

private theorem region_reads : ReadsSlot regionOf .Empty :=
  reads_slot (fun
      | .domain => .Domain | .offCutOrRealDomain => .OffCutOrRealDomain
      | .offCutOrRealNonzero => .OffCutOrRealNonzero
      | .realOpenUnitInterval => .RealOpenUnitInterval | .realLine => .RealLine
      | .realNonzero => .RealNonzero)
    (fun a => by cases a <;> rfl) rfl fun b => by cases b <;> rfl

private theorem expansion_reads : ReadsSlot expansionOf .Empty :=
  reads_slot (fun
      | .exponentialRecurrence => .ExponentialRecurrence | .sineRecurrence => .SineRecurrence
      | .cosineRecurrence => .CosineRecurrence | .logarithmIntegral => .LogarithmIntegral
      | .tangentQuotient => .TangentQuotient | .rootComposition => .RootComposition
      | .arcsineIntegral => .ArcsineIntegral | .arccosineIntegral => .ArccosineIntegral
      | .arctangentIntegral => .ArctangentIntegral | .modulusSign => .ModulusSign)
    (fun a => by cases a <;> rfl) rfl fun b => by cases b <;> rfl

private theorem poleExpansion_reads : ReadsSlot poleExpansionOf .Empty :=
  reads_slot (fun | .noPoles => .NoPoles | .tangentQuotient => .TangentQuotient)
    (fun a => by cases a <;> rfl) rfl fun b => by cases b <;> rfl

private theorem kernel_reads : ReadsSlot kernelOf .Empty :=
  reads_slot (fun
      | .sine => .Sine | .cosine => .Cosine | .tangent => .Tangent | .arcsine => .Arcsine
      | .arccosine => .Arccosine | .arctangent => .Arctangent | .exponential => .Exponential
      | .logarithm => .Logarithm | .root => .Root | .modulus => .Modulus)
    (fun a => by cases a <;> rfl) rfl fun b => by cases b <;> rfl

private theorem requirement_reads : ReadsSlot requirementOf .Empty :=
  reads_slot (fun | .noRequirement => .NoRequirement | .realEnclosure => .RealEnclosure)
    (fun a => by cases a <;> rfl) rfl fun b => by cases b <;> rfl

private theorem taylorModel_reads : ReadsSlot taylorModelOf .Empty :=
  reads_slot (fun | .eligible => .Eligible | .notEligible => .NotEligible)
    (fun a => by cases a <;> rfl) rfl fun b => by cases b <;> rfl

private theorem binary64_reads : ReadsSlot binary64Of .Empty :=
  reads_slot (fun
      | .sine => .Sine | .cosine => .Cosine | .tangent => .Tangent | .arcsine => .Arcsine
      | .arccosine => .Arccosine | .arctangent => .Arctangent | .exponential => .Exponential
      | .logarithm => .Logarithm | .squareRoot => .SquareRoot | .principalRoot => .PrincipalRoot
      | .absoluteValue => .AbsoluteValue)
    (fun a => by cases a <;> rfl) rfl fun b => by cases b <;> rfl

private theorem analyticity_reads : ReadsSlot analyticityOf .Empty :=
  reads_slot (fun
      | .entire => .Entire | .meromorphic => .Meromorphic
      | .realAnalyticOnOpenUnitInterval => .RealAnalyticOnOpenUnitInterval
      | .realAnalyticOnReals => .RealAnalyticOnReals | .offCut => .OffCut
      | .notAnalytic => .NotAnalytic)
    (fun a => by cases a <;> rfl) rfl fun b => by cases b <;> rfl

private theorem inference_reads : ReadsSlot inferenceOf .Empty :=
  reads_slot (fun
      | .realValued => .RealValued | .realOnReals => .RealOnReals | .modulus => .Modulus
      | .exponential => .Exponential | .logarithm => .Logarithm | .root => .Root)
    (fun a => by cases a <;> rfl) rfl fun b => by cases b <;> rfl

/-! ## The labels of a record -/

/-- Each enumeration of an exempt slot stands for the empty label of its slot. -/
private theorem exempt : (∀ x, branchExpansionOf x = .empty .branchExpansion) ∧
    (∀ slot x, atInfinityOf slot x = .empty slot) ∧
    (∀ x, antiderivativeOf x = .empty .antiderivative) ∧
    (∀ x, integrationResultOf x = .empty .integrationResult) ∧
    (∀ x, derivativeFamilyOf x = .empty .derivativeFamily) ∧
    (∀ x, summationOf x = .empty .summation) ∧ (∀ x, inversionOf x = .empty .inversion) ∧
    (∀ x, limitRuleOf x = .empty .limitRule) ∧ (∀ x, outputNameOf x = .empty .outputName) ∧
    ∀ x, dimensionsOf x = .empty .dimensions := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_2 => intro _ x; cases x; rfl
  all_goals intro x; cases x; rfl

/-- The label of a filled slot gives back the field that it was read from. -/
private theorem label {A B : Type} {of : A → Option B} {empty : A} (h : ReadsSlot of empty)
    {slot : Slot} {mk : B → Label} (injective : ∀ {b1 b2}, mk b1 = mk b2 → b1 = b2)
    (filled : ∀ b, mk b ≠ .empty slot) {a1 a2 : A}
    (e : (of a1).elim (.empty slot) mk = (of a2).elim (.empty slot) mk) : a1 = a2 := by
  refine (h.1 a1 a2).1 ?_
  cases h1 : of a1 <;> cases h2 : of a2 <;> rw [h1, h2] at e
  · exact absurd e.symm (filled _)
  · exact absurd e (filled _)
  · exact congrArg some (injective e)

/-- The slot of the label that stands for a value or for none. -/
private theorem slot_elim {B : Type} (x : Option B) (l : Label) (mk : B → Label) :
    (x.elim l mk).slot = x.elim l.slot fun b => (mk b).slot := by
  cases x <;> rfl

private theorem elim_same {B : Type} (x : Option B) (slot : Slot) :
    (x.elim slot fun _ => slot) = slot := by
  cases x <;> rfl

private theorem four_turns (turns : Std.Array registry.FunctionQuarterValue 4#usize) :
    ∃ a b c d, turns.val = [a, b, c, d] := by
  have length : turns.val.length = 4 := by simp
  match turns.val, length with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

/-- The entries of the quarter-turn table that a list of labels was read from. -/
private def turnsBack : List Label → List (Option QuarterValue)
  | [.quarterTurns ⟨a, b, c, d⟩] => [some a, some b, some c, some d]
  | [.empty _] => [none, none, none, none]
  | labels => labels.map fun
    | .quarterTurns ⟨a, _, _, _⟩ => some a
    | _ => none

private theorem turns_faithful : Faithful turnLabelsOf := by
  have back (turns) : turnsBack (turnLabelsOf turns) = turns.val.map quarterValueOf := by
    obtain ⟨a, b, c, d, h⟩ := four_turns turns
    unfold turnLabelsOf
    rw [h]
    simp only [List.map_cons, List.map_nil]
    generalize quarterValueOf a = a
    generalize quarterValueOf b = b
    generalize quarterValueOf c = c
    generalize quarterValueOf d = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  exact fun t1 t2 => ⟨fun h => (array_map quarterValue_reads.1 _ _ _).1
    ((back t1).symm.trans ((congrArg turnsBack h).trans (back t2))), congrArg turnLabelsOf⟩

private theorem items_faithful : Faithful itemsOf := by
  refine fun i j => ⟨fun h => ?_, congrArg itemsOf⟩
  unfold itemsOf at h
  obtain ⟨h, -⟩ := List.append_inj' h rfl
  obtain ⟨h, h3⟩ := List.append_inj' h rfl
  obtain ⟨h1, h2⟩ := List.append_inj h rfl
  simp only [List.cons.injEq, and_true] at h1 h3
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := h3
  rcases i with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩, ⟨⟩, ⟨⟩,
    _, _, _, _, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, _, _⟩
  rcases j with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩, ⟨⟩, ⟨⟩,
    _, _, _, _, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, _, _⟩
  exact (registry.FunctionItems.mk.injEq ..).mpr
    ⟨label domain_reads Label.domain.inj nofun a1,
      label support_reads Label.support.inj nofun a2,
      label cut_reads Label.cut.inj nofun a3,
      label closedSide_reads Label.closedSide.inj nofun a4,
      label cutValue_reads Label.cutValue.inj nofun a5,
      label principalRange_reads Label.principalRange.inj nofun a6,
      label pointValue_reads Label.atZero.inj nofun a7,
      label pointValue_reads Label.atOne.inj nofun a8,
      label pointValue_reads Label.atMinusOne.inj nofun a9,
      label pointValue_reads Label.atUnit.inj nofun a10,
      label family_reads Label.family.inj nofun a11,
      (turns_faithful _ _).1 h2,
      label undefinedPoints_reads Label.undefinedPoints.inj nofun b1,
      label period_reads Label.period.inj nofun b2, label parity_reads Label.parity.inj nofun b3,
      label signRule_reads Label.signRule.inj nofun b4,
      label conjugation_reads Label.conjugation.inj nofun b5,
      label zerosAndPoles_reads Label.zerosAndPoles.inj nofun b6,
      label derivative_reads Label.derivative.inj nofun b7,
      label region_reads Label.region.inj nofun b8,
      label expansion_reads Label.expansion.inj nofun b9,
      label poleExpansion_reads Label.poleExpansion.inj nofun b10, rfl, rfl, rfl,
      label kernel_reads Label.kernel.inj nofun b11,
      label requirement_reads Label.requirement.inj nofun b12,
      label taylorModel_reads Label.taylorModel.inj nofun b13,
      label binary64_reads Label.binary64.inj nofun b14, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      label analyticity_reads Label.analyticity.inj nofun b15,
      label inference_reads Label.inference.inj nofun b16⟩

/-- A quarter-turn table has one label exactly when it is whole. -/
private theorem turn_slots (turns : Std.Array registry.FunctionQuarterValue 4#usize) :
    (turnLabelsOf turns).map (·.slot) = [.quarterTurns] ↔ WholeTable turns := by
  obtain ⟨a, b, c, d, h⟩ := four_turns turns
  have empty (x : registry.FunctionQuarterValue) : x = .Empty ↔ quarterValueOf x = none := by
    rw [← quarterValue_reads.2.1]
    exact (quarterValue_reads.1 _ _).symm
  unfold turnLabelsOf WholeTable
  rw [h]
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, ne_eq, empty]
  generalize quarterValueOf a = a
  generalize quarterValueOf b = b
  generalize quarterValueOf c = c
  generalize quarterValueOf d = d
  cases a <;> cases b <;> cases c <;> cases d <;> simp [turnLabelOf, Label.slot]

/-- The list has the filled and then the exempt slots exactly when the table of
the quarter turns is whole. -/
private theorem item_slots (i : registry.FunctionItems) :
    (itemsOf i).map (·.slot) = filledSlots ++ exemptSlots ↔ WholeTable i.quarter_turns := by
  have slots : (itemsOf i).map (·.slot) = filledSlots.take 11 ++
      (turnLabelsOf i.quarter_turns).map (·.slot) ++ (filledSlots.drop 12 ++ exemptSlots) := by
    have h1 : filledSlots.take 11 = [.domain, .support, .cut, .closedSide, .cutValue,
        .principalRange, .atZero, .atOne, .atMinusOne, .atUnit, .family] := by decide +kernel
    have h2 : filledSlots.drop 12 = [.undefinedPoints, .period, .parity, .signRule, .conjugation,
        .zerosAndPoles, .derivative, .region, .expansion, .poleExpansion, .kernel, .requirement,
        .taylorModel, .binary64, .analyticity, .inference] := by decide +kernel
    unfold itemsOf exemptSlots
    simp only [h1, h2, List.map_append, List.map_cons, List.map_nil, slot_elim, exempt,
      List.append_assoc]
    simp only [Label.slot, elim_same]
  have whole : filledSlots ++ exemptSlots =
      filledSlots.take 11 ++ [.quarterTurns] ++ (filledSlots.drop 12 ++ exemptSlots) := by
    decide +kernel
  rw [slots, whole, List.append_left_inj, List.append_right_inj]
  exact turn_slots _

/-- Proves `ItemsRepresentationFaithful`. -/
public theorem itemsRepresentationFaithful : ItemsRepresentationFaithful := by
  exact ⟨⟨key_faithful, fun key => by cases key <;> rfl⟩,
    ⟨identityId_faithful, fun x => ⟨identityIdBack x, by cases x <;> rfl⟩,
      fun id => by cases id <;> simp [identityIds]⟩,
    ⟨identityClass_faithful, fun x => ⟨identityClassBack x, by cases x <;> rfl⟩⟩,
    ⟨identityCondition_faithful, fun x => ⟨identityConditionBack x, by cases x <;> rfl⟩⟩,
    ⟨domain_reads, support_reads, cut_reads, closedSide_reads, cutValue_reads,
      principalRange_reads, pointValue_reads, family_reads, quarterValue_reads,
      undefinedPoints_reads, period_reads, parity_reads, signRule_reads, conjugation_reads,
      zerosAndPoles_reads, derivative_reads, region_reads, expansion_reads, poleExpansion_reads,
      kernel_reads, requirement_reads, taylorModel_reads, binary64_reads, analyticity_reads,
      inference_reads⟩,
    exempt, items_faithful, item_slots, identity_faithful⟩

/-! ## The two functions -/

private theorem array_index {A : Type} {n : Usize} (a : Std.Array A n) (i : Usize) {x : A}
    (h : a.val[i.val]? = some x) : Std.Array.index_usize a i = ok x := by
  simp [Std.Array.index_usize, h]

/-- Proves `ItemsRefine`. -/
public theorem itemsRefine : ItemsRefine := by
  intro id
  unfold registry.items
  have read (i : Usize) {expected : List Label}
      (h : registry.ITEMS.val[i.val]?.map itemsOf = some expected) :
      ReturnsAs itemsOf (Std.Array.index_usize registry.ITEMS i) expected := by
    obtain ⟨r, hr, same⟩ := Option.map_eq_some_iff.1 h
    exact ⟨r, array_index _ _ hr, same⟩
  cases id <;> exact read _ (by decide +kernel)

/-- Proves `IdentityRefines`. -/
public theorem identityRefines : IdentityRefines := by
  intro id
  unfold registry.identity
  have read (i : Usize) {found : Option IdentityEntry} (present : found.isSome)
      (h : registry.IDENTITIES.val[i.val]?.map identityOf = found) :
      ∃ entry, Std.Array.index_usize registry.IDENTITIES i = ok entry ∧
        found = some (identityOf entry) := by
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 present
    obtain ⟨entry, hr, same⟩ := Option.map_eq_some_iff.1 (h.trans he)
    exact ⟨entry, array_index _ _ hr, he.trans (congrArg _ same.symm)⟩
  cases id <;> exact read _ (by decide +kernel) (by decide +kernel)

/-! ## The table of the code -/

/-- Proves `CodeTableIsRegistry`. -/
public theorem codeTableIsRegistry : CodeTableIsRegistry := by
  refine (Table.mk.injEq ..).mpr ⟨funext fun key => ?_, ?_⟩
  · obtain ⟨i, call, labels⟩ := itemsRefine (idOf key)
    rw [itemsRepresentationFaithful.1.2 key] at labels
    simp only [call, match.ok]
    exact labels
  · have entry (id : registry.FunctionIdentityId) :
        (match (registry.identity id).match with
          | .ok entry => [identityOf entry]
          | _ => []) = (identities.find? (·.id = identityIdOf id)).toList := by
      obtain ⟨entry, call, found⟩ := identityRefines id
      simp only [call, match.ok, found, Option.toList_some]
    exact (congrArg (identityIds.flatMap ·) (funext entry)).trans (by decide +kernel)

/-- Proves `CodeFactsHold`. -/
public theorem codeFactsHold : CodeFactsHold := by
  have table : codeTable = Kalyx.Spec.Registry.registry := codeTableIsRegistry
  unfold CodeFactsHold
  rw [table]
  have facts := Registry.Verified.verifiedFacts
  exact ⟨facts.1, facts.2.1, facts.2.2.1⟩

end Kalyx.Proofs.RegistryItems.Refinement
