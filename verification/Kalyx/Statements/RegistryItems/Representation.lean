module

public import KalyxGen.RegistryItems.Funs
public import Kalyx.Spec.Registry.Items

/-!
# Function registry, items and identities: representation

How the slots and the identity list of the function registry
(`src/registry.rs`), as Aeneas translates them into `KalyxGen.RegistryItems`,
stand for values of their specification, `Kalyx.Spec.Registry.Items`. A type
written with the module name of the source, such as `registry.FunctionDomain`, is
the translated Rust type, and the plain name, `Domain`, is the type of the
specification.

- Each of the 25 enumerations of the filled slots has one function, such as
  `domainOf`. It sends each constructor to the one of its name, and `Empty`,
  which the enumeration of the specification does not have, to `none`.
- The ten enumerations of the exempt slots have the constructor `Empty` alone,
  which stands for the empty label of its slot.
- `itemsOf` reads the 39 fields of `FunctionItems` as the list of labels that
  the specification writes: the 28 filled slots in the order of the contract and
  then the 11 exempt ones. A field with a value is the label of its slot with
  that value, and a field with `Empty` is `Label.empty` of its slot.
- `identityOf` reads the five fields of an entry of the identity list.

Every constructor is written out, so a variant added to the code does not
compile here before it is read.

Two parts of the code have another shape than in the specification:

- The quarter-turn table is an array of four entries in the code and one label
  with four values in the specification. Each entry of the code can be `Empty` on
  its own, and a table of the specification is empty as a whole or not at all.
  `turnLabelsOf` reads a table without `Empty` as the one label with its four
  values, and a table of four `Empty` as the one empty label of the slot. A table
  in which some entries are `Empty` and others are not has no label in the
  specification. It is read as four labels, one for each entry, so the list of
  its record has 42 labels instead of 39 and is that of no record of the
  specification.
- An entry of the identity list names its records in the first `count` positions
  of an array of two, and the contract fixes the positions after them too: they
  repeat the first record. `identityOf` reads both positions, whatever `count` is.

None of these functions loses anything, which `ItemsRepresentationFaithful` in
`Kalyx.Statements.RegistryItems.Refinement` states.
-/

@[expose] public section

open Aeneas
open Aeneas.Std hiding Error
open KalyxGen.RegistryItems
open Kalyx.Spec.Registry

namespace Kalyx.Statements.RegistryItems

/-! ## Identifiers of the records -/

/-- The key of the same name. -/
def keyOf : registry.FunctionId → Key
  | .Sin => .sin
  | .Cos => .cos
  | .Tan => .tan
  | .Asin => .asin
  | .Acos => .acos
  | .Atan => .atan
  | .Exp => .exp
  | .Log => .log
  | .Sqrt => .sqrt
  | .Rootn => .rootn
  | .Abs => .abs

/-- The identifier of the same name. -/
def idOf : Key → registry.FunctionId
  | .sin => .Sin
  | .cos => .Cos
  | .tan => .Tan
  | .asin => .Asin
  | .acos => .Acos
  | .atan => .Atan
  | .exp => .Exp
  | .log => .Log
  | .sqrt => .Sqrt
  | .rootn => .Rootn
  | .abs => .Abs

/-! ## The enumerations of the filled slots -/

/-- The domain label of the same name. -/
def domainOf : registry.FunctionDomain → Option Domain
  | .Empty => none
  | .Total => some .total
  | .CosineNonzero => some .cosineNonzero
  | .RealUnitInterval => some .realUnitInterval
  | .Real => some .real
  | .Nonzero => some .nonzero
  | .PositiveDegree => some .positiveDegree

/-- The support of the same name. -/
def supportOf : registry.FunctionSupport → Option Support
  | .Empty => none
  | .Complex => some .complex
  | .Real => some .real

/-- The cut of the same name. -/
def cutOf : registry.FunctionCut → Option Cut
  | .Empty => none
  | .NoCut => some .noCut
  | .Logarithm => some .logarithm
  | .Root => some .root
  | .RootFromDegreeTwo => some .rootFromDegreeTwo

/-- The closed side of the same name. -/
def closedSideOf : registry.FunctionClosedSide → Option ClosedSide
  | .Empty => none
  | .NoCut => some .noCut
  | .Above => some .above

/-- The value on the cut of the same name. -/
def cutValueOf : registry.FunctionCutValue → Option CutValue
  | .Empty => none
  | .NoCut => some .noCut
  | .Logarithm => some .logarithm
  | .Root => some .root

/-- The principal range of the same name. -/
def principalRangeOf : registry.FunctionRange → Option PrincipalRange
  | .Empty => none
  | .SingleValued => some .singleValued
  | .ClosedHalfPi => some .closedHalfPi
  | .ZeroToPi => some .zeroToPi
  | .OpenHalfPi => some .openHalfPi
  | .LogarithmStrip => some .logarithmStrip
  | .RootArgument => some .rootArgument

/-- The value of the same name at 0, 1, -1 or `i`; the four slots share the
enumeration. -/
def pointValueOf : registry.FunctionPointValue → Option PointValue
  | .Empty => none
  | .NoValue => some .noValue
  | .Zero => some .zero
  | .One => some .one
  | .Argument => some .argument
  | .ZeroPi => some .zeroPi
  | .HalfPi => some .halfPi
  | .MinusHalfPi => some .minusHalfPi
  | .Pi => some .pi
  | .QuarterPi => some .quarterPi
  | .MinusQuarterPi => some .minusQuarterPi

/-- The value family of the same name. -/
def familyOf : registry.FunctionFamily → Option Family
  | .Empty => none
  | .NoFamily => some .noFamily
  | .QuarterTurns => some .quarterTurns
  | .PrincipalRoots => some .principalRoots
  | .Modulus => some .modulus

/-- The entry of the quarter-turn table of the same name. -/
def quarterValueOf : registry.FunctionQuarterValue → Option QuarterValue
  | .Empty => none
  | .NoQuarterTurns => some .noQuarterTurns
  | .Zero => some .zero
  | .One => some .one
  | .MinusOne => some .minusOne
  | .Undefined => some .undefined

/-- The undefined points of the same name. -/
def undefinedPointsOf : registry.FunctionUndefinedPoints → Option UndefinedPoints
  | .Empty => none
  | .NoPoints => some .noPoints
  | .OddHalfPiMultiples => some .oddHalfPiMultiples
  | .BeyondOneOrImaginary => some .beyondOneOrImaginary
  | .ImaginaryMultiples => some .imaginaryMultiples
  | .Zero => some .zero
  | .ExcludedDegrees => some .excludedDegrees

/-- The period of the same name. -/
def periodOf : registry.FunctionPeriod → Option Period
  | .Empty => none
  | .NoPeriod => some .noPeriod
  | .TwoPi => some .twoPi
  | .Pi => some .pi
  | .TwoPiI => some .twoPiI

/-- The parity of the same name. -/
def parityOf : registry.FunctionParity → Option Parity
  | .Empty => none
  | .NoParity => some .noParity
  | .Odd => some .odd
  | .Even => some .even
  | .Reflection => some .reflection

/-- The sign rule of the same name. -/
def signRuleOf : registry.FunctionSignRule → Option SignRule
  | .Empty => none
  | .NoSignRule => some .noSignRule
  | .Modulus => some .modulus

/-- The conjugate symmetry of the same name. -/
def conjugationOf : registry.FunctionConjugation → Option Conjugation
  | .Empty => none
  | .OnDomain => some .onDomain
  | .OffCut => some .offCut

/-- The zeros and poles of the same name. -/
def zerosAndPolesOf : registry.FunctionZerosAndPoles → Option ZerosAndPoles
  | .Empty => none
  | .MultiplesOfPi => some .multiplesOfPi
  | .OddHalfPiMultiples => some .oddHalfPiMultiples
  | .TangentZerosAndPoles => some .tangentZerosAndPoles
  | .ZeroAtOrigin => some .zeroAtOrigin
  | .ZeroAtOne => some .zeroAtOne
  | .NoZeros => some .noZeros

/-- The derivative formula of the same name. -/
def derivativeOf : registry.FunctionDerivative → Option Derivative
  | .Empty => none
  | .Cosine => some .cosine
  | .NegativeSine => some .negativeSine
  | .InverseCosineSquared => some .inverseCosineSquared
  | .Arcsine => some .arcsine
  | .Arccosine => some .arccosine
  | .Arctangent => some .arctangent
  | .Itself => some .itself
  | .Reciprocal => some .reciprocal
  | .RootPower => some .rootPower
  | .Sign => some .sign

/-- The regions of the same name. -/
def regionOf : registry.FunctionRegion → Option Region
  | .Empty => none
  | .Domain => some .domain
  | .OffCutOrRealDomain => some .offCutOrRealDomain
  | .OffCutOrRealNonzero => some .offCutOrRealNonzero
  | .RealOpenUnitInterval => some .realOpenUnitInterval
  | .RealLine => some .realLine
  | .RealNonzero => some .realNonzero

/-- The regular-point method of the same name. -/
def expansionOf : registry.FunctionExpansion → Option Expansion
  | .Empty => none
  | .ExponentialRecurrence => some .exponentialRecurrence
  | .SineRecurrence => some .sineRecurrence
  | .CosineRecurrence => some .cosineRecurrence
  | .LogarithmIntegral => some .logarithmIntegral
  | .TangentQuotient => some .tangentQuotient
  | .RootComposition => some .rootComposition
  | .ArcsineIntegral => some .arcsineIntegral
  | .ArccosineIntegral => some .arccosineIntegral
  | .ArctangentIntegral => some .arctangentIntegral
  | .ModulusSign => some .modulusSign

/-- The expansion at a pole of the same name. -/
def poleExpansionOf : registry.FunctionPoleExpansion → Option PoleExpansion
  | .Empty => none
  | .NoPoles => some .noPoles
  | .TangentQuotient => some .tangentQuotient

/-- The enclosure kernel of the same name. -/
def kernelOf : registry.FunctionKernel → Option Kernel
  | .Empty => none
  | .Sine => some .sine
  | .Cosine => some .cosine
  | .Tangent => some .tangent
  | .Arcsine => some .arcsine
  | .Arccosine => some .arccosine
  | .Arctangent => some .arctangent
  | .Exponential => some .exponential
  | .Logarithm => some .logarithm
  | .Root => some .root
  | .Modulus => some .modulus

/-- The argument requirement of the same name. -/
def requirementOf : registry.FunctionRequirement → Option Requirement
  | .Empty => none
  | .NoRequirement => some .noRequirement
  | .RealEnclosure => some .realEnclosure

/-- The eligibility for Taylor models of the same name. -/
def taylorModelOf : registry.FunctionTaylorModel → Option TaylorModel
  | .Empty => none
  | .Eligible => some .eligible
  | .NotEligible => some .notEligible

/-- The binary64 entry of the same name. -/
def binary64Of : registry.FunctionBinary64 → Option Binary64
  | .Empty => none
  | .Sine => some .sine
  | .Cosine => some .cosine
  | .Tangent => some .tangent
  | .Arcsine => some .arcsine
  | .Arccosine => some .arccosine
  | .Arctangent => some .arctangent
  | .Exponential => some .exponential
  | .Logarithm => some .logarithm
  | .SquareRoot => some .squareRoot
  | .PrincipalRoot => some .principalRoot
  | .AbsoluteValue => some .absoluteValue

/-- The analyticity of the same name. -/
def analyticityOf : registry.FunctionAnalyticity → Option Analyticity
  | .Empty => none
  | .Entire => some .entire
  | .Meromorphic => some .meromorphic
  | .RealAnalyticOnOpenUnitInterval => some .realAnalyticOnOpenUnitInterval
  | .RealAnalyticOnReals => some .realAnalyticOnReals
  | .OffCut => some .offCut
  | .NotAnalytic => some .notAnalytic

/-- The property inference of the same name. -/
def inferenceOf : registry.FunctionInference → Option Inference
  | .Empty => none
  | .RealValued => some .realValued
  | .RealOnReals => some .realOnReals
  | .Modulus => some .modulus
  | .Exponential => some .exponential
  | .Logarithm => some .logarithm
  | .Root => some .root

/-! ## The items of a record -/

/-- An entry of a quarter-turn table in which some entries are `Empty` and others
are not: the table with this value at all four turns, or the empty label. -/
def turnLabelOf : Option QuarterValue → Label
  | some x => .quarterTurns ⟨x, x, x, x⟩
  | none => .empty .quarterTurns

/-- The labels of a quarter-turn table: one label with its four values, one empty
label for four `Empty`, and otherwise four labels, one for each entry. -/
def turnLabelsOf (turns : Std.Array registry.FunctionQuarterValue 4#usize) : List Label :=
  match turns.val.map quarterValueOf with
  | [some a, some b, some c, some d] => [.quarterTurns ⟨a, b, c, d⟩]
  | [none, none, none, none] => [.empty .quarterTurns]
  | entries => entries.map turnLabelOf

/-- The empty label of an exempt slot for the behaviour at infinity; the two slots
share the enumeration. -/
def atInfinityOf (slot : Slot) : registry.FunctionAtInfinity → Label
  | .Empty => .empty slot

/-- The empty label of the exempt slot `branchExpansion`. -/
def branchExpansionOf : registry.FunctionBranchExpansion → Label
  | .Empty => .empty .branchExpansion

/-- The empty label of the exempt slot `antiderivative`. -/
def antiderivativeOf : registry.FunctionAntiderivative → Label
  | .Empty => .empty .antiderivative

/-- The empty label of the exempt slot `integrationResult`. -/
def integrationResultOf : registry.FunctionIntegrationResult → Label
  | .Empty => .empty .integrationResult

/-- The empty label of the exempt slot `derivativeFamily`. -/
def derivativeFamilyOf : registry.FunctionDerivativeFamily → Label
  | .Empty => .empty .derivativeFamily

/-- The empty label of the exempt slot `summation`. -/
def summationOf : registry.FunctionSummation → Label
  | .Empty => .empty .summation

/-- The empty label of the exempt slot `inversion`. -/
def inversionOf : registry.FunctionInversion → Label
  | .Empty => .empty .inversion

/-- The empty label of the exempt slot `limitRule`. -/
def limitRuleOf : registry.FunctionLimitRule → Label
  | .Empty => .empty .limitRule

/-- The empty label of the exempt slot `outputName`. -/
def outputNameOf : registry.FunctionOutputName → Label
  | .Empty => .empty .outputName

/-- The empty label of the exempt slot `dimensions`. -/
def dimensionsOf : registry.FunctionDimensions → Label
  | .Empty => .empty .dimensions

/-- The items of a record, by its 39 fields: the labels of the filled slots in the
order of the contract, and then those of the exempt slots. -/
def itemsOf (i : registry.FunctionItems) : List Label :=
  [(domainOf i.domain).elim (.empty .domain) .domain,
    (supportOf i.support).elim (.empty .support) .support,
    (cutOf i.cut).elim (.empty .cut) .cut,
    (closedSideOf i.closed_side).elim (.empty .closedSide) .closedSide,
    (cutValueOf i.cut_value).elim (.empty .cutValue) .cutValue,
    (principalRangeOf i.principal_range).elim (.empty .principalRange) .principalRange,
    (pointValueOf i.at_zero).elim (.empty .atZero) .atZero,
    (pointValueOf i.at_one).elim (.empty .atOne) .atOne,
    (pointValueOf i.at_minus_one).elim (.empty .atMinusOne) .atMinusOne,
    (pointValueOf i.at_unit).elim (.empty .atUnit) .atUnit,
    (familyOf i.family).elim (.empty .family) .family] ++
    turnLabelsOf i.quarter_turns ++
    [(undefinedPointsOf i.undefined_points).elim (.empty .undefinedPoints) .undefinedPoints,
      (periodOf i.period).elim (.empty .period) .period,
      (parityOf i.parity).elim (.empty .parity) .parity,
      (signRuleOf i.sign_rule).elim (.empty .signRule) .signRule,
      (conjugationOf i.conjugation).elim (.empty .conjugation) .conjugation,
      (zerosAndPolesOf i.zeros_and_poles).elim (.empty .zerosAndPoles) .zerosAndPoles,
      (derivativeOf i.derivative).elim (.empty .derivative) .derivative,
      (regionOf i.region).elim (.empty .region) .region,
      (expansionOf i.expansion).elim (.empty .expansion) .expansion,
      (poleExpansionOf i.pole_expansion).elim (.empty .poleExpansion) .poleExpansion,
      (kernelOf i.kernel).elim (.empty .kernel) .kernel,
      (requirementOf i.requirement).elim (.empty .requirement) .requirement,
      (taylorModelOf i.taylor_model).elim (.empty .taylorModel) .taylorModel,
      (binary64Of i.binary64).elim (.empty .binary64) .binary64,
      (analyticityOf i.analyticity).elim (.empty .analyticity) .analyticity,
      (inferenceOf i.inference).elim (.empty .inference) .inference] ++
    [branchExpansionOf i.branch_expansion,
      atInfinityOf .atPlusInfinity i.at_plus_infinity,
      atInfinityOf .atMinusInfinity i.at_minus_infinity,
      antiderivativeOf i.antiderivative,
      integrationResultOf i.integration_result,
      derivativeFamilyOf i.derivative_family,
      summationOf i.summation,
      inversionOf i.inversion,
      limitRuleOf i.limit_rule,
      outputNameOf i.output_name,
      dimensionsOf i.dimensions]

/-! ## The identity list -/

/-- The identifier of the same name. -/
def identityIdOf : registry.FunctionIdentityId → IdentityId
  | .SqrtEqRootn => .sqrtEqRootn
  | .RootnOne => .rootnOne
  | .AbsAbs => .absAbs
  | .RootPow => .rootPow
  | .SqrtSq => .sqrtSq
  | .LogExp => .logExp
  | .ExpLog => .expLog
  | .SinAsin => .sinAsin
  | .CosAcos => .cosAcos
  | .TanAtan => .tanAtan

/-- The ten identifiers of the code, in the order of the list. -/
def identityIds : List registry.FunctionIdentityId :=
  [.SqrtEqRootn, .RootnOne, .AbsAbs, .RootPow, .SqrtSq, .LogExp, .ExpLog,
    .SinAsin, .CosAcos, .TanAtan]

/-- The class of the same name. -/
def identityClassOf : registry.FunctionIdentityClass → IdentityClass
  | .Unconditional => .unconditional
  | .UnderAssumption => .underAssumption
  | .KeepsLeftDomain => .keepsLeftDomain

/-- The condition of the same name. -/
def identityConditionOf : registry.FunctionIdentityCondition → IdentityCondition
  | .NoCondition => .noCondition
  | .Real => .real
  | .PrincipalStrip => .principalStrip
  | .Nonzero => .nonzero
  | .RealUnitInterval => .realUnitInterval

/-- An entry of the identity list, by its five fields: both positions of the
records, also those from `count` on. -/
def identityOf (e : registry.FunctionIdentity) : IdentityEntry :=
  { id := identityIdOf e.id
    cls := identityClassOf e.«class»
    condition := identityConditionOf e.condition
    records := e.records.val.map keyOf
    count := e.count.val }

/-! ## Calls -/

/-- The call `call` of a translated function returns normally, which excludes a
panic and an endless loop, and its result stands under `of` for `expected`. -/
def ReturnsAs {A B : Type} (of : A → B) (call : Result A) (expected : B) : Prop :=
  ∃ result : A, call = .ok result ∧ of result = expected

end Kalyx.Statements.RegistryItems

end
