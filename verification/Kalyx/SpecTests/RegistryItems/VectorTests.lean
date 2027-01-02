module

public meta import Kalyx.Statements.RegistryItems.Refinement
public meta import Kalyx.Statements.RegistryItems.Vectors

/-!
# Function registry: the items and identities of the code on their vectors

The 21 vectors of `ItemsVectorWitnesses`, run when this module is built, so that
they are checked whether that statement is proved yet or not. Each is compared
twice: what the function that Aeneas translates from `src/registry.rs` returns,
and what the specification gives for the same input. The translated types have no
decidable equality, so the comparison is one of their readings. All 429 cells of
the items and the ten entries of the identity list are compared, and the table
that is read from the code with the registry.

A reading that exchanges two names, or two fields of one enumeration, loses
nothing, so `ItemsRepresentationFaithful` allows it, and such a pair in the code
and in the reading would pass the comparison of the cells. The last two sections
compare each constructor of the 35 slot enumerations, of the identifiers and of
the three enumerations of the identities with the one of its name, and each field
with the slot of its name.
-/

namespace Kalyx.SpecTests.RegistryItems.VectorTests

open Aeneas
open Aeneas.Std hiding Error
open KalyxGen.RegistryItems
open Kalyx.Spec.Registry
open Kalyx.Statements.RegistryItems

/-- What a call returns, `none` when it does not return normally. -/
meta def returned {A : Type} (call : Result A) : Option A :=
  match call.match with
  | .ok a => some a
  | _ => none

/-! ## The vectors -/

/-- The eleven keys in the order of the contract. -/
meta def keys : List Key :=
  [.sin, .cos, .tan, .asin, .acos, .atan, .exp, .log, .sqrt, .rootn, .abs]

-- The items of the 11 records: what the code returns, the vector, and the
-- specification, 39 labels each.
#guard Vectors.items.length == 11 && Vectors.items.map (fun v => keyOf v.1) == keys
#guard Vectors.items.all fun v => (returned (registry.items v.1)).map itemsOf == some (itemsOf v.2)
#guard Vectors.items.all fun v => itemsOf v.2 == items (keyOf v.1)
#guard (Vectors.items.flatMap fun v => itemsOf v.2).length == 11 * 39
#guard Vectors.items.all fun v =>
  ((itemsOf v.2).filter fun label => label == .empty label.slot).map (·.slot) == exemptSlots

-- The 10 entries of the identity list, the same way, with the records at both
-- positions.
#guard Vectors.identities.length == 10
#guard Vectors.identities.all fun v =>
  (returned (registry.identity v.1)).map identityOf == some (identityOf v.2)
#guard Vectors.identities.map (fun v => identityOf v.2) == identities
#guard Vectors.identities.map (fun v => identityIdOf v.1) == identities.map (·.id)

/-! ## The table of the code -/

#guard keys.all fun key => codeTable.items key == items key
#guard codeTable.identities == registry.identities
#guard codeTable.facts.length == 247 && codeTable.facts == registry.facts

/-! ## Each field stands for the slot of its name -/

/-- Items with a value in one field and `Empty` in all others, each with the label
that this value is: one for each of the 27 filled fields that are no table. -/
meta def singles : List (registry.FunctionItems × Label) :=
  [({ Vectors.empty with domain := .PositiveDegree }, .domain .positiveDegree),
    ({ Vectors.empty with support := .Real }, .support .real),
    ({ Vectors.empty with cut := .RootFromDegreeTwo }, .cut .rootFromDegreeTwo),
    ({ Vectors.empty with closed_side := .Above }, .closedSide .above),
    ({ Vectors.empty with cut_value := .Root }, .cutValue .root),
    ({ Vectors.empty with principal_range := .RootArgument }, .principalRange .rootArgument),
    ({ Vectors.empty with at_zero := .MinusQuarterPi }, .atZero .minusQuarterPi),
    ({ Vectors.empty with at_one := .MinusQuarterPi }, .atOne .minusQuarterPi),
    ({ Vectors.empty with at_minus_one := .MinusQuarterPi }, .atMinusOne .minusQuarterPi),
    ({ Vectors.empty with at_unit := .MinusQuarterPi }, .atUnit .minusQuarterPi),
    ({ Vectors.empty with family := .Modulus }, .family .modulus),
    ({ Vectors.empty with undefined_points := .ExcludedDegrees },
      .undefinedPoints .excludedDegrees),
    ({ Vectors.empty with period := .TwoPiI }, .period .twoPiI),
    ({ Vectors.empty with parity := .Reflection }, .parity .reflection),
    ({ Vectors.empty with sign_rule := .Modulus }, .signRule .modulus),
    ({ Vectors.empty with conjugation := .OffCut }, .conjugation .offCut),
    ({ Vectors.empty with zeros_and_poles := .NoZeros }, .zerosAndPoles .noZeros),
    ({ Vectors.empty with derivative := .Sign }, .derivative .sign),
    ({ Vectors.empty with region := .RealNonzero }, .region .realNonzero),
    ({ Vectors.empty with expansion := .ModulusSign }, .expansion .modulusSign),
    ({ Vectors.empty with pole_expansion := .TangentQuotient }, .poleExpansion .tangentQuotient),
    ({ Vectors.empty with kernel := .Modulus }, .kernel .modulus),
    ({ Vectors.empty with requirement := .RealEnclosure }, .requirement .realEnclosure),
    ({ Vectors.empty with taylor_model := .NotEligible }, .taylorModel .notEligible),
    ({ Vectors.empty with binary64 := .AbsoluteValue }, .binary64 .absoluteValue),
    ({ Vectors.empty with analyticity := .NotAnalytic }, .analyticity .notAnalytic),
    ({ Vectors.empty with inference := .Root }, .inference .root)]

-- The list of labels has that label in its slot, and an empty label in every other.
#guard singles.length == 27 && (itemsOf Vectors.empty) == (filledSlots ++ exemptSlots).map .empty
#guard singles.all fun v => itemsOf v.1 ==
  (filledSlots ++ exemptSlots).map fun slot => if v.2.slot = slot then v.2 else .empty slot

/-- Items with this quarter-turn table and `Empty` in all other fields. -/
meta def withTurns (a b c d : registry.FunctionQuarterValue) : registry.FunctionItems :=
  { Vectors.empty with quarter_turns := Array.make 4#usize [a, b, c, d] }

/-- The labels of the quarter-turn slot in a list of labels. -/
meta def turnsIn (labels : List Label) : List Label := labels.filter (·.slot = .quarterTurns)

-- The four entries of the quarter-turn table go to the four turns in their order. A
-- table with `Empty` beside other entries has four labels, and differs from every
-- table of the specification and from the other such tables.
#guard turnsIn (itemsOf (withTurns .Zero .One .MinusOne .Undefined)) ==
  [.quarterTurns ⟨.zero, .one, .minusOne, .undefined⟩]
#guard turnsIn (itemsOf (withTurns .Empty .Zero .Empty .Empty)) ==
  [.empty .quarterTurns, .quarterTurns ⟨.zero, .zero, .zero, .zero⟩, .empty .quarterTurns,
    .empty .quarterTurns]
#guard (itemsOf (withTurns .Zero .One .Empty .MinusOne)).length == 42 &&
  itemsOf (withTurns .Zero .One .Empty .MinusOne) != itemsOf (withTurns .Zero .One .MinusOne .Empty)

-- The records after the first `count` are read too.
#guard identityOf
    { id := .AbsAbs, «class» := .Unconditional, condition := .NoCondition,
      records := Array.make 2#usize [.Abs, .Sin], count := 1#usize } ==
  ⟨.absAbs, .unconditional, .noCondition, [.abs, .sin], 1⟩

/-! ## Each constructor stands for the one of its name -/

/-- The values `code` stand under `of` for the values `spec`, in that order. -/
meta def same {A B : Type} [BEq B] (of : A → B) (code : List A) (spec : List B) : Bool :=
  code.map of == spec

/-- The same for the enumeration of a filled slot, whose constructor `Empty` is
`empty` and stands for no value. -/
meta def slot {A B : Type} [BEq B] (of : A → Option B) (empty : A) (code : List A)
    (spec : List B) : Bool :=
  of empty == none && same of code (spec.map some)

-- The 25 enumerations of the filled slots, 131 constructors beside `Empty`.
#guard slot domainOf .Empty
  [.Total, .CosineNonzero, .RealUnitInterval, .Real, .Nonzero, .PositiveDegree]
  [.total, .cosineNonzero, .realUnitInterval, .real, .nonzero, .positiveDegree]
#guard slot supportOf .Empty [.Complex, .Real] [.complex, .real]
#guard slot cutOf .Empty [.NoCut, .Logarithm, .Root, .RootFromDegreeTwo]
  [.noCut, .logarithm, .root, .rootFromDegreeTwo]
#guard slot closedSideOf .Empty [.NoCut, .Above] [.noCut, .above]
#guard slot cutValueOf .Empty [.NoCut, .Logarithm, .Root] [.noCut, .logarithm, .root]
#guard slot principalRangeOf .Empty
  [.SingleValued, .ClosedHalfPi, .ZeroToPi, .OpenHalfPi, .LogarithmStrip, .RootArgument]
  [.singleValued, .closedHalfPi, .zeroToPi, .openHalfPi, .logarithmStrip, .rootArgument]
#guard slot pointValueOf .Empty
  [.NoValue, .Zero, .One, .Argument, .ZeroPi, .HalfPi, .MinusHalfPi, .Pi, .QuarterPi,
    .MinusQuarterPi]
  [.noValue, .zero, .one, .argument, .zeroPi, .halfPi, .minusHalfPi, .pi, .quarterPi,
    .minusQuarterPi]
#guard slot familyOf .Empty [.NoFamily, .QuarterTurns, .PrincipalRoots, .Modulus]
  [.noFamily, .quarterTurns, .principalRoots, .modulus]
#guard slot quarterValueOf .Empty [.NoQuarterTurns, .Zero, .One, .MinusOne, .Undefined]
  [.noQuarterTurns, .zero, .one, .minusOne, .undefined]
#guard slot undefinedPointsOf .Empty
  [.NoPoints, .OddHalfPiMultiples, .BeyondOneOrImaginary, .ImaginaryMultiples, .Zero,
    .ExcludedDegrees]
  [.noPoints, .oddHalfPiMultiples, .beyondOneOrImaginary, .imaginaryMultiples, .zero,
    .excludedDegrees]
#guard slot periodOf .Empty [.NoPeriod, .TwoPi, .Pi, .TwoPiI] [.noPeriod, .twoPi, .pi, .twoPiI]
#guard slot parityOf .Empty [.NoParity, .Odd, .Even, .Reflection]
  [.noParity, .odd, .even, .reflection]
#guard slot signRuleOf .Empty [.NoSignRule, .Modulus] [.noSignRule, .modulus]
#guard slot conjugationOf .Empty [.OnDomain, .OffCut] [.onDomain, .offCut]
#guard slot zerosAndPolesOf .Empty
  [.MultiplesOfPi, .OddHalfPiMultiples, .TangentZerosAndPoles, .ZeroAtOrigin, .ZeroAtOne, .NoZeros]
  [.multiplesOfPi, .oddHalfPiMultiples, .tangentZerosAndPoles, .zeroAtOrigin, .zeroAtOne, .noZeros]
#guard slot derivativeOf .Empty
  [.Cosine, .NegativeSine, .InverseCosineSquared, .Arcsine, .Arccosine, .Arctangent, .Itself,
    .Reciprocal, .RootPower, .Sign]
  [.cosine, .negativeSine, .inverseCosineSquared, .arcsine, .arccosine, .arctangent, .itself,
    .reciprocal, .rootPower, .sign]
#guard slot regionOf .Empty
  [.Domain, .OffCutOrRealDomain, .OffCutOrRealNonzero, .RealOpenUnitInterval, .RealLine,
    .RealNonzero]
  [.domain, .offCutOrRealDomain, .offCutOrRealNonzero, .realOpenUnitInterval, .realLine,
    .realNonzero]
#guard slot expansionOf .Empty
  [.ExponentialRecurrence, .SineRecurrence, .CosineRecurrence, .LogarithmIntegral, .TangentQuotient,
    .RootComposition, .ArcsineIntegral, .ArccosineIntegral, .ArctangentIntegral, .ModulusSign]
  [.exponentialRecurrence, .sineRecurrence, .cosineRecurrence, .logarithmIntegral, .tangentQuotient,
    .rootComposition, .arcsineIntegral, .arccosineIntegral, .arctangentIntegral, .modulusSign]
#guard slot poleExpansionOf .Empty [.NoPoles, .TangentQuotient] [.noPoles, .tangentQuotient]
#guard slot kernelOf .Empty
  [.Sine, .Cosine, .Tangent, .Arcsine, .Arccosine, .Arctangent, .Exponential, .Logarithm, .Root,
    .Modulus]
  [.sine, .cosine, .tangent, .arcsine, .arccosine, .arctangent, .exponential, .logarithm, .root,
    .modulus]
#guard slot requirementOf .Empty [.NoRequirement, .RealEnclosure] [.noRequirement, .realEnclosure]
#guard slot taylorModelOf .Empty [.Eligible, .NotEligible] [.eligible, .notEligible]
#guard slot binary64Of .Empty
  [.Sine, .Cosine, .Tangent, .Arcsine, .Arccosine, .Arctangent, .Exponential, .Logarithm,
    .SquareRoot, .PrincipalRoot, .AbsoluteValue]
  [.sine, .cosine, .tangent, .arcsine, .arccosine, .arctangent, .exponential, .logarithm,
    .squareRoot, .principalRoot, .absoluteValue]
#guard slot analyticityOf .Empty
  [.Entire, .Meromorphic, .RealAnalyticOnOpenUnitInterval, .RealAnalyticOnReals, .OffCut,
    .NotAnalytic]
  [.entire, .meromorphic, .realAnalyticOnOpenUnitInterval, .realAnalyticOnReals, .offCut,
    .notAnalytic]
#guard slot inferenceOf .Empty
  [.RealValued, .RealOnReals, .Modulus, .Exponential, .Logarithm, .Root]
  [.realValued, .realOnReals, .modulus, .exponential, .logarithm, .root]

-- The 10 enumerations of the exempt slots, which have the constructor `Empty` alone.
#guard [branchExpansionOf .Empty, atInfinityOf .atPlusInfinity .Empty,
    atInfinityOf .atMinusInfinity .Empty, antiderivativeOf .Empty, integrationResultOf .Empty,
    derivativeFamilyOf .Empty, summationOf .Empty, inversionOf .Empty, limitRuleOf .Empty,
    outputNameOf .Empty, dimensionsOf .Empty] == exemptSlots.map .empty

-- The identifiers of the records and the three enumerations of the identities.
#guard same keyOf [.Sin, .Cos, .Tan, .Asin, .Acos, .Atan, .Exp, .Log, .Sqrt, .Rootn, .Abs]
  [.sin, .cos, .tan, .asin, .acos, .atan, .exp, .log, .sqrt, .rootn, .abs]
#guard same identityIdOf
  [.SqrtEqRootn, .RootnOne, .AbsAbs, .RootPow, .SqrtSq, .LogExp, .ExpLog, .SinAsin, .CosAcos,
    .TanAtan]
  [.sqrtEqRootn, .rootnOne, .absAbs, .rootPow, .sqrtSq, .logExp, .expLog, .sinAsin, .cosAcos,
    .tanAtan]
#guard same identityClassOf [.Unconditional, .UnderAssumption, .KeepsLeftDomain]
  [.unconditional, .underAssumption, .keepsLeftDomain]
#guard same identityConditionOf [.NoCondition, .Real, .PrincipalStrip, .Nonzero, .RealUnitInterval]
  [.noCondition, .real, .principalStrip, .nonzero, .realUnitInterval]
#guard keys.map (fun key => keyOf (idOf key)) == keys

end Kalyx.SpecTests.RegistryItems.VectorTests
