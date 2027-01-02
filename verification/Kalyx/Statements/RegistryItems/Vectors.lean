module

public import Kalyx.Statements.RegistryItems.Representation

/-!
# Function registry, items and identities: concrete results

Vectors for the two functions of `src/registry.rs` that read the slots and the
identity list, with the results that the tables of the registry contract
(`docs/components/registry/contract.md`, "Node, domain and branch cuts" to
"Identity list") prescribe. The results are written in the constructors of the
code and not computed by the specification or read through
`Kalyx.Statements.RegistryItems.Representation`, so they also fix which
constructor of the code stands in which field, by their names.
`ItemsVectorWitnesses` states that the translated functions give them, and
`Kalyx.SpecTests.RegistryItems.VectorTests` evaluates the same lists.
-/

@[expose] public section

open Aeneas
open Aeneas.Std hiding Error
open KalyxGen.RegistryItems

namespace Kalyx.Statements.RegistryItems

namespace Vectors

/-- The items with `Empty` in all 39 fields. Each record below gives the 28 that
the contract fills, and keeps `Empty` in the 11 of the exemption list. -/
def empty : registry.FunctionItems :=
  { domain := .Empty, support := .Empty, cut := .Empty, closed_side := .Empty, cut_value := .Empty,
    principal_range := .Empty, at_zero := .Empty, at_one := .Empty, at_minus_one := .Empty,
    at_unit := .Empty, family := .Empty,
    quarter_turns := Array.make 4#usize [.Empty, .Empty, .Empty, .Empty],
    undefined_points := .Empty, period := .Empty, parity := .Empty, sign_rule := .Empty,
    conjugation := .Empty, zeros_and_poles := .Empty, derivative := .Empty, region := .Empty,
    expansion := .Empty, pole_expansion := .Empty, branch_expansion := .Empty,
    at_plus_infinity := .Empty, at_minus_infinity := .Empty, kernel := .Empty,
    requirement := .Empty, taylor_model := .Empty, binary64 := .Empty, antiderivative := .Empty,
    integration_result := .Empty, derivative_family := .Empty, summation := .Empty,
    inversion := .Empty, limit_rule := .Empty, output_name := .Empty, dimensions := .Empty,
    analyticity := .Empty, inference := .Empty }

/-- The quarter-turn table of a record without the family `QuarterTurns`. -/
def noTurns : Std.Array registry.FunctionQuarterValue 4#usize :=
  Array.make 4#usize [.NoQuarterTurns, .NoQuarterTurns, .NoQuarterTurns, .NoQuarterTurns]

/-- The items of the eleven records, field by field. -/
def items : List (registry.FunctionId × registry.FunctionItems) :=
  [(.Sin,
      { empty with
        domain := .Total, support := .Complex, cut := .NoCut, closed_side := .NoCut,
        cut_value := .NoCut, principal_range := .SingleValued, at_zero := .Zero, at_one := .NoValue,
        at_minus_one := .NoValue, at_unit := .NoValue, family := .QuarterTurns,
        quarter_turns := Array.make 4#usize [.Zero, .One, .Zero, .MinusOne],
        undefined_points := .NoPoints, period := .TwoPi, parity := .Odd, sign_rule := .NoSignRule,
        conjugation := .OnDomain, zeros_and_poles := .MultiplesOfPi, derivative := .Cosine,
        region := .Domain, expansion := .SineRecurrence, pole_expansion := .NoPoles,
        kernel := .Sine, requirement := .NoRequirement, taylor_model := .Eligible,
        binary64 := .Sine, analyticity := .Entire, inference := .RealOnReals }),
    (.Cos,
      { empty with
        domain := .Total, support := .Complex, cut := .NoCut, closed_side := .NoCut,
        cut_value := .NoCut, principal_range := .SingleValued, at_zero := .One, at_one := .NoValue,
        at_minus_one := .NoValue, at_unit := .NoValue, family := .QuarterTurns,
        quarter_turns := Array.make 4#usize [.One, .Zero, .MinusOne, .Zero],
        undefined_points := .NoPoints, period := .TwoPi, parity := .Even, sign_rule := .NoSignRule,
        conjugation := .OnDomain, zeros_and_poles := .OddHalfPiMultiples,
        derivative := .NegativeSine, region := .Domain, expansion := .CosineRecurrence,
        pole_expansion := .NoPoles, kernel := .Cosine, requirement := .NoRequirement,
        taylor_model := .Eligible, binary64 := .Cosine, analyticity := .Entire,
        inference := .RealOnReals }),
    (.Tan,
      { empty with
        domain := .CosineNonzero, support := .Complex, cut := .NoCut, closed_side := .NoCut,
        cut_value := .NoCut, principal_range := .SingleValued, at_zero := .Zero, at_one := .NoValue,
        at_minus_one := .NoValue, at_unit := .NoValue, family := .QuarterTurns,
        quarter_turns := Array.make 4#usize [.Zero, .Undefined, .Zero, .Undefined],
        undefined_points := .OddHalfPiMultiples, period := .Pi, parity := .Odd,
        sign_rule := .NoSignRule, conjugation := .OnDomain,
        zeros_and_poles := .TangentZerosAndPoles, derivative := .InverseCosineSquared,
        region := .Domain, expansion := .TangentQuotient, pole_expansion := .TangentQuotient,
        kernel := .Tangent, requirement := .NoRequirement, taylor_model := .NotEligible,
        binary64 := .Tangent, analyticity := .Meromorphic, inference := .RealOnReals }),
    (.Asin,
      { empty with
        domain := .RealUnitInterval, support := .Real, cut := .NoCut, closed_side := .NoCut,
        cut_value := .NoCut, principal_range := .ClosedHalfPi, at_zero := .ZeroPi,
        at_one := .HalfPi, at_minus_one := .MinusHalfPi, at_unit := .NoValue, family := .NoFamily,
        quarter_turns := noTurns, undefined_points := .BeyondOneOrImaginary, period := .NoPeriod,
        parity := .Odd, sign_rule := .NoSignRule, conjugation := .OnDomain,
        zeros_and_poles := .ZeroAtOrigin, derivative := .Arcsine, region := .RealOpenUnitInterval,
        expansion := .ArcsineIntegral, pole_expansion := .NoPoles, kernel := .Arcsine,
        requirement := .RealEnclosure, taylor_model := .NotEligible, binary64 := .Arcsine,
        analyticity := .RealAnalyticOnOpenUnitInterval, inference := .RealValued }),
    (.Acos,
      { empty with
        domain := .RealUnitInterval, support := .Real, cut := .NoCut, closed_side := .NoCut,
        cut_value := .NoCut, principal_range := .ZeroToPi, at_zero := .HalfPi, at_one := .ZeroPi,
        at_minus_one := .Pi, at_unit := .NoValue, family := .NoFamily, quarter_turns := noTurns,
        undefined_points := .BeyondOneOrImaginary, period := .NoPeriod, parity := .Reflection,
        sign_rule := .NoSignRule, conjugation := .OnDomain, zeros_and_poles := .ZeroAtOne,
        derivative := .Arccosine, region := .RealOpenUnitInterval, expansion := .ArccosineIntegral,
        pole_expansion := .NoPoles, kernel := .Arccosine, requirement := .RealEnclosure,
        taylor_model := .NotEligible, binary64 := .Arccosine,
        analyticity := .RealAnalyticOnOpenUnitInterval, inference := .RealValued }),
    (.Atan,
      { empty with
        domain := .Real, support := .Real, cut := .NoCut, closed_side := .NoCut,
        cut_value := .NoCut, principal_range := .OpenHalfPi, at_zero := .ZeroPi,
        at_one := .QuarterPi, at_minus_one := .MinusQuarterPi, at_unit := .NoValue,
        family := .NoFamily, quarter_turns := noTurns, undefined_points := .ImaginaryMultiples,
        period := .NoPeriod, parity := .Odd, sign_rule := .NoSignRule, conjugation := .OnDomain,
        zeros_and_poles := .ZeroAtOrigin, derivative := .Arctangent, region := .RealLine,
        expansion := .ArctangentIntegral, pole_expansion := .NoPoles, kernel := .Arctangent,
        requirement := .RealEnclosure, taylor_model := .NotEligible, binary64 := .Arctangent,
        analyticity := .RealAnalyticOnReals, inference := .RealValued }),
    (.Exp,
      { empty with
        domain := .Total, support := .Complex, cut := .NoCut, closed_side := .NoCut,
        cut_value := .NoCut, principal_range := .SingleValued, at_zero := .One, at_one := .NoValue,
        at_minus_one := .NoValue, at_unit := .NoValue, family := .NoFamily,
        quarter_turns := noTurns, undefined_points := .NoPoints, period := .TwoPiI,
        parity := .NoParity, sign_rule := .NoSignRule, conjugation := .OnDomain,
        zeros_and_poles := .NoZeros, derivative := .Itself, region := .Domain,
        expansion := .ExponentialRecurrence, pole_expansion := .NoPoles, kernel := .Exponential,
        requirement := .NoRequirement, taylor_model := .Eligible, binary64 := .Exponential,
        analyticity := .Entire, inference := .Exponential }),
    (.Log,
      { empty with
        domain := .Nonzero, support := .Complex, cut := .Logarithm, closed_side := .Above,
        cut_value := .Logarithm, principal_range := .LogarithmStrip, at_zero := .NoValue,
        at_one := .Zero, at_minus_one := .NoValue, at_unit := .NoValue, family := .NoFamily,
        quarter_turns := noTurns, undefined_points := .Zero, period := .NoPeriod,
        parity := .NoParity, sign_rule := .NoSignRule, conjugation := .OffCut,
        zeros_and_poles := .ZeroAtOne, derivative := .Reciprocal, region := .OffCutOrRealDomain,
        expansion := .LogarithmIntegral, pole_expansion := .NoPoles, kernel := .Logarithm,
        requirement := .NoRequirement, taylor_model := .Eligible, binary64 := .Logarithm,
        analyticity := .OffCut, inference := .Logarithm }),
    (.Sqrt,
      { empty with
        domain := .Total, support := .Complex, cut := .Root, closed_side := .Above,
        cut_value := .Root, principal_range := .RootArgument, at_zero := .Argument,
        at_one := .Argument, at_minus_one := .NoValue, at_unit := .NoValue,
        family := .PrincipalRoots, quarter_turns := noTurns, undefined_points := .NoPoints,
        period := .NoPeriod, parity := .NoParity, sign_rule := .NoSignRule, conjugation := .OffCut,
        zeros_and_poles := .ZeroAtOrigin, derivative := .RootPower, region := .OffCutOrRealNonzero,
        expansion := .RootComposition, pole_expansion := .NoPoles, kernel := .Root,
        requirement := .NoRequirement, taylor_model := .NotEligible, binary64 := .SquareRoot,
        analyticity := .OffCut, inference := .Root }),
    (.Rootn,
      { empty with
        domain := .PositiveDegree, support := .Complex, cut := .RootFromDegreeTwo,
        closed_side := .Above, cut_value := .Root, principal_range := .RootArgument,
        at_zero := .Argument, at_one := .Argument, at_minus_one := .NoValue, at_unit := .NoValue,
        family := .PrincipalRoots, quarter_turns := noTurns, undefined_points := .ExcludedDegrees,
        period := .NoPeriod, parity := .NoParity, sign_rule := .NoSignRule, conjugation := .OffCut,
        zeros_and_poles := .ZeroAtOrigin, derivative := .RootPower, region := .OffCutOrRealNonzero,
        expansion := .RootComposition, pole_expansion := .NoPoles, kernel := .Root,
        requirement := .NoRequirement, taylor_model := .NotEligible, binary64 := .PrincipalRoot,
        analyticity := .OffCut, inference := .Root }),
    (.Abs,
      { empty with
        domain := .Total, support := .Complex, cut := .NoCut, closed_side := .NoCut,
        cut_value := .NoCut, principal_range := .SingleValued, at_zero := .NoValue,
        at_one := .NoValue, at_minus_one := .NoValue, at_unit := .One, family := .Modulus,
        quarter_turns := noTurns, undefined_points := .NoPoints, period := .NoPeriod,
        parity := .Even, sign_rule := .Modulus, conjugation := .OnDomain,
        zeros_and_poles := .ZeroAtOrigin, derivative := .Sign, region := .RealNonzero,
        expansion := .ModulusSign, pole_expansion := .NoPoles, kernel := .Modulus,
        requirement := .NoRequirement, taylor_model := .NotEligible, binary64 := .AbsoluteValue,
        analyticity := .NotAnalytic, inference := .Modulus })]

/-- The ten entries of the identity list, field by field. An entry with one record
repeats it in the second position. -/
def identities : List (registry.FunctionIdentityId × registry.FunctionIdentity) :=
  [(.SqrtEqRootn,
      { id := .SqrtEqRootn, «class» := .Unconditional, condition := .NoCondition,
        records := Array.make 2#usize [.Sqrt, .Rootn], count := 2#usize }),
    (.RootnOne,
      { id := .RootnOne, «class» := .Unconditional, condition := .NoCondition,
        records := Array.make 2#usize [.Rootn, .Rootn], count := 1#usize }),
    (.AbsAbs,
      { id := .AbsAbs, «class» := .Unconditional, condition := .NoCondition,
        records := Array.make 2#usize [.Abs, .Abs], count := 1#usize }),
    (.RootPow,
      { id := .RootPow, «class» := .Unconditional, condition := .NoCondition,
        records := Array.make 2#usize [.Sqrt, .Rootn], count := 2#usize }),
    (.SqrtSq,
      { id := .SqrtSq, «class» := .UnderAssumption, condition := .Real,
        records := Array.make 2#usize [.Sqrt, .Abs], count := 2#usize }),
    (.LogExp,
      { id := .LogExp, «class» := .UnderAssumption, condition := .PrincipalStrip,
        records := Array.make 2#usize [.Log, .Exp], count := 2#usize }),
    (.ExpLog,
      { id := .ExpLog, «class» := .KeepsLeftDomain, condition := .Nonzero,
        records := Array.make 2#usize [.Exp, .Log], count := 2#usize }),
    (.SinAsin,
      { id := .SinAsin, «class» := .KeepsLeftDomain, condition := .RealUnitInterval,
        records := Array.make 2#usize [.Sin, .Asin], count := 2#usize }),
    (.CosAcos,
      { id := .CosAcos, «class» := .KeepsLeftDomain, condition := .RealUnitInterval,
        records := Array.make 2#usize [.Cos, .Acos], count := 2#usize }),
    (.TanAtan,
      { id := .TanAtan, «class» := .KeepsLeftDomain, condition := .Real,
        records := Array.make 2#usize [.Tan, .Atan], count := 2#usize })]

end Vectors

/-- The translated functions on all 21 inputs, each with its written-out result:
* `items` returns the items of the eleven records, each with its 39 fields, of
  which 11 are `Empty`;
* `identity` returns the ten entries of the identity list, each with its five
  fields, and among them both positions of the records.

Together with `ItemsRefine` and `IdentityRefines` it rejects a reading that
exchanges two labels of one slot, or two slots of one enumeration, such as the
values at 1 and at -1, where a record or an entry holds one of them;
`ItemsRepresentationFaithful` alone would allow it. -/
def ItemsVectorWitnesses : Prop :=
  (∀ v ∈ Vectors.items, registry.items v.1 = .ok v.2) ∧
    ∀ v ∈ Vectors.identities, registry.identity v.1 = .ok v.2

end Kalyx.Statements.RegistryItems

end
