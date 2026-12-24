module

public import Kalyx.Spec.Registry.Records

/-!
# Function registry: slots, items and identities

A2 specification of the registered data of the function registry, written from
the tables of its contract (`docs/components/registry/contract.md`, "The record
schema" to "Exemption list"), not from the code.

The schema has 39 slots. 25 enumerations hold the labels of the 28 filled
slots, with the names of the contract; the four values at points share one, and
the quarter-turn table holds four entries of another. A `Label` is a slot with
the value that it holds. Every slot enumeration of the code also has the value
`Empty`, which is `Label.empty` of any slot here; the 11 exempt slots have no
other value in this release. The items of a record are the labels of its 39
slots.

This module is the data alone. What a label states about its function is a
proposition of `Kalyx.Spec.Registry.Facts`, and what an identity states one of
`Kalyx.Spec.Registry.Identities`.
-/

@[expose] public section

namespace Kalyx.Spec.Registry

/-! ## Slots -/

/-- The 39 slots of the schema, in the order of the contract. -/
inductive Slot where
  | domain | support | cut | closedSide | cutValue | principalRange
  | atZero | atOne | atMinusOne | atUnit | family | quarterTurns
  | undefinedPoints | period | parity | signRule | conjugation | zerosAndPoles
  | derivative | region
  | expansion | poleExpansion | branchExpansion | atPlusInfinity | atMinusInfinity
  | kernel | requirement | taylorModel | binary64
  | antiderivative | integrationResult | derivativeFamily | summation | inversion | limitRule
  | outputName | dimensions | analyticity | inference
  deriving DecidableEq, Repr

/-- The slots in the order of the contract. -/
def Slot.all : List Slot :=
  [.domain, .support, .cut, .closedSide, .cutValue, .principalRange,
    .atZero, .atOne, .atMinusOne, .atUnit, .family, .quarterTurns,
    .undefinedPoints, .period, .parity, .signRule, .conjugation, .zerosAndPoles,
    .derivative, .region,
    .expansion, .poleExpansion, .branchExpansion, .atPlusInfinity, .atMinusInfinity,
    .kernel, .requirement, .taylorModel, .binary64,
    .antiderivative, .integrationResult, .derivativeFamily, .summation, .inversion, .limitRule,
    .outputName, .dimensions, .analyticity, .inference]

/-- The exemption list: the slots that hold `Empty` for every record. -/
def exemptSlots : List Slot :=
  [.branchExpansion, .atPlusInfinity, .atMinusInfinity,
    .antiderivative, .integrationResult, .derivativeFamily, .summation, .inversion, .limitRule,
    .outputName, .dimensions]

/-! ## The enumerations of the filled slots -/

/-- The condition under which a record has a value (`FunctionDomain`). -/
inductive Domain where
  | total | cosineNonzero | realUnitInterval | real | nonzero | positiveDegree
  deriving DecidableEq, Repr

/-- Whether a record takes complex arguments, or real ones only
(`FunctionSupport`). -/
inductive Support where
  | complex | real
  deriving DecidableEq, Repr

/-- The cut and its sharp part, the jumps (`FunctionCut`). -/
inductive Cut where
  | noCut | logarithm | root | rootFromDegreeTwo
  deriving DecidableEq, Repr

/-- The cut that a label gives at a degree: `RootFromDegreeTwo` is no cut at
degree 1 and `Root` from degree 2. -/
def Cut.atDegree : Cut -> Nat -> Cut
  | .rootFromDegreeTwo, n => if n < 2 then .noCut else .root
  | cut, _ => cut

/-- The side from which a record takes its value on its cut
(`FunctionClosedSide`). -/
inductive ClosedSide where
  | noCut | above
  deriving DecidableEq, Repr

/-- The value on the cut (`FunctionCutValue`). -/
inductive CutValue where
  | noCut | logarithm | root
  deriving DecidableEq, Repr

/-- The values of the principal branch (`FunctionPrincipalRange`). -/
inductive PrincipalRange where
  | singleValued | closedHalfPi | zeroToPi | openHalfPi | logarithmStrip | rootArgument
  deriving DecidableEq, Repr

/-- The value at 0, 1, -1 or `i` (`FunctionPointValue`). -/
inductive PointValue where
  | noValue | zero | one | argument
  | zeroPi | halfPi | minusHalfPi | pi | quarterPi | minusQuarterPi
  deriving DecidableEq, Repr

/-- The family of values at exact arguments (`FunctionValueFamily`). -/
inductive Family where
  | noFamily | quarterTurns | principalRoots | modulus
  deriving DecidableEq, Repr

/-- An entry of the quarter-turn table (`FunctionQuarterValue`). -/
inductive QuarterValue where
  | noQuarterTurns | zero | one | minusOne | undefined
  deriving DecidableEq, Repr

/-- The quarter-turn table: the entries at 0, 1, 2 and 3 times `π/2`. -/
structure QuarterTable where
  turn0 : QuarterValue
  turn1 : QuarterValue
  turn2 : QuarterValue
  turn3 : QuarterValue
  deriving DecidableEq, Repr

/-- The table of a record without the family `quarterTurns`. -/
def QuarterTable.none : QuarterTable :=
  ⟨.noQuarterTurns, .noQuarterTurns, .noQuarterTurns, .noQuarterTurns⟩

/-- Exact arguments outside the domain (`FunctionUndefinedPoints`). -/
inductive UndefinedPoints where
  | noPoints | oddHalfPiMultiples | beyondOneOrImaginary | imaginaryMultiples | zero
  | excludedDegrees
  deriving DecidableEq, Repr

/-- The period (`FunctionPeriod`). -/
inductive Period where
  | noPeriod | twoPi | pi | twoPiI
  deriving DecidableEq, Repr

/-- The parity or the reflection formula (`FunctionParity`). -/
inductive Parity where
  | noParity | odd | even | reflection
  deriving DecidableEq, Repr

/-- The rules for an argument of known sign (`FunctionSignRule`). -/
inductive SignRule where
  | noSignRule | modulus
  deriving DecidableEq, Repr

/-- Where a record commutes with conjugation (`FunctionConjugation`). -/
inductive Conjugation where
  | onDomain | offCut
  deriving DecidableEq, Repr

/-- The zeros and the poles (`FunctionZerosAndPoles`). -/
inductive ZerosAndPoles where
  | multiplesOfPi | oddHalfPiMultiples | tangentZerosAndPoles | zeroAtOrigin | zeroAtOne | noZeros
  deriving DecidableEq, Repr

/-- The derivative with respect to the operand (`FunctionDerivative`). -/
inductive Derivative where
  | cosine | negativeSine | inverseCosineSquared | arcsine | arccosine | arctangent
  | itself | reciprocal | rootPower | sign
  deriving DecidableEq, Repr

/-- The two regions of the derivative formula (`FunctionRegion`). -/
inductive Region where
  | domain | offCutOrRealDomain | offCutOrRealNonzero | realOpenUnitInterval | realLine
  | realNonzero
  deriving DecidableEq, Repr

/-- The method of the series at a regular point (`FunctionExpansion`). -/
inductive Expansion where
  | sineRecurrence | cosineRecurrence | tangentQuotient | arcsineIntegral | arccosineIntegral
  | arctangentIntegral | exponentialRecurrence | logarithmIntegral | rootComposition | modulusSign
  deriving DecidableEq, Repr

/-- The expansion at a pole (`FunctionPoleExpansion`). -/
inductive PoleExpansion where
  | noPoles | tangentQuotient
  deriving DecidableEq, Repr

/-- The certified enclosure kernel (`FunctionKernel`). -/
inductive Kernel where
  | sine | cosine | tangent | arcsine | arccosine | arctangent | exponential | logarithm | root
  | modulus
  deriving DecidableEq, Repr

/-- What the operand enclosure must satisfy (`FunctionRequirement`). -/
inductive Requirement where
  | noRequirement | realEnclosure
  deriving DecidableEq, Repr

/-- The eligibility for Taylor models (`FunctionTaylorModel`). -/
inductive TaylorModel where
  | notEligible | eligible
  deriving DecidableEq, Repr

/-- The reproducible binary64 entry (`FunctionBinary64`). -/
inductive Binary64 where
  | sine | cosine | tangent | arcsine | arccosine | arctangent | exponential | logarithm
  | squareRoot | principalRoot | absoluteValue
  deriving DecidableEq, Repr

/-- Where a record is analytic (`FunctionAnalyticity`). -/
inductive Analyticity where
  | entire | meromorphic | realAnalyticOnOpenUnitInterval | realAnalyticOnReals | offCut
  | notAnalytic
  deriving DecidableEq, Repr

/-- The classes of the values from the classes of the argument
(`FunctionInference`). -/
inductive Inference where
  | realOnReals | realValued | exponential | logarithm | root | modulus
  deriving DecidableEq, Repr

/-! ## Labels and items -/

/-- A slot with the value that it holds. -/
inductive Label where
  | domain (x : Domain)
  | support (x : Support)
  | cut (x : Cut)
  | closedSide (x : ClosedSide)
  | cutValue (x : CutValue)
  | principalRange (x : PrincipalRange)
  | atZero (x : PointValue)
  | atOne (x : PointValue)
  | atMinusOne (x : PointValue)
  | atUnit (x : PointValue)
  | family (x : Family)
  | quarterTurns (x : QuarterTable)
  | undefinedPoints (x : UndefinedPoints)
  | period (x : Period)
  | parity (x : Parity)
  | signRule (x : SignRule)
  | conjugation (x : Conjugation)
  | zerosAndPoles (x : ZerosAndPoles)
  | derivative (x : Derivative)
  | region (x : Region)
  | expansion (x : Expansion)
  | poleExpansion (x : PoleExpansion)
  | kernel (x : Kernel)
  | requirement (x : Requirement)
  | taylorModel (x : TaylorModel)
  | binary64 (x : Binary64)
  | analyticity (x : Analyticity)
  | inference (x : Inference)
  /-- The value `Empty` of a slot. -/
  | empty (slot : Slot)
  deriving DecidableEq, Repr

/-- The slot of a label. -/
def Label.slot : Label -> Slot
  | .domain _ => .domain
  | .support _ => .support
  | .cut _ => .cut
  | .closedSide _ => .closedSide
  | .cutValue _ => .cutValue
  | .principalRange _ => .principalRange
  | .atZero _ => .atZero
  | .atOne _ => .atOne
  | .atMinusOne _ => .atMinusOne
  | .atUnit _ => .atUnit
  | .family _ => .family
  | .quarterTurns _ => .quarterTurns
  | .undefinedPoints _ => .undefinedPoints
  | .period _ => .period
  | .parity _ => .parity
  | .signRule _ => .signRule
  | .conjugation _ => .conjugation
  | .zerosAndPoles _ => .zerosAndPoles
  | .derivative _ => .derivative
  | .region _ => .region
  | .expansion _ => .expansion
  | .poleExpansion _ => .poleExpansion
  | .kernel _ => .kernel
  | .requirement _ => .requirement
  | .taylorModel _ => .taylorModel
  | .binary64 _ => .binary64
  | .analyticity _ => .analyticity
  | .inference _ => .inference
  | .empty slot => slot

/-- The 11 exempt slots of a record, all `Empty`. -/
def unfilled : List Label := exemptSlots.map .empty

/-- The items of a record: the labels of its 39 slots (`items`). -/
def items : Key -> List Label
  | .sin =>
    [.domain .total, .support .complex, .cut .noCut, .closedSide .noCut, .cutValue .noCut,
      .principalRange .singleValued, .atZero .zero, .atOne .noValue, .atMinusOne .noValue,
      .atUnit .noValue, .family .quarterTurns, .quarterTurns ⟨.zero, .one, .zero, .minusOne⟩,
      .undefinedPoints .noPoints, .period .twoPi, .parity .odd, .signRule .noSignRule,
      .conjugation .onDomain, .zerosAndPoles .multiplesOfPi, .derivative .cosine, .region .domain,
      .expansion .sineRecurrence, .poleExpansion .noPoles, .kernel .sine,
      .requirement .noRequirement, .taylorModel .eligible, .binary64 .sine, .analyticity .entire,
      .inference .realOnReals] ++ unfilled
  | .cos =>
    [.domain .total, .support .complex, .cut .noCut, .closedSide .noCut, .cutValue .noCut,
      .principalRange .singleValued, .atZero .one, .atOne .noValue, .atMinusOne .noValue,
      .atUnit .noValue, .family .quarterTurns, .quarterTurns ⟨.one, .zero, .minusOne, .zero⟩,
      .undefinedPoints .noPoints, .period .twoPi, .parity .even, .signRule .noSignRule,
      .conjugation .onDomain, .zerosAndPoles .oddHalfPiMultiples, .derivative .negativeSine,
      .region .domain, .expansion .cosineRecurrence, .poleExpansion .noPoles, .kernel .cosine,
      .requirement .noRequirement, .taylorModel .eligible, .binary64 .cosine,
      .analyticity .entire, .inference .realOnReals] ++ unfilled
  | .tan =>
    [.domain .cosineNonzero, .support .complex, .cut .noCut, .closedSide .noCut,
      .cutValue .noCut, .principalRange .singleValued, .atZero .zero, .atOne .noValue,
      .atMinusOne .noValue, .atUnit .noValue, .family .quarterTurns,
      .quarterTurns ⟨.zero, .undefined, .zero, .undefined⟩, .undefinedPoints .oddHalfPiMultiples,
      .period .pi, .parity .odd, .signRule .noSignRule, .conjugation .onDomain,
      .zerosAndPoles .tangentZerosAndPoles, .derivative .inverseCosineSquared, .region .domain,
      .expansion .tangentQuotient, .poleExpansion .tangentQuotient, .kernel .tangent,
      .requirement .noRequirement, .taylorModel .notEligible, .binary64 .tangent,
      .analyticity .meromorphic, .inference .realOnReals] ++ unfilled
  | .asin =>
    [.domain .realUnitInterval, .support .real, .cut .noCut, .closedSide .noCut,
      .cutValue .noCut, .principalRange .closedHalfPi, .atZero .zeroPi, .atOne .halfPi,
      .atMinusOne .minusHalfPi, .atUnit .noValue, .family .noFamily,
      .quarterTurns QuarterTable.none, .undefinedPoints .beyondOneOrImaginary, .period .noPeriod,
      .parity .odd, .signRule .noSignRule, .conjugation .onDomain, .zerosAndPoles .zeroAtOrigin,
      .derivative .arcsine, .region .realOpenUnitInterval, .expansion .arcsineIntegral,
      .poleExpansion .noPoles, .kernel .arcsine, .requirement .realEnclosure,
      .taylorModel .notEligible, .binary64 .arcsine,
      .analyticity .realAnalyticOnOpenUnitInterval, .inference .realValued] ++ unfilled
  | .acos =>
    [.domain .realUnitInterval, .support .real, .cut .noCut, .closedSide .noCut,
      .cutValue .noCut, .principalRange .zeroToPi, .atZero .halfPi, .atOne .zeroPi,
      .atMinusOne .pi, .atUnit .noValue, .family .noFamily, .quarterTurns QuarterTable.none,
      .undefinedPoints .beyondOneOrImaginary, .period .noPeriod, .parity .reflection,
      .signRule .noSignRule, .conjugation .onDomain, .zerosAndPoles .zeroAtOne,
      .derivative .arccosine, .region .realOpenUnitInterval, .expansion .arccosineIntegral,
      .poleExpansion .noPoles, .kernel .arccosine, .requirement .realEnclosure,
      .taylorModel .notEligible, .binary64 .arccosine,
      .analyticity .realAnalyticOnOpenUnitInterval, .inference .realValued] ++ unfilled
  | .atan =>
    [.domain .real, .support .real, .cut .noCut, .closedSide .noCut, .cutValue .noCut,
      .principalRange .openHalfPi, .atZero .zeroPi, .atOne .quarterPi,
      .atMinusOne .minusQuarterPi, .atUnit .noValue, .family .noFamily,
      .quarterTurns QuarterTable.none, .undefinedPoints .imaginaryMultiples, .period .noPeriod,
      .parity .odd, .signRule .noSignRule, .conjugation .onDomain, .zerosAndPoles .zeroAtOrigin,
      .derivative .arctangent, .region .realLine, .expansion .arctangentIntegral,
      .poleExpansion .noPoles, .kernel .arctangent, .requirement .realEnclosure,
      .taylorModel .notEligible, .binary64 .arctangent, .analyticity .realAnalyticOnReals,
      .inference .realValued] ++ unfilled
  | .exp =>
    [.domain .total, .support .complex, .cut .noCut, .closedSide .noCut, .cutValue .noCut,
      .principalRange .singleValued, .atZero .one, .atOne .noValue, .atMinusOne .noValue,
      .atUnit .noValue, .family .noFamily, .quarterTurns QuarterTable.none,
      .undefinedPoints .noPoints, .period .twoPiI, .parity .noParity, .signRule .noSignRule,
      .conjugation .onDomain, .zerosAndPoles .noZeros, .derivative .itself, .region .domain,
      .expansion .exponentialRecurrence, .poleExpansion .noPoles, .kernel .exponential,
      .requirement .noRequirement, .taylorModel .eligible, .binary64 .exponential,
      .analyticity .entire, .inference .exponential] ++ unfilled
  | .log =>
    [.domain .nonzero, .support .complex, .cut .logarithm, .closedSide .above,
      .cutValue .logarithm, .principalRange .logarithmStrip, .atZero .noValue, .atOne .zero,
      .atMinusOne .noValue, .atUnit .noValue, .family .noFamily, .quarterTurns QuarterTable.none,
      .undefinedPoints .zero, .period .noPeriod, .parity .noParity, .signRule .noSignRule,
      .conjugation .offCut, .zerosAndPoles .zeroAtOne, .derivative .reciprocal,
      .region .offCutOrRealDomain, .expansion .logarithmIntegral, .poleExpansion .noPoles,
      .kernel .logarithm, .requirement .noRequirement, .taylorModel .eligible,
      .binary64 .logarithm, .analyticity .offCut, .inference .logarithm] ++ unfilled
  | .sqrt =>
    [.domain .total, .support .complex, .cut .root, .closedSide .above, .cutValue .root,
      .principalRange .rootArgument, .atZero .argument, .atOne .argument, .atMinusOne .noValue,
      .atUnit .noValue, .family .principalRoots, .quarterTurns QuarterTable.none,
      .undefinedPoints .noPoints, .period .noPeriod, .parity .noParity, .signRule .noSignRule,
      .conjugation .offCut, .zerosAndPoles .zeroAtOrigin, .derivative .rootPower,
      .region .offCutOrRealNonzero, .expansion .rootComposition, .poleExpansion .noPoles,
      .kernel .root, .requirement .noRequirement, .taylorModel .notEligible,
      .binary64 .squareRoot, .analyticity .offCut, .inference .root] ++ unfilled
  | .rootn =>
    [.domain .positiveDegree, .support .complex, .cut .rootFromDegreeTwo, .closedSide .above,
      .cutValue .root, .principalRange .rootArgument, .atZero .argument, .atOne .argument,
      .atMinusOne .noValue, .atUnit .noValue, .family .principalRoots,
      .quarterTurns QuarterTable.none, .undefinedPoints .excludedDegrees, .period .noPeriod,
      .parity .noParity, .signRule .noSignRule, .conjugation .offCut,
      .zerosAndPoles .zeroAtOrigin, .derivative .rootPower, .region .offCutOrRealNonzero,
      .expansion .rootComposition, .poleExpansion .noPoles, .kernel .root,
      .requirement .noRequirement, .taylorModel .notEligible, .binary64 .principalRoot,
      .analyticity .offCut, .inference .root] ++ unfilled
  | .abs =>
    [.domain .total, .support .complex, .cut .noCut, .closedSide .noCut, .cutValue .noCut,
      .principalRange .singleValued, .atZero .noValue, .atOne .noValue, .atMinusOne .noValue,
      .atUnit .one, .family .modulus, .quarterTurns QuarterTable.none, .undefinedPoints .noPoints,
      .period .noPeriod, .parity .even, .signRule .modulus, .conjugation .onDomain,
      .zerosAndPoles .zeroAtOrigin, .derivative .sign, .region .realNonzero,
      .expansion .modulusSign, .poleExpansion .noPoles, .kernel .modulus,
      .requirement .noRequirement, .taylorModel .notEligible, .binary64 .absoluteValue,
      .analyticity .notAnalytic, .inference .modulus] ++ unfilled

/-! ## The identity list -/

/-- The ten identities (`FunctionIdentityId`). -/
inductive IdentityId where
  | sqrtEqRootn | rootnOne | absAbs | rootPow | sqrtSq | logExp | expLog | sinAsin | cosAcos
  | tanAtan
  deriving DecidableEq, Repr

/-- The class of an identity (`FunctionIdentityClass`). -/
inductive IdentityClass where
  | unconditional | underAssumption | keepsLeftDomain
  deriving DecidableEq, Repr

/-- The condition of an identity on its operand (`FunctionIdentityCondition`). -/
inductive IdentityCondition where
  | noCondition | real | principalStrip | nonzero | realUnitInterval
  deriving DecidableEq, Repr

/-- An entry of the identity list (`FunctionIdentity`): the first `count` of
the two positions of `records` hold the records that it names, and the
positions after them repeat the first. -/
structure IdentityEntry where
  id : IdentityId
  cls : IdentityClass
  condition : IdentityCondition
  records : List Key
  count : Nat
  deriving DecidableEq, Repr

/-- The identity list (`IDENTITIES`). -/
def identities : List IdentityEntry :=
  [⟨.sqrtEqRootn, .unconditional, .noCondition, [.sqrt, .rootn], 2⟩,
    ⟨.rootnOne, .unconditional, .noCondition, [.rootn, .rootn], 1⟩,
    ⟨.absAbs, .unconditional, .noCondition, [.abs, .abs], 1⟩,
    ⟨.rootPow, .unconditional, .noCondition, [.sqrt, .rootn], 2⟩,
    ⟨.sqrtSq, .underAssumption, .real, [.sqrt, .abs], 2⟩,
    ⟨.logExp, .underAssumption, .principalStrip, [.log, .exp], 2⟩,
    ⟨.expLog, .keepsLeftDomain, .nonzero, [.exp, .log], 2⟩,
    ⟨.sinAsin, .keepsLeftDomain, .realUnitInterval, [.sin, .asin], 2⟩,
    ⟨.cosAcos, .keepsLeftDomain, .realUnitInterval, [.cos, .acos], 2⟩,
    ⟨.tanAtan, .keepsLeftDomain, .real, [.tan, .atan], 2⟩]

/-! ## The registered data -/

/-- The registered data that states facts: the items of the records and the
identity list. The verified set is computed from a table, and a changed table is
another value of this type. -/
structure Table where
  items : Key -> List Label
  identities : List IdentityEntry

/-- The registry of the contract. -/
def registry : Table := ⟨items, identities⟩

/-- The label that a record holds in a slot, `Empty` when its items hold no
label of the slot. -/
def Table.label (R : Table) (key : Key) (slot : Slot) : Label :=
  ((R.items key).find? (·.slot = slot)).getD (.empty slot)

end Kalyx.Spec.Registry

end
