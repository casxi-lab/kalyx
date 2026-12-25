module

public meta import Kalyx.Spec.Registry.Verified

/-!
# Specification tests for the function registry

Executable `#guard` checks over the computable part of the specification, one
named test each: the records and their lookup, the number of arguments, the
table of the items, the identity list, the cut of `rootn` at a degree, and the
verified set. The expected values are written out from the tables of the
contract (`docs/components/registry/contract.md`), with the names of the
contract, and are not computed from the table of the specification: the rows of
the seven tables below are the rows of the contract.
-/

namespace Kalyx.SpecTests.Registry

open Kalyx.Spec.Registry
open Kalyx.Spec.ResultStates (ErrorKind Span)

/-! ## The tables of the contract -/

/-- Domain, support, cut, closed side, value on the cut, principal range. -/
private meta def cutRows : List String :=
  ["sin Total Complex NoCut NoCut NoCut SingleValued",
    "cos Total Complex NoCut NoCut NoCut SingleValued",
    "tan CosineNonzero Complex NoCut NoCut NoCut SingleValued",
    "asin RealUnitInterval Real NoCut NoCut NoCut ClosedHalfPi",
    "acos RealUnitInterval Real NoCut NoCut NoCut ZeroToPi",
    "atan Real Real NoCut NoCut NoCut OpenHalfPi",
    "exp Total Complex NoCut NoCut NoCut SingleValued",
    "log Nonzero Complex Logarithm Above Logarithm LogarithmStrip",
    "sqrt Total Complex Root Above Root RootArgument",
    "rootn PositiveDegree Complex RootFromDegreeTwo Above Root RootArgument",
    "abs Total Complex NoCut NoCut NoCut SingleValued"]

/-- Values at 0, 1, -1 and `i`, value family, quarter turns 0 to 3 (one `NoQuarterTurns` stands
for four). -/
private meta def valueRows : List String :=
  ["sin Zero NoValue NoValue NoValue QuarterTurns Zero One Zero MinusOne",
    "cos One NoValue NoValue NoValue QuarterTurns One Zero MinusOne Zero",
    "tan Zero NoValue NoValue NoValue QuarterTurns Zero Undefined Zero Undefined",
    "asin ZeroPi HalfPi MinusHalfPi NoValue NoFamily NoQuarterTurns",
    "acos HalfPi ZeroPi Pi NoValue NoFamily NoQuarterTurns",
    "atan ZeroPi QuarterPi MinusQuarterPi NoValue NoFamily NoQuarterTurns",
    "exp One NoValue NoValue NoValue NoFamily NoQuarterTurns",
    "log NoValue Zero NoValue NoValue NoFamily NoQuarterTurns",
    "sqrt Argument Argument NoValue NoValue PrincipalRoots NoQuarterTurns",
    "rootn Argument Argument NoValue NoValue PrincipalRoots NoQuarterTurns",
    "abs NoValue NoValue NoValue One Modulus NoQuarterTurns"]

/-- Undefined points, period, parity, sign rules, conjugate symmetry, zeros and poles. -/
private meta def symmetryRows : List String :=
  ["sin NoPoints TwoPi Odd NoSignRule OnDomain MultiplesOfPi",
    "cos NoPoints TwoPi Even NoSignRule OnDomain OddHalfPiMultiples",
    "tan OddHalfPiMultiples Pi Odd NoSignRule OnDomain TangentZerosAndPoles",
    "asin BeyondOneOrImaginary NoPeriod Odd NoSignRule OnDomain ZeroAtOrigin",
    "acos BeyondOneOrImaginary NoPeriod Reflection NoSignRule OnDomain ZeroAtOne",
    "atan ImaginaryMultiples NoPeriod Odd NoSignRule OnDomain ZeroAtOrigin",
    "exp NoPoints TwoPiI NoParity NoSignRule OnDomain NoZeros",
    "log Zero NoPeriod NoParity NoSignRule OffCut ZeroAtOne",
    "sqrt NoPoints NoPeriod NoParity NoSignRule OffCut ZeroAtOrigin",
    "rootn ExcludedDegrees NoPeriod NoParity NoSignRule OffCut ZeroAtOrigin",
    "abs NoPoints NoPeriod Even Modulus OnDomain ZeroAtOrigin"]

/-- Derivative formula, regions. -/
private meta def derivativeRows : List String :=
  ["sin Cosine Domain",
    "cos NegativeSine Domain",
    "tan InverseCosineSquared Domain",
    "asin Arcsine RealOpenUnitInterval",
    "acos Arccosine RealOpenUnitInterval",
    "atan Arctangent RealLine",
    "exp Itself Domain",
    "log Reciprocal OffCutOrRealDomain",
    "sqrt RootPower OffCutOrRealNonzero",
    "rootn RootPower OffCutOrRealNonzero",
    "abs Sign RealNonzero"]

/-- Method at a regular point, expansion at a pole. -/
private meta def expansionRows : List String :=
  ["sin SineRecurrence NoPoles",
    "cos CosineRecurrence NoPoles",
    "tan TangentQuotient TangentQuotient",
    "asin ArcsineIntegral NoPoles",
    "acos ArccosineIntegral NoPoles",
    "atan ArctangentIntegral NoPoles",
    "exp ExponentialRecurrence NoPoles",
    "log LogarithmIntegral NoPoles",
    "sqrt RootComposition NoPoles",
    "rootn RootComposition NoPoles",
    "abs ModulusSign NoPoles"]

/-- Enclosure kernel, argument requirement, Taylor-model eligibility, binary64 entry. -/
private meta def numericalRows : List String :=
  ["sin Sine NoRequirement Eligible Sine",
    "cos Cosine NoRequirement Eligible Cosine",
    "tan Tangent NoRequirement NotEligible Tangent",
    "asin Arcsine RealEnclosure NotEligible Arcsine",
    "acos Arccosine RealEnclosure NotEligible Arccosine",
    "atan Arctangent RealEnclosure NotEligible Arctangent",
    "exp Exponential NoRequirement Eligible Exponential",
    "log Logarithm NoRequirement Eligible Logarithm",
    "sqrt Root NoRequirement NotEligible SquareRoot",
    "rootn Root NoRequirement NotEligible PrincipalRoot",
    "abs Modulus NoRequirement NotEligible AbsoluteValue"]

/-- Analyticity, property inference. -/
private meta def analyticityRows : List String :=
  ["sin Entire RealOnReals",
    "cos Entire RealOnReals",
    "tan Meromorphic RealOnReals",
    "asin RealAnalyticOnOpenUnitInterval RealValued",
    "acos RealAnalyticOnOpenUnitInterval RealValued",
    "atan RealAnalyticOnReals RealValued",
    "exp Entire Exponential",
    "log OffCut Logarithm",
    "sqrt OffCut Root",
    "rootn OffCut Root",
    "abs NotAnalytic Modulus"]

/-- The words of a row. -/
private meta def words (row : String) : List String :=
  ((row.split (· == ' ')).map (·.toString)).toList

/-- The rows of a table without the name of the record, in the order of the
records, when the first words are these names. -/
private meta def cellsOfRows (rows : List String) : Option (List (List String)) :=
  if rows.map (fun row => (words row).headD "") =
      ["sin", "cos", "tan", "asin", "acos", "atan", "exp", "log", "sqrt", "rootn", "abs"] then
    some (rows.map fun row => (words row).drop 1)
  else none

/-- The names of the values in a label, as the contract writes them, from the
text of the label: the constructors after the first, which is the slot. -/
private meta def labelNames (label : Label) : List String :=
  let parts := ((toString (repr label)).split fun c => !(c.isAlphanum || c == '.')).toList
  let names := (parts.map (·.toString)).filter (·.startsWith "Kalyx.")
  let values := (names.drop 1).map fun name =>
    ((name.splitOn ".").getLastD "").capitalize
  if values.all (· == "NoQuarterTurns") then values.take 1 else values

/-- The names of the labels of a record in some slots. -/
private meta def namesIn (slots : List Slot) (key : Key) : List String :=
  slots.flatMap fun slot => labelNames (registry.label key slot)

/-! ## Records and lookup -/

/-- The records with their names, lengths, arities and roles, and the 33 reserved
words, those of the table "Words by position" in `docs/architecture.md` in its
order, without the eleven names and the predicates, and with the eight interval
heads in the order of its table of the start symbols. -/
private meta def recordTable : Bool :=
  records =
    [⟨.sin, [115, 105, 110, 0, 0, 0, 0, 0], 3, 1, [.operand, .operand]⟩,
      ⟨.cos, [99, 111, 115, 0, 0, 0, 0, 0], 3, 1, [.operand, .operand]⟩,
      ⟨.tan, [116, 97, 110, 0, 0, 0, 0, 0], 3, 1, [.operand, .operand]⟩,
      ⟨.asin, [97, 115, 105, 110, 0, 0, 0, 0], 4, 1, [.operand, .operand]⟩,
      ⟨.acos, [97, 99, 111, 115, 0, 0, 0, 0], 4, 1, [.operand, .operand]⟩,
      ⟨.atan, [97, 116, 97, 110, 0, 0, 0, 0], 4, 1, [.operand, .operand]⟩,
      ⟨.exp, [101, 120, 112, 0, 0, 0, 0, 0], 3, 1, [.operand, .operand]⟩,
      ⟨.log, [108, 111, 103, 0, 0, 0, 0, 0], 3, 1, [.operand, .operand]⟩,
      ⟨.sqrt, [115, 113, 114, 116, 0, 0, 0, 0], 4, 1, [.operand, .operand]⟩,
      ⟨.rootn, [114, 111, 111, 116, 110, 0, 0, 0], 5, 2, [.operand, .degree]⟩,
      ⟨.abs, [97, 98, 115, 0, 0, 0, 0, 0], 3, 1, [.operand, .operand]⟩] &&
    reservedWords =
      ["pi", "i", "undefined", "piecewise", "derivative", "substitute", "root", "croot", "true",
        "false", "and", "or", "not", "defined", "field", "field_element", "Icc", "Ico", "Ioc",
        "Ioo", "Ici", "Iic", "Ioi", "Iio", "union", "reals", "a", "e", "E", "I", "Pi", "inf",
        "empty"] &&
    reservedWords.length = 33

#guard recordTable

/-- Every registered name gives its key, and other lists of bytes give none:
the empty one, `sin` with a zero byte, another case, a prefix, an extension and
a name longer than the capacity. -/
private meta def lookupExact : Bool :=
  (["sin", "cos", "tan", "asin", "acos", "atan", "exp", "log", "sqrt", "rootn", "abs"].map
      fun name => lookup (ascii name)) =
    [some .sin, some .cos, some .tan, some .asin, some .acos, some .atan, some .exp, some .log,
      some .sqrt, some .rootn, some .abs] &&
    ["", "sin\x00", "SIN", "si", "sinh", "rootn\x00\x00\x00\x00"].all fun name =>
      lookup (ascii name) = none

#guard lookupExact

/-- `sinh` with a span: a syntax error with that span, no cause frame and no
exceeded limit. -/
private meta def resolveUnknown : Bool :=
  match resolve (ascii "sinh") (some { start := 4, stop := 8 }) with
  | .error e =>
    e.kind = .fault .syntax && e.span = some { start := 4, stop := 8 } && e.frames.isEmpty &&
      e.exceeded.isNone
  | .ok _ => false

#guard resolveUnknown

/-- `sin` with two arguments and `rootn` with one are syntax errors, and with
the right number of arguments there is no error before the domain. -/
private meta def callArity : Bool :=
  arityFault .sin 2 = some .syntax && arityFault .rootn 1 = some .syntax &&
    arityFault .sin 1 = none && arityFault .rootn 2 = none

#guard callArity

/-! ## Items and identities -/

/-- The 44 labels of the numerical evaluation, with three records that require
a real enclosure and four eligible ones. -/
private meta def numericalTable : Bool :=
  cellsOfRows numericalRows =
      some (Key.all.map (namesIn [.kernel, .requirement, .taylorModel, .binary64])) &&
    (Key.all.filter fun key =>
      registry.label key .requirement = .requirement .realEnclosure).length = 3 &&
    (Key.all.filter fun key => registry.label key .taylorModel = .taylorModel .eligible).length = 4

#guard numericalTable

/-- The 308 labels of the filled slots, table by table. -/
private meta def itemTable : Bool :=
  [(cutRows, [Slot.domain, .support, .cut, .closedSide, .cutValue, .principalRange]),
    (valueRows, [.atZero, .atOne, .atMinusOne, .atUnit, .family, .quarterTurns]),
    (symmetryRows, [.undefinedPoints, .period, .parity, .signRule, .conjugation, .zerosAndPoles]),
    (derivativeRows, [.derivative, .region]),
    (expansionRows, [.expansion, .poleExpansion]),
    (numericalRows, [.kernel, .requirement, .taylorModel, .binary64]),
    (analyticityRows, [.analyticity, .inference])].all fun (rows, slots) =>
      cellsOfRows rows = some (Key.all.map (namesIn slots))

#guard itemTable

/-- The ten identities with their classes, conditions and records. -/
private meta def identityTable : Bool :=
  (registry.identities.map fun e => (e.id, e.cls, e.condition, e.records.take e.count)) =
    [(.sqrtEqRootn, .unconditional, .noCondition, [.sqrt, .rootn]),
      (.rootnOne, .unconditional, .noCondition, [.rootn]),
      (.absAbs, .unconditional, .noCondition, [.abs]),
      (.rootPow, .unconditional, .noCondition, [.sqrt, .rootn]),
      (.sqrtSq, .underAssumption, .real, [.sqrt, .abs]),
      (.logExp, .underAssumption, .principalStrip, [.log, .exp]),
      (.expLog, .keepsLeftDomain, .nonzero, [.exp, .log]),
      (.sinAsin, .keepsLeftDomain, .realUnitInterval, [.sin, .asin]),
      (.cosAcos, .keepsLeftDomain, .realUnitInterval, [.cos, .acos]),
      (.tanAtan, .keepsLeftDomain, .real, [.tan, .atan])] &&
    ([IdentityClass.unconditional, .underAssumption, .keepsLeftDomain].map fun cls =>
      (registry.identities.filter (·.cls = cls)).length) = [4, 2, 4]

#guard identityTable

/-- The cut of `rootn`: none at degree 1, and that of a root at 2 and 3. -/
private meta def degreeTemplates : Bool :=
  match registry.label .rootn .cut with
  | .cut x => [1, 2, 3].map x.atDegree = [.noCut, .root, .root]
  | _ => false

#guard degreeTemplates

/-! ## The verified set -/

/-- The verified set has 247 facts, 237 labels and ten identities. -/
private meta def verifiedFactCount : Bool :=
  registry.facts.length = 247 &&
    (registry.facts.filter fun | .cell .. => true | .identity _ => false).length = 237 &&
    (registry.facts.filter fun | .cell .. => false | .identity _ => true).length = 10

#guard verifiedFactCount

/-- The 308 cells are 237 verified, 60 silent and 11 unverified ones, each in
one part, and the silent ones by slot. -/
private meta def verifiedFactPartition : Bool :=
  let parts := [Part.verified, .silent, .unverified].map registry.cellsOf
  parts.map (·.length) = [237, 60, 11] && cells.length = 308 &&
    cells.all (fun cell => (parts.filter (cell ∈ ·)).length = 1) &&
    ([Slot.atZero, .atOne, .atMinusOne, .atUnit, .signRule, .quarterTurns, .taylorModel, .family,
        .principalRange].map fun slot =>
      ((registry.cellsOf .silent).filter (·.2 = slot)).length) = [2, 5, 8, 10, 10, 8, 7, 5, 5]

#guard verifiedFactPartition

/-- The slot `expansion` is the one filled slot without a statement, and 11
others are exempt. -/
private meta def unverifiedSlots : Bool :=
  Kalyx.Spec.Registry.unverifiedSlots = [.expansion] &&
    exemptSlots =
      [.branchExpansion, .atPlusInfinity, .atMinusInfinity, .antiderivative, .integrationResult,
        .derivativeFamily, .summation, .inversion, .limitRule, .outputName, .dimensions] &&
    filledSlots.length = 28

#guard unverifiedSlots

/-- Each of the 19 and 21 changed registries has a verified set with the changed
fact, which is not in the verified set of the registry. It has no other changed
label or entry and the ten names of the identities. The changed labels lie in all
27 slots of the verified set, and the changed entries in all three classes. -/
private meta def falseFactsAreNew : Bool :=
  let all := falseFacts ++ otherFalseFacts
  falseFacts.length = 19 && otherFalseFacts.length = 21 && all.eraseDups.length = 40 &&
    (all.all fun fact => fact ∈ (registry.replace fact).facts && fact ∉ registry.facts) &&
    (all.all fun fact =>
      let table := registry.replace fact
      (Key.all.all fun key => Slot.all.all fun slot =>
        table.label key slot = registry.label key slot ||
          fact = .cell key (table.label key slot)) &&
        table.identities.map (·.id) =
          [.sqrtEqRootn, .rootnOne, .absAbs, .rootPow, .sqrtSq, .logExp, .expLog, .sinAsin,
            .cosAcos, .tanAtan] &&
        table.identities.all fun entry =>
          entry ∈ registry.identities || fact = .identity entry) &&
    ([IdentityClass.unconditional, .underAssumption, .keepsLeftDomain].all fun cls =>
      all.any fun | .cell .. => false | .identity entry => entry.cls = cls) &&
    [Slot.domain, .support, .cut, .closedSide, .cutValue, .principalRange, .atZero, .atOne,
      .atMinusOne, .atUnit, .family, .quarterTurns, .undefinedPoints, .period, .parity, .signRule,
      .conjugation, .zerosAndPoles, .derivative, .region, .poleExpansion, .kernel, .requirement,
      .taylorModel, .binary64, .analyticity, .inference].all fun slot =>
        all.any fun | .cell _ label => label.slot = slot | .identity _ => false

#guard falseFactsAreNew

end Kalyx.SpecTests.Registry
