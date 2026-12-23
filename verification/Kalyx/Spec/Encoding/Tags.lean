module

public import Kalyx.Spec.Encoding.Primitives

/-!
# Stable value encoding: disjoint tag space, 3-part partition, and enum tables

This module freezes the wire-level tag space, exact 3-part specification
partition, and five shared result enum fixed 16-code tables of
`docs/components/encoding/contract.md`:

* Fixed version byte `0x01`.
* Disjoint 1-byte top-level tag space (`ENC-R03`):
  - `0x00..=0x24`: 37 existing release 0.1-0.2 constructible data kinds;
  - `0x40..=0x4F`: 16 release 0.3 constructible data kinds;
  - `0xC0..=0xC3`: 4 reserved non-constructible slots (`quantity`, `date`,
    `distribution`, `geometry`) decoding to `FaultKind::Unsupported`;
  - `0xD0..=0xD2`: 3 stored-value class bytes (`Data`, `VerifiableResult`,
    `ExpensiveResult`);
  - `0xE0`: environment snapshot format byte (reserved, deferred to 1.0);
  - `0xFF`: multibyte escape sentinel (rejected as a top-level tag);
  - all remaining bytes (`0x25..=0x3F`, `0x50..=0xBF`, `0xC4..=0xCF`,
    `0xD3..=0xDF`, `0xE1..=0xFE`): unassigned (`FaultKind::InvalidEncoding`).
* Exact 3-part partition covering all 53 constructible kinds + 4 reserved
  slots = 57 disjoint slots (excluding snapshots and exact matrices):
  - Part 1: 44 constructible kinds (`0x00..=0x24` [37] + `0x40..=0x43`,
    `0x4C`, `0x4E`, `0x4F` [7]) + 4 reserved slots (`0xC0..=0xC3`) + stored
    classes `0xD0..=0xD2`, snapshot marker `0xE0`, escape `0xFF`.
  - Part 2: 6 constructible kinds (`0x44..=0x48` collections with `MapKey` +
    base iterator `0x49` stages `0x00..=0x04` and `0x07`).
  - Part 3: 3 constructible kinds (`0x4A` user-function, `0x4B` program,
    `0x4D` random-stream) + higher-order iterator stages (`0x05`, `0x06`).
* Five shared result enum non-overlapping 16-code byte tables:
  `MathState` (`0x00..=0x0F`), `Truth` (`0x10..=0x1F`),
  `Evidence` (`0x20..=0x2F`), `Completeness` (`0x30..=0x3F`), and
  `Guarantee` (`0x40..=0x4F`).
* Two payload code tables of the numerical kinds, outside the shared 16-code
  tables: `NumericMethod` (`0x00..=0x12`, 19 methods) and the relation of a
  rounded value to its exact value (`0x00..=0x02`).
-/

@[expose] public section

namespace Kalyx.Spec.Encoding

open Kalyx.Spec.Value (MathState Truth ValueKind)

/-! ## Version byte and top-level format constants -/

/-- Fixed top-level wire format version byte (`0x01`). -/
def version : Byte := 0x01

/-- Environment snapshot format byte (`0xE0`), reserved and deferred to 1.0. -/
def snapshotFormatByte : Byte := 0xE0

/-- Reserved multibyte escape sentinel (`0xFF`), rejected as a top-level tag. -/
def escapeSentinel : Byte := 0xFF

/-! ## Five shared result enum fixed 16-code tables -/

/-- Evidence classification carried by query answers
(`docs/components/shared-results/contract.md`). -/
inductive Evidence where
  | proved
  | refuted
  | numericEvidence
  | unknown
  deriving DecidableEq, Repr

/-- Completeness classification carried by solved relations
(`docs/components/shared-results/contract.md`). -/
inductive Completeness where
  | complete
  | partialWithResidual
  | unsolved
  deriving DecidableEq, Repr

/-- Guarantee level carried by numerical enclosures
(`docs/components/shared-results/contract.md`). -/
inductive Guarantee where
  | exact
  | certified
  | estimated
  | heuristic
  deriving DecidableEq, Repr

/-- All five `MathState` variants in code order. -/
def allMathStates : List MathState :=
  [.notConverged, .unevaluated, .notApplicable, .undecided, .iterationLimit]

/-- All three `Truth` variants in code order. -/
def allTruths : List Truth :=
  [.false, .true, .unknown]

/-- All four `Evidence` variants in code order. -/
def allEvidences : List Evidence :=
  [.proved, .refuted, .numericEvidence, .unknown]

/-- All three `Completeness` variants in code order. -/
def allCompletenesses : List Completeness :=
  [.complete, .partialWithResidual, .unsolved]

/-- All four `Guarantee` variants in code order. -/
def allGuarantees : List Guarantee :=
  [.exact, .certified, .estimated, .heuristic]

/-- Fixed wire byte for `MathState` (reserved range `0x00..=0x0F`). -/
def encodeMathState : MathState -> Byte
  | .notConverged => 0x00
  | .unevaluated => 0x01
  | .notApplicable => 0x02
  | .undecided => 0x03
  | .iterationLimit => 0x04

/-- Strict decoder for `MathState` bytes; any unassigned byte fails with
`invalid`. -/
def decodeMathStateByte (b : Byte) : Dec MathState :=
  match b with
  | 0x00 => .ok .notConverged
  | 0x01 => .ok .unevaluated
  | 0x02 => .ok .notApplicable
  | 0x03 => .ok .undecided
  | 0x04 => .ok .iterationLimit
  | _ => .error .invalid

/-- Fixed wire byte for `Truth` (reserved range `0x10..=0x1F`). -/
def encodeTruth : Truth -> Byte
  | .false => 0x10
  | .true => 0x11
  | .unknown => 0x12

/-- Strict decoder for `Truth` bytes; any unassigned byte fails with `invalid`. -/
def decodeTruthByte (b : Byte) : Dec Truth :=
  match b with
  | 0x10 => .ok .false
  | 0x11 => .ok .true
  | 0x12 => .ok .unknown
  | _ => .error .invalid

/-- Fixed wire byte for `Evidence` (reserved range `0x20..=0x2F`). -/
def encodeEvidence : Evidence -> Byte
  | .proved => 0x20
  | .refuted => 0x21
  | .numericEvidence => 0x22
  | .unknown => 0x23

/-- Strict decoder for `Evidence` bytes; any unassigned byte fails with
`invalid`. -/
def decodeEvidenceByte (b : Byte) : Dec Evidence :=
  match b with
  | 0x20 => .ok .proved
  | 0x21 => .ok .refuted
  | 0x22 => .ok .numericEvidence
  | 0x23 => .ok .unknown
  | _ => .error .invalid

/-- Fixed wire byte for `Completeness` (reserved range `0x30..=0x3F`). -/
def encodeCompleteness : Completeness -> Byte
  | .complete => 0x30
  | .partialWithResidual => 0x31
  | .unsolved => 0x32

/-- Strict decoder for `Completeness` bytes; any unassigned byte fails with
`invalid`. -/
def decodeCompletenessByte (b : Byte) : Dec Completeness :=
  match b with
  | 0x30 => .ok .complete
  | 0x31 => .ok .partialWithResidual
  | 0x32 => .ok .unsolved
  | _ => .error .invalid

/-- Fixed wire byte for `Guarantee` (reserved range `0x40..=0x4F`). -/
def encodeGuarantee : Guarantee -> Byte
  | .exact => 0x40
  | .certified => 0x41
  | .estimated => 0x42
  | .heuristic => 0x43

/-- Strict decoder for `Guarantee` bytes; any unassigned byte fails with
`invalid`. -/
def decodeGuaranteeByte (b : Byte) : Dec Guarantee :=
  match b with
  | 0x40 => .ok .exact
  | 0x41 => .ok .certified
  | 0x42 => .ok .estimated
  | 0x43 => .ok .heuristic
  | _ => .error .invalid

/-- Stream reader for a single enum byte. -/
def readEnumByte {E : Type} (dec : Byte -> Dec E) : List Byte -> Dec (Prod E (List Byte))
  | [] => .error .invalid
  | b :: rest => (dec b).map fun e => (e, rest)

/-! ## Payload code tables of the numerical kinds -/

/-- Numerical method carried by `real-ball` (`0x41`) and `complex-ball`
(`0x42`), in the declaration order of `NumericMethod` in
`src/numerical/result.rs`. -/
inductive NumericMethod where
  | ball
  | interval
  | evaluation
  | integerRoot
  | machinSeries
  | expSeries
  | logSeries
  | atanSeries
  | asinAtan
  | acosAtan
  | trigSeries
  | tanQuotient
  | complexExp
  | complexArg
  | complexLog
  | complexRoot
  | complexTrig
  | complexTan
  | complexPower
  deriving DecidableEq, Repr

/-- All 19 numerical methods in code order. -/
def NumericMethod.all : List NumericMethod :=
  [ .ball, .interval, .evaluation, .integerRoot, .machinSeries, .expSeries, .logSeries,
    .atanSeries, .asinAtan, .acosAtan, .trigSeries, .tanQuotient, .complexExp, .complexArg,
    .complexLog, .complexRoot, .complexTrig, .complexTan, .complexPower ]

/-- Fixed wire byte of a `NumericMethod` (`0x00..=0x12`). The table lies inside
the numerical payloads, so it is not one of the shared 16-code tables. -/
def NumericMethod.byte : NumericMethod -> Byte
  | .ball => 0x00
  | .interval => 0x01
  | .evaluation => 0x02
  | .integerRoot => 0x03
  | .machinSeries => 0x04
  | .expSeries => 0x05
  | .logSeries => 0x06
  | .atanSeries => 0x07
  | .asinAtan => 0x08
  | .acosAtan => 0x09
  | .trigSeries => 0x0A
  | .tanQuotient => 0x0B
  | .complexExp => 0x0C
  | .complexArg => 0x0D
  | .complexLog => 0x0E
  | .complexRoot => 0x0F
  | .complexTrig => 0x10
  | .complexTan => 0x11
  | .complexPower => 0x12

/-- Strict decoder for `NumericMethod` bytes; any byte above `0x12` fails with
`invalid`. -/
def NumericMethod.ofByte : Byte -> Dec NumericMethod
  | 0x00 => .ok .ball
  | 0x01 => .ok .interval
  | 0x02 => .ok .evaluation
  | 0x03 => .ok .integerRoot
  | 0x04 => .ok .machinSeries
  | 0x05 => .ok .expSeries
  | 0x06 => .ok .logSeries
  | 0x07 => .ok .atanSeries
  | 0x08 => .ok .asinAtan
  | 0x09 => .ok .acosAtan
  | 0x0A => .ok .trigSeries
  | 0x0B => .ok .tanQuotient
  | 0x0C => .ok .complexExp
  | 0x0D => .ok .complexArg
  | 0x0E => .ok .complexLog
  | 0x0F => .ok .complexRoot
  | 0x10 => .ok .complexTrig
  | 0x11 => .ok .complexTan
  | 0x12 => .ok .complexPower
  | _ => .error .invalid

/-- Fixed wire byte of the relation of a rounded value to its exact value
(`rounded-real`, `0x43`): `0x00` less, `0x01` equal, `0x02` greater. -/
def relationByte : Ordering -> Byte
  | .lt => 0x00
  | .eq => 0x01
  | .gt => 0x02

/-- Strict decoder for relation bytes; any byte above `0x02` fails with
`invalid`. -/
def decodeRelationByte : Byte -> Dec Ordering
  | 0x00 => .ok .lt
  | 0x01 => .ok .eq
  | 0x02 => .ok .gt
  | _ => .error .invalid

/-! ## Stored-value classes and reserved non-constructible slots -/

/-- The three stored-value classes (`0xD0..=0xD2`, `ENC-R03`, `ENC-R08`). -/
inductive StoredKind where
  | data
  | verifiable
  | expensive
  deriving DecidableEq, Repr

/-- All three stored-value classes. -/
def StoredKind.all : List StoredKind :=
  [.data, .verifiable, .expensive]

/-- Wire class byte of a stored value (`0xD0`, `0xD1`, `0xD2`). -/
def StoredKind.byte : StoredKind -> Byte
  | .data => 0xD0
  | .verifiable => 0xD1
  | .expensive => 0xD2

/-- Decode a stored-value class byte (`none` outside `0xD0..=0xD2`). -/
def StoredKind.ofByte : Byte -> Option StoredKind
  | 0xD0 => some .data
  | 0xD1 => some .verifiable
  | 0xD2 => some .expensive
  | _ => none

/-- The four reserved non-constructible value slots (`0xC0..=0xC3`), each
decoding deterministically to `FaultKind::Unsupported`. -/
inductive ReservedSlot where
  | quantity
  | date
  | distribution
  | geometry
  deriving DecidableEq, Repr

/-- All four reserved non-constructible slots. -/
def ReservedSlot.all : List ReservedSlot :=
  [.quantity, .date, .distribution, .geometry]

/-- Wire tag of a reserved non-constructible slot (`0xC0..=0xC3`). -/
def ReservedSlot.tag : ReservedSlot -> Byte
  | .quantity => 0xC0
  | .date => 0xC1
  | .distribution => 0xC2
  | .geometry => 0xC3

/-- Decode a reserved slot tag (`none` outside `0xC0..=0xC3`). -/
def ReservedSlot.ofTag? : Byte -> Option ReservedSlot
  | 0xC0 => some .quantity
  | 0xC1 => some .date
  | 0xC2 => some .distribution
  | 0xC3 => some .geometry
  | _ => none

/-! ## Exact 3-part encoding specification partition (53 + 4 = 57 slots) -/

/-- The three encoding specification parts partitioning all 53 constructible
value kinds of release 0.3 (excluding 1.0 snapshots and 0.4 exact matrices). -/
inductive EncodingPart where
  | part1
  | part2
  | part3
  deriving DecidableEq, Repr

/-- Exact assignment of every active constructible `ValueKind` to its
specification part:
* `part1` (44 kinds): `0x00..=0x24` (37) + `0x40..=0x43`, `0x4C`, `0x4E`,
  `0x4F` (7);
* `part2` (6 kinds): `0x44..=0x48` collections with `MapKey` + `0x49` base
  iterator (`0x00..=0x04` and `0x07`);
* `part3` (3 kinds): `0x4A` user-function, `0x4B` program, `0x4D`
  random-stream (plus higher-order iterator stages `0x05`/`0x06`). -/
def encodingPartOf : ValueKind -> EncodingPart
  | .text | .list | .tuple | .record | .map | .iterator => .part2
  | .userFunction | .program | .randomStream => .part3
  | _ => .part1

/-- All constructible `ValueKind`s belonging to a given specification part. -/
def kindsInPart (p : EncodingPart) : List ValueKind :=
  ValueKind.all.filter fun k => encodingPartOf k == p

/-- Disjoint classification of every first byte after version `0x01`. -/
inductive TopTagClass where
  | data (kind : ValueKind)
  | reserved (slot : ReservedSlot)
  | stored (kind : StoredKind)
  | snapshot
  | escape
  | unassigned
  deriving DecidableEq, Repr

/-- Total partition classification of a top-level second byte (`0x00..=0xFF`
and beyond). -/
def classifyTopTag (b : Byte) : TopTagClass :=
  match ValueKind.ofTag? b with
  | some k => .data k
  | none =>
    match ReservedSlot.ofTag? b with
    | some s => .reserved s
    | none =>
      match StoredKind.ofByte b with
      | some sk => .stored sk
      | none =>
        if b = snapshotFormatByte then .snapshot
        else if b = escapeSentinel then .escape
        else .unassigned

/-! ## Part 1 sub-classifications (algebraic flavors and 26 structured kinds) -/

/-- The four algebraic-number value tags sharing canonical `(minPoly, rootIndex)`
identity (`0x10`, `0x11`, `0x19`, `0x1A`). -/
inductive AlgFlavor where
  | realAlgebraic
  | complexAlgebraic
  | algebraicConstant
  | complexAlgebraicConstant
  deriving DecidableEq, Repr

/-- Underlying `ValueKind` of an `AlgFlavor`. -/
def AlgFlavor.valueKind : AlgFlavor -> ValueKind
  | .realAlgebraic => .realAlgebraic
  | .complexAlgebraic => .complexAlgebraic
  | .algebraicConstant => .algebraicConstant
  | .complexAlgebraicConstant => .complexAlgebraicConstant

/-- Wire tag of an `AlgFlavor`. -/
def AlgFlavor.tag (fl : AlgFlavor) : Byte :=
  fl.valueKind.descriptor.tag

/-- Look up an `AlgFlavor` by its wire tag. -/
def AlgFlavor.ofTag? : Byte -> Option AlgFlavor
  | 0x10 => some .realAlgebraic
  | 0x11 => some .complexAlgebraic
  | 0x19 => some .algebraicConstant
  | 0x1A => some .complexAlgebraicConstant
  | _ => none

/-- The 26 release 0.1-0.2 Part 1 kinds represented as canonical tag-specific
byte payloads (`0x00..=0x09`, `0x0B..=0x0F`, `0x12..=0x13`, `0x15..=0x16`,
`0x1C..=0x22`), alongside the 18 dedicated structured Part 1 kinds (total 44). -/
inductive StructuredKind where
  | term
  | divrem
  | gcdex
  | squarefree
  | roots
  | rootCount
  | functionValue
  | factorization
  | partialFractions
  | rationalFunction
  | multivariateRing
  | multivariatePolynomial
  | multivariateDivision
  | multivariateFactorization
  | series
  | complexRoots
  | realSet
  | numberField
  | fieldElement
  | call
  | piecewise
  | formalCall
  | power
  | product
  | sum
  | condition
  deriving DecidableEq, Repr

/-- All 26 `StructuredKind` variants in tag order. -/
def StructuredKind.all : List StructuredKind :=
  [ .term, .divrem, .gcdex, .squarefree, .roots, .rootCount, .functionValue,
    .factorization, .partialFractions, .rationalFunction, .multivariateRing,
    .multivariatePolynomial, .multivariateDivision, .multivariateFactorization,
    .series, .complexRoots, .realSet, .numberField, .fieldElement, .call,
    .piecewise, .formalCall, .power, .product, .sum, .condition ]

/-- Underlying `ValueKind` of a `StructuredKind`. -/
def StructuredKind.valueKind : StructuredKind -> ValueKind
  | .term => .term
  | .divrem => .divrem
  | .gcdex => .gcdex
  | .squarefree => .squarefree
  | .roots => .roots
  | .rootCount => .rootCount
  | .functionValue => .functionValue
  | .factorization => .factorization
  | .partialFractions => .partialFractions
  | .rationalFunction => .rationalFunction
  | .multivariateRing => .multivariateRing
  | .multivariatePolynomial => .multivariatePolynomial
  | .multivariateDivision => .multivariateDivision
  | .multivariateFactorization => .multivariateFactorization
  | .series => .series
  | .complexRoots => .complexRoots
  | .realSet => .realSet
  | .numberField => .numberField
  | .fieldElement => .fieldElement
  | .call => .call
  | .piecewise => .piecewise
  | .formalCall => .formalCall
  | .power => .power
  | .product => .product
  | .sum => .sum
  | .condition => .condition

/-- Wire tag of a `StructuredKind`. -/
def StructuredKind.tag (sk : StructuredKind) : Byte :=
  sk.valueKind.descriptor.tag

/-- Look up a `StructuredKind` by its wire tag. -/
def StructuredKind.ofTag? (b : Byte) : Option StructuredKind :=
  StructuredKind.all.find? fun k => k.tag == b

/-- Whether a byte is one of the 44 Part 1 constructible data-value tags. -/
def isPart1DataTag (b : Byte) : Bool :=
  match ValueKind.ofTag? b with
  | some k => encodingPartOf k == .part1
  | none => false

end Kalyx.Spec.Encoding

end
