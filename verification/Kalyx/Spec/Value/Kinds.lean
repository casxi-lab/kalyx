module

public import Kalyx.Spec.Fields.Basic
public import Kalyx.Spec.Fields.Laws

/-!
# Value model: kinds, erased polynomials, and finite binary64 identity

This module specifies the extensible value-kind registry, closed five-ring
univariate polynomial erasure, and finite binary64 bit-pattern identity of
kalyx (`docs/components/value/contract.md`, `docs/semantics.md#value-kinds`,
and `docs/components/encoding/contract.md#tag-space`).

* `ValueKind` enumerates the 53 active constructible value kinds of release
  0.3 (37 existing kinds from releases 0.1 and 0.2 with wire tags
  `0x00..=0x24`, plus 16 new release 0.3 kinds with wire tags `0x40..=0x4F`).
  There is no separate `boolean` kind (`truth` absorbs booleans), and no
  `array`, `column`, or `data-table` kind in release 0.3.
* Four reserved non-constructible slots (`0xC0..=0xC3`) are accounted for at
  the tag-partition boundary (`reservedSlotTags`, `resolveConstructibleTag`),
  bringing the total registered slots to 57 while providing no value
  constructors or value-level operations for reserved slots.
* `ErasedPoly` models the closed five-ring dispatch over the five base scalar
  coefficient rings of release 0.3 (`Rationals`, `PrimeField`, `NumberField`,
  `Integers`, and `ResidueRing`), with exact downcasting and
  `variableMismatch` on cross-ring or unequal-parent binary operations.
* `Binary64` models finite-only IEEE 754 binary64 `u64` bit patterns
  (rejecting exponent `0x7FF`), distinct `+0.0` and `-0.0`, and fixed 28-byte
  pure-integer lowercase hexadecimal display `binary64(0x<16-hex>)`.
-/

@[expose] public section

namespace Kalyx.Spec.Value

open Kalyx.Spec.Fields (LimitField Storage)

/-! ## Faults, mathematical states, and outcomes -/

/-- Fault kinds reported by value-model, collection, tag-resolution, and
session-assignment operations (`docs/components/value/contract.md`). -/
inductive ValueFault where
  /-- Operation, operand kind, reserved slot, or reserved name in a session
  assignment is not supported. -/
  | unsupported
  /-- Duplicate key or invalid identifier key in construction or binding. -/
  | invalidBinding
  /-- Reversed slice bounds (`lo > hi` with `hi <= len`). -/
  | invalidInterval
  /-- Binary polynomial operation across distinct rings or unequal parents. -/
  | variableMismatch
  /-- Malformed or unassigned tag, or non-finite binary64 bit pattern. -/
  | invalidEncoding
  /-- Session assignment at the largest version number, which no limit
  governs. -/
  | internal
  deriving DecidableEq, Repr

/-- Mathematical result states shared across the library
(`docs/components/errors/contract.md`). -/
inductive MathState where
  | notConverged
  | unevaluated
  | notApplicable
  | undecided
  | iterationLimit
  deriving DecidableEq, Repr

/-- The outcome of a value-model or collection operation: a value, a domain
fault, a resource limit naming its `LimitField`, cancellation, or an expired
deadline. -/
inductive ValueOutcome (A : Type) where
  | value (v : A)
  | fault (kind : ValueFault)
  | resourceLimit (field : LimitField)
  | cancelled
  | deadlineExceeded
  deriving DecidableEq, Repr

/-- Apply `f` to a successful outcome, preserving every failure. -/
def ValueOutcome.map {A B : Type} (f : A -> B) : ValueOutcome A -> ValueOutcome B
  | .value v => .value (f v)
  | .fault e => .fault e
  | .resourceLimit l => .resourceLimit l
  | .cancelled => .cancelled
  | .deadlineExceeded => .deadlineExceeded

/-- Sequential composition of value outcomes. -/
def ValueOutcome.bind {A B : Type} :
    ValueOutcome A -> (A -> ValueOutcome B) -> ValueOutcome B
  | .value v, f => f v
  | .fault e, _ => .fault e
  | .resourceLimit l, _ => .resourceLimit l
  | .cancelled, _ => .cancelled
  | .deadlineExceeded, _ => .deadlineExceeded

/-! ## Value-kind registry (`N = 53` active constructible kinds) -/

/-- Whether an active constructible value kind originated in releases 0.1-0.2
or was added in release 0.3. -/
inductive KindOrigin where
  | existing0102
  | release03
  deriving DecidableEq, Repr

/-- Static metadata entry for one active constructible value kind. -/
structure KindDescriptor where
  /-- Canonical registry name (lowercase ASCII letters, digits, and `-`). -/
  name : String
  /-- Canonical 1-byte wire tag in `0x00..=0xBF`. -/
  tag : Nat
  /-- Release origin group. -/
  origin : KindOrigin
  /-- Whether the input grammar accepts a literal or constructor syntax. -/
  hasInputSyntax : Bool
  deriving DecidableEq, Repr

/-- The 53 active constructible value kinds of release 0.3: 37 existing kinds
(`0x00..=0x24`, with `truth` unifying booleans) and 16 new release 0.3 kinds
(`0x40..=0x4F`). Arrays, columns, data tables, and the four reserved future
slots are excluded. -/
inductive ValueKind where
  -- Releases 0.1-0.2 (37 kinds, tags 0x00..=0x24)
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
  | query
  | multivariateRing
  | multivariatePolynomial
  | multivariateDivision
  | multivariateFactorization
  | series
  | realAlgebraic
  | complexAlgebraic
  | complexRoots
  | realSet
  | relation
  | numberField
  | fieldElement
  | number
  | constant
  | algebraicConstant
  | complexAlgebraicConstant
  | symbol
  | call
  | piecewise
  | formalCall
  | power
  | product
  | sum
  | condition
  | truth
  | evidence
  -- Release 0.3 additions (16 kinds, tags 0x40..=0x4F)
  | precision
  | realBall
  | complexBall
  | roundedReal
  | text
  | list
  | tuple
  | record
  | map
  | iterator
  | userFunction
  | program
  | binary64
  | randomStream
  | polynomial
  | assumptionScope
  deriving DecidableEq, Repr

/-- The static descriptor of each active constructible value kind, matching
`docs/components/value/contract.md#value-kind-registry-table`. -/
def ValueKind.descriptor : ValueKind -> KindDescriptor
  | .term => KindDescriptor.mk "term" 0x00 .existing0102 true
  | .divrem => KindDescriptor.mk "divrem" 0x01 .existing0102 false
  | .gcdex => KindDescriptor.mk "gcdex" 0x02 .existing0102 false
  | .squarefree => KindDescriptor.mk "squarefree" 0x03 .existing0102 false
  | .roots => KindDescriptor.mk "roots" 0x04 .existing0102 false
  | .rootCount => KindDescriptor.mk "root-count" 0x05 .existing0102 false
  | .functionValue => KindDescriptor.mk "function-value" 0x06 .existing0102 true
  | .factorization => KindDescriptor.mk "factorization" 0x07 .existing0102 false
  | .partialFractions => KindDescriptor.mk "partial-fractions" 0x08 .existing0102 false
  | .rationalFunction => KindDescriptor.mk "rational-function" 0x09 .existing0102 false
  | .query => KindDescriptor.mk "query" 0x0A .existing0102 false
  | .multivariateRing => KindDescriptor.mk "multivariate-ring" 0x0B .existing0102 false
  | .multivariatePolynomial => KindDescriptor.mk "multivariate-polynomial" 0x0C .existing0102 false
  | .multivariateDivision => KindDescriptor.mk "multivariate-division" 0x0D .existing0102 false
  | .multivariateFactorization => KindDescriptor.mk "multivariate-factorization" 0x0E .existing0102 false
  | .series => KindDescriptor.mk "series" 0x0F .existing0102 false
  | .realAlgebraic => KindDescriptor.mk "real-algebraic" 0x10 .existing0102 true
  | .complexAlgebraic => KindDescriptor.mk "complex-algebraic" 0x11 .existing0102 true
  | .complexRoots => KindDescriptor.mk "complex-roots" 0x12 .existing0102 false
  | .realSet => KindDescriptor.mk "real-set" 0x13 .existing0102 true
  | .relation => KindDescriptor.mk "relation" 0x14 .existing0102 false
  | .numberField => KindDescriptor.mk "number-field" 0x15 .existing0102 true
  | .fieldElement => KindDescriptor.mk "field-element" 0x16 .existing0102 true
  | .number => KindDescriptor.mk "number" 0x17 .existing0102 true
  | .constant => KindDescriptor.mk "constant" 0x18 .existing0102 true
  | .algebraicConstant => KindDescriptor.mk "algebraic-constant" 0x19 .existing0102 true
  | .complexAlgebraicConstant => KindDescriptor.mk "complex-algebraic-constant" 0x1A .existing0102 true
  | .symbol => KindDescriptor.mk "symbol" 0x1B .existing0102 true
  | .call => KindDescriptor.mk "call" 0x1C .existing0102 true
  | .piecewise => KindDescriptor.mk "piecewise" 0x1D .existing0102 true
  | .formalCall => KindDescriptor.mk "formal-call" 0x1E .existing0102 true
  | .power => KindDescriptor.mk "power" 0x1F .existing0102 true
  | .product => KindDescriptor.mk "product" 0x20 .existing0102 true
  | .sum => KindDescriptor.mk "sum" 0x21 .existing0102 true
  | .condition => KindDescriptor.mk "condition" 0x22 .existing0102 true
  | .truth => KindDescriptor.mk "truth" 0x23 .existing0102 true
  | .evidence => KindDescriptor.mk "evidence" 0x24 .existing0102 false
  | .precision => KindDescriptor.mk "precision" 0x40 .release03 false
  | .realBall => KindDescriptor.mk "real-ball" 0x41 .release03 false
  | .complexBall => KindDescriptor.mk "complex-ball" 0x42 .release03 false
  | .roundedReal => KindDescriptor.mk "rounded-real" 0x43 .release03 false
  | .text => KindDescriptor.mk "text" 0x44 .release03 true
  | .list => KindDescriptor.mk "list" 0x45 .release03 true
  | .tuple => KindDescriptor.mk "tuple" 0x46 .release03 true
  | .record => KindDescriptor.mk "record" 0x47 .release03 true
  | .map => KindDescriptor.mk "map" 0x48 .release03 true
  | .iterator => KindDescriptor.mk "iterator" 0x49 .release03 false
  | .userFunction => KindDescriptor.mk "user-function" 0x4A .release03 true
  | .program => KindDescriptor.mk "program" 0x4B .release03 true
  | .binary64 => KindDescriptor.mk "binary64" 0x4C .release03 false
  | .randomStream => KindDescriptor.mk "random-stream" 0x4D .release03 false
  | .polynomial => KindDescriptor.mk "polynomial" 0x4E .release03 false
  | .assumptionScope => KindDescriptor.mk "assumption-scope" 0x4F .release03 true

/-- Canonical list of all 53 active constructible value kinds in table order. -/
def ValueKind.all : List ValueKind :=
  [ .term, .divrem, .gcdex, .squarefree, .roots, .rootCount, .functionValue,
    .factorization, .partialFractions, .rationalFunction, .query,
    .multivariateRing, .multivariatePolynomial, .multivariateDivision,
    .multivariateFactorization, .series, .realAlgebraic, .complexAlgebraic,
    .complexRoots, .realSet, .relation, .numberField, .fieldElement, .number,
    .constant, .algebraicConstant, .complexAlgebraicConstant, .symbol, .call,
    .piecewise, .formalCall, .power, .product, .sum, .condition, .truth,
    .evidence, .precision, .realBall, .complexBall, .roundedReal, .text,
    .list, .tuple, .record, .map, .iterator, .userFunction, .program,
    .binary64, .randomStream, .polynomial, .assumptionScope ]

/-- Whether a character is a lowercase ASCII letter `a`..`z`. -/
def isAsciiLower (c : Char) : Bool :=
  0x61 <= c.val && c.val <= 0x7A

/-- Whether a character is an ASCII decimal digit `0`..`9`. -/
def isAsciiDigit (c : Char) : Bool :=
  0x30 <= c.val && c.val <= 0x39

/-- Whether a string is a valid canonical value-kind registry name:
non-empty, starting with a lowercase ASCII letter, followed by lowercase ASCII
letters, digits, or `-`. -/
def isKindName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => isAsciiLower c && cs.all fun d => isAsciiLower d || isAsciiDigit d || d == '-'

/-- The 4 wire tags reserved for non-constructible future slots (`0xC0..=0xC3`).
No value constructors or value-level operations exist for these slots in
release 0.3. -/
def reservedSlotTags : List Nat := [0xC0, 0xC1, 0xC2, 0xC3]

/-- Total registered slots in the static table: 53 active constructible kinds
plus 4 reserved non-constructible slots. -/
def totalRegisteredSlots : Nat := ValueKind.all.length + reservedSlotTags.length

/-- Partition classification of a 1-byte value tag. -/
inductive TagClass where
  | active (kind : ValueKind)
  | reservedSlot
  | unassigned
  deriving DecidableEq, Repr

/-- Look up an active constructible kind by its 1-byte wire tag. -/
def ValueKind.ofTag? (tag : Nat) : Option ValueKind :=
  ValueKind.all.find? fun k => k.descriptor.tag == tag

/-- Classify a 1-byte tag into an active constructible kind, a reserved
non-constructible slot, or an unassigned tag. -/
def classifyTag (tag : Nat) : TagClass :=
  match ValueKind.ofTag? tag with
  | some k => .active k
  | none => if reservedSlotTags.contains tag then .reservedSlot else .unassigned

/-- Resolve a 1-byte tag at the construction/decoding boundary: active kinds
succeed, reserved slots fail with `unsupported`, and unassigned tags fail with
`invalidEncoding`. -/
def resolveConstructibleTag (tag : Nat) : ValueOutcome ValueKind :=
  match classifyTag tag with
  | .active k => .value k
  | .reservedSlot => .fault .unsupported
  | .unassigned => .fault .invalidEncoding

/-! ## Closed five-ring erased univariate polynomials (`ErasedPolynomial`) -/

/-- The five closed base scalar coefficient rings supported by
`ErasedPolynomial` in release 0.3. Nested polynomial coefficient rings are
excluded. -/
inductive BaseScalarRing where
  | rationals
  | primeField
  | numberField
  | integers
  | residueRing
  deriving DecidableEq, Repr

/-- All five closed base scalar coefficient rings. -/
def BaseScalarRing.all : List BaseScalarRing :=
  [.rationals, .primeField, .numberField, .integers, .residueRing]

/-- An erased univariate polynomial tagged with its base scalar ring, pairing
a parent ring descriptor and a polynomial element. -/
structure ErasedPoly (Parent Elem : Type) where
  ring : BaseScalarRing
  parent : Parent
  poly : Elem
  deriving DecidableEq, Repr

/-- Exact downcasting of an erased polynomial to a requested base scalar ring. -/
def ErasedPoly.downcast {Parent Elem : Type} (target : BaseScalarRing)
    (p : ErasedPoly Parent Elem) : Option (Prod Parent Elem) :=
  if p.ring == target then some (p.parent, p.poly) else none

/-- Domain compatibility check for binary operations on two erased
polynomials: requires both the same base ring variant and `sameParent`. -/
def ErasedPoly.checkPair {Parent Elem : Type}
    (sameParent : BaseScalarRing -> Parent -> Parent -> Bool)
    (a b : ErasedPoly Parent Elem) : ValueOutcome Unit :=
  if a.ring == b.ring && sameParent a.ring a.parent b.parent then
    .value ()
  else
    .fault .variableMismatch

/-! ## Finite `binary64` bit-pattern identity and integer hex display -/

/-- The 11-bit IEEE 754 binary64 exponent field (bits 52..62) of a `u64`
bit pattern. -/
def binary64Exponent (bits : Nat) : Nat :=
  (bits / 2 ^ 52) % 2 ^ 11

/-- Whether `bits` represents a finite IEEE 754 binary64 bit pattern: fits in
64 bits and has exponent strictly below `0x7FF` (excluding NaN and infinities). -/
def isFiniteBinary64Bits (bits : Nat) : Bool :=
  decide (bits < 2 ^ 64) && decide (binary64Exponent bits != 0x7FF)

/-- Construct a validated finite binary64 bit pattern, rejecting non-finite
or out-of-range patterns with `invalidEncoding`. -/
def mkBinary64Bits (bits : Nat) : ValueOutcome Nat :=
  if isFiniteBinary64Bits bits then .value bits else .fault .invalidEncoding

/-- Lowercase hexadecimal character for a 4-bit nibble `0..15`. -/
def lowerHexDigit (n : Nat) : Char :=
  match n % 16 with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

/-- Extract the 16 lowercase hexadecimal digits of a 64-bit integer from most
significant nibble (15) down to least significant nibble (0) using pure integer
shifts and masking. -/
def binary64HexDigits (bits : Nat) : List Char :=
  (List.range 16).map fun i => lowerHexDigit ((bits / 2 ^ (4 * (15 - i))) % 16)

/-- Canonical pure-integer display of a binary64 bit pattern:
`binary64(0x<16-hex>)`, fixed length 28 ASCII bytes. -/
def binary64Display (bits : Nat) : String :=
  "binary64(0x" ++ String.ofList (binary64HexDigits bits) ++ ")"

end Kalyx.Spec.Value

end
