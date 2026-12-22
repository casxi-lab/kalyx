module

public import Kalyx.Spec.Encoding.Tags

/-!
# Stable value encoding: Part 1 values, canonicalization, costs, and limits

This module specifies the 44 constructible Part 1 value kinds, canonicalization
prior to encoding, the exact `(nodes, bytes)` storage cost of every kind as the
library charges it, the receiving limits, and the parameter `Reval` that stands
for the parts this specification does not model:

* `AlgNumber` models real and complex algebraic numbers with canonical
  `(minPoly, rootIndex)` identity and an optional transient isolating hint
  stripped by `canonicalize` (never encoded on the wire).
* `FiniteBinary64` models finite-only IEEE 754 binary64 bit patterns
  (rejecting exponent `0x7FF`, preserving distinct `+0.0` and `-0.0`).
* `ErasedPoly` models the closed five-ring erased univariate polynomial
  (`Rationals`, `PrimeField`, `NumberField`, `Integers`, `ResidueRing`).
  Both zero and constant erased polynomials charge the variable name length
  `l` once, on top of the parent ring header (nothing for `Q` and `Z`), so
  wire length remains `O(cost)` even for zero polynomials with long variable
  names, while bare `PolynomialRing.storage` in
  `Kalyx.Spec.Polynomials.Storage` stays `(1, 4)`.
* `Part1Value` covers all 44 Part 1 constructible value kinds (`0x00..=0x24`,
  `0x40..=0x43`, `0x4C`, `0x4E`, `0x4F`), excluding snapshots and exact
  matrices.
* `Reval` answers for the opaque payloads, for irreducibility and roots, and
  for the isolating data that decoding recomputes; `WireLimits` joins the
  receiving limits with the fixed widths of the library's integer fields.
-/

@[expose] public section

namespace Kalyx.Spec.Encoding

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Value
  (BaseScalarRing Limits MathState Truth ValueKind compareString
   isFiniteBinary64Bits storageAdd storageZero stringLt)

/-- Decidability of strict UTF-8 / Unicode scalar string order `stringLt`. -/
instance instDecidableStringLt (a b : String) : Decidable (stringLt a b) :=
  inferInstanceAs (Decidable (compareString a b = .lt))

/-! ## Named constants, rounding modes, finite binary64, and property masks -/

/-- Exact named mathematical constants (`0x18`). -/
inductive NamedConstant where
  | pi
  | imagI
  deriving DecidableEq, Repr

/-- Wire byte of a `NamedConstant`. -/
def NamedConstant.byte : NamedConstant -> Byte
  | .pi => 0x00
  | .imagI => 0x01

/-- Decode a `NamedConstant` byte. -/
def NamedConstant.ofByte : Byte -> Dec NamedConstant
  | 0x00 => .ok .pi
  | 0x01 => .ok .imagI
  | _ => .error .invalid

/-- Rounding modes carried by `precision` (`0x40`) and `rounded-real` (`0x43`). -/
inductive RoundingMode where
  | toNearestEven
  | towardPositive
  | towardNegative
  | towardZero
  | awayFromZero
  deriving DecidableEq, Repr

/-- Wire byte of a `RoundingMode`. -/
def RoundingMode.byte : RoundingMode -> Byte
  | .toNearestEven => 0x00
  | .towardPositive => 0x01
  | .towardNegative => 0x02
  | .towardZero => 0x03
  | .awayFromZero => 0x04

/-- Decode a `RoundingMode` byte. -/
def RoundingMode.ofByte : Byte -> Dec RoundingMode
  | 0x00 => .ok .toNearestEven
  | 0x01 => .ok .towardPositive
  | 0x02 => .ok .towardNegative
  | 0x03 => .ok .towardZero
  | 0x04 => .ok .awayFromZero
  | _ => .error .invalid

/-- A validated finite IEEE 754 binary64 bit pattern (`bits < 2 ^ 64` and
exponent field `!= 0x7FF`, distinguishing `+0.0` and `-0.0`). -/
structure FiniteBinary64 where
  bits : Nat
  finite : isFiniteBinary64Bits bits = true
  deriving DecidableEq, Repr

/-- The 26 class masks that an assumption about one symbol can leave: the
non-empty intersections of the masks of the nine properties (63, 31, 7, 10, 20,
11, 21, 1, 62) and of their complements in 63, without 63 itself, which records
no assumption. -/
def propertyMasks : List Nat :=
  [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 16, 20, 21, 24, 30, 31, 32, 33, 40, 42, 43, 48, 52, 53,
    56, 62]

/-- The class mask of one entry of an assumption scope (`0x4F`): one of the 26
masks of `propertyMasks`, never `0` (a contradiction) or `63` (no assumption). -/
structure PropertyMask where
  bits : Nat
  valid : propertyMasks.contains bits = true
  deriving DecidableEq, Repr

/-- Decode the 1-byte mask of a scope entry; every byte outside `propertyMasks`
fails with `invalid`. -/
def PropertyMask.ofByte (b : Byte) : Dec PropertyMask :=
  if h : propertyMasks.contains b = true then .ok (PropertyMask.mk b h) else .error .invalid

/-! ## Algebraic number canonical identity -/

/-- Transient isolating interval or root box attached to an algebraic number.
It is never part of canonical identity and never written to the wire. -/
structure IsolatingBox where
  loRe : RawFraction
  hiRe : RawFraction
  loIm : RawFraction
  hiIm : RawFraction
  deriving DecidableEq, Repr

/-- Canonical monic minimal polynomial over `Q` in `"x"` of degree `deg >= 1`:
`x^deg + sum_{(k, c) in lower} c * x^k` with strictly increasing `k < deg`.
Prior to canonicalization, `lower` may hold unreduced or zero coefficients. -/
structure AlgMinPoly where
  deg : Nat
  deg_pos : 1 <= deg
  lower : List (Prod Nat RawFraction)
  sorted : lower.Pairwise fun a b => a.1 < b.1
  belowDeg : forall t, List.Mem t lower -> t.1 < deg
  deriving DecidableEq, Repr

/-- Reduce all coefficients and drop zero terms from a sorted rational term list. -/
def canonRatTerms (ts : List (Prod Nat RawFraction)) : List (Prod Nat RawFraction) :=
  (ts.map fun t => (t.1, t.2.reduce)).filter fun t => t.2.num != 0

/-- Degree-preserving map followed by filter preserves strict degree ordering. -/
theorem pairwise_map_filter_deg {A B : Type} (f : A -> B) (p : Prod Nat B -> Bool)
    {ts : List (Prod Nat A)} (h : ts.Pairwise fun a b => a.1 < b.1) :
    ((ts.map fun t => (t.1, f t.2)).filter p).Pairwise fun a b => a.1 < b.1 := by
  have hm : (ts.map fun t => (t.1, f t.2)).Pairwise fun a b => a.1 < b.1 :=
    List.pairwise_map.mpr h
  exact hm.filter p

/-- Filtering and degree-preserving mapping preserve strict degree ordering. -/
theorem pairwise_canonRatTerms {ts : List (Prod Nat RawFraction)}
    (h : ts.Pairwise fun a b => a.1 < b.1) :
    (canonRatTerms ts).Pairwise fun a b => a.1 < b.1 :=
  pairwise_map_filter_deg RawFraction.reduce (fun t => t.2.num != 0) h

/-- Canonicalization preserves the strict upper bound on term degrees. -/
theorem belowDeg_canonRatTerms {deg : Nat} {ts : List (Prod Nat RawFraction)}
    (h : forall t, List.Mem t ts -> t.1 < deg) :
    forall t, List.Mem t (canonRatTerms ts) -> t.1 < deg := by
  intro t ht
  have ht' : Membership.mem (canonRatTerms ts) t := ht
  unfold canonRatTerms at ht'
  rw [List.mem_filter, List.mem_map] at ht'
  match ht' with
  | And.intro (Exists.intro u (And.intro hu heq)) _ =>
    subst heq
    exact h u hu

/-- Canonicalize a monic minimal polynomial: reduce coefficients and drop zero
lower terms. -/
def AlgMinPoly.canonicalize (p : AlgMinPoly) : AlgMinPoly where
  deg := p.deg
  deg_pos := p.deg_pos
  lower := canonRatTerms p.lower
  sorted := pairwise_canonRatTerms p.sorted
  belowDeg := belowDeg_canonRatTerms p.belowDeg

/-- A monic minimal polynomial is canonical when every stored lower term has a
nonzero reduced rational coefficient. -/
def AlgMinPoly.Canonical (p : AlgMinPoly) : Prop :=
  forall t, List.Mem t p.lower -> Ne t.2.num 0 /\ t.2.Reduced

/-- Real or complex algebraic number: canonical `(minPoly, rootIndex)` identity
plus an optional transient isolating box stripped before encoding. -/
structure AlgNumber where
  minPoly : AlgMinPoly
  rootIndex : Nat
  isolatingHint : Option IsolatingBox
  deriving DecidableEq, Repr

/-- Canonicalize an algebraic number: canonicalize its minimal polynomial and
strip any transient isolating box. -/
def AlgNumber.canonicalize (a : AlgNumber) : AlgNumber where
  minPoly := a.minPoly.canonicalize
  rootIndex := a.rootIndex
  isolatingHint := none

/-- An algebraic number is canonical when its minimal polynomial is canonical
and its isolating hint is stripped (`none`). -/
def AlgNumber.Canonical (a : AlgNumber) : Prop :=
  a.minPoly.Canonical /\ a.isolatingHint = none

/-! ## Closed five-ring erased univariate polynomials (`0x4E`) -/

/-- Element of a number field represented as sorted rational terms of degree
`< deg` in the generator, whose name is always `a` and is not encoded. -/
structure NfCoeff (deg : Nat) where
  terms : List (Prod Nat RawFraction)
  sorted : terms.Pairwise fun a b => a.1 < b.1
  belowDeg : forall t, List.Mem t terms -> t.1 < deg
  deriving DecidableEq, Repr

/-- Canonicalize a number-field coefficient: reduce rational terms and drop
zeros. -/
def NfCoeff.canonicalize {deg : Nat} (c : NfCoeff deg) : NfCoeff deg where
  terms := canonRatTerms c.terms
  sorted := pairwise_canonRatTerms c.sorted
  belowDeg := belowDeg_canonRatTerms c.belowDeg

/-- Whether a number-field coefficient is canonical (all stored terms nonzero
and reduced). -/
def NfCoeff.Canonical {deg : Nat} (c : NfCoeff deg) : Prop :=
  forall t, List.Mem t c.terms -> Ne t.2.num 0 /\ t.2.Reduced

/-- Closed five-ring erased univariate polynomial (`0x4E`, matching
`ErasedPolynomial` in `docs/components/value/contract.md`). A number field
carries its minimal polynomial and an optional embedding, the index of the root
that the generator denotes; a residue ring may have modulus `1`, whose only
polynomial is zero. -/
inductive ErasedPoly where
  | rationals (var : Ident) (terms : List (Prod Nat RawFraction))
      (sorted : terms.Pairwise fun a b => a.1 < b.1)
  | primeField (modulus : Nat) (mod_ge2 : 2 <= modulus) (var : Ident)
      (terms : List (Prod Nat Nat)) (sorted : terms.Pairwise fun a b => a.1 < b.1)
  | numberField (minPoly : AlgMinPoly) (embedding : Option Nat) (var : Ident)
      (terms : List (Prod Nat (NfCoeff minPoly.deg)))
      (sorted : terms.Pairwise fun a b => a.1 < b.1)
  | integers (var : Ident) (terms : List (Prod Nat Int))
      (sorted : terms.Pairwise fun a b => a.1 < b.1)
  | residueRing (modulus : Nat) (mod_pos : 1 <= modulus) (var : Ident)
      (terms : List (Prod Nat Nat)) (sorted : terms.Pairwise fun a b => a.1 < b.1)
  deriving DecidableEq, Repr

/-- Base scalar ring tag byte inside a `0x4E` erased-polynomial header. -/
def baseRingByte : BaseScalarRing -> Byte
  | .rationals => 0x00
  | .primeField => 0x01
  | .numberField => 0x02
  | .integers => 0x03
  | .residueRing => 0x04

/-- Decode a base scalar ring tag byte inside `0x4E`. -/
def decodeBaseRingByte : Byte -> Dec BaseScalarRing
  | 0x00 => .ok .rationals
  | 0x01 => .ok .primeField
  | 0x02 => .ok .numberField
  | 0x03 => .ok .integers
  | 0x04 => .ok .residueRing
  | _ => .error .invalid

/-- Base scalar ring variant of an `ErasedPoly`. -/
def ErasedPoly.ring : ErasedPoly -> BaseScalarRing
  | .rationals .. => .rationals
  | .primeField .. => .primeField
  | .numberField .. => .numberField
  | .integers .. => .integers
  | .residueRing .. => .residueRing

/-- Variable identifier of an `ErasedPoly`. -/
def ErasedPoly.var : ErasedPoly -> Ident
  | .rationals v .. => v
  | .primeField _ _ v .. => v
  | .numberField _ _ v .. => v
  | .integers v .. => v
  | .residueRing _ _ v .. => v

/-- Reduce modulo `m` and drop zero terms from a sorted modular term list. -/
def canonModTerms (m : Nat) (ts : List (Prod Nat Nat)) : List (Prod Nat Nat) :=
  (ts.map fun t => (t.1, t.2 % m)).filter fun t => t.2 != 0

/-- Drop zero integer terms from a sorted integer term list. -/
def canonIntTerms (ts : List (Prod Nat Int)) : List (Prod Nat Int) :=
  ts.filter fun t => t.2 != 0

/-- Canonicalize number-field polynomial terms and drop zero coefficients. -/
def canonNfTerms {deg : Nat} (ts : List (Prod Nat (NfCoeff deg))) :
    List (Prod Nat (NfCoeff deg)) :=
  (ts.map fun t => (t.1, t.2.canonicalize)).filter fun t => !t.2.terms.isEmpty

/-- Canonicalize an `ErasedPoly`: canonicalize ring parameters and
coefficients, and drop all zero-coefficient terms. -/
def ErasedPoly.canonicalize : ErasedPoly -> ErasedPoly
  | .rationals v ts hs =>
    .rationals v (canonRatTerms ts) (pairwise_canonRatTerms hs)
  | .primeField p hp v ts hs =>
    .primeField p hp v (canonModTerms p ts)
      (pairwise_map_filter_deg (fun r => r % p) (fun t => t.2 != 0) hs)
  | .numberField mp emb v ts hs =>
    .numberField mp.canonicalize emb v (canonNfTerms ts)
      (pairwise_map_filter_deg NfCoeff.canonicalize (fun t => !t.2.terms.isEmpty) hs)
  | .integers v ts hs =>
    .integers v (canonIntTerms ts) (hs.filter _)
  | .residueRing m hm v ts hs =>
    .residueRing m hm v (canonModTerms m ts)
      (pairwise_map_filter_deg (fun r => r % m) (fun t => t.2 != 0) hs)

/-- Canonicality predicate for `ErasedPoly`: canonical parent ring data and
strictly nonzero canonical coefficients in every stored term. -/
def ErasedPoly.Canonical : ErasedPoly -> Prop
  | .rationals _ ts _ => forall t, List.Mem t ts -> Ne t.2.num 0 /\ t.2.Reduced
  | .primeField p _ _ ts _ => forall t, List.Mem t ts -> 0 < t.2 /\ t.2 < p
  | .numberField mp _ _ ts _ =>
    mp.Canonical /\ forall t, List.Mem t ts -> t.2.Canonical /\ Ne t.2.terms []
  | .integers _ ts _ => forall t, List.Mem t ts -> Ne t.2 0
  | .residueRing m _ _ ts _ => forall t, List.Mem t ts -> 0 < t.2 /\ t.2 < m

/-! ## Part 1 constructible values (all 44 Part 1 kinds) -/

/-- Part 1 data values covering all 44 Part 1 constructible value kinds
(`0x00..=0x24`, `0x40..=0x43`, `0x4C`, `0x4E`, `0x4F`). Snapshots and exact
matrices are excluded. A numerical value carries every field that its Rust type
compares: the seven fields of `Precision`, the precision of the ball itself
(one for each part of a complex ball) beside the requested and working bits,
the method, and the relation of a rounded value to its exact value. -/
inductive Part1Value where
  | number (f : RawFraction)
  | polynomial (p : ErasedPoly)
  | binary64 (b : FiniteBinary64)
  | algebraic (flavor : AlgFlavor) (val : AlgNumber)
  | symbol (name : Ident)
  | constant (c : NamedConstant)
  | truth (t : Truth)
  | evidence (e : Evidence)
  | query (t : Truth) (e : Evidence) (payload : List UInt8)
  | relation (comp : Completeness) (payload : List UInt8)
  | precision (bits : Nat) (bits_pos : 1 <= bits) (mode : RoundingMode)
      (absTol relTol : RawFraction) (initialGuard maxGuard maxIterations : Nat)
  | realBall (lo hi : RawFraction) (le : lo.toRat <= hi.toRat)
      (guarantee : Guarantee) (bits workingBits ballBits : Nat)
      (bits_pos : 1 <= bits) (wb_ge : bits <= workingBits) (method : NumericMethod)
  | complexBall (reLo reHi imLo imHi : RawFraction)
      (re_le : reLo.toRat <= reHi.toRat) (im_le : imLo.toRat <= imHi.toRat)
      (guarantee : Guarantee) (bits workingBits reBits imBits : Nat)
      (bits_pos : 1 <= bits) (wb_ge : bits <= workingBits) (method : NumericMethod)
  | roundedReal (val : RawFraction) (mode : RoundingMode) (bits : Nat) (bits_pos : 1 <= bits)
      (relation : Ordering)
  | assumptionScope (entries : List (Prod Ident PropertyMask))
      (sorted : entries.Pairwise fun a b => stringLt a.1.name b.1.name)
  | structured (kind : StructuredKind) (payload : List UInt8)
  deriving DecidableEq, Repr

/-- The `ValueKind` of a Part 1 value. -/
def Part1Value.kind : Part1Value -> ValueKind
  | .number _ => .number
  | .polynomial _ => .polynomial
  | .binary64 _ => .binary64
  | .algebraic fl _ => fl.valueKind
  | .symbol _ => .symbol
  | .constant _ => .constant
  | .truth _ => .truth
  | .evidence _ => .evidence
  | .query .. => .query
  | .relation .. => .relation
  | .precision .. => .precision
  | .realBall .. => .realBall
  | .complexBall .. => .complexBall
  | .roundedReal .. => .roundedReal
  | .assumptionScope .. => .assumptionScope
  | .structured sk _ => sk.valueKind

/-- Canonical 1-byte wire tag of a Part 1 value. -/
def Part1Value.tag (v : Part1Value) : Byte :=
  v.kind.descriptor.tag

/-- Canonicalize a Part 1 value prior to encoding (`ENC-R02`): reduces
fractions, strips zero polynomial terms and modular overflow, and strips
transient algebraic isolating boxes. -/
def Part1Value.canonicalize : Part1Value -> Part1Value
  | .number f => .number f.reduce
  | .polynomial p => .polynomial p.canonicalize
  | .binary64 b => .binary64 b
  | .algebraic fl a => .algebraic fl a.canonicalize
  | .symbol x => .symbol x
  | .constant c => .constant c
  | .truth t => .truth t
  | .evidence e => .evidence e
  | .query t e bs => .query t e bs
  | .relation c bs => .relation c bs
  | .precision bits hpos mode atol rtol ig mg it =>
    .precision bits hpos mode atol.reduce rtol.reduce ig mg it
  | .realBall lo hi hle g bits wb bb hpos hwb m =>
    .realBall lo.reduce hi.reduce (by rw [lo.toRat_reduce, hi.toRat_reduce]; exact hle)
      g bits wb bb hpos hwb m
  | .complexBall rlo rhi ilo ihi hre him g bits wb rb ib hpos hwb m =>
    .complexBall rlo.reduce rhi.reduce ilo.reduce ihi.reduce
      (by rw [rlo.toRat_reduce, rhi.toRat_reduce]; exact hre)
      (by rw [ilo.toRat_reduce, ihi.toRat_reduce]; exact him)
      g bits wb rb ib hpos hwb m
  | .roundedReal val mode bits hpos r => .roundedReal val.reduce mode bits hpos r
  | .assumptionScope es hs => .assumptionScope es hs
  | .structured sk bs => .structured sk bs

/-- Whether a Part 1 value is already in canonical form. -/
def Part1Value.Canonical : Part1Value -> Prop
  | .number f => f.Reduced
  | .polynomial p => p.Canonical
  | .binary64 _ => True
  | .algebraic _ a => a.Canonical
  | .symbol _ => True
  | .constant _ => True
  | .truth _ => True
  | .evidence _ => True
  | .query .. => True
  | .relation .. => True
  | .precision _ _ _ atol rtol .. => atol.Reduced /\ rtol.Reduced
  | .realBall lo hi .. => lo.Reduced /\ hi.Reduced
  | .complexBall rlo rhi ilo ihi .. =>
    rlo.Reduced /\ rhi.Reduced /\ ilo.Reduced /\ ihi.Reduced
  | .roundedReal val .. => val.Reduced
  | .assumptionScope .. => True
  | .structured .. => True

/-- Canonical sameness of Part 1 values (`ENC-R01`): equal canonical forms. -/
def Part1Value.Same (v w : Part1Value) : Prop :=
  v.canonicalize = w.canonicalize

/-! ## Receiving limits (`Kalyx.Spec.Value.Limits`) and fixed widths -/

/-- Componentwise order on eight fields of the nine-field
`Kalyx.Spec.Value.Limits`, all but `maxWork`, which belongs to `Context`. The
codecs use explicit stacks and open no frame of their own; `maxFrames` counts
because validating a value again does, as in factoring a minimal polynomial. -/
structure LimitsLe (L L' : Limits) : Prop where
  inputBytes : L.maxInputBytes <= L'.maxInputBytes
  outputBytes : L.maxOutputBytes <= L'.maxOutputBytes
  depth : L.maxDepth <= L'.maxDepth
  nodes : L.maxNodes <= L'.maxNodes
  storageBytes : L.maxStorageBytes <= L'.maxStorageBytes
  integerBits : L.maxIntegerBits <= L'.maxIntegerBits
  exponent : L.maxExponent <= L'.maxExponent
  frames : L.maxFrames <= L'.maxFrames

/-- Limits with every field set to `n`. -/
def limitsGenerous (n : Nat) : Limits where
  maxWork := n
  maxInputBytes := n
  maxOutputBytes := n
  maxDepth := n
  maxNodes := n
  maxStorageBytes := n
  maxIntegerBits := n
  maxExponent := n
  maxFrames := n

/-- The receiving limits together with the bounds of the library's fixed-width
integer fields. A field wider than its type is rejected under every limit, with
the `LimitField` of the limit that the field is compared with:
* `degree` bounds a polynomial degree (`i64`), reporting `exponent`;
* `bitCount` bounds a precision and the sum of the bits and the largest guard of
  `precision` (`u32`), reporting `integerBits`;
* `primeBits` bounds the size of a prime modulus (`u32`), reporting
  `integerBits`;
* `guardBits` bounds the initial guard of `precision` (`u32`) and `iterations`
  its iteration cap (`u64`); no limit is compared with either, and both report
  `integerBits` like the other integers of `precision`. -/
structure WireLimits extends Limits where
  degree : Nat
  bitCount : Nat
  primeBits : Nat
  guardBits : Nat
  iterations : Nat

/-- The wire limits of the library under the receiving limits `L`. -/
def wireLimits (L : Limits) : WireLimits where
  toLimits := L
  degree := min L.maxExponent (2 ^ 63 - 1)
  bitCount := min L.maxIntegerBits (2 ^ 32 - 1)
  primeBits := min L.maxIntegerBits 32
  guardBits := 2 ^ 32 - 1
  iterations := 2 ^ 64 - 1

/-- The limits of the field readers: the receiving limits with `maxExponent`
lowered to the width of a degree. -/
def WireLimits.fields (W : WireLimits) : Limits :=
  { W.toLimits with maxExponent := W.degree }

/-! ## Revalidation parameter for the parts outside this specification -/

/-- The kinds whose payload is opaque here: the 26 `StructuredKind`s, the
condition and scope of `query`, and the body of `relation`, which is judged
together with its completeness. -/
inductive PayloadKind where
  | structured (kind : StructuredKind)
  | query
  | relation (comp : Completeness)
  deriving DecidableEq, Repr

/-- What decoding validates again by a computation that has limits of its own:
an opaque payload, a prime modulus, the minimal polynomial of a number field, or
an algebraic number. -/
inductive RevalItem where
  | payload (kind : PayloadKind) (bytes : List UInt8)
  | prime (p : Nat)
  | field (minPoly : AlgMinPoly)
  | root (flavor : AlgFlavor) (minPoly : AlgMinPoly) (index : Nat)
  deriving DecidableEq, Repr

/-- Isolating data that decoding computes for an algebraic number: the root index
that its cost counts (for a real value of `complex-algebraic` the index among
the real roots, otherwise the wire index) and the summed cost of the endpoints
of the isolating interval or box. -/
structure Isolation where
  index : Nat
  box : Storage
  deriving DecidableEq, Repr

/-- Everything that the codec asks of the parts outside this specification. An
implementation of the encoding supplies one `Reval` and shows its laws; the
registered statements quantify over all of them.
* `accept`, `cost` and `depth` judge an opaque payload: whether its bytes are the
  canonical payload of an existing value, and the storage cost and nesting depth
  of that value.
* `over` gives the limit that a field inside a payload exceeds; encoding and
  decoding both check it.
* `recheck` gives the limit that validating an item again exceeds. Only decoding
  checks it: encoding does not repeat a primality test, a factorization or a
  root isolation.
* `root` says whether the minimal polynomial is irreducible and the index is that
  of a root of the flavor: any root in the ascending `(Re, Im)` order of all
  roots for `complex-algebraic`, a non-real root in the same order for
  `complex-algebraic-constant`, and a real root in ascending order otherwise.
* `irreducible` judges the minimal polynomial of a number field.
* `isolate` gives the isolating data of an algebraic number.

The laws ask that a payload costs at least one node and one byte, that larger
limits never turn an accepted item into an exceeded one, and that work, which
`Context` accounts for, plays no part. -/
structure Reval where
  accept : PayloadKind -> List UInt8 -> Bool
  cost : PayloadKind -> List UInt8 -> Storage
  depth : PayloadKind -> List UInt8 -> Nat
  over : Limits -> PayloadKind -> List UInt8 -> Option LimitField
  recheck : Limits -> RevalItem -> Option LimitField
  root : AlgFlavor -> AlgMinPoly -> Nat -> Bool
  irreducible : AlgMinPoly -> Bool
  isolate : AlgFlavor -> AlgMinPoly -> Nat -> Isolation
  cost_pos : forall k bs, 1 <= (cost k bs).nodes /\ 1 <= (cost k bs).bytes
  over_mono : forall L L' k bs, LimitsLe L L' -> over L k bs = none -> over L' k bs = none
  over_work : forall L w k bs, over { L with maxWork := w } k bs = over L k bs
  recheck_mono : forall L L' x, LimitsLe L L' -> recheck L x = none -> recheck L' x = none
  recheck_work : forall L w x, recheck { L with maxWork := w } x = recheck L x

/-- The parameter that accepts everything, charges `(1, 8 + length)` for a
payload and nothing for isolating data, and exceeds no limit. -/
def Reval.permissive : Reval where
  accept _ _ := true
  cost _ bs := Storage.mk 1 (8 + bs.length)
  depth _ _ := 1
  over _ _ _ := none
  recheck _ _ := none
  root _ _ _ := true
  irreducible _ := true
  isolate _ _ i := Isolation.mk i storageZero
  cost_pos _ _ := And.intro (Nat.le_refl 1) (Nat.le_trans (by decide) (Nat.le_add_right 8 _))
  over_mono _ _ _ _ _ _ := rfl
  over_work _ _ _ _ := rfl
  recheck_mono _ _ _ _ _ := rfl
  recheck_work _ _ _ := rfl

/-! ## Storage cost formulas (`ENC-R07` and `0x4E` variable-name costing) -/

/-- Logical byte measure of an exact rational (`|num|.size + den.size + 3`,
at least 4). -/
def ratBytes (f : RawFraction) : Nat :=
  f.num.natAbs.size + f.den.size + 3

/-- Logical byte measure of an integer (`|z|.size + 4`). -/
def intBytes (z : Int) : Nat :=
  z.natAbs.size + 4

/-- Logical byte measure of a natural residue (`n.size + 4`). -/
def natBytes (n : Nat) : Nat :=
  n.size + 4

/-- Storage cost of a rational number `(1, ratBytes f)`. -/
def ratCost (f : RawFraction) : Storage :=
  Storage.mk 1 (ratBytes f)

/-- Operator cost of a polynomial term of degree `k` in a variable of length
`len`, matching `Kalyx.Spec.Polynomials.termCost`. -/
def opCost (len k : Nat) : Storage :=
  if k = 0 then storageZero
  else if k = 1 then Storage.mk 2 (len + 4)
  else Storage.mk 4 (len + k.size + 12)

/-- Cost of a single polynomial term `(deg, coeff)`. -/
def polyTermCost (len : Nat) (coeffCost : Storage) (deg : Nat) : Storage :=
  storageAdd (opCost len deg) coeffCost

/-- Cost of the term list of a polynomial (without the trailing zero/constant
variable-name charge or the parent ring header): `(1, 4)` when empty, else
sum of `polyTermCost` plus `(1, 4)` per addition join. -/
def polyTermsCost {C : Type} (len : Nat) (coeffCost : C -> Storage) :
    List (Prod Nat C) -> Storage
  | [] => Storage.mk 1 4
  | t :: ts =>
    let rest := ts.foldl
      (fun acc u => storageAdd acc (storageAdd (polyTermCost len (coeffCost u.2) u.1) (Storage.mk 1 4)))
      storageZero
    storageAdd (polyTermCost len (coeffCost t.2) t.1) rest

/-- Variable-name charge for erased polynomials (`0x4E`): counts `len` bytes
once whenever no term has positive degree -- covering BOTH the zero polynomial
(`[]`) and constant polynomials (`[(0, c)]`) so wire length stays `O(cost)`.
Bare `Kalyx.Spec.Polynomials.PolynomialRing.storage` stays `(1, 4)` untouched. -/
def nameCost (len : Nat) {C : Type} (ts : List (Prod Nat C)) : Storage :=
  if ts.all (fun t => t.1 == 0) then Storage.mk 0 len else storageZero

/-- Storage cost of a monic minimal polynomial (`AlgMinPoly`) in a variable of
length `len`: leading term `x^deg` plus lower rational terms. The variable of a
number field is its generator `a` (`len = 1`); an algebraic number stores no
variable name (`len = 0`). -/
def algMinPolyCost (len : Nat) (p : AlgMinPoly) : Storage :=
  let lead := polyTermCost len (Storage.mk 1 5) p.deg
  let lower := p.lower.foldl
    (fun acc t => storageAdd acc (storageAdd (polyTermCost len (ratCost t.2) t.1) (Storage.mk 1 4)))
    storageZero
  storageAdd lead lower

/-- Storage cost of a number-field coefficient `NfCoeff`: a polynomial in the
generator `a`, whose name is charged when no term has positive degree. -/
def nfCoeffCost {deg : Nat} (c : NfCoeff deg) : Storage :=
  storageAdd (polyTermsCost 1 ratCost c.terms) (nameCost 1 c.terms)

/-- Storage cost of a number field: its minimal polynomial in the generator `a`
and the embedding index, if any. -/
def fieldCost (mp : AlgMinPoly) (embedding : Option Nat) : Storage :=
  storageAdd (algMinPolyCost 1 mp)
    (match embedding with
      | none => storageZero
      | some k => Storage.mk 1 (natBytes k))

/-- Storage cost of the parent coefficient-ring header in `0x4E`: nothing for the
rationals and the integers, the modulus for the modular rings, and `fieldCost`
for a number field. -/
def ringHeaderCost : ErasedPoly -> Storage
  | .rationals .. => storageZero
  | .primeField p .. => Storage.mk 1 (natBytes p)
  | .numberField mp emb .. => fieldCost mp emb
  | .integers .. => storageZero
  | .residueRing m .. => Storage.mk 1 (natBytes m)

/-- Exact `(nodes, bytes)` cost of an `ErasedPoly` (`0x4E`): parent ring
header plus polynomial terms plus `nameCost` (charging variable name length
`l` for BOTH zero and constant polynomials). -/
def ErasedPoly.cost (p : ErasedPoly) : Storage :=
  let h := ringHeaderCost p
  match p with
  | .rationals v ts _ =>
    storageAdd h (storageAdd (polyTermsCost v.bytes.length ratCost ts)
      (nameCost v.bytes.length ts))
  | .primeField _ _ v ts _ =>
    storageAdd h (storageAdd (polyTermsCost v.bytes.length (fun r => Storage.mk 1 (natBytes r)) ts)
      (nameCost v.bytes.length ts))
  | .numberField _ _ v ts _ =>
    storageAdd h (storageAdd (polyTermsCost v.bytes.length nfCoeffCost ts)
      (nameCost v.bytes.length ts))
  | .integers v ts _ =>
    storageAdd h (storageAdd (polyTermsCost v.bytes.length (fun z => Storage.mk 1 (intBytes z)) ts)
      (nameCost v.bytes.length ts))
  | .residueRing _ _ v ts _ =>
    storageAdd h (storageAdd (polyTermsCost v.bytes.length (fun r => Storage.mk 1 (natBytes r)) ts)
      (nameCost v.bytes.length ts))

/-- Byte measure of the constant term of a minimal polynomial, `ratBytes` of zero
when it has none; the root of a minimal polynomial of degree 1 costs the same,
since negation changes no size. -/
def AlgMinPoly.constantBytes (p : AlgMinPoly) : Nat :=
  match p.lower with
  | (0, c) :: _ => ratBytes c
  | _ => 4

/-- Byte measure of the dense coefficients of a minimal polynomial from degree 0
to `deg`, each `ratBytes + 4`: 8 for each absent coefficient and 9 for the
leading one. -/
def AlgMinPoly.denseBytes (p : AlgMinPoly) : Nat :=
  p.lower.foldl (fun acc t => acc + (ratBytes t.2 + 4)) 0 +
    8 * (p.deg - p.lower.length) + 9

/-- Storage cost of an algebraic number (`0x10`, `0x11`, `0x19`, `0x1A`):
* a `real-algebraic` or `complex-algebraic` value of degree 1 is rational and
  costs `(1, 4)` plus that rational;
* any other value of these two kinds costs its root index, its minimal
  polynomial without a variable name, and the endpoints of the isolating interval
  or box that `M.isolate` gives; the index is the wire index for
  `real-algebraic` and the index of `M.isolate` for `complex-algebraic`;
* the two constants are one term node each, which counts the root index and every
  dense coefficient. -/
def AlgNumber.cost (M : Reval) (fl : AlgFlavor) (a : AlgNumber) : Storage :=
  let isolated (index : Nat) :=
    if a.minPoly.deg = 1 then Storage.mk 2 (4 + a.minPoly.constantBytes)
    else storageAdd (Storage.mk 1 (natBytes index))
      (storageAdd (algMinPolyCost 0 a.minPoly) (M.isolate fl a.minPoly a.rootIndex).box)
  match fl with
  | .realAlgebraic => isolated a.rootIndex
  | .complexAlgebraic => isolated (M.isolate fl a.minPoly a.rootIndex).index
  | .algebraicConstant => Storage.mk 1 (4 + natBytes a.rootIndex + a.minPoly.denseBytes)
  | .complexAlgebraicConstant => Storage.mk 1 (5 + natBytes a.rootIndex + a.minPoly.denseBytes)

/-- Byte length of the name of a named constant: `pi` has 2 bytes, `i` has 1. -/
def NamedConstant.nameBytes : NamedConstant -> Nat
  | .pi => 2
  | .imagI => 1

/-- Storage cost of an assumption-scope entry list: `(1, 8)` container plus
`(1, nameLen + 1)` per entry. -/
def scopeCost (es : List (Prod Ident PropertyMask)) : Storage :=
  es.foldl (fun acc e => storageAdd acc (Storage.mk 1 (e.1.bytes.length + 1))) (Storage.mk 1 8)

/-- Exact logical `(nodes, bytes)` cost of every Part 1 value (`ENC-R07`), as the
library charges the value that decoding returns. The bits, guards, iteration
cap, rounding mode, relation, guarantee and method of a numerical value have a
fixed width and are not charged. -/
def Part1Value.cost (M : Reval) : Part1Value -> Storage
  | .number f => ratCost f
  | .polynomial p => p.cost
  | .binary64 _ => Storage.mk 1 8
  | .algebraic fl a => a.cost M fl
  | .symbol x => Storage.mk 1 x.bytes.length
  | .constant c => Storage.mk 1 c.nameBytes
  | .truth _ => Storage.mk 1 1
  | .evidence _ => Storage.mk 1 1
  | .query _ _ bs => M.cost .query bs
  | .relation c bs => M.cost (.relation c) bs
  | .precision _ _ _ atol rtol _ _ _ =>
    storageAdd (Storage.mk 1 1) (storageAdd (ratCost atol) (ratCost rtol))
  | .realBall lo hi .. => storageAdd (Storage.mk 2 2) (storageAdd (ratCost lo) (ratCost hi))
  | .complexBall rlo rhi ilo ihi .. =>
    storageAdd (Storage.mk 3 3)
      (storageAdd (storageAdd (ratCost rlo) (ratCost rhi))
        (storageAdd (ratCost ilo) (ratCost ihi)))
  | .roundedReal val .. => storageAdd (Storage.mk 1 1) (ratCost val)
  | .assumptionScope es _ => scopeCost es
  | .structured sk bs => M.cost (.structured sk) bs

/-! ## Per-field receiving checks -/

/-- Check a list against a `LimitField`-returning predicate, returning the first
exceeded `LimitField` if any. -/
def firstLimitFailure {A : Type} (check : A -> Option LimitField) : List A -> Option LimitField
  | [] => none
  | x :: xs =>
    match check x with
    | some f => some f
    | none => firstLimitFailure check xs

/-- Whether a fraction passes the `maxIntegerBits` receiving check. -/
def fracFitsBool (L : Limits) (f : RawFraction) : Bool :=
  decide (f.num.natAbs.size <= L.maxIntegerBits) &&
  decide (f.den.size <= L.maxIntegerBits)

/-- First exceeded `LimitField` for a fraction (`integerBits`), or `none`. -/
def checkFracFits (L : Limits) (f : RawFraction) : Option LimitField :=
  if fracFitsBool L f then none else some .integerBits

/-- First exceeded `LimitField` for an `AlgMinPoly` (`exponent` or
`integerBits`), or `none`. -/
def checkAlgMinPolyFits (L : Limits) (p : AlgMinPoly) : Option LimitField :=
  if L.maxExponent < p.deg then some .exponent
  else firstLimitFailure (fun t =>
    if L.maxExponent < t.1 then some .exponent else checkFracFits L t.2) p.lower

/-- Whether an `AlgMinPoly` passes degree and rational bit-width checks. -/
def algMinPolyFitsBool (L : Limits) (p : AlgMinPoly) : Bool :=
  (checkAlgMinPolyFits L p).isNone

/-- `some f` when `n` exceeds `limit`, or `none`. -/
def exceeds (f : LimitField) (limit n : Nat) : Option LimitField :=
  if limit < n then some f else none

/-- The first exceeded limit of a list of checks, or `none`. -/
def firstExceeded (checks : List (Option LimitField)) : Option LimitField :=
  firstLimitFailure id checks

/-- First exceeded per-field `LimitField` for an `ErasedPoly`, or `none`. -/
def ErasedPoly.checkClassFits (W : WireLimits) (p : ErasedPoly) : Option LimitField :=
  let L := W.fields
  let name (v : Ident) := exceeds .inputBytes L.maxInputBytes v.bytes.length
  let residues (ts : List (Prod Nat Nat)) := firstLimitFailure (fun t =>
    firstExceeded [exceeds .exponent L.maxExponent t.1,
      exceeds .integerBits L.maxIntegerBits t.2.size]) ts
  match p with
  | .rationals v ts _ =>
    firstExceeded [name v, firstLimitFailure (fun t =>
      firstExceeded [exceeds .exponent L.maxExponent t.1, checkFracFits L t.2]) ts]
  | .primeField p _ v ts _ =>
    firstExceeded [exceeds .integerBits W.primeBits p.size, name v, residues ts]
  | .numberField mp emb v ts _ =>
    firstExceeded [checkAlgMinPolyFits L mp,
      emb.bind (exceeds .exponent L.maxExponent),
      name v,
      firstLimitFailure (fun t =>
        firstExceeded [exceeds .exponent L.maxExponent t.1,
          firstLimitFailure (fun u =>
            firstExceeded [exceeds .exponent L.maxExponent u.1, checkFracFits L u.2])
            t.2.terms]) ts]
  | .integers v ts _ =>
    firstExceeded [name v, firstLimitFailure (fun t =>
      firstExceeded [exceeds .exponent L.maxExponent t.1,
        exceeds .integerBits L.maxIntegerBits t.2.natAbs.size]) ts]
  | .residueRing m _ v ts _ =>
    firstExceeded [exceeds .integerBits L.maxIntegerBits m.size, name v, residues ts]

/-- Whether an `ErasedPoly` passes all per-field receiving checks (`maxInputBytes`
on identifiers, `maxIntegerBits` on integers, moduli and rationals, `maxExponent`
on degrees and the embedding index, and the fixed widths of `W`). -/
def ErasedPoly.classFits (W : WireLimits) (p : ErasedPoly) : Bool :=
  (p.checkClassFits W).isNone

/-- Nesting depth of a Part 1 value: 1 for the leaf terms (`number`, `constant`,
`symbol` and the two algebraic constants), the depth of the payload for the
kinds with an opaque payload, and 0 for the kinds without terms. -/
def Part1Value.depth (M : Reval) : Part1Value -> Nat
  | .number _ | .constant _ | .symbol _ => 1
  | .algebraic .algebraicConstant _ | .algebraic .complexAlgebraicConstant _ => 1
  | .query _ _ bs => M.depth .query bs
  | .relation c bs => M.depth (.relation c) bs
  | .structured sk bs => M.depth (.structured sk) bs
  | _ => 0

/-- First exceeded per-field `LimitField` for a Part 1 value, or `none` when all
per-field checks pass. Encoding and decoding both apply these checks:
* `maxIntegerBits` bounds every integer and rational, the tolerances of
  `precision` included, and every precision in bits;
* `precision` further bounds its bits plus its largest guard by `W.bitCount`, the
  smaller of `maxIntegerBits` and the width of a precision, and its initial guard
  and iteration cap by their own widths;
* the coefficients of an algebraic constant are charged as bytes of one node, so
  their count is bounded by `maxInputBytes` and not by the node budget. -/
def Part1Value.checkFields (M : Reval) (W : WireLimits) (v : Part1Value) : Option LimitField :=
  let L := W.fields
  let input (n : Nat) := exceeds .inputBytes L.maxInputBytes n
  let bitCount (n : Nat) := exceeds .integerBits W.bitCount n
  let algebraic (a : AlgNumber) :=
    firstExceeded [checkAlgMinPolyFits L a.minPoly, exceeds .exponent L.maxExponent a.rootIndex]
  match v with
  | .number f => checkFracFits L f
  | .polynomial p => p.checkClassFits W
  | .binary64 _ | .constant _ | .truth _ | .evidence _ => none
  | .algebraic .realAlgebraic a | .algebraic .complexAlgebraic a => algebraic a
  | .algebraic .algebraicConstant a | .algebraic .complexAlgebraicConstant a =>
    firstExceeded [input a.minPoly.lower.length, algebraic a]
  | .symbol x => input x.bytes.length
  | .query _ _ bs => firstExceeded [input bs.length, M.over W.toLimits .query bs]
  | .relation c bs => firstExceeded [input bs.length, M.over W.toLimits (.relation c) bs]
  | .precision bits _ _ atol rtol ig mg it =>
    firstExceeded [bitCount (bits + mg), checkFracFits L atol, checkFracFits L rtol,
      exceeds .integerBits W.guardBits ig, exceeds .integerBits W.iterations it]
  | .realBall lo hi _ _ bits wb bb _ _ _ =>
    firstExceeded [checkFracFits L lo, checkFracFits L hi, bitCount bits, bitCount wb, bitCount bb]
  | .complexBall rlo rhi ilo ihi _ _ _ bits wb rb ib _ _ _ =>
    firstExceeded [checkFracFits L rlo, checkFracFits L rhi, checkFracFits L ilo,
      checkFracFits L ihi, bitCount bits, bitCount wb, bitCount rb, bitCount ib]
  | .roundedReal val _ bits _ _ => firstExceeded [checkFracFits L val, bitCount bits]
  | .assumptionScope es _ => firstLimitFailure (fun e => input e.1.bytes.length) es
  | .structured sk bs => firstExceeded [input bs.length, M.over W.toLimits (.structured sk) bs]

/-- First exceeded `LimitField` among the per-field checks and `maxDepth`, or
`none`. -/
def Part1Value.checkClassFits (M : Reval) (W : WireLimits) (v : Part1Value) : Option LimitField :=
  firstExceeded [v.checkFields M W, exceeds .depth W.maxDepth (v.depth M)]

/-- Whether a Part 1 value passes the per-field and depth checks of `W`
(independent of total storage budget and total wire length). -/
def Part1Value.classFits (M : Reval) (W : WireLimits) (v : Part1Value) : Bool :=
  (v.checkClassFits M W).isNone

/-- The item of a Part 1 value that decoding validates again, if any: an opaque
payload, a prime modulus, the minimal polynomial of a number field, or an
algebraic number. -/
def Part1Value.revalItem : Part1Value -> Option RevalItem
  | .query _ _ bs => some (.payload .query bs)
  | .relation c bs => some (.payload (.relation c) bs)
  | .structured sk bs => some (.payload (.structured sk) bs)
  | .polynomial (.primeField p ..) => some (.prime p)
  | .polynomial (.numberField mp ..) => some (.field mp)
  | .algebraic fl a => some (.root fl a.minPoly a.rootIndex)
  | _ => none

/-- The limit that validating a Part 1 value again exceeds, or `none`. -/
def Part1Value.checkRecheck (M : Reval) (L : Limits) (v : Part1Value) : Option LimitField :=
  v.revalItem.bind (M.recheck L)

/-- Validating the value again stays within `L`. It holds outright for the kinds
that decoding does not validate again. -/
def Part1Value.RecheckFits (M : Reval) (L : Limits) (v : Part1Value) : Prop :=
  v.checkRecheck M L = none

/-- Whether a Part 1 value fits the body receiving limits of `L`: per-field and
depth checks, the limits of validating it again, and its `(nodes, bytes)` cost
within `maxNodes` and `maxStorageBytes`. -/
def Part1Value.FitsBody (M : Reval) (L : Limits) (v : Part1Value) : Prop :=
  v.classFits M (wireLimits L) = true /\ v.RecheckFits M L /\
    (v.cost M).nodes <= L.maxNodes /\ (v.cost M).bytes <= L.maxStorageBytes

end Kalyx.Spec.Encoding

end
