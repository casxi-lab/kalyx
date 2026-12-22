module

public import Kalyx.Spec.Encoding.Tags

/-!
# Stable value encoding: Part 1 values, canonicalization, costs, and limits

This module specifies the 44 constructible Part 1 value kinds, canonicalization
prior to encoding, exact `(nodes, bytes)` storage cost formulas aligned with
`Kalyx.Spec.Value.Cost` and the nine-field `Kalyx.Spec.Value.Limits`, and the
`ErasedPolynomial` (`0x4E`) variable-name cost rule:

* `AlgNumber` models real and complex algebraic numbers with canonical
  `(minPoly, rootIndex)` identity and an optional transient isolating hint
  stripped by `canonicalize` (never encoded on the wire).
* `FiniteBinary64` models finite-only IEEE 754 binary64 bit patterns
  (rejecting exponent `0x7FF`, preserving distinct `+0.0` and `-0.0`).
* `ErasedPoly` models the closed five-ring erased univariate polynomial
  (`Rationals`, `PrimeField`, `NumberField`, `Integers`, `ResidueRing`).
  Both zero and constant erased polynomials charge the variable name length
  `l` (`(1, 4 + l)` plus parent ring header cost) so wire length remains
  `O(cost)` even for zero polynomials with long variable names, while bare
  `PolynomialRing.storage` in `Kalyx.Spec.Polynomials.Storage` stays `(1, 4)`.
* `Part1Value` covers all 44 Part 1 constructible value kinds (`0x00..=0x24`,
  `0x40..=0x43`, `0x4C`, `0x4E`, `0x4F`), excluding snapshots and exact
  matrices.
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

/-! ## Named constants, rounding modes, and finite binary64 -/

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
  deriving DecidableEq, Repr

/-- Wire byte of a `RoundingMode`. -/
def RoundingMode.byte : RoundingMode -> Byte
  | .toNearestEven => 0x00
  | .towardPositive => 0x01
  | .towardNegative => 0x02
  | .towardZero => 0x03

/-- Decode a `RoundingMode` byte. -/
def RoundingMode.ofByte : Byte -> Dec RoundingMode
  | 0x00 => .ok .toNearestEven
  | 0x01 => .ok .towardPositive
  | 0x02 => .ok .towardNegative
  | 0x03 => .ok .towardZero
  | _ => .error .invalid

/-- A validated finite IEEE 754 binary64 bit pattern (`bits < 2 ^ 64` and
exponent field `!= 0x7FF`, distinguishing `+0.0` and `-0.0`). -/
structure FiniteBinary64 where
  bits : Nat
  finite : isFiniteBinary64Bits bits = true
  deriving DecidableEq, Repr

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

/-- Element of an embedded algebraic number field represented as sorted
rational terms in the generator of degree `< deg`. -/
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
`ErasedPolynomial` in `docs/components/value/contract.md`). -/
inductive ErasedPoly where
  | rationals (var : Ident) (terms : List (Prod Nat RawFraction))
      (sorted : terms.Pairwise fun a b => a.1 < b.1)
  | primeField (modulus : Nat) (mod_ge2 : 2 <= modulus) (var : Ident)
      (terms : List (Prod Nat Nat)) (sorted : terms.Pairwise fun a b => a.1 < b.1)
  | numberField (gen : Ident) (minPoly : AlgMinPoly) (rootIndex : Nat) (var : Ident)
      (terms : List (Prod Nat (NfCoeff minPoly.deg)))
      (sorted : terms.Pairwise fun a b => a.1 < b.1)
  | integers (var : Ident) (terms : List (Prod Nat Int))
      (sorted : terms.Pairwise fun a b => a.1 < b.1)
  | residueRing (modulus : Nat) (mod_ge2 : 2 <= modulus) (var : Ident)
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
  | .numberField _ _ _ v .. => v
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
  | .numberField g mp ri v ts hs =>
    .numberField g mp.canonicalize ri v (canonNfTerms ts)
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
  | .numberField _ mp _ _ ts _ =>
    mp.Canonical /\ forall t, List.Mem t ts -> t.2.Canonical /\ Ne t.2.terms []
  | .integers _ ts _ => forall t, List.Mem t ts -> Ne t.2 0
  | .residueRing m _ _ ts _ => forall t, List.Mem t ts -> 0 < t.2 /\ t.2 < m

/-! ## Part 1 constructible values (all 44 Part 1 kinds) -/

/-- Part 1 data values covering all 44 Part 1 constructible value kinds
(`0x00..=0x24`, `0x40..=0x43`, `0x4C`, `0x4E`, `0x4F`). Snapshots and exact
matrices are excluded. -/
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
  | precision (bits : Nat) (bits_pos : 1 <= bits) (mode : RoundingMode) (guardBits : Nat)
  | realBall (lo hi : RawFraction) (le : lo.toRat <= hi.toRat)
      (guarantee : Guarantee) (bits workingBits : Nat)
      (bits_pos : 1 <= bits) (wb_ge : bits <= workingBits)
  | complexBall (reLo reHi imLo imHi : RawFraction)
      (re_le : reLo.toRat <= reHi.toRat) (im_le : imLo.toRat <= imHi.toRat)
      (guarantee : Guarantee) (bits workingBits : Nat)
      (bits_pos : 1 <= bits) (wb_ge : bits <= workingBits)
  | roundedReal (val : RawFraction) (mode : RoundingMode) (bits : Nat) (bits_pos : 1 <= bits)
  | assumptionScope (entries : List (Prod Ident (List UInt8)))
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
  | .precision bits hpos mode gb => .precision bits hpos mode gb
  | .realBall lo hi hle g bits wb hpos hwb =>
    .realBall lo.reduce hi.reduce (by rw [lo.toRat_reduce, hi.toRat_reduce]; exact hle)
      g bits wb hpos hwb
  | .complexBall rlo rhi ilo ihi hre him g bits wb hpos hwb =>
    .complexBall rlo.reduce rhi.reduce ilo.reduce ihi.reduce
      (by rw [rlo.toRat_reduce, rhi.toRat_reduce]; exact hre)
      (by rw [ilo.toRat_reduce, ihi.toRat_reduce]; exact him)
      g bits wb hpos hwb
  | .roundedReal val mode bits hpos => .roundedReal val.reduce mode bits hpos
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
  | .precision .. => True
  | .realBall lo hi .. => lo.Reduced /\ hi.Reduced
  | .complexBall rlo rhi ilo ihi .. =>
    rlo.Reduced /\ rhi.Reduced /\ ilo.Reduced /\ ihi.Reduced
  | .roundedReal val .. => val.Reduced
  | .assumptionScope .. => True
  | .structured .. => True

/-- Canonical sameness of Part 1 values (`ENC-R01`): equal canonical forms. -/
def Part1Value.Same (v w : Part1Value) : Prop :=
  v.canonicalize = w.canonicalize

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

/-- Storage cost of a monic minimal polynomial (`AlgMinPoly`): leading term
`x^deg` plus lower rational terms in `"x"`. -/
def algMinPolyCost (p : AlgMinPoly) : Storage :=
  let lead := polyTermCost 1 (Storage.mk 1 5) p.deg
  let lower := p.lower.foldl
    (fun acc t => storageAdd acc (storageAdd (polyTermCost 1 (ratCost t.2) t.1) (Storage.mk 1 4)))
    storageZero
  storageAdd lead lower

/-- Storage cost of a number-field coefficient `NfCoeff`. -/
def nfCoeffCost {deg : Nat} (c : NfCoeff deg) : Storage :=
  polyTermsCost 1 ratCost c.terms

/-- Storage cost of the parent coefficient-ring header in `0x4E`. -/
def ringHeaderCost : ErasedPoly -> Storage
  | .rationals .. => Storage.mk 1 4
  | .primeField p .. => Storage.mk 1 (natBytes p)
  | .numberField g mp ri .. =>
    storageAdd (Storage.mk 1 (4 + g.bytes.length + ri.size)) (algMinPolyCost mp)
  | .integers .. => Storage.mk 1 4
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
  | .numberField _ _ _ v ts _ =>
    storageAdd h (storageAdd (polyTermsCost v.bytes.length nfCoeffCost ts)
      (nameCost v.bytes.length ts))
  | .integers v ts _ =>
    storageAdd h (storageAdd (polyTermsCost v.bytes.length (fun z => Storage.mk 1 (intBytes z)) ts)
      (nameCost v.bytes.length ts))
  | .residueRing _ _ v ts _ =>
    storageAdd h (storageAdd (polyTermsCost v.bytes.length (fun r => Storage.mk 1 (natBytes r)) ts)
      (nameCost v.bytes.length ts))

/-- Storage cost of an assumption-scope entry list: `(1, 8)` container plus
`(1, 8 + nameLen + payloadLen)` per binding. -/
def scopeCost (es : List (Prod Ident (List UInt8))) : Storage :=
  es.foldl
    (fun acc e => storageAdd acc (Storage.mk 1 (8 + e.1.bytes.length + e.2.length)))
    (Storage.mk 1 8)

/-- Exact logical `(nodes, bytes)` cost of every Part 1 value (`ENC-R07`). -/
def Part1Value.cost : Part1Value -> Storage
  | .number f => ratCost f
  | .polynomial p => p.cost
  | .binary64 _ => Storage.mk 1 8
  | .algebraic _ a => storageAdd (algMinPolyCost a.minPoly) (Storage.mk 1 (4 + a.rootIndex.size))
  | .symbol x => Storage.mk 1 (8 + x.bytes.length)
  | .constant _ => Storage.mk 1 4
  | .truth _ => Storage.mk 1 4
  | .evidence _ => Storage.mk 1 4
  | .query _ _ bs => Storage.mk 1 (8 + bs.length)
  | .relation _ bs => Storage.mk 1 (8 + bs.length)
  | .precision bits _ _ gb => Storage.mk 1 (8 + bits.size + gb.size)
  | .realBall lo hi _ _ bits wb _ _ =>
    storageAdd (Storage.mk 1 (8 + bits.size + wb.size)) (storageAdd (ratCost lo) (ratCost hi))
  | .complexBall rlo rhi ilo ihi _ _ _ bits wb _ _ =>
    storageAdd (Storage.mk 1 (8 + bits.size + wb.size))
      (storageAdd (storageAdd (ratCost rlo) (ratCost rhi))
        (storageAdd (ratCost ilo) (ratCost ihi)))
  | .roundedReal val _ bits _ => storageAdd (Storage.mk 1 (8 + bits.size)) (ratCost val)
  | .assumptionScope es _ => scopeCost es
  | .structured _ bs => Storage.mk 1 (8 + bs.length)

/-! ## Receiving limits alignment (`Kalyx.Spec.Value.Limits`) -/

/-- Componentwise order on the seven receiving-check fields of the nine-field
`Kalyx.Spec.Value.Limits` (`maxWork` belongs to `Context`; `maxFrames` is
unused because codecs use explicit stacks). -/
structure LimitsLe (L L' : Limits) : Prop where
  inputBytes : L.maxInputBytes <= L'.maxInputBytes
  outputBytes : L.maxOutputBytes <= L'.maxOutputBytes
  depth : L.maxDepth <= L'.maxDepth
  nodes : L.maxNodes <= L'.maxNodes
  storageBytes : L.maxStorageBytes <= L'.maxStorageBytes
  integerBits : L.maxIntegerBits <= L'.maxIntegerBits
  exponent : L.maxExponent <= L'.maxExponent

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

/-- First exceeded per-field `LimitField` for an `ErasedPoly`, or `none`. -/
def ErasedPoly.checkClassFits (L : Limits) : ErasedPoly -> Option LimitField
  | .rationals v ts _ =>
    if L.maxInputBytes < v.bytes.length then some .inputBytes
    else firstLimitFailure (fun t =>
      if L.maxExponent < t.1 then some .exponent else checkFracFits L t.2) ts
  | .primeField p _ v ts _ =>
    if L.maxIntegerBits < p.size then some .integerBits
    else if L.maxInputBytes < v.bytes.length then some .inputBytes
    else firstLimitFailure (fun t =>
      if L.maxExponent < t.1 then some .exponent
      else if L.maxIntegerBits < t.2.size then some .integerBits
      else none) ts
  | .numberField g mp ri v ts _ =>
    if L.maxInputBytes < g.bytes.length then some .inputBytes
    else match checkAlgMinPolyFits L mp with
    | some f => some f
    | none =>
      if L.maxExponent < ri then some .exponent
      else if L.maxInputBytes < v.bytes.length then some .inputBytes
      else firstLimitFailure (fun t =>
        if L.maxExponent < t.1 then some .exponent
        else firstLimitFailure (fun u =>
          if L.maxExponent < u.1 then some .exponent else checkFracFits L u.2) t.2.terms) ts
  | .integers v ts _ =>
    if L.maxInputBytes < v.bytes.length then some .inputBytes
    else firstLimitFailure (fun t =>
      if L.maxExponent < t.1 then some .exponent
      else if L.maxIntegerBits < t.2.natAbs.size then some .integerBits
      else none) ts
  | .residueRing m _ v ts _ =>
    if L.maxIntegerBits < m.size then some .integerBits
    else if L.maxInputBytes < v.bytes.length then some .inputBytes
    else firstLimitFailure (fun t =>
      if L.maxExponent < t.1 then some .exponent
      else if L.maxIntegerBits < t.2.size then some .integerBits
      else none) ts

/-- Whether an `ErasedPoly` passes all per-field receiving checks (`maxInputBytes`
on identifiers, `maxIntegerBits` on integers/moduli/rationals, `maxExponent` on
degrees and root indices). -/
def ErasedPoly.classFits (L : Limits) (p : ErasedPoly) : Bool :=
  (p.checkClassFits L).isNone

/-- First exceeded per-field `LimitField` for a Part 1 value (`inputBytes`,
`exponent`, or `integerBits`), or `none` when all per-field checks pass. -/
def Part1Value.checkClassFits (L : Limits) : Part1Value -> Option LimitField
  | .number f => checkFracFits L f
  | .polynomial p => p.checkClassFits L
  | .binary64 _ => none
  | .algebraic _ a =>
    match checkAlgMinPolyFits L a.minPoly with
    | some f => some f
    | none => if L.maxExponent < a.rootIndex then some .exponent else none
  | .symbol x => if L.maxInputBytes < x.bytes.length then some .inputBytes else none
  | .constant _ => none
  | .truth _ => none
  | .evidence _ => none
  | .query _ _ bs => if L.maxInputBytes < bs.length then some .inputBytes else none
  | .relation _ bs => if L.maxInputBytes < bs.length then some .inputBytes else none
  | .precision bits _ _ gb =>
    if L.maxExponent < bits || L.maxExponent < gb then some .exponent else none
  | .realBall lo hi _ _ bits wb _ _ =>
    match checkFracFits L lo with
    | some f => some f
    | none => match checkFracFits L hi with
      | some f => some f
      | none => if L.maxExponent < bits || L.maxExponent < wb then some .exponent else none
  | .complexBall rlo rhi ilo ihi _ _ _ bits wb _ _ =>
    match checkFracFits L rlo with
    | some f => some f
    | none => match checkFracFits L rhi with
      | some f => some f
      | none => match checkFracFits L ilo with
        | some f => some f
        | none => match checkFracFits L ihi with
          | some f => some f
          | none => if L.maxExponent < bits || L.maxExponent < wb then some .exponent else none
  | .roundedReal val _ bits _ =>
    match checkFracFits L val with
    | some f => some f
    | none => if L.maxExponent < bits then some .exponent else none
  | .assumptionScope es _ =>
    firstLimitFailure (fun e =>
      if L.maxInputBytes < e.1.bytes.length || L.maxInputBytes < e.2.length then some .inputBytes
      else none) es
  | .structured _ bs => if L.maxInputBytes < bs.length then some .inputBytes else none

/-- Whether a Part 1 value passes all per-field receiving checks of `L`
(independent of total storage budget and total wire length). -/
def Part1Value.classFits (L : Limits) (v : Part1Value) : Bool :=
  (v.checkClassFits L).isNone

/-- Whether a Part 1 value fits the body receiving limits of `L` (per-field
checks plus retained `(nodes, bytes)` cost within `maxNodes` and
`maxStorageBytes`). -/
def Part1Value.FitsBody (L : Limits) (v : Part1Value) : Prop :=
  v.classFits L = true /\ v.cost.nodes <= L.maxNodes /\ v.cost.bytes <= L.maxStorageBytes

end Kalyx.Spec.Encoding

end
