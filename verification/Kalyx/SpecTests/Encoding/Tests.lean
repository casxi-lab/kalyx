module

public meta import Kalyx.Spec.Encoding.Context

/-!
# Executable specification tests for stable value encoding Part 1

Concrete `#guard` tests exercising:
* the exact 3-part partition (`44 + 6 + 3 = 53` active + `4` reserved = `57`
  disjoint slots) and top-level tag classification;
* all five shared result enum 16-code fixed tables (`MathState`, `Truth`,
  `Evidence`, `Completeness`, `Guarantee`) and unassigned code rejection;
* base-255 varints, signed integers, fractions, UTF-8 identifiers, and 8-byte
  big-endian `u64` carriers;
* finite `binary64` (`0x4C`: `+0.0 != -0.0`, NaN/`+inf`/`-inf` rejected);
* the storage cost of the kinds whose formula stands here, with the exact
  budgets around it;
* every field of the numerical kinds, of number fields and of assumption scopes,
  and the code tables of rounding modes, relations and methods;
* algebraic numbers: indices, isolating data, and the constants with a closed
  form;
* the acceptance domain and the limits: reserved names, primes, irreducible
  polynomials, payloads, representable endpoints, depth, fixed widths, and the
  limits of validating a value again;
* all 44 Part 1 constructible tags round-tripping cleanly;
* reserved slots `0xC0..=0xC3` -> `unsupported`, bad versions/tags/trailing
  bytes -> `invalid`, stored-value `VerifiableResult` -> `unverified`, limit
  edges, and context-accounted `encodeIn` / `decodeIn`.

The tests run under two parameters: `permissive`, which accepts everything, and
`strict`, which knows six irreducible polynomials with their roots, judges
payloads by simple rules, and has limits for validating a value again.
-/

namespace Kalyx.SpecTests.Encoding

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Value (BaseScalarRing Limits MathState Truth ValueKind storageAdd)
open Kalyx.Spec.Encoding

/-! ## Test fixtures -/

meta def lim : Limits := limitsGenerous 64
meta def half : RawFraction := RawFraction.mk 1 2 (by decide)
meta def twoFourths : RawFraction := RawFraction.mk 2 4 (by decide)
meta def zeroF : RawFraction := RawFraction.mk 0 1 (by decide)
meta def oneF : RawFraction := RawFraction.mk 1 1 (by decide)
meta def twoF : RawFraction := RawFraction.mk 2 1 (by decide)
meta def threeF : RawFraction := RawFraction.mk 3 1 (by decide)
meta def negOneF : RawFraction := RawFraction.mk (-1) 1 (by decide)
meta def negTwoF : RawFraction := RawFraction.mk (-2) 1 (by decide)
meta def negHalf : RawFraction := RawFraction.mk (-1) 2 (by decide)
meta def third : RawFraction := RawFraction.mk 1 3 (by decide)
meta def eighth : RawFraction := RawFraction.mk 1 8 (by decide)
meta def idX : Ident := Ident.mk "x" (by decide)
meta def idAbc : Ident := Ident.mk "abc" (by decide)
meta def idPi : Ident := Ident.mk "pi" (by decide)
meta def idI : Ident := Ident.mk "i" (by decide)
meta def idUndefined : Ident := Ident.mk "undefined" (by decide)

/-- `x^deg + c`. -/
meta def binomial (deg : Nat) (h : 1 <= deg) (c : RawFraction) : AlgMinPoly :=
  AlgMinPoly.mk deg h [(0, c)] (List.pairwise_singleton _ _)
    (fun _ ht => by cases ht with | head => exact h | tail _ h' => cases h')

/-- `x - 1/2`. -/
meta def mpHalf : AlgMinPoly := binomial 1 (by decide) negHalf
/-- `x^2 - 2`. -/
meta def mpSqrt2 : AlgMinPoly := binomial 2 (by decide) negTwoF
/-- `x^2 - 1`, which is reducible. -/
meta def mpReducible : AlgMinPoly := binomial 2 (by decide) negOneF
/-- `x^2 + 1`. -/
meta def mpImag : AlgMinPoly := binomial 2 (by decide) oneF
/-- `x^3 - 2`. -/
meta def mpCbrt2 : AlgMinPoly := binomial 3 (by decide) negTwoF
/-- `x^4 + 1`. -/
meta def mpQuartic : AlgMinPoly := binomial 4 (by decide) oneF
/-- `x^3 - x - 1`. -/
meta def mpCubic : AlgMinPoly :=
  AlgMinPoly.mk 3 (by decide) [(0, negOneF), (1, negOneF)] (by decide)
    (fun _ ht => by
      cases ht with
      | head => decide
      | tail _ h => cases h with | head => decide | tail _ h' => cases h')

meta def posZero : FiniteBinary64 := FiniteBinary64.mk 0x0000000000000000 (by decide)
meta def negZero : FiniteBinary64 := FiniteBinary64.mk 0x8000000000000000 (by decide)
meta def onePointFive : FiniteBinary64 := FiniteBinary64.mk 0x3ff8000000000000 (by decide)
meta def minSubnormal : FiniteBinary64 := FiniteBinary64.mk 0x0000000000000001 (by decide)
meta def zeroAbc : Part1Value := .polynomial (.rationals idAbc [] List.Pairwise.nil)
meta def threeAbc : Part1Value :=
  .polynomial (.rationals idAbc [(0, threeF)] (List.pairwise_singleton _ _))
/-- The zero polynomial in `x` over the prime field of `p`. -/
meta def zeroPrime (p : Nat) (h : 2 <= p) : Part1Value :=
  .polynomial (.primeField p h idX [] List.Pairwise.nil)
/-- The zero polynomial in `x` over the residues modulo `m`. -/
meta def zeroResidue (m : Nat) (h : 1 <= m) : Part1Value :=
  .polynomial (.residueRing m h idX [] List.Pairwise.nil)
/-- The zero polynomial in `x` over a number field. -/
meta def zeroField (mp : AlgMinPoly) (embedding : Option Nat) : Part1Value :=
  .polynomial (.numberField mp embedding idX [] List.Pairwise.nil)
/-- An algebraic number without isolating data. -/
meta def alg (fl : AlgFlavor) (mp : AlgMinPoly) (index : Nat) : Part1Value :=
  .algebraic fl (AlgNumber.mk mp index none)
meta def maskOf (m : Nat) : List PropertyMask :=
  match PropertyMask.ofByte m with
  | .ok p => [p]
  | .error _ => []
meta def scopeOf (x : Ident) (m : PropertyMask) : Part1Value :=
  .assumptionScope [(x, m)] (List.pairwise_singleton _ _)

/-! ## The two test parameters -/

meta def permissive : Reval := .permissive

/-- The positions of the real roots among all roots in ascending `(Re, Im)` order,
for the irreducible polynomials that `strict` knows. -/
meta def realRoots (mp : AlgMinPoly) : Option (List Nat) :=
  [(mpHalf, [0]), (mpSqrt2, [0, 1]), (mpImag, []), (mpCbrt2, [2]), (mpCubic, [2]),
    (mpQuartic, [])].lookup mp

meta def strictRoot (fl : AlgFlavor) (mp : AlgMinPoly) (i : Nat) : Bool :=
  (realRoots mp).any fun reals =>
    match fl with
    | .realAlgebraic | .algebraicConstant => decide (i < reals.length)
    | .complexAlgebraic => decide (i < mp.deg)
    | .complexAlgebraicConstant => decide (i < mp.deg) && !reals.contains i

/-- Real roots are isolated by `[1, 2]` and other roots by a square with these
sides; a real value of `complex-algebraic` counts its real index. -/
meta def strictIsolation (fl : AlgFlavor) (mp : AlgMinPoly) (i : Nat) : Isolation :=
  let side := storageAdd (ratCost oneF) (ratCost twoF)
  let reals := (realRoots mp).getD []
  match fl with
  | .complexAlgebraic =>
    if reals.contains i then Isolation.mk (reals.idxOf i) side
    else Isolation.mk i (storageAdd side side)
  | _ => Isolation.mk i side

/-- The bits that validating an item again needs: twice the size of a prime, and 6
bits for the factor bound of `x^4 + 1`. -/
meta def recheckBits : RevalItem -> Nat
  | .prime p => 2 * p.size
  | .field mp | .root _ mp _ => if mp = mpQuartic then 6 else 0
  | .payload _ _ => 0

/-- The frames that validating an item again opens at one time: factoring a
polynomial of degree 2 or more opens one. -/
meta def recheckFrames : RevalItem -> Nat
  | .field mp | .root _ mp _ => if mp.deg <= 1 then 0 else 1
  | .prime _ | .payload _ _ => 0

/-- A parameter with real answers for the values of the tests. A payload must
differ from `[0xFF]`; the payload of a relation has a residual when it holds the
byte `0xEE`, and is complete exactly when it has none. A payload of `n` bytes
costs `(n + 2, n + 8)` and has depth `n`, and its first byte is an integer
under `maxIntegerBits`. -/
meta def strict : Reval where
  accept k bs :=
    match k with
    | .relation c => (c == .complete) == !bs.contains 0xEE
    | _ => bs != [0xFF]
  cost _ bs := Storage.mk (bs.length + 2) (bs.length + 8)
  depth _ bs := bs.length
  over L _ bs := exceeds .integerBits L.maxIntegerBits (bs.headD 0).toNat.size
  recheck L x :=
    if L.maxFrames < recheckFrames x then some .frames
    else exceeds .integerBits L.maxIntegerBits (recheckBits x)
  root := strictRoot
  irreducible mp := (realRoots mp).isSome
  isolate := strictIsolation
  cost_pos _ _ := And.intro (by simp) (by simp)
  over_mono _ _ _ _ h h0 := by
    have hb := h.integerBits
    simp only [exceeds, ite_eq_right_iff, reduceCtorEq, imp_false] at *
    omega
  over_work _ _ _ _ := rfl
  recheck_mono _ _ _ h h0 := by
    have hf := h.frames
    have hb := h.integerBits
    simp only [exceeds] at *
    split at h0
    · cases h0
    · split at h0
      · cases h0
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  recheck_work _ _ _ := rfl

/-- `v` decodes back to itself under `strict` and `L`. -/
meta def roundTrips (L : Limits) (v : Part1Value) : Bool :=
  decode strict L (encode v) == .ok v
/-- `v` lies within the limits, but the library cannot hold it. -/
meta def notHeld (v : Part1Value) : Bool :=
  decode strict lim (encode v) == .error .invalid
/-- Like `notHeld`, for a value that only the answers of `strict` exclude. -/
meta def notHeldByStrict (v : Part1Value) : Bool :=
  notHeld v && decode permissive lim (encode v) == .ok v
/-- Decoding the encoding of `v` under `strict` and `L` exceeds `f`. -/
meta def exceedsLimit (L : Limits) (v : Part1Value) (f : LimitField) : Bool :=
  decode strict L (encode v) == .error (.resourceLimit f)
/-- A list of values has pairwise different encodings. -/
meta def distinct (vs : List Part1Value) : Bool :=
  decide (vs.map encode).Nodup

/-! ## Disjoint tag space and 3-part partition (44 + 6 + 3 = 53, + 4 = 57) -/

#guard (kindsInPart .part1).length == 44
#guard (kindsInPart .part2).length == 6
#guard (kindsInPart .part3).length == 3
#guard ValueKind.all.length + ReservedSlot.all.length == 57
#guard classifyTopTag 0x00 == .data .term
#guard classifyTopTag 0x17 == .data .number
#guard classifyTopTag 0x4C == .data .binary64
#guard classifyTopTag 0x4E == .data .polynomial
#guard classifyTopTag 0x4F == .data .assumptionScope
#guard classifyTopTag 0xC0 == .reserved .quantity
#guard classifyTopTag 0xC1 == .reserved .date
#guard classifyTopTag 0xC2 == .reserved .distribution
#guard classifyTopTag 0xC3 == .reserved .geometry
#guard classifyTopTag 0xC4 == .unassigned
#guard classifyTopTag 0xD0 == .stored .data
#guard classifyTopTag 0xD1 == .stored .verifiable
#guard classifyTopTag 0xD2 == .stored .expensive
#guard classifyTopTag 0xD3 == .unassigned
#guard classifyTopTag 0xE0 == .snapshot
#guard classifyTopTag 0xE1 == .unassigned
#guard classifyTopTag 0xFF == .escape

/-! ## Five shared result enum 16-code fixed tables -/

#guard allMathStates.all fun s => decodeMathStateByte (encodeMathState s) == .ok s
#guard allTruths.all fun t => decodeTruthByte (encodeTruth t) == .ok t
#guard allEvidences.all fun e => decodeEvidenceByte (encodeEvidence e) == .ok e
#guard allCompletenesses.all fun c => decodeCompletenessByte (encodeCompleteness c) == .ok c
#guard allGuarantees.all fun g => decodeGuaranteeByte (encodeGuarantee g) == .ok g
#guard decodeMathStateByte 0x05 == .error .invalid
#guard decodeMathStateByte 0x10 == .error .invalid
#guard decodeTruthByte 0x0F == .error .invalid
#guard decodeTruthByte 0x13 == .error .invalid
#guard decodeEvidenceByte 0x24 == .error .invalid
#guard decodeCompletenessByte 0x33 == .error .invalid
#guard decodeGuaranteeByte 0x44 == .error .invalid

/-! ## Carrier primitives: base-255 varints, integers, fractions, identifiers -/

#guard encodeNat 0 == [0xFF]
#guard encodeNat 254 == [0xFE, 0xFF]
#guard encodeNat 255 == [0x00, 0x01, 0xFF]
#guard readField .invalid 1000 (encodeNat 255 ++ [0x42]) == .ok (255, [0x42])
#guard readCapped .invalid 4 [0x00, 0xFF] == .error .invalid
#guard readDigits .invalid 4 [] == .error .invalid
#guard readDigits (.resourceLimit .nodes) 0 [0x01, 0xFF] == .error (.resourceLimit .nodes)
#guard decodeInt 8 false (encodeInt 0) == .ok (0, [])
#guard decodeInt 8 false (encodeInt (-42)) == .ok (-42, [])
#guard decodeInt 8 false [0x01, 0xFF] == .error .invalid
#guard decodeInt 8 false [0x02, 0x01, 0xFF] == .error .invalid
#guard decodeFraction 8 false (encodeFraction half) == .ok (half, [])
#guard decodeFraction 8 false (encodeFraction twoFourths) == .error .invalid
#guard decodeIdent .inputBytes 16 (encodeIdent idAbc) == .ok (idAbc, [])
#guard decodeIdent .inputBytes 16 [0xFF] == .error .invalid
#guard decodeIdent .inputBytes 16 [0x01, 0xFF, 0x31] == .error .invalid

/-! ## Finite `binary64` (`0x4C`) -/

#guard encode (.binary64 posZero) == [0x01, 0x4C, 0, 0, 0, 0, 0, 0, 0, 0]
#guard encode (.binary64 negZero) == [0x01, 0x4C, 0x80, 0, 0, 0, 0, 0, 0, 0]
#guard encode (.binary64 posZero) != encode (.binary64 negZero)
#guard decode strict lim (encode (.binary64 posZero)) == .ok (.binary64 posZero)
#guard decode strict lim (encode (.binary64 negZero)) == .ok (.binary64 negZero)
#guard decode strict lim (encode (.binary64 onePointFive)) == .ok (.binary64 onePointFive)
#guard decode strict lim (encode (.binary64 minSubnormal)) == .ok (.binary64 minSubnormal)
#guard decode strict lim [0x01, 0x4C, 0x7F, 0xF0, 0, 0, 0, 0, 0, 0] == .error .invalid
#guard decode strict lim [0x01, 0x4C, 0xFF, 0xF0, 0, 0, 0, 0, 0, 0] == .error .invalid
#guard decode strict lim [0x01, 0x4C, 0x7F, 0xF8, 0, 0, 0, 0, 0, 0] == .error .invalid
#guard decode strict lim [0x01, 0x4C, 0x7F, 0xF8, 0, 0] == .error .invalid

/-! ## Storage costs with the budgets around them -/

-- The zero polynomial and a constant charge the name `abc` once and no header.
#guard zeroAbc.cost strict == Storage.mk 1 7
#guard decode strict { lim with maxStorageBytes := 7 } (encode zeroAbc) == .ok zeroAbc
#guard exceedsLimit { lim with maxStorageBytes := 6 } zeroAbc .storageBytes
#guard threeAbc.cost strict == Storage.mk 1 9
#guard decode strict lim (encode threeAbc) == .ok threeAbc

-- The zero polynomial over the integers, a prime field and a residue ring.
#guard (Part1Value.polynomial (.integers idX [] List.Pairwise.nil)).cost strict == Storage.mk 1 5
#guard (zeroPrime 7 (by decide)).cost strict == Storage.mk 2 12
#guard (zeroResidue 6 (by decide)).cost strict == Storage.mk 2 12

-- The zero polynomial over a number field without and with an embedding.
#guard (zeroField mpSqrt2 none).cost strict == Storage.mk 8 35
#guard (zeroField mpSqrt2 (some 1)).cost strict == Storage.mk 9 40

-- A constant coefficient over a number field charges the generator name too.
#guard
  let one := NfCoeff.mk (deg := mpSqrt2.deg) [(0, oneF)] (List.pairwise_singleton _ _)
    (fun _ ht => by cases ht with | head => decide | tail _ h => cases h)
  let v := Part1Value.polynomial
    (.numberField mpSqrt2 none idX [(0, one)] (List.pairwise_singleton _ _))
  v.cost strict == Storage.mk 8 37 && roundTrips lim v

-- Truth values, symbols, named constants and evidence.
#guard allTruths.all fun t => (Part1Value.truth t).cost strict == Storage.mk 1 1
#guard (Part1Value.symbol idAbc).cost strict == Storage.mk 1 3
#guard (Part1Value.constant .pi).cost strict == Storage.mk 1 2
#guard (Part1Value.constant .imagI).cost strict == Storage.mk 1 1
#guard allEvidences.all fun e => (Part1Value.evidence e).cost strict == Storage.mk 1 1

-- The cost of an opaque payload is that of the parameter, not of its length.
#guard
  let v := Part1Value.structured .term [0x07]
  v.cost strict == Storage.mk 3 9 && v.cost permissive == Storage.mk 1 9 &&
    decode strict { lim with maxNodes := 3 } (encode v) == .ok v &&
    exceedsLimit { lim with maxNodes := 2 } v .nodes

/-! ## Fields and code tables of the numerical kinds -/

-- Rounding modes, with `awayFromZero` behind the four older codes.
#guard
  let modes : List RoundingMode :=
    [.toNearestEven, .towardPositive, .towardNegative, .towardZero, .awayFromZero]
  modes.map RoundingMode.byte == [0x00, 0x01, 0x02, 0x03, 0x04] &&
    modes.all fun m => RoundingMode.ofByte m.byte == .ok m &&
      roundTrips lim (.precision 40 (by decide) m zeroF half 8 16 100)
#guard RoundingMode.ofByte 0x05 == .error .invalid

-- `precision` writes its seven fields, and every one of them changes the bytes.
meta def precisionSample : Part1Value :=
  .precision 40 (by decide) .toNearestEven zeroF half 8 16 100

#guard encode precisionSample ==
  [0x01, 0x40, 40, 0xFF, 0x00, 0x00, 0xFF, 1, 0xFF, 0x00, 1, 0xFF, 2, 0xFF, 8, 0xFF, 16, 0xFF,
    100, 0xFF]
#guard precisionSample.cost strict == Storage.mk 3 11 && roundTrips lim precisionSample
meta def precisionVariants : List Part1Value := [ precisionSample,
  .precision 41 (by decide) .toNearestEven zeroF half 8 16 100,
  .precision 40 (by decide) .awayFromZero zeroF half 8 16 100,
  .precision 40 (by decide) .toNearestEven oneF half 8 16 100,
  .precision 40 (by decide) .toNearestEven zeroF oneF 8 16 100,
  .precision 40 (by decide) .toNearestEven zeroF half 9 16 100,
  .precision 40 (by decide) .toNearestEven zeroF half 8 17 100,
  .precision 40 (by decide) .toNearestEven zeroF half 8 16 101 ]
#guard distinct precisionVariants && precisionVariants.all (roundTrips lim)

-- `rounded-real` writes the relation to the exact value.
#guard
  let vs := [Ordering.lt, .eq, .gt].map fun r =>
    Part1Value.roundedReal half .toNearestEven 53 (by decide) r
  distinct vs && vs.all fun v => roundTrips lim v && v.cost strict == Storage.mk 2 7
#guard decodeRelationByte 0x03 == .error .invalid

-- The 19 methods of both balls.
meta def realBallBy (m : NumericMethod) : Part1Value :=
  .realBall zeroF oneF (by decide) .certified 53 64 64 (by decide) (by decide) m
meta def complexBallBy (m : NumericMethod) : Part1Value :=
  .complexBall zeroF oneF negTwoF zeroF (by decide) (by decide) .estimated 53 64 64 60
    (by decide) (by decide) m

#guard NumericMethod.all.map NumericMethod.byte == List.range 19
#guard NumericMethod.all.all fun m =>
  roundTrips lim (realBallBy m) && roundTrips lim (complexBallBy m)
#guard NumericMethod.ofByte 0x13 == .error .invalid
#guard decode strict lim ((encode (realBallBy .ball)).dropLast ++ [0x13]) == .error .invalid
#guard decode strict lim ((encode (complexBallBy .ball)).dropLast ++ [0x13]) == .error .invalid

/-! ## Number fields and residue rings -/

-- The optional embedding is written by a flag; no other flag exists.
#guard
  let vs := [none, some 0, some 1].map (zeroField mpSqrt2)
  distinct vs && vs.all (roundTrips lim)
#guard
  let bytes (flag : List Byte) := version :: 0x4E :: baseRingByte .numberField ::
    encodeAlgMinPoly mpSqrt2 ++ flag ++ encodeIdent idX ++ encodeNat 0
  bytes [0x00] == encode (zeroField mpSqrt2 none) &&
    bytes [0x01, 1, 0xFF] == encode (zeroField mpSqrt2 (some 1)) &&
    decode strict lim (bytes [0x02, 1, 0xFF]) == .error .invalid

-- Modulus 1 has the zero polynomial only, and modulus 0 none.
#guard
  let v := zeroResidue 1 (by decide)
  let bytes (modulus : Nat) (terms : List Byte) :=
    version :: 0x4E :: baseRingByte .residueRing :: encodeNat modulus ++ encodeIdent idX ++ terms
  roundTrips lim v && v.cost strict == Storage.mk 2 10 && bytes 1 [0xFF] == encode v &&
    decode strict lim (bytes 0 [0xFF]) == .error .invalid &&
    decode strict lim (bytes 1 [1, 0xFF, 0xFF, 1, 0xFF]) == .error .invalid

-- All five rings, with a zero term dropped by canonicalization.
#guard
  let pRat := Part1Value.polynomial (.rationals idX [(0, half), (1, zeroF)] (by decide))
  let pRatCanon := Part1Value.polynomial (.rationals idX [(0, half)] (List.pairwise_singleton _ _))
  let pPrime := Part1Value.polynomial
    (.primeField 7 (by decide) idX [(0, 3), (2, 5)] (by decide))
  let pInt := Part1Value.polynomial
    (.integers idX [(0, -4), (1, 2)] (by decide))
  let pRes := Part1Value.polynomial
    (.residueRing 6 (by decide) idX [(1, 5)] (List.pairwise_singleton _ _))
  let nfC : NfCoeff mpSqrt2.deg :=
    NfCoeff.mk [(0, oneF), (1, half)] (by decide)
      (fun _ ht => by
        cases ht with
        | head => decide
        | tail _ h => cases h with | head => decide | tail _ h' => cases h')
  let pNf := Part1Value.polynomial
    (.numberField mpSqrt2 (some 1) idX [(0, nfC)] (List.pairwise_singleton _ _))
  encode pRat == encode pRatCanon && decode strict lim (encode pRat) == .ok pRatCanon &&
    [pPrime, pInt, pRes, pNf].all (roundTrips lim)

/-! ## Algebraic numbers -/

-- A `complex-algebraic` index counts all roots, so the real root of `x^3 - 2`
-- (index 2) and a non-real one (index 0) differ.
#guard
  let vs := [alg .complexAlgebraic mpCbrt2 2, alg .complexAlgebraic mpCbrt2 0]
  distinct vs && vs.all (roundTrips lim)

-- Isolating data is not encoded; the decoded value is charged its own.
#guard
  let with_ (b : IsolatingBox) :=
    Part1Value.algebraic .realAlgebraic (AlgNumber.mk mpSqrt2 1 (some b))
  let v1 := with_ (IsolatingBox.mk zeroF threeF zeroF zeroF)
  let v2 := with_ (IsolatingBox.mk half threeF zeroF zeroF)
  let vc := alg .realAlgebraic mpSqrt2 1
  encode v1 == encode v2 && digest List.length v1 == digest List.length v2 &&
    decode strict { lim with maxStorageBytes := 45 } (encode v1) == .ok vc &&
    decode strict { lim with maxStorageBytes := 45 } (encode v2) == .ok vc &&
    exceedsLimit { lim with maxStorageBytes := 44 } v1 .storageBytes

-- A rational value, a real value with its interval, and a real value of
-- `complex-algebraic`, which counts its real index 0 and not the wire index 2.
#guard (alg .realAlgebraic mpHalf 0).cost strict == Storage.mk 2 10
#guard (alg .complexAlgebraic mpHalf 0).cost strict == Storage.mk 2 10
#guard (alg .realAlgebraic mpSqrt2 1).cost strict == Storage.mk 10 45
#guard (alg .complexAlgebraic mpCbrt2 2).cost strict == Storage.mk 10 44

-- The algebraic constants are one node with dense coefficients.
#guard
  let v := alg .algebraicConstant mpCubic 0
  v.cost strict == Storage.mk 1 43 && roundTrips { lim with maxNodes := 1 } v
#guard
  let v := alg .complexAlgebraicConstant mpCbrt2 0
  v.cost strict == Storage.mk 1 44 && roundTrips { lim with maxNodes := 1 } v

-- A real root is no `complex-algebraic-constant`, and a root with a closed form
-- is neither constant.
#guard notHeldByStrict (alg .complexAlgebraicConstant mpCbrt2 2)
#guard notHeld (alg .complexAlgebraicConstant mpQuartic 3)
#guard roundTrips lim (alg .complexAlgebraicConstant mpQuartic 0)
#guard notHeld (alg .complexAlgebraicConstant mpImag 0)
#guard notHeld (alg .algebraicConstant mpCbrt2 0)
#guard roundTrips lim (alg .realAlgebraic mpCbrt2 0)

/-! ## Acceptance domain -/

-- A payload that the parameter refuses, as a value and as a stored value.
#guard notHeldByStrict (.structured .term [0xFF])
#guard StoredKind.all.all fun k =>
  let s := Stored.mk k (.structured .term [0xFF])
  decodeStored strict lim (fun _ => false) (encodeStored s) == .error .invalid &&
    decodeStored permissive lim (fun _ => true) (encodeStored s) == .ok s

-- A reducible polynomial, and an index past the real roots.
#guard notHeldByStrict (alg .realAlgebraic mpReducible 0)
#guard notHeldByStrict (alg .realAlgebraic mpSqrt2 2)

-- A composite modulus of a prime field.
#guard notHeld (zeroPrime 15 (by decide))
#guard roundTrips lim (zeroPrime 13 (by decide))

-- An embedding past the degree, and a reducible polynomial of a number field.
#guard notHeld (zeroField mpSqrt2 (some 2))
#guard notHeldByStrict (zeroField mpReducible none)

-- Reserved names of a symbol, a polynomial variable and a scope key.
#guard [idPi, idI, idUndefined].all fun x => notHeld (.symbol x)
#guard notHeld (.polynomial (.rationals idI [] List.Pairwise.nil))
#guard (maskOf 1).all fun m => notHeld (scopeOf idPi m)

-- The 26 masks of a scope entry, which are the non-empty intersections of the
-- property masks and of their complements without 63.
#guard
  let properties := [63, 31, 7, 10, 20, 11, 21, 1, 62]
  let closure : List Nat := (properties ++ properties.map fun m => 63 - m).foldl
    (fun (acc : List Nat) m => (acc ++ acc.map fun k => k &&& m).eraseDups) [63]
  propertyMasks.length == 26 &&
    (List.range 256).all fun m =>
      propertyMasks.contains m == (closure.contains m && m != 0 && m != 63)
#guard (maskOf 1).length == 1 && (maskOf 1).all fun m =>
  (scopeOf idAbc m).cost strict == Storage.mk 2 12
#guard propertyMasks.all fun m =>
  (maskOf m).length == 1 && (maskOf m).all fun p => roundTrips lim (scopeOf idAbc p)
#guard [0, 63, 9, 61].all fun m =>
  decode strict lim ([version, 0x4F, 1, 0xFF] ++ encodeIdent idAbc ++ [m]) == .error .invalid

-- Evidence and truth value of a query agree.
#guard roundTrips lim (.query .true .proved [])
#guard roundTrips lim (.query .unknown .numericEvidence [])
#guard notHeld (.query .true .refuted [])

-- A relation is complete exactly when it has no residual.
#guard notHeldByStrict (.relation .complete [0x01, 0xEE])
#guard roundTrips lim (.relation .partialWithResidual [0x01, 0xEE])

-- The endpoints of a ball fit the precision of the ball, not the working bits.
#guard roundTrips { lim with maxIntegerBits := 85 }
  (.realBall zeroF oneF (by decide) .certified 53 85 53 (by decide) (by decide) .interval)
#guard notHeld (.realBall third oneF (by decide) .certified 53 64 64 (by decide) (by decide) .ball)
#guard notHeld (.realBall zeroF threeF (by decide) .certified 53 64 1 (by decide) (by decide) .ball)
#guard notHeld (.realBall zeroF zeroF (by decide) .certified 53 64 0 (by decide) (by decide) .ball)

-- A rounded value is representable, and stands to its exact value as the mode allows.
meta def rounded (f : RawFraction) (mode : RoundingMode) (r : Ordering) : Part1Value :=
  .roundedReal f mode 53 (by decide) r

#guard notHeld (rounded third .toNearestEven .lt)
#guard notHeld (rounded half .towardNegative .gt)
#guard roundTrips lim (rounded half .towardNegative .eq)
#guard notHeld (rounded zeroF .towardNegative .lt)
#guard roundTrips lim (rounded zeroF .towardNegative .eq)
#guard notHeld (rounded negHalf .towardZero .lt)
#guard notHeld (rounded half .awayFromZero .lt)
#guard notHeld (rounded half .towardPositive .lt)

-- The guards of `precision` are ordered, and one tolerance is positive.
#guard notHeld (.precision 40 (by decide) .toNearestEven zeroF half 17 16 100)
#guard notHeld (.precision 40 (by decide) .toNearestEven zeroF zeroF 8 16 100)
#guard notHeld (.precision 40 (by decide) .toNearestEven negHalf half 8 16 100)

/-! ## Limits, fixed widths, and the limits of validating a value again -/

-- `precision` is bounded by `maxIntegerBits` and not by `maxExponent`, with its
-- largest guard and its tolerances.
#guard
  let v := Part1Value.precision 53 (by decide) .toNearestEven zeroF half 0 0 1
  roundTrips { lim with maxExponent := 10 } v &&
    exceedsLimit { lim with maxIntegerBits := 52 } v .integerBits &&
    encodeChecked strict (v.cost strict) { lim with maxIntegerBits := 52 } v ==
      .error (.resourceLimit .integerBits)
#guard
  let v := Part1Value.precision 3 (by decide) .toNearestEven eighth eighth 0 0 1
  exceedsLimit { lim with maxIntegerBits := 3 } v .integerBits &&
    roundTrips { lim with maxIntegerBits := 4 } v

-- So are the working bits of a ball.
#guard exceedsLimit { lim with maxIntegerBits := 63 } (realBallBy .ball) .integerBits

-- Fixed widths hold under every limit: a prime of 33 bits, bits and largest guard
-- of 2^32 together, bits of 2^32, a degree of 2^63, and 2^64 iterations.
#guard exceedsLimit (limitsGenerous (2 ^ 70)) (zeroPrime 4294967311 (by decide)) .integerBits
#guard exceedsLimit (limitsGenerous (2 ^ 70))
  (.precision (2 ^ 32 - 16) (by decide) .toNearestEven zeroF half 8 16 100) .integerBits
#guard exceedsLimit (limitsGenerous (2 ^ 40))
  (.precision (2 ^ 32) (by decide) .toNearestEven zeroF half 0 0 100) .integerBits
#guard exceedsLimit (limitsGenerous (2 ^ 64))
  (.polynomial (.rationals idX [(2 ^ 63, oneF)] (List.pairwise_singleton _ _))) .exponent
#guard exceedsLimit (limitsGenerous (2 ^ 70))
  (.precision 40 (by decide) .toNearestEven zeroF half 8 16 (2 ^ 64)) .integerBits
#guard exceedsLimit (limitsGenerous (2 ^ 70))
  (.precision 40 (by decide) .toNearestEven zeroF half (2 ^ 32) 16 100) .integerBits

-- Depth counts the payload and the leaf terms.
#guard
  let v := Part1Value.structured .term [0x07, 0x07]
  exceedsLimit { lim with maxDepth := 1 } v .depth && roundTrips { lim with maxDepth := 2 } v
#guard exceedsLimit { lim with maxDepth := 0 } (.number half) .depth
#guard roundTrips { lim with maxDepth := 1 } (.number half)

-- The limits inside a payload stop encoding and decoding alike.
#guard
  let v := Part1Value.structured .term [0x40]
  encodeChecked strict (v.cost strict) { lim with maxIntegerBits := 6 } v ==
      .error (.resourceLimit .integerBits) &&
    exceedsLimit { lim with maxIntegerBits := 6 } v .integerBits &&
    roundTrips { lim with maxIntegerBits := 7 } v

-- Validating a prime again needs more bits than the prime has, and runs before
-- the prime is judged.
#guard
  let v := zeroPrime 7 (by decide)
  exceedsLimit { lim with maxIntegerBits := 5 } v .integerBits &&
    roundTrips { lim with maxIntegerBits := 6 } v
#guard decode strict { lim with maxIntegerBits := 7 } (encode (zeroPrime 9 (by decide))) ==
  .error (.resourceLimit .integerBits)
#guard decode strict { lim with maxIntegerBits := 8 } (encode (zeroPrime 9 (by decide))) ==
  .error .invalid

-- Factoring a minimal polynomial of degree 2 or more again opens a frame; encoding
-- does not, and neither does degree 1 or a prime.
#guard [zeroField mpSqrt2 none, alg .realAlgebraic mpSqrt2 1].all fun v =>
  let noFrame := { lim with maxFrames := 0 }
  encodeChecked strict (v.cost strict) noFrame v == .ok (encode v) &&
    exceedsLimit noFrame v .frames && roundTrips { lim with maxFrames := 1 } v
#guard [zeroField mpHalf none, zeroPrime 7 (by decide)].all
  (roundTrips { lim with maxFrames := 0 })

-- Encoding does not validate again, so a value may encode under limits that do not
-- decode it.
#guard
  let v := alg .complexAlgebraic mpQuartic 0
  let held := v.cost strict
  [5, 6].all (fun b =>
      encodeChecked strict held { lim with maxIntegerBits := b } v == .ok (encode v)) &&
    exceedsLimit { lim with maxIntegerBits := 5 } v .integerBits &&
    roundTrips { lim with maxIntegerBits := 6 } v

-- Neither does it need the cost of the decoded value: a value held with a narrower
-- interval encodes, and its decoding exceeds the same limits.
#guard
  let v := alg .realAlgebraic mpSqrt2 1
  let L := { lim with maxStorageBytes := 44 }
  encodeChecked strict (Storage.mk 10 44) L v == .ok (encode v) &&
    encodeChecked strict (v.cost strict) L v == .error (.resourceLimit .storageBytes) &&
    exceedsLimit L v .storageBytes

/-! ## Assumption scopes with several entries -/

-- The names of an assumption scope stand in strictly ascending order on the wire: two
-- entries round-trip, and the same two exchanged, or one name twice, do not decode.
#guard
  let entry (x : Ident) (mask : Byte) : List Byte := encodeIdent x ++ [mask]
  let scope (es : List (List Byte)) := version :: 0x4F :: encodeNat es.length ++ es.flatten
  let v := Part1Value.assumptionScope
    [(idAbc, PropertyMask.mk 1 (by decide)), (idX, PropertyMask.mk 2 (by decide))] (by decide)
  roundTrips lim v && encode v == scope [entry idAbc 1, entry idX 2] &&
    [[entry idX 2, entry idAbc 1], [entry idAbc 1, entry idAbc 2]].all fun es =>
      decode strict lim (scope es) == .error .invalid

/-! ## All 44 Part 1 constructible kinds round-trip -/

meta def part1Samples : List Part1Value :=
  [ .number half,
    zeroAbc,
    .binary64 onePointFive,
    alg .realAlgebraic mpSqrt2 1,
    alg .complexAlgebraic mpImag 0,
    alg .algebraicConstant mpCubic 0,
    alg .complexAlgebraicConstant mpCbrt2 0,
    .symbol idX,
    .constant .pi,
    .truth .unknown,
    .evidence .proved,
    .query .true .proved [0x01, 0x02],
    .relation .partialWithResidual [0x01, 0xEE],
    precisionSample,
    realBallBy .evaluation,
    complexBallBy .complexExp,
    .roundedReal half .towardZero 53 (by decide) .lt ] ++
  (maskOf 1).map (scopeOf idAbc) ++
  StructuredKind.all.map fun sk => .structured sk [0x07]

#guard part1Samples.length == 44
#guard (part1Samples.map Part1Value.tag).Nodup
#guard part1Samples.all fun v => decode strict lim (encode v) == .ok v
#guard part1Samples.all fun v => decode permissive lim (encode v) == .ok v

/-! ## Strict rejection, reserved slots, stored values, and context forms -/

#guard decode strict lim [] == .error .invalid
#guard decode strict lim [0x01] == .error .invalid
#guard decode strict lim [0x02, 0x17, 0x00, 0x01, 0xFF, 0x02, 0xFF] == .error .invalid
#guard decode strict (limitsGenerous 0) [0x01, 0xC0] == .error .unsupported
#guard decode strict (limitsGenerous 0) [0x01, 0xC1, 0x99] == .error .unsupported
#guard decode strict (limitsGenerous 0) [0x01, 0xC2] == .error .unsupported
#guard decode strict (limitsGenerous 0) [0x01, 0xC3] == .error .unsupported
#guard decode strict lim [0x01, 0xC4] == .error .invalid
#guard decode strict lim [0x01, 0xE0] == .error .invalid
#guard decode strict lim [0x01, 0xFF] == .error .invalid
#guard decode strict lim (encode (.number half) ++ [0x00]) == .error .invalid

#guard decodeStored strict lim (fun _ => false) (encodeStored (Stored.mk .data (.number half))) ==
  .ok (Stored.mk .data (.number half))
#guard decodeStored strict lim (fun _ => true)
    (encodeStored (Stored.mk .verifiable (.number half))) ==
  .ok (Stored.mk .verifiable (.number half))
#guard decodeStored strict lim (fun _ => false)
    (encodeStored (Stored.mk .verifiable (.number half))) ==
  .error .unverified
#guard decodeStored strict lim (fun _ => false)
    (encodeStored (Stored.mk .expensive (.number half))) ==
  .ok (Stored.mk .expensive (.number half))
#guard decode strict lim (encodeStored (Stored.mk .data (.number half))) == .error .invalid
#guard decodeStored strict lim (fun _ => true) (encode (.number half)) == .error .invalid
#guard decodeStored strict lim (fun _ => true) [0x01, 0xD0, 0xC0] == .error .unsupported

/-! ## Receiving-limit edges, checked-encoder LimitField reporting, and context forms -/

#guard decode strict { lim with maxInputBytes := 7 } (encode (.number half)) == .ok (.number half)
#guard decode strict { lim with maxInputBytes := 6 } (encode (.number half)) ==
  .error (.resourceLimit .inputBytes)
#guard decode strict { lim with maxNodes := 1, maxStorageBytes := 4 } (encode zeroAbc) ==
  .error (.resourceLimit .storageBytes)
#guard decode strict { lim with maxNodes := 0 } (encode zeroAbc) ==
  .error (.resourceLimit .nodes)
#guard decode strict { lim with maxIntegerBits := 1 } (encode (.number half)) ==
  .error (.resourceLimit .integerBits)
#guard encodeChecked strict (Storage.mk 1 3) { lim with maxInputBytes := 2 } (.symbol idAbc) ==
  .error (.resourceLimit .inputBytes)
#guard encodeChecked strict (ratCost half) { lim with maxIntegerBits := 1 } (.number half) ==
  .error (.resourceLimit .integerBits)
#guard encodeChecked strict (ratCost half) { lim with maxOutputBytes := 6 } (.number half) ==
  .error (.resourceLimit .outputBytes)
#guard encodeStoredChecked strict (Storage.mk 1 3) { lim with maxInputBytes := 2 }
  (Stored.mk .data (.symbol idAbc)) == .error (.resourceLimit .inputBytes)
#guard encodeStoredChecked strict (precisionSample.cost strict) { lim with maxIntegerBits := 55 }
  (Stored.mk .data precisionSample) == .error (.resourceLimit .integerBits)

#guard
  let ctx := Kalyx.Spec.Context.CoreState.initial Kalyx.Spec.Context.Limits.default false
  let encSched : Schedule Part1Value := Schedule.mk (fun _ _ => [2, 3]) (fun _ _ _ => rfl)
  let decSched : Schedule (List Byte) := Schedule.mk (fun _ bs => [bs.length]) (fun _ _ _ => rfl)
  let encRes := encodeIn strict (ratCost half) encSched ctx (fun _ => quietObs) (.number twoFourths)
  match encRes with
  | (.value bs, ctx1) =>
    ctx1.work == 5 &&
      match decodeIn strict decSched ctx1 (fun _ => quietObs) bs with
      | (.value v, ctx2) => v == .number half && ctx2.work == 5 + bs.length
      | _ => false
  | _ => false

#guard
  let ctx := Kalyx.Spec.Context.CoreState.initial Kalyx.Spec.Context.Limits.default false
  let encStoredSched : Schedule Stored := Schedule.mk (fun _ _ => [3]) (fun _ _ _ => rfl)
  let decSched : Schedule (List Byte) := Schedule.mk (fun _ bs => [bs.length]) (fun _ _ _ => rfl)
  let st := Stored.mk .verifiable (.number twoFourths)
  match encodeStoredIn strict (ratCost half) encStoredSched ctx (fun _ => quietObs) st with
  | (.value bs, ctx1) =>
    ctx1.work == 3 &&
      match decodeStoredIn strict decSched ctx1 (fun _ => quietObs) (fun _ => true) bs with
      | (.value decSt, ctx2) =>
        decSt == Stored.mk .verifiable (.number half) && ctx2.work == 3 + bs.length &&
          match decodeStoredIn strict decSched ctx1 (fun _ => quietObs) (fun _ => false) bs with
          | (.unverified, ctx3) => ctx3.work == 3 + bs.length
          | _ => false
      | _ => false
  | _ => false

end Kalyx.SpecTests.Encoding
