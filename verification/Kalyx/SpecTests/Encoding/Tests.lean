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
* real and complex algebraic canonical identity (isolating hints stripped);
* `0x4E` `ErasedPolynomial` across all five base scalar rings and zero/constant
  variable-name costing (`zeroAbc` and `threeAbc`);
* all 44 Part 1 constructible tags round-tripping cleanly;
* reserved slots `0xC0..=0xC3` -> `unsupported`, bad versions/tags/trailing
  bytes -> `invalid`, stored-value `VerifiableResult` -> `unverified`, limit
  edges, and context-accounted `encodeIn` / `decodeIn`.
-/

namespace Kalyx.SpecTests.Encoding

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Value (BaseScalarRing Limits MathState Truth ValueKind)
open Kalyx.Spec.Encoding

/-! ## Test fixtures -/

meta def lim : Limits := limitsGenerous 64
meta def half : RawFraction := RawFraction.mk 1 2 (by decide)
meta def twoFourths : RawFraction := RawFraction.mk 2 4 (by decide)
meta def zeroF : RawFraction := RawFraction.mk 0 1 (by decide)
meta def oneF : RawFraction := RawFraction.mk 1 1 (by decide)
meta def threeF : RawFraction := RawFraction.mk 3 1 (by decide)
meta def negTwoF : RawFraction := RawFraction.mk (-2) 1 (by decide)
meta def idX : Ident := Ident.mk "x" (by decide)
meta def idY : Ident := Ident.mk "y" (by decide)
meta def idAbc : Ident := Ident.mk "abc" (by decide)
meta def mpSqrt2 : AlgMinPoly :=
  AlgMinPoly.mk 2 (by decide) [(0, negTwoF)] (List.pairwise_singleton _ _)
    (fun t ht => by cases ht with | head => decide | tail _ h => cases h)
meta def posZero : FiniteBinary64 := FiniteBinary64.mk 0x0000000000000000 (by decide)
meta def negZero : FiniteBinary64 := FiniteBinary64.mk 0x8000000000000000 (by decide)
meta def onePointFive : FiniteBinary64 := FiniteBinary64.mk 0x3ff8000000000000 (by decide)
meta def minSubnormal : FiniteBinary64 := FiniteBinary64.mk 0x0000000000000001 (by decide)
meta def zeroAbc : Part1Value := .polynomial (.rationals idAbc [] List.Pairwise.nil)
meta def threeAbc : Part1Value :=
  .polynomial (.rationals idAbc [(0, threeF)] (List.pairwise_singleton _ _))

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

/-! ## Finite `binary64` (`0x4C`) and algebraic canonical identity -/

#guard encode (.binary64 posZero) == [0x01, 0x4C, 0, 0, 0, 0, 0, 0, 0, 0]
#guard encode (.binary64 negZero) == [0x01, 0x4C, 0x80, 0, 0, 0, 0, 0, 0, 0]
#guard encode (.binary64 posZero) != encode (.binary64 negZero)
#guard decode lim (encode (.binary64 posZero)) == .ok (.binary64 posZero)
#guard decode lim (encode (.binary64 negZero)) == .ok (.binary64 negZero)
#guard decode lim (encode (.binary64 onePointFive)) == .ok (.binary64 onePointFive)
#guard decode lim (encode (.binary64 minSubnormal)) == .ok (.binary64 minSubnormal)
#guard decode lim [0x01, 0x4C, 0x7F, 0xF0, 0, 0, 0, 0, 0, 0] == .error .invalid
#guard decode lim [0x01, 0x4C, 0xFF, 0xF0, 0, 0, 0, 0, 0, 0] == .error .invalid
#guard decode lim [0x01, 0x4C, 0x7F, 0xF8, 0, 0, 0, 0, 0, 0] == .error .invalid
#guard decode lim [0x01, 0x4C, 0x7F, 0xF8, 0, 0] == .error .invalid

#guard
  let b1 := IsolatingBox.mk zeroF threeF zeroF zeroF
  let b2 := IsolatingBox.mk half threeF zeroF zeroF
  let v1 := Part1Value.algebraic .realAlgebraic (AlgNumber.mk mpSqrt2 1 (some b1))
  let v2 := Part1Value.algebraic .realAlgebraic (AlgNumber.mk mpSqrt2 1 (some b2))
  let vc := Part1Value.algebraic .realAlgebraic (AlgNumber.mk mpSqrt2 1 none)
  encode v1 == encode v2 &&
    digest List.length v1 == digest List.length v2 &&
    decode lim (encode v1) == .ok vc

/-! ## `0x4E` `ErasedPolynomial` across all 5 rings + zero/constant variable-name cost -/

#guard zeroAbc.cost == Storage.mk 2 11
#guard threeAbc.cost == Storage.mk 2 13
#guard decode lim (encode zeroAbc) == .ok zeroAbc
#guard decode lim (encode threeAbc) == .ok threeAbc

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
      (fun t ht => by cases ht with | head => decide | tail _ h => cases h with | head => decide | tail _ h2 => cases h2)
  let pNf := Part1Value.polynomial
    (.numberField idY mpSqrt2 1 idX [(0, nfC)] (List.pairwise_singleton _ _))
  encode pRat == encode pRatCanon &&
    decode lim (encode pRat) == .ok pRatCanon &&
    decode lim (encode pPrime) == .ok pPrime &&
    decode lim (encode pInt) == .ok pInt &&
    decode lim (encode pRes) == .ok pRes &&
    decode lim (encode pNf) == .ok pNf

/-! ## All 44 Part 1 constructible kinds round-trip -/

meta def part1Samples : List Part1Value :=
  [ .number half,
    zeroAbc,
    .binary64 onePointFive,
    .algebraic .realAlgebraic (AlgNumber.mk mpSqrt2 1 none),
    .algebraic .complexAlgebraic (AlgNumber.mk mpSqrt2 0 none),
    .algebraic .algebraicConstant (AlgNumber.mk mpSqrt2 1 none),
    .algebraic .complexAlgebraicConstant (AlgNumber.mk mpSqrt2 0 none),
    .symbol idX,
    .constant .pi,
    .truth .unknown,
    .evidence .proved,
    .query .true .proved [0x01, 0x02],
    .relation .partialWithResidual [0xAA],
    .precision 53 (by decide) .toNearestEven 16,
    .realBall zeroF oneF (by decide) .certified 53 64 (by decide) (by decide),
    .complexBall zeroF oneF negTwoF zeroF (by decide) (by decide) .estimated 53 64 (by decide) (by decide),
    .roundedReal half .towardZero 53 (by decide),
    .assumptionScope [(idAbc, [0x10]), (idX, [0x20])] (by decide) ] ++
  StructuredKind.all.map fun sk => .structured sk [0x07]

#guard part1Samples.length == 44
#guard (part1Samples.map Part1Value.tag).Nodup
#guard part1Samples.all fun v => decode lim (encode v) == .ok v

/-! ## Strict rejection, reserved slots, stored values, and context forms -/

#guard decode lim [] == .error .invalid
#guard decode lim [0x01] == .error .invalid
#guard decode lim [0x02, 0x17, 0x00, 0x01, 0xFF, 0x02, 0xFF] == .error .invalid
#guard decode (limitsGenerous 0) [0x01, 0xC0] == .error .unsupported
#guard decode (limitsGenerous 0) [0x01, 0xC1, 0x99] == .error .unsupported
#guard decode (limitsGenerous 0) [0x01, 0xC2] == .error .unsupported
#guard decode (limitsGenerous 0) [0x01, 0xC3] == .error .unsupported
#guard decode lim [0x01, 0xC4] == .error .invalid
#guard decode lim [0x01, 0xE0] == .error .invalid
#guard decode lim [0x01, 0xFF] == .error .invalid
#guard decode lim (encode (.number half) ++ [0x00]) == .error .invalid

#guard decodeStored lim (fun _ => false) (encodeStored (Stored.mk .data (.number half))) ==
  .ok (Stored.mk .data (.number half))
#guard decodeStored lim (fun _ => true) (encodeStored (Stored.mk .verifiable (.number half))) ==
  .ok (Stored.mk .verifiable (.number half))
#guard decodeStored lim (fun _ => false) (encodeStored (Stored.mk .verifiable (.number half))) ==
  .error .unverified
#guard decodeStored lim (fun _ => false) (encodeStored (Stored.mk .expensive (.number half))) ==
  .ok (Stored.mk .expensive (.number half))
#guard decode lim (encodeStored (Stored.mk .data (.number half))) == .error .invalid
#guard decodeStored lim (fun _ => true) (encode (.number half)) == .error .invalid
#guard decodeStored lim (fun _ => true) [0x01, 0xD0, 0xC0] == .error .unsupported

/-! ## Receiving-limit edges, checked-encoder LimitField reporting, and context forms -/

#guard decode { lim with maxInputBytes := 7 } (encode (.number half)) == .ok (.number half)
#guard decode { lim with maxInputBytes := 6 } (encode (.number half)) ==
  .error (.resourceLimit .inputBytes)
#guard decode { lim with maxStorageBytes := 11 } (encode zeroAbc) == .ok zeroAbc
#guard decode { lim with maxStorageBytes := 10 } (encode zeroAbc) ==
  .error (.resourceLimit .storageBytes)
#guard decode { lim with maxNodes := 1, maxStorageBytes := 4 } (encode zeroAbc) ==
  .error (.resourceLimit .nodes)
#guard decode { lim with maxNodes := 0, maxStorageBytes := 0 } (encode zeroAbc) ==
  .error (.resourceLimit .nodes)
#guard decode { lim with maxIntegerBits := 1 } (encode (.number half)) ==
  .error (.resourceLimit .integerBits)
#guard encodeChecked { lim with maxInputBytes := 2 } (.symbol idAbc) ==
  .error (.resourceLimit .inputBytes)
#guard encodeChecked { lim with maxExponent := 10 } (.precision 53 (by decide) .toNearestEven 0) ==
  .error (.resourceLimit .exponent)
#guard encodeChecked { lim with maxIntegerBits := 1 } (.number half) ==
  .error (.resourceLimit .integerBits)
#guard encodeChecked { lim with maxOutputBytes := 6 } (.number half) ==
  .error (.resourceLimit .outputBytes)
#guard encodeStoredChecked { lim with maxInputBytes := 2 } (Stored.mk .data (.symbol idAbc)) ==
  .error (.resourceLimit .inputBytes)
#guard encodeStoredChecked { lim with maxExponent := 10 }
  (Stored.mk .data (.precision 53 (by decide) .toNearestEven 0)) ==
  .error (.resourceLimit .exponent)

#guard
  let ctx := Kalyx.Spec.Context.CoreState.initial Kalyx.Spec.Context.Limits.default false
  let encSched : Schedule Part1Value := Schedule.mk (fun _ _ => [2, 3]) (fun _ _ _ => rfl)
  let decSched : Schedule (List Byte) := Schedule.mk (fun _ bs => [bs.length]) (fun _ _ _ => rfl)
  let encRes := encodeIn encSched ctx (fun _ => quietObs) (.number twoFourths)
  match encRes with
  | (.value bs, ctx1) =>
    ctx1.work == 5 &&
      match decodeIn decSched ctx1 (fun _ => quietObs) bs with
      | (.value v, ctx2) => v == .number half && ctx2.work == 5 + bs.length
      | _ => false
  | _ => false

#guard
  let ctx := Kalyx.Spec.Context.CoreState.initial Kalyx.Spec.Context.Limits.default false
  let encStoredSched : Schedule Stored := Schedule.mk (fun _ _ => [3]) (fun _ _ _ => rfl)
  let decSched : Schedule (List Byte) := Schedule.mk (fun _ bs => [bs.length]) (fun _ _ _ => rfl)
  let st := Stored.mk .verifiable (.number twoFourths)
  match encodeStoredIn encStoredSched ctx (fun _ => quietObs) st with
  | (.value bs, ctx1) =>
    ctx1.work == 3 &&
      match decodeStoredIn decSched ctx1 (fun _ => quietObs) (fun _ => true) bs with
      | (.value decSt, ctx2) =>
        decSt == Stored.mk .verifiable (.number half) && ctx2.work == 3 + bs.length &&
          match decodeStoredIn decSched ctx1 (fun _ => quietObs) (fun _ => false) bs with
          | (.unverified, ctx3) => ctx3.work == 3 + bs.length
          | _ => false
      | _ => false
  | _ => false

end Kalyx.SpecTests.Encoding
