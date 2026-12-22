module

public import Kalyx.Statements.Encoding.Witnesses
import Kalyx.Proofs.Encoding.Primitives
import Kalyx.Proofs.Encoding.Tags
import Kalyx.Proofs.Encoding.Values
import Kalyx.Proofs.Encoding.RoundTrip
import Kalyx.Proofs.Encoding.Codec
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding Part 1: proofs for concrete witnesses

Proves `CoreCodecAndErasedPolyCostWitnesses` and
`RejectionStoredAndLimitEdgeWitnesses` of `Kalyx.Statements.Encoding.Witnesses`.
-/

namespace Kalyx.Proofs.Encoding.Witnesses

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Value (Limits MathState Truth)
open Kalyx.Spec.Encoding
open Kalyx.Statements.Encoding
open Kalyx.Proofs.Encoding.Primitives
open Kalyx.Proofs.Encoding.Values
open Kalyx.Proofs.Encoding.RoundTrip
open Kalyx.Proofs.Encoding.Codec

/-! ## Concrete witness reduction helpers -/

private theorem fracHalf_reduced : fracHalf.Reduced := Nat.coprime_one_left 2
private theorem fracThree_reduced : fracThree.Reduced := Nat.coprime_one_right 3
private theorem fracNegTwo_reduced : fracNegTwo.Reduced := Nat.coprime_one_right 2

private theorem fracHalf_reduce : fracHalf.reduce = fracHalf :=
  RawFraction.reduce_eq_self fracHalf fracHalf_reduced

private theorem fracNegTwo_reduce : fracNegTwo.reduce = fracNegTwo :=
  RawFraction.reduce_eq_self fracNegTwo fracNegTwo_reduced

private theorem fracTwoFourths_reduce : fracTwoFourths.reduce = fracHalf := by
  have hrat : fracTwoFourths.toRat = fracHalf.toRat := by
    dsimp only [RawFraction.toRat, fracTwoFourths, fracHalf]
    exact (Rat.mkRat_eq_iff (by decide) (by decide)).mpr (by decide)
  have h1 : fracTwoFourths.reduce = fracHalf.reduce := by
    dsimp only [RawFraction.reduce]; simp only [hrat]
  rw [h1, fracHalf_reduce]

private theorem encode_fracHalf :
    encode (.number fracHalf) = [0x01, 0x17, 0x00, 0x01, 0xFF, 0x02, 0xFF] := by
  dsimp only [encode, Part1Value.canonicalize]
  rw [fracHalf_reduce]
  decide

private theorem identAbc_bytes : identAbc.bytes = [0x61, 0x62, 0x63] := by decide

private theorem zeroAbc_canon : zeroAbc.Canonical := fun _ hm => by cases hm

private theorem threeAbc_canon : threeAbc.Canonical := fun t ht => by
  cases ht with
  | head => exact And.intro (by decide) fracThree_reduced
  | tail _ h => cases h

private theorem minPolySqrt2_canon : minPolySqrt2.Canonical := fun t ht => by
  cases ht with
  | head => exact And.intro (by decide) fracNegTwo_reduced
  | tail _ h => cases h

private theorem encodeBody_fracHalf_len : (encodeBody (.number fracHalf)).length = 6 := by
  have h := congrArg List.length encode_fracHalf
  dsimp only [encode, Part1Value.canonicalize] at h
  rw [fracHalf_reduce] at h
  simp only [List.length_cons, List.length_nil] at h
  omega

private theorem fits_witness_fracHalf : Fits witnessLimits (.number fracHalf) := by
  refine And.intro (And.intro (by decide) (And.intro (by decide) (by decide))) ?_
  rw [encodeBody_fracHalf_len]; decide

private theorem fits_witness_b64OnePointFive : Fits witnessLimits (.binary64 b64OnePointFive) := by
  refine And.intro (And.intro (by decide) (And.intro (by decide) (by decide))) ?_
  have hl : (encodeBody (.binary64 b64OnePointFive)).length = 9 := by
    dsimp only [encodeBody]; simp [encodeU64BE_length]
  rw [hl]; decide

private theorem zeroAbc_cost : zeroAbc.cost = Storage.mk 2 11 := by
  dsimp only [zeroAbc, Part1Value.cost, ErasedPoly.cost, ringHeaderCost, polyTermsCost, nameCost]
  rw [identAbc_bytes]; decide

private theorem threeAbc_cost : threeAbc.cost = Storage.mk 2 13 := by
  dsimp only [threeAbc, Part1Value.cost, ErasedPoly.cost, ringHeaderCost, polyTermsCost,
    polyTermCost, opCost, ratCost, ratBytes, nameCost]
  rw [identAbc_bytes]; decide

private theorem fits_witness_zeroAbc : Fits witnessLimits zeroAbc := by
  refine And.intro (And.intro ?_ (And.intro ?_ ?_)) ?_
  { dsimp only [Part1Value.classFits, Part1Value.checkClassFits, ErasedPoly.checkClassFits, zeroAbc]
    rw [identAbc_bytes]; decide }
  { rw [zeroAbc_cost]; decide }
  { rw [zeroAbc_cost]; decide }
  { dsimp only [encodeBody, zeroAbc, encodeErasedPoly, encodeIdent, encodePolyTerms]
    rw [identAbc_bytes]; decide }

private theorem fits_witness_threeAbc : Fits witnessLimits threeAbc := by
  refine And.intro (And.intro ?_ (And.intro ?_ ?_)) ?_
  { dsimp only [Part1Value.classFits, Part1Value.checkClassFits, ErasedPoly.checkClassFits, threeAbc]
    rw [identAbc_bytes]; decide }
  { rw [threeAbc_cost]; decide }
  { rw [threeAbc_cost]; decide }
  { dsimp only [encodeBody, threeAbc, encodeErasedPoly, encodeIdent, encodePolyTerms, encodeFraction]
    rw [identAbc_bytes]; decide }

private theorem encode_zeroAbc :
    encode zeroAbc = [0x01, 0x4E, 0x00, 0x03, 0xFF, 0x61, 0x62, 0x63, 0xFF] := by
  dsimp only [encode, zeroAbc, Part1Value.canonicalize, ErasedPoly.canonicalize, encodeBody,
    encodeErasedPoly, encodeIdent, encodePolyTerms]
  rw [identAbc_bytes]
  decide

private theorem decode_prefix_ok (L : Limits) (tag : Byte) (bs : List Byte)
    (ht : isPart1DataTag tag = true) (hr : ReservedSlot.ofTag? tag = none)
    (hl : bs.length + 2 <= L.maxInputBytes) :
    decode L (0x01 :: tag :: bs) =
      match decodeValue L (Storage.mk L.maxNodes L.maxStorageBytes) (tag :: bs) with
      | .error e => .error e
      | .ok (v, _, rem) => Except.bind (need (rem = []) .invalid) (fun _ => .ok v) := by
  dsimp only [decode, decodeBody]
  have hv : need ((0x01 : Byte) = version) .invalid = .ok () := need_pos rfl _
  rw [hv]
  dsimp only [Except.bind]
  rw [hr, need_pos ht, need_pos hl]
  dsimp only [Except.bind]
  cases decodeValue L (Storage.mk L.maxNodes L.maxStorageBytes) (tag :: bs) with
  | error e => rfl
  | ok r => rfl

private theorem decodeIdent_abc :
    decodeIdent .inputBytes 64 [0x03, 0xFF, 0x61, 0x62, 0x63, 0xFF] = .ok (identAbc, [0xFF]) := by
  have h := decodeIdent_encode .inputBytes 64 identAbc [0xFF]
  have he : encodeIdent identAbc ++ [0xFF] = [0x03, 0xFF, 0x61, 0x62, 0x63, 0xFF] := by
    dsimp only [encodeIdent]; rw [identAbc_bytes]; decide
  rw [he] at h; simpa [identAbc_bytes] using h

private theorem readSize_zero (k : Nat) : readSize .nodes k [0xFF] = .ok (0, []) := by
  have h := readSize_encodeNat .nodes k 0 []
  have he : encodeNat 0 ++ [] = [0xFF] := by decide
  rw [he] at h; simpa using h

/-! ## Registered theorems -/

/-- Proves `CoreCodecAndErasedPolyCostWitnesses`. -/
public theorem coreCodecAndErasedPolyCostWitnesses : CoreCodecAndErasedPolyCostWitnesses := by
  refine And.intro encode_fracHalf <| And.intro ?_ <| And.intro ?_ <| And.intro ?_ <|
    And.intro ?_ <| And.intro ?_ <| And.intro ?_ <| And.intro ?_ <| And.intro ?_ <|
    And.intro ?_ <| And.intro ?_ <| And.intro zeroAbc_cost <| And.intro threeAbc_cost <|
    And.intro ?_ <| And.intro ?_ <| And.intro rfl <| And.intro rfl <| And.intro rfl <|
    And.intro rfl <| And.intro rfl <| And.intro rfl rfl
  { dsimp only [encode, Part1Value.canonicalize]; rw [fracTwoFourths_reduce, fracHalf_reduce] }
  { rw [<- encode_fracHalf]
    exact dataValueRoundTripAndSoundness.2.1 witnessLimits (.number fracHalf) fracHalf_reduced fits_witness_fracHalf }
  { have hnc : Not (Nat.Coprime (2 : Int).natAbs 4) := by
      intro h
      have hd : Dvd.dvd 2 (Nat.gcd 2 4) := Nat.dvd_gcd (Nat.dvd_refl 2) (by decide)
      have h1 : Nat.gcd 2 4 = 1 := h.gcd_eq_one
      rw [h1] at hd
      exact absurd (Nat.le_of_dvd (by decide) hd) (by decide)
    rw [decode_prefix_ok witnessLimits 0x17 [0x00, 0x02, 0xFF, 0x04, 0xFF] (by decide) rfl (by decide)]
    dsimp only [decodeValue, decodeFraction, ReservedSlot.ofTag?]
    simp only [ite_true]
    have hi : decodeInt witnessLimits.maxIntegerBits false [0x00, 0x02, 0xFF, 0x04, 0xFF] = .ok (2, [0x04, 0xFF]) := by
      have h := decodeInt_encode witnessLimits.maxIntegerBits false 2 (fun h => by cases h) [0x04, 0xFF]
      have he : encodeInt 2 ++ [0x04, 0xFF] = [0x00, 0x02, 0xFF, 0x04, 0xFF] := by decide
      rw [he] at h; simp only [show Nat.size (2 : Int).natAbs <= witnessLimits.maxIntegerBits by decide, ite_true] at h; exact h
    have hd : readNatBits witnessLimits.maxIntegerBits [0x04, 0xFF] = .ok (4, []) := by
      have h := readNatBits_encode witnessLimits.maxIntegerBits 4 []
      have he : encodeNat 4 ++ [] = [0x04, 0xFF] := by decide
      rw [he] at h; simp only [show Nat.size 4 <= witnessLimits.maxIntegerBits by decide, ite_true] at h; exact h
    rw [hi]; dsimp only [Except.bind]; rw [hd]
    simp only [show (0 : Nat) < 4 by decide, dite_true, need_neg hnc] }
  { rw [decode_prefix_ok witnessLimits 0x17 [0x01, 0xFF, 0x01, 0xFF] (by decide) rfl (by decide)]
    dsimp only [decodeValue, decodeFraction, ReservedSlot.ofTag?]
    simp only [ite_true]
    have hneg := signedIntAndFractionCodec.2.2.2.1 witnessLimits.maxIntegerBits false [0x01, 0xFF]
    dsimp only [sentinel] at hneg
    rw [hneg]; rfl }
  { decide }
  { decide }
  { exact dataValueRoundTripAndSoundness.2.1 witnessLimits (.binary64 b64OnePointFive) trivial fits_witness_b64OnePointFive }
  { have h := Kalyx.Proofs.Encoding.Tags.binary64AndAlgebraicCanonicalIdentity.2.2.1
      witnessLimits 0x7FF8000000000000 (by decide) (by decide) (by decide)
    simpa [version, encodeU64BE, List.range_succ] using h }
  { have h := Kalyx.Proofs.Encoding.Tags.binary64AndAlgebraicCanonicalIdentity.2.2.1
      witnessLimits 0x7FF0000000000000 (by decide) (by decide) (by decide)
    simpa [version, encodeU64BE, List.range_succ] using h }
  { dsimp only
    refine And.intro rfl ?_
    let ac := Part1Value.algebraic .realAlgebraic (AlgNumber.mk minPolySqrt2 1 none)
    have hcan : ac.Canonical := And.intro minPolySqrt2_canon rfl
    have hfits : Fits witnessLimits ac := by
      refine And.intro (And.intro (by decide) (And.intro (by decide) (by decide))) ?_
      dsimp only [encodeBody, ac, encodeAlgMinPoly, minPolySqrt2, encodePolyTerms, encodeFraction, fracNegTwo]
      decide
    have heq : encode (Part1Value.algebraic .realAlgebraic
        (AlgNumber.mk minPolySqrt2 1 (some (IsolatingBox.mk fracZero fracThree fracZero fracZero)))) = encode ac := rfl
    rw [heq]
    exact dataValueRoundTripAndSoundness.2.1 witnessLimits ac hcan hfits }
  { exact dataValueRoundTripAndSoundness.2.1 witnessLimits zeroAbc zeroAbc_canon fits_witness_zeroAbc }
  { exact dataValueRoundTripAndSoundness.2.1 witnessLimits threeAbc threeAbc_canon fits_witness_threeAbc }

/-- Proves `RejectionStoredAndLimitEdgeWitnesses`. -/
public theorem rejectionStoredAndLimitEdgeWitnesses : RejectionStoredAndLimitEdgeWitnesses := by
  have hsf : StoredFits witnessLimits (Stored.mk .data (.number fracHalf)) := by
    refine And.intro fits_witness_fracHalf.1 ?_
    rw [encodeBody_fracHalf_len]; decide
  refine And.intro rfl <| And.intro rfl <| And.intro rfl <| And.intro rfl <|
    And.intro rfl <| And.intro rfl <| And.intro rfl <| And.intro rfl <|
    And.intro ?_ <| And.intro ?_ <| And.intro ?_ <| And.intro ?_ <| And.intro ?_ <|
    And.intro ?_ <| And.intro ?_ <| And.intro ?_ <| And.intro ?_ <| And.intro ?_ <|
    And.intro ?_ <| And.intro ?_ ?_
  { exact storedValueCodecAndVerification.2.2.2.2.2.1 witnessLimits (fun _ => false)
      (Stored.mk .data (.number fracHalf)) fracHalf_reduced hsf (fun h => by cases h) }
  { exact storedValueCodecAndVerification.2.2.2.2.2.1 witnessLimits (fun _ => true)
      (Stored.mk .verifiable (.number fracHalf)) fracHalf_reduced hsf (fun _ => rfl) }
  { exact storedValueCodecAndVerification.2.2.2.2.2.2.1 witnessLimits (fun _ => false)
      (.number fracHalf) fracHalf_reduced hsf rfl }
  { exact storedValueCodecAndVerification.2.2.2.2.2.1 witnessLimits (fun _ => false)
      (Stored.mk .expensive (.number fracHalf)) fracHalf_reduced hsf (fun h => by cases h) }
  { exact storedValueCodecAndVerification.2.2.2.1 witnessLimits (Stored.mk .data (.number fracHalf)) }
  { exact storedValueCodecAndVerification.2.2.2.2.1 witnessLimits (fun _ => true) (.number fracHalf) }
  { refine dataValueRoundTripAndSoundness.2.1 { witnessLimits with maxInputBytes := 7 } (.number fracHalf) fracHalf_reduced ?_
    refine And.intro (And.intro (by decide) (And.intro (by decide) (by decide))) ?_
    rw [encodeBody_fracHalf_len] }
  { rw [encode_fracHalf]
    exact strictRejectionAndReservedSlots.2.2.2.2.2.2.1 { witnessLimits with maxInputBytes := 6 }
      0x17 [0x00, 0x01, 0xFF, 0x02, 0xFF] (by decide) (by decide) }
  { refine dataValueRoundTripAndSoundness.2.1 { witnessLimits with maxStorageBytes := 11 } zeroAbc zeroAbc_canon ?_
    refine And.intro (And.intro fits_witness_zeroAbc.1.1 (And.intro fits_witness_zeroAbc.1.2.1 ?_)) fits_witness_zeroAbc.2
    rw [zeroAbc_cost] }
  { rw [encode_zeroAbc]
    rw [decode_prefix_ok { witnessLimits with maxStorageBytes := 10 } 0x4E
      [0x00, 0x03, 0xFF, 0x61, 0x62, 0x63, 0xFF] (by decide) rfl (by decide)]
    dsimp only [decodeValue, decodeErasedPoly, decodePolyTail, witnessLimits, limitsGenerous, ReservedSlot.ofTag?]
    simp only [show Not ((0x4E : Nat) = 0x17) by decide, ite_false, ite_true,
      readEnumByte, decodeBaseRingByte, Except.map, Except.bind]
    have hch1 : charge (Storage.mk 1 4) (Storage.mk 64 10) = .ok (Storage.mk 63 6) := by
      dsimp only [charge]; simp only [show Not ((64 : Nat) < 1) by decide, show Not ((10 : Nat) < 4) by decide, ite_false]
    rw [hch1]; dsimp only [Except.bind]; rw [decodeIdent_abc]; dsimp only [Except.bind]
    rw [readSize_zero 63]; dsimp only [Except.bind, emptyPolyCost]; simp only [ite_true]
    have hch2 : charge (Storage.mk 1 4) (Storage.mk 63 6) = .ok (Storage.mk 62 2) := by
      dsimp only [charge]; simp only [show Not ((63 : Nat) < 1) by decide, show Not ((6 : Nat) < 4) by decide, ite_false]
    rw [hch2]; dsimp only [Except.bind, decodePolyTerms, nameCost, charge]; rw [identAbc_bytes]
    simp only [List.all_nil, List.length_cons, List.length_nil, ite_true,
      show Not ((62 : Nat) < 0) by decide, show (2 : Nat) < 0 + 1 + 1 + 1 by decide, ite_false] }
  { rw [encode_zeroAbc]
    rw [decode_prefix_ok { witnessLimits with maxNodes := 1, maxStorageBytes := 4 } 0x4E
      [0x00, 0x03, 0xFF, 0x61, 0x62, 0x63, 0xFF] (by decide) rfl (by decide)]
    dsimp only [decodeValue, decodeErasedPoly, decodePolyTail, witnessLimits, limitsGenerous, ReservedSlot.ofTag?]
    simp only [show Not ((0x4E : Nat) = 0x17) by decide, ite_false, ite_true,
      readEnumByte, decodeBaseRingByte, Except.map, Except.bind]
    have hch1 : charge (Storage.mk 1 4) (Storage.mk 1 4) = .ok (Storage.mk 0 0) := by
      dsimp only [charge]; simp only [show Not ((1 : Nat) < 1) by decide, show Not ((4 : Nat) < 4) by decide, ite_false]
    rw [hch1]; dsimp only [Except.bind]; rw [decodeIdent_abc]; dsimp only [Except.bind]
    rw [readSize_zero 0]; dsimp only [Except.bind, emptyPolyCost, charge]
    simp only [ite_true, show (0 : Nat) < 1 by decide] }
  { rw [encode_zeroAbc]
    rw [decode_prefix_ok { witnessLimits with maxNodes := 0, maxStorageBytes := 0 } 0x4E
      [0x00, 0x03, 0xFF, 0x61, 0x62, 0x63, 0xFF] (by decide) rfl (by decide)]
    dsimp only [decodeValue, decodeErasedPoly, witnessLimits, limitsGenerous, charge, ReservedSlot.ofTag?]
    simp only [show Not ((0x4E : Nat) = 0x17) by decide, ite_false, ite_true,
      readEnumByte, decodeBaseRingByte, Except.map, Except.bind, show (0 : Nat) < 1 by decide] }
  { rw [encode_fracHalf]
    rw [decode_prefix_ok { witnessLimits with maxIntegerBits := 1 } 0x17
      [0x00, 0x01, 0xFF, 0x02, 0xFF] (by decide) rfl (by decide)]
    dsimp only [decodeValue, ReservedSlot.ofTag?]; simp only [ite_true]
    have hnf : Not (FractionFits 1 fracHalf) := by dsimp only [FractionFits, fracHalf]; decide
    have hfail := (decodeFraction_encode 1 false fracHalf fracHalf_reduced (fun h => by cases h) []).2 hnf
    have hfe : encodeFraction fracHalf ++ [] = [0x00, 0x01, 0xFF, 0x02, 0xFF] := by decide
    rw [hfe] at hfail
    rw [hfail]; rfl }

end Kalyx.Proofs.Encoding.Witnesses
