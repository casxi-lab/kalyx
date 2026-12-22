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

Helper lemmas and the theorems of `CoreCodecAndErasedPolyCostWitnesses` and
`RejectionStoredAndLimitEdgeWitnesses` of `Kalyx.Statements.Encoding.Witnesses`,
which are planned until an independent proof pull request proves them.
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

private theorem encode_zeroAbc :
    encode zeroAbc = [0x01, 0x4E, 0x00, 0x03, 0xFF, 0x61, 0x62, 0x63, 0xFF] := by
  dsimp only [encode, zeroAbc, Part1Value.canonicalize, ErasedPoly.canonicalize, encodeBody,
    encodeErasedPoly, encodeIdent, encodePolyTerms]
  rw [identAbc_bytes]
  decide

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
  sorry

/-- Proves `RejectionStoredAndLimitEdgeWitnesses`. -/
public theorem rejectionStoredAndLimitEdgeWitnesses : RejectionStoredAndLimitEdgeWitnesses := by
  sorry

end Kalyx.Proofs.Encoding.Witnesses
