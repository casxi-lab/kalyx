module

public import Kalyx.Statements.Encoding.Tags
import Kalyx.Proofs.Encoding.Primitives
import Kalyx.Proofs.Encoding.Values
import Kalyx.Proofs.Encoding.RoundTrip
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding Part 1: proofs for tags, enums, binary64, and algebraic identity

Proves `SharedEnumSixteenCodeTables` of `Kalyx.Statements.Encoding.Tags`. The
theorems of `DisjointTagSpaceAndThreePartPartition` and
`Binary64AndAlgebraicCanonicalIdentity` are planned until an independent proof
pull request proves them.
-/

namespace Kalyx.Proofs.Encoding.Tags

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Value (Limits MathState Truth ValueKind binary64Exponent isFiniteBinary64Bits)
open Kalyx.Spec.Encoding
open Kalyx.Statements.Encoding
open Kalyx.Proofs.Encoding.Primitives
open Kalyx.Proofs.Encoding.Values
open Kalyx.Proofs.Encoding.RoundTrip

/-! ## Tag classification and Part 1 coverage helpers -/

private def sampleFrac : RawFraction := RawFraction.mk 0 1 (by decide)
private def sampleIdent : Ident := Ident.mk "x" (by decide)
private def sampleB64 : FiniteBinary64 := FiniteBinary64.mk 0 (by decide)
private def sampleMinPoly : AlgMinPoly :=
  AlgMinPoly.mk 1 (by decide) [] List.Pairwise.nil (fun _ h => by cases h)
private def sampleAlg : AlgNumber := AlgNumber.mk sampleMinPoly 0 none

private theorem valueKind_ofTag?_range (b : Byte) (k : ValueKind)
    (h : ValueKind.ofTag? b = some k) :
    b <= 0x24 \/ (0x40 <= b /\ b <= 0x4F) := by
  unfold ValueKind.ofTag? at h
  have hs := List.find?_some h
  have heq : k.descriptor.tag = b := beq_iff_eq.mp hs
  rw [<- heq]; cases k <;> decide

private theorem reservedSlot_ofTag?_none (b : Byte) (h : Not (0xC0 <= b /\ b <= 0xC3)) :
    ReservedSlot.ofTag? b = none := by
  dsimp only [Byte] at b h
  unfold ReservedSlot.ofTag?; split <;> first | rfl | omega

private theorem storedKind_ofByte_none (b : Byte) (h : Not (0xD0 <= b /\ b <= 0xD2)) :
    StoredKind.ofByte b = none := by
  dsimp only [Byte] at b h
  unfold StoredKind.ofByte; split <;> first | rfl | omega

/-! ## Registered theorems -/

/-- Proves `DisjointTagSpaceAndThreePartPartition`. -/
public theorem disjointTagSpaceAndThreePartPartition : DisjointTagSpaceAndThreePartPartition := by
  sorry

/-- Proves `SharedEnumSixteenCodeTables`. -/
public theorem sharedEnumSixteenCodeTables : SharedEnumSixteenCodeTables := by
  refine And.intro (fun s => by cases s <;> exact And.intro (by decide) rfl)
    (And.intro decodeMathStateByte_sound
      (And.intro ?_
        (And.intro (fun t => by cases t <;> exact And.intro (by decide) (And.intro (by decide) rfl))
          (And.intro decodeTruthByte_sound
            (And.intro ?_
              (And.intro (fun e => by cases e <;> exact And.intro (by decide) (And.intro (by decide) rfl))
                (And.intro decodeEvidenceByte_sound
                  (And.intro ?_
                    (And.intro (fun c => by cases c <;> exact And.intro (by decide) (And.intro (by decide) rfl))
                      (And.intro decodeCompletenessByte_sound
                        (And.intro ?_
                          (And.intro (fun g => by cases g <;> exact And.intro (by decide) (And.intro (by decide) rfl))
                            (And.intro decodeGuaranteeByte_sound ?_)))))))))))))
  { intro b h; unfold decodeMathStateByte; split
    { exact False.elim (h (Exists.intro .notConverged rfl)) }
    { exact False.elim (h (Exists.intro .unevaluated rfl)) }
    { exact False.elim (h (Exists.intro .notApplicable rfl)) }
    { exact False.elim (h (Exists.intro .undecided rfl)) }
    { exact False.elim (h (Exists.intro .iterationLimit rfl)) }
    { rfl } }
  { intro b h; unfold decodeTruthByte; split
    { exact False.elim (h (Exists.intro .false rfl)) }
    { exact False.elim (h (Exists.intro .true rfl)) }
    { exact False.elim (h (Exists.intro .unknown rfl)) }
    { rfl } }
  { intro b h; unfold decodeEvidenceByte; split
    { exact False.elim (h (Exists.intro .proved rfl)) }
    { exact False.elim (h (Exists.intro .refuted rfl)) }
    { exact False.elim (h (Exists.intro .numericEvidence rfl)) }
    { exact False.elim (h (Exists.intro .unknown rfl)) }
    { rfl } }
  { intro b h; unfold decodeCompletenessByte; split
    { exact False.elim (h (Exists.intro .complete rfl)) }
    { exact False.elim (h (Exists.intro .partialWithResidual rfl)) }
    { exact False.elim (h (Exists.intro .unsolved rfl)) }
    { rfl } }
  { intro b h; unfold decodeGuaranteeByte; split
    { exact False.elim (h (Exists.intro .exact rfl)) }
    { exact False.elim (h (Exists.intro .certified rfl)) }
    { exact False.elim (h (Exists.intro .estimated rfl)) }
    { exact False.elim (h (Exists.intro .heuristic rfl)) }
    { rfl } }

/-- Proves `Binary64AndAlgebraicCanonicalIdentity`. -/
public theorem binary64AndAlgebraicCanonicalIdentity : Binary64AndAlgebraicCanonicalIdentity := by
  sorry

end Kalyx.Proofs.Encoding.Tags
