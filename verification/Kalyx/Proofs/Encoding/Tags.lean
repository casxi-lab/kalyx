module

public import Kalyx.Statements.Encoding.Tags
import Kalyx.Proofs.Encoding.Primitives
import Kalyx.Proofs.Encoding.Values
import Kalyx.Proofs.Encoding.RoundTrip
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding Part 1: proofs for tags, enums, binary64, and algebraic identity

Proves `DisjointTagSpaceAndThreePartPartition`, `SharedEnumSixteenCodeTables`,
and `Binary64AndAlgebraicCanonicalIdentity` of `Kalyx.Statements.Encoding.Tags`.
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

private def samplePart1ForKind : ValueKind -> Part1Value
  | .number => .number sampleFrac
  | .polynomial => .polynomial (.rationals sampleIdent [] List.Pairwise.nil)
  | .binary64 => .binary64 sampleB64
  | .realAlgebraic => .algebraic .realAlgebraic sampleAlg
  | .complexAlgebraic => .algebraic .complexAlgebraic sampleAlg
  | .algebraicConstant => .algebraic .algebraicConstant sampleAlg
  | .complexAlgebraicConstant => .algebraic .complexAlgebraicConstant sampleAlg
  | .symbol => .symbol sampleIdent
  | .constant => .constant .pi
  | .truth => .truth .false
  | .evidence => .evidence .proved
  | .query => .query .false .proved []
  | .relation => .relation .complete []
  | .precision => .precision 1 (by decide) .toNearestEven 0
  | .realBall => .realBall sampleFrac sampleFrac (le_refl _) .exact 1 1 (by decide) (by decide)
  | .complexBall =>
    .complexBall sampleFrac sampleFrac sampleFrac sampleFrac (le_refl _) (le_refl _)
      .exact 1 1 (by decide) (by decide)
  | .roundedReal => .roundedReal sampleFrac .toNearestEven 1 (by decide)
  | .assumptionScope => .assumptionScope [] List.Pairwise.nil
  | .term => .structured .term []
  | .divrem => .structured .divrem []
  | .gcdex => .structured .gcdex []
  | .squarefree => .structured .squarefree []
  | .roots => .structured .roots []
  | .rootCount => .structured .rootCount []
  | .functionValue => .structured .functionValue []
  | .factorization => .structured .factorization []
  | .partialFractions => .structured .partialFractions []
  | .rationalFunction => .structured .rationalFunction []
  | .multivariateRing => .structured .multivariateRing []
  | .multivariatePolynomial => .structured .multivariatePolynomial []
  | .multivariateDivision => .structured .multivariateDivision []
  | .multivariateFactorization => .structured .multivariateFactorization []
  | .series => .structured .series []
  | .complexRoots => .structured .complexRoots []
  | .realSet => .structured .realSet []
  | .numberField => .structured .numberField []
  | .fieldElement => .structured .fieldElement []
  | .call => .structured .call []
  | .piecewise => .structured .piecewise []
  | .formalCall => .structured .formalCall []
  | .power => .structured .power []
  | .product => .structured .product []
  | .sum => .structured .sum []
  | .condition => .structured .condition []
  | _ => .number sampleFrac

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
  refine And.intro (by decide) (And.intro (by decide) (And.intro (by decide)
    (And.intro (by decide) (And.intro (by decide) (And.intro ?_ (And.intro part1Value_part_and_tag
      (And.intro (fun k => by cases k <;> decide)
        (And.intro (fun s => by cases s <;> decide)
          (And.intro (fun sk => by cases sk <;> decide)
            (And.intro rfl (And.intro rfl ?_)))))))))))
  { intro k hk
    refine Exists.intro (samplePart1ForKind k) ?_
    cases k <;> first | rfl | (simp [encodingPartOf] at hk) }
  { intro b hb
    dsimp only [Byte] at b hb
    have hvk : ValueKind.ofTag? b = none := by
      cases h : ValueKind.ofTag? b with
      | none => rfl
      | some k => have hr := valueKind_ofTag?_range b k h; dsimp only [Byte] at hr; omega
    have hrs := reservedSlot_ofTag?_none b (by dsimp only [Byte]; omega)
    have hsk := storedKind_ofByte_none b (by dsimp only [Byte]; omega)
    have hsn : Not (b = snapshotFormatByte) := by unfold snapshotFormatByte; omega
    have hes : Not (b = escapeSentinel) := by unfold escapeSentinel; omega
    simp [classifyTopTag, hvk, hrs, hsk, hsn, hes] }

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
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro (fun _ _ _ _ _ => And.intro rfl (And.intro rfl (fun _ _ => rfl))) ?_)))
  { intro b
    have heq : encode (.binary64 b) = version :: 0x4C :: encodeU64BE b.bits := rfl
    exact And.intro (by rw [heq]; simp [encodeU64BE_length]) heq }
  { intro hPos hNeg h
    simp [encode, encodeBody, Part1Value.canonicalize, Part1Value.tag, Part1Value.kind,
      ValueKind.descriptor, encodeU64BE, List.range_succ] at h }
  { intro L bits hlen hlt hexp
    have htag : isPart1DataTag 0x4C = true := by decide
    have hres : ReservedSlot.ofTag? 0x4C = none := rfl
    have hlen' : (encodeU64BE bits).length + 2 <= L.maxInputBytes := by rw [encodeU64BE_length]; exact hlen
    have hnf : isFiniteBinary64Bits bits = false := by unfold isFiniteBinary64Bits; simp [hexp]
    have hdu : decodeU64BE (encodeU64BE bits) = .ok (bits, []) := by
      simpa using decodeU64BE_encode bits [] hlt
    dsimp only [decode, decodeBody, decodeValue]
    rw [need_pos rfl .invalid]; simp only [Except.bind, hres]
    rw [need_pos htag .invalid]
    rw [need_pos hlen' _]; simp only [
      show Not ((0x4C : Nat) = 0x17) by decide, show Not ((0x4C : Nat) = 0x4E) by decide,
      ite_false, ite_true, hdu, hnf, Bool.false_eq_true, dite_false] }
  { intro L bs fl a h
    have hcan := (decode_sound L bs (.algebraic fl a) h).1
    exact And.intro hcan.2 hcan.1 }

end Kalyx.Proofs.Encoding.Tags
