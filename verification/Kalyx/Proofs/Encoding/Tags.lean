module

public import Kalyx.Statements.Encoding.Tags
import Kalyx.Proofs.Encoding.Primitives
import Kalyx.Proofs.Encoding.Values
import Kalyx.Proofs.Encoding.RoundTrip
import Kalyx.Proofs.Encoding.Fields
import Mathlib.Util.CountHeartbeats

/-!
# Stable value encoding Part 1: proofs for tags, enums, binary64, and algebraic identity

Proves `DisjointTagSpaceAndThreePartPartition`, `SharedEnumSixteenCodeTables`, and
`Binary64AndAlgebraicCanonicalIdentity` of `Kalyx.Statements.Encoding.Tags`.
-/

namespace Kalyx.Proofs.Encoding.Tags

open Kalyx.Spec.Value (ValueKind isFiniteBinary64Bits)
open Kalyx.Spec.Encoding
open Kalyx.Statements.Encoding
open Kalyx.Proofs.Encoding.Primitives
open Kalyx.Proofs.Encoding.Values
open Kalyx.Proofs.Encoding.RoundTrip
open Kalyx.Proofs.Encoding.Fields

/-! ## Tag classification and Part 1 coverage helpers -/

private def sampleFrac : RawFraction := RawFraction.mk 0 1 (by decide)
private def sampleIdent : Ident := Ident.mk "x" (by decide)
private def sampleB64 : FiniteBinary64 := FiniteBinary64.mk 0 (by decide)
private def sampleMinPoly : AlgMinPoly :=
  AlgMinPoly.mk 1 (by decide) [] List.Pairwise.nil (fun _ h => by cases h)
private def sampleAlg : AlgNumber := AlgNumber.mk sampleMinPoly 0 none

/-- One value of every Part 1 kind. -/
private def samplesPart1 : List Part1Value :=
  [ .number sampleFrac, .polynomial (.rationals sampleIdent [] List.Pairwise.nil),
    .binary64 sampleB64, .algebraic .realAlgebraic sampleAlg,
    .algebraic .complexAlgebraic sampleAlg, .algebraic .algebraicConstant sampleAlg,
    .algebraic .complexAlgebraicConstant sampleAlg, .symbol sampleIdent, .constant .pi,
    .truth .false, .evidence .proved, .query .false .proved [], .relation .complete [],
    .precision 1 (by decide) .toNearestEven sampleFrac sampleFrac 0 0 0,
    .realBall sampleFrac sampleFrac (le_refl _) .exact 1 1 1 (by decide) (by decide) .ball,
    .complexBall sampleFrac sampleFrac sampleFrac sampleFrac (le_refl _) (le_refl _)
      .exact 1 1 1 1 (by decide) (by decide) .ball,
    .roundedReal sampleFrac .toNearestEven 1 (by decide) .eq,
    .assumptionScope [] List.Pairwise.nil ] ++
  StructuredKind.all.map fun sk => .structured sk []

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
    have hm : Membership.mem (samplesPart1.map Part1Value.kind) k := by
      cases k <;> first | decide | (simp [encodingPartOf] at hk)
    exact Exists.elim (List.mem_map.mp hm) fun v hv => Exists.intro v hv.2 }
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
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro
    (fun _ _ _ _ _ => And.intro rfl (And.intro rfl (fun _ _ => rfl))) ?_)))
  { intro b
    have heq : encode (.binary64 b) = version :: 0x4C :: encodeU64BE b.bits := rfl
    exact And.intro (by rw [heq]; simp [encodeU64BE_length]) heq }
  { intro hPos hNeg h
    simp [encode, encodeBody, Part1Value.canonicalize, Part1Value.tag, Part1Value.kind,
      ValueKind.descriptor, encodeU64BE, List.range_succ] at h }
  { intro M L bits hlen hlt hexp
    have htag : isPart1DataTag 0x4C = true := by decide
    have hres : ReservedSlot.ofTag? 0x4C = none := rfl
    have hlen' : (encodeU64BE bits).length + 2 <= L.maxInputBytes := by
      rw [encodeU64BE_length]; exact hlen
    have hnf : isFiniteBinary64Bits bits = false := by unfold isFiniteBinary64Bits; simp [hexp]
    have hdu : decodeU64BE (encodeU64BE bits) = .ok (bits, []) := by
      simpa using decodeU64BE_encode bits [] hlt
    have hread (W : WireLimits) (n : Nat) :
        readFields W n 0x4C (encodeU64BE bits) = .error .invalid := by
      simp [readFields, hdu, ok_bind, hnf]
    simp [decode, decodeBody, decodeValue, need, Except.bind, hres, htag, hlen', hread] }
  { intro M L bs fl a h
    have hcan := (decode_sound M L bs (.algebraic fl a) h).1
    exact And.intro hcan.2 hcan.1 }

end Kalyx.Proofs.Encoding.Tags
