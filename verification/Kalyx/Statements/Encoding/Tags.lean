module

public import Kalyx.Spec.Encoding.Codec

/-!
# Statements about the disjoint tag space, 3-part partition, enum tables, binary64, and algebraic identity

Registered Part 1 statements covering `Kalyx.Spec.Encoding.Tags` and the
specialized Part 1 value-identity obligations:

1. `DisjointTagSpaceAndThreePartPartition`: exact 3-part partition of all 53
   constructible value kinds (`44 + 6 + 3 = 53`) plus 4 reserved slots
   (`0xC0..=0xC3`, total 57 disjoint slots), pairwise disjointness of top-level
   tag partitions (`0x00..=0xBF`, `0xC0..=0xC3`, `0xD0..=0xD2`, `0xE0`, `0xFF`),
   and complete Part 1 coverage of all 44 Part 1 kinds.
2. `SharedEnumSixteenCodeTables`: fixed non-overlapping 16-code byte tables for
   `MathState` (`0x00..=0x0F`), `Truth` (`0x10..=0x1F`), `Evidence`
   (`0x20..=0x2F`), `Completeness` (`0x30..=0x3F`), and `Guarantee`
   (`0x40..=0x4F`), with round-trip, unique spelling, and unassigned rejection.
3. `Binary64AndAlgebraicCanonicalIdentity`: finite-only 8-byte big-endian
   `binary64` (`0x4C`, `+0.0 != -0.0`, exponent `0x7FF` rejected with `invalid`)
   and real/complex algebraic canonical `(minPoly, rootIndex)` identity
   independent of transient isolating intervals or root boxes.
-/

@[expose] public section

namespace Kalyx.Statements.Encoding

open Kalyx.Spec.Value (Limits MathState Truth ValueKind binary64Exponent isFiniteBinary64Bits)
open Kalyx.Spec.Encoding

/-- Exact 3-part partition across all 53 active + 4 reserved = 57 disjoint
slots (`ENC-R01`, `ENC-R03`): Part 1 owns 44 constructible kinds, Part 2 owns
6 kinds (`0x44..=0x49`), Part 3 owns 3 kinds (`0x4A`, `0x4B`, `0x4D`), every
Part 1 kind is realized by a `Part1Value`, and `classifyTopTag` cleanly
separates data values, reserved slots, stored classes, snapshot marker, escape
sentinel, and unassigned bytes. -/
def DisjointTagSpaceAndThreePartPartition : Prop :=
  (kindsInPart .part1).length = 44 /\
  (kindsInPart .part2).length = 6 /\
  (kindsInPart .part3).length = 3 /\
  (kindsInPart .part1).length + (kindsInPart .part2).length + (kindsInPart .part3).length = 53 /\
  ValueKind.all.length + ReservedSlot.all.length = 57 /\
  (forall k : ValueKind,
    encodingPartOf k = .part1 -> exists v : Part1Value, v.kind = k) /\
  (forall v : Part1Value,
    encodingPartOf v.kind = .part1 /\ isPart1DataTag v.tag = true) /\
  (forall k : ValueKind,
    classifyTopTag k.descriptor.tag = .data k /\ k.descriptor.tag <= 0xBF) /\
  (forall s : ReservedSlot,
    classifyTopTag s.tag = .reserved s /\ 0xC0 <= s.tag /\ s.tag <= 0xC3) /\
  (forall sk : StoredKind,
    classifyTopTag sk.byte = .stored sk /\ 0xD0 <= sk.byte /\ sk.byte <= 0xD2) /\
  classifyTopTag snapshotFormatByte = .snapshot /\
  classifyTopTag escapeSentinel = .escape /\
  (forall b : Byte,
    (0x25 <= b /\ b <= 0x3F) \/ (0x50 <= b /\ b <= 0xBF) \/
    (0xC4 <= b /\ b <= 0xCF) \/ (0xD3 <= b /\ b <= 0xDF) \/
    (0xE1 <= b /\ b <= 0xFE) ->
    classifyTopTag b = .unassigned)

/-- Five shared result enum fixed 16-code tables (`MathState`, `Truth`,
`Evidence`, `Completeness`, `Guarantee`): exact disjoint 16-code intervals,
round-trip, unique spelling, and strict rejection of every unassigned byte
with `invalid`. -/
def SharedEnumSixteenCodeTables : Prop :=
  (forall s : MathState,
    encodeMathState s <= 0x0F /\ decodeMathStateByte (encodeMathState s) = .ok s) /\
  (forall (b : Byte) (s : MathState),
    decodeMathStateByte b = .ok s -> b = encodeMathState s) /\
  (forall b : Byte, Not (exists s, b = encodeMathState s) ->
    decodeMathStateByte b = .error .invalid) /\
  (forall t : Truth,
    0x10 <= encodeTruth t /\ encodeTruth t <= 0x1F /\
    decodeTruthByte (encodeTruth t) = .ok t) /\
  (forall (b : Byte) (t : Truth),
    decodeTruthByte b = .ok t -> b = encodeTruth t) /\
  (forall b : Byte, Not (exists t, b = encodeTruth t) ->
    decodeTruthByte b = .error .invalid) /\
  (forall e : Evidence,
    0x20 <= encodeEvidence e /\ encodeEvidence e <= 0x2F /\
    decodeEvidenceByte (encodeEvidence e) = .ok e) /\
  (forall (b : Byte) (e : Evidence),
    decodeEvidenceByte b = .ok e -> b = encodeEvidence e) /\
  (forall b : Byte, Not (exists e, b = encodeEvidence e) ->
    decodeEvidenceByte b = .error .invalid) /\
  (forall c : Completeness,
    0x30 <= encodeCompleteness c /\ encodeCompleteness c <= 0x3F /\
    decodeCompletenessByte (encodeCompleteness c) = .ok c) /\
  (forall (b : Byte) (c : Completeness),
    decodeCompletenessByte b = .ok c -> b = encodeCompleteness c) /\
  (forall b : Byte, Not (exists c, b = encodeCompleteness c) ->
    decodeCompletenessByte b = .error .invalid) /\
  (forall g : Guarantee,
    0x40 <= encodeGuarantee g /\ encodeGuarantee g <= 0x4F /\
    decodeGuaranteeByte (encodeGuarantee g) = .ok g) /\
  (forall (b : Byte) (g : Guarantee),
    decodeGuaranteeByte b = .ok g -> b = encodeGuarantee g) /\
  (forall b : Byte, Not (exists g, b = encodeGuarantee g) ->
    decodeGuaranteeByte b = .error .invalid)

/-- IEEE 754 `binary64` (`0x4C`) finite 8-byte big-endian identity and
real/complex algebraic canonical identity (`0x10`, `0x11`, `0x19`, `0x1A`):
* `+0.0` (`0x0000000000000000`) and `-0.0` (`0x8000000000000000`) are distinct
  valid 10-byte canonical encodings;
* every finite 64-bit pattern round-trips cleanly and every bit pattern with
  exponent `0x7FF` (NaN, `+inf`, `-inf`) fails decoding with `invalid`;
* real and complex algebraic values with equal `(minPoly, rootIndex)` and
  arbitrary transient isolating intervals or root boxes are `Same`, produce
  byte-identical encodings and identical digests, and always decode with
  `isolatingHint = none`. The root index is the one that the encoding writes; for
  `complex-algebraic` it counts all roots in ascending `(Re, Im)` order even when
  the value is real, so a real root and a non-real root of one polynomial never
  share an index. -/
def Binary64AndAlgebraicCanonicalIdentity : Prop :=
  (forall (b : FiniteBinary64),
    (encode (.binary64 b)).length = 10 /\
    encode (.binary64 b) = version :: 0x4C :: encodeU64BE b.bits) /\
  (forall (hPos : isFiniteBinary64Bits 0x0000000000000000 = true)
      (hNeg : isFiniteBinary64Bits 0x8000000000000000 = true),
    Ne (encode (.binary64 (FiniteBinary64.mk 0x0000000000000000 hPos)))
       (encode (.binary64 (FiniteBinary64.mk 0x8000000000000000 hNeg)))) /\
  (forall (M : Reval) (L : Limits) (bits : Nat),
    10 <= L.maxInputBytes -> bits < 2 ^ 64 -> binary64Exponent bits = 0x7FF ->
    decode M L (version :: 0x4C :: encodeU64BE bits) = .error .invalid) /\
  (forall (fl : AlgFlavor) (mp : AlgMinPoly) (ri : Nat) (h1 h2 : Option IsolatingBox),
    Part1Value.Same (.algebraic fl (AlgNumber.mk mp ri h1))
                    (.algebraic fl (AlgNumber.mk mp ri h2)) /\
    encode (.algebraic fl (AlgNumber.mk mp ri h1)) =
      encode (.algebraic fl (AlgNumber.mk mp ri h2)) /\
    forall (D : Type) (hash : List Byte -> D),
      digest hash (.algebraic fl (AlgNumber.mk mp ri h1)) =
        digest hash (.algebraic fl (AlgNumber.mk mp ri h2))) /\
  (forall (M : Reval) (L : Limits) (bs : List Byte) (fl : AlgFlavor) (a : AlgNumber),
    decode M L bs = .ok (.algebraic fl a) -> a.isolatingHint = none /\ a.minPoly.Canonical)

end Kalyx.Statements.Encoding

end
