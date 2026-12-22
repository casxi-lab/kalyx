module

public import Kalyx.Spec.Encoding.Context

/-!
# Concrete witnesses for stable value encoding Part 1

Registered Part 1 witness statements pinning exact wire vectors, canonicalization
examples, `binary64` signed-zero and non-finite checks, algebraic isolating-box
invariance, `0x4E` `ErasedPolynomial` zero and constant variable-name costing,
reserved-slot `Unsupported` handling, stored-value verification failure, and
receiving-limit edge cases.
-/

@[expose] public section

namespace Kalyx.Statements.Encoding

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Value (Limits MathState Truth)
open Kalyx.Spec.Encoding

/-! ## Witness constants -/

/-- Exact rational `1/2`. -/
def fracHalf : RawFraction := RawFraction.mk 1 2 (by decide)

/-- Non-canonical rational `2/4` denoting `1/2`. -/
def fracTwoFourths : RawFraction := RawFraction.mk 2 4 (by decide)

/-- Exact rational `0/1`. -/
def fracZero : RawFraction := RawFraction.mk 0 1 (by decide)

/-- Exact rational `3/1`. -/
def fracThree : RawFraction := RawFraction.mk 3 1 (by decide)

/-- Exact rational `-2/1`. -/
def fracNegTwo : RawFraction := RawFraction.mk (-2) 1 (by decide)

/-- Valid identifier `"x"`. -/
def identX : Ident := Ident.mk "x" (by decide)

/-- Valid identifier `"abc"` (3 bytes). -/
def identAbc : Ident := Ident.mk "abc" (by decide)

/-- Finite `binary64` `+0.0` (`0x0000000000000000`). -/
def b64PosZero : FiniteBinary64 := FiniteBinary64.mk 0x0000000000000000 (by decide)

/-- Finite `binary64` `-0.0` (`0x8000000000000000`). -/
def b64NegZero : FiniteBinary64 := FiniteBinary64.mk 0x8000000000000000 (by decide)

/-- Finite `binary64` `1.5` (`0x3ff8000000000000`). -/
def b64OnePointFive : FiniteBinary64 := FiniteBinary64.mk 0x3ff8000000000000 (by decide)

/-- Minimal polynomial `x^2 - 2` for `sqrt(2)`. -/
def minPolySqrt2 : AlgMinPoly :=
  AlgMinPoly.mk 2 (by decide) [(0, fracNegTwo)] (List.pairwise_singleton _ _)
    (fun t ht => by cases ht with | head => decide | tail _ h => cases h)

/-- Zero erased rational polynomial in `"abc"` (`l = 3`). -/
def zeroAbc : Part1Value :=
  .polynomial (.rationals identAbc [] List.Pairwise.nil)

/-- Constant erased rational polynomial `3` in `"abc"` (`l = 3`). -/
def threeAbc : Part1Value :=
  .polynomial (.rationals identAbc [(0, fracThree)] (List.pairwise_singleton _ _))

/-- Generous witness limits (`64` in every field). -/
def witnessLimits : Limits := limitsGenerous 64

/-- The parameter of the witnesses, which accepts every payload and every
algebraic number. -/
def witnessReval : Reval := .permissive

/-! ## Registered witness statements -/

/-- Core codec, `binary64`, algebraic identity, enum table, and `0x4E`
variable-name cost witnesses:
* exact wire vector of `1/2`, canonicalization of `2/4` to `1/2`, and rejection
  of unreduced `2/4` and negative zero `[0x01, 0xFF]`;
* `binary64` (`0x4C`): distinct `+0.0` and `-0.0`, round-trip of `1.5`, and
  rejection of NaN (`0x7ff8000000000000`) and `+inf` (`0x7ff0000000000000`);
* real algebraic (`0x10`): distinct isolating boxes encode identically and
  decode with `isolatingHint = none`;
* `0x4E` `ErasedPolynomial`: `zeroAbc` costs `(1, 7)` (charging `l = 3` for
  zero polynomial) and `threeAbc` costs `(1, 9)` (charging `l = 3` for
  constant polynomial), both round-tripping cleanly;
* concrete code checks across all five 16-code enum tables. -/
def CoreCodecAndErasedPolyCostWitnesses : Prop :=
  encode (.number fracHalf) = [0x01, 0x17, 0x00, 0x01, 0xFF, 0x02, 0xFF] /\
  encode (.number fracTwoFourths) = encode (.number fracHalf) /\
  decode witnessReval witnessLimits [0x01, 0x17, 0x00, 0x01, 0xFF, 0x02, 0xFF] =
    .ok (.number fracHalf) /\
  decode witnessReval witnessLimits [0x01, 0x17, 0x00, 0x02, 0xFF, 0x04, 0xFF] = .error .invalid /\
  decode witnessReval witnessLimits [0x01, 0x17, 0x01, 0xFF, 0x01, 0xFF] = .error .invalid /\
  encode (.binary64 b64PosZero) = [0x01, 0x4C, 0, 0, 0, 0, 0, 0, 0, 0] /\
  encode (.binary64 b64NegZero) = [0x01, 0x4C, 0x80, 0, 0, 0, 0, 0, 0, 0] /\
  decode witnessReval witnessLimits (encode (.binary64 b64OnePointFive)) =
    .ok (.binary64 b64OnePointFive) /\
  decode witnessReval witnessLimits [0x01, 0x4C, 0x7F, 0xF8, 0, 0, 0, 0, 0, 0] = .error .invalid /\
  decode witnessReval witnessLimits [0x01, 0x4C, 0x7F, 0xF0, 0, 0, 0, 0, 0, 0] = .error .invalid /\
  (let box1 := IsolatingBox.mk fracZero fracThree fracZero fracZero
   let box2 := IsolatingBox.mk fracHalf fracThree fracZero fracZero
   let a1 := Part1Value.algebraic .realAlgebraic (AlgNumber.mk minPolySqrt2 1 (some box1))
   let a2 := Part1Value.algebraic .realAlgebraic (AlgNumber.mk minPolySqrt2 1 (some box2))
   let ac := Part1Value.algebraic .realAlgebraic (AlgNumber.mk minPolySqrt2 1 none)
   encode a1 = encode a2 /\ decode witnessReval witnessLimits (encode a1) = .ok ac) /\
  zeroAbc.cost witnessReval = Storage.mk 1 7 /\
  threeAbc.cost witnessReval = Storage.mk 1 9 /\
  decode witnessReval witnessLimits (encode zeroAbc) = .ok zeroAbc /\
  decode witnessReval witnessLimits (encode threeAbc) = .ok threeAbc /\
  decodeMathStateByte 0x03 = .ok .undecided /\
  decodeTruthByte 0x12 = .ok .unknown /\
  decodeEvidenceByte 0x20 = .ok .proved /\
  decodeCompletenessByte 0x31 = .ok .partialWithResidual /\
  decodeGuaranteeByte 0x41 = .ok .certified /\
  decodeMathStateByte 0x10 = .error .invalid /\
  decodeTruthByte 0x00 = .error .invalid

/-- Rejection, reserved-slot, stored-value, and limit-edge witnesses:
* reserved slots `0xC0..=0xC3` fail with `unsupported` even under zero limits;
* unassigned `0xC4`, deferred snapshot `0xE0`, escape `0xFF`, and wrong
  version `0x02` fail with `invalid`;
* stored `Data` (`0xD0`), `VerifiableResult` (`0xD1` passing and failing with
  `unverified`), `ExpensiveResult` (`0xD2` ignoring a false verifier), and
  cross-format rejection between `decode` and `decodeStored`;
* exact vs one-below limit boundaries for `inputBytes`, `nodes`,
  `storageBytes`, and `integerBits`. -/
def RejectionStoredAndLimitEdgeWitnesses : Prop :=
  decode witnessReval (limitsGenerous 0) [0x01, 0xC0] = .error .unsupported /\
  decode witnessReval (limitsGenerous 0) [0x01, 0xC1] = .error .unsupported /\
  decode witnessReval (limitsGenerous 0) [0x01, 0xC2] = .error .unsupported /\
  decode witnessReval (limitsGenerous 0) [0x01, 0xC3] = .error .unsupported /\
  decode witnessReval witnessLimits [0x01, 0xC4] = .error .invalid /\
  decode witnessReval witnessLimits [0x01, 0xE0] = .error .invalid /\
  decode witnessReval witnessLimits [0x01, 0xFF] = .error .invalid /\
  decode witnessReval witnessLimits [0x02, 0x17, 0x00, 0x01, 0xFF, 0x02, 0xFF] = .error .invalid /\
  decodeStored witnessReval witnessLimits (fun _ => false)
    (encodeStored (Stored.mk .data (.number fracHalf))) =
    .ok (Stored.mk .data (.number fracHalf)) /\
  decodeStored witnessReval witnessLimits (fun _ => true)
    (encodeStored (Stored.mk .verifiable (.number fracHalf))) =
    .ok (Stored.mk .verifiable (.number fracHalf)) /\
  decodeStored witnessReval witnessLimits (fun _ => false)
    (encodeStored (Stored.mk .verifiable (.number fracHalf))) = .error .unverified /\
  decodeStored witnessReval witnessLimits (fun _ => false)
    (encodeStored (Stored.mk .expensive (.number fracHalf))) =
    .ok (Stored.mk .expensive (.number fracHalf)) /\
  decode witnessReval witnessLimits (encodeStored (Stored.mk .data (.number fracHalf))) =
    .error .invalid /\
  decodeStored witnessReval witnessLimits (fun _ => true) (encode (.number fracHalf)) =
    .error .invalid /\
  decode witnessReval { witnessLimits with maxInputBytes := 7 } (encode (.number fracHalf)) =
    .ok (.number fracHalf) /\
  decode witnessReval { witnessLimits with maxInputBytes := 6 } (encode (.number fracHalf)) =
    .error (.resourceLimit .inputBytes) /\
  decode witnessReval { witnessLimits with maxStorageBytes := 7 } (encode zeroAbc) = .ok zeroAbc /\
  decode witnessReval { witnessLimits with maxStorageBytes := 6 } (encode zeroAbc) =
    .error (.resourceLimit .storageBytes) /\
  decode witnessReval { witnessLimits with maxNodes := 1, maxStorageBytes := 4 } (encode zeroAbc) =
    .error (.resourceLimit .storageBytes) /\
  decode witnessReval { witnessLimits with maxNodes := 0, maxStorageBytes := 0 } (encode zeroAbc) =
    .error (.resourceLimit .nodes) /\
  decode witnessReval { witnessLimits with maxIntegerBits := 1 } (encode (.number fracHalf)) =
    .error (.resourceLimit .integerBits)

end Kalyx.Statements.Encoding

end
