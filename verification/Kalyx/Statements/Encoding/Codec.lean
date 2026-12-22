module

public import Kalyx.Spec.Encoding.Context

/-!
# Statements about the Part 1 codec, costs, stored values, monotonicity, and context forms

Registered Part 1 statements covering `Kalyx.Spec.Encoding.Values`,
`Kalyx.Spec.Encoding.Codec`, and `Kalyx.Spec.Encoding.Context`:

1. `CanonicalizationAndErasedPolyCost`: canonicalization idempotence and
   completeness, `Part1Value.Same` equivalence laws, cost positivity, and
   `0x4E` `ErasedPolynomial` variable-name costing for BOTH zero and constant
   polynomials (preserving `var.bytes.length <= cost.bytes` across all five
   base scalar rings).
2. `DataValueRoundTripAndSoundness`: total canonical encoding byte bounds,
   round-trip (`decode (encode v) = .ok v`), canonicalization before encoding,
   and unique-spelling soundness (`ENC-R02`, `ENC-R04`, `ENC-R05`).
3. `DataValueInjectivityAndDigests`: injectivity of `encode` on canonical
   values, exact sameness equivalence, and parameterized content-digest
   invariance (`ENC-R02`, `ENC-R09`, without proving collision resistance).
4. `StrictRejectionAndReservedSlots`: strict rejection of empty input, bad
   version bytes, truncated payloads, trailing bytes, unknown/non-Part-1 tags,
   and `FaultKind::Unsupported` for the 4 reserved slots `0xC0..=0xC3`
   (`ENC-R03`, `ENC-R06`, `ENC-R12`).
5. `StoredValueCodecAndVerification`: stored-value class framing (`0xD0..=0xD2`),
   disjointness from data-value encoding, round-trip, unique spelling, and
   receiver re-verification (`VerificationFailure` on `VerifiableResult` alone,
   `ENC-R08`).
6. `LimitMonotonicity`: monotonicity of `decode` and `decodeStored` outcomes
   under `LimitsLe L L'` (`ENC-R07`, `ENC-R12`).
7. `ContextAccountedEntryPoints`: context-taking encoders and decoders
   (`encodeIn`, `encodeStoredIn`, `decodeIn`, `decodeStoredIn`), `Valid`
   preservation, `maxWork`-independence, and checked-encoder round-trips
   (`ENC-R11`).
-/

@[expose] public section

namespace Kalyx.Statements.Encoding

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Value (Limits storageAdd)
open Kalyx.Spec.Encoding

/-- Canonicalization and `0x4E` `ErasedPolynomial` variable-name cost laws
(`ENC-R02`, `ENC-R07`):
* `Part1Value.canonicalize` always yields a canonical value, is idempotent,
  fixes every canonical value, and preserves `kind` and `tag`;
* `Part1Value.Same` is reflexive, symmetric, and transitive;
* every Part 1 value has positive cost (`1 <= nodes`, `4 <= bytes`);
* for `0x4E` `ErasedPolynomial`, BOTH zero polynomials and constant polynomials
  charge the variable name byte length `l` plus the parent ring header, so
  `p.var.bytes.length <= p.cost.bytes` holds unconditionally across all five
  base scalar rings. -/
def CanonicalizationAndErasedPolyCost : Prop :=
  (forall v : Part1Value,
    v.canonicalize.Canonical /\
    v.canonicalize.canonicalize = v.canonicalize /\
    v.canonicalize.kind = v.kind /\
    v.canonicalize.tag = v.tag /\
    (v.Canonical -> v.canonicalize = v)) /\
  (forall v : Part1Value, v.Same v) /\
  (forall v w : Part1Value, v.Same w -> w.Same v) /\
  (forall u v w : Part1Value, u.Same v -> v.Same w -> u.Same w) /\
  (forall v : Part1Value, 1 <= v.cost.nodes /\ 4 <= v.cost.bytes) /\
  (forall (x : Ident),
    (ErasedPoly.rationals x [] List.Pairwise.nil).cost =
      Storage.mk 2 (8 + x.bytes.length)) /\
  (forall (x : Ident) (f : RawFraction),
    (ErasedPoly.rationals x [(0, f)] (List.pairwise_singleton _ _)).cost =
      Storage.mk 2 (4 + ratBytes f + x.bytes.length)) /\
  (forall (p : ErasedPoly),
    2 <= p.cost.nodes /\ p.var.bytes.length <= p.cost.bytes)

/-- Data-value round-trip, over-limit rejection, and unique-spelling soundness
(`ENC-R02`, `ENC-R04`, `ENC-R05`, `ENC-R07`): `encode` emits only bytes
`< 256`, every canonical value fitting `L` round-trips through `decode L`,
encoding canonicalizes non-canonical inputs first, any canonical encoding
exceeding `L` fails with `ResourceLimit` (never `invalid` or `unsupported`),
and every accepted byte string equals `encode v` byte for byte. -/
def DataValueRoundTripAndSoundness : Prop :=
  (forall (v : Part1Value) (b : Byte), List.Mem b (encode v) -> b < 256) /\
  (forall (L : Limits) (v : Part1Value),
    v.Canonical -> Fits L v -> decode L (encode v) = .ok v) /\
  (forall (L : Limits) (v : Part1Value),
    Fits L v.canonicalize -> decode L (encode v) = .ok v.canonicalize) /\
  (forall (L : Limits) (v : Part1Value),
    Not (Fits L v.canonicalize) -> isResourceLimitDec (decode L (encode v))) /\
  (forall (L : Limits) (bs : List Byte) (v : Part1Value),
    decode L bs = .ok v -> v.Canonical /\ Fits L v /\ bs = encode v) /\
  (forall (L : Limits) (bs : List Byte) (v : Part1Value),
    decode L bs = .ok v <-> v.Canonical /\ Fits L v /\ bs = encode v)

/-- Encoding injectivity and parameterized content digests (`ENC-R02`,
`ENC-R09`): two Part 1 values have equal encodings iff they are `Same`,
`encode` is injective on canonical values, and for any digest function `hash`,
`Same` values share identical digests and decoding preserves the digest. -/
def DataValueInjectivityAndDigests : Prop :=
  (forall v w : Part1Value, encode v = encode w <-> v.Same w) /\
  (forall v w : Part1Value, v.Canonical -> w.Canonical -> encode v = encode w -> v = w) /\
  (forall (D : Type) (hash : List Byte -> D) (v w : Part1Value),
    v.Same w -> digest hash v = digest hash w) /\
  (forall (D : Type) (hash : List Byte -> D) (L : Limits) (bs : List Byte) (v : Part1Value),
    decode L bs = .ok v -> digest hash v = hash bs)

/-- Strict rejection and reserved-slot handling (`ENC-R03`, `ENC-R06`,
`ENC-R12`):
* empty input, truncated 1-byte input, and version bytes `!= 0x01` fail with
  `invalid` under all limits;
* the four reserved slots `0xC0..=0xC3` fail with `unsupported` under all
  limits, regardless of trailing bytes;
* non-Part-1 tags outside `0xC0..=0xC3` (including `0xC4..=0xCF`, `0xD0..=0xD2`,
  `0xE0`, `0xFF`) fail with `invalid` under all limits;
* trailing bytes after any canonical encoding fail with `invalid` once the
  input length fits `maxInputBytes`;
* input exceeding `maxInputBytes` on an active Part 1 tag fails with
  `ResourceLimit(InputBytes)`;
* `decode` never reports `unverified`. -/
def StrictRejectionAndReservedSlots : Prop :=
  (forall L : Limits, decode L [] = .error .invalid) /\
  (forall (L : Limits) (b : Byte), decode L [b] = .error .invalid) /\
  (forall (L : Limits) (b : Byte) (rest : List Byte),
    Ne b version -> decode L (b :: rest) = .error .invalid) /\
  (forall (L : Limits) (s : ReservedSlot) (rest : List Byte),
    decode L (version :: s.tag :: rest) = .error .unsupported) /\
  (forall (L : Limits) (t : Byte) (rest : List Byte),
    ReservedSlot.ofTag? t = none -> isPart1DataTag t = false ->
    decode L (version :: t :: rest) = .error .invalid) /\
  (forall (L : Limits) (v : Part1Value) (b : Byte) (rest : List Byte),
    v.Canonical -> v.FitsBody L -> (encode v).length + rest.length + 1 <= L.maxInputBytes ->
    decode L (encode v ++ b :: rest) = .error .invalid) /\
  (forall (L : Limits) (t : Byte) (rest : List Byte),
    isPart1DataTag t = true -> L.maxInputBytes < rest.length + 2 ->
    decode L (version :: t :: rest) = .error (.resourceLimit .inputBytes)) /\
  (forall (L : Limits) (bs : List Byte), Ne (decode L bs) (.error .unverified))

/-- Stored-value codec and receiver re-verification (`ENC-R03`, `ENC-R08`):
`0xD0..=0xD2` round-trip and disjointness from data values, sameness
equivalence, round-trip and unique-spelling soundness, `VerificationFailure`
(`unverified`) strictly on failed `VerifiableResult` verification, verifier
independence for `Data` and `ExpensiveResult`, and `unsupported` on reserved
payload tags `0xC0..=0xC3`. -/
def StoredValueCodecAndVerification : Prop :=
  (forall k : StoredKind, StoredKind.ofByte k.byte = some k) /\
  (forall (b : Byte) (k : StoredKind), StoredKind.ofByte b = some k -> b = k.byte) /\
  (forall s t : Stored, encodeStored s = encodeStored t <-> s.Same t) /\
  (forall (L : Limits) (s : Stored), decode L (encodeStored s) = .error .invalid) /\
  (forall (L : Limits) (verify : Part1Value -> Bool) (v : Part1Value),
    decodeStored L verify (encode v) = .error .invalid) /\
  (forall (L : Limits) (verify : Part1Value -> Bool) (s : Stored),
    s.payload.Canonical -> StoredFits L s ->
    (s.kind = .verifiable -> verify s.payload = true) ->
    decodeStored L verify (encodeStored s) = .ok s) /\
  (forall (L : Limits) (verify : Part1Value -> Bool) (v : Part1Value),
    v.Canonical -> StoredFits L (Stored.mk .verifiable v) -> verify v = false ->
    decodeStored L verify (encodeStored (Stored.mk .verifiable v)) = .error .unverified) /\
  (forall (L : Limits) (verify : Part1Value -> Bool) (s : Stored),
    Not (StoredFits L (Stored.mk s.kind s.payload.canonicalize)) ->
    isResourceLimitDec (decodeStored L verify (encodeStored s))) /\
  (forall (L : Limits) (verify : Part1Value -> Bool) (bs : List Byte) (s : Stored),
    decodeStored L verify bs = .ok s ->
      s.payload.Canonical /\ StoredFits L s /\
      (s.kind = .verifiable -> verify s.payload = true) /\
      bs = encodeStored s) /\
  (forall (L : Limits) (v1 v2 : Part1Value -> Bool) (s : Stored),
    Ne s.kind .verifiable ->
    decodeStored L v1 (encodeStored s) = decodeStored L v2 (encodeStored s)) /\
  (forall (L : Limits) (verify : Part1Value -> Bool) (k : StoredKind)
      (r : ReservedSlot) (rest : List Byte),
    decodeStored L verify (version :: k.byte :: r.tag :: rest) = .error .unsupported)

/-- Receiving-limit monotonicity (`ENC-R07`, `ENC-R12`): under `LimitsLe L L'`,
every non-`ResourceLimit` outcome (`ok`, `invalid`, `unverified`,
`unsupported`) of `decode` and `decodeStored` stays identical under `L'`, and
conversely any `ResourceLimit` outcome under `L'` remains `ResourceLimit`
under `L`. -/
def LimitMonotonicity : Prop :=
  forall (L L' : Limits), LimitsLe L L' ->
    (forall (bs : List Byte),
      (forall v, decode L bs = .ok v -> decode L' bs = .ok v) /\
      (decode L bs = .error .invalid -> decode L' bs = .error .invalid) /\
      (decode L bs = .error .unsupported -> decode L' bs = .error .unsupported) /\
      (isResourceLimitDec (decode L' bs) -> isResourceLimitDec (decode L bs))) /\
    (forall (verify : Part1Value -> Bool) (bs : List Byte),
      (forall s, decodeStored L verify bs = .ok s -> decodeStored L' verify bs = .ok s) /\
      (decodeStored L verify bs = .error .invalid -> decodeStored L' verify bs = .error .invalid) /\
      (decodeStored L verify bs = .error .unverified ->
        decodeStored L' verify bs = .error .unverified) /\
      (decodeStored L verify bs = .error .unsupported ->
        decodeStored L' verify bs = .error .unsupported) /\
      (isResourceLimitDec (decodeStored L' verify bs) ->
        isResourceLimitDec (decodeStored L verify bs)))

/-- Context-accounted encoding and decoding entry points (`ENC-R11`):
`chargeMany` preserves `CoreState.Valid` and `limits`, `runIn` propagates
context failures before pure outcomes and behaves deterministically under
`quietObs`, `encodeIn`/`encodeStoredIn`/`decodeIn`/`decodeStoredIn` are
independent of `maxWork` once work suffices, and checked encoders round-trip
with the pure decoders. -/
def ContextAccountedEntryPoints : Prop :=
  (forall (s : Kalyx.Spec.Context.CoreState)
      (steps : List (Prod Nat Kalyx.Spec.Context.Observations)),
    s.Valid ->
    (chargeMany s steps).2.Valid /\ (chargeMany s steps).2.limits = s.limits) /\
  (forall (A : Type) (s : Kalyx.Spec.Context.CoreState) (amounts : List Nat)
      (obs : Nat -> Kalyx.Spec.Context.Observations) (r : Dec A)
      (f : Kalyx.Spec.Context.Failure) (s' : Kalyx.Spec.Context.CoreState),
    chargeMany s (withObs amounts obs) = (some f, s') ->
    runIn s amounts obs r = (.contextFailure f, s')) /\
  (forall (A : Type) (s : Kalyx.Spec.Context.CoreState) (amounts : List Nat) (r : Dec A),
    s.Valid -> s.hasDeadline = false ->
    s.work + amounts.sum <= s.limits.maxWork ->
    (runIn s amounts (fun _ => quietObs) r).1 = EncOutcome.ofDec r /\
    (runIn s amounts (fun _ => quietObs) r).2.work = s.work + amounts.sum) /\
  (forall (sig : Schedule Part1Value) (s : Kalyx.Spec.Context.CoreState)
      (w : Nat) (v : Part1Value),
    s.Valid -> s.hasDeadline = false -> w <= Kalyx.Spec.Context.counterMax ->
    let L := contextLimitsToValue s.limits
    s.work + (sig.amounts L v).sum <= min s.limits.maxWork w ->
    (encodeIn sig s (fun _ => quietObs) v).1 =
      (encodeIn sig (s.withBudget w) (fun _ => quietObs) v).1) /\
  (forall (sig : Schedule Stored) (s : Kalyx.Spec.Context.CoreState)
      (w : Nat) (x : Stored),
    s.Valid -> s.hasDeadline = false -> w <= Kalyx.Spec.Context.counterMax ->
    let L := contextLimitsToValue s.limits
    s.work + (sig.amounts L x).sum <= min s.limits.maxWork w ->
    (encodeStoredIn sig s (fun _ => quietObs) x).1 =
      (encodeStoredIn sig (s.withBudget w) (fun _ => quietObs) x).1) /\
  (forall (sig : Schedule (List Byte)) (s : Kalyx.Spec.Context.CoreState)
      (w : Nat) (bs : List Byte),
    s.Valid -> s.hasDeadline = false -> w <= Kalyx.Spec.Context.counterMax ->
    let L := contextLimitsToValue s.limits
    s.work + (sig.amounts L bs).sum <= min s.limits.maxWork w ->
    (decodeIn sig s (fun _ => quietObs) bs).1 =
      (decodeIn sig (s.withBudget w) (fun _ => quietObs) bs).1) /\
  (forall (sig : Schedule (List Byte)) (s : Kalyx.Spec.Context.CoreState)
      (w : Nat) (verify : Part1Value -> Bool) (bs : List Byte),
    s.Valid -> s.hasDeadline = false -> w <= Kalyx.Spec.Context.counterMax ->
    let L := contextLimitsToValue s.limits
    s.work + (sig.amounts L bs).sum <= min s.limits.maxWork w ->
    (decodeStoredIn sig s (fun _ => quietObs) verify bs).1 =
      (decodeStoredIn sig (s.withBudget w) (fun _ => quietObs) verify bs).1) /\
  (forall (L : Limits) (v : Part1Value) (bs : List Byte),
    encodeChecked L v = .ok bs -> bs.length <= L.maxInputBytes ->
    decode L bs = .ok v.canonicalize) /\
  (forall (L : Limits) (verify : Part1Value -> Bool) (s : Stored) (bs : List Byte),
    encodeStoredChecked L s = .ok bs -> bs.length <= L.maxInputBytes ->
    (s.kind = .verifiable -> verify s.payload.canonicalize = true) ->
    decodeStored L verify bs = .ok (Stored.mk s.kind s.payload.canonicalize))

end Kalyx.Statements.Encoding

end
