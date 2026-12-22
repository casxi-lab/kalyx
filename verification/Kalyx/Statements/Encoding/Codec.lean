module

public import Kalyx.Spec.Encoding.Context

/-!
# Statements about the Part 1 codec, costs, stored values, monotonicity, and context forms

Registered Part 1 statements covering `Kalyx.Spec.Encoding.Values`,
`Kalyx.Spec.Encoding.Acceptance`, `Kalyx.Spec.Encoding.Codec`, and
`Kalyx.Spec.Encoding.Context`. Every statement that decodes or charges holds for
each `Reval`, the parameter for the parts outside this specification:

1. `CanonicalizationAndErasedPolyCost`: canonicalization idempotence and
   completeness, `Part1Value.Same` equivalence laws, cost positivity, and
   `0x4E` `ErasedPolynomial` variable-name costing for BOTH zero and constant
   polynomials (preserving `var.bytes.length <= cost.bytes` across all five
   base scalar rings).
2. `DataValueRoundTripAndSoundness`: total canonical encoding byte bounds,
   round-trip (`decode (encode v) = .ok v`) of every value that the library can
   hold, canonicalization before encoding, rejection of a value over the limits
   or outside the acceptance domain, and unique-spelling soundness (`ENC-R02`,
   `ENC-R04`, `ENC-R05`, `ENC-R06`).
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
   preservation, `maxWork`-independence, and checked-encoder round-trips for a
   value at hand whose cost equals that of the decoded value, or differs from it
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
* every Part 1 value has positive cost (`1 <= nodes`, `1 <= bytes`); the smallest
  is `(1, 1)`, that of a truth value;
* for `0x4E` `ErasedPolynomial`, BOTH zero polynomials and constant polynomials
  charge the variable name byte length `l` plus the parent ring header, which is
  zero for the rationals and the integers, so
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
  (forall (M : Reval) (v : Part1Value), 1 <= (v.cost M).nodes /\ 1 <= (v.cost M).bytes) /\
  (forall (x : Ident),
    (ErasedPoly.rationals x [] List.Pairwise.nil).cost =
      Storage.mk 1 (4 + x.bytes.length)) /\
  (forall (x : Ident),
    (ErasedPoly.integers x [] List.Pairwise.nil).cost =
      Storage.mk 1 (4 + x.bytes.length)) /\
  (forall (p : Nat) (hp : 2 <= p) (x : Ident),
    (ErasedPoly.primeField p hp x [] List.Pairwise.nil).cost =
      Storage.mk 2 (8 + p.size + x.bytes.length)) /\
  (forall (m : Nat) (hm : 1 <= m) (x : Ident),
    (ErasedPoly.residueRing m hm x [] List.Pairwise.nil).cost =
      Storage.mk 2 (8 + m.size + x.bytes.length)) /\
  (forall (mp : AlgMinPoly) (emb : Option Nat) (x : Ident),
    (ErasedPoly.numberField mp emb x [] List.Pairwise.nil).cost =
      storageAdd (fieldCost mp emb) (Storage.mk 1 (4 + x.bytes.length))) /\
  (forall (x : Ident) (f : RawFraction),
    (ErasedPoly.rationals x [(0, f)] (List.pairwise_singleton _ _)).cost =
      Storage.mk 1 (ratBytes f + x.bytes.length)) /\
  (forall (p : ErasedPoly),
    1 <= p.cost.nodes /\ p.var.bytes.length <= p.cost.bytes)

/-- Data-value round-trip, rejection, and unique-spelling soundness (`ENC-R02`,
`ENC-R04`, `ENC-R05`, `ENC-R06`, `ENC-R07`), where `c` is `v.canonicalize`:
* `encode` emits only bytes `< 256`;
* every canonical value that the library can hold and that fits `L` round-trips
  through `decode L`, and encoding canonicalizes other values first;
* an encoding whose value exceeds `L`, the limits of validating it again
  included, fails with `ResourceLimit` whether or not the library can hold the
  value (never `invalid` or `unsupported`);
* an encoding within `L` of a value that the library cannot hold fails with
  `invalid`;
* `decode` accepts exactly the encodings of canonical, acceptable, fitting
  values, byte for byte. -/
def DataValueRoundTripAndSoundness : Prop :=
  (forall (v : Part1Value) (b : Byte), List.Mem b (encode v) -> b < 256) /\
  (forall (M : Reval) (L : Limits) (v : Part1Value),
    v.Canonical -> Accepted M v -> Fits M L v -> decode M L (encode v) = .ok v) /\
  (forall (M : Reval) (L : Limits) (v : Part1Value),
    Accepted M v.canonicalize -> Fits M L v.canonicalize ->
    decode M L (encode v) = .ok v.canonicalize) /\
  (forall (M : Reval) (L : Limits) (v : Part1Value),
    Not (Fits M L v.canonicalize) -> isResourceLimitDec (decode M L (encode v))) /\
  (forall (M : Reval) (L : Limits) (v : Part1Value),
    Fits M L v.canonicalize -> Not (Accepted M v.canonicalize) ->
    decode M L (encode v) = .error .invalid) /\
  (forall (M : Reval) (L : Limits) (bs : List Byte) (v : Part1Value),
    decode M L bs = .ok v -> v.Canonical /\ Accepted M v /\ Fits M L v /\ bs = encode v) /\
  (forall (M : Reval) (L : Limits) (bs : List Byte) (v : Part1Value),
    decode M L bs = .ok v <-> v.Canonical /\ Accepted M v /\ Fits M L v /\ bs = encode v)

/-- Encoding injectivity and parameterized content digests (`ENC-R02`,
`ENC-R09`): two Part 1 values have equal encodings iff they are `Same`,
`encode` is injective on canonical values, and for any digest function `hash`,
`Same` values share identical digests and decoding preserves the digest. -/
def DataValueInjectivityAndDigests : Prop :=
  (forall v w : Part1Value, encode v = encode w <-> v.Same w) /\
  (forall v w : Part1Value, v.Canonical -> w.Canonical -> encode v = encode w -> v = w) /\
  (forall (D : Type) (hash : List Byte -> D) (v w : Part1Value),
    v.Same w -> digest hash v = digest hash w) /\
  (forall (D : Type) (hash : List Byte -> D) (M : Reval) (L : Limits) (bs : List Byte)
      (v : Part1Value),
    decode M L bs = .ok v -> digest hash v = hash bs)

/-- Strict rejection and reserved-slot handling (`ENC-R03`, `ENC-R06`,
`ENC-R12`):
* empty input, truncated 1-byte input, and version bytes `!= 0x01` fail with
  `invalid` under all limits;
* the four reserved slots `0xC0..=0xC3` fail with `unsupported` under all
  limits, regardless of trailing bytes;
* non-Part-1 tags outside `0xC0..=0xC3` (including `0xC4..=0xCF`, `0xD0..=0xD2`,
  `0xE0`, `0xFF`) fail with `invalid` under all limits;
* trailing bytes after the encoding of any canonical value within the body limits
  fail with `invalid` once the input length fits `maxInputBytes`, whether or not
  the library can hold the value;
* input exceeding `maxInputBytes` on an active Part 1 tag fails with
  `ResourceLimit(InputBytes)`;
* `decode` never reports `unverified`. -/
def StrictRejectionAndReservedSlots : Prop :=
  (forall (M : Reval) (L : Limits), decode M L [] = .error .invalid) /\
  (forall (M : Reval) (L : Limits) (b : Byte), decode M L [b] = .error .invalid) /\
  (forall (M : Reval) (L : Limits) (b : Byte) (rest : List Byte),
    Ne b version -> decode M L (b :: rest) = .error .invalid) /\
  (forall (M : Reval) (L : Limits) (s : ReservedSlot) (rest : List Byte),
    decode M L (version :: s.tag :: rest) = .error .unsupported) /\
  (forall (M : Reval) (L : Limits) (t : Byte) (rest : List Byte),
    ReservedSlot.ofTag? t = none -> isPart1DataTag t = false ->
    decode M L (version :: t :: rest) = .error .invalid) /\
  (forall (M : Reval) (L : Limits) (v : Part1Value) (b : Byte) (rest : List Byte),
    v.Canonical -> v.FitsBody M L -> (encode v).length + rest.length + 1 <= L.maxInputBytes ->
    decode M L (encode v ++ b :: rest) = .error .invalid) /\
  (forall (M : Reval) (L : Limits) (t : Byte) (rest : List Byte),
    isPart1DataTag t = true -> L.maxInputBytes < rest.length + 2 ->
    decode M L (version :: t :: rest) = .error (.resourceLimit .inputBytes)) /\
  (forall (M : Reval) (L : Limits) (bs : List Byte),
    Ne (decode M L bs) (.error .unverified))

/-- Stored-value codec and receiver re-verification (`ENC-R03`, `ENC-R08`):
* `0xD0..=0xD2` round-trip and are disjoint from data values, and two stored
  values have equal encodings iff they are the `Same`;
* a stored value within `L` whose payload is canonical and acceptable
  round-trips, when a `VerifiableResult` passes verification;
* a `VerifiableResult` that fails it gives `VerificationFailure` (`unverified`),
  and the verifier plays no part for `Data` and `ExpensiveResult`;
* a payload over `L` fails with `ResourceLimit`, and a payload within `L` that the
  library cannot hold with `invalid`, both before any verification;
* `decodeStored` accepts only encodings of canonical, acceptable, fitting and
  verified stored values, byte for byte;
* the reserved payload tags `0xC0..=0xC3` fail with `unsupported`. -/
def StoredValueCodecAndVerification : Prop :=
  (forall k : StoredKind, StoredKind.ofByte k.byte = some k) /\
  (forall (b : Byte) (k : StoredKind), StoredKind.ofByte b = some k -> b = k.byte) /\
  (forall s t : Stored, encodeStored s = encodeStored t <-> s.Same t) /\
  (forall (M : Reval) (L : Limits) (s : Stored),
    decode M L (encodeStored s) = .error .invalid) /\
  (forall (M : Reval) (L : Limits) (verify : Part1Value -> Bool) (v : Part1Value),
    decodeStored M L verify (encode v) = .error .invalid) /\
  (forall (M : Reval) (L : Limits) (verify : Part1Value -> Bool) (s : Stored),
    s.payload.Canonical -> Accepted M s.payload -> StoredFits M L s ->
    (s.kind = .verifiable -> verify s.payload = true) ->
    decodeStored M L verify (encodeStored s) = .ok s) /\
  (forall (M : Reval) (L : Limits) (verify : Part1Value -> Bool) (v : Part1Value),
    v.Canonical -> Accepted M v -> StoredFits M L (Stored.mk .verifiable v) ->
    verify v = false ->
    decodeStored M L verify (encodeStored (Stored.mk .verifiable v)) = .error .unverified) /\
  (forall (M : Reval) (L : Limits) (verify : Part1Value -> Bool) (s : Stored),
    Not (StoredFits M L (Stored.mk s.kind s.payload.canonicalize)) ->
    isResourceLimitDec (decodeStored M L verify (encodeStored s))) /\
  (forall (M : Reval) (L : Limits) (verify : Part1Value -> Bool) (s : Stored),
    StoredFits M L (Stored.mk s.kind s.payload.canonicalize) ->
    Not (Accepted M s.payload.canonicalize) ->
    decodeStored M L verify (encodeStored s) = .error .invalid) /\
  (forall (M : Reval) (L : Limits) (verify : Part1Value -> Bool) (bs : List Byte) (s : Stored),
    decodeStored M L verify bs = .ok s ->
      s.payload.Canonical /\ Accepted M s.payload /\ StoredFits M L s /\
      (s.kind = .verifiable -> verify s.payload = true) /\
      bs = encodeStored s) /\
  (forall (M : Reval) (L : Limits) (v1 v2 : Part1Value -> Bool) (s : Stored),
    Ne s.kind .verifiable ->
    decodeStored M L v1 (encodeStored s) = decodeStored M L v2 (encodeStored s)) /\
  (forall (M : Reval) (L : Limits) (verify : Part1Value -> Bool) (k : StoredKind)
      (r : ReservedSlot) (rest : List Byte),
    decodeStored M L verify (version :: k.byte :: r.tag :: rest) = .error .unsupported)

/-- Receiving-limit monotonicity (`ENC-R07`, `ENC-R12`): under `LimitsLe L L'`,
every non-`ResourceLimit` outcome (`ok`, `invalid`, `unverified`,
`unsupported`) of `decode` and `decodeStored` stays identical under `L'`, and
conversely any `ResourceLimit` outcome under `L'` remains `ResourceLimit`
under `L`. -/
def LimitMonotonicity : Prop :=
  forall (M : Reval) (L L' : Limits), LimitsLe L L' ->
    (forall (bs : List Byte),
      (forall v, decode M L bs = .ok v -> decode M L' bs = .ok v) /\
      (decode M L bs = .error .invalid -> decode M L' bs = .error .invalid) /\
      (decode M L bs = .error .unsupported -> decode M L' bs = .error .unsupported) /\
      (isResourceLimitDec (decode M L' bs) -> isResourceLimitDec (decode M L bs))) /\
    (forall (verify : Part1Value -> Bool) (bs : List Byte),
      (forall s, decodeStored M L verify bs = .ok s -> decodeStored M L' verify bs = .ok s) /\
      (decodeStored M L verify bs = .error .invalid ->
        decodeStored M L' verify bs = .error .invalid) /\
      (decodeStored M L verify bs = .error .unverified ->
        decodeStored M L' verify bs = .error .unverified) /\
      (decodeStored M L verify bs = .error .unsupported ->
        decodeStored M L' verify bs = .error .unsupported) /\
      (isResourceLimitDec (decodeStored M L' verify bs) ->
        isResourceLimitDec (decodeStored M L verify bs)))

/-- Context-accounted encoding and decoding entry points (`ENC-R11`):
`chargeMany` preserves `CoreState.Valid` and `limits`, `runIn` propagates
context failures before pure outcomes and behaves deterministically under
`quietObs`, `encodeIn`/`encodeStoredIn`/`decodeIn`/`decodeStoredIn` are
independent of `maxWork` once work suffices, and checked encoders round-trip
with the pure decoders for every value that the library can hold.

The round-trip comes in two forms, with `c` the canonical value that decoding
returns and `held` the cost of the value at hand. When `held` is the cost of `c`,
as for every kind without isolating data, a successful encoding under `L` decodes
under `L` as soon as validating `c` again stays within `L`; that premise holds
outright for the kinds that are not validated again. When `held` differs, since
decoding may isolate a root by another interval, `c` itself must fit the body
limits. -/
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
  (forall (M : Reval) (held : Storage) (sig : Schedule Part1Value)
      (s : Kalyx.Spec.Context.CoreState) (w : Nat) (v : Part1Value),
    s.Valid -> s.hasDeadline = false -> w <= Kalyx.Spec.Context.counterMax ->
    let L := contextLimitsToValue s.limits
    s.work + (sig.amounts L v).sum <= min s.limits.maxWork w ->
    (encodeIn M held sig s (fun _ => quietObs) v).1 =
      (encodeIn M held sig (s.withBudget w) (fun _ => quietObs) v).1) /\
  (forall (M : Reval) (held : Storage) (sig : Schedule Stored)
      (s : Kalyx.Spec.Context.CoreState) (w : Nat) (x : Stored),
    s.Valid -> s.hasDeadline = false -> w <= Kalyx.Spec.Context.counterMax ->
    let L := contextLimitsToValue s.limits
    s.work + (sig.amounts L x).sum <= min s.limits.maxWork w ->
    (encodeStoredIn M held sig s (fun _ => quietObs) x).1 =
      (encodeStoredIn M held sig (s.withBudget w) (fun _ => quietObs) x).1) /\
  (forall (M : Reval) (sig : Schedule (List Byte)) (s : Kalyx.Spec.Context.CoreState)
      (w : Nat) (bs : List Byte),
    s.Valid -> s.hasDeadline = false -> w <= Kalyx.Spec.Context.counterMax ->
    let L := contextLimitsToValue s.limits
    s.work + (sig.amounts L bs).sum <= min s.limits.maxWork w ->
    (decodeIn M sig s (fun _ => quietObs) bs).1 =
      (decodeIn M sig (s.withBudget w) (fun _ => quietObs) bs).1) /\
  (forall (M : Reval) (sig : Schedule (List Byte)) (s : Kalyx.Spec.Context.CoreState)
      (w : Nat) (verify : Part1Value -> Bool) (bs : List Byte),
    s.Valid -> s.hasDeadline = false -> w <= Kalyx.Spec.Context.counterMax ->
    let L := contextLimitsToValue s.limits
    s.work + (sig.amounts L bs).sum <= min s.limits.maxWork w ->
    (decodeStoredIn M sig s (fun _ => quietObs) verify bs).1 =
      (decodeStoredIn M sig (s.withBudget w) (fun _ => quietObs) verify bs).1) /\
  (forall (M : Reval) (L : Limits) (v : Part1Value) (bs : List Byte),
    let c := v.canonicalize
    Accepted M c -> c.RecheckFits M L ->
    encodeChecked M (c.cost M) L v = .ok bs -> bs.length <= L.maxInputBytes ->
    decode M L bs = .ok c) /\
  (forall (M : Reval) (held : Storage) (L : Limits) (v : Part1Value) (bs : List Byte),
    let c := v.canonicalize
    Accepted M c -> c.FitsBody M L ->
    encodeChecked M held L v = .ok bs -> bs.length <= L.maxInputBytes ->
    decode M L bs = .ok c) /\
  (forall (M : Reval) (L : Limits) (verify : Part1Value -> Bool) (s : Stored)
      (bs : List Byte),
    let c := s.payload.canonicalize
    Accepted M c -> c.RecheckFits M L ->
    encodeStoredChecked M (c.cost M) L s = .ok bs -> bs.length <= L.maxInputBytes ->
    (s.kind = .verifiable -> verify c = true) ->
    decodeStored M L verify bs = .ok (Stored.mk s.kind c)) /\
  (forall (M : Reval) (held : Storage) (L : Limits) (verify : Part1Value -> Bool)
      (s : Stored) (bs : List Byte),
    let c := s.payload.canonicalize
    Accepted M c -> c.FitsBody M L ->
    encodeStoredChecked M held L s = .ok bs -> bs.length <= L.maxInputBytes ->
    (s.kind = .verifiable -> verify c = true) ->
    decodeStored M L verify bs = .ok (Stored.mk s.kind c))

end Kalyx.Statements.Encoding

end
