module

public import Kalyx.Spec.Encoding.CompositeEntryPoints

/-!
# Statements about stored composite values and the entry points of all data values

Registered statements that extend `StoredValueCodecAndVerification`, `LimitMonotonicity` and
`ContextAccountedEntryPoints` of the first part to every `DataValue`, covering
`Kalyx.Spec.Encoding.CompositeEntryPoints`:

1. `StoredCompositeValues`: the stored form of every data value, its verification and its
   limits (`ENC-R03`, `ENC-R07`, `ENC-R08`, `ENC-R12`).
2. `CompositeContextEntryPoints`: the checked encoders, and the four entry points that charge
   a request context (`ENC-R11`, `ENC-R12`).
-/

@[expose] public section

namespace Kalyx.Statements.Encoding

open Kalyx.Spec.Fields (Storage)
open Kalyx.Spec.Value (Limits)
open Kalyx.Spec.Context (CoreState Observations)
open Kalyx.Spec.Encoding

/-- Stored values and the verification by the receiver (`ENC-R03`, `ENC-R07`, `ENC-R08`,
`ENC-R12`):
* the classes `0xD0` to `0xD2` are apart from data values, and two stored values with
  well-formed payloads have equal encodings exactly when they are the `Same`;
* a stored value within `L` whose payload is canonical, well formed and one that the library
  can hold round-trips when a `verifiable` one passes the verification, and a `verifiable`
  one that does not pass fails with `unverified`;
* a payload over `L` fails with `ResourceLimit`, and one within `L` that the library cannot
  hold with `invalid`, both before any verification;
* `decode` accepts only the encodings of canonical, well-formed, holdable, fitting and
  verified values, byte for byte, and the verifier plays no part for the other two classes;
* a reserved tag as the payload fails with `unsupported`;
* larger limits change no result other than a `ResourceLimit`;
* for the payloads and the tags of the first part, this codec is the one of the first part,
  errors included;
* decoding a stored value is decoding its payload as a data value, but for one byte more of
  the input, and then verifying it;
* a stored value counts as verified in every class but `expensive`. -/
def StoredCompositeValues : Prop :=
  (forall s t : StoredValue, s.payload.WellFormed -> t.payload.WellFormed ->
    (s.encode = t.encode <-> s.Same t)) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (s : StoredValue),
    DataValue.decode M T L s.encode = .error .invalid) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (verify : DataValue -> Bool)
      (v : DataValue),
    StoredValue.decode M T L verify v.encode = .error .invalid) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (verify : DataValue -> Bool)
      (s : StoredValue),
    s.payload.Canonical -> s.payload.WellFormed -> s.payload.Accepted M T -> s.Fits M L ->
    (s.kind = .verifiable -> verify s.payload = true) ->
    StoredValue.decode M T L verify s.encode = .ok s) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (verify : DataValue -> Bool)
      (v : DataValue),
    v.Canonical -> v.WellFormed -> v.Accepted M T -> (StoredValue.mk .verifiable v).Fits M L ->
    verify v = false ->
    StoredValue.decode M T L verify (StoredValue.mk .verifiable v).encode =
      .error .unverified) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (verify : DataValue -> Bool)
      (s : StoredValue),
    s.payload.WellFormed -> Not ((StoredValue.mk s.kind s.payload.canonicalize).Fits M L) ->
    isResourceLimitDec (StoredValue.decode M T L verify s.encode)) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (verify : DataValue -> Bool)
      (s : StoredValue),
    s.payload.WellFormed -> (StoredValue.mk s.kind s.payload.canonicalize).Fits M L ->
    Not (s.payload.canonicalize.Accepted M T) ->
    StoredValue.decode M T L verify s.encode = .error .invalid) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (verify : DataValue -> Bool)
      (bs : List Byte) (s : StoredValue),
    StoredValue.decode M T L verify bs = .ok s ->
      s.payload.Canonical /\ s.payload.WellFormed /\ s.payload.Accepted M T /\ s.Fits M L /\
      (s.kind = .verifiable -> verify s.payload = true) /\ bs = s.encode) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (v1 v2 : DataValue -> Bool)
      (s : StoredValue),
    Ne s.kind .verifiable ->
    StoredValue.decode M T L v1 s.encode = StoredValue.decode M T L v2 s.encode) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (verify : DataValue -> Bool)
      (k : StoredKind) (r : ReservedSlot) (rest : List Byte),
    StoredValue.decode M T L verify (version :: k.byte :: r.tag :: rest) =
      .error .unsupported) /\
  (forall (M : Reval) (T : CommandTable) (L L' : Limits), LimitsLe L L' ->
    forall (verify : DataValue -> Bool) (bs : List Byte),
      let read (L : Limits) := StoredValue.decode M T L verify bs
      (forall s, read L = .ok s -> read L' = .ok s) /\
      (forall e : Rejection, List.Mem e [.invalid, .unverified, .unsupported] ->
        read L = .error e -> read L' = .error e) /\
      (isResourceLimitDec (read L') -> isResourceLimitDec (read L))) /\
  (forall (k : StoredKind) (a : Part1Value),
    (StoredValue.mk k (.atom a)).encode = encodeStored (Stored.mk k a)) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (verify : DataValue -> Bool)
      (bs : List Byte),
    (forall (k : StoredKind) (t : Byte) (rest : List Byte), bs = version :: k.byte :: t :: rest ->
      Not (List.Mem t [0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4A, 0x4B, 0x4D])) ->
    StoredValue.decode M T L verify bs =
      (decodeStored M L (fun a => verify (.atom a)) bs).map fun s =>
        StoredValue.mk s.kind (.atom s.payload)) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (verify : DataValue -> Bool)
      (k : StoredKind) (t : Byte) (rest : List Byte),
    StoredValue.decode M T L verify (version :: k.byte :: t :: rest) =
      if isDataTag t = true /\ L.maxInputBytes < rest.length + 3 then
        .error (.resourceLimit .inputBytes)
      else
        (DataValue.decode M T L (version :: t :: rest)).bind fun v =>
          (need (k = .verifiable -> verify v = true) .unverified).bind fun _ =>
            .ok (StoredValue.mk k v)) /\
  (forall s : StoredValue, s.verified = true <-> Ne s.kind .expensive)

/-- The checked encoders and the context-accounted entry points (`ENC-R11`, `ENC-R12`):
* the outcome of each of the four entry points does not depend on `maxWork` once the work
  suffices;
* what a checked encoder returns decodes to the canonical value, for a data value and for a
  stored value that passes its verification. This comes in the two forms of
  `ContextAccountedEntryPoints`: `held` is the cost of the canonical value and validating its
  atoms again stays within `L`, or `held` is any cost and the canonical value fits the body
  limits;
* when the work suffices, the outcome of an entry point is the one of the checked encoder or
  of the decoder under the limits of the context;
* on a value of the first part, and on input whose tag is not one of the nine new ones, the
  entry points are those of the first part, with the same state of the context afterwards;
* for every value and input, whatever is left of the work, whatever is observed, and with or
  without a deadline, the state of the context afterwards is the one that the charges of the
  schedule leave, so nothing stays reserved. When a charge fails, its failure is the outcome;
  when all of them succeed, the outcome is the one of the checked encoder or of the decoder
  under the limits of the context;
* for every value and every cost at hand, a checked encoder returns the encoding when the
  fields and the depth of the canonical value, the cost at hand and the length of the output
  stay within `L`, and fails with `ResourceLimit` otherwise. So it has no smaller limit of its
  own, no check that fails on some kinds of values only, and no other reason to refuse a value.
  Which limit it names is not stated here. -/
def CompositeContextEntryPoints : Prop :=
  let quiet : Nat -> Observations := fun _ => quietObs
  let affords (s : CoreState) (work : Nat) (amounts : List Nat) :=
    s.Valid /\ s.hasDeadline = false /\ s.work + amounts.sum <= work
  (forall (s : CoreState) (w : Nat), w <= Kalyx.Spec.Context.counterMax ->
    let L := contextLimitsToValue s.limits
    let enough := affords s (min s.limits.maxWork w)
    let s' := s.withBudget w
    (forall (M : Reval) (held : Storage) (sig : Schedule DataValue) (v : DataValue),
      enough (sig.amounts L v) ->
      (v.encodeIn M held sig s quiet).1 = (v.encodeIn M held sig s' quiet).1) /\
    (forall (M : Reval) (held : Storage) (sig : Schedule StoredValue) (x : StoredValue),
      enough (sig.amounts L x) ->
      (x.encodeIn M held sig s quiet).1 = (x.encodeIn M held sig s' quiet).1) /\
    (forall (M : Reval) (T : CommandTable) (sig : Schedule (List Byte)) (bs : List Byte),
      enough (sig.amounts L bs) ->
      (DataValue.decodeIn M T sig s quiet bs).1 = (DataValue.decodeIn M T sig s' quiet bs).1) /\
    (forall (M : Reval) (T : CommandTable) (sig : Schedule (List Byte))
        (verify : DataValue -> Bool) (bs : List Byte),
      enough (sig.amounts L bs) ->
      (StoredValue.decodeIn M T sig s quiet verify bs).1 =
        (StoredValue.decodeIn M T sig s' quiet verify bs).1)) /\
  (forall (M : Reval) (T : CommandTable) (held : Storage) (L : Limits) (v : DataValue)
      (bs : List Byte),
    let c := v.canonicalize
    v.WellFormed -> c.Accepted M T ->
    (held = c.cost M /\ c.checkRecheck M L = none) \/ c.FitsBody M L ->
    v.encodeChecked M held L = .ok bs -> bs.length <= L.maxInputBytes ->
    DataValue.decode M T L bs = .ok c) /\
  (forall (M : Reval) (T : CommandTable) (held : Storage) (L : Limits)
      (verify : DataValue -> Bool) (s : StoredValue) (bs : List Byte),
    let c := s.payload.canonicalize
    s.payload.WellFormed -> c.Accepted M T ->
    (held = c.cost M /\ c.checkRecheck M L = none) \/ c.FitsBody M L ->
    s.encodeChecked M held L = .ok bs -> bs.length <= L.maxInputBytes ->
    (s.kind = .verifiable -> verify c = true) ->
    StoredValue.decode M T L verify bs = .ok (StoredValue.mk s.kind c)) /\
  (forall s : CoreState,
    let L := contextLimitsToValue s.limits
    let enough := affords s s.limits.maxWork
    (forall (M : Reval) (held : Storage) (sig : Schedule DataValue) (v : DataValue),
      enough (sig.amounts L v) ->
      (v.encodeIn M held sig s quiet).1 = .ofDec (v.encodeChecked M held L)) /\
    (forall (M : Reval) (held : Storage) (sig : Schedule StoredValue) (x : StoredValue),
      enough (sig.amounts L x) ->
      (x.encodeIn M held sig s quiet).1 = .ofDec (x.encodeChecked M held L)) /\
    (forall (M : Reval) (T : CommandTable) (sig : Schedule (List Byte)) (bs : List Byte),
      enough (sig.amounts L bs) ->
      (DataValue.decodeIn M T sig s quiet bs).1 = .ofDec (DataValue.decode M T L bs)) /\
    (forall (M : Reval) (T : CommandTable) (sig : Schedule (List Byte))
        (verify : DataValue -> Bool) (bs : List Byte),
      enough (sig.amounts L bs) ->
      (StoredValue.decodeIn M T sig s quiet verify bs).1 =
        .ofDec (StoredValue.decode M T L verify bs))) /\
  (forall (M : Reval) (held : Storage) (s : CoreState) (obs : Nat -> Observations)
      (a : Part1Value),
    (forall (sig : Schedule DataValue) (sig1 : Schedule Part1Value),
      (forall L, sig.amounts L (.atom a) = sig1.amounts L a) ->
      (DataValue.atom a).encodeIn M held sig s obs = encodeIn M held sig1 s obs a) /\
    (forall (k : StoredKind) (sig : Schedule StoredValue) (sig1 : Schedule Stored),
      (forall L, sig.amounts L (.mk k (.atom a)) = sig1.amounts L (.mk k a)) ->
      (StoredValue.mk k (.atom a)).encodeIn M held sig s obs =
        encodeStoredIn M held sig1 s obs (.mk k a))) /\
  (forall (M : Reval) (T : CommandTable) (sig : Schedule (List Byte)) (s : CoreState)
      (obs : Nat -> Observations) (bs : List Byte),
    let old (t : Byte) := Not (List.Mem t [0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4A, 0x4B, 0x4D])
    ((forall t, bs[1]? = some t -> old t) ->
      DataValue.decodeIn M T sig s obs bs =
        ((decodeIn M sig s obs bs).1.map DataValue.atom, (decodeIn M sig s obs bs).2)) /\
    ((forall t, bs[2]? = some t -> old t) -> forall verify : DataValue -> Bool,
      let r := decodeStoredIn M sig s obs (fun a => verify (.atom a)) bs
      StoredValue.decodeIn M T sig s obs verify bs =
        (r.1.map fun x => StoredValue.mk x.kind (.atom x.payload), r.2))) /\
  (forall (s : CoreState) (obs : Nat -> Observations),
    let L := contextLimitsToValue s.limits
    let charged {A : Type} (amounts : List Nat) (d : Dec A)
        (r : Prod (EncOutcome A) CoreState) :=
      let c := chargeMany s (withObs amounts obs)
      let outcome : EncOutcome A := match c.1 with
        | some f => .contextFailure f
        | none => .ofDec d
      r = (outcome, c.2)
    (forall (M : Reval) (held : Storage) (sig : Schedule DataValue) (v : DataValue),
      charged (sig.amounts L v) (v.encodeChecked M held L) (v.encodeIn M held sig s obs)) /\
    (forall (M : Reval) (held : Storage) (sig : Schedule StoredValue) (x : StoredValue),
      charged (sig.amounts L x) (x.encodeChecked M held L) (x.encodeIn M held sig s obs)) /\
    (forall (M : Reval) (T : CommandTable) (sig : Schedule (List Byte)) (bs : List Byte),
      charged (sig.amounts L bs) (DataValue.decode M T L bs)
        (DataValue.decodeIn M T sig s obs bs)) /\
    (forall (M : Reval) (T : CommandTable) (sig : Schedule (List Byte))
        (verify : DataValue -> Bool) (bs : List Byte),
      charged (sig.amounts L bs) (StoredValue.decode M T L verify bs)
        (StoredValue.decodeIn M T sig s obs verify bs))) /\
  (forall (M : Reval) (held : Storage) (L : Limits) (v : DataValue),
    let fits (out : List Byte) := v.canonicalize.checkClassFits M (wireLimits L) = none /\
      held.nodes <= L.maxNodes /\ held.bytes <= L.maxStorageBytes /\
      out.length <= L.maxOutputBytes
    (fits v.encode -> v.encodeChecked M held L = .ok v.encode) /\
    (Not (fits v.encode) -> isResourceLimitDec (v.encodeChecked M held L)) /\
    forall k : StoredKind,
      let s := StoredValue.mk k v
      (fits s.encode -> s.encodeChecked M held L = .ok s.encode) /\
      (Not (fits s.encode) -> isResourceLimitDec (s.encodeChecked M held L)))

end Kalyx.Statements.Encoding

end
