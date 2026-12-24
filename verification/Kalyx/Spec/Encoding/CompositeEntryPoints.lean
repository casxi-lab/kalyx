module

public import Kalyx.Spec.Encoding.CollectionCodec
public import Kalyx.Spec.Encoding.Context

/-!
# Stable value encoding: stored composite values and context-accounted entry points

The stored values and the entry points of the first part for every data value
(`docs/components/encoding/contract.md`, `ENC-R08`, `ENC-R11`, `ENC-R12`):

* `StoredValue`: a stored class with any data value as its payload, its encoder and its
  strict decoder;
* `DataValue.encodeChecked` and `StoredValue.encodeChecked`: the encoders with the checks of
  the fields, the depth, the cost of the value at hand and the length of the output;
* `encodeIn` and `decodeIn` for both: the four entry points that charge a request context.
  They run a work schedule that does not depend on `maxWork` and then report the outcome of
  the encoder or the decoder (`runIn`).

Everything here agrees with the definitions of the first part where these apply.
-/

@[expose] public section

namespace Kalyx.Spec.Encoding

open Kalyx.Spec.Fields (Storage)
open Kalyx.Spec.Value (Limits)
open Kalyx.Spec.Context (CoreState Observations)

/-! ## Stored values -/

/-- A stored value: a stored class with a data value as its payload. -/
structure StoredValue where
  kind : StoredKind
  payload : DataValue

/-- Whether a stored value counts as verified: `data` and `verifiable` do, and `expensive`
does not. -/
def StoredValue.verified (s : StoredValue) : Bool :=
  s.kind != .expensive

/-- Sameness of stored values: the same stored class and the same canonical payload. -/
def StoredValue.Same (s t : StoredValue) : Prop :=
  s.kind = t.kind /\ s.payload.Same t.payload

/-- Canonical encoder of a stored value: the version byte, the class byte and the canonical
body of the payload. -/
def StoredValue.encode (s : StoredValue) : List Byte :=
  version :: s.kind.byte :: s.payload.canonicalize.encodeBody

/-- Strict decoder of a stored value, with the checks and their order of `decodeStored`: the
verification comes last, after trailing bytes and after `DataValue.Accepted`, and only a
`verifiable` value has one. -/
def StoredValue.decode (M : Reval) (T : CommandTable) (L : Limits) (verify : DataValue -> Bool) :
    List Byte -> Dec StoredValue
  | v :: k :: tag :: rest =>
    (need (v = version) .invalid).bind fun _ =>
      match StoredKind.ofByte k with
      | none => .error .invalid
      | some kind =>
        match ReservedSlot.ofTag? tag with
        | some _ => .error .unsupported
        | none =>
          (need (isDataTag tag = true) .invalid).bind fun _ =>
            (need (rest.length + 3 <= L.maxInputBytes) (.resourceLimit .inputBytes)).bind fun _ =>
              (DataValue.decodeBody M T L (tag :: rest)).bind fun value =>
                (need (kind = .verifiable -> verify value = true) .unverified).bind fun _ =>
                  .ok (StoredValue.mk kind value)
  | _ => .error .invalid

/-- A stored value fits `L` for top-level decoding when its payload fits the body limits and
the length of its encoding fits `maxInputBytes`. -/
def StoredValue.Fits (M : Reval) (L : Limits) (s : StoredValue) : Prop :=
  s.payload.FitsBody M L /\ s.payload.encodeBody.length + 2 <= L.maxInputBytes

/-! ## Checked encoders -/

/-- Return the encoding `out` of a value after the checks of `Kalyx.Spec.Encoding.encodeChecked`
in the same order: the fields and the depth of the canonical value, the cost `held` of the
value at hand, and the length of `out`. -/
def DataValue.checkOutput (M : Reval) (held : Storage) (L : Limits) (v : DataValue)
    (out : List Byte) : Dec (List Byte) :=
  match v.canonicalize.checkClassFits M (wireLimits L) with
  | some f => .error (.resourceLimit f)
  | none =>
    if L.maxNodes < held.nodes then .error (.resourceLimit .nodes)
    else if L.maxStorageBytes < held.bytes then .error (.resourceLimit .storageBytes)
    else if L.maxOutputBytes < out.length then .error (.resourceLimit .outputBytes)
    else .ok out

/-- Checked encoder of a data value at hand that costs `held`. -/
def DataValue.encodeChecked (M : Reval) (held : Storage) (L : Limits) (v : DataValue) :
    Dec (List Byte) :=
  v.checkOutput M held L v.encode

/-- Checked encoder of a stored value whose payload at hand costs `held`. -/
def StoredValue.encodeChecked (M : Reval) (held : Storage) (L : Limits) (s : StoredValue) :
    Dec (List Byte) :=
  s.payload.checkOutput M held L s.encode

/-! ## Context-accounted entry points -/

/-- Apply a function to the value of an outcome. -/
def EncOutcome.map {A B : Type} (f : A -> B) : EncOutcome A -> EncOutcome B
  | .value a => .value (f a)
  | .invalid => .invalid
  | .unverified => .unverified
  | .unsupported => .unsupported
  | .resourceLimit field => .resourceLimit field
  | .contextFailure failure => .contextFailure failure

/-- Context-accounted encoder of a data value at hand that costs `held`. -/
def DataValue.encodeIn (M : Reval) (held : Storage) (sig : Schedule DataValue) (s : CoreState)
    (obs : Nat -> Observations) (v : DataValue) : Prod (EncOutcome (List Byte)) CoreState :=
  let L := contextLimitsToValue s.limits
  runIn s (sig.amounts L v) obs (v.encodeChecked M held L)

/-- Context-accounted encoder of a stored value whose payload at hand costs `held`. -/
def StoredValue.encodeIn (M : Reval) (held : Storage) (sig : Schedule StoredValue) (s : CoreState)
    (obs : Nat -> Observations) (x : StoredValue) : Prod (EncOutcome (List Byte)) CoreState :=
  let L := contextLimitsToValue s.limits
  runIn s (sig.amounts L x) obs (x.encodeChecked M held L)

/-- Context-accounted decoder of a data value. -/
def DataValue.decodeIn (M : Reval) (T : CommandTable) (sig : Schedule (List Byte)) (s : CoreState)
    (obs : Nat -> Observations) (bs : List Byte) : Prod (EncOutcome DataValue) CoreState :=
  let L := contextLimitsToValue s.limits
  runIn s (sig.amounts L bs) obs (DataValue.decode M T L bs)

/-- Context-accounted decoder of a stored value. -/
def StoredValue.decodeIn (M : Reval) (T : CommandTable) (sig : Schedule (List Byte))
    (s : CoreState) (obs : Nat -> Observations) (verify : DataValue -> Bool) (bs : List Byte) :
    Prod (EncOutcome StoredValue) CoreState :=
  let L := contextLimitsToValue s.limits
  runIn s (sig.amounts L bs) obs (StoredValue.decode M T L verify bs)

end Kalyx.Spec.Encoding

end
