module

public import Kalyx.Spec.Encoding.CollectionCodec
public import Kalyx.Spec.Encoding.Stepping

/-!
# Statements about composite values: canonical form, codec, limits, depth and costs

Registered statements of the second and the third part of the encoding, covering
`Kalyx.Spec.Encoding.Collections` and `Kalyx.Spec.Encoding.CollectionCodec`. They speak
of all `DataValue`s, iterators, functions, programs and streams included, and hold for each
`Reval`, as those of the first part, and for each table `T` of commands. The statements
about iterators alone are in `Kalyx.Statements.Encoding.Iterators`, and those about what is
new in the third part in `Kalyx.Statements.Encoding.Programs`.

1. `CompositeCanonicalization`: the canonical form, `Same` and positive costs
   (`ENC-R01`, `ENC-R02`).
2. `CompositeRoundTripAndSoundness`: `decode` accepts exactly the canonical encodings of
   the values that the library can hold and that fit the limits, and which error every
   other encoding of a value gives (`ENC-R02`, `ENC-R04` to `ENC-R07`).
3. `CompositeInjectivityAndDigests`: equal encodings are those of the same value, and
   digests follow (`ENC-R02`, `ENC-R09`).
4. `CompositeStrictRejection`: empty, truncated, prolonged and too long input, wrong
   versions, and unknown and reserved tags at the top and inside a value (`ENC-R03`,
   `ENC-R06`).
5. `MapKeyTagAndCanonicalOrder`: the three kinds of map keys, and the strict order of the
   keys of maps and records and of captured names (`ENC-R02`, `COL-R02`).
6. `CompositeLimitMonotonicity`: larger limits change no result other than a
   `ResourceLimit` (`ENC-R07`, `ENC-R12`).
7. `CompositeDepthBoundary`: the nesting depth, and its limit as a sharp boundary
   (`ENC-R07`).
8. `CompositeExtendsPartOne`: on the values and the tags of the first part, this codec is
   that of the first part (`ENC-R12`).
9. `CompositeCostAgreement`: the costs are those of the value model, and what an iterator
   costs and forecasts (`ENC-R07`, `COL-R08`).
-/

@[expose] public section

namespace Kalyx.Statements.Encoding

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Value
  (Costing Limits MapKey Val compareString containerOverhead keyExtra storageAdd stringCost)
open Kalyx.Spec.Encoding

/-- Canonicalization of composite values (`ENC-R01`, `ENC-R02`):
* it is idempotent, fixes every canonical value, and keeps the kind and the tag;
* it neither makes nor repairs a repeated key, an illegal stage or syntax that does not fit,
  and gives a canonical value for every well-formed one;
* `Same` is reflexive, symmetric and transitive;
* every value costs at least one node and one byte, so the number of parts of a container
  is at most its nodes. -/
def CompositeCanonicalization : Prop :=
  (forall v : DataValue,
    v.canonicalize.canonicalize = v.canonicalize /\
    v.canonicalize.kind = v.kind /\
    v.canonicalize.tag = v.tag /\
    (v.canonicalize.WellFormed <-> v.WellFormed) /\
    (v.WellFormed -> v.canonicalize.Canonical) /\
    (v.Canonical -> v.canonicalize = v)) /\
  (forall v : DataValue, v.Same v) /\
  (forall v w : DataValue, v.Same w -> w.Same v) /\
  (forall u v w : DataValue, u.Same v -> v.Same w -> u.Same w) /\
  (forall (M : Reval) (v : DataValue), 1 <= (v.cost M).nodes /\ 1 <= (v.cost M).bytes)

/-- Round-trip, rejection and unique spelling (`ENC-R02`, `ENC-R04`, `ENC-R05`, `ENC-R06`,
`ENC-R07`):
* `encode` emits only bytes `< 256`;
* every canonical value that the library can hold and that fits `L` round-trips, and
  encoding canonicalizes other values first;
* the encoding of a value that exceeds `L` fails with `ResourceLimit`, whether or not the
  library can hold it, and never with `invalid` or `unsupported`;
* an encoding within `L` of a value that the library cannot hold, for an atom or for a
  condition of a program or a function that is checked last, fails with `invalid`;
* `decode` accepts an input exactly when it is the encoding of a canonical and
  well-formed value that the library can hold and that fits `L`: no other spelling, no
  unordered or repeated key, no illegal stage and no syntax that does not fit is accepted,
  and no such value is refused. -/
def CompositeRoundTripAndSoundness : Prop :=
  (forall (v : DataValue) (b : Byte), List.Mem b v.encode -> b < 256) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (v : DataValue),
    v.Canonical -> v.WellFormed -> v.Accepted M T -> v.Fits M L ->
    DataValue.decode M T L v.encode = .ok v) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (v : DataValue),
    v.WellFormed -> v.canonicalize.Accepted M T -> v.canonicalize.Fits M L ->
    DataValue.decode M T L v.encode = .ok v.canonicalize) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (v : DataValue),
    v.WellFormed -> Not (v.canonicalize.Fits M L) ->
    isResourceLimitDec (DataValue.decode M T L v.encode)) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (v : DataValue),
    v.WellFormed -> v.canonicalize.Fits M L -> Not (v.canonicalize.Accepted M T) ->
    DataValue.decode M T L v.encode = .error .invalid) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (bs : List Byte) (v : DataValue),
    DataValue.decode M T L bs = .ok v <->
      v.Canonical /\ v.WellFormed /\ v.Accepted M T /\ v.Fits M L /\ bs = v.encode)

/-- Injectivity and content digests (`ENC-R02`, `ENC-R09`): two well-formed values have equal
encodings exactly when they are the `Same`, so `encode` is injective on canonical ones;
for any digest function `hash`, values that are the `Same` have one digest, and decoding
keeps the digest of the input. -/
def CompositeInjectivityAndDigests : Prop :=
  (forall v w : DataValue, v.WellFormed -> w.WellFormed -> (v.encode = w.encode <-> v.Same w)) /\
  (forall v w : DataValue, v.Canonical -> v.WellFormed -> w.Canonical -> w.WellFormed ->
    v.encode = w.encode -> v = w) /\
  (forall (D : Type) (hash : List Byte -> D) (v w : DataValue),
    v.Same w -> v.digest hash = w.digest hash) /\
  (forall (D : Type) (hash : List Byte -> D) (M : Reval) (T : CommandTable) (L : Limits)
      (bs : List Byte) (v : DataValue),
    DataValue.decode M T L bs = .ok v -> v.digest hash = hash bs)

/-- Strict rejection (`ENC-R03`, `ENC-R06`, `ENC-R12`):
* empty input, a single byte, and a version other than `0x01` fail with `invalid`;
* the four reserved tags fail with `unsupported`, and tags outside the three parts with
  `invalid`. This holds at the top under all limits, and also where the elements of a list
  `xs` have been read within the limits and the next one begins with such a tag;
* a value that fits the limits, cut off anywhere, fails with `invalid`, and so does one with
  bytes behind it, whether or not the library can hold it;
* input over `maxInputBytes` with a tag of the three parts fails with
  `ResourceLimit(InputBytes)`;
* `decode` never reports `unverified`. -/
def CompositeStrictRejection : Prop :=
  (forall (M : Reval) (T : CommandTable) (L : Limits),
    DataValue.decode M T L [] = .error .invalid) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (b : Byte),
    DataValue.decode M T L [b] = .error .invalid) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (b : Byte) (rest : List Byte),
    Ne b version -> DataValue.decode M T L (b :: rest) = .error .invalid) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (s : ReservedSlot) (rest : List Byte),
    DataValue.decode M T L (version :: s.tag :: rest) = .error .unsupported) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (t : Byte) (rest : List Byte),
    ReservedSlot.ofTag? t = none -> isDataTag t = false ->
    DataValue.decode M T L (version :: t :: rest) = .error .invalid) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (xs : List DataValue) (n : Nat)
      (t : Byte) (rest : List Byte),
    let v := DataValue.list xs
    let bs := version :: 0x45 :: encodeNat n ++ xs.flatMap DataValue.encodeBody ++ t :: rest
    v.Canonical -> v.WellFormed -> v.FitsBody M L ->
    xs.length < n -> n + 1 <= L.maxNodes -> bs.length <= L.maxInputBytes ->
      ((ReservedSlot.ofTag? t).isSome = true ->
        DataValue.decode M T L bs = .error .unsupported) /\
      (ReservedSlot.ofTag? t = none -> isDataTag t = false ->
        DataValue.decode M T L bs = .error .invalid)) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (v : DataValue) (cut lost : List Byte),
    v.Canonical -> v.WellFormed -> v.Fits M L -> v.encode = cut ++ lost -> Ne lost [] ->
    DataValue.decode M T L cut = .error .invalid) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (v : DataValue) (b : Byte) (rest : List Byte),
    v.Canonical -> v.WellFormed -> v.FitsBody M L ->
    v.encode.length + rest.length + 1 <= L.maxInputBytes ->
    DataValue.decode M T L (v.encode ++ b :: rest) = .error .invalid) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (t : Byte) (rest : List Byte),
    isDataTag t = true -> L.maxInputBytes < rest.length + 2 ->
    DataValue.decode M T L (version :: t :: rest) = .error (.resourceLimit .inputBytes)) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (bs : List Byte),
    Ne (DataValue.decode M T L bs) (.error .unverified))

/-- Map keys and the order of entries (`ENC-R02`, `ENC-R04`, `ENC-R06`, `COL-R02`):
* a key begins with the tag of its kind and reads back in front of any bytes, or exceeds
  the limit of its integer or string; only the encoding of a key reads as that key;
* the encodings of two keys are equal only when the keys are, so `1`, `"1"` and `true`
  stay apart;
* a key tag above `0x02` and a truth key above `0x01` fail with `invalid`, also in front
  of an entry of a map;
* a key of a kind with a smaller tag comes before every key of a kind with a larger one,
  and texts and names stand in the order of their UTF-8 bytes;
* maps and records without a repeated key do not remember the order in which their entries
  came;
* every decoded map and record has strictly ascending keys, and the wire form of a value
  with unordered or repeated keys or captured names anywhere inside fails with `invalid`. -/
def MapKeyTagAndCanonicalOrder : Prop :=
  (forall (k : MapKey) (bs : List Byte), exists rest, encodeMapKey k ++ bs = k.tag :: rest) /\
  (forall (M : Reval) (W : WireLimits) (k : MapKey) (bs : List Byte),
    decodeMapKey W (encodeMapKey k ++ bs) =
      match firstLimitFailure (WireField.check M W) (MapKey.wireFields k) with
      | none => .ok (k, bs)
      | some f => .error (.resourceLimit f)) /\
  (forall (W : WireLimits) (bs rest : List Byte) (k : MapKey),
    decodeMapKey W bs = .ok (k, rest) -> bs = encodeMapKey k ++ rest) /\
  (forall j k : MapKey, encodeMapKey j = encodeMapKey k <-> j = k) /\
  (forall (W : WireLimits) (t : Byte) (bs : List Byte),
    0x02 < t -> decodeMapKey W (t :: bs) = .error .invalid) /\
  (forall (W : WireLimits) (b : Byte) (bs : List Byte),
    0x01 < b -> decodeMapKey W (0x00 :: b :: bs) = .error .invalid) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (n : Nat) (b : Byte) (rest : List Byte),
    let input (entry : List Byte) := version :: 0x48 :: encodeNat (n + 1) ++ entry
    n + 2 <= L.maxNodes -> 8 <= L.maxStorageBytes -> 1 <= L.maxDepth ->
    (0x02 < b -> (input (b :: rest)).length <= L.maxInputBytes ->
      DataValue.decode M T L (input (b :: rest)) = .error .invalid) /\
    (0x01 < b -> (input (0x00 :: b :: rest)).length <= L.maxInputBytes ->
      DataValue.decode M T L (input (0x00 :: b :: rest)) = .error .invalid)) /\
  (forall j k : MapKey, j.tag < k.tag -> j.ltDec k = true) /\
  (forall a b : String, compareString a b = .lt <-> utf8 a.toList < utf8 b.toList) /\
  (forall es fs : List (Prod MapKey DataValue),
    es.Perm fs -> (es.map Prod.fst).Nodup ->
    (DataValue.map es).encode = (DataValue.map fs).encode) /\
  (forall es fs : List (Prod Ident DataValue),
    es.Perm fs -> (es.map Prod.fst).Nodup ->
    (DataValue.record es).encode = (DataValue.record fs).encode) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (bs : List Byte)
      (es : List (Prod MapKey DataValue)),
    DataValue.decode M T L bs = .ok (.map es) -> es.Pairwise fun a b => a.1.ltDec b.1 = true) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (bs : List Byte)
      (es : List (Prod Ident DataValue)),
    DataValue.decode M T L bs = .ok (.record es) ->
      es.Pairwise fun a b => compareString a.1.name b.1.name = .lt) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (v : DataValue),
    (forall a, List.Mem a v.atoms -> a.Canonical) -> v.Spelled -> v.Fits M L ->
    v.keysAscend = false ->
    DataValue.decode M T L (version :: v.encodeBody) = .error .invalid)

/-- Monotonicity in the limits (`ENC-R07`, `ENC-R12`): under `LimitsLe L L'`, an outcome of
`decode` other than `ResourceLimit` stays the same under `L'`, and a `ResourceLimit` under
`L'` is one under `L`. -/
def CompositeLimitMonotonicity : Prop :=
  forall (M : Reval) (T : CommandTable) (L L' : Limits), LimitsLe L L' -> forall bs : List Byte,
    (forall v, DataValue.decode M T L bs = .ok v -> DataValue.decode M T L' bs = .ok v) /\
    (DataValue.decode M T L bs = .error .invalid -> DataValue.decode M T L' bs = .error .invalid) /\
    (DataValue.decode M T L bs = .error .unsupported ->
      DataValue.decode M T L' bs = .error .unsupported) /\
    (isResourceLimitDec (DataValue.decode M T L' bs) ->
      isResourceLimitDec (DataValue.decode M T L bs))

/-- Nesting depth and its limit (`ENC-R07`):
* a text has depth 0; a container is within `d` when `d` is at least 1 and everything
  inside is within `d - 1`, and so is a stage with its source, its value, its function, its
  children and its pending value. Keys and the envelope of an iterator add nothing. A
  function is within `d` when its body and its captured values are within `d - 1`; a program
  has the depth of its block, and a stream 0;
* an encoding that keeps all limits but the depth decodes exactly when its depth is at
  most `maxDepth`, and fails with `ResourceLimit(Depth)` otherwise;
* `checkClassFits`, which encoding shares, reports `depth` under the same condition. -/
def CompositeDepthBoundary : Prop :=
  (forall (M : Reval) (d : Nat),
    let within (vs : List DataValue) := 1 <= d /\ forall v, List.Mem v vs -> v.depth M + 1 <= d
    (forall chars, (DataValue.text chars).depth M = 0) /\
    (forall vs, (DataValue.list vs).depth M <= d <-> within vs) /\
    (forall vs, (DataValue.tuple vs).depth M <= d <-> within vs) /\
    (forall es, (DataValue.record es).depth M <= d <-> within (es.map Prod.snd)) /\
    (forall es, (DataValue.map es).depth M <= d <-> within (es.map Prod.snd)) /\
    (forall s, (DataValue.iterator (.leaf s)).depth M <= d <-> within (s.held .list)) /\
    (forall l r p, (DataValue.iterator (.zip l r p)).depth M <= d <->
      within (.iterator l :: .iterator r :: p.toList)) /\
    (forall k s f, (DataValue.iterator (.apply k s f)).depth M <= d <->
      within [.iterator s, .function f]) /\
    (forall f, (DataValue.function f).depth M <= d <->
      f.body.depth + 1 <= d /\ within (f.captures.map Prod.snd)) /\
    (forall t, (DataValue.program t).depth M = t.depth) /\
    (forall g, (DataValue.stream g).depth M = 0)) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (v : DataValue),
    v.Canonical -> v.WellFormed -> v.Accepted M T ->
    v.checkFields M (wireLimits L) = none -> v.checkRecheck M L = none ->
    (v.cost M).nodes <= L.maxNodes -> (v.cost M).bytes <= L.maxStorageBytes ->
    v.encode.length <= L.maxInputBytes ->
    DataValue.decode M T L v.encode =
      if v.depth M <= L.maxDepth then .ok v else .error (.resourceLimit .depth)) /\
  (forall (M : Reval) (L : Limits) (v : DataValue),
    v.checkFields M (wireLimits L) = none ->
    v.checkClassFits M (wireLimits L) =
      if v.depth M <= L.maxDepth then none else some .depth)

/-- The first part inside this one (`ENC-R12`): on a value of the first part, encoding,
canonicalization, tag, cost, depth, the limits and the acceptance are those of the first
part, and on every input whose tag is not one of the nine new ones, so is decoding,
errors included. -/
def CompositeExtendsPartOne : Prop :=
  (forall a : Part1Value,
    (DataValue.atom a).encode = encode a /\
    (DataValue.atom a).canonicalize = .atom a.canonicalize /\
    (DataValue.atom a).tag = a.tag /\
    (DataValue.atom a).WellFormed /\
    ((DataValue.atom a).Canonical <-> a.Canonical)) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (a : Part1Value),
    (DataValue.atom a).cost M = a.cost M /\
    (DataValue.atom a).depth M = a.depth M /\
    ((DataValue.atom a).FitsBody M L <-> a.FitsBody M L) /\
    ((DataValue.atom a).Fits M L <-> Fits M L a) /\
    ((DataValue.atom a).Accepted M T <-> Accepted M a)) /\
  (forall (M : Reval) (T : CommandTable) (L : Limits) (bs : List Byte),
    (forall t, bs[1]? = some t ->
      Not (List.Mem t [0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4A, 0x4B, 0x4D])) ->
    DataValue.decode M T L bs = (decode M L bs).map .atom)

/-- Costs (`ENC-R07`, `COL-R08`):
* for a value of the first part and collections of such, seen as a value of the value model
  (`toVal`), the cost is the `cost` of that model when atoms cost what they do in the first
  part and keys 1 byte, `|z| + 4` bytes and their UTF-8 bytes; the depth is at least the one
  of the model, which counts atoms as 0, and equal to it when all atoms have depth 0; and
  the entries ascend exactly when the value is well formed there. Every well-formed value of
  the model is one of these;
* containers cost `(1, 8)`, a text `(1, 8 + b)` and an entry its key and its value. An
  iterator costs one container and, for each stage, `Stage.own` and the values that the
  stage holds: its sources as lists, its repeated or its pending value, and its function. A
  program costs a container and its block. A forecast that is no number costs nothing;
* the forecast in the cost of a stage is what the iterator does, whatever its functions give.
  With `exact n` it yields at most `n` more values, and exactly `n` when it is done; with
  `never` it is never done. A `filter` may leave out every value of an endless source, and a
  function may stop the iterator, so more holds only without both: then the forecast is
  `exact n` exactly when the iterator yields `n` more values and is done, and with `never` it
  yields without end. -/
def CompositeCostAgreement : Prop :=
  (forall (M : Reval) (C : Costing Part1Value) (v : DataValue) (w : Val Part1Value),
    (forall a, C.atomCost a = a.cost M) ->
    (forall k, C.mapKeyBytes k = MapKey.storedBytes k) ->
    v.toVal = some w ->
    Kalyx.Spec.Value.cost C w = v.cost M /\
    w.depth <= v.depth M /\
    ((forall a, List.Mem a v.atoms -> a.depth M = 0) -> w.depth = v.depth M) /\
    (Kalyx.Spec.Value.WellFormed w <-> v.keysAscend = true)) /\
  (forall M : Reval, exists C : Costing Part1Value,
    (forall a, C.atomCost a = a.cost M) /\ forall k, C.mapKeyBytes k = MapKey.storedBytes k) /\
  (forall w : Val Part1Value,
    Kalyx.Spec.Value.WellFormed w -> exists v : DataValue, v.toVal = some w) /\
  (forall M : Reval,
    let container (cs : List Storage) := storageAdd containerOverhead (storageSum cs)
    let entry (key : Nat) (v : DataValue) := storageAdd (keyExtra key) (v.cost M)
    (forall chars, (DataValue.text chars).cost M = stringCost chars) /\
    (forall vs, (DataValue.list vs).cost M = container (vs.map fun v => v.cost M)) /\
    (forall vs, (DataValue.tuple vs).cost M = container (vs.map fun v => v.cost M)) /\
    (forall es, (DataValue.record es).cost M =
      container (es.map fun e => entry e.1.bytes.length e.2)) /\
    (forall es, (DataValue.map es).cost M =
      container (es.map fun e => entry (MapKey.storedBytes e.1) e.2)) /\
    (forall s, (DataValue.iterator (.leaf s)).cost M =
      container ((Stage.leaf s).own :: (s.held .list).map fun v => v.cost M)) /\
    (forall l r p, storageAdd containerOverhead ((DataValue.iterator (.zip l r p)).cost M) =
      storageAdd (storageAdd ((DataValue.iterator l).cost M) ((DataValue.iterator r).cost M))
        (storageSum ((Stage.zip l r p).own :: p.toList.map fun v => v.cost M))) /\
    (forall k s f, (DataValue.iterator (.apply k s f)).cost M =
      storageAdd ((DataValue.iterator s).cost M)
        (storageAdd (Stage.apply k s f).own ((DataValue.function f).cost M))) /\
    (forall t, (DataValue.program t).cost M = storageAdd containerOverhead t.cost) /\
    Forecast.never.bytes = 0 /\ Forecast.unknown.bytes = 0) /\
  (forall (apply : Applying) (s : Stage DataValue), (DataValue.iterator s).WellFormed ->
    let done (m : Nat) := ((s.after apply m).advance apply).1 = .done
    (forall n m, s.forecast = .exact n ->
      s.yielded apply m <= n /\ (done m -> s.yielded apply m = n)) /\
    (forall m, s.forecast = .never -> Not (done m)) /\
    (s.filterless = true -> (forall f v, Ne (apply f v) none) ->
      (forall n, s.forecast = .exact n <-> exists m, s.yielded apply m = n /\ done m) /\
      (s.forecast = .never -> forall n, exists m, s.yielded apply m = n)))

end Kalyx.Statements.Encoding

end
