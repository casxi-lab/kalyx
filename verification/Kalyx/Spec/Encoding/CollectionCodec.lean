module

public import Kalyx.Spec.Encoding.Collections

/-!
# Stable value encoding: the codec of collection values and iterators

The total canonical encoder and the strict decoder of `DataValue`, which cover the 44
kinds of the first part and the six of the second
(`docs/components/encoding/contract.md`, `ENC-R02` to `ENC-R07`, `ENC-R12`). An atom
is written and read by the codec of the first part, which is unchanged.

* `DataValue.encodeBody` writes the tag of a value and its payload; an iterator is the
  table of its stages (`Stage.rows`), so every stage follows its children.
* `DataValue.decode` works in the order of the first part: the version byte, the tag,
  the length of the input, the body, trailing bytes, and last whether the library can
  hold the value.
* A container or an iterator first compares the nesting depth with what is left of
  `maxDepth`, then charges `(1, 8)`, then reads its count, which is at most the nodes that
  are left, and then reads and charges its parts one after the other: the key of an
  entry before its value, and a stage after the values inside it.
* The state of a stage and the order of two keys are checked as soon as they are
  read, and fail with `invalid`; a limit that is exceeded before that point fails with
  `ResourceLimit`.

The four reserved tags fail with `unsupported` wherever a value may stand. The kinds and
the stages of the third part, `0x4A`, `0x4B`, `0x4D` and the stage tags `0x05` and
`0x06`, are unknown here and fail with `invalid`.
-/

@[expose] public section

namespace Kalyx.Spec.Encoding

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Value (Limits MapKey ValueKind containerOverhead keyExtra stringCost)

/-! ## Encoder -/

/-- Wire encoding of a string: the length of its UTF-8 bytes, then the bytes. -/
def encodeText (chars : List Char) : List Byte :=
  encodeNat (utf8 chars).length ++ utf8 chars

/-- Wire encoding of a map key: the tag of its kind, then the key. -/
def encodeMapKey (k : MapKey) : List Byte :=
  k.tag :: match k with
  | .bool b => [if b then 0x01 else 0x00]
  | .integer z => encodeInt z
  | .text s => encodeText s.toList

/-- A tag, the number of parts, and the parts one after the other. -/
def encodeParts (tag : Byte) (parts : List (List Byte)) : List Byte :=
  tag :: encodeNat parts.length ++ parts.flatten

/-- Wire encoding of a flag: `0x00` or `0x01`. -/
def flagByte (b : Bool) : Byte :=
  if b then 0x01 else 0x00

/-- Wire encoding of a leaf stage. A source is written as the list that it is, and `k`
always; the number of positions is not written, since the kind, the sources and `k`
determine it. -/
def encodeLeaf (s : LeafStage (List Byte)) : List Byte :=
  s.tag :: match s with
  | .cursor items index => encodeParts 0x45 items ++ encodeNat index
  | .range next stop step => encodeInt next ++ encodeInt stop ++ encodeInt step
  | .count next step => encodeInt next ++ encodeInt step
  | .enumeration kind sources k positions done =>
    kind.byte :: encodeNat sources.length ++ sources.flatMap (encodeParts 0x45) ++
      encodeNat k ++ positions.flatMap encodeNat ++ [flagByte done]
  | .repeats value => value

/-- Wire encoding of one row of a stage table. -/
def encodeRow : StageRow (List Byte) -> List Byte
  | .leaf s => encodeLeaf s
  | .zip left right pending =>
    zipTag :: encodeNat left ++ encodeNat right ++
      match pending with
      | none => [flagByte false]
      | some value => flagByte true :: value

/-- Wire encoding of the body of a value, starting with its tag and without the version
byte. It writes the value as it stands; `DataValue.encode` canonicalizes first. -/
def DataValue.encodeBody : DataValue -> List Byte :=
  DataValue.fold {
    atom := Encoding.encodeBody
    text := fun chars => 0x44 :: encodeText chars
    list := encodeParts 0x45
    tuple := encodeParts 0x46
    record := fun es => encodeParts 0x47 (es.map fun e => encodeIdent e.1 ++ e.2)
    map := fun es => encodeParts 0x48 (es.map fun e => encodeMapKey e.1 ++ e.2)
    iterator := fun root => encodeParts 0x49 ((root.rows 0).map encodeRow) }

/-- Total canonical encoder of the data values of the first two parts (`ENC-R02`). -/
def DataValue.encode (v : DataValue) : List Byte :=
  version :: v.canonicalize.encodeBody

/-! ## Readers of the parts -/

/-- A reader that charges what it reads against a remaining budget. -/
abbrev Reader (A : Type) :=
  Storage -> List Byte -> Dec (Prod A (Prod Storage (List Byte)))

/-- Read a string of at most `limit` bytes; bytes that are not UTF-8 fail with
`invalid`. -/
def decodeText (limit : Nat) (bs : List Byte) : Dec (Prod (List Char) (List Byte)) :=
  (readSize .inputBytes limit bs).bind fun p =>
    (readBytes p.1 p.2).bind fun q =>
      match decodeUtf8 q.1 with
      | none => .error .invalid
      | some chars => .ok (chars, q.2)

/-- Decode a flag byte. -/
def flagOfByte : Byte -> Dec Bool
  | 0x00 => .ok false
  | 0x01 => .ok true
  | _ => .error .invalid

/-- Read a map key. A key tag above `0x02` fails with `invalid`, and so does a truth key
that is neither `0x00` nor `0x01`. -/
def decodeMapKey (W : WireLimits) : List Byte -> Dec (Prod MapKey (List Byte))
  | 0x00 :: bs => (readEnumByte flagOfByte bs).map fun p => (.bool p.1, p.2)
  | 0x01 :: bs => (decodeInt W.maxIntegerBits false bs).map fun p => (.integer p.1, p.2)
  | 0x02 :: bs => (decodeText W.maxInputBytes bs).map fun p => (.text (String.ofList p.1), p.2)
  | _ => .error .invalid

/-- Read `n` parts, each charged before the next one is read. -/
def readMany {A : Type} (read : Reader A) : Nat -> Reader (List A)
  | 0, b, bs => .ok ([], b, bs)
  | n + 1, b, bs =>
    (read b bs).bind fun p =>
      (readMany read n p.2.1 p.2.2).map fun q => (p.1 :: q.1, q.2)

/-- Read `n` entries of a record or a map. A key that is not greater than the one before
it fails with `invalid`; otherwise it is charged with `(0, bytes key)`, and its value is
read. -/
def readEntries {K : Type} (readKey : List Byte -> Dec (Prod K (List Byte)))
    (lt : K -> K -> Bool) (bytes : K -> Nat) (read : Reader DataValue) :
    Option K -> Nat -> Reader (List (Prod K DataValue))
  | _, 0, b, bs => .ok ([], b, bs)
  | before, n + 1, b, bs =>
    (readKey bs).bind fun pk =>
      (need (before.all (fun k => lt k pk.1) = true) .invalid).bind fun _ =>
        (charge (keyExtra (bytes pk.1)) b).bind fun b1 =>
          (read b1 pk.2).bind fun pv =>
            (readEntries readKey lt bytes read (some pk.1) n pv.2.1 pv.2.2).map fun q =>
              ((pk.1, pv.1) :: q.1, q.2)

/-! ## Readers of stage tables -/

/-- Read the source of a cursor or an enumeration with the reader of values. Only a list
can stand here: any other tag fails with `invalid` whatever follows it, except that a
reserved tag fails with `unsupported` as everywhere. -/
def readSource (read : Reader DataValue) : Reader (List DataValue)
  | _, [] => .error .invalid
  | b, tag :: bs =>
    match ReservedSlot.ofTag? tag with
    | some _ => .error .unsupported
    | none =>
      (need (tag = 0x45) .invalid).bind fun _ =>
        (read b (tag :: bs)).bind fun p =>
          match p.1 with
          | .list items => .ok (items, p.2)
          | _ => .error .invalid

/-- Read one position for each axis. -/
def readPositions : List Nat -> List Byte -> Dec (Prod (List Nat) (List Byte))
  | [], bs => .ok ([], bs)
  | n :: lengths, bs =>
    (readField .invalid n bs).bind fun p =>
      (readPositions lengths p.2).map fun q => (p.1 :: q.1, q.2)

/-- Read the state of an enumeration: kind, sources, `k`, positions and `done`. The
number of sources is at most the nodes that are left, since every source costs one. -/
def readEnumeration (read : Reader DataValue) : Reader (LeafStage DataValue) := fun b bs =>
  (readEnumByte EnumKind.ofByte bs).bind fun pe =>
    (readSize .nodes b.nodes pe.2).bind fun pn =>
      (readMany (readSource read) pn.1 b pn.2).bind fun ps =>
        (readField .invalid (pe.1.maxChosen ps.1) ps.2.2).bind fun pk =>
          (readPositions ((pe.1.axes ps.1 pk.1).map List.length) pk.2).bind fun pp =>
            (readEnumByte flagOfByte pp.2).map fun pd =>
              (.enumeration pe.1 ps.1 pk.1 pp.1 pd.1, ps.2.1, pd.2)

/-- Read one row of a stage table after `before` rows. A stage tag other than the six
fails with `invalid`. The values inside the stage are charged here, the stage itself is
not. -/
def readRow (W : WireLimits) (read : Reader DataValue) (before : Nat) :
    Reader (StageRow DataValue)
  | _, [] => .error .invalid
  | b, tag :: bs =>
    let integer := decodeInt W.maxIntegerBits false
    if tag = 0x00 then
      (readSource read b bs).bind fun ps =>
        (readField .invalid ps.1.length ps.2.2).map fun pi =>
          (.leaf (.cursor ps.1 pi.1), ps.2.1, pi.2)
    else if tag = 0x01 then
      (integer bs).bind fun pn => (integer pn.2).bind fun pe => (integer pe.2).map fun ps =>
        (.leaf (.range pn.1 pe.1 ps.1), b, ps.2)
    else if tag = 0x02 then
      (integer bs).bind fun pn => (integer pn.2).map fun ps => (.leaf (.count pn.1 ps.1), b, ps.2)
    else if tag = zipTag then
      (readField .invalid before bs).bind fun pl =>
        (readField .invalid before pl.2).bind fun pr =>
          (readEnumByte flagOfByte pr.2).bind fun pf =>
            if pf.1 then
              (read b pf.2).map fun pv => (.zip pl.1 pr.1 (some pv.1), pv.2)
            else .ok (.zip pl.1 pr.1 none, b, pf.2)
    else if tag = 0x04 then
      (readEnumeration read b bs).map fun p => (.leaf p.1, p.2)
    else if tag = 0x07 then
      (read b bs).map fun p => (.leaf (.repeats p.1), p.2)
    else .error .invalid

/-- Read `n` rows onto a stack of finished trees, latest first, where `depth` is what is
left of `maxDepth`. After each row the tree that it completes must exist: its children are
the trees that it names and its state is legal, or it fails with `invalid`. Then its depth
is compared, and the stage is charged. -/
def readStages (M : Reval) (W : WireLimits) (read : Reader DataValue) (depth : Nat) :
    Nat -> List (Stage DataValue) -> Reader (List (Stage DataValue))
  | 0, stack, b, bs => .ok (stack, b, bs)
  | n + 1, stack, b, bs =>
    (readRow W read (rowsOf stack) b bs).bind fun p =>
      match pushRow stack p.1 with
      | none | some [] => .error .invalid
      | some (root :: rest) =>
        (need (root.rootLegal = true) .invalid).bind fun _ =>
          (need ((DataValue.iterator root).depth M <= depth) (.resourceLimit .depth)).bind fun _ =>
            (charge root.own p.2.1).bind fun b1 =>
              readStages M W read depth n (root :: rest) b1 p.2.2

/-! ## Decoder -/

/-- Whether a tag is the one of a container or an iterator, `0x45` to `0x49`. -/
def isNestingTag (tag : Byte) : Bool :=
  decide (0x45 <= tag) && decide (tag <= 0x49)

/-- Read the payload of a container or an iterator with `n` parts after its tag, its cost
`(1, 8)` and its count. `read` is the reader of the values inside, and `depth` is what is
left of `maxDepth` for this value. -/
def readParts (M : Reval) (W : WireLimits) (read : Reader DataValue) (depth : Nat) (tag : Byte)
    (n : Nat) : Reader DataValue := fun b bs =>
  if tag = 0x45 then (readMany read n b bs).map fun p => (.list p.1, p.2)
  else if tag = 0x46 then (readMany read n b bs).map fun p => (.tuple p.1, p.2)
  else if tag = 0x47 then
    (readEntries (decodeIdent .inputBytes W.maxInputBytes) Ident.ltDec (fun x => x.bytes.length)
      read none n b bs).map fun p => (.record p.1, p.2)
  else if tag = 0x48 then
    (readEntries (decodeMapKey W) MapKey.ltDec MapKey.storedBytes read none n b bs).map fun p =>
      (.map p.1, p.2)
  else
    (readStages M W read depth n [] b bs).bind fun p =>
      match p.1 with
      | [root] => .ok (.iterator root, p.2)
      | _ => .error .invalid

/-- Decode one value body, starting at its tag, where `depth` is what is left of
`maxDepth`. An atom is read by the first part under all its limits, and its own depth is
compared with `depth` afterwards. -/
def DataValue.decodeAt (M : Reval) (W : WireLimits) (depth : Nat) : Reader DataValue
  | _, [] => .error .invalid
  | b, tag :: bs =>
    match ReservedSlot.ofTag? tag with
    | some _ => .error .unsupported
    | none =>
      if tag = 0x44 then
        (decodeText W.maxInputBytes bs).bind fun p =>
          (charge (stringCost p.1) b).map fun b1 => (.text p.1, b1, p.2)
      else if isNestingTag tag = true then
        match depth with
        | 0 => .error (.resourceLimit .depth)
        | d + 1 =>
          (charge containerOverhead b).bind fun b0 =>
            (readSize .nodes b0.nodes bs).bind fun pn =>
              readParts M W (DataValue.decodeAt M W d) (d + 1) tag pn.1 b0 pn.2
      else
        (decodeValue M W b (tag :: bs)).bind fun p =>
          (need (p.1.depth M <= depth) (.resourceLimit .depth)).map fun _ => (.atom p.1, p.2)

/-- Whether a byte is the tag of a kind of the first two parts. -/
def isDataTag (b : Byte) : Bool :=
  match ValueKind.ofTag? b with
  | some k => encodingPartOf k != .part3
  | none => false

/-- Decode a complete value body under `L`, rejecting trailing bytes and then a value that
the library cannot hold with `invalid`. -/
def DataValue.decodeBody (M : Reval) (L : Limits) (bs : List Byte) : Dec DataValue :=
  (DataValue.decodeAt M (wireLimits L) L.maxDepth (Storage.mk L.maxNodes L.maxStorageBytes)
      bs).bind fun p =>
    (need (p.2.2 = []) .invalid).bind fun _ =>
      (need (p.1.Accepted M) .invalid).bind fun _ => .ok p.1

/-- Strict top-level decoder of the data values of the first two parts, with the checks and
their order of `Kalyx.Spec.Encoding.decode`. -/
def DataValue.decode (M : Reval) (L : Limits) : List Byte -> Dec DataValue
  | v :: tag :: rest =>
    (need (v = version) .invalid).bind fun _ =>
      match ReservedSlot.ofTag? tag with
      | some _ => .error .unsupported
      | none =>
        (need (isDataTag tag = true) .invalid).bind fun _ =>
          (need (rest.length + 2 <= L.maxInputBytes) (.resourceLimit .inputBytes)).bind fun _ =>
            DataValue.decodeBody M L (tag :: rest)
  | _ => .error .invalid

/-- Parameterized content digest (`ENC-R09`) of a value of the first two parts. -/
def DataValue.digest {D : Type} (hash : List Byte -> D) (v : DataValue) : D :=
  hash v.encode

/-- A value fits `L` for top-level decoding when it fits the body limits and the length of
its encoding fits `maxInputBytes`. -/
def DataValue.Fits (M : Reval) (L : Limits) (v : DataValue) : Prop :=
  v.FitsBody M L /\ v.encodeBody.length + 1 <= L.maxInputBytes

/-- The input made of a stage table: the version byte, the tag `0x49`, the number of rows
and the rows, whether or not the table is one of a tree. -/
def encodeTable (rows : List (StageRow DataValue)) : List Byte :=
  version :: encodeParts 0x49 (rows.map fun row => encodeRow (row.map DataValue.encodeBody))

end Kalyx.Spec.Encoding

end
