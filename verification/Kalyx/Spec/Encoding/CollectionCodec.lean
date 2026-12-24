module

public import Kalyx.Spec.Encoding.ProgramCodec

/-!
# Stable value encoding: the codec of composite values

The total canonical encoder and the strict decoder of `DataValue`, which cover the 53
kinds of the three parts
(`docs/components/encoding/contract.md`, `ENC-R02` to `ENC-R07`, `ENC-R12`). An atom
is written and read by the codec of the first part, which is unchanged, and the syntax of a
function or a program and the state of a stream by `Kalyx.Spec.Encoding.ProgramCodec`.

* `DataValue.encodeBody` writes the tag of a value and its payload; an iterator is the
  table of its stages (`Stage.rows`), so every stage follows its children.
* `DataValue.decode` works in the order of the first part: the version byte, the tag,
  the length of the input, the body, trailing bytes, and last whether the library can
  hold the value (`DataValue.Accepted`), which takes the table of the commands that a
  program may run.
* A container or an iterator first compares the nesting depth with what is left of
  `maxDepth`, then charges `(1, 8)`, then reads its count, which is at most the nodes that
  are left, and then reads and charges its parts one after the other: the key of an
  entry before its value, and a stage after the values inside it.
* A function first compares the nesting depth, then is read like a local function, and then
  its captures like the entries of a record. A program first compares the nesting depth,
  then charges `(1, 8)`, and then its block is read. A function inside a stage is written
  and read like a function value without its tag.
* The state of a stage and the order of two keys are checked as soon as they are
  read, and fail with `invalid`; a limit that is exceeded before that point fails with
  `ResourceLimit`.

The four reserved tags fail with `unsupported` wherever a value may stand.
-/

@[expose] public section

namespace Kalyx.Spec.Encoding

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Value (Limits MapKey ValueKind containerOverhead keyExtra stringCost)

/-! ## Encoder -/

/-- A tag, the number of parts, and the parts one after the other. -/
def encodeParts (tag : Byte) (parts : List (List Byte)) : List Byte :=
  tag :: encodeNat parts.length ++ parts.flatten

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

/-- Wire encoding of a user function without its tag: its definition as the one of a local
function, the number of its captures, and the captures like the entries of a record. -/
def encodeFunction (f : Func (List Byte)) : List Byte :=
  f.head.encode ++ f.body.encode ++
    encodeNat f.captures.length ++ f.captures.flatMap fun e => encodeIdent e.1 ++ e.2

/-- Wire encoding of one row of a stage table. -/
def encodeRow : StageRow (List Byte) -> List Byte
  | .leaf s => encodeLeaf s
  | .zip left right pending =>
    zipTag :: encodeNat left ++ encodeNat right ++
      match pending with
      | none => [flagByte false]
      | some value => flagByte true :: value
  | .apply kind source f => kind.tag :: encodeNat source ++ encodeFunction f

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
    iterator := fun root => encodeParts 0x49 ((root.rows 0).map encodeRow)
    function := fun f => 0x4A :: encodeFunction f
    program := fun body => 0x4B :: body.encode
    stream := fun g => 0x4D :: g.encode }

/-- Total canonical encoder of the data values (`ENC-R02`). -/
def DataValue.encode (v : DataValue) : List Byte :=
  version :: v.canonicalize.encodeBody

/-! ## Readers of the parts -/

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

/-- Read the number of the source row and the function of a stage that applies it, with the
reader of values: the function stands without its tag. -/
def readApply (read : Reader DataValue) (kind : ApplyKind) (before : Nat) :
    Reader (StageRow DataValue) := fun b bs =>
  (readField .invalid before bs).bind fun ps =>
    (read b (0x4A :: ps.2)).bind fun pf =>
      match pf.1 with
      | .function f => .ok (.apply kind ps.1 f, pf.2)
      | _ => .error .invalid

/-- Read one row of a stage table after `before` rows. A stage tag other than the eight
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
    else if tag = 0x05 then readApply read .map before b bs
    else if tag = 0x06 then readApply read .filter before b bs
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

/-- Read a function after its tag, where `depth` is what is left of `maxDepth` for this
value and `read` is the reader of its captures. The definition is read like the node of a
local function, whose code `0x1D` is not written here. -/
def readFunction (W : WireLimits) (read : Reader DataValue) (depth : Nat) :
    Reader DataValue := fun b bs =>
  (readNode W (readSyntax W depth) (.statement false) b (0x1D :: bs)).bind fun p =>
    match p.1 with
    | .node (.localfn head) [body] =>
      (readSize .nodes p.2.1.nodes p.2.2).bind fun pn =>
        (readEntries (readName W) Ident.ltDec (fun x => x.bytes.length) read none pn.1 p.2.1
          pn.2).map fun q => (.function (.mk head body q.1), q.2)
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
      else if tag = 0x4A then
        match depth with
        | 0 => .error (.resourceLimit .depth)
        | d + 1 => readFunction W (DataValue.decodeAt M W d) (d + 1) b bs
      else if tag = 0x4B then
        match depth with
        | 0 => .error (.resourceLimit .depth)
        | d + 1 =>
          (charge containerOverhead b).bind fun b0 =>
            (readSyntax W (d + 1) .block b0 bs).map fun p => (.program p.1, p.2)
      else if tag = 0x4D then (readStream W b bs).map fun p => (.stream p.1, p.2)
      else
        (decodeValue M W b (tag :: bs)).bind fun p =>
          (need (p.1.depth M <= depth) (.resourceLimit .depth)).map fun _ => (.atom p.1, p.2)

/-- Whether a byte is the tag of a kind. -/
def isDataTag (b : Byte) : Bool :=
  (ValueKind.ofTag? b).isSome

/-- Decode a complete value body under `L`, rejecting trailing bytes and then a value that
the library cannot hold with `invalid`. -/
def DataValue.decodeBody (M : Reval) (T : CommandTable) (L : Limits) (bs : List Byte) :
    Dec DataValue :=
  (DataValue.decodeAt M (wireLimits L) L.maxDepth (Storage.mk L.maxNodes L.maxStorageBytes)
      bs).bind fun p =>
    (need (p.2.2 = []) .invalid).bind fun _ =>
      (need (p.1.Accepted M T) .invalid).bind fun _ => .ok p.1

/-- Strict top-level decoder of the data values, with the checks and their order of
`Kalyx.Spec.Encoding.decode`. `T` are the commands that a program may run. -/
def DataValue.decode (M : Reval) (T : CommandTable) (L : Limits) : List Byte -> Dec DataValue
  | v :: tag :: rest =>
    (need (v = version) .invalid).bind fun _ =>
      match ReservedSlot.ofTag? tag with
      | some _ => .error .unsupported
      | none =>
        (need (isDataTag tag = true) .invalid).bind fun _ =>
          (need (rest.length + 2 <= L.maxInputBytes) (.resourceLimit .inputBytes)).bind fun _ =>
            DataValue.decodeBody M T L (tag :: rest)
  | _ => .error .invalid

/-- Parameterized content digest (`ENC-R09`) of a data value. -/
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
