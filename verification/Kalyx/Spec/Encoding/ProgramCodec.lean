module

public import Kalyx.Spec.Encoding.Collections

/-!
# Stable value encoding: the codec of syntax and random streams

The encoder and the reader of the syntax of programs and user functions, and of the
payload of a random stream (`0x4D`), with the parts that they share with the other values
(`docs/components/encoding/contract.md#composite-iterators-user-functions-and-programs`).

* `SyntaxTree.encode` writes each node before its children: its code, its own data
  (`Shape.encode`), and then the children in the order of `Shape.children`.
* `readSyntax` reads the tree of one position. The position is known from the parent, so a
  code that it does not take fails with `invalid` as soon as it is read.
* A node is read in this order: its code; the nesting depth; its own data, with each number
  of parts at most the nodes that are left, and a repeated name or key failing with
  `invalid` where it is read; the other conditions on these data (`Shape.legal`); its whole
  cost, charged once; and then its children one after the other. A statement adds
  no depth of its own, except that the body of a local function is one level below it. A
  block has no code.
* The names with a meaning of their own and the commands that a program may run are not
  looked at here. `DataValue.decode` checks them after every limit.
-/

@[expose] public section

namespace Kalyx.Spec.Encoding

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Value (MapKey)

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

/-- Wire encoding of a flag: `0x00` or `0x01`. -/
def flagByte (b : Bool) : Byte :=
  if b then 0x01 else 0x00

/-- Wire encoding of an operand of a command: `0x00` for a value, which is written as a child
node, and `0x01` with the word for a word. -/
def Operand.encode : Operand -> List Byte
  | .value => [0x00]
  | .word w => 0x01 :: encodeIdent w

/-- Wire encoding of the head of a definition: name, mode, number of parameters, and the
parameters. -/
def FunctionHead.encode (head : FunctionHead) : List Byte :=
  encodeIdent head.name ++ codeIn modes head.mode ::
    encodeNat head.params.length ++ head.params.flatMap encodeIdent

/-- Wire encoding of the own data of a node, without its code. A shape that may have any
number of children writes their number, or that of its operands, and every other shape writes
none. -/
def Shape.encode : Shape -> List Byte
  | .number num den => encodeNat num ++ encodeNat den
  | .constant c => [c.byte]
  | .symbol x | .derivative x | .letIn x | .forIn x => encodeIdent x
  | .sum ops => encodeNat (ops.length + 1) ++ ops.map (codeIn sumOps)
  | .product ops => encodeNat (ops.length + 1) ++ ops.map (codeIn productOps)
  | .call f count | .usercall f count => encodeIdent f ++ encodeNat count
  | .substitute names | .record names => encodeNat names.length ++ names.flatMap encodeIdent
  | .truth b | .ctrue b => [flagByte b]
  | .text chars => encodeText chars
  | .list count | .tuple count | .and count | .or count | .block count => encodeNat count
  | .map keys => encodeNat keys.length ++ keys.flatMap encodeMapKey
  | .comparison relation => [codeIn relations relation]
  | .property p => [codeIn properties p]
  | .localfn head => head.encode
  | .commandcall command operands =>
    encodeNat command.bytes.length ++ command.bytes ++
      encodeNat operands.length ++ operands.flatMap Operand.encode
  | .undefined | .negate | .power | .piecewise | .root | .croot | .defined | .not | .expr | .ret
  | .ifThen => []

/-- Wire encoding of a tree. -/
def SyntaxTree.encode : SyntaxTree -> List Byte :=
  SyntaxTree.fold fun shape children => shape.code.toList ++ shape.encode ++ children.flatten

/-- The code of the algorithm that a stream draws with. There is one, and the byte keeps
room for others. -/
def streamAlgorithm : Byte := 0x01

/-- Wire encoding of the state of a stream: algorithm, 32 bytes of key, counter, number of
labels, and the labels. -/
def StreamState.encode (g : StreamState) : List Byte :=
  streamAlgorithm :: g.key.map UInt8.toNat ++ encodeNat g.counter ++
    encodeNat g.path.length ++ g.path.flatMap encodeNat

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

/-- Read `n` parts that charge nothing. -/
def readList {A : Type} (read : List Byte -> Dec (Prod A (List Byte))) :
    Nat -> List Byte -> Dec (Prod (List A) (List Byte))
  | 0, bs => .ok ([], bs)
  | n + 1, bs => (read bs).bind fun p => (readList read n p.2).map fun q => (p.1 :: q.1, q.2)

/-- Read an identifier. -/
def readName (W : WireLimits) : List Byte -> Dec (Prod Ident (List Byte)) :=
  decodeIdent .inputBytes W.maxInputBytes

/-- Read the name of a command, with the checks of `decodeIdent` in the same order. -/
def readCommandName (W : WireLimits) (bs : List Byte) : Dec (Prod CommandName (List Byte)) :=
  (decodeText W.maxInputBytes bs).bind fun p =>
    if h : validCommand (String.ofList p.1) = true then
      .ok (CommandName.mk (String.ofList p.1) h, p.2)
    else .error .invalid

/-- Read an operand of a command: its kind, and the text of a word. -/
def readOperand (W : WireLimits) : List Byte -> Dec (Prod Operand (List Byte))
  | 0x00 :: bs => .ok (.value, bs)
  | 0x01 :: bs => (readName W bs).map fun p => (.word p.1, p.2)
  | _ => .error .invalid

/-- Read `n` names or keys that charge nothing. One that is among `before` or that repeats an
earlier one fails with `invalid` where it is read. -/
def readFresh {A : Type} [BEq A] (read : List Byte -> Dec (Prod A (List Byte))) :
    List A -> Nat -> List Byte -> Dec (Prod (List A) (List Byte))
  | _, 0, bs => .ok ([], bs)
  | before, n + 1, bs =>
    (read bs).bind fun p =>
      (need (before.contains p.1 = false) .invalid).bind fun _ =>
        (readFresh read (p.1 :: before) n p.2).map fun q => (p.1 :: q.1, q.2)

/-- Read a number of names or keys, at most `nodes`, and then `readFresh`. -/
def readDistinct {A : Type} [BEq A] (nodes : Nat) (read : List Byte -> Dec (Prod A (List Byte)))
    (before : List A) (bs : List Byte) : Dec (Prod (List A) (List Byte)) :=
  (readSize .nodes nodes bs).bind fun p => readFresh read before p.1 p.2

/-- Read a number of operands, at most `nodes`, and then the operators between them. The
numbers 0 and 1 give no operators, which is not legal. -/
def readOperators {A : Type} (nodes : Nat) (table : List A) (bs : List Byte) :
    Dec (Prod (List A) (List Byte)) :=
  (readSize .nodes nodes bs).bind fun p => readList (readEnumByte (entryAt table)) (p.1 - 1) p.2

/-- Read the head of a definition. A parameter that repeats an earlier one or the name of the
function fails with `invalid` where it is read. -/
def readHead (W : WireLimits) (nodes : Nat) (bs : List Byte) :
    Dec (Prod FunctionHead (List Byte)) :=
  (readName W bs).bind fun pn =>
    (readEnumByte (entryAt modes) pn.2).bind fun pm =>
      (readDistinct nodes (readName W) [pn.1] pm.2).map fun ps => (.mk pn.1 pm.1 ps.1, ps.2)

/-! ## Reader of syntax -/

/-- Read the own data of the node with a code, `none` for a block, where `nodes` are the
nodes that are left. A code outside the table fails with `invalid`. -/
def readShape (W : WireLimits) (nodes : Nat) (code : Option Byte) (bs : List Byte) :
    Dec (Prod Shape (List Byte)) :=
  let count (make : Nat -> Shape) := (readSize .nodes nodes bs).map fun p => (make p.1, p.2)
  let name (make : Ident -> Shape) := (readName W bs).map fun p => (make p.1, p.2)
  let nameCount (make : Ident -> Nat -> Shape) :=
    (readName W bs).bind fun p => (readSize .nodes nodes p.2).map fun q => (make p.1 q.1, q.2)
  let names (make : List Ident -> Shape) :=
    (readDistinct nodes (readName W) [] bs).map fun p => (make p.1, p.2)
  let flag (make : Bool -> Shape) := (readEnumByte flagOfByte bs).map fun p => (make p.1, p.2)
  match code with
  | none => count .block
  | some 0x00 =>
    (readNatBits W.maxIntegerBits bs).bind fun p =>
      (readNatBits W.maxIntegerBits p.2).map fun q => (.number p.1 q.1, q.2)
  | some 0x01 => (readEnumByte NamedConstant.ofByte bs).map fun p => (.constant p.1, p.2)
  | some 0x02 => .ok (.undefined, bs)
  | some 0x03 => name .symbol
  | some 0x04 => .ok (.negate, bs)
  | some 0x05 => .ok (.power, bs)
  | some 0x06 => (readOperators nodes sumOps bs).map fun p => (.sum p.1, p.2)
  | some 0x07 => (readOperators nodes productOps bs).map fun p => (.product p.1, p.2)
  | some 0x08 => nameCount .call
  | some 0x09 => .ok (.piecewise, bs)
  | some 0x0A => name .derivative
  | some 0x0B => names .substitute
  | some 0x0C => .ok (.root, bs)
  | some 0x0D => .ok (.croot, bs)
  | some 0x0E => flag .truth
  | some 0x0F => (decodeText W.maxInputBytes bs).map fun p => (.text p.1, p.2)
  | some 0x10 => count .list
  | some 0x11 => count .tuple
  | some 0x12 => names .record
  | some 0x13 => (readDistinct nodes (decodeMapKey W) [] bs).map fun p => (.map p.1, p.2)
  | some 0x14 => flag .ctrue
  | some 0x15 => (readEnumByte (entryAt relations) bs).map fun p => (.comparison p.1, p.2)
  | some 0x16 => (readEnumByte (entryAt properties) bs).map fun p => (.property p.1, p.2)
  | some 0x17 => .ok (.defined, bs)
  | some 0x18 => .ok (.not, bs)
  | some 0x19 => count .and
  | some 0x1A => count .or
  | some 0x1B => .ok (.expr, bs)
  | some 0x1C => name .letIn
  | some 0x1D => (readHead W nodes bs).map fun p => (.localfn p.1, p.2)
  | some 0x1E => name .forIn
  | some 0x1F => .ok (.ret, bs)
  | some 0x20 => .ok (.ifThen, bs)
  | some 0x21 => nameCount .usercall
  | some 0x22 =>
    (readCommandName W bs).bind fun p =>
      (readSize .nodes nodes p.2).bind fun q =>
        (readList (readOperand W) q.1 q.2).map fun r => (.commandcall p.1 r.1, r.2)
  | some _ => .error .invalid

/-- Read the code of a node, which a position with a block does not have. The code of a shape
that the position does not take fails with `invalid`. -/
def readCode (p : Position) (bs : List Byte) : Dec (Prod (Option Byte) (List Byte)) :=
  if p.takesBlock then .ok (none, bs)
  else
    match bs with
    | [] => .error .invalid
    | code :: rest =>
      (need (p.admits (some code) = true) .invalid).map fun _ => (some code, rest)

/-- Read one tree for each position, each charged before the next one is read. -/
def readTrees (read : Position -> Reader SyntaxTree) : List Position -> Reader (List SyntaxTree)
  | [], b, bs => .ok ([], b, bs)
  | p :: ps, b, bs =>
    (read p b bs).bind fun q =>
      (readTrees read ps q.2.1 q.2.2).map fun r => (q.1 :: r.1, r.2)

/-- Read a node and, with `read`, its child nodes. -/
def readNode (W : WireLimits) (read : Position -> Reader SyntaxTree) (p : Position) :
    Reader SyntaxTree := fun b bs =>
  (readCode p bs).bind fun pc =>
    (readShape W b.nodes pc.1 pc.2).bind fun ps =>
      (need (ps.1.legal = true) .invalid).bind fun _ =>
        (charge ps.1.cost b).bind fun b1 =>
          (readTrees read (ps.1.children p) b1 ps.2).map fun q => (.node ps.1 q.1, q.2)

/-- Read the tree of a position, where `depth` is what is left of `maxDepth`. The body of a
function stands one level below the function, and the statements of a block at the level of
the block, so that what stands in a statement is one level below the block. -/
def readSyntax (W : WireLimits) : Nat -> Position -> Reader SyntaxTree
  | 0, .body _ => fun _ _ => .error (.resourceLimit .depth)
  | 0, p => fun _ bs => (readCode p bs).bind fun _ => .error (.resourceLimit .depth)
  | d + 1, .body mode => readSyntax W d (Position.body mode).inner
  | d + 1, .block => readNode W (readNode W (readSyntax W d)) .block
  | d + 1, p => readNode W (readSyntax W d) p

/-! ## Reader of streams -/

/-- Read a number of a stream, at most `W.iterations`, the largest `u64`. -/
def readCounter (W : WireLimits) : List Byte -> Dec (Prod Nat (List Byte)) :=
  readSize .integerBits W.iterations

/-- Read the state of a stream after its tag. The number of labels is compared with
`maxDepth`, since each label is one step into a tree of streams; the depth of the stream as a
value is 0 all the same. Its whole cost is charged before the labels are read. The last test
always succeeds, since `readBytes 32` reads 32 bytes. -/
def readStream (W : WireLimits) : Reader StreamState
  | _, [] => .error .invalid
  | b, algorithm :: bs =>
    (need (algorithm = streamAlgorithm) .invalid).bind fun _ =>
      (readBytes 32 bs).bind fun pk =>
        (readCounter W pk.2).bind fun pc =>
          (readSize .depth W.maxDepth pc.2).bind fun pn =>
            (charge (Storage.mk 1 (48 + 8 * pn.1)) b).bind fun b1 =>
              (readList (readCounter W) pn.1 pn.2).bind fun pl =>
                if h : (pk.1.map UInt8.ofNat).length = 32 then
                  .ok (.mk (pk.1.map UInt8.ofNat) h pc.1 pl.1, b1, pl.2)
                else .error .invalid

end Kalyx.Spec.Encoding

end
