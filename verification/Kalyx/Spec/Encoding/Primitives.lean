module

public import Kalyx.Spec.Value.Cost
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Rat.Lemmas

/-!
# Stable value encoding: wire carrier primitives and field readers

Carrier primitives for the canonical binary value encoding of kalyx
(`docs/components/encoding/contract.md#wire-format-and-primitives`):

* `Byte` and the four-way decoder rejection type `Rejection` (`invalid`,
  `resourceLimit`, `unverified`, `unsupported`), with `Storage` budget
  charging (`nodes` priority before `storageBytes`, matching
  `Kalyx.Spec.Value.checkStorage`).
* Little-endian base-255 unsigned varints closed by sentinel `0xFF`
  (`encodeNat`, `readDigits`, `readCapped`, `readField`, `readNatBits`),
  rejecting trailing zero digits and values beyond the digit cap.
* Signed integers (`encodeInt`, `decodeInt`, rejecting sign byte `>= 0x02`
  and negative zero `[0x01, 0xFF]`) and exact rational fractions
  (`RawFraction`, `encodeFraction`, `decodeFraction`, rejecting non-positive
  denominators and unreduced fractions).
* Fixed 8-byte big-endian `u64` carrier (`encodeU64BE`, `decodeU64BE`) used
  by finite IEEE 754 `binary64` values (`0x4C`).
* UTF-8 byte sequences (`utf8`, `decodeUtf8`, `encodeByteSeq`,
  `decodeByteSeq`) and strict ASCII identifiers (`validIdent`, `Ident`,
  `encodeIdent`, `decodeIdent`).
-/

@[expose] public section

namespace Kalyx.Spec.Encoding

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Value (storageAdd storageZero)

/-! ## Bytes, rejections, budgets, and checks -/

/-- A wire byte represented as a natural number. Only values `< 256` are valid
bytes; every decoder rejects any input entry `>= 256` with `invalid`. -/
abbrev Byte := Nat

/-- The four library rejection kinds of decoding
(`docs/components/encoding/contract.md#receiving-checks-limits-and-error-mapping`):
`invalid` (`FaultKind::InvalidEncoding`), `resourceLimit`
(`ErrorKind::ResourceLimit` naming its `LimitField`), `unverified`
(`FaultKind::VerificationFailure`), and `unsupported`
(`FaultKind::Unsupported`, reported for the four reserved tags `0xC0..=0xC3`). -/
inductive Rejection where
  | invalid
  | resourceLimit (field : LimitField)
  | unverified
  | unsupported
  deriving DecidableEq, Repr

/-- Whether a rejection is a `ResourceLimit` error (for any `LimitField`). -/
def Rejection.isResourceLimit : Rejection -> Bool
  | .resourceLimit _ => true
  | _ => false

/-- Result of a pure decoder or field reader. -/
abbrev Dec (A : Type) := Except Rejection A

/-- Extract the rejection kind of a decoder result, or `none` on success. -/
def rejection {A : Type} : Dec A -> Option Rejection
  | .ok _ => none
  | .error e => some e

/-- Predicate asserting that a decoder result failed with `ResourceLimit`. -/
def isResourceLimitDec {A : Type} (r : Dec A) : Prop :=
  exists f : LimitField, r = .error (.resourceLimit f)

/-- Componentwise partial order on `Storage` budgets. -/
def budgetLe (c b : Storage) : Bool :=
  decide (c.nodes <= b.nodes) && decide (c.bytes <= b.bytes)

/-- Charge a `(nodes, bytes)` cost `c` against remaining budget `b`.
Reports `LimitField.nodes` before `LimitField.storageBytes` when both
components exceed `b`, matching `Kalyx.Spec.Value.checkStorage`. -/
def charge (c b : Storage) : Dec Storage :=
  if b.nodes < c.nodes then .error (.resourceLimit .nodes)
  else if b.bytes < c.bytes then .error (.resourceLimit .storageBytes)
  else .ok (Storage.mk (b.nodes - c.nodes) (b.bytes - c.bytes))

/-- Guard a decidable condition, failing with rejection `k` when false. -/
def need (P : Prop) [Decidable P] (k : Rejection) : Dec Unit :=
  if P then .ok () else .error k

/-! ## Base-255 unsigned varints -/

/-- Radix of little-endian varint digits (`0x00..=0xFE`). -/
def digitBase : Nat := 255

/-- Terminating sentinel byte (`0xFF`) closing every varint. -/
def sentinel : Byte := 255

/-- Canonical base-255 varint encoding of `n`: little-endian digits in
`0x00..=0xFE` terminated by `0xFF`. Zero encodes as `[0xFF]`. -/
def encodeNat (n : Nat) : List Byte :=
  Nat.digits digitBase n ++ [sentinel]

/-- Number of base-255 digits of `n` (zero has `0` digits). -/
def digitCount (n : Nat) : Nat :=
  (Nat.digits digitBase n).length

/-- Read at most `cap` base-255 digits up to sentinel `0xFF`.
Unexpected EOF or bytes `> 255` fail with `invalid`; a digit beyond `cap`
fails immediately with `k` before inspecting subsequent bytes. -/
def readDigits (k : Rejection) : Nat -> List Byte -> Dec (Prod (List Nat) (List Byte))
  | _, [] => .error .invalid
  | cap, b :: rest =>
    if b = sentinel then .ok ([], rest)
    else if b < digitBase then
      match cap with
      | 0 => .error k
      | cap + 1 => (readDigits k cap rest).map fun p => (b :: p.1, p.2)
    else .error .invalid

/-- Read a canonical base-255 natural number of at most `cap` digits.
Rejects trailing zero digits (`0x00` immediately before `0xFF`) with
`invalid`. -/
def readCapped (k : Rejection) (cap : Nat) (bs : List Byte) : Dec (Prod Nat (List Byte)) :=
  (readDigits k cap bs).bind fun p =>
    if p.1.getLast? = some 0 then .error .invalid
    else .ok (Nat.ofDigits digitBase p.1, p.2)

/-- Read a bounded unsigned field `<= limit`, capping digits at
`digitCount limit` and rejecting values above `limit` with `k`. -/
def readField (k : Rejection) (limit : Nat) (bs : List Byte) : Dec (Prod Nat (List Byte)) :=
  (readCapped k (digitCount limit) bs).bind fun p =>
    (need (p.1 <= limit) k).bind fun _ => .ok p

/-- Read a declared count or size bounded by `limit`, reporting
`ResourceLimit` naming `field`. -/
def readSize (field : LimitField) (limit : Nat) (bs : List Byte) : Dec (Prod Nat (List Byte)) :=
  readField (.resourceLimit field) limit bs

/-- Digit cap for an unsigned magnitude of at most `B` bits: since `255 >= 2^7`,
any `B`-bit natural number has at most `(B + 6) / 7` base-255 digits. -/
def bitCap (B : Nat) : Nat :=
  (B + 6) / 7

/-- Whether natural number `n` fits within `B` bits (`Nat.size n <= B`). -/
def NatFits (B n : Nat) : Prop :=
  n.size <= B

/-- Read an unsigned integer magnitude within `B` bits, reporting
`ResourceLimit` naming `LimitField.integerBits`. -/
def readNatBits (B : Nat) (bs : List Byte) : Dec (Prod Nat (List Byte)) :=
  (readCapped (.resourceLimit .integerBits) (bitCap B) bs).bind fun p =>
    (need (p.1.size <= B) (.resourceLimit .integerBits)).bind fun _ => .ok p

/-! ## Signed integers and exact fractions -/

/-- Canonical wire encoding of a signed integer: sign byte (`0x00` for `>= 0`,
`0x01` for `< 0`) followed by the base-255 varint of `z.natAbs`. -/
def encodeInt (z : Int) : List Byte :=
  (if z < 0 then 1 else 0) :: encodeNat z.natAbs

/-- Reconstruct a signed integer from a validated sign byte `s` and magnitude `n`. -/
def ofSign (s n : Nat) : Int :=
  if s = 1 then -(n : Int) else (n : Int)

/-- Decode a canonical signed integer whose magnitude fits in `B` bits.
Rejects sign bytes `>= 0x02`, negative zero `[0x01, 0xFF]`, and zero when
`nonzero = true` with `invalid`. -/
def decodeInt (B : Nat) (nonzero : Bool) : List Byte -> Dec (Prod Int (List Byte))
  | [] => .error .invalid
  | s :: bs =>
    (need (s = 0 \/ s = 1) .invalid).bind fun _ =>
      (readNatBits B bs).bind fun p =>
        (need (Not (s = 1 /\ p.1 = 0)) .invalid).bind fun _ =>
          (need (Not (nonzero = true /\ p.1 = 0)) .invalid).bind fun _ =>
            .ok (ofSign s p.1, p.2)

/-- An exact rational representative with positive denominator (not required to
be reduced prior to canonicalization). -/
structure RawFraction where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving DecidableEq, Repr

/-- Whether a `RawFraction` is in canonical lowest terms (`gcd(|num|, den) = 1`).
Together with `den_pos`, zero has unique canonical form `0 / 1`. -/
def RawFraction.Reduced (f : RawFraction) : Prop :=
  Nat.Coprime f.num.natAbs f.den

/-- Decidable check for `RawFraction.Reduced`. -/
def RawFraction.isReduced (f : RawFraction) : Bool :=
  decide (Nat.Coprime f.num.natAbs f.den)

/-- Exact rational number denoted by `f`. -/
def RawFraction.toRat (f : RawFraction) : Rat :=
  mkRat f.num f.den

/-- Canonical lowest-terms reduction of `f` (`2/4` reduces to `1/2`, `0/5` to
`0/1`). -/
def RawFraction.reduce (f : RawFraction) : RawFraction :=
  let q := f.toRat
  RawFraction.mk q.num q.den q.den_pos

/-- Canonicalization preserves the denoted rational number. -/
theorem RawFraction.toRat_reduce (f : RawFraction) : f.reduce.toRat = f.toRat := by
  simp [RawFraction.reduce, RawFraction.toRat]

/-- Reduction always yields a reduced fraction. -/
theorem RawFraction.reduced_reduce (f : RawFraction) : f.reduce.Reduced :=
  f.toRat.reduced

/-- Bit-width measure of a fraction: `max 1 (max |num|.size den.size)`. -/
def ratBits (f : RawFraction) : Nat :=
  max 1 (max f.num.natAbs.size f.den.size)

/-- Whether both numerator and denominator of `f` fit within `B` bits. -/
def FractionFits (B : Nat) (f : RawFraction) : Prop :=
  f.num.natAbs.size <= B /\ f.den.size <= B

/-- Canonical wire encoding of a reduced fraction: signed numerator followed by
unsigned denominator. -/
def encodeFraction (f : RawFraction) : List Byte :=
  encodeInt f.num ++ encodeNat f.den

/-- Decode a canonical reduced fraction within `B` bits, rejecting zero
denominators, unreduced fractions, and (when `nonzero = true`) zero
numerators with `invalid`. -/
def decodeFraction (B : Nat) (nonzero : Bool) (bs : List Byte) :
    Dec (Prod RawFraction (List Byte)) :=
  (decodeInt B nonzero bs).bind fun pn =>
    (readNatBits B pn.2).bind fun pd =>
      if hpos : 0 < pd.1 then
        (need (Nat.Coprime pn.1.natAbs pd.1) .invalid).bind fun _ =>
          .ok (RawFraction.mk pn.1 pd.1 hpos, pd.2)
      else .error .invalid

/-! ## Fixed 8-byte big-endian unsigned 64-bit integers -/

/-- Encode the low 64 bits of `bits` as 8 big-endian bytes (most significant
byte first). -/
def encodeU64BE (bits : Nat) : List Byte :=
  (List.range 8).map fun i => (bits / 2 ^ (8 * (7 - i))) % 256

/-- Read exactly `n` raw bytes, rejecting EOF or any entry `>= 256` with
`invalid`. -/
def readBytes : Nat -> List Byte -> Dec (Prod (List Byte) (List Byte))
  | 0, bs => .ok ([], bs)
  | _ + 1, [] => .error .invalid
  | n + 1, b :: rest =>
    if b < 256 then (readBytes n rest).map fun p => (b :: p.1, p.2)
    else .error .invalid

/-- Decode 8 big-endian bytes into a 64-bit natural number (`< 2 ^ 64`). -/
def decodeU64BE (bs : List Byte) : Dec (Prod Nat (List Byte)) :=
  (readBytes 8 bs).map fun p =>
    (p.1.foldl (fun acc b => acc * 256 + b) 0, p.2)

/-! ## UTF-8 strings, byte sequences, and identifiers -/

/-- UTF-8 byte sequence of a list of Unicode scalar values. -/
def utf8 (cs : List Char) : List Byte :=
  (cs.flatMap String.utf8EncodeChar).map UInt8.toNat

/-- Convert a list of `Byte` values to `List UInt8` if every entry is `< 256`. -/
def toBytes? (bs : List Byte) : Option (List UInt8) :=
  if bs.all (fun b => decide (b < 256)) then some (bs.map UInt8.ofNat) else none

/-- Validate and decode a raw UTF-8 byte list into characters without Unicode
normalization. -/
def decodeUtf8 (bs : List Byte) : Option (List Char) :=
  (toBytes? bs).bind fun us =>
    (String.fromUTF8? us.toByteArray).map String.toList

/-- Encode a length-prefixed raw byte sequence. -/
def encodeByteSeq (bs : List UInt8) : List Byte :=
  encodeNat bs.length ++ bs.map UInt8.toNat

/-- Decode a length-prefixed raw byte sequence whose byte length is bounded by
`limit` (reporting `ResourceLimit` naming `field`). -/
def decodeByteSeq (field : LimitField) (limit : Nat) (bs : List Byte) :
    Dec (Prod (List UInt8) (List Byte)) :=
  (readSize field limit bs).bind fun pn =>
    (readBytes pn.1 pn.2).map fun q => (q.1.map UInt8.ofNat, q.2)

/-- Whether `c` is an ASCII letter `A-Z` or `a-z`, or `_`. -/
def identStart (c : Char) : Bool :=
  (0x41 <= c.val && c.val <= 0x5A) || (0x61 <= c.val && c.val <= 0x7A) || c == '_'

/-- Whether `c` is an ASCII letter, ASCII digit `0-9`, or `_`. -/
def identChar (c : Char) : Bool :=
  identStart c || (0x30 <= c.val && c.val <= 0x39)

/-- Strict identifier syntax `[A-Za-z_][A-Za-z0-9_]*`. -/
def validIdent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => identStart c && cs.all identChar

/-- A validated ASCII identifier. -/
structure Ident where
  name : String
  valid : validIdent name = true
  deriving DecidableEq, Repr

/-- UTF-8 bytes of a validated identifier. -/
def Ident.bytes (x : Ident) : List Byte :=
  utf8 x.name.toList

/-- Wire encoding of an identifier: base-255 byte length followed by UTF-8 bytes. -/
def encodeIdent (x : Ident) : List Byte :=
  encodeNat x.bytes.length ++ x.bytes

/-- Decode an identifier whose byte length is bounded by `limit` (reporting
`ResourceLimit` naming `field`), rejecting empty length, truncated bytes,
invalid UTF-8, or non-identifier syntax with `invalid`. -/
def decodeIdent (field : LimitField) (limit : Nat) (bs : List Byte) :
    Dec (Prod Ident (List Byte)) :=
  (readSize field limit bs).bind fun p =>
    (need (p.1 != 0) .invalid).bind fun _ =>
      (readBytes p.1 p.2).bind fun q =>
        match decodeUtf8 q.1 with
        | none => .error .invalid
        | some cs =>
          if h : validIdent (String.ofList cs) = true then
            .ok (Ident.mk (String.ofList cs) h, q.2)
          else .error .invalid

end Kalyx.Spec.Encoding

end
