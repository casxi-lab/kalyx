module

public import Kalyx.Spec.Encoding.Primitives

/-!
# Statements about stable value encoding carrier primitives

Registered Part 1 statements covering the wire carrier primitives of
`Kalyx.Spec.Encoding.Primitives`:

1. `Base255VarintCodec`: canonical base-255 varint encoding, round-trip,
   unique spelling, trailing-zero and truncation rejection, early digit-cap
   rejection, and monotonicity in field limits.
2. `SignedIntAndFractionCodec`: signed integer and reduced rational fraction
   codecs, bit-width bounds, negative-zero and unreduced-fraction rejection,
   and `RawFraction.reduce` canonicalization laws.
3. `Binary64U64AndIdentifierCodec`: fixed 8-byte big-endian `u64` carrier,
   UTF-8 round-trip and soundness, raw byte sequences, and strict ASCII
   identifier encoding and decoding.
-/

@[expose] public section

namespace Kalyx.Statements.Encoding

open Kalyx.Spec.Fields (LimitField Storage)
open Kalyx.Spec.Encoding

/-- Base-255 unsigned varint laws (`ENC-R02`, `ENC-R04`, `ENC-R05`, `ENC-R07`):
every encoded byte is `< 256`, `readCapped` and `readField` invert `encodeNat`
within their bounds and reject overflow with `k`, every accepted byte prefix
equals `encodeNat n`, trailing zero digits and empty inputs are rejected with
`invalid`, exceeding `cap` rejects immediately regardless of trailing bytes,
and acceptance/invalidity are monotone in the field limit. -/
def Base255VarintCodec : Prop :=
  (forall (n : Nat) (b : Byte), List.Mem b (encodeNat n) -> b < 256) /\
  (forall (k : Rejection) (cap n : Nat) (rest : List Byte),
    readCapped k cap (encodeNat n ++ rest) =
      if digitCount n <= cap then .ok (n, rest) else .error k) /\
  (forall (k : Rejection) (limit n : Nat) (rest : List Byte),
    readField k limit (encodeNat n ++ rest) =
      if n <= limit then .ok (n, rest) else .error k) /\
  (forall (k : Rejection) (cap n : Nat) (bs rest : List Byte),
    readCapped k cap bs = .ok (n, rest) ->
      digitCount n <= cap /\ bs = encodeNat n ++ rest) /\
  (forall (k : Rejection) (limit n : Nat) (bs rest : List Byte),
    readField k limit bs = .ok (n, rest) ->
      n <= limit /\ bs = encodeNat n ++ rest) /\
  (forall (k : Rejection) (cap : Nat),
    readDigits k cap [] = .error .invalid) /\
  (forall (k : Rejection) (cap : Nat) (rest : List Byte),
    readCapped k (cap + 1) (0 :: sentinel :: rest) = .error .invalid) /\
  (forall (k : Rejection) (b : Byte) (rest : List Byte),
    b < digitBase -> readDigits k 0 (b :: rest) = .error k) /\
  (forall (field : LimitField) (l1 l2 : Nat) (bs : List Byte),
    l1 <= l2 ->
    (forall p, readSize field l1 bs = .ok p -> readSize field l2 bs = .ok p) /\
    (readSize field l1 bs = .error .invalid -> readSize field l2 bs = .error .invalid))

/-- Signed integer and reduced fraction codec laws (`ENC-R02`, `ENC-R04`,
`ENC-R05`, `ENC-R07`): exact round-trip and unique spelling under
`maxIntegerBits`, rejection of negative zero (`[0x01, 0xFF]`), sign bytes
`>= 0x02`, zero denominators, and unreduced fractions with `invalid`, plus
`RawFraction.reduce` idempotence and rational preservation. -/
def SignedIntAndFractionCodec : Prop :=
  (forall (z : Int) (b : Byte), List.Mem b (encodeInt z) -> b < 256) /\
  (forall (B : Nat) (z : Int) (rest : List Byte),
    decodeInt B false (encodeInt z ++ rest) =
      if z.natAbs.size <= B then .ok (z, rest) else .error (.resourceLimit .integerBits)) /\
  (forall (B : Nat) (nz : Bool) (z : Int) (bs rest : List Byte),
    decodeInt B nz bs = .ok (z, rest) ->
      z.natAbs.size <= B /\ (nz = true -> Ne z 0) /\ bs = encodeInt z ++ rest) /\
  (forall (B : Nat) (nz : Bool) (rest : List Byte),
    decodeInt B nz (1 :: sentinel :: rest) = .error .invalid) /\
  (forall (B : Nat) (nz : Bool) (s : Byte) (rest : List Byte),
    2 <= s -> decodeInt B nz (s :: rest) = .error .invalid) /\
  (forall (f : RawFraction),
    f.reduce.Reduced /\
    f.reduce.toRat = f.toRat /\
    f.reduce.reduce = f.reduce /\
    (f.Reduced -> f.reduce = f)) /\
  (forall (B : Nat) (f : RawFraction) (rest : List Byte),
    f.Reduced ->
    (FractionFits B f -> decodeFraction B false (encodeFraction f ++ rest) = .ok (f, rest)) /\
    (Not (FractionFits B f) ->
      decodeFraction B false (encodeFraction f ++ rest) = .error (.resourceLimit .integerBits))) /\
  (forall (B : Nat) (nz : Bool) (f : RawFraction) (bs rest : List Byte),
    decodeFraction B nz bs = .ok (f, rest) ->
      f.Reduced /\ FractionFits B f /\ (nz = true -> Ne f.num 0) /\
        bs = encodeFraction f ++ rest) /\
  (forall (B : Nat) (nz : Bool) (z : Int) (rest : List Byte),
    z.natAbs.size <= B -> (nz = true -> Ne z 0) ->
    decodeFraction B nz (encodeInt z ++ encodeNat 0 ++ rest) = .error .invalid)

/-- Fixed 8-byte big-endian `u64`, UTF-8, raw byte sequence, and ASCII
identifier codec laws (`ENC-R02`, `ENC-R04`, `ENC-R05`): exact round-trip,
unique spelling, byte bounds `< 256`, and rejection of empty or malformed
identifiers with `invalid`. -/
def Binary64U64AndIdentifierCodec : Prop :=
  (forall (bits : Nat),
    (encodeU64BE bits).length = 8 /\
    forall b : Byte, List.Mem b (encodeU64BE bits) -> b < 256) /\
  (forall (bits : Nat) (rest : List Byte),
    bits < 2 ^ 64 -> decodeU64BE (encodeU64BE bits ++ rest) = .ok (bits, rest)) /\
  (forall (bits : Nat) (bs rest : List Byte),
    decodeU64BE bs = .ok (bits, rest) -> bits < 2 ^ 64 /\ bs = encodeU64BE bits ++ rest) /\
  (forall (cs : List Char), decodeUtf8 (utf8 cs) = some cs) /\
  (forall (bs : List Byte) (cs : List Char), decodeUtf8 bs = some cs -> bs = utf8 cs) /\
  (forall (field : LimitField) (limit : Nat) (xs : List UInt8) (rest : List Byte),
    decodeByteSeq field limit (encodeByteSeq xs ++ rest) =
      if xs.length <= limit then .ok (xs, rest) else .error (.resourceLimit field)) /\
  (forall (field : LimitField) (limit : Nat) (xs : List UInt8) (bs rest : List Byte),
    decodeByteSeq field limit bs = .ok (xs, rest) ->
      xs.length <= limit /\ bs = encodeByteSeq xs ++ rest) /\
  (forall (field : LimitField) (limit : Nat) (x : Ident) (rest : List Byte),
    decodeIdent field limit (encodeIdent x ++ rest) =
      if x.bytes.length <= limit then .ok (x, rest) else .error (.resourceLimit field)) /\
  (forall (field : LimitField) (limit : Nat) (x : Ident) (bs rest : List Byte),
    decodeIdent field limit bs = .ok (x, rest) ->
      x.bytes.length <= limit /\ bs = encodeIdent x ++ rest) /\
  (forall (field : LimitField) (limit : Nat) (rest : List Byte),
    decodeIdent field limit (sentinel :: rest) = .error .invalid)

end Kalyx.Statements.Encoding

end
