module

public import Kalyx.Spec.Binary64.Bits

/-!
# Statements about binary64 bit patterns and IEEE 754 comparisons

Registered Part 1 statements for 64-bit IEEE 754 bit-pattern decoding
(`ofBits_*`, surjectivity, injectivity modulo NaN, pure integer classification,
negation, absolute value, and value identity) and IEEE 754 comparisons
(`Fp.toEReal`, `Fp.lt`, `Fp.le`, `ofBits_lt_iff`, and pure-integer bit
comparisons `lessBits`, `lessOrEqualBits`, `equalBits`), matching
`docs/components/binary64/contract.md` (FP-R01).
-/

@[expose] public section

namespace Kalyx.Statements.Binary64

open Kalyx.Spec.Binary64

/-- Bit-pattern decoding and pure-integer bit-operation laws (`FP-R01`): field
bounds, exact `ofBits` characterizations of NaN/inf/zero/finite values, sign-bit
flip negation (`ofBits_neg`), surjectivity, injectivity modulo NaN, and exact
agreement of `isNanBits`, `isInfiniteBits`, `isFiniteBits`, `isZeroBits`,
`classifyBits`, `absBits`, and `identicalBits` with `ofBits`. -/
def BitPatternDecoding : Prop :=
  (forall w : BitVec 64, expField w < 2048 /\ fracField w < 2 ^ 52) /\
  (forall w : BitVec 64,
    (ofBits w = .nan <-> expField w = 2047 /\ Ne (fracField w) 0) /\
    (forall s : Bool, ofBits w = .inf s <-> expField w = 2047 /\ fracField w = 0 /\ signBit w = s) /\
    (forall s : Bool, ofBits w = .zero s <-> expField w = 0 /\ fracField w = 0 /\ signBit w = s) /\
    (expField w < 2047 ->
      (ofBits w).toReal =
        some (if signBit w then -fieldValue (expField w) (fracField w)
          else fieldValue (expField w) (fracField w))) /\
    ofBits (negateBits w) = (ofBits w).neg) /\
  Function.Surjective ofBits /\
  (forall v w : BitVec 64, ofBits v = ofBits w -> Ne (ofBits w) .nan -> v = w) /\
  (forall w : BitVec 64,
    (isNanBits w = true <-> ofBits w = .nan) /\
    (isInfiniteBits w = true <-> exists s : Bool, ofBits w = .inf s) /\
    (isFiniteBits w = true <-> (ofBits w).toReal.isSome = true) /\
    (isZeroBits w = true <-> exists s : Bool, ofBits w = .zero s) /\
    (classifyBits w = .zero <-> isZeroBits w = true) /\
    (classifyBits w = .subnormal <-> expField w = 0 /\ Ne (fracField w) 0) /\
    (classifyBits w = .normal <-> 0 < expField w /\ expField w < 2047) /\
    (classifyBits w = .infinite <-> isInfiniteBits w = true) /\
    (classifyBits w = .nan <-> isNanBits w = true) /\
    (signBit (absBits w) = false /\ expField (absBits w) = expField w /\
      fracField (absBits w) = fracField w) /\
    (forall x : Real, (ofBits w).toReal = some x -> (ofBits (absBits w)).toReal = some |x|)) /\
  (forall v w : BitVec 64, identicalBits v w = true <-> ofBits v = ofBits w)

/-- IEEE 754 comparison and order laws (`FP-R01`): `toEReal` lifting, finite
order agreement, NaN unorderedness, equality of `+0` and `-0`, strict-order
irreflexivity and transitivity, negation reversal, uniqueness of nonzero finite
data, `ofBits_lt_iff` sign-and-magnitude characterization, and exact agreement
of `lessBits`, `lessOrEqualBits`, and `equalBits` with `Fp.lt`, `Fp.le`, and
`Fp.toEReal`. -/
def ComparisonsAndOrder : Prop :=
  (forall (F : Format) (a : Fp F) (x : Real), a.toReal = some x ->
    a.toEReal = some (x : EReal)) /\
  (forall (F : Format) (a b : Fp F) (x y : Real),
    a.toReal = some x -> b.toReal = some y ->
    (a.lt b <-> x < y) /\ (a.le b <-> x <= y)) /\
  (forall (F : Format) (a : Fp F),
    Not (a.lt .nan) /\ Not ((Fp.nan : Fp F).lt a) /\
    Not (a.le .nan) /\ Not ((Fp.nan : Fp F).le a) /\
    (Ne a .nan -> a.toEReal.isSome = true) /\
    Not (a.lt a) /\
    a.neg.toEReal = a.toEReal.map (fun u => -u)) /\
  (forall F : Format,
    (Fp.zero true : Fp F).le (.zero false) /\ (Fp.zero false : Fp F).le (.zero true) /\
    Not ((Fp.zero true : Fp F).lt (.zero false)) /\ Not ((Fp.zero false : Fp F).lt (.zero true))) /\
  (forall (F : Format) (a b c : Fp F), a.lt b -> b.lt c -> a.lt c) /\
  (forall (F : Format) (a b : Fp F), a.neg.lt b.neg <-> b.lt a) /\
  (forall (F : Format) (a b : Fp F) (x : Real),
    a.toReal = some x -> b.toReal = some x -> Ne x 0 -> a = b) /\
  (forall (F : Format) (a : Fp F), a.toReal = some 0 -> exists n : Bool, a = .zero n) /\
  (forall v w : BitVec 64, Ne (ofBits v) .nan -> Ne (ofBits w) .nan ->
    ((ofBits v).lt (ofBits w) <->
      (signBit v = false /\ signBit w = false /\ magField v < magField w) \/
      (signBit v = true /\ signBit w = true /\ magField w < magField v) \/
      (signBit v = true /\ signBit w = false /\ Not (magField v = 0 /\ magField w = 0)))) /\
  (forall v w : BitVec 64,
    (lessBits v w = true <-> (ofBits v).lt (ofBits w)) /\
    (lessOrEqualBits v w = true <-> (ofBits v).le (ofBits w)) /\
    (equalBits v w = true <-> exists u : EReal, (ofBits v).toEReal = some u /\ (ofBits w).toEReal = some u))

end Kalyx.Statements.Binary64

end
