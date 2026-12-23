module

public import Kalyx.Spec.Binary64.DoubleDouble

/-!
# Statements about double-double numbers

Registered statements about the double-double numbers of the binary64 scalar
path (`docs/components/binary64/contract.md`, FP-R09):

* `DoubleDoubleNormalization`: the normal form, and that every stored number has
  it, with `+0` for a zero low part, whatever operation made it;
* `DoubleDoubleErrorDomains`: the error constants and the magnitude domains of
  addition, subtraction and multiplication, where the domains of the obligations
  `DDAddBound`, `DDSubBound` and `DDMulBound` end, and what the obligations
  reject.

That the algorithms meet these obligations is part of the refinement of the code
and is not claimed here.
-/

@[expose] public section

namespace Kalyx.Statements.Binary64

open Kalyx.Spec.Binary64

/-- The normal form of double-double numbers (`FP-R09`):
1. a pair is normalized exactly when its parts are representable and the high
   part is the datum value to which the sum rounds to nearest; a representable
   value with a zero low part is normalized, and negation keeps the normal form
   and negates the value;
2. the low part of a normalized pair is at most half an ulp of the high part,
   and a zero high part forces a zero low part;
3. two stored numbers of the same value have the same exact parts and the same
   low pattern, and the same high pattern unless the value is zero;
4. `from_binary64` stores a finite datum, sign of zero included, with the low
   part `+0`;
5. `negate` keeps the invariant and negates the value exactly;
6. given that `TwoSum` is exact, `from_parts` of two finite parts gives a stored
   number of exactly their sum or `none`; `none` exactly when a result of
   `TwoSum` is not finite, and never when the magnitudes of the parts total at
   most `2 ^ 1022`;
7. every result of an addition, a subtraction and a multiplication satisfies the
   invariant, for all operands. -/
def DoubleDoubleNormalization : Prop :=
  (forall (F : Format) (d : DD),
    (d.Normalized F <->
      F.repr d.hi /\ F.repr d.lo /\ (F.round .nearestEven d.value).toReal = some d.hi) /\
    d.neg.value = -d.value /\
    (d.Normalized F -> d.neg.Normalized F)) /\
  (forall (F : Format) (x : Real), F.repr x -> (DD.mk x 0).Normalized F) /\
  (forall (F : Format) (d : DD), d.Normalized F ->
    |d.lo| <= F.ulp d.hi / 2 /\ (d.hi = 0 -> d.lo = 0)) /\
  (forall (a b : DoubleDoubleBits) (x y : DD), a.Standard x -> b.Standard y ->
    x.value = y.value -> x = y /\ a.lo = b.lo /\ (Ne x.value 0 -> a = b)) /\
  (forall w : BitVec 64, isFiniteBits w = true ->
    exists (d : DoubleDoubleBits) (z : DD), ddFromBinary64 w = .ok d /\
      d.hi = w /\ d.lo = zeroBits false /\ d.Standard z /\ (ofBits w).toReal = some z.value) /\
  (forall (d : DoubleDoubleBits) (z : DD), d.Standard z -> (ddNegate d).Standard z.neg) /\
  (forall P : Primitives, P.Refines -> binary64.TwoSumExact ->
    (forall (h l : BitVec 64) (x y : Real),
      (ofBits h).toReal = some x -> (ofBits l).toReal = some y ->
      (forall d : DoubleDoubleBits, P.ddFromParts h l = .ok (some d) ->
        exists z : DD, d.Standard z /\ z.value = x + y) /\
      (P.ddFromParts h l = .ok none <->
        Not (isFiniteBits (P.twoSum h l).1 = true /\ isFiniteBits (P.twoSum h l).2 = true)) /\
      (|x| + |y| <= (2 : Real) ^ (1022 : Int) ->
        exists d : DoubleDoubleBits, P.ddFromParts h l = .ok (some d))) /\
    (forall a b r : DoubleDoubleBits,
      P.ddAdd a b = some r \/ P.ddSub a b = some r \/ P.ddMul a b = some r ->
      exists z : DD, r.Standard z))

/-- The error constants and the domains of double-double arithmetic (`FP-R09`):
1. the constants are `3 u^2 + 13 u^3` for addition and subtraction and `4 u^2`
   for multiplication with `u = 2 ^ -53`, both below one; the exponents of the
   thresholds `2 ^ 1022` and `2 ^ -916` are `emax - 1` and `emin + 2 p`;
2. the domains are not empty and their ends belong to them: there are stored
   operands with nonzero low parts inside, operands whose magnitudes total
   exactly `2 ^ 1022`, and operands whose product is exactly `2 ^ 1022` and
   exactly `2 ^ -916`;
3. a method that meets the obligation of an addition gives, applied to the
   negated operand, one that meets the obligation of a subtraction with the same
   constant, and the other way round, so that every clause on additions below
   binds subtractions too;
4. the obligations bind up to the thresholds and not beyond them. A method
   without an answer for `2^1021 + 2^1021 = 2^1022`, or for
   `2^511 * 2^511 = 2^1022`, meets no obligation, whatever the constant; with one
   operand replaced by the least stored number above it, a method may leave out
   the answer and still meet its obligation. A method that answers `1` for
   `2^-458 * 2^-458 = 2^-916` meets no obligation with a constant of at most one;
   with one operand replaced by the greatest stored number below it, a method may
   give that answer and still meet its obligation;
5. no method that never answers, or that answers `1` for a zero sum or a zero
   product, meets an obligation, whatever the constant. Neither does a method that
   answers `2 + 2` or `2 * 2` with the unnormalized pair `(2, 2)`, or `1 + 0` or
   `1 * 1` with the pair `(1, -0)`: these answers have the exact value, so only the
   invariant of stored numbers rejects them;
6. the constant zero meets the obligations with the constant `1` but not with
   the published ones, and neither does the rounded sum or product of the high
   parts alone;
7. a relative error `eps < 1` encloses the exact value around the computed one. -/
def DoubleDoubleErrorDomains : Prop :=
  (ddAddError = 3 * (2 : Real) ^ (-106 : Int) + 13 * (2 : Real) ^ (-159 : Int) /\
    ddMulError = (2 : Real) ^ (-104 : Int) /\
    0 < ddAddError /\ ddAddError < ddMulError /\ ddMulError < 1 /\
    binary64.emax - 1 = 1022 /\ binary64.emin + 2 * (binary64.p : Int) = -916) /\
  ((exists (a b : DoubleDoubleBits) (x y : DD), a.Standard x /\ b.Standard y /\
      Ne x.lo 0 /\ Ne y.lo 0 /\ |x.value| + |y.value| <= (2 : Real) ^ (1022 : Int) /\
      (2 : Real) ^ (-916 : Int) <= |x.value * y.value| /\
      |x.value * y.value| <= (2 : Real) ^ (1022 : Int)) /\
    (exists (a b : DoubleDoubleBits) (x y : DD), a.Standard x /\ b.Standard y /\
      |x.value| + |y.value| = (2 : Real) ^ (1022 : Int)) /\
    (exists (a b : DoubleDoubleBits) (x y : DD), a.Standard x /\ b.Standard y /\
      |x.value * y.value| = (2 : Real) ^ (1022 : Int)) /\
    (exists (a b : DoubleDoubleBits) (x y : DD), a.Standard x /\ b.Standard y /\
      |x.value * y.value| = (2 : Real) ^ (-916 : Int))) /\
  (forall (f : DoubleDoubleBits -> DoubleDoubleBits -> Option DoubleDoubleBits) (eps : Real),
    (DDAddBound f eps -> DDSubBound (fun a b => f a (ddNegate b)) eps) /\
    (DDSubBound f eps -> DDAddBound (fun a b => f a (ddNegate b)) eps)) /\
  (forall (f : DoubleDoubleBits -> DoubleDoubleBits -> Option DoubleDoubleBits) (eps : Real),
    (Not (DDAddBound (answerAt f (.mk 0x7fc0000000000000#64 0x0000000000000000#64)
        (.mk 0x7fc0000000000000#64 0x0000000000000000#64) none) eps) /\
      (DDAddBound f eps ->
        DDAddBound (answerAt f (.mk 0x7fc0000000000000#64 0x0000000000000000#64)
          (.mk 0x7fc0000000000000#64 0x0000000000000001#64) none) eps)) /\
    (Not (DDMulBound (answerAt f (.mk 0x5fe0000000000000#64 0x0000000000000000#64)
        (.mk 0x5fe0000000000000#64 0x0000000000000000#64) none) eps) /\
      (DDMulBound f eps ->
        DDMulBound (answerAt f (.mk 0x5fe0000000000000#64 0x0000000000000000#64)
          (.mk 0x5fe0000000000000#64 0x0000000000000001#64) none) eps)) /\
    ((eps <= 1 ->
        Not (DDMulBound (answerAt f (.mk 0x2350000000000000#64 0x0000000000000000#64)
          (.mk 0x2350000000000000#64 0x0000000000000000#64)
          (some (.mk 0x3ff0000000000000#64 0x0000000000000000#64))) eps)) /\
      (DDMulBound f eps ->
        DDMulBound (answerAt f (.mk 0x2350000000000000#64 0x0000000000000000#64)
          (.mk 0x2350000000000000#64 0x8000000000000001#64)
          (some (.mk 0x3ff0000000000000#64 0x0000000000000000#64))) eps))) /\
  (forall eps : Real,
    (Not (DDAddBound (fun _ _ => none) eps) /\
      Not (DDSubBound (fun _ _ => none) eps) /\
      Not (DDMulBound (fun _ _ => none) eps)) /\
    (forall f : DoubleDoubleBits -> DoubleDoubleBits -> Option DoubleDoubleBits,
      (Not (DDAddBound (answerAt f (.mk 0x4000000000000000#64 0x0000000000000000#64)
          (.mk 0x4000000000000000#64 0x0000000000000000#64)
          (some (.mk 0x4000000000000000#64 0x4000000000000000#64))) eps) /\
        Not (DDMulBound (answerAt f (.mk 0x4000000000000000#64 0x0000000000000000#64)
          (.mk 0x4000000000000000#64 0x0000000000000000#64)
          (some (.mk 0x4000000000000000#64 0x4000000000000000#64))) eps)) /\
      (Not (DDAddBound (answerAt f (.mk 0x3ff0000000000000#64 0x0000000000000000#64)
          (.mk 0x0000000000000000#64 0x0000000000000000#64)
          (some (.mk 0x3ff0000000000000#64 0x8000000000000000#64))) eps) /\
        Not (DDMulBound (answerAt f (.mk 0x3ff0000000000000#64 0x0000000000000000#64)
          (.mk 0x3ff0000000000000#64 0x0000000000000000#64)
          (some (.mk 0x3ff0000000000000#64 0x8000000000000000#64))) eps))) /\
    (Not (DDAddBound (fun _ _ => some (DoubleDoubleBits.mk 0x3ff0000000000000#64 (zeroBits false)))
        eps) /\
      Not (DDMulBound (fun _ _ => some (DoubleDoubleBits.mk 0x3ff0000000000000#64 (zeroBits false)))
        eps))) /\
  (forall zero : DoubleDoubleBits, zero = DoubleDoubleBits.mk (zeroBits false) (zeroBits false) ->
    DDAddBound (fun _ _ => some zero) 1 /\ DDMulBound (fun _ _ => some zero) 1 /\
    Not (DDAddBound (fun _ _ => some zero) ddAddError) /\
    Not (DDMulBound (fun _ _ => some zero) ddMulError)) /\
  (forall P : Primitives, P.Refines ->
    Not (DDAddBound (fun a b =>
      some (DoubleDoubleBits.mk (P.add a.hi b.hi) (zeroBits false))) ddAddError) /\
    Not (DDMulBound (fun a b =>
      some (DoubleDoubleBits.mk (P.mul a.hi b.hi) (zeroBits false))) ddMulError)) /\
  (forall y v eps : Real, RelErrorBound y v eps -> 0 <= eps -> eps < 1 ->
    |y - v| <= eps / (1 - eps) * |y|)

end Kalyx.Statements.Binary64

end
