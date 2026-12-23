module

public import Kalyx.Spec.Binary64.DoubleDouble

/-!
# Statements about concrete double-double numbers

The registered statement `DoubleDoubleWitnesses`: a double-double number that no
datum represents, results of the algorithms with nonzero low parts, and the
examples that show why the normal form and the magnitude domains of
`Kalyx.Spec.Binary64.DoubleDouble` are what they are.
-/

@[expose] public section

namespace Kalyx.Statements.Binary64

open Kalyx.Spec.Binary64

/-- Concrete double-double numbers:
1. `(1, 2^-53)` is normalized and its value is not representable;
2. half an ulp is not enough for the normal form: the low part of `(2, -2^-52)`
   is half an ulp of its high part, and the value rounds to itself, not to `2`;
3. the algorithms keep low parts: `(1, 2^-60) + (1, 2^-60) = (2, 2^-59)` and
   `(1, 2^-60) * (2, 0) = (2, 2^-59)`;
4. a bound on the exact sum would not do for the completion domain: two stored
   numbers whose exact sum is `maxFinite` have no result, because the sum of
   their high parts overflows;
5. the product needs its lower bound: `(2^-511, 2^-591)` and `(2^-511, 0)` are
   stored numbers whose exact product lies below `2^-916`, and no two
   representable parts are within the relative error `2^-90` of it, which is far
   above both published constants. -/
def DoubleDoubleWitnesses : Prop :=
  ((DD.mk 1 ((2 : Real) ^ (-53 : Int))).Normalized binary64 /\
    Not (binary64.repr (DD.mk 1 ((2 : Real) ^ (-53 : Int))).value)) /\
  (|(DD.mk 2 (-(2 : Real) ^ (-52 : Int))).lo| <= binary64.ulp 2 / 2 /\
    Not ((DD.mk 2 (-(2 : Real) ^ (-52 : Int))).Normalized binary64)) /\
  (forall P : Primitives, P.Refines ->
    P.ddAdd (DoubleDoubleBits.mk 0x3ff0000000000000#64 0x3c30000000000000#64)
        (DoubleDoubleBits.mk 0x3ff0000000000000#64 0x3c30000000000000#64) =
      some (DoubleDoubleBits.mk 0x4000000000000000#64 0x3c40000000000000#64) /\
    P.ddMul (DoubleDoubleBits.mk 0x3ff0000000000000#64 0x3c30000000000000#64)
        (DoubleDoubleBits.mk 0x4000000000000000#64 0x0000000000000000#64) =
      some (DoubleDoubleBits.mk 0x4000000000000000#64 0x3c40000000000000#64)) /\
  (exists x y : DD,
    (DoubleDoubleBits.mk 0x7feffffffffffffe#64 0xfc90000000000000#64).Standard x /\
    (DoubleDoubleBits.mk 0x7ca8000000000000#64 0x0000000000000000#64).Standard y /\
    x.value + y.value = binary64.maxFinite /\
    forall P : Primitives, P.Refines ->
      P.ddAdd (DoubleDoubleBits.mk 0x7feffffffffffffe#64 0xfc90000000000000#64)
        (DoubleDoubleBits.mk 0x7ca8000000000000#64 0x0000000000000000#64) = none) /\
  (exists x y : DD,
    (DoubleDoubleBits.mk 0x2000000000000000#64 0x1b00000000000000#64).Standard x /\
    (DoubleDoubleBits.mk 0x2000000000000000#64 0x0000000000000000#64).Standard y /\
    Ne (x.value * y.value) 0 /\ |x.value * y.value| < (2 : Real) ^ (-916 : Int) /\
    ddAddError < (2 : Real) ^ (-90 : Int) /\ ddMulError < (2 : Real) ^ (-90 : Int) /\
    forall z : DD, binary64.repr z.hi -> binary64.repr z.lo ->
      Not (RelErrorBound z.value (x.value * y.value) ((2 : Real) ^ (-90 : Int))))

end Kalyx.Statements.Binary64

end
