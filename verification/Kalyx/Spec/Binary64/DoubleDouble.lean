module

public import Kalyx.Spec.Binary64.Primitives
public import Kalyx.Spec.Binary64.PublicBoundary

/-!
# Binary64 scalar specification: double-double numbers

A double-double number is the unevaluated sum of two binary64 data
(`docs/components/binary64/contract.md`, FP-R09). `DD` is its exact reading,
two reals, and `DD.Normalized` is the normal form of the published error
bounds: the high part is the rounding to nearest of the sum.

`DoubleDoubleBits` is the stored number, two 64-bit patterns, on which the sign
of a zero is visible. `DoubleDoubleBits.Standard` is the invariant that every
stored number has: finite parts, a normalized reading, and `+0` for a zero low
part. The operations are those of `src/binary64/double_double.rs` over a
provider of the six primitive operations. An operation answers `none` when an
intermediate is not finite, which is a result state and not a fault.

`DDAddBound`, `DDSubBound` and `DDMulBound` say what a double-double operation
has to deliver on standard operands: a standard result within a relative error,
and a result at all on a domain of magnitudes. They speak of any method, not of
the algorithms here; that the algorithms meet them with the constants
`ddAddError` and `ddMulError` is part of the refinement of the code and is not
stated in this specification.
-/

@[expose] public section

namespace Kalyx.Spec.Binary64

/-! ## Exact readings -/

/-- The exact parts of a double-double number. -/
structure DD where
  hi : Real
  lo : Real

namespace DD

/-- The number that the pair stands for. -/
noncomputable def value (d : DD) : Real := d.hi + d.lo

/-- The normal form: both parts are representable, the value does not reach the
overflow threshold and rounds to nearest to the high part. -/
def Normalized (F : Format) (d : DD) : Prop :=
  F.repr d.hi /\ F.repr d.lo /\ |d.value| < F.threshold /\ F.nearest d.value = d.hi

/-- Negation of both parts. -/
noncomputable def neg (d : DD) : DD := DD.mk (-d.hi) (-d.lo)

end DD

/-! ## Stored numbers -/

/-- `DoubleDouble`: the patterns of the two parts. -/
structure DoubleDoubleBits where
  hi : BitVec 64
  lo : BitVec 64
  deriving DecidableEq, Repr

namespace DoubleDoubleBits

/-- Both parts are finite and have the readings of `z`. -/
def Reads (d : DoubleDoubleBits) (z : DD) : Prop :=
  (ofBits d.hi).toReal = some z.hi /\ (ofBits d.lo).toReal = some z.lo

/-- The invariant of a stored number: finite parts with the normalized reading
`z`, and a zero low part is `+0`. The high part keeps the sign of its zero. -/
def Standard (d : DoubleDoubleBits) (z : DD) : Prop :=
  d.Reads z /\ z.Normalized binary64 /\ (z.lo = 0 -> d.lo = zeroBits false)

end DoubleDoubleBits

/-- `finite`: the datum itself when it is finite. -/
def finiteBits (w : BitVec 64) : Option (BitVec 64) :=
  if isFiniteBits w then some w else none

/-- The low part as it is stored: a zero is `+0`. -/
def canonicalLow (w : BitVec 64) : BitVec 64 := if isZeroBits w then zeroBits false else w

/-- `DoubleDouble::from_binary64`: a finite datum with the low part `+0`. -/
def ddFromBinary64 (w : BitVec 64) : Except ScalarFault DoubleDoubleBits :=
  if isFiniteBits w then .ok (DoubleDoubleBits.mk w (zeroBits false)) else .error .outsideDomain

/-- `negate`: both parts change sign, and a zero low part stays `+0`. -/
def ddNegate (d : DoubleDoubleBits) : DoubleDoubleBits :=
  DoubleDoubleBits.mk (negateBits d.hi)
    (if isZeroBits d.lo then zeroBits false else negateBits d.lo)

namespace Primitives

variable (P : Primitives)

/-- `normalize`: `TwoSum` of the parts, when both of its results are finite. -/
def ddNormalize (hi lo : BitVec 64) : Option DoubleDoubleBits :=
  let r := P.twoSum hi lo
  if isFiniteBits r.1 && isFiniteBits r.2 then
    some (DoubleDoubleBits.mk r.1 (canonicalLow r.2))
  else none

/-- `DoubleDouble::from_parts`. -/
def ddFromParts (hi lo : BitVec 64) : Except ScalarFault (Option DoubleDoubleBits) :=
  if isFiniteBits hi && isFiniteBits lo then .ok (P.ddNormalize hi lo) else .error .outsideDomain

/-- `add`: the accurate double-word addition of Joldes, Muller and Popescu
(2017), Algorithm 6. -/
def ddAdd (a b : DoubleDoubleBits) : Option DoubleDoubleBits := do
  let s <- P.ddNormalize a.hi b.hi
  let t <- P.ddNormalize a.lo b.lo
  let c <- finiteBits (P.add s.lo t.hi)
  let v <- P.ddNormalize s.hi c
  let w <- finiteBits (P.add t.lo v.lo)
  P.ddNormalize v.hi w

/-- `subtract`: the addition of the negation. -/
def ddSub (a b : DoubleDoubleBits) : Option DoubleDoubleBits := P.ddAdd a (ddNegate b)

/-- `multiply`: the double-word multiplication of Joldes, Muller and Popescu
(2017), Algorithm 12, with a fused multiply-add. -/
def ddMul (a b : DoubleDoubleBits) : Option DoubleDoubleBits := do
  let r := P.twoProduct a.hi b.hi
  let ch <- finiteBits r.1
  let cl1 <- finiteBits r.2
  let tl0 <- finiteBits (P.mul a.lo b.lo)
  let tl1 <- finiteBits (P.fma a.hi b.lo tl0)
  let cl2 <- finiteBits (P.fma a.lo b.hi tl1)
  let cl3 <- finiteBits (P.add cl1 cl2)
  P.ddNormalize ch cl3

end Primitives

/-! ## Error bounds and completion domains -/

/-- `approx` is within the relative error `eps` of `exact`; a zero exact value
admits only itself. -/
def RelErrorBound (approx exact eps : Real) : Prop := |approx - exact| <= eps * |exact|

/-- The unit roundoff `u = 2 ^ -53`. -/
noncomputable def unitRoundoff : Real := (2 : Real) ^ (-53 : Int)

/-- The relative error of an addition or a subtraction: `3 u^2 + 13 u^3`. -/
noncomputable def ddAddError : Real := 3 * unitRoundoff ^ 2 + 13 * unitRoundoff ^ 3

/-- The relative error of a multiplication: `4 u^2`. -/
noncomputable def ddMulError : Real := 4 * unitRoundoff ^ 2

/-- What a double-double addition delivers on standard operands: every result is
standard and within the relative error `eps` of the exact sum, and there is a
result whenever the magnitudes of the operands total at most `2 ^ 1022`. -/
def DDAddBound (add : DoubleDoubleBits -> DoubleDoubleBits -> Option DoubleDoubleBits)
    (eps : Real) : Prop :=
  forall (a b : DoubleDoubleBits) (x y : DD), a.Standard x -> b.Standard y ->
    (forall r : DoubleDoubleBits, add a b = some r ->
      exists z : DD, r.Standard z /\ RelErrorBound z.value (x.value + y.value) eps) /\
    (|x.value| + |y.value| <= (2 : Real) ^ (1022 : Int) -> (add a b).isSome = true)

/-- What a double-double subtraction delivers, on the domain of the addition. -/
def DDSubBound (sub : DoubleDoubleBits -> DoubleDoubleBits -> Option DoubleDoubleBits)
    (eps : Real) : Prop :=
  forall (a b : DoubleDoubleBits) (x y : DD), a.Standard x -> b.Standard y ->
    (forall r : DoubleDoubleBits, sub a b = some r ->
      exists z : DD, r.Standard z /\ RelErrorBound z.value (x.value - y.value) eps) /\
    (|x.value| + |y.value| <= (2 : Real) ^ (1022 : Int) -> (sub a b).isSome = true)

/-- What a double-double multiplication delivers on standard operands: every
result is standard; it is within the relative error `eps` of the exact product
when that is zero or has a magnitude of at least `2 ^ -916`; and there is a
result whenever the magnitude of the exact product is at most `2 ^ 1022`. Below
`2 ^ -916` the terms of the algorithm may underflow and no relative error is
promised. -/
def DDMulBound (mul : DoubleDoubleBits -> DoubleDoubleBits -> Option DoubleDoubleBits)
    (eps : Real) : Prop :=
  forall (a b : DoubleDoubleBits) (x y : DD), a.Standard x -> b.Standard y ->
    (forall r : DoubleDoubleBits, mul a b = some r ->
      exists z : DD, r.Standard z /\
        (x.value * y.value = 0 \/ (2 : Real) ^ (-916 : Int) <= |x.value * y.value| ->
          RelErrorBound z.value (x.value * y.value) eps)) /\
    (|x.value * y.value| <= (2 : Real) ^ (1022 : Int) -> (mul a b).isSome = true)

/-- The method `f` with its answer on the single pair of operands `a0`, `b0`
replaced by `r`. The statements use it to say on which operands an obligation
binds a method. -/
def answerAt (f : DoubleDoubleBits -> DoubleDoubleBits -> Option DoubleDoubleBits)
    (a0 b0 : DoubleDoubleBits) (r : Option DoubleDoubleBits) :
    DoubleDoubleBits -> DoubleDoubleBits -> Option DoubleDoubleBits :=
  fun a b => if a = a0 /\ b = b0 then r else f a b

end Kalyx.Spec.Binary64

end
