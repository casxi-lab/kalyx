module

public import Kalyx.Spec.Binary64.Bits

/-!
# Binary64 scalar specification: primitive boundary and error-free transformations

The trusted hardware primitive boundary (`Primitives`, `Primitives.Refines`,
entered strictly as a hypothesis with zero Lean axioms) and the error-free
transformations `twoSum` (Knuth/Moller six-operation sequence) and `twoProduct`
(FMA-based residual), both at the mathematical `Format` level and over a
`Primitives` provider on 64-bit patterns.
-/

@[expose] public section

namespace Kalyx.Spec.Binary64

/-! ## The primitive module boundary -/

/-- The six hardware arithmetic operations of `src/binary64/primitive.rs` on
64-bit IEEE 754 patterns. -/
structure Primitives where
  add : BitVec 64 -> BitVec 64 -> BitVec 64
  sub : BitVec 64 -> BitVec 64 -> BitVec 64
  mul : BitVec 64 -> BitVec 64 -> BitVec 64
  div : BitVec 64 -> BitVec 64 -> BitVec 64
  sqrt : BitVec 64 -> BitVec 64
  fma : BitVec 64 -> BitVec 64 -> BitVec 64 -> BitVec 64

/-- Hardware primitive agreement hypothesis (zero Lean axioms): through the
decoding `ofBits`, every primitive operation computes the single round-to-nearest
ties-to-even (`RN`) operation of `binary64` with gradual underflow and IEEE 754
special values, single-rounding FMA, and correctly rounded square root. NaN
payload and sign bits are left unconstrained because `ofBits` collapses all NaN
patterns to `.nan`. -/
def Primitives.Refines (P : Primitives) : Prop :=
  (forall a b, ofBits (P.add a b) = binary64.add .nearestEven (ofBits a) (ofBits b)) /\
  (forall a b, ofBits (P.sub a b) = binary64.sub .nearestEven (ofBits a) (ofBits b)) /\
  (forall a b, ofBits (P.mul a b) = binary64.mul .nearestEven (ofBits a) (ofBits b)) /\
  (forall a b, ofBits (P.div a b) = binary64.div .nearestEven (ofBits a) (ofBits b)) /\
  (forall a, ofBits (P.sqrt a) = binary64.sqrt .nearestEven (ofBits a)) /\
  (forall a b c, ofBits (P.fma a b c) = binary64.fma .nearestEven (ofBits a) (ofBits b) (ofBits c))

/-- Bit-level `two_sum` over a primitive provider `P`, matching the fixed six-op
evaluation order of `src/binary64/error_free.rs`. -/
def Primitives.twoSum (P : Primitives) (a b : BitVec 64) : Prod (BitVec 64) (BitVec 64) :=
  let s := P.add a b
  let bb := P.sub s a
  let aa := P.sub s bb
  (s, P.add (P.sub a aa) (P.sub b bb))

/-- Bit-level `two_product` over a primitive provider `P`, matching
`src/binary64/error_free.rs`. -/
def Primitives.twoProduct (P : Primitives) (a b : BitVec 64) : Prod (BitVec 64) (BitVec 64) :=
  let p := P.mul a b
  (p, P.fma a b (negateBits p))

/-! ## Error-free transformations at the format level -/

namespace Format

variable (F : Format)

/-- TwoSum (Knuth, Moller): `s = RN(a + b)` and the rounding error computed by
the fixed six-operation sequence, all in round-to-nearest ties-to-even. -/
noncomputable def twoSum (a b : Fp F) : Prod (Fp F) (Fp F) :=
  let s := F.add .nearestEven a b
  let bb := F.sub .nearestEven s a
  (s, F.add .nearestEven (F.sub .nearestEven a (F.sub .nearestEven s bb))
    (F.sub .nearestEven b bb))

/-- TwoProduct with a fused multiply-add: `p = RN(a * b)` and
`e = fma(a, b, -p)`. -/
noncomputable def twoProduct (a b : Fp F) : Prod (Fp F) (Fp F) :=
  let p := F.mul .nearestEven a b
  (p, F.fma .nearestEven a b p.neg)

/-- Refinement obligation: TwoSum is exact whenever both outputs are finite
(i.e. no intermediate operation overflows). -/
def TwoSumExact : Prop :=
  forall (a b : Fp F) (x y s t : Real),
    a.toReal = some x -> b.toReal = some y ->
    (F.twoSum a b).1.toReal = some s -> (F.twoSum a b).2.toReal = some t ->
    s + t = x + y

/-- Refinement obligation: TwoProduct is exact when both outputs are finite and
the exact product satisfies `2 ^ (emin + p) <= |x * y|` (`2 ^ (-969)` for
binary64), keeping the rounding error representable without underflow. -/
def TwoProductExact : Prop :=
  forall (a b : Fp F) (x y p e : Real),
    a.toReal = some x -> b.toReal = some y ->
    (2 : Real) ^ (F.emin + F.p) <= |x * y| ->
    (F.twoProduct a b).1.toReal = some p -> (F.twoProduct a b).2.toReal = some e ->
    p + e = x * y

end Format

end Kalyx.Spec.Binary64

end
