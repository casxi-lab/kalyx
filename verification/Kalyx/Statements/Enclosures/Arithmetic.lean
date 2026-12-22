module

public import Kalyx.Spec.Enclosures.Kernels

/-!
# Statements about real enclosures, rounding, interval arithmetic, complex rectangles, and monotone kernels

Registered A2 statements covering:
* `RealEnclosuresAndRounding` (NUM-R01): `FitsI64` bound, endpoint membership,
  reversed bounds error, dyadic rounding preservation, and dyadic-grid outward
  rounding (`gridDown`, `gridUp`);
* `IntervalArithmeticInclusion` (NUM-R02, partial NUM-R07): inclusion of
  negation, addition, subtraction, multiplication, reciprocal, division,
  square, absolute value, hull, natural and integer powers, point-zero
  `DivisionByZero`, and straddling-zero `KernelState.undecided`;
* `ComplexRectangleInclusion` (NUM-R03, partial NUM-R07): inclusion of complex
  negation, conjugation, addition, subtraction, multiplication, squared norm,
  reciprocal, and division, separating point-zero `DivisionByZero` from
  straddling-zero `KernelState.undecided`;
* `MonotoneKernelsInclusion` (NUM-R04): monotone endpoint-joining inclusion for
  `exp`, `atan`, `log`, `sqrt`, positive-degree `root`, `asin`, and
  `acos = pi / 2 - asin`.
-/

@[expose] public section

namespace Kalyx.Statements.Enclosures

open Kalyx.Spec.Context (LimitField LimitAmount fieldExceeded)
open Kalyx.Spec.Enclosures

/-- NUM-R01: machine-width magnitude bound, endpoint and point-interval
membership, `InvalidInterval` on reversed bounds, `DyadicAt -> Dyadic`,
outward rounding inclusion and dyadic endpoints, and dyadic-grid outward
rounding (`gridDown` and `gridUp`). -/
def RealEnclosuresAndRounding : Prop :=
  (forall n : Int, FitsI64 n -> n.natAbs <= 2 ^ 63) /\
  (forall b : Ball, b.Mem (b.lo : Real) /\ b.Mem (b.hi : Real)) /\
  (forall q : Rat, (Ball.point q).Mem (q : Real)) /\
  (forall lo hi : Rat, hi < lo -> Ball.ofBounds lo hi = .err .invalidInterval) /\
  (forall lo hi : Rat, lo <= hi ->
    exists b : Ball, Ball.ofBounds lo hi = .ok b /\ b.lo = lo /\ b.hi = hi) /\
  (forall (bits : Nat) (q : Rat), DyadicAt bits q -> Dyadic q) /\
  (forall (r : Rounding) (b : Ball),
    (forall x : Real, b.Mem x -> (b.round r).Mem x) /\
    Dyadic (b.round r).lo /\ Dyadic (b.round r).hi) /\
  (forall k : Nat,
    RoundsDown (gridDown k) /\
    RoundsUp (gridUp k) /\
    (forall q : Rat, Dyadic (gridDown k q) /\ Dyadic (gridUp k q)) /\
    (exists r : Rounding, r.down = gridDown k /\ r.up = gridUp k))

/-- NUM-R02 and partial NUM-R07: bilinearity and inclusion of real interval
arithmetic (`neg`, `add`, `sub`, `mul`, `reciprocal`, `div`, `square`, `abs`,
`hull`, `npow`, `pow`), point-zero `DivisionByZero`, non-point straddling-zero
settling to `KernelState.undecided`, and structured `LimitField.exponent`
limit reporting on `pow`. -/
def IntervalArithmeticInclusion : Prop :=
  (forall lo hi x y : Real, lo <= x -> x <= hi ->
    min (lo * y) (hi * y) <= x * y /\ x * y <= max (lo * y) (hi * y)) /\
  (forall lo hi y c : Real, lo <= y -> y <= hi ->
    min (c * lo) (c * hi) <= c * y /\ c * y <= max (c * lo) (c * hi)) /\
  (forall (b : Ball) (x : Real), b.Mem x -> b.neg.Mem (-x)) /\
  (forall (a b : Ball) (x y : Real), a.Mem x -> b.Mem y ->
    (a.add b).Mem (x + y) /\ (a.sub b).Mem (x - y) /\ (a.mul b).Mem (x * y)) /\
  ((Ball.point 0).reciprocal = .err .divisionByZero) /\
  (forall b : Ball,
    b.reciprocal = .state .undecided <-> b.Mem 0 /\ Not (b.lo = 0 /\ b.hi = 0)) /\
  (forall (b : Ball) (e : Error),
    b.reciprocal = .err e <-> e = .divisionByZero /\ b = Ball.point 0) /\
  (forall (b r : Ball) (x : Real),
    b.reciprocal = .ok r -> b.Mem x -> Ne x 0 /\ r.Mem (1 / x)) /\
  (forall (a b : Ball),
    a.div (Ball.point 0) = .err .divisionByZero /\
    (a.div b = .state .undecided <-> b.Mem 0 /\ Not (b.lo = 0 /\ b.hi = 0))) /\
  (forall (a b q : Ball) (x y : Real),
    a.div b = .ok q -> a.Mem x -> b.Mem y -> Ne y 0 /\ q.Mem (x / y)) /\
  (forall (b : Ball) (x : Real), b.Mem x ->
    b.square.Mem (x ^ 2) /\ b.abs.Mem |x|) /\
  (forall (a b : Ball) (x : Real),
    (a.Mem x -> (a.hull b).Mem x) /\ (b.Mem x -> (a.hull b).Mem x)) /\
  (forall (b : Ball) (x : Real) (n : Nat), b.Mem x -> (b.npow n).Mem (x ^ n)) /\
  (forall (b : Ball) (n : Int) (maxExponent : Nat),
    maxExponent < n.natAbs ->
    b.pow n maxExponent =
      .err (.resource (fieldExceeded .exponent maxExponent (.required n.natAbs)))) /\
  (forall (n : Int) (maxExponent : Nat),
    n < 0 -> n.natAbs <= maxExponent ->
    (Ball.point 0).pow n maxExponent = .err .divisionByZero) /\
  (forall (b : Ball) (n : Int) (maxExponent : Nat),
    n < 0 -> n.natAbs <= maxExponent -> b.Mem 0 -> Not (b.lo = 0 /\ b.hi = 0) ->
    b.pow n maxExponent = .state .undecided) /\
  (forall (b r : Ball) (x : Real) (n : Int) (maxExponent : Nat),
    b.pow n maxExponent = .ok r -> b.Mem x -> (n < 0 -> Ne x 0) /\ r.Mem (x ^ n))

/-- NUM-R03 and partial NUM-R07: inclusion of complex rectangle operations
(`neg`, `conj`, `add`, `sub`, `mul`, `normSq`, `reciprocal`, `div`),
separating point-zero `DivisionByZero` from non-point straddling-zero
`KernelState.undecided`. -/
def ComplexRectangleInclusion : Prop :=
  (forall (r : Rect) (z : Complex), r.Mem z ->
    r.neg.Mem (-z) /\
    r.conj.Mem (Complex.mk z.re (-z.im)) /\
    r.normSq.Mem (z.re ^ 2 + z.im ^ 2)) /\
  (forall (a b : Rect) (z w : Complex), a.Mem z -> b.Mem w ->
    (a.add b).Mem (z + w) /\ (a.sub b).Mem (z - w) /\ (a.mul b).Mem (z * w)) /\
  ((Rect.point 0 0).reciprocal = .err .divisionByZero) /\
  (forall r : Rect,
    r.reciprocal = .state .undecided <->
      r.Mem 0 /\ Not (r.re.lo = 0 /\ r.re.hi = 0 /\ r.im.lo = 0 /\ r.im.hi = 0)) /\
  (forall (r : Rect) (e : Error),
    r.reciprocal = .err e <-> e = .divisionByZero /\ r = Rect.point 0 0) /\
  (forall (r inv : Rect) (z : Complex),
    r.reciprocal = .ok inv -> r.Mem z -> Ne z 0 /\ inv.Mem (1 / z)) /\
  (forall (a b q : Rect) (z w : Complex),
    a.div b = .ok q -> a.Mem z -> b.Mem w -> Ne w 0 /\ q.Mem (z / w))

/-- NUM-R04: endpoint-joining inclusion for functions monotone on a domain or
everywhere, instantiated to `exp`, `atan`, `log`, `sqrt`, positive-degree
`root`, `asin`, and `acos = pi / 2 - asin`. -/
def MonotoneKernelsInclusion : Prop :=
  (forall (f : Real -> Real) (S : Set Real), MonotoneOn f S ->
    forall (b r : Ball), b.Inside S -> KernelResult f b r ->
    forall x : Real, b.Mem x -> r.Mem (f x)) /\
  (forall f : Real -> Real, Monotone f ->
    forall (b r : Ball), KernelResult f b r ->
    forall x : Real, b.Mem x -> r.Mem (f x)) /\
  (forall (b r : Ball), KernelResult Real.exp b r ->
    forall x : Real, b.Mem x -> r.Mem (Real.exp x)) /\
  (forall (b r : Ball), KernelResult Real.arctan b r ->
    forall x : Real, b.Mem x -> r.Mem (Real.arctan x)) /\
  (forall (b r : Ball), b.Inside (Set.Ioi 0) -> KernelResult Real.log b r ->
    forall x : Real, b.Mem x -> r.Mem (Real.log x)) /\
  (forall (b r : Ball), b.Inside (Set.Ici 0) -> KernelResult Real.sqrt b r ->
    forall x : Real, b.Mem x -> r.Mem (Real.sqrt x)) /\
  (forall (n : Nat), Ne n 0 ->
    (forall x : Real, 0 <= x -> rootFn n x ^ n = x) /\
    MonotoneOn (rootFn n) (Set.Ici 0) /\
    (forall (b r : Ball), b.Inside (Set.Ici 0) -> KernelResult (rootFn n) b r ->
      forall x : Real, b.Mem x -> r.Mem (rootFn n x))) /\
  (forall (b r : Ball), b.Inside (Set.Icc (-1) 1) -> KernelResult Real.arcsin b r ->
    forall x : Real, b.Mem x -> r.Mem (Real.arcsin x)) /\
  (forall (p r : Ball), p.Mem Real.pi ->
    forall x : Real, r.Mem (Real.arcsin x) ->
    (((Ball.point (1 / 2)).mul p).sub r).Mem (Real.arccos x))

end Kalyx.Statements.Enclosures

end
