module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Kalyx.Spec.Context.Core

/-!
# Real and complex enclosures: core data, outward rounding, and arithmetic

A2 formal specification of rational-endpoint real enclosures (`Ball`), outward
dyadic rounding (`Rounding`, `gridDown`, `gridUp`), real interval arithmetic
(NUM-R01, NUM-R02), complex rectangles (`Rect`, NUM-R03), machine-width
predicates (`u32Max`, `FitsI64`), and kernel-level outcomes (`Error`,
`KernelState`, `Outcome`, partial NUM-R07).

Indeterminate conditions on non-point enclosures (such as division by a
non-point interval or rectangle containing zero) settle to the mathematical
state `Outcome.state KernelState.undecided` (`Settled::State(MathState::Undecided)`),
never to an error. Point-zero divisors report `Error.divisionByZero`
(`FaultKind::DivisionByZero`), reversed endpoints report `Error.invalidInterval`
(`FaultKind::InvalidInterval`), and exceeded exponent or bit limits report
structured `Kalyx.Spec.Context.Failure` values via `Error.resource`.

This specification contains no references to `num-bigint`, `num-rational`, or
machine floating-point types.
-/

@[expose] public section

namespace Kalyx.Spec.Enclosures

open Kalyx.Spec.Context (Failure LimitField LimitAmount fieldExceeded)

/-! ## Errors, kernel states, and outcomes -/

/-- Faults and request-context failures of the numerical kernel. -/
inductive Error where
  | divisionByZero
  | outsideDomain
  | invalidInterval
  | resource (failure : Failure)
  deriving DecidableEq, Repr

/-- Kernel-level mathematical result states (partial NUM-R07): an undecided
condition on an enclosure (`MathState::Undecided`) or a reached series
iteration bound (`MathState::IterationLimit`). Evaluation-framework states
such as insufficient precision belong to the tier A1 framework outside this
specification. -/
inductive KernelState where
  | undecided
  | iterationLimit
  deriving DecidableEq, Repr

/-- Outcome of a numerical kernel operation: an error (`err`), a mathematical
result state (`state`, matching `Settled::State`), or a certified value (`ok`,
matching `Settled::Value`). -/
inductive Outcome (A : Type) where
  | err (error : Error)
  | state (s : KernelState)
  | ok (value : A)
  deriving DecidableEq, Repr

/-! ## Machine widths -/

/-- Largest `u32`, bounding the bit width of a validated precision. -/
def u32Max : Nat := 2 ^ 32 - 1

/-- Whether an integer exponent fits in `i64`. -/
def FitsI64 (n : Int) : Prop := -(2 ^ 63) <= n /\ n < 2 ^ 63

/-! ## Real enclosures (NUM-R01) -/

/-- A closed real interval with exact rational endpoints `lo <= hi`. -/
@[ext]
structure Ball where
  lo : Rat
  hi : Rat
  le : lo <= hi
  deriving DecidableEq

/-- Membership of a real number in an interval enclosure. -/
def Ball.Mem (b : Ball) (x : Real) : Prop :=
  (b.lo : Real) <= x /\ x <= (b.hi : Real)

/-- Point interval `[q, q]`. -/
def Ball.point (q : Rat) : Ball :=
  Ball.mk q q le_rfl

/-- Whether `b` is the exact point interval `[0, 0]`. -/
def Ball.isZeroPoint (b : Ball) : Bool :=
  decide (b.lo = 0 /\ b.hi = 0)

/-- Whether `0` lies in `b` (`b.lo <= 0 <= b.hi`). -/
def Ball.containsZero (b : Ball) : Bool :=
  decide (b.lo <= 0 /\ 0 <= b.hi)

/-- Interval construction (`RealBall::from_bounds`): reversed bounds yield
`Error.invalidInterval`. -/
def Ball.ofBounds (lo hi : Rat) : Outcome Ball :=
  if h : lo <= hi then .ok (Ball.mk lo hi h) else .err .invalidInterval

/-- A dyadic rational: an integer times an integer power of two. -/
def Dyadic (q : Rat) : Prop :=
  exists m e : Int, q = (m : Rat) * (2 : Rat) ^ e

/-- A dyadic rational with significand strictly below `2 ^ bits`. -/
def DyadicAt (bits : Nat) (q : Rat) : Prop :=
  exists m e : Int, m.natAbs < 2 ^ bits /\ q = (m : Rat) * (2 : Rat) ^ e

/-! ## Outward rounding (NUM-R01) -/

/-- Lower rounding contract: never exceeds the argument. -/
def RoundsDown (f : Rat -> Rat) : Prop :=
  forall q, f q <= q

/-- Upper rounding contract: never falls below the argument. -/
def RoundsUp (f : Rat -> Rat) : Prop :=
  forall q, q <= f q

/-- An outward rounding pair mapping rationals to dyadic endpoints. -/
structure Rounding where
  down : Rat -> Rat
  up : Rat -> Rat
  roundsDown : RoundsDown down
  roundsUp : RoundsUp up
  downDyadic : forall q, Dyadic (down q)
  upDyadic : forall q, Dyadic (up q)

/-- Rounding a real interval outward with `r`. -/
def Ball.round (r : Rounding) (b : Ball) : Ball :=
  Ball.mk (r.down b.lo) (r.up b.hi) ((r.roundsDown b.lo).trans (b.le.trans (r.roundsUp b.hi)))

/-- Rounding down to the dyadic grid of multiples of `2 ^ (-k)`. -/
def gridDown (k : Nat) (q : Rat) : Rat :=
  (Int.floor (q * (2 : Rat) ^ k) : Rat) / (2 : Rat) ^ k

/-- Rounding up to the dyadic grid of multiples of `2 ^ (-k)`. -/
def gridUp (k : Nat) (q : Rat) : Rat :=
  (Int.ceil (q * (2 : Rat) ^ k) : Rat) / (2 : Rat) ^ k

/-! ## Interval arithmetic (NUM-R02) -/

/-- Negation of an interval. -/
def Ball.neg (b : Ball) : Ball :=
  Ball.mk (-b.hi) (-b.lo) (neg_le_neg b.le)

/-- Addition of intervals. -/
def Ball.add (a b : Ball) : Ball :=
  Ball.mk (a.lo + b.lo) (a.hi + b.hi) (add_le_add a.le b.le)

/-- Subtraction of intervals. -/
def Ball.sub (a b : Ball) : Ball :=
  Ball.mk (a.lo - b.hi) (a.hi - b.lo) (sub_le_sub a.le b.le)

/-- Multiplication of intervals via the four endpoint products. -/
def Ball.mul (a b : Ball) : Ball :=
  Ball.mk
    (min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)))
    (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)))
    (((min_le_left _ _).trans (min_le_left _ _)).trans
      ((le_max_left _ _).trans (le_max_left _ _)))

/-- Reciprocal of an interval: point zero is `Error.divisionByZero`, a
non-point interval containing zero settles to `KernelState.undecided`, and any
interval excluding zero inverts its endpoints. -/
def Ball.reciprocal (b : Ball) : Outcome Ball :=
  if b.lo = 0 /\ b.hi = 0 then .err .divisionByZero
  else if h : b.lo <= 0 /\ 0 <= b.hi then .state .undecided
  else .ok (Ball.mk (1 / b.hi) (1 / b.lo) (by
    cases not_and_or.mp h with
    | inl hlo => exact one_div_le_one_div_of_le (not_le.mp hlo) b.le
    | inr hhi => exact one_div_le_one_div_of_neg_of_le (not_le.mp hhi) b.le))

/-- Division of intervals via `Ball.reciprocal`. -/
def Ball.div (a b : Ball) : Outcome Ball :=
  match b.reciprocal with
  | .ok r => .ok (a.mul r)
  | .err e => .err e
  | .state s => .state s

/-- Squaring an interval: lower bound is `0` when the interval contains `0`. -/
def Ball.square (b : Ball) : Ball :=
  if b.lo <= 0 /\ 0 <= b.hi then
    Ball.mk 0 (max (b.lo ^ 2) (b.hi ^ 2)) (le_max_of_le_left (sq_nonneg _))
  else
    Ball.mk (min (b.lo ^ 2) (b.hi ^ 2)) (max (b.lo ^ 2) (b.hi ^ 2)) min_le_max

/-- Absolute value of an interval: lower bound is `0` when `0` is contained. -/
def Ball.abs (b : Ball) : Ball :=
  if b.lo <= 0 /\ 0 <= b.hi then
    Ball.mk 0 (max |b.lo| |b.hi|) (le_max_of_le_left (abs_nonneg _))
  else
    Ball.mk (min |b.lo| |b.hi|) (max |b.lo| |b.hi|) min_le_max

/-- Interval hull of two intervals. -/
def Ball.hull (a b : Ball) : Ball :=
  Ball.mk (min a.lo b.lo) (max a.hi b.hi)
    ((min_le_left _ _).trans (a.le.trans (le_max_left _ _)))

/-- Natural power of an interval by repeated multiplication. -/
def Ball.npow (b : Ball) : Nat -> Ball
  | 0 => Ball.point 1
  | n + 1 => (b.npow n).mul b

/-- Integer power of an interval bounded by `maxExponent`. An exponent whose
magnitude exceeds `maxExponent` reports a structured `LimitField.exponent`
resource limit error; a negative exponent inverts via `Ball.reciprocal`. -/
def Ball.pow (b : Ball) (n : Int) (maxExponent : Nat) : Outcome Ball :=
  if maxExponent < n.natAbs then
    .err (.resource (fieldExceeded .exponent maxExponent (.required n.natAbs)))
  else if 0 <= n then
    .ok (b.npow n.natAbs)
  else
    (b.npow n.natAbs).reciprocal

/-! ## Complex rectangles (NUM-R03) -/

/-- Axis-aligned rectangular complex enclosure `[re.lo, re.hi] + i [im.lo, im.hi]`. -/
@[ext]
structure Rect where
  re : Ball
  im : Ball
  deriving DecidableEq

/-- Membership of a complex number in a rectangle enclosure. -/
def Rect.Mem (r : Rect) (z : Complex) : Prop :=
  r.re.Mem z.re /\ r.im.Mem z.im

/-- Point rectangle `re + i * im`. -/
def Rect.point (re im : Rat) : Rect :=
  Rect.mk (Ball.point re) (Ball.point im)

/-- Whether `r` is the exact point rectangle `0 + 0i`. -/
def Rect.isZeroPoint (r : Rect) : Bool :=
  r.re.isZeroPoint && r.im.isZeroPoint

/-- Whether `0` lies in `r`. -/
def Rect.containsZero (r : Rect) : Bool :=
  r.re.containsZero && r.im.containsZero

/-- Negation of a complex rectangle. -/
def Rect.neg (r : Rect) : Rect :=
  Rect.mk r.re.neg r.im.neg

/-- Complex conjugate of a rectangle. -/
def Rect.conj (r : Rect) : Rect :=
  Rect.mk r.re r.im.neg

/-- Componentwise addition of complex rectangles. -/
def Rect.add (a b : Rect) : Rect :=
  Rect.mk (a.re.add b.re) (a.im.add b.im)

/-- Componentwise subtraction of complex rectangles. -/
def Rect.sub (a b : Rect) : Rect :=
  Rect.mk (a.re.sub b.re) (a.im.sub b.im)

/-- Complex rectangle product `(ac - bd) + (ad + bc)i`. -/
def Rect.mul (a b : Rect) : Rect :=
  Rect.mk ((a.re.mul b.re).sub (a.im.mul b.im)) ((a.re.mul b.im).add (a.im.mul b.re))

/-- Squared modulus enclosure `re ^ 2 + im ^ 2`. -/
def Rect.normSq (r : Rect) : Ball :=
  r.re.square.add r.im.square

/-- Complex reciprocal `conj(z) / |z|^2`: point zero is `Error.divisionByZero`,
a non-point rectangle containing zero settles to `KernelState.undecided`, and
otherwise each component divides by `normSq`. -/
def Rect.reciprocal (r : Rect) : Outcome Rect :=
  if r.re.lo = 0 /\ r.re.hi = 0 /\ r.im.lo = 0 /\ r.im.hi = 0 then
    .err .divisionByZero
  else if (r.re.lo <= 0 /\ 0 <= r.re.hi) /\ (r.im.lo <= 0 /\ 0 <= r.im.hi) then
    .state .undecided
  else
    let norm := r.normSq
    match r.re.div norm, r.im.neg.div norm with
    | .ok rePart, .ok imPart => .ok (Rect.mk rePart imPart)
    | .err e, _ => .err e
    | _, .err e => .err e
    | .state s, _ => .state s
    | _, .state s => .state s

/-- Complex division `a / b` via `b.reciprocal`. -/
def Rect.div (a b : Rect) : Outcome Rect :=
  match b.reciprocal with
  | .ok inv => .ok (a.mul inv)
  | .err e => .err e
  | .state s => .state s

end Kalyx.Spec.Enclosures

end
