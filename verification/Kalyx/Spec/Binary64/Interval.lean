module

public import Kalyx.Spec.Binary64.PublicBoundary
public import Kalyx.Spec.Fields.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Order.Bounds.Basic

/-!
# Binary64 scalar specification: intervals with exact endpoints

The mathematical model of the outward-rounded intervals of the scalar path
(`docs/components/binary64/contract.md`, FP-R08). Endpoints are exact numbers
here; the intervals that the library stores, whose endpoints are 64-bit
patterns, are in `Kalyx.Spec.Binary64.IntervalBits` and are related to these.

* `Interval` has real endpoints. Its operations round the exact extreme
  endpoints outward and are meaningful where these lie in the finite range.
* `XInterval` has endpoints in the extended reals, which is what the library
  computes with: an infinite endpoint is an unbounded side, never an enclosed
  value. An exact endpoint beyond `maxFinite` overflows to such a side, so no
  operation needs a hypothesis on the range.

A product of a zero endpoint and an infinite one contributes `0`, the
convention of the extended reals, because an interval encloses reals only. The
inverse of an infinite endpoint is `0`, the bound that the reciprocals
approach.

A partial operation has three outcomes, and the first two are kept apart: a
fault, when no enclosed real lies in the domain; `undecided`, when some do and
some do not; and a value, when all do.

The rounding is a parameter: `RoundingPair.Outward` is the property that
inclusion needs, and `Format.directed` is the pair of the format, which is the
one that the library's endpoints equal.
-/

@[expose] public section

namespace Kalyx.Spec.Binary64

open Kalyx.Spec.Fields (ZeroTest)

/-! ## Outward rounding -/

/-- A rounding toward negative infinity and one toward positive infinity. -/
structure RoundingPair where
  rd : Real -> Real
  ru : Real -> Real

/-- What inclusion needs of a rounding pair of the format `F`: in the finite
range the first never rises above its argument and the second never falls below
it. -/
def RoundingPair.Outward (F : Format) (R : RoundingPair) : Prop :=
  (forall x : Real, -F.maxFinite <= x -> R.rd x <= x) /\
  (forall x : Real, x <= F.maxFinite -> x <= R.ru x)

/-- The directed roundings of the format itself. -/
noncomputable def Format.directed (F : Format) : RoundingPair := RoundingPair.mk F.down F.up

/-! ## Outcomes of partial operations -/

/-- The outcome of a partial interval operation: a fault, the state that the
enclosure does not decide the domain (`IntervalOutcome::Undecided`), or a value. -/
inductive IntervalOutcome (A : Type) where
  | fault (kind : ScalarFault)
  | undecided
  | value (result : A)
  deriving DecidableEq, Repr

/-- Two outcomes agree when they are the same fault, both undecided, or values
that `r` relates. -/
def IntervalOutcome.Agrees {A B : Type} (r : A -> B -> Prop) :
    IntervalOutcome A -> IntervalOutcome B -> Prop
  | .fault k, .fault l => k = l
  | .undecided, .undecided => True
  | .value a, .value b => r a b
  | _, _ => False

/-! ## Intervals with real endpoints -/

/-- A closed interval with real endpoints. A pair with `hi < lo` encloses
nothing. -/
structure Interval where
  lo : Real
  hi : Real

namespace Interval

/-- The reals that an interval encloses. -/
def Contains (I : Interval) (x : Real) : Prop := I.lo <= x /\ x <= I.hi

variable (R : RoundingPair)

/-- Addition. -/
noncomputable def add (I J : Interval) : Interval :=
  Interval.mk (R.rd (I.lo + J.lo)) (R.ru (I.hi + J.hi))

/-- Subtraction. -/
noncomputable def sub (I J : Interval) : Interval :=
  Interval.mk (R.rd (I.lo - J.hi)) (R.ru (I.hi - J.lo))

/-- The least of the four endpoint products. -/
noncomputable def mulLo (I J : Interval) : Real :=
  min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))

/-- The greatest of the four endpoint products. -/
noncomputable def mulHi (I J : Interval) : Real :=
  max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))

/-- Multiplication. -/
noncomputable def mul (I J : Interval) : Interval :=
  Interval.mk (R.rd (mulLo I J)) (R.ru (mulHi I J))

/-- The zero test: `nonzero` when the interval excludes zero, `zero` for the
point `[0, 0]`, `undecided` for every other interval around zero. -/
noncomputable def isZero (I : Interval) : ZeroTest Unit :=
  open Classical in
  if 0 < I.lo \/ I.hi < 0 then .nonzero
  else if I.lo = 0 /\ I.hi = 0 then .zero
  else .undecided ()

/-- The reciprocal. A reversed pair is a fault before the domain is looked at,
as it is where an interval is constructed. -/
noncomputable def recip (J : Interval) : IntervalOutcome Interval :=
  open Classical in
  if J.hi < J.lo then .fault .invalidInterval
  else if 0 < J.lo \/ J.hi < 0 then .value (Interval.mk (R.rd (1 / J.hi)) (R.ru (1 / J.lo)))
  else if J.lo = 0 /\ J.hi = 0 then .fault .divisionByZero
  else .undecided

/-- The least of the four endpoint quotients. -/
noncomputable def divLo (I J : Interval) : Real :=
  min (min (I.lo / J.lo) (I.lo / J.hi)) (min (I.hi / J.lo) (I.hi / J.hi))

/-- The greatest of the four endpoint quotients. -/
noncomputable def divHi (I J : Interval) : Real :=
  max (max (I.lo / J.lo) (I.lo / J.hi)) (max (I.hi / J.lo) (I.hi / J.hi))

/-- Division: one rounding for each endpoint quotient, not the product with a
rounded reciprocal, and otherwise the outcome of the reciprocal. -/
noncomputable def div (I J : Interval) : IntervalOutcome Interval :=
  match recip R J with
  | .value _ => .value (Interval.mk (R.rd (divLo I J)) (R.ru (divHi I J)))
  | outcome => outcome

/-- The principal square root. -/
noncomputable def sqrt (I : Interval) : IntervalOutcome Interval :=
  open Classical in
  if I.hi < I.lo then .fault .invalidInterval
  else if I.hi < 0 then .fault .outsideDomain
  else if I.lo < 0 then .undecided
  else .value (Interval.mk (R.rd (Real.sqrt I.lo)) (R.ru (Real.sqrt I.hi)))

end Interval

/-! ## Intervals with extended endpoints -/

/-- An interval whose sides may be unbounded. -/
structure XInterval where
  lo : EReal
  hi : EReal

namespace XInterval

/-- The reals that an interval encloses; the infinities are never among them. -/
def Contains (X : XInterval) (x : Real) : Prop := X.lo <= (x : EReal) /\ (x : EReal) <= X.hi

/-- What the constructor of the library ensures: ordered endpoints and no
infinity that points into the interval. `ExtendedIntervalOperations` states
that these are exactly the intervals that enclose a real. -/
def Valid (X : XInterval) : Prop :=
  X.lo <= X.hi /\ Ne X.lo (Top.top : EReal) /\ Ne X.hi (Bot.bot : EReal)

/-- The endpoints of `Z` are the infimum and the supremum, in the extended reals,
of the reals with the property `S`: the bounds that no enclosure of `S` can
improve. -/
def IsHull (Z : XInterval) (S : Real -> Prop) : Prop :=
  IsGLB {u : EReal | exists x : Real, S x /\ u = (x : EReal)} Z.lo /\
    IsLUB {u : EReal | exists x : Real, S x /\ u = (x : EReal)} Z.hi

/-- An interval with real endpoints. -/
def ofInterval (I : Interval) : XInterval := XInterval.mk (I.lo : EReal) (I.hi : EReal)

/-- The interval `[1, 1]`. -/
noncomputable def one : XInterval := XInterval.mk 1 1

/-- Negation, which is exact. -/
noncomputable def neg (X : XInterval) : XInterval := XInterval.mk (-X.hi) (-X.lo)

/-- The zero test, as for real endpoints. -/
noncomputable def isZero (X : XInterval) : ZeroTest Unit :=
  open Classical in
  if 0 < X.lo \/ X.hi < 0 then .nonzero
  else if X.lo = 0 /\ X.hi = 0 then .zero
  else .undecided ()

variable (F : Format) (R : RoundingPair)

/-- Rounding of an exact lower endpoint, with overflow to an unbounded side. -/
noncomputable def rd (u : EReal) : EReal :=
  open Classical in
  if u = Bot.bot then Bot.bot
  else if u = Top.top then Top.top
  else if u.toReal < -F.maxFinite then Bot.bot
  else (R.rd u.toReal : EReal)

/-- Rounding of an exact upper endpoint, with overflow to an unbounded side. -/
noncomputable def ru (u : EReal) : EReal :=
  open Classical in
  if u = Bot.bot then Bot.bot
  else if u = Top.top then Top.top
  else if F.maxFinite < u.toReal then Top.top
  else (R.ru u.toReal : EReal)

/-- The outward rounding of an interval. -/
noncomputable def outward (X : XInterval) : XInterval := XInterval.mk (rd F R X.lo) (ru F R X.hi)

/-- Addition. -/
noncomputable def add (X Y : XInterval) : XInterval :=
  outward F R (XInterval.mk (X.lo + Y.lo) (X.hi + Y.hi))

/-- Subtraction. -/
noncomputable def sub (X Y : XInterval) : XInterval :=
  outward F R (XInterval.mk (X.lo - Y.hi) (X.hi - Y.lo))

/-- The least and the greatest of the four endpoint products. -/
noncomputable def mulRange (X Y : XInterval) : XInterval :=
  XInterval.mk (min (min (X.lo * Y.lo) (X.lo * Y.hi)) (min (X.hi * Y.lo) (X.hi * Y.hi)))
    (max (max (X.lo * Y.lo) (X.lo * Y.hi)) (max (X.hi * Y.lo) (X.hi * Y.hi)))

/-- Multiplication. -/
noncomputable def mul (X Y : XInterval) : XInterval := outward F R (mulRange X Y)

/-- The least and the greatest of the four endpoint quotients. It is meant for
a divisor that excludes zero, so that the inverse of zero never enters. -/
noncomputable def divRange (X Y : XInterval) : XInterval :=
  XInterval.mk (min (min (X.lo / Y.lo) (X.lo / Y.hi)) (min (X.hi / Y.lo) (X.hi / Y.hi)))
    (max (max (X.lo / Y.lo) (X.lo / Y.hi)) (max (X.hi / Y.lo) (X.hi / Y.hi)))

/-- Division, for a divisor with bounded or unbounded sides: a fault for the
point zero, undecided for every other divisor around zero, and otherwise the
outward rounding of the extreme endpoint quotients. -/
noncomputable def div (X Y : XInterval) : IntervalOutcome XInterval :=
  match isZero Y with
  | .zero => .fault .divisionByZero
  | .undecided _ => .undecided
  | .nonzero => .value (outward F R (divRange X Y))

/-- The reciprocal, with the same outcomes. -/
noncomputable def recip (Y : XInterval) : IntervalOutcome XInterval :=
  match isZero Y with
  | .zero => .fault .divisionByZero
  | .undecided _ => .undecided
  | .nonzero => .value (outward F R (XInterval.mk (Y.hi)⁻¹ (Y.lo)⁻¹))

/-- The square root of an exact endpoint; an unbounded upper side stays
unbounded. It is meant for `0 <= u`. -/
noncomputable def sqrtEndpoint (u : EReal) : EReal :=
  open Classical in
  if u = Top.top then Top.top else (Real.sqrt u.toReal : EReal)

/-- The principal square root: a fault when the interval lies below zero,
undecided when it straddles zero, and otherwise the outward rounding of the
square roots of the endpoints, also of an unbounded one. -/
noncomputable def sqrt (X : XInterval) : IntervalOutcome XInterval :=
  open Classical in
  if X.hi < 0 then .fault .outsideDomain
  else if X.lo < 0 then .undecided
  else .value (outward F R (XInterval.mk (sqrtEndpoint X.lo) (sqrtEndpoint X.hi)))

/-! ### Selection of the extreme candidates by sign

The library forms the endpoint products that the signs of the operands select,
and four candidates only when both operands have zero in their interior. -/

/-- The endpoint products that the signs of the operands select. -/
noncomputable def mulSelected (X Y : XInterval) : XInterval :=
  open Classical in
  if 0 <= X.lo then
    if 0 <= Y.lo then XInterval.mk (X.lo * Y.lo) (X.hi * Y.hi)
    else if Y.hi <= 0 then XInterval.mk (X.hi * Y.lo) (X.lo * Y.hi)
    else XInterval.mk (X.hi * Y.lo) (X.hi * Y.hi)
  else if X.hi <= 0 then
    if 0 <= Y.lo then XInterval.mk (X.lo * Y.hi) (X.hi * Y.lo)
    else if Y.hi <= 0 then XInterval.mk (X.hi * Y.hi) (X.lo * Y.lo)
    else XInterval.mk (X.lo * Y.hi) (X.lo * Y.lo)
  else if 0 <= Y.lo then XInterval.mk (X.lo * Y.hi) (X.hi * Y.hi)
  else if Y.hi <= 0 then XInterval.mk (X.hi * Y.lo) (X.lo * Y.lo)
  else XInterval.mk (min (X.lo * Y.hi) (X.hi * Y.lo)) (max (X.lo * Y.lo) (X.hi * Y.hi))

/-- The endpoint quotients that the signs of the dividend select for a divisor
above zero. -/
noncomputable def divSelectedPositive (X Y : XInterval) : XInterval :=
  open Classical in
  XInterval.mk (if 0 <= X.lo then X.lo / Y.hi else X.lo / Y.lo)
    (if X.hi <= 0 then X.hi / Y.hi else X.hi / Y.lo)

/-- The endpoint quotients that the signs of the operands select, for a divisor
that excludes zero: a divisor below zero is negated together with the
dividend. -/
noncomputable def divSelected (X Y : XInterval) : XInterval :=
  open Classical in
  if Y.hi < 0 then divSelectedPositive X.neg Y.neg else divSelectedPositive X Y

end XInterval

end Kalyx.Spec.Binary64

end
