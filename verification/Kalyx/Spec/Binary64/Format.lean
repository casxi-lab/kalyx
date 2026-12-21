module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Log
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Binary64 scalar specification: format and real-level rounding

Mathematical model of an IEEE 754 binary floating-point format parametric in
precision `p` and exponent range `[emin, emax]`, instantiated to `binary64`
(`p = 53`, `emin = -1022`, `emax = 1023`), together with real-level directed
rounding (`down`, `up`), binade spacing (`quantumExp`, `ulp`), rounding to
nearest with ties to even (`choose`, `nearest`), and the error-bound
obligations (`HalfUlpBound`, `RelativeBound`).

Lean's built-in `Float` is never used.
-/

@[expose] public section

namespace Kalyx.Spec.Binary64

/-! ## The format as data -/

/-- A binary floating-point format: `p` significand bits and normal exponents
from `emin` to `emax`. The constraints hold for every IEEE 754 binary format. -/
structure Format where
  p : Nat
  emin : Int
  emax : Int
  p_pos : 0 < p
  emin_nonpos : emin <= 0
  p_le_emax : (p : Int) - 1 <= emax

/-- The IEEE 754 binary64 format: 53 significand bits and normal exponents from
`-1022` to `1023`. -/
def binary64 : Format :=
  Format.mk 53 (-1022) 1023 (by decide) (by decide) (by decide)

namespace Format

variable (F : Format)

/-- The quantum exponent of the subnormal range: `2 ^ qmin` is the smallest
positive subnormal value (`2 ^ (-1074)` for binary64). -/
def qmin : Int := F.emin - ((F.p : Int) - 1)

/-- The quantum exponent of the largest binade (`971` for binary64). -/
def qmax : Int := F.emax - ((F.p : Int) - 1)

/-- The finite representable values as reals: a signed integer significand of
at most `p` bits times a power of two whose exponent lies in `[qmin, qmax]`. -/
noncomputable def repr : Set Real :=
  Set.image (fun me : Prod Int Int => (me.1 : Real) * (2 : Real) ^ me.2)
    (Set.prod (Set.Icc (-(2 ^ F.p - 1)) (2 ^ F.p - 1)) (Set.Icc F.qmin F.qmax))

/-- The largest finite representable value: `(2 ^ p - 1) * 2 ^ qmax`. -/
noncomputable def maxFinite : Real := (2 ^ F.p - 1) * (2 : Real) ^ F.qmax

/-- Overflow threshold for rounding to nearest: the midpoint between
`maxFinite` and `2 ^ (emax + 1)`, which ties to the even side (infinity). -/
noncomputable def threshold : Real := F.maxFinite + (2 : Real) ^ (F.emax - F.p)

/-! ## Directed rounding on reals -/

/-- The representable values at or below `x`. -/
noncomputable def below (x : Real) : Set Real :=
  {f : Real | F.repr f /\ f <= x}

/-- The representable values at or above `x`. -/
noncomputable def above (x : Real) : Set Real :=
  {f : Real | F.repr f /\ x <= f}

/-- Rounding toward negative infinity as a real number. Outside
`[-maxFinite, +inf)`, where `below x` is empty, `sSup` takes the conventional
value `0`; `Format.round` handles overflow explicitly. -/
noncomputable def down (x : Real) : Real := sSup (F.below x)

/-- Rounding toward positive infinity as a real number. Outside
`(-inf, maxFinite]`, where `above x` is empty, `sInf` takes the conventional
value `0`; `Format.round` handles overflow explicitly. -/
noncomputable def up (x : Real) : Real := sInf (F.above x)

/-! ## Rounding to nearest, ties to even -/

/-- The exponent of the unit in the last place of `x`; in the subnormal range
and at zero it is `qmin`. Zero is handled separately so that `Int.log 2 0`
never enters. -/
noncomputable def quantumExp (x : Real) : Int :=
  open Classical in
  if x = 0 then F.qmin else max (Int.log 2 |x|) F.emin - ((F.p : Int) - 1)

/-- The unit in the last place of `x`. -/
noncomputable def ulp (x : Real) : Real := (2 : Real) ^ F.quantumExp x

/-- Choice between neighbours `d <= x <= u`: the nearer value, and on an exact
midpoint tie the value with an even significand read off `Int.floor (x / ulp x)`. -/
noncomputable def choose (x d u : Real) : Real :=
  open Classical in
  if x - d < u - x then d
  else if u - x < x - d then u
  else if Even (Int.floor (x / F.ulp x)) then d else u

/-- Rounding to nearest with ties to even as a real number, saturating at
`+maxFinite` and `-maxFinite`; `Format.round` applies the overflow threshold. -/
noncomputable def nearest (x : Real) : Real :=
  open Classical in
  if x < -F.maxFinite then -F.maxFinite
  else if F.maxFinite < x then F.maxFinite
  else F.choose x (F.down x) (F.up x)

/-! ## Error-bound obligations -/

/-- Refinement obligation: rounding to nearest moves a value within the finite
range by at most half its ulp. -/
def HalfUlpBound : Prop :=
  forall x : Real, |x| <= F.maxFinite -> |x - F.nearest x| <= F.ulp x / 2

/-- Relative error bound `2 ^ (-p)` (`2 ^ (-53)` for binary64) throughout the
normal range. -/
def RelativeBound : Prop :=
  forall x : Real, (2 : Real) ^ F.emin <= |x| -> |x| <= F.maxFinite ->
    |x - F.nearest x| <= (2 : Real) ^ (-(F.p : Int)) * |x|

end Format

end Kalyx.Spec.Binary64

end
