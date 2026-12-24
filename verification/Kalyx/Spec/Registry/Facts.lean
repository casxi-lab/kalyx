module

public import Kalyx.Spec.Registry.Identities
public import Kalyx.Spec.Registry.Verified
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Function registry: what a label states

A2 specification of the meaning of the labels of the function registry
(`docs/components/registry/contract.md`, "Node, domain and branch cuts" to
"Other fields"). `Label.Holds key label` is what the label states when the
record `key` holds it.

The meaning of a fact follows from that fact alone: a label that speaks of the
cut, the domain or the derivative of its record reads them from the function
of the record (`Kalyx.Spec.Registry.Semantics`), never from another slot. A
label is read at every degree `n ≥ 1` (`Key.Every`), where only `NoParity`, the
existence of a jump and the missing derivative at 0 of `OffCutOrRealNonzero`
speak of some degree, and operands are complex numbers.
The jumps and the cut, the values of the principal branch, the periods, the
zeros, the poles and the holomorphic region are stated as equalities, so a label
with a larger or a smaller set is false; the undefined points are only some of
the points outside the domain. Where a label would hold of a record for want of
an instance, such as a value on a cut where there is no cut, its meaning asks
for one.

A label that states nothing (`Table.silent`) is in no verified set. It means
`True` here, except a quarter-turn table whose four entries are all
`NoQuarterTurns`, which means `False`. `Label.empty`, and the methods of the
series at a regular point, which no statement verifies yet, mean `False`.
-/

@[expose] public section

namespace Kalyx.Spec.Registry

open Complex Filter Topology
open Kalyx.Spec.Terms (Constant zpowMeaning)

/-! ## Node, domain and branch cuts -/

/-- The condition of a domain label on the arguments of a call. -/
def Domain.Condition : Domain → List ℂ → Prop
  | .total, [_] => True
  | .cosineNonzero, [u] => cos u ≠ 0
  | .realUnitInterval, [u] => u.im = 0 ∧ -1 ≤ u.re ∧ u.re ≤ 1
  | .real, [u] => u.im = 0
  | .nonzero, [u] => u ≠ 0
  | .positiveDegree, [_, d] => ∃ m : ℤ, 1 ≤ m ∧ d = m
  | _, _ => False

/-- The record has a value exactly where the condition holds. -/
def Domain.Holds (key : Key) (x : Domain) : Prop :=
  ∀ args, (value key args).isSome ↔ x.Condition args

/-- `Real`: real arguments only, with real values. `Complex`: every argument
that is not real is in the domain. -/
def Support.Holds (key : Key) : Support → Prop
  | .real => key.Every fun f => ∀ u v, f u = some v → u.im = 0 ∧ v.im = 0
  | .complex => key.Every fun f => ∀ u : ℂ, u.im ≠ 0 → (f u).isSome

/-- The degrees that the call constructor rejects by their class: 0 and the
negative integers, the rationals that are not integers, `π`, `i`, and the
algebraic constants. A canonical term holds an algebraic constant only for a
number without a closed form, a root of an irreducible polynomial of degree at
least 2, so never a rational. The constructor builds the call for a degree of
any other form, such as `-i`, `2 π` or a zero witness, a product with the
coefficient 0, and the call has no value there. These forms are not listed,
although the value 0 of a witness is. -/
def ExcludedDegree (d : ℂ) : Prop :=
  (∃ m : ℤ, m ≤ 0 ∧ d = m) ∨ (∃ q : ℚ, ¬q.isInt ∧ d = q) ∨ d = Real.pi ∨ d = I ∨
    (∃ id, (Constant.real id).Valid ∧ (Constant.real id).hasClosedForm = false ∧
      ∃ x, id.NamesReal x ∧ d = x) ∨
    ∃ id, (Constant.complex id).Valid ∧ (Constant.complex id).hasClosedForm = false ∧
      id.NamesComplex d

/-- The listed exact arguments are outside the domain; for `NoPoints` the
record has a value at all arguments of the right number, so `rootn`, which has
none at the degree 0, is not one of them. `ExcludedDegrees` speaks of the
second argument. -/
def UndefinedPoints.Holds (key : Key) : UndefinedPoints → Prop
  | .noPoints => ∀ args, args.length = (record key).arity → (value key args).isSome
  | .oddHalfPiMultiples => key.Every fun f => ∀ m : ℤ, f ((2 * m + 1) * (Real.pi / 2)) = none
  | .beyondOneOrImaginary => key.Every fun f =>
    (∀ q : ℚ, 1 < |q| → f q = none) ∧ ∀ c : ℚ, c ≠ 0 → f (c * I) = none
  | .imaginaryMultiples => key.Every fun f => ∀ c : ℚ, c ≠ 0 → f (c * I) = none
  | .zero => key.Every fun f => f 0 = none
  | .excludedDegrees =>
    ∀ u, (value key [u, 1]).isSome ∧ ∀ d, ExcludedDegree d → value key [u, d] = none

/-- What a cut at one degree states of the function there. `NoCut`: no jump.
`Logarithm`: the nonpositive real axis, with jumps at the negative reals, and
the branch point 0 is outside the domain. `Root`: the same set and jumps, and
the function is 0 and continuous at the branch point. `RootFromDegreeTwo` is
never the cut at one degree. -/
def Cut.HoldsFor (f : ℂ → Option ℂ) : Cut → Prop
  | .noCut => jumps f = ∅
  | .logarithm => jumps f = negativeReals ∧ cutOf f = nonpositiveReals ∧ f 0 = none
  | .root =>
    jumps f = negativeReals ∧ cutOf f = nonpositiveReals ∧ f 0 = some 0 ∧
      TendsWithin f Set.univ 0 0
  | .rootFromDegreeTwo => False

/-- At every degree the record has the cut that the label gives there
(`Cut.atDegree`). The degree is meant to be that of the call and not
`Key.degree`, so `RootFromDegreeTwo` is false of `sqrt`, which has its cut
whatever `n` is. -/
def Cut.Holds (key : Key) (x : Cut) : Prop :=
  ∀ n, 1 ≤ n → (x.atDegree n).HoldsFor (key.fn n)

/-- The record has a jump at some degree. -/
def Key.HasJump (key : Key) : Prop := ∃ n, 1 ≤ n ∧ (jumps (key.fn n)).Nonempty

/-- `NoCut`: no jump, so no side. `Above`: at every point of the cut that is in
the domain, the value is the limit from the closed upper half-plane, and at
every jump the limit from the open lower half-plane exists and is another. -/
def ClosedSide.Holds (key : Key) : ClosedSide → Prop
  | .noCut => key.Every fun f => jumps f = ∅
  | .above => key.HasJump ∧ key.Every fun f =>
    (∀ u ∈ cutOf f, ∀ v, f u = some v → TendsWithin f upperSide u v) ∧
      ∀ u ∈ jumps f, ∃ w, TendsWithin f lowerSide u w ∧ f u ≠ some w

/-- The values on a cut at a negative real `u`: `ln |u| + π i`, and for a root
of the degree `d`, `|u| ^ (1/d) e ^ (i π / d)`. -/
noncomputable def CutValue.formula : CutValue → Option ℕ → ℂ → Option ℂ
  | .logarithm, _, u => some (Real.log ‖u‖ + Real.pi * I)
  | .root, some d, u => some ((‖u‖ ^ (1 / d : ℝ) : ℝ) * exp (I * (Real.pi / d)))
  | _, _, _ => none

/-- `NoCut`: no jump. Otherwise the value at every jump is the one written, and
it is the limit from the closed side. -/
def CutValue.Holds (key : Key) (x : CutValue) : Prop :=
  if x = .noCut then key.Every fun f => jumps f = ∅
  else
    key.HasJump ∧ ∀ n, 1 ≤ n → ∀ u ∈ jumps (key.fn n), ∃ v,
      x.formula (key.degree n) u = some v ∧ key.fn n u = some v ∧
        TendsWithin (key.fn n) upperSide u v

/-- The values of the principal branch, for a root of the degree `d`. The set
of `SingleValued` is not read. -/
def PrincipalRange.values : PrincipalRange → ℕ → Set ℂ
  | .singleValued, _ => Set.univ
  | .closedHalfPi, _ => {w | w.im = 0 ∧ -(Real.pi / 2) ≤ w.re ∧ w.re ≤ Real.pi / 2}
  | .zeroToPi, _ => {w | w.im = 0 ∧ 0 ≤ w.re ∧ w.re ≤ Real.pi}
  | .openHalfPi, _ => {w | w.im = 0 ∧ -(Real.pi / 2) < w.re ∧ w.re < Real.pi / 2}
  | .logarithmStrip, _ => {w | -Real.pi < w.im ∧ w.im ≤ Real.pi}
  | .rootArgument, d => {w | w = 0 ∨ -(Real.pi / d) < w.arg ∧ w.arg ≤ Real.pi / d}

/-- The function of which a record is a principal inverse: `sin`, `cos`, `tan`,
`exp`, and the power of the degree of a root; none for the other records. -/
noncomputable def Key.inverse (key : Key) (n : ℕ) (w : ℂ) : Option ℂ :=
  match key with
  | .asin => value .sin [w]
  | .acos => value .cos [w]
  | .atan => value .tan [w]
  | .log => value .exp [w]
  | .sqrt => some (w ^ 2)
  | .rootn => some (w ^ n)
  | _ => none

/-- The set is the set of the values of the record, and the value at `u` is the
one point of the set that the inverse function takes to `u`. `SingleValued`
states nothing. -/
def PrincipalRange.Holds (key : Key) (x : PrincipalRange) : Prop :=
  x = .singleValued ∨ ∀ n, 1 ≤ n →
    x.values ((key.degree n).getD n) = {w | ∃ u, key.fn n u = some w} ∧
      ∀ u w, key.fn n u = some w ↔
        w ∈ x.values ((key.degree n).getD n) ∧ key.inverse n w = some u

/-! ## Special values and symmetries -/

/-- The number that a point value names at the point `p`. -/
noncomputable def PointValue.number (p : ℂ) : PointValue → Option ℂ
  | .noValue => none
  | .zero | .zeroPi => some 0
  | .one => some 1
  | .argument => some p
  | .halfPi => some (Real.pi / 2)
  | .minusHalfPi => some (-(Real.pi / 2))
  | .pi => some Real.pi
  | .quarterPi => some (Real.pi / 4)
  | .minusQuarterPi => some (-(Real.pi / 4))

/-- The record has the named value at `p`. `NoValue` states nothing. -/
def PointValue.Holds (key : Key) (p : ℂ) (x : PointValue) : Prop :=
  x = .noValue ∨ key.Every fun f => (f p).isSome ∧ f p = x.number p

/-- `QuarterTurns`: the value at `m π/2`, `m` an integer, is that at the
remainder `m mod 4`, and is 0, 1, -1 or missing. `PrincipalRoots`, for a
rational `q` and the degree `d`: `q` itself at degree 1; `q ^ (1/d)` for
`q ≥ 0`; `|q| ^ (1/d) e ^ (i π / d)` for `q < 0`; and the value is the rational
`s` exactly when `s ^ d = q` and `s ≥ 0` or the degree is 1. `Modulus`: `|q|`,
`|c π| = |c| π` and `|c i| = |c|`. `NoFamily` states nothing. -/
def Family.Holds (key : Key) : Family → Prop
  | .noFamily => True
  | .quarterTurns => key.Every fun f => ∀ m : ℤ,
    f (m * (Real.pi / 2)) = f ((m % 4 : ℤ) * (Real.pi / 2)) ∧
      f (m * (Real.pi / 2)) ∈ [none, some 0, some 1, some (-1)]
  | .principalRoots => ∀ n, 1 ≤ n → ∃ d, key.degree n = some d ∧ ∀ q : ℚ,
    (d = 1 → key.fn n q = some q) ∧
      (0 ≤ q → key.fn n q = some ((q : ℝ) ^ (1 / d : ℝ) : ℝ)) ∧
      (q < 0 → key.fn n q = some ((|(q : ℝ)| ^ (1 / d : ℝ) : ℝ) * exp (I * (Real.pi / d)))) ∧
      ∀ s : ℚ, key.fn n q = some s ↔ s ^ d = q ∧ (0 ≤ s ∨ d = 1)
  | .modulus => key.Every fun f => ∀ c : ℚ,
    f c = some (|c| : ℚ) ∧ f (c * Real.pi) = some ((|c| : ℚ) * Real.pi) ∧
      f (c * I) = some (|c| : ℚ)

/-- The entry for the remainder `r`: the value at `(4 j + r) π/2` for every
integer `j`, or no value there for `Undefined`. `NoQuarterTurns` gives no
value, so it is false as an entry of a table. -/
def QuarterValue.HoldsAt (key : Key) (r : ℤ) (x : QuarterValue) : Prop :=
  key.Every fun f => ∀ j : ℤ,
    match x with
    | .noQuarterTurns => False
    | .zero => f ((4 * j + r) * (Real.pi / 2)) = some 0
    | .one => f ((4 * j + r) * (Real.pi / 2)) = some 1
    | .minusOne => f ((4 * j + r) * (Real.pi / 2)) = some (-1)
    | .undefined => f ((4 * j + r) * (Real.pi / 2)) = none

/-- The four entries of a quarter-turn table, for the remainders 0 to 3. -/
def QuarterTable.Holds (key : Key) (x : QuarterTable) : Prop :=
  x.turn0.HoldsAt key 0 ∧ x.turn1.HoldsAt key 1 ∧ x.turn2.HoldsAt key 2 ∧ x.turn3.HoldsAt key 3

/-- The generator of the periods: 0 for `NoPeriod`. -/
noncomputable def Period.generator : Period → ℂ
  | .noPeriod => 0
  | .twoPi => 2 * Real.pi
  | .pi => Real.pi
  | .twoPiI => 2 * Real.pi * I

/-- The periods of the record, the domain included, are exactly the integer
multiples of the generator; for `NoPeriod` only 0. -/
def Period.Holds (key : Key) (x : Period) : Prop :=
  key.Every fun f => ∀ p, (∀ u, f (u + p) = f u) ↔ ∃ m : ℤ, p = m * x.generator

/-- `f(-u) = s f(u) + c` at every `u`, where one side is defined exactly when
the other is. -/
def Reflects (f : ℂ → Option ℂ) (s c : ℂ) : Prop := ∀ u, f (-u) = (f u).map fun v => s * v + c

/-- `Odd`, `Even`, and `Reflection`, `f(-u) = π - f(u)`. `NoParity`: not at
every degree does the record have a formula of this kind, with any numbers for
`s` and `c`. A record has a parity when it has it at every degree, so `rootn`
has none, although its degree 1 is odd. -/
def Parity.Holds (key : Key) : Parity → Prop
  | .noParity => ¬key.Every fun f => ∃ s c, Reflects f s c
  | .odd => key.Every fun f => Reflects f (-1) 0
  | .even => key.Every fun f => Reflects f 1 0
  | .reflection => key.Every fun f => Reflects f (-1) Real.pi

/-- `Modulus`: the argument at a real `x ≥ 0`, and its negative at a real
`x ≤ 0`. `NoSignRule` states nothing. -/
def SignRule.Holds (key : Key) : SignRule → Prop
  | .noSignRule => True
  | .modulus => key.Every fun f => ∀ x : ℝ, (0 ≤ x → f x = some x) ∧ (x ≤ 0 → f x = some (-x))

/-- `f(ū)` is the conjugate of `f(u)`, or neither has a value. -/
def ConjugatesAt (f : ℂ → Option ℂ) (u : ℂ) : Prop :=
  f (starRingEnd ℂ u) = (f u).map (starRingEnd ℂ)

/-- `OnDomain`: at every operand. `OffCut`: at every operand off the cut, and
at no jump, of which there is one. -/
def Conjugation.Holds (key : Key) : Conjugation → Prop
  | .onDomain => key.Every fun f => ∀ u, ConjugatesAt f u
  | .offCut => key.HasJump ∧ key.Every fun f =>
    (∀ u ∉ cutOf f, ConjugatesAt f u) ∧ ∀ u ∈ jumps f, ¬ConjugatesAt f u

/-- The integer multiples of `π`. -/
def piMultiples : Set ℂ := {u | ∃ m : ℤ, u = m * Real.pi}

/-- The odd multiples of `π/2`. -/
def oddHalfPis : Set ℂ := {u | ∃ m : ℤ, u = (2 * m + 1) * (Real.pi / 2)}

/-- The zeros that a label names. -/
def ZerosAndPoles.zeros : ZerosAndPoles → Set ℂ
  | .multiplesOfPi | .tangentZerosAndPoles => piMultiples
  | .oddHalfPiMultiples => oddHalfPis
  | .zeroAtOrigin => {0}
  | .zeroAtOne => {1}
  | .noZeros => ∅

/-- The poles that a label names. -/
def ZerosAndPoles.poles : ZerosAndPoles → Set ℂ
  | .tangentZerosAndPoles => oddHalfPis
  | _ => ∅

/-- The zeros and the poles are exactly the named ones, and every pole is
simple and outside the domain. -/
def ZerosAndPoles.Holds (key : Key) (x : ZerosAndPoles) : Prop :=
  key.Every fun f =>
    {u | f u = some 0} = x.zeros ∧ {p | IsPole f p} = x.poles ∧
      ∀ p, IsPole f p → f p = none ∧ HasSimpleLimit f p

/-! ## Derivatives -/

/-- The derivative formula of a label at the operand `u` of a call of the
record at the degree `n`, where it is defined. `RootPower` with the degree `d`
of the record is `(1/d) (f(u) ^ (d - 1))⁻¹`, which is 1 at degree 1; `Sign` is
the case split on the half-lines, without a value at 0. -/
noncomputable def Derivative.formula (key : Key) (n : ℕ) (u : ℂ) : Derivative → Option ℂ
  | .cosine => value .cos [u]
  | .negativeSine => (value .sin [u]).map (-·)
  | .inverseCosineSquared => (value .cos [u]).bind (zpowMeaning · (-2))
  | .arcsine => (value .sqrt [1 - u ^ 2]).bind (zpowMeaning · (-1))
  | .arccosine => ((value .sqrt [1 - u ^ 2]).bind (zpowMeaning · (-1))).map (-·)
  | .arctangent => zpowMeaning (1 + u ^ 2) (-1)
  | .itself => key.fn n u
  | .reciprocal => zpowMeaning u (-1)
  | .rootPower => (key.degree n).bind fun d =>
    ((key.fn n u).bind fun v => zpowMeaning (v ^ (d - 1)) (-1)).map ((1 / d : ℂ) * ·)
  | .sign => open Classical in
    if u.im = 0 ∧ 0 < u.re then some 1 else if u.im = 0 ∧ u.re < 0 then some (-1) else none

/-- Wherever the record has a derivative with respect to its operand, in the
complex plane or along the real line, the formula is defined and is that
derivative. -/
def Derivative.Holds (key : Key) (x : Derivative) : Prop :=
  ∀ n, 1 ≤ n →
    (∀ u d, HasComplexDeriv (key.fn n) u d → x.formula key n u = some d) ∧
      ∀ (t : ℝ) d, HasRealDeriv (key.fn n) t d → x.formula key n t = some d

/-- The holomorphic region of a label, for the function `f` of the record: its
domain, its domain off the cut, or nothing for the records on real paths
only. -/
def Region.complex (f : ℂ → Option ℂ) : Region → Set ℂ
  | .domain => domainOf f
  | .offCutOrRealDomain | .offCutOrRealNonzero => domainOf f \ cutOf f
  | .realOpenUnitInterval | .realLine | .realNonzero => ∅

/-- The region of a label on real paths. -/
def Region.real (f : ℂ → Option ℂ) : Region → Set ℝ
  | .domain | .offCutOrRealDomain => {x | (x : ℂ) ∈ domainOf f}
  | .offCutOrRealNonzero => {x | (x : ℂ) ∈ domainOf f ∧ x ≠ 0}
  | .realOpenUnitInterval => Set.Ioo (-1) 1
  | .realLine => Set.univ
  | .realNonzero => {x | x ≠ 0}

/-- Both regions are open. The holomorphic one is the set of the points at
which the record has a complex derivative. The record has a derivative along
the real line at every point of the other one, and at no real point outside
both. The two labels that name the cut are those of a record that has one at
some degree, and `OffCutOrRealNonzero` is that of a record that also has, at some
degree, a value at 0 and no derivative along the real line there. -/
def Region.Holds (key : Key) (x : Region) : Prop :=
  (x ∈ [.offCutOrRealDomain, .offCutOrRealNonzero] → key.HasJump) ∧
    (x = .offCutOrRealNonzero →
      ∃ n, 1 ≤ n ∧ (0 : ℂ) ∈ domainOf (key.fn n) ∧ (0 : ℝ) ∉ realSet (key.fn n)) ∧
    key.Every fun f =>
      IsOpen (x.complex f) ∧ IsOpen (x.real f) ∧ x.complex f = complexSet f ∧
        x.real f ⊆ realSet f ∧ ∀ t ∈ realSet f, t ∈ x.real f ∨ (t : ℂ) ∈ x.complex f

/-! ## Series -/

/-- `NoPoles`: no pole. `TangentQuotient`: there is a pole, and near every pole
the record is `sin z / cos z`, where the cosine vanishes at the pole and the
sine does not. -/
def PoleExpansion.Holds (key : Key) : PoleExpansion → Prop
  | .noPoles => key.Every fun f => ∀ p, ¬IsPole f p
  | .tangentQuotient => key.Every fun f =>
    (∃ p, IsPole f p) ∧ ∀ p, IsPole f p →
      cos p = 0 ∧ sin p ≠ 0 ∧ ∀ᶠ z in 𝓝[≠] p, f z = some (sin z / cos z)

/-! ## Numerical evaluation -/

/-- The record whose function an enclosure kernel encloses. -/
def Kernel.key : Kernel → Key
  | .sine => .sin | .cosine => .cos | .tangent => .tan
  | .arcsine => .asin | .arccosine => .acos | .arctangent => .atan
  | .exponential => .exp | .logarithm => .log | .root => .rootn | .modulus => .abs

/-- The kernel encloses the function of the record, `Root` at the degree of the
record. -/
def Kernel.Holds (key : Key) (x : Kernel) : Prop :=
  ∀ n, 1 ≤ n → ∀ u, key.fn n u = x.key.fn ((key.degree n).getD n) u

/-- `RealEnclosure`: every operand in the domain is real. `NoRequirement`: some
operand in the domain is not. -/
def Requirement.Holds (key : Key) : Requirement → Prop
  | .noRequirement => key.Every fun f => ∃ u : ℂ, u.im ≠ 0 ∧ (f u).isSome
  | .realEnclosure => key.Every fun f => ∀ u, (f u).isSome → u.im = 0

/-- The record has a derivative along the real line at every real of its
domain, which is a constant times one function: a record of `keys` at the
operand, or an integer power of the operand. -/
def Key.HasRuleIn (key : Key) (keys : List Key) : Prop :=
  ∀ n, 1 ≤ n → ∃ (c : ℂ) (g : ℂ → Option ℂ),
    ((∃ k ∈ keys, g = k.fn n) ∨ ∃ m : ℤ, g = (zpowMeaning · m)) ∧
      ∀ x : ℝ, (key.fn n x).isSome → ∃ d, HasRealDeriv (key.fn n) x d ∧ (g x).map (c * ·) = some d

/-- `Eligible`: the record belongs to a list of records each of which has such a
rule within the list. `NotEligible` states nothing. -/
def TaylorModel.Holds (key : Key) : TaylorModel → Prop
  | .notEligible => True
  | .eligible => ∃ keys : List Key, key ∈ keys ∧ ∀ k ∈ keys, k.HasRuleIn keys

/-- The record that a binary64 entry computes. -/
def Binary64.key : Binary64 → Key
  | .sine => .sin | .cosine => .cos | .tangent => .tan
  | .arcsine => .asin | .arccosine => .acos | .arctangent => .atan
  | .exponential => .exp | .logarithm => .log
  | .squareRoot => .sqrt | .principalRoot => .rootn | .absoluteValue => .abs

/-- The entry computes the function of the record where the operand and the
value are real, `PrincipalRoot` at the degree of the call. -/
def Binary64.Holds (key : Key) (x : Binary64) : Prop :=
  ∀ n, 1 ≤ n → ∀ u v : ℝ, key.fn n u = some (v : ℂ) ↔ x.key.fn n u = some (v : ℂ)

/-! ## Other fields -/

/-- `Entire`: a complex derivative everywhere, and real at the reals.
`Meromorphic`: the domain is open and not the whole plane, the record has a
complex derivative on all of it and a pole at every point outside it, and it
is real at the reals. `RealAnalyticOnOpenUnitInterval` and
`RealAnalyticOnReals`: no complex domain, and real-analytic exactly on
`(-1, 1)`, not at the ends `-1` and 1 of the domain, or on the real line.
`OffCut`: there is a jump at some degree, the points with a complex derivative
are the domain off the cut, and the record is real at the positive reals; of the
negative reals nothing is stated. `NotAnalytic`:
holomorphic on no nonempty open set, and defined but not real-analytic at 0. -/
def Analyticity.Holds (key : Key) : Analyticity → Prop
  | .entire => key.Every fun f => complexSet f = Set.univ ∧ RealOnReals f
  | .meromorphic => key.Every fun f =>
    IsOpen (domainOf f) ∧ domainOf f ≠ Set.univ ∧ complexSet f = domainOf f ∧
      (∀ p ∉ domainOf f, IsPole f p) ∧ RealOnReals f
  | .realAnalyticOnOpenUnitInterval => key.Every fun f =>
    (∀ u ∈ domainOf f, u.im = 0) ∧ {x : ℝ | (x : ℂ) ∈ domainOf f} = Set.Icc (-1) 1 ∧
      {x | RealAnalyticAt f x} = Set.Ioo (-1) 1
  | .realAnalyticOnReals => key.Every fun f =>
    (∀ u ∈ domainOf f, u.im = 0) ∧ {x | RealAnalyticAt f x} = Set.univ
  | .offCut => key.HasJump ∧ key.Every fun f =>
    complexSet f = domainOf f \ cutOf f ∧ ∀ x : ℝ, 0 < x → ∃ y : ℝ, f x = some (y : ℂ)
  | .notAnalytic => key.Every fun f =>
    (∀ s : Set ℂ, IsOpen s → s.Nonempty → ¬s ⊆ complexSet f) ∧ (f 0).isSome ∧ ¬RealAnalyticAt f 0

/-- The classes of the values from the classes of the argument. `Root`, for the
degree `d` of the record: positive for a positive argument, nonnegative for a
nonnegative one, nonzero for a nonzero one; and for a negative argument the
argument itself at degree 1, not real from degree 2, and imaginary only at
degree 2. -/
def Inference.Holds (key : Key) : Inference → Prop
  | .realOnReals => key.Every RealOnReals
  | .realValued => key.Every fun f => ∀ u v, f u = some v → v.im = 0
  | .exponential => key.Every fun f =>
    (∀ x : ℝ, ∃ y : ℝ, 0 < y ∧ f x = some (y : ℂ)) ∧ ∀ u, f u ≠ some 0
  | .logarithm => key.Every fun f => ∀ x : ℝ, 0 < x → ∃ y : ℝ, f x = some (y : ℂ)
  | .modulus => key.Every fun f =>
    f 0 = some 0 ∧ ∀ u, ∃ y : ℝ, f u = some (y : ℂ) ∧ 0 ≤ y ∧ (u ≠ 0 → 0 < y)
  | .root => ∀ n, 1 ≤ n → ∃ d, key.degree n = some d ∧
    (∀ x : ℝ, 0 < x → ∃ y : ℝ, 0 < y ∧ key.fn n x = some (y : ℂ)) ∧
      (∀ x : ℝ, 0 ≤ x → ∃ y : ℝ, 0 ≤ y ∧ key.fn n x = some (y : ℂ)) ∧
      (∀ u, u ≠ 0 → key.fn n u ≠ some 0) ∧
      ∀ x : ℝ, x < 0 → ∃ v, key.fn n x = some v ∧
        (d = 1 → v = x) ∧ (2 ≤ d → v.im ≠ 0) ∧ (v.re = 0 ↔ d = 2)

/-! ## Labels and facts -/

/-- What a label states of the record that holds it. -/
def Label.Holds (key : Key) : Label → Prop
  | .domain x => x.Holds key
  | .support x => x.Holds key
  | .cut x => x.Holds key
  | .closedSide x => x.Holds key
  | .cutValue x => x.Holds key
  | .principalRange x => x.Holds key
  | .atZero x => x.Holds key 0
  | .atOne x => x.Holds key 1
  | .atMinusOne x => x.Holds key (-1)
  | .atUnit x => x.Holds key I
  | .family x => x.Holds key
  | .quarterTurns x => x.Holds key
  | .undefinedPoints x => x.Holds key
  | .period x => x.Holds key
  | .parity x => x.Holds key
  | .signRule x => x.Holds key
  | .conjugation x => x.Holds key
  | .zerosAndPoles x => x.Holds key
  | .derivative x => x.Holds key
  | .region x => x.Holds key
  | .expansion _ => False
  | .poleExpansion x => x.Holds key
  | .kernel x => x.Holds key
  | .requirement x => x.Holds key
  | .taylorModel x => x.Holds key
  | .binary64 x => x.Holds key
  | .analyticity x => x.Holds key
  | .inference x => x.Holds key
  | .empty _ => False

/-- What a registered fact states: its label of its record, or its identity. -/
def Fact.Holds : Fact → Prop
  | .cell key label => label.Holds key
  | .identity entry => entry.Holds

end Kalyx.Spec.Registry

end
