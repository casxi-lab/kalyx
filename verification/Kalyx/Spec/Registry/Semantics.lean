module

public import Kalyx.Spec.Registry.Records
public import Kalyx.Spec.Terms.Semantics
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Function registry: the functions of the records

A2 specification of the partial functions that the records of the function
registry denote (`docs/components/registry/contract.md`, "Normative source"
and "Node, domain and branch cuts"; the conventions of DLMF chapter 4 with the
deviations that the contract lists), and of the notions of analysis in which
the labels are read.

A function is total or not in the sense of `Option`: outside its domain it has
no value, where Mathlib gives a conventional one, such as `Complex.log 0 = 0`.
`asin`, `acos` and `atan` take real arguments only, `log` has no value at 0,
and the roots are defined at 0. A record is read as a function of its operand
at a degree (`Key.fn`), which only `rootn` uses, so that a label can be read at
every degree `n ≥ 1`.

Every notion below, the jumps and the cut, the derivatives and their sets, the
poles and the real-analytic points, is defined from such a partial function
alone, never from the registered data.
-/

@[expose] public section

namespace Kalyx.Spec.Registry

open Complex Filter Topology
open Kalyx.Spec.ResultStates (FaultKind)

/-! ## The functions -/

/-- The principal root `u ^ (1/d)` of the degree `d`: 0 at 0, and otherwise the
root with the argument `arg u / d`, for `arg u` in `(-π, π]`. -/
noncomputable def root (u d : ℂ) : ℂ := u ^ d⁻¹

open Classical in
/-- The value of a call of a record, with its arguments in order: none outside
the domain, and none for a wrong number of arguments. -/
noncomputable def value : Key → List ℂ → Option ℂ
  | .sin, [u] => some (sin u)
  | .cos, [u] => some (cos u)
  | .tan, [u] => if cos u = 0 then none else some (sin u / cos u)
  | .asin, [u] =>
    if u.im = 0 ∧ -1 ≤ u.re ∧ u.re ≤ 1 then some (Real.arcsin u.re : ℝ) else none
  | .acos, [u] =>
    if u.im = 0 ∧ -1 ≤ u.re ∧ u.re ≤ 1 then some (Real.arccos u.re : ℝ) else none
  | .atan, [u] => if u.im = 0 then some (Real.arctan u.re : ℝ) else none
  | .exp, [u] => some (exp u)
  | .log, [u] => if u = 0 then none else some (log u)
  | .sqrt, [u] => some (root u 2)
  | .rootn, [u, d] => if ∃ n : ℕ, 1 ≤ n ∧ d = n then some (root u d) else none
  | .abs, [u] => some (‖u‖ : ℝ)
  | _, _ => none

/-- The outcome of a call (FUN-R02): the number of arguments is checked first,
then the domain. -/
noncomputable def call (key : Key) (args : List ℂ) : Except FaultKind ℂ :=
  match arityFault key args.length with
  | some fault => .error fault
  | none =>
    match value key args with
    | some v => .ok v
    | none => .error .outsideDomain

/-- A record as a partial function of its operand, for `rootn` with the degree
`n`; the other records do not use `n`. -/
noncomputable def Key.fn : Key → ℕ → ℂ → Option ℂ
  | .rootn, n => fun u => value .rootn [u, n]
  | key, _ => fun u => value key [u]

/-- The degree of a record as a root: 2 for `sqrt`, the degree of the call for
`rootn`, and none for the other records. -/
def Key.degree : Key → ℕ → Option ℕ
  | .sqrt, _ => some 2
  | .rootn, n => some n
  | _, _ => none

/-- A property of the function of a record at every degree `n ≥ 1`. -/
def Key.Every (key : Key) (P : (ℂ → Option ℂ) → Prop) : Prop := ∀ n : ℕ, 1 ≤ n → P (key.fn n)

/-! ## Domain, limits and cuts -/

/-- The domain of a partial function. -/
def domainOf (f : ℂ → Option ℂ) : Set ℂ := {u | (f u).isSome}

/-- The values of `f` tend to `v` at `u` within `s`, along the points of `s`
where `f` is defined; the others count for nothing. So every `v` is a limit
where no such point is near `u`. The labels use it where this does not occur: at
a point `u` of `s` in the domain, where only the value at `u` can be the limit,
or from below at a jump, near which there are points of the domain below, since
the record is continuous from above there. -/
def TendsWithin (f : ℂ → Option ℂ) (s : Set ℂ) (u v : ℂ) : Prop :=
  Tendsto (fun z => (f z).getD v) (𝓝[s] u) (𝓝 v)

/-- The jumps of `f`, the sharp part of its cut: the points of its domain where
it is not continuous within its domain. A point outside the domain is never a
jump. -/
def jumps (f : ℂ → Option ℂ) : Set ℂ := {u | ∃ v, f u = some v ∧ ¬TendsWithin f Set.univ u v}

/-- The cut of `f`: the closure of its jumps. -/
def cutOf (f : ℂ → Option ℂ) : Set ℂ := closure (jumps f)

/-- The negative reals. -/
def negativeReals : Set ℂ := {u | u.im = 0 ∧ u.re < 0}

/-- The nonpositive real axis `(-∞, 0]`. -/
def nonpositiveReals : Set ℂ := {u | u.im = 0 ∧ u.re ≤ 0}

/-- The closed upper half-plane. -/
def upperSide : Set ℂ := {u | 0 ≤ u.im}

/-- The open lower half-plane. -/
def lowerSide : Set ℂ := {u | u.im < 0}

/-! ## Derivatives, poles and analytic points -/

/-- `f` is defined in a neighbourhood of `u` and has the complex derivative `d`
at `u`. -/
def HasComplexDeriv (f : ℂ → Option ℂ) (u d : ℂ) : Prop :=
  ∃ F : ℂ → ℂ, (∀ᶠ z in 𝓝 u, f z = some (F z)) ∧ HasDerivAt F d u

/-- `f` is defined in a real neighbourhood of the real `x` and has the
derivative `d` at `x` along the real line. -/
def HasRealDeriv (f : ℂ → Option ℂ) (x : ℝ) (d : ℂ) : Prop :=
  ∃ F : ℝ → ℂ, (∀ᶠ t : ℝ in 𝓝 x, f t = some (F t)) ∧ HasDerivAt F d x

/-- The points at which `f` has a complex derivative. -/
def complexSet (f : ℂ → Option ℂ) : Set ℂ := {u | ∃ d, HasComplexDeriv f u d}

/-- The reals at which `f` has a derivative along the real line. -/
def realSet (f : ℂ → Option ℂ) : Set ℝ := {x | ∃ d, HasRealDeriv f x d}

/-- A pole of `f`: `f` is holomorphic in a punctured neighbourhood of `p`, and
its absolute value tends to infinity at `p`. The first condition leaves out the
branch point of `log`. -/
def IsPole (f : ℂ → Option ℂ) (p : ℂ) : Prop :=
  (∀ᶠ z in 𝓝[≠] p, z ∈ complexSet f) ∧ Tendsto (fun z => ‖(f z).getD 0‖) (𝓝[≠] p) atTop

/-- `(z - p) f(z)` has a limit other than 0 at `p`, which makes a pole simple. -/
def HasSimpleLimit (f : ℂ → Option ℂ) (p : ℂ) : Prop :=
  ∃ c ≠ 0, Tendsto (fun z => (z - p) * (f z).getD 0) (𝓝[≠] p) (𝓝 c)

/-- `f` is real-analytic at the real `x`: it is defined at `x`, and a power
series that converges near `x` gives its values at the reals near `x` where it
is defined. At an end of the domain only the side of the domain counts. -/
def RealAnalyticAt (f : ℂ → Option ℂ) (x : ℝ) : Prop :=
  (f x).isSome ∧
    ∃ F : ℝ → ℂ, AnalyticAt ℝ F x ∧ ∀ᶠ t : ℝ in 𝓝 x, ∀ v, f t = some v → v = F t

/-- `f` is real at the reals of its domain. -/
def RealOnReals (f : ℂ → Option ℂ) : Prop := ∀ (x : ℝ) (v : ℂ), f x = some v → v.im = 0

end Kalyx.Spec.Registry

end
