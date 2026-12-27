module

public import Kalyx.Statements.Terms.Constructors
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# The meaning of the special forms at given assignments

`Term.denote` is not computable, so these tests are proofs. They fix one lawful
interpretation (`sample`) and give the value of a term, or show that it has
none, at one assignment. A `substitute` has the value of its target at the
assignment that holds the bound values, so a `piecewise` in the target counts
there and not at the assignment of the call, and the hypothesis of
`ConstructorsKeepMeanings` (`PlainDefinedList`) reads it there.
-/

namespace Kalyx.SpecTests.Terms.Meaning

open Kalyx.Spec.Terms hiding mkSubtract Term.denote Term.holds Term.denoteList Term.meanings
  Term.denotePairs
open Kalyx.Spec.Terms.OpenPoles
open Kalyx.Statements.Terms.OpenPoles

/-! ## A lawful interpretation -/

/-- Principal roots, the order of the reals, equality and `defined`; every
other call is 0, and every other condition is undefined. -/
noncomputable def sample : Interp where
  call
    | ⟨"sqrt", .registered⟩, [u] => u ^ (2 : ℂ)⁻¹
    | ⟨"rootn", .registered⟩, [u, n] => u ^ n⁻¹
    | _, _ => 0
  cond
    | .truth b, [] => some b
    | .defined, [.value v] => some v.isSome
    | .comparison .eq, [.value (some v), .value (some w)] => some (decide (v = w))
    | .comparison .gt, [.value (some v), .value (some w)] =>
      if v.im = 0 ∧ w.im = 0 then some (decide (w.re < v.re)) else none
    | _, _ => none
  algebraic _ := 1

example : sample.Lawful := by
  refine ⟨fun _ => rfl, ⟨fun _ => rfl, fun u n k hn _ => ?_⟩, fun c _ => ?_⟩
  · have h : (u ^ (n : ℂ)⁻¹) ^ n = u := Complex.cpow_nat_inv_pow u (by omega)
    change (u ^ (n : ℂ)⁻¹) ^ k = u ^ (k / n) * (u ^ (n : ℂ)⁻¹) ^ (k % n)
    conv_lhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, h]
  · rcases c with (_ | _) | _ | _ <;> simp [Constant.denote, sample, Real.pi_ne_zero]

/-! ## Terms -/

/-- `piecewise(s > 0, 1, 2)`. -/
def step : Term :=
  .call Head.piecewise [.condition (.comparison .gt) [.symbol "s", .number 0], .number 1, .number 2]

/-- `substitute(piecewise(s > 0, 1, 2), s = i)`. -/
def moved : Term := .call Head.substitute [step, .symbol "s", .constant (.named .i)]

/-- `substitute(t⁻¹, t = x)`. -/
def inverse : Term := .call Head.substitute [.power (.symbol "t") (-1), .symbol "t", .symbol "x"]

/-- `piecewise(x r 0, 1, x⁻¹)` for the relation `r`. -/
def guarded (r : Relation) : Term :=
  .call Head.piecewise [.condition (.comparison r) [.symbol "x", .number 0], .number 1,
    .power (.symbol "x") (-1)]

attribute [local simp] step moved inverse guarded sample Head.piecewise Head.substitute
  Head.derivative Term.denote Term.denoteList Term.holds Term.meanings Term.isCondition
  Term.isConstant Constant.denote zpowMeaning updated bindNames substituteBoundNames?
  substituteBoundNamesAux PlainDefinedList PlainDefinedAt scopedCall scopesNegative
  Term.negBasesList Term.negBases

/-! ## A `piecewise` in the target of a `substitute`

At `s = 1`, the difference `moved - moved` is a number, although `moved` has no
value: `i > 0` has no truth. The `piecewise` has a value at that assignment, so
a hypothesis that read it there would hold; `PlainDefinedList`, which reads it
at `s = i`, does not. -/

example : mkSubtract Orders.sample defaultMaxExponent moved moved = .value (.number 0) := by
  decide +kernel

example : Term.denote sample (fun _ => 1) moved = none := by simp

example : Term.denote sample (fun _ => 1) step = some 1 := by simp

example : ¬PlainDefinedList sample (fun _ => 1) [moved, moved] := by simp

/-! ## The values that `substitute` binds -/

-- `substitute(t⁻¹, t = x)` reads the outer `x`, and not the outer `t`.
example : Term.denote sample (fun s => if s = "x" then 3 else 0) inverse = some 3⁻¹ := by simp

example : Term.denote sample (fun s => if s = "x" then 0 else 1) inverse = none := by simp

-- The names are bound together: `substitute(y, x = 1, y = x)` is the outer `x`, and not the 1
-- that a substitution of `y` after that of `x` would give.
example : Term.denote sample (fun s => if s = "x" then 3 else 0)
    (.call Head.substitute [.symbol "y", .symbol "x", .number 1, .symbol "y", .symbol "x"]) =
      some 3 := by simp

-- Bindings that are not well formed bind nothing: a name twice, and a number for a name.
example : Term.denote sample (fun _ => 3)
    (.call Head.substitute [.symbol "x", .symbol "x", .number 1, .symbol "x", .number 2]) =
      some 3 := by simp

example : Term.denote sample (fun _ => 3)
    (.call Head.substitute [.symbol "x", .number 1, .number 2]) = some 3 := by simp

-- A bound value without a value: `substitute(1, t = x⁻¹)` at `x = 0`, where the target is 1.
example : Term.denote sample (fun _ => 0)
    (.call Head.substitute [.number 1, .symbol "t", .power (.symbol "x") (-1)]) = none := by simp

-- Nested: `substitute(substitute(t⁻¹, t = x), x = 2)` reads the inner `x` where it is 2.
example : Term.denote sample (fun _ => 0)
    (.call Head.substitute [inverse, .symbol "x", .number 2]) = some 2⁻¹ := by simp

/-! ## Scoped calls as witnesses -/

-- At `x = 0`, `0 * piecewise(x == 0, 1, x⁻¹)` is 0 with the call as the witness; the reciprocal
-- of the base inside the call would have no value there.
example : Term.denote sample (fun _ => 0) (.product 0 [guarded .eq]) = some 0 := by simp

example : Term.denote sample (fun _ => 0) (.product 0 [.power (.symbol "x") (-1)]) = none := by simp

-- At `x = 0`, `piecewise(x > 0, 1, x⁻¹)` has no value, and neither has its witness; the
-- hypothesis holds, since it does not enter a scoped call.
example : Term.denote sample (fun _ => 0) (guarded .gt) = none := by simp

example : Term.denote sample (fun _ => 0) (.product 0 [guarded .gt]) = none := by simp

example : PlainDefinedList sample (fun _ => 0) [guarded .gt] := by simp

end Kalyx.SpecTests.Terms.Meaning
