module

public meta import Kalyx.Spec.Terms.CanonicalForm
public meta import Kalyx.Spec.Terms.Condition
public meta import Kalyx.Spec.Terms.Eval

/-!
# Witnesses of cancelled calls

Inputs in which a term that holds a negative power is multiplied by 0, raised
to the power 0 or cancelled in a sum, tested on the specification of
`Kalyx.Spec.Terms` with `#guard`. Each input is built through the constructors,
an operator at a time, as a parse builds it, and compared with its canonical
term written out (`builds`).

The numbered examples are the inputs of requests whose answers depend on the
witness that is kept: the condition and the values of a function value, `eval`,
and the solutions of an inequality. The canonical form that these requests read
is tested here, and of the requests themselves only `eval` (`Term.eval`), the
one that the specification states. Two such inputs have no test, and the
numbers skip them (5 and 14), since their canonical form does not decide their
answer: `piecewise(x > 0, 1/(x - 2), 3) * piecewise(x > 0, 0/(x - 1), 0)`, a
product whose coefficient is not 0, and `derivative(d, q, 0)`, in which nothing
is cancelled, where `d` holds the value of `derivative(x/u, x, 1)` and `u` that
of `1 + x`. The calls are built under the rules that keep every call
(`RegistryRules.empty`), the order is `Orders.sample`, and the limit
`defaultMaxExponent`.
-/

namespace Kalyx.SpecTests.Terms.OpenPoles

open Kalyx.Spec.Terms hiding mkSum mkProduct mkPower mkSubtract mkDivide Term.shapeOk Term.rebuild
open Kalyx.Spec.Terms.OpenPoles

/-! ## Inputs -/

/-- The limit of the exponents. -/
meta def me : ℕ := defaultMaxExponent

meta instance (n : ℕ) : OfNat (Result Term) n := ⟨.value (.number n)⟩
meta instance : Add (Result Term) := ⟨fun a b => do mkSum Orders.sample [← a, ← b]⟩
meta instance : Sub (Result Term) := ⟨fun a b => do mkSubtract Orders.sample me (← a) (← b)⟩
meta instance : Mul (Result Term) := ⟨fun a b => do mkProduct Orders.sample me [← a, ← b]⟩
meta instance : Div (Result Term) := ⟨fun a b => do mkDivide Orders.sample me (← a) (← b)⟩
meta instance : HPow (Result Term) ℤ (Result Term) :=
  ⟨fun a k => do mkPower Orders.sample me (← a) k⟩
meta instance : HPow (Result Term) ℕ (Result Term) := ⟨fun a k => a ^ (k : ℤ)⟩

/-- A call with the head `h`. -/
meta def form (h : Head) (args : List (Result Term)) : Result Term := do
  mkCall me RegistryRules.empty h (← args.mapM id)

/-- The condition of the shape `s`. -/
meta def cond (s : CondShape) (ops : List (Result Term)) : Result Term := do
  mkCondition s (← ops.mapM id)

/-- The condition `a > b`. -/
meta def gt (a b : Result Term) : Result Term := cond (.comparison .gt) [a, b]

/-- The condition `a == b`. -/
meta def eq (a b : Result Term) : Result Term := cond (.comparison .eq) [a, b]

/-- The condition `defined(a)`. -/
meta def dfn (a : Result Term) : Result Term := cond .defined [a]

/-- `piecewise(c, a, b)`. -/
meta def pw (c a b : Result Term) : Result Term := form Head.piecewise [c, a, b]

/-- `substitute(u, s = v)`. -/
meta def sub (u s v : Result Term) : Result Term := form Head.substitute [u, s, v]

/-- `derivative(u, s, n)`. -/
meta def der (u s n : Result Term) : Result Term := form Head.derivative [u, s, n]

/-- The symbol `x`. -/
meta def x : Result Term := mkSymbol "x"

/-- The symbol `t`. -/
meta def t : Result Term := mkSymbol "t"

/-- The symbol `a`. -/
meta def a : Result Term := mkSymbol "a"

/-- `piecewise(x == 0, 1, 1/x)`. -/
meta def P : Result Term := pw (eq x 0) 1 (1 / x)

/-- `piecewise(x > 2, 1/x, 1)`. -/
meta def Q : Result Term := pw (gt x 2) (1 / x) 1

/-- `substitute(1/t, t = x)`. -/
meta def S : Result Term := sub (1 / t) t x

/-- `derivative(piecewise(x == 0, 1, 1/x), x, 1)`. -/
meta def D : Result Term := der P x 1

/-! ## Answers -/

/-- The input builds exactly the term `answer`, which has the canonical shape
and rebuilds into itself. -/
meta def builds (input : Result Term) (answer : Term) : Bool :=
  input == .value answer && Term.shapeOk Orders.sample me RegistryRules.empty answer &&
    Term.rebuild Orders.sample me RegistryRules.empty answer == .value answer

/-- The symbol `x`. -/
meta def tx : Term := .symbol "x"

/-- The symbol `t`. -/
meta def tt : Term := .symbol "t"

/-- `x⁻¹`. -/
meta def rx : Term := .power tx (-1)

/-- `(x - 1)⁻¹`. -/
meta def rx1 : Term := .power (.sum (-1) [(1, tx)]) (-1)

/-- `piecewise(x > q, a, b)`. -/
meta def pwAbove (q : ℚ) (a b : Term) : Term :=
  .call Head.piecewise [.condition (.comparison .gt) [tx, .number q], a, b]

/-- `piecewise(defined(u), a, b)`. -/
meta def pwDefined (u : Term) (a b : ℚ) : Term :=
  .call Head.piecewise [.condition .defined [u], .number a, .number b]

/-- `substitute(s⁻¹, s = v)`. -/
meta def subInverse (s v : Term) : Term := .call Head.substitute [.power s (-1), s, v]

/-- `piecewise(x == 0, 1, x⁻¹)`, the canonical term of `P`. -/
meta def tP : Term :=
  .call Head.piecewise [.condition (.comparison .eq) [tx, .number 0], .number 1, rx]

/-- The canonical term of `D`. -/
meta def tD : Term := .call Head.derivative [tP, tx, .number 1]

/-- The canonical term of `x + 0/(x - 1) + piecewise(x > 0, 1, 1/(x - 1))`. -/
meta def tE : Term := .sum 0 [(1, tx), (1, pwAbove 0 (.number 1) rx1), (0, rx1)]

/-! ## The numbered examples -/

-- Examples 1 to 3, multiplied by 0: the summand leaves its pole beside a `piecewise` that
-- has the same pole in a branch.
#guard builds (x + 0 / (x - 1) + pw (gt x 0) 1 (1 / (x - 1))) tE
-- Example 4, multiplied by 0: the same beside a `piecewise` that has the pole in its condition.
#guard builds (0 / (x - 1) + pw (dfn (1 / (x - 1))) 1 2) (.sum 0 [(1, pwDefined rx1 1 2), (0, rx1)])
-- Example 6, the power 0: the one stays beside a `piecewise` that has its pole in a branch.
#guard builds ((1 / (x - 1)) ^ 0 * pw (gt x 2) (1 / (x - 1)) 1)
  (.product 1 [pwAbove 2 rx1 (.number 1), .power rx1 0])
-- Example 7, multiplied by 0 inside `defined`: the summands of the examples 1 to 3.
#guard builds (pw (dfn (x + 0 / (x - 1) + pw (gt x 0) 1 (1 / (x - 1)))) 3 4) (pwDefined tE 3 4)
-- Example 8, multiplied by 0: a `substitute` stays whole, and its bound symbol does not get out.
#guard builds (0 * S) (.product 0 [subInverse tt tx])
-- Example 9, multiplied by 0: `eval` answers when the bound value holds no symbol.
#guard builds (0 * sub (1 / t) t 3 + 1) (.sum 1 [(0, subInverse tt (.number 3))])
#guard (0 * sub (1 / t) t 3 + 1).bind (Term.eval .asIs) ==
  .value (.value (.sum 1 [(0, subInverse tt (.number 3))]))
-- Example 10, multiplied by 0: the witness monomial has the call as its core, and `eval` fails
-- for the free `x` of the bound value.
#guard builds (0 * S + 1) (.sum 1 [(0, subInverse tt tx)])
#guard (0 * S + 1).bind (Term.eval .asIs) == .fault .unknownSymbol
-- Example 11, multiplied by 0: with the value 0 bound, the call has no value and is kept.
#guard builds (0 * sub (1 / t) t 0 + 1) (.sum 1 [(0, subInverse tt (.number 0))])
-- Example 12, multiplied by 0 and without a call: the reciprocal is kept, and for `x = 0` the
-- term is not built.
#guard builds (0 * x ^ (-1 : ℤ) + 1) (.sum 1 [(0, rx)])
#guard (0 * 0 ^ (-1 : ℤ) + 1 : Result Term) == .fault .divisionByZero
-- Example 13, multiplied by 0: the symbol beside the call stays the only free one.
#guard builds (0 * S + x) (.sum 0 [(1, tx), (0, subInverse tt tx)])
-- Examples 15, 16 and 18, a difference of equal calls inside `defined`.
#guard builds (pw (dfn (S - S)) 3 4) (pwDefined (.product 0 [subInverse tt tx]) 3 4)
-- Example 17, multiplied by 0 inside `defined`.
#guard builds (pw (dfn (0 * S)) 3 4) (pwDefined (.product 0 [subInverse tt tx]) 3 4)
-- Example 19, multiplied by 0 inside `defined`, with a number bound. The request adds
-- `derivative(a, v, 0)`, where the outer `a` holds `x - 5`, written here as this value.
#guard builds (pw (dfn (0 * sub (1 / a) a 3)) 10 20 + (x - 5)) (.sum (-5) [(1, tx),
  (1, pwDefined (.product 0 [subInverse (.symbol "a") (.number 3)]) 10 20)])
-- Examples 20 to 22, multiplied by 0: a symbol bound in the call and free beside it.
#guard builds (0 * sub (1 / t) t 2 + t) (.sum 0 [(1, tt), (0, subInverse tt (.number 2))])
#guard builds (t + 0 * sub (1 / (t - 5)) t 2) (.sum 0 [(1, tt),
  (0, .call Head.substitute [.power (.sum (-5) [(1, tt)]) (-1), tt, .number 2])])
#guard builds (0 * sub (1 / t) t 0 + t) (.sum 0 [(1, tt), (0, subInverse tt (.number 0))])
-- Example 23, multiplied by 0: a `derivative` that holds no scoped call is entered, and its
-- pole is kept by the reciprocal.
#guard builds (0 * der (1 / x) x 1) (.product 0 [rx])
-- Examples 24 and 25, multiplied by 0 inside `defined`: a `piecewise` stays whole, with the
-- branch that its condition does not select.
#guard builds (pw (dfn (0 * P)) 3 4) (pwDefined (.product 0 [tP]) 3 4)
-- Examples 26 and 27, multiplied by 0, inside `defined` and alone: a `derivative` that holds a
-- scoped call stays whole.
#guard builds (pw (dfn (0 * D)) 3 4) (pwDefined (.product 0 [tD]) 3 4)
#guard builds (0 * D) (.product 0 [tD])

/-! ## Scoped calls and open poles -/

/-- The open poles of the canonical term of an input. -/
meta def polesOf (input : Result Term) : Result (List Term) := input.map Term.poles

/-- The input is its own only open pole, as a scoped call is. -/
meta def whole (input : Result Term) : Bool := polesOf input == input.map ([·])

-- Scoped: a `piecewise` with a negative power in a branch, in its condition, or in the
-- condition under a connective; a `substitute` with one in its target; and a `derivative` that
-- holds a scoped call, also in the bound value of a `substitute` that is not scoped itself.
#guard [P, pw (gt (1 / x) 0) 1 2, pw (cond .or [gt x 0, dfn (1 / x)]) 1 2,
  sub (1 / t) t 2, D, der S x 1, der (sub t t P) x 1].all whole
-- Not scoped: a negative power of a constant only; and one in a bound value, or in a
-- `derivative` without a scoped call, which is an open pole itself.
#guard polesOf (pw (gt x 0) 1 (1 / .value (.constant (.named .pi)))) == .value []
#guard polesOf (sub t t (1 / x)) == .value [rx]
#guard polesOf (der (1 / x) x 1) == .value [rx]
-- Not scoped either: a `derivative` with a scoped call outside its first argument, which is
-- the open pole.
#guard builds (0 * der x x P) (.product 0 [tP])

/-! ## A case of each property of the constructors

The cases of `ConstructorsKeepMeanings` are in `SpecTests/Terms/Meaning.lean`. -/

-- Merging: a one, and what is left of a cancelled summand, stay beside a call that has their
-- pole only inside.
#guard builds ((1 / x) ^ 0 * Q) (.product 1 [pwAbove 2 rx (.number 1), .power rx 0])
#guard builds (1 / x - 1 / x + Q) (.sum 0 [(1, pwAbove 2 rx (.number 1)), (0, rx)])
-- Open poles: a difference of equal terms, and the power 0.
#guard builds (P - P) (.product 0 [tP])
#guard builds (P ^ 0) (.power tP 0)
#guard builds (D - D) (.product 0 [tD])
#guard builds (D ^ 0) (.power tD 0)
-- Canonical forms: a call that is kept whole is a factor of a zero witness and the core of a
-- witness monomial.
#guard builds (0 * P) (.product 0 [tP])
#guard builds (5 + P - P) (.sum 5 [(0, tP)])

/-- `(1 + piecewise(x == 0, 1, x⁻¹))⁻¹`, which has the call as an open pole. -/
meta def r : Term := .power (.sum 1 [(1, tP)]) (-1)

-- Not canonical, although every part is:
#guard [
  -- a keeper beside one that has it as an open pole, in a zero witness, in the core of a witness
  -- monomial and in two ones;
  Term.product 0 [tP, .power tP (-1)], .sum 1 [(0, .product 1 [tP, r])],
  .product 1 [.power tP 0, .power r 0],
  -- a one, and a witness monomial, beside a part that has their keeper as an open pole;
  .product 1 [.power tP 0, .power tP (-1)], .sum 1 [(0, tP), (1, .power tP (-1))],
  -- factors, and ones, out of the order of their keys;
  .product 0 [tP, rx], .product 1 [.power rx 0, .power tP 0],
  -- a term that is no keeper in a zero witness, in a witness monomial and under the exponent 0.
  .product 0 [tx], .sum 1 [(0, tx)], .power tx 0, .power (pwAbove 0 (.number 1) (.number 2)) 0,
  .power (.call ⟨"sqrt", .registered⟩ [tP]) 0].all fun u =>
    !Term.shapeOk Orders.sample me RegistryRules.empty u &&
      u.nodes.tail.all (Term.shapeOk Orders.sample me RegistryRules.empty)

/-! ## Corner cases -/

-- Two orders: the factors of the zero witness and of the core of a witness monomial stand by
-- their keys, `x` before the call; the ones stand by their keepers, the call before `x⁻¹`.
#guard builds (0 * P * (1 / x)) (.product 0 [rx, tP])
#guard builds (P * (1 / x) - P * (1 / x) + 1) (.sum 1 [(0, .product 1 [rx, tP])])
#guard builds ((P * (1 / x)) ^ 0) (.product 1 [.power tP 0, .power rx 0])
-- Every power of a one is the one itself, and a one is dropped beside a power of its keeper.
#guard [-2, -1, 0, 1, 3].all fun k : ℤ =>
  builds ((P ^ 0) ^ k) (.power tP 0) && builds (((1 / x) ^ 0) ^ k) (.power rx 0)
#guard [2, -1].all fun k : ℤ => builds (P ^ k * P ^ 0) (.power tP k)
#guard builds (P * P ^ 0) tP
-- A call inside the base of a negative power is not maximal.
#guard builds (0 * P ^ (-1 : ℤ)) (.product 0 [.power tP (-1)])
-- A pole of a free symbol is not kept by a call that binds the symbol.
#guard builds (1 / t - 1 / t + S) (.sum 0 [(1, subInverse tt tx), (0, .power tt (-1))])
-- A pole in a bound value is kept by the reciprocal.
#guard builds (0 * sub t t (1 / x)) (.product 0 [rx])
-- A call without a negative power leaves no witness.
#guard builds (0 * pw (gt x 0) 1 2) (.number 0)
#guard builds (0 * der (pw (eq x 0) 1 2) x 1) (.number 0)

end Kalyx.SpecTests.Terms.OpenPoles
