module

public import Kalyx.Spec.Terms.Canonical

/-!
# Terms: open poles and their witnesses

The open poles `P(t)` of a term, and the witnesses that keep them where a
simplification would lose them (terms contract, "Negative exponents and
witnesses"; TRM-R05, TRM-R06). `N(t)`, the bases of the negative powers of a
term, is `Term.negBases` of `Witness.lean`:

* `scopedCall h args` says which calls stand for themselves in a witness.
  `piecewise` evaluates one branch, `substitute` evaluates its target at other
  values of the bound names, and a `derivative` depends on its first operand
  near the point and not only at it. The base of a negative power inside such
  an operand can be 0 where the call is defined, and the other way round, so
  the base cannot stand for the call.
* `Term.poles t` lists `P(t)`. Each open pole is written as its keeper, the
  factor that keeps it: `b⁻¹` for a negative power of the base `b`, and a
  scoped call as a whole. `P(t)` is empty exactly when `N(t)` is, and a term
  that holds the open poles of `t` holds all of `N(t)`.
* `maxPoles o ws` keeps the maximal elements of a list of keepers, those that
  are an open pole of no other element: the keepers that a witness names.
* The witnesses: the one `w⁰` (`Term.oneOf`), the zero witness `0 · ∏ w`
  (`zeroWitness`), the core of the witness monomial of a sum (`witnessCore`),
  and the power 0 of a term (`powerZero`), which is 1 or the ones of its
  maximal open poles.

A `piecewise` without a negative power, a `substitute` whose target has none
and a `derivative` without a scoped call leave no witness of their own domain
where they are cancelled.
-/

@[expose] public section

namespace Kalyx.Spec.Terms.OpenPoles

/-! ## Scoped calls -/

/-- Whether the call `h(args)` is a `piecewise` that holds a negative power,
in its condition or in a branch, or a `substitute` whose target, its first
argument, holds one. A negative power of a constant does not count, and one in
a value bound by `substitute`, which is evaluated at the point itself, does
not make the call scoped. -/
def scopesNegative (h : Head) (args : List Term) : Bool :=
  (h == Head.piecewise && !(Term.negBasesList args).isEmpty) ||
    (h == Head.substitute && !(Term.negBasesList (args.take 1)).isEmpty)

mutual

/-- Whether a term holds a scoped call at any depth. A `derivative` is not
looked for: it is scoped only when its first operand holds a scoped call, so a
term that holds a scoped `derivative` holds a scoped `piecewise` or
`substitute` as well. -/
def Term.holdsScoped : Term → Bool
  | .number _ | .constant _ | .symbol _ => false
  | .call h args => scopesNegative h args || Term.holdsScopedList args
  | .power b _ => Term.holdsScoped b
  | .product _ fs => Term.holdsScopedList fs
  | .sum _ ms => Term.holdsScopedPairs ms
  | .condition _ ops => Term.holdsScopedList ops
  termination_by structural t => t

/-- Whether a term of a list holds a scoped call. -/
def Term.holdsScopedList : List Term → Bool
  | [] => false
  | t :: ts => Term.holdsScoped t || Term.holdsScopedList ts
  termination_by structural ts => ts

/-- Whether the core of a monomial of a list holds a scoped call. -/
def Term.holdsScopedPairs : List (ℚ × Term) → Bool
  | [] => false
  | (_, t) :: ms => Term.holdsScoped t || Term.holdsScopedPairs ms
  termination_by structural ms => ms

end

/-- Whether the call `h(args)` is a scoped call: a `piecewise` that holds a
negative power, a `substitute` whose target holds one, or a `derivative` whose
first operand holds a scoped call at any depth, where the open poles of the
operand do not say where the derivative is undefined. -/
def scopedCall (h : Head) (args : List Term) : Bool :=
  scopesNegative h args || (h == Head.derivative && Term.holdsScopedList (args.take 1))

/-! ## Open poles -/

mutual

/-- The open poles `P(t)` of a term as a list of keepers, in the order of a
walk of the tree: `b⁻¹` for every power of `b` with a negative exponent whose
base is not a constant, nested ones included, and every scoped call as a
whole, which the walk does not enter; a keeper may occur more than once. -/
def Term.poles : Term → List Term
  | .number _ | .constant _ | .symbol _ => []
  | .call h args => if scopedCall h args then [.call h args] else Term.polesList args
  | .power b k => (if k < 0 ∧ !b.isConstant then [b.reciprocal] else []) ++ Term.poles b
  | .product _ fs => Term.polesList fs
  | .sum _ ms => Term.polesPairs ms
  | .condition _ ops => Term.polesList ops
  termination_by structural t => t

/-- The open poles of a list of terms, those of each term in order. -/
def Term.polesList : List Term → List Term
  | [] => []
  | t :: ts => Term.poles t ++ Term.polesList ts
  termination_by structural ts => ts

/-- The open poles of the cores of a list of monomials. -/
def Term.polesPairs : List (ℚ × Term) → List Term
  | [] => []
  | (_, t) :: ms => Term.poles t ++ Term.polesPairs ms
  termination_by structural ms => ms

end

/-- Whether a term is a keeper: a reciprocal `b⁻¹` over a base that is not a
constant, or a scoped call. -/
def Term.isKeeper : Term → Bool
  | .power b (-1) => !b.isConstant
  | .call h args => scopedCall h args
  | _ => false

/-- The maximal elements of a list of keepers: those that are an open pole of
no other element of the list, sorted in the order of terms and each once. A
keeper is an open pole of itself, so an element is compared with the others
only. Every element outside them is an open pole of a maximal one. -/
def maxPoles (o : Orders) (ws : List Term) : List Term :=
  sortedTerms o (ws.filter fun w => !ws.any fun c => decide (c ≠ w) && (Term.poles c).contains w)

/-! ## Witnesses -/

/-- Factors sorted by their keys (`Key.cmp`), the order of the factors of a
product. -/
def sortFactors (o : Orders) (fs : List Term) : List Term :=
  sortBy (fun f g => Key.cmp o f.key g.key) fs

/-- The one `w⁰` of a keeper `w`: `(b⁻¹)⁰`, or `p⁰` for a scoped call `p`. Its
value is 1 wherever `w` is defined, and it keeps `w` as an open pole. -/
def Term.oneOf (w : Term) : Term := .power w 0

/-- The keeper `w` of a one `w⁰`, a power with the exponent 0; none for any
other term. -/
def Term.oneKeeper? : Term → Option Term
  | .power w 0 => some w
  | _ => none

/-- The zero witness of the keepers `ws`, given as the maximal elements:
`0 · ∏ w`, a product with the coefficient 0 whose factors are the keepers in
the order of their keys, and the number 0 when there are no keepers. The key of
`b⁻¹` is `b` and that of a scoped call `p` is `p`, so the order is not that of
`maxPoles`, in which a call comes before every power. -/
def zeroWitness (o : Orders) (ws : List Term) : Term :=
  if ws.isEmpty then .number 0 else .product 0 (sortFactors o ws)

/-- The core of the witness monomial of a sum over the keepers `ws`, given as
the maximal elements: the keeper itself for one, and otherwise the product
with the coefficient 1 of the keepers in the order of their keys, the factors
of the zero witness. -/
def witnessCore (o : Orders) : List Term → Term
  | [w] => w
  | ws => .product 1 (sortFactors o ws)

/-- The power 0 of a term `t` that is not a number (rule 4 of powers): the
number 1 when `t` has no open pole, and otherwise the ones `w⁰` of its maximal
open poles: the one itself for a single element, and the product of the ones
with the coefficient 1 otherwise. The key of `w⁰` is `w` with a nonnegative
exponent, so the ones stand in the order of `maxPoles`. A constant has no open
pole, so `c⁰ = 1` for a constant `c`. -/
def powerZero (o : Orders) (t : Term) : Term :=
  match maxPoles o (Term.poles t) with
  | [] => .number 1
  | [w] => Term.oneOf w
  | ws => .product 1 (ws.map Term.oneOf)

end Kalyx.Spec.Terms.OpenPoles

end
