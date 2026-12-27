module

public import Kalyx.Spec.Terms.Algebraic

/-!
# Terms: the parts of the canonical form

This module holds what the canonical-form predicate (`Term.Canonical`, in
`CanonicalForm.lean`) is built from: the nodes of a term, the terms that can be
a factor or a core, the shape of a call, and the validity of the constants. It
also holds the exponents that a limit admits (`Term.exponentsWithin`), which the
predicate does not read; the statement about rebuilding does.

The predicate (TRM-R02) says which trees are the terms that the
constructors return: every node has the canonical shape of the terms contract
("Canonical shape"), with what the constants, calls and conditions add
(architecture, "Constants", "Call nodes", "Rules of the call constructor",
"Conditions", "Algebraic numbers as terms"):

* no power has the base `i`, and a constant gives at most one factor of a
  product, since its key does not hold the sign of its exponent;
* a power of a root of a literal degree `n` has an exponent below `n`;
* a call is of the classes of its positions, `piecewise` does not hold a
  truth value as its condition, and the rules of calls keep it;
* an algebraic constant holds an identity that no closed form covers, and a
  valid one;
* a condition stands only where a condition is taken, and has the number and
  the classes of operands of its shape.

The predicate reads what the constructors read: the order of terms `o`, by
which factors and monomials are sorted, and the rules of calls `R` under the
limit `maxExponent`, which decide the calls that are kept. It has two parts:
the shape (`Term.shapeOk`), decided node by node (`Term.nodeOk`), and the
validity of the identities of algebraic constants (`Term.ConstantsValid`), a
proposition, since irreducibility and the positions of roots are not decided
here.

Rebuilding a canonical term through the constructors from its parts, as the
accessors give them, gives the term (terms contract, "Idempotence";
`Term.rebuild`), when the exponent limit is positive (`0 < maxExponent`) and
admits its exponents (`Term.exponentsWithin`). A zero limit is excluded
because rebuilding a product or a monomial checks the implicit exponent 1 of
factors that are not powers.
-/

@[expose] public section

namespace Kalyx.Spec.Terms

/-! ## Nodes -/

mutual

/-- The nodes of a term: the term itself, then the nodes of its children in
order, a shared subterm once for each occurrence. -/
def Term.nodes : Term → List Term
  | .number q => [.number q]
  | .constant c => [.constant c]
  | .symbol s => [.symbol s]
  | .call h args => .call h args :: Term.nodesList args
  | .power b k => .power b k :: Term.nodes b
  | .product c fs => .product c fs :: Term.nodesList fs
  | .sum c ms => .sum c ms :: Term.nodesPairs ms
  | .condition s ops => .condition s ops :: Term.nodesList ops
  termination_by structural t => t

/-- The nodes of the terms of a list, in order. -/
def Term.nodesList : List Term → List Term
  | [] => []
  | t :: ts => Term.nodes t ++ Term.nodesList ts
  termination_by structural ts => ts

/-- The nodes of the cores of a list of monomials, in order. -/
def Term.nodesPairs : List (ℚ × Term) → List Term
  | [] => []
  | (_, t) :: ms => Term.nodes t ++ Term.nodesPairs ms
  termination_by structural ms => ms

end

/-! ## Powers and products -/

/-- Whether a term can be a factor of a product or the base of a power: a
value that is neither a number nor a product, and a sum only when it is
primitive, its content 1. -/
def Term.factorOk : Term → Bool
  | .number _ | .product .. | .condition .. => false
  | .sum c ms => sumContent c ms == 1
  | _ => true

/-! ## Sums -/

/-- Whether a term can be the core of a monomial: a value that is neither a
number nor a sum, and a product only with the coefficient 1. -/
def Term.coreOk : Term → Bool
  | .number _ | .sum .. | .condition .. => false
  | .product a _ => a == 1
  | _ => true

/-! ## Calls and the canonical form -/

/-- The shape of a call node `h(args)` under the rules `R` and the limit
`maxExponent`: each argument is of the class of its position, `piecewise`
does not hold a truth value as its condition, and the rules keep the call. -/
def canonicalCall (maxExponent : ℕ) (R : RegistryRules) (h : Head) (args : List Term) : Bool :=
  h.argsOk args && (h != .piecewise || (piecewiseBranch args).isNone) &&
    R.apply maxExponent h args == .keep

/-- Every constant of the term is valid (`Constant.Valid`): the identity of
each algebraic constant names a root of a monic irreducible polynomial of
degree at least 2. -/
def Term.ConstantsValid (t : Term) : Prop := ∀ c, Term.constant c ∈ t.nodes → c.Valid

/-! ## Rebuilding -/

/-- `maxExponent` admits the exponents of a term: no power of the term has an
exponent whose magnitude is above the effective bound (`exponentBound`). -/
def Term.exponentsWithin (maxExponent : ℕ) (t : Term) : Bool :=
  t.nodes.all fun u => match u with
    | .power _ k => decide (k.natAbs ≤ exponentBound maxExponent)
    | _ => true

end Kalyx.Spec.Terms

end
