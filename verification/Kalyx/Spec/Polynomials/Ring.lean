module

public import Kalyx.Spec.Polynomials.Arithmetic

/-!
# Polynomials: the polynomial ring as a coefficient ring

`PolynomialRing<K>` implements the trait `CoefficientRing` of the coefficient
fields (polynomials contract, POL-R15), so that a polynomial ring is the
coefficient ring of another one, as `ℚ[x]` is that of `ℚ[x][y]`. This module
gives that implementation as the methods of the trait of the specification of
the coefficient fields (`Kalyx.Spec.Fields.CoefficientRing`), on the parents
`PolynomialRing P` and the elements `Poly E`, for every coefficient ring `R`
whose zero test always decides (`PolynomialRing.ring`):

* `sameParent` compares the coefficient rings with the `sameParent` of `R` and
  the names of the variables (FLD-R05, FLD-R20);
* `zero`, `one` and `fromInteger` are the zero polynomial and the polynomials
  of degree 0 that the operations build, and `negate`, `add`, `subtract` and
  `multiply` the operations without the checks (`Poly.negate`, `Poly.sum`,
  `Poly.difference` and `Poly.product`), the one arithmetic of the
  polynomials;
* `zeroTest` decides: a polynomial is zero exactly when it has no term;
* `measure` is the storage cost of the polynomials, `PolynomialRing.storage`.

As for every structure of the coefficient fields, a method returns the outcome
of its domain layer, and the request context is not part of it: the checks of
the limits are those of the operations of the ring (`PolynomialRing.check`),
and `PolynomialRing.Admits` states which outcomes they allow under given
limits. A polynomial ring is not a field and has no result-state subtrait:
it implements neither exact division nor the inverse of a unit.
-/

@[expose] public section

namespace Kalyx.Spec.Polynomials

open Kalyx.Spec.Fields (CoefficientRing Outcome ZeroTest)

variable {P E : Type}

/-! ## The methods -/

/-- The result of an operation of the polynomials as an outcome of the
coefficient fields, the form of the methods of the trait: the value, a fault
of the coefficient fields, or the same limit. Every other fault is the
`OutsideDomain` of an element that cannot belong to the ring: of the
operations that the methods take, only the writer reports such a fault,
`Internal` on a list of terms that is not canonical, and the operations never
reach it on canonical operands. -/
def PolyResult.toOutcome {α : Type} : PolyResult α → Outcome α
  | .value v => .value v
  | .fault (.field e) => .fault e
  | .fault _ => .fault .outsideDomain
  | .resourceLimit l => .resourceLimit l

/-- The polynomial of degree 0 with the coefficient `c` of the parent `p`, as
`one` and `fromInteger` build it: the polynomial `c x⁰` of `Poly.monomial`,
the zero polynomial when the zero test finds `c` zero. These methods cannot
fail, so a zero test that does not answer, which that of an exact ring always
does on a canonical element, gives the list of the one term `c x⁰`. -/
def Poly.constantOf (R : CoefficientRing P E Empty) (p : P) (c : E) : Poly E :=
  match Poly.monomial R p 0 c with
  | .value a => a
  | _ => ⟨[(0, c)]⟩

/-- The methods of the trait `CoefficientRing` that `PolynomialRing<K>`
implements, over the coefficient ring `R`, on the rings `r` and their
polynomials:

* `sameParent r s` holds exactly when the `sameParent` of `R` holds for their
  coefficient rings and their variables have the same name;
* `zero r` is the zero polynomial, `one r` and `fromInteger r n` the
  polynomials of degree 0 with the coefficients `one` and `fromInteger n` of
  `R` (`Poly.constantOf`);
* `negate`, `add`, `subtract` and `multiply` are `Poly.negate`, `Poly.sum`,
  `Poly.difference` and `Poly.product` over the coefficient ring of `r`, the
  product without the check of its partial sums, as outcomes
  (`PolyResult.toOutcome`);
* `zeroTest r a` is `zero` when `a` has no term and `nonzero` otherwise, and
  never undecided;
* `measure r a` is `PolynomialRing.storage R r a`. -/
def PolynomialRing.ring (R : CoefficientRing P E Empty) :
    CoefficientRing (PolynomialRing P) (Poly E) Empty where
  sameParent r s := R.sameParent r.coefficients s.coefficients && r.variableName == s.variableName
  zero _ := Poly.zero
  one r := Poly.constantOf R r.coefficients (R.one r.coefficients)
  fromInteger r n := Poly.constantOf R r.coefficients (R.fromInteger r.coefficients n)
  negate r a := (Poly.negate R r.coefficients a).toOutcome
  add r a b := (Poly.sum R r.coefficients a b).toOutcome
  subtract r a b := (Poly.difference R r.coefficients a b).toOutcome
  multiply r a b := (Poly.product R r.coefficients .value a b).toOutcome
  zeroTest _ a := .value (if a.isZero then .zero else .nonzero)
  measure r a := r.storage R a

/-! ## The checks of the limits -/

/-- The results that the checks of the limits `L` admit for an operation of
the ring `r` whose method without the checks has the outcome `domain`: the
value of `domain`, which passes the check of a result
(`PolynomialRing.check`); and `ResourceLimit` naming `max_exponent`,
`max_nodes` or `max_storage_bytes`, the fields that the checks read, in place
of a value of `domain`. No fault is admitted: the checks replace no outcome of
the domain layer but a value, and on canonical operands of an exact
coefficient ring the domain layer has no other outcome. -/
def PolynomialRing.Admits (R : CoefficientRing P E Empty) (L : Limits) (r : PolynomialRing P)
    (domain : Outcome (Poly E)) : PolyResult (Poly E) → Prop
  | .value a => domain = .value a ∧ r.check R L a = .value a
  | .fault _ => False
  | .resourceLimit f =>
    (f = .exponent ∨ f = .nodes ∨ f = .storageBytes) ∧ ∃ a, domain = .value a

end Kalyx.Spec.Polynomials

end
