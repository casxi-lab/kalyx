module

public import Kalyx.Statements.Polynomials
import Kalyx.Proofs.Polynomials.Expansion
import Kalyx.Proofs.Polynomials.RingMethods

/-!
# Proofs of the statements about the polynomial ring as a coefficient ring

One theorem for each registered statement of `Kalyx.Statements.Polynomials`
about the polynomial ring as a coefficient ring (POL-R15, FLD-R05, FLD-R20),
whose type is exactly that statement. They state that the methods of the
trait that the polynomial ring implements are exact over every exact
coefficient ring, that the operations of a ring are those methods with the
checks of the polynomials, that two rings are the same parent exactly when
their coefficient rings and their variables are, that the `measure` of the
ring is the storage cost of the polynomials, and the positive and the
negative example of each requirement.

The properties rest on the helper module `Kalyx.Proofs.Polynomials.RingMethods`.
Over an exact coefficient ring, the polynomial of degree 0 of a canonical
coefficient is the value of `Poly.monomial`, so `one` and `fromInteger` are
canonical and denote the constants, and every method is exact by the lemmas
of the operations without the checks and by uniqueness; an operation of a ring checks the value of its
method, and the result of `multiply` is within the limits and, when it is a
value, passed its last check, so the checks admit it. Two rings are the same
parent exactly when the conjunction of the comparison of their coefficient
rings and of the names of their variables holds, which keeps the law of the
parents, and the pair check follows. The `measure` of the ring and the check
of a polynomial are the storage cost and the check of the polynomials by
definition. The three examples about given rings and polynomials are
decided by evaluation in the kernel (`decide +kernel`), those over a prime
field with the field that the constructor builds from its modulus; and `x`
is no unit since the product of
`x` and a canonical polynomial denotes `X` times its interpretation, and `X`
is no unit of the polynomials over the rationals.
-/

namespace Kalyx.Proofs.Polynomials

open Kalyx.Spec.Fields Kalyx.Spec.Polynomials Kalyx.Statements.Polynomials

/-- The prime field `𝔽_5`. -/
private def five : PrimeField := ⟨5, by norm_num, by unfold WordModulus; norm_num⟩

/-- The constructor builds `𝔽_5` from `5`. -/
private theorem new_five : PrimeField.new 5 = .built five := by
  unfold PrimeField.new
  rw [dite_eq_left ⟨five.prime, five.word⟩]
  rfl

/-- The prime field `𝔽_7`. -/
private def seven : PrimeField := ⟨7, by norm_num, by unfold WordModulus; norm_num⟩

/-- The constructor builds `𝔽_7` from `7`. -/
private theorem new_seven : PrimeField.new 7 = .built seven := by
  unfold PrimeField.new
  rw [dite_eq_left ⟨seven.prime, seven.word⟩]
  rfl

/-- Proves `PolynomialRingAxioms`. -/
public theorem polynomialRingAxioms : PolynomialRingAxioms := by
  intro P E K _ R M hR
  refine ⟨RingMethods.ring_exact hR, fun L r => ?_⟩
  intro S
  refine ⟨rfl, RingMethods.constant_eq hR L r (hR.1.one _).1,
    fun n => RingMethods.constant_eq hR L r (hR.1.fromInteger _ n).1, fun a b ha hb => ?_⟩
  exact ⟨RingMethods.checked_eq (Operations.negate_spec hR ha) _,
    RingMethods.checked_eq (Operations.sum_spec hR ha hb) _,
    RingMethods.checked_eq (Operations.difference_spec hR ha hb) _,
    RingMethods.multiply_admits hR L r ha hb⟩

/-- Proves `PolynomialParentsCompareRingAndVariable`. -/
public theorem polynomialParentsCompareRingAndVariable :
    PolynomialParentsCompareRingAndVariable := by
  intro P E R S
  refine ⟨RingMethods.sameParent_iff R, fun hR => ⟨RingMethods.sameParentLaw hR, fun r s a b => ?_⟩⟩
  exact ⟨fun h => ⟨RingMethods.paired_ne hR _ h a b, RingMethods.paired_ne hR _ h a b,
      RingMethods.paired_ne hR _ h a b⟩,
    RingMethods.paired_self hR _ r a b, RingMethods.paired_self hR _ r a b,
    RingMethods.paired_self hR _ r a b⟩

/-- Proves `PolynomialMeasureIsStorage`. -/
public theorem polynomialMeasureIsStorage : PolynomialMeasureIsStorage :=
  fun _ _ _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Proves `PolynomialParentExamples`. -/
public theorem polynomialParentExamples : PolynomialParentExamples := by
  unfold PolynomialParentExamples
  dsimp only
  exact ⟨by decide +kernel, by decide +kernel, ⟨seven, new_seven, by decide +kernel⟩,
    by decide +kernel⟩

/-- Proves `PolynomialParentsDiffer`. -/
public theorem polynomialParentsDiffer : PolynomialParentsDiffer := by
  unfold PolynomialParentsDiffer
  dsimp only
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨five, seven, new_five, new_seven, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

/-- Proves `PolynomialRingExamples`. -/
public theorem polynomialRingExamples : PolynomialRingExamples := by
  unfold PolynomialRingExamples
  decide +kernel

/-- Proves `PolynomialRingIsNotAField`. -/
public theorem polynomialRingIsNotAField : PolynomialRingIsNotAField := by
  unfold PolynomialRingIsNotAField
  have hx : (ratPoly [(1, 1)]).Canonical Rationals.model ⟨⟩ := by
    rw [Canonical.canonical_iff]
    refine ⟨by decide +kernel, fun t ht => ?_⟩
    simp only [ratPoly, List.map_cons, List.map_nil, List.mem_singleton] at ht
    subst ht
    refine ⟨?_, by decide +kernel⟩
    show Fraction.Reduced (Fraction.ofRat 1)
    unfold Fraction.Reduced
    decide +kernel
  have hX : (ratPoly [(1, 1)]).interpret Rationals.model ⟨⟩ = Polynomial.X := by
    simp [ratPoly, Canonical.interpret_cons, Rationals.model,
      Polynomial.monomial_one_one_eq_X]
  have h1 : (ratPoly [(0, 1)]).interpret Rationals.model ⟨⟩ = 1 := by
    simp [ratPoly, Canonical.interpret_cons, Rationals.model]
  refine ⟨fun a ha h => ?_, ?_⟩
  · obtain ⟨b, hb, -, hbi⟩ := Operations.product_spec
      Expansion.rationalRing_exact hx ha
    change (Poly.product rationalRing ⟨⟩ .value (ratPoly [(1, 1)]) a).toOutcome = _ at h
    rw [hb] at h
    simp only [PolyResult.toOutcome, Outcome.value.injEq] at h
    subst h
    rw [hX, h1] at hbi
    exact Polynomial.not_isUnit_X ⟨⟨_, _, hbi.symm, by rw [mul_comm]; exact hbi.symm⟩, rfl⟩
  · show ¬IsUnit ((ratPoly [(1, 1)]).interpret Rationals.model ⟨⟩)
    rw [hX]
    exact Polynomial.not_isUnit_X

end Kalyx.Proofs.Polynomials
