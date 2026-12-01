module

public import Kalyx.Statements.Polynomials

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
negative example of each requirement. Every proof is planned: each theorem is
proved by `sorry`, and the statements are registered with the state `planned`
until their proofs replace it.
-/

namespace Kalyx.Proofs.Polynomials

open Kalyx.Statements.Polynomials

/-- Proves `PolynomialRingAxioms`; the proof is planned. -/
public theorem polynomialRingAxioms : PolynomialRingAxioms := by
  sorry

/-- Proves `PolynomialParentsCompareRingAndVariable`; the proof is planned. -/
public theorem polynomialParentsCompareRingAndVariable :
    PolynomialParentsCompareRingAndVariable := by
  sorry

/-- Proves `PolynomialMeasureIsStorage`; the proof is planned. -/
public theorem polynomialMeasureIsStorage : PolynomialMeasureIsStorage := by
  sorry

/-- Proves `PolynomialParentExamples`; the proof is planned. -/
public theorem polynomialParentExamples : PolynomialParentExamples := by
  sorry

/-- Proves `PolynomialParentsDiffer`; the proof is planned. -/
public theorem polynomialParentsDiffer : PolynomialParentsDiffer := by
  sorry

/-- Proves `PolynomialRingExamples`; the proof is planned. -/
public theorem polynomialRingExamples : PolynomialRingExamples := by
  sorry

/-- Proves `PolynomialRingIsNotAField`; the proof is planned. -/
public theorem polynomialRingIsNotAField : PolynomialRingIsNotAField := by
  sorry

end Kalyx.Proofs.Polynomials
