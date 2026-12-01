module

public import Kalyx.Proofs.Polynomials.Checks

/-!
# The polynomial ring as a coefficient ring: its laws, checks and parents

An unregistered helper module of the proofs about the univariate polynomials;
it proves no registered statement. It holds:

* over a coefficient ring whose zero test is exact, the polynomial of degree 0
  of a canonical coefficient (`Poly.constantOf`) is the value of
  `Poly.monomial`, canonical, and denotes the constant (`constantOf_spec`);
  over a coefficient ring that is exact under an interpretation
  (`ExactRing`), the methods of the trait that the polynomial ring
  implements (`PolynomialRing.ring`) are exact under the interpretation of
  the polynomials (`ring_exact`), by the operations without the checks of
  `Kalyx.Proofs.Polynomials.Operations` and by uniqueness;
* the operations of a ring are those methods with the checks: the constant is
  the checked polynomial of degree 0 (`constant_eq`), an operation whose
  result without the checks is a value is that value as an outcome, checked
  (`checked_eq`), and the result of `multiply` is admitted by the checks
  (`multiply_admits`), since it is within the limits
  (`Kalyx.Proofs.Polynomials.Checks.multiply_ywl`) and a value of it passed
  its last check;
* the parents: two polynomial rings are the same parent exactly when their
  coefficient rings are and their variables have one name
  (`sameParent_iff`), so the polynomial ring keeps the law of the parents
  (`sameParentLaw`), and the pair check gives `VariableMismatch` for two
  different rings (`paired_ne`) and the stored outcome for one ring
  (`paired_self`).
-/

namespace Kalyx.Proofs.Polynomials.RingMethods

open Kalyx.Spec.Fields Kalyx.Spec.Polynomials Kalyx.Statements.Polynomials Polynomial
open Kalyx.Proofs.Polynomials.Canonical Kalyx.Proofs.Polynomials.Operations
open Kalyx.Proofs.Polynomials.Checks

variable {P E : Type} {K : P → Type} [∀ p, CommRing (K p)] {R : CoefficientRing P E Empty}
  {M : Model P E K}

/-! ## The methods -/

/-- The polynomial of degree 0 of a canonical coefficient is the value of
`Poly.monomial` at the degree 0, canonical, and denotes the constant. -/
public theorem constantOf_spec (hz : ZeroTestExact R M) {p : P} {c : E}
    (hc : (M p).canonical c) :
    Poly.monomial R p 0 c = .value (Poly.constantOf R p c) ∧
      (Poly.constantOf R p c).Canonical M p ∧
        (Poly.constantOf R p c).interpret M p = C ((M p).interpret c) := by
  obtain ⟨b, hb, hbc, hbi⟩ := monomial_spec (R := R) hz 0 hc
  have e : Poly.constantOf R p c = b := by simp only [Poly.constantOf, hb]
  rw [e, hb]
  exact ⟨rfl, hbc, by rw [hbi, monomial_zero_left]⟩

/-- A canonical result without the checks, as an outcome of the coefficient
fields, is a canonical value of the polynomial ring under its model. -/
private theorem yields_toOutcome {r : PolynomialRing P} {o : PolyResult (Poly E)}
    {x : Polynomial (K r.coefficients)} (h : Poly.Yields M r.coefficients o x) :
    (PolynomialRing.model M).Yields r o.toOutcome x := by
  obtain ⟨b, rfl, hbc, hbi⟩ := h
  exact ⟨b, rfl, hbc, hbi⟩

/-- The methods of the polynomial ring over an exact coefficient ring are
exact under the interpretation of the polynomials. -/
public theorem ring_exact (hR : ExactRing R M) :
    ExactRing (PolynomialRing.ring R) (PolynomialRing.model M) := by
  refine ⟨⟨fun r a b ha hb h => eq_of_interpret_eq M r.coefficients (hR.1.unique _) ha hb h,
    fun r => ⟨canonical_zero M _, interpret_zero M _⟩, fun r => ?_, fun r n => ?_,
    fun r a ha => yields_toOutcome (negate_spec hR ha),
    fun r a b ha hb => yields_toOutcome (sum_spec hR ha hb),
    fun r a b ha hb => yields_toOutcome (difference_spec hR ha hb),
    fun r a b ha hb => yields_toOutcome (product_spec hR ha hb)⟩, ⟨fun r a ha => ?_,
    fun r a ha => ?_⟩⟩
  · obtain ⟨-, hc, hi⟩ := constantOf_spec hR.2 (hR.1.one r.coefficients).1
    exact ⟨hc, hi.trans (by rw [(hR.1.one r.coefficients).2, map_one])⟩
  · obtain ⟨-, hc, hi⟩ := constantOf_spec hR.2 (hR.1.fromInteger r.coefficients n).1
    exact ⟨hc, hi.trans (by rw [(hR.1.fromInteger r.coefficients n).2, map_intCast])⟩
  · show Outcome.value (if a.isZero then (ZeroTest.zero : ZeroTest Empty) else .nonzero) = _ ↔
      a.interpret M r.coefficients = 0
    rw [interpret_eq_zero_iff M _ ha, ← isZero_iff]
    cases a.isZero <;> simp
  · show Outcome.value (if a.isZero then (ZeroTest.zero : ZeroTest Empty) else .nonzero) = _ ↔
      a.interpret M r.coefficients ≠ 0
    rw [Ne, interpret_eq_zero_iff M _ ha, ← isZero_iff]
    cases a.isZero <;> simp

/-! ## The checks -/

/-- The constant of a canonical element is the checked polynomial of
degree 0. -/
public theorem constant_eq (hR : ExactRing R M) (L : Limits) (r : PolynomialRing P) {c : E}
    (hc : (M r.coefficients).canonical c) :
    r.constant R L c = r.check R L (Poly.constantOf R r.coefficients c) := by
  simp only [PolynomialRing.constant, bind_eq_bind, (constantOf_spec hR.2 hc).1, bind_value]

/-- A result without the checks that is canonical, then checked, is that
result as an outcome of the coefficient fields, then checked. -/
public theorem checked_eq {p : P} {o : PolyResult (Poly E)} {x : Polynomial (K p)}
    (h : Poly.Yields M p o x) (f : Poly E → PolyResult (Poly E)) :
    o.bind f = (PolyResult.ofOutcome o.toOutcome).bind f := by
  obtain ⟨b, rfl, -, -⟩ := h
  rfl

/-- A checked result that is a value passes its check. -/
private theorem check_of_bind (L : Limits) (r : PolynomialRing P) {o : PolyResult (Poly E)}
    {v : Poly E} (h : o.bind (fun s => r.check R L s) = .value v) :
    r.check R L v = .value v := by
  obtain ⟨s, -, hs⟩ := bind_eq_value.1 h
  rcases check_eq R L r s with e | e | e | e <;> rw [e] at hs
  · cases hs
    exact e
  all_goals cases hs

/-- A value of `multiply` passes its check. -/
private theorem multiply_check (L : Limits) (r : PolynomialRing P) {a b v : Poly E}
    (h : r.multiply R L a b = .value v) : r.check R L v = .value v := by
  unfold PolynomialRing.multiply at h
  split at h
  · dsimp only at h
    unfold checkDegree at h
    split at h
    · cases h
    · exact check_of_bind L r h
  · exact check_of_bind L r h

/-- On canonical operands of an exact coefficient ring, the result of
`multiply` is admitted by the checks for the outcome of the method. -/
public theorem multiply_admits (hR : ExactRing R M) (L : Limits) (r : PolynomialRing P)
    {a b : Poly E} (ha : a.Canonical M r.coefficients) (hb : b.Canonical M r.coefficients) :
    PolynomialRing.Admits R L r ((PolynomialRing.ring R).multiply r a b) (r.multiply R L a b) := by
  obtain ⟨c, hc, hcc, hci⟩ := product_spec hR ha hb
  have hd : (PolynomialRing.ring R).multiply r a b = .value c := by
    show (Poly.product R r.coefficients .value a b).toOutcome = _
    rw [hc]
    rfl
  rw [hd]
  rcases multiply_ywl hR L r ha hb with ⟨v, hv, hvc, hvi⟩ | h | h | h
  · rw [hv]
    refine ⟨?_, multiply_check L r hv⟩
    rw [eq_of_interpret_eq M _ (hR.1.unique _) hcc hvc (hci.trans hvi.symm)]
  · rw [h]
    exact ⟨Or.inl rfl, c, rfl⟩
  · rw [h]
    exact ⟨Or.inr (Or.inl rfl), c, rfl⟩
  · rw [h]
    exact ⟨Or.inr (Or.inr rfl), c, rfl⟩

/-! ## The parents -/

/-- Two polynomial rings are the same parent exactly when their coefficient
rings are and their variables have one name. -/
public theorem sameParent_iff (R : CoefficientRing P E Empty) (r s : PolynomialRing P) :
    (PolynomialRing.ring R).sameParent r s = true ↔
      R.sameParent r.coefficients s.coefficients = true ∧ r.variableName = s.variableName := by
  simp [PolynomialRing.ring]

/-- Where the coefficient ring compares its parents by their defining data, so
does the polynomial ring. -/
public theorem sameParentLaw (hR : SameParentLaw R) : SameParentLaw (PolynomialRing.ring R) := by
  intro r s
  rw [sameParent_iff, hR]
  obtain ⟨c, n⟩ := r
  obtain ⟨c', n'⟩ := s
  simp

/-- The pair check of two different polynomial rings is `VariableMismatch`. -/
public theorem paired_ne (hR : SameParentLaw R) {α : Type}
    (op : PolynomialRing P → Poly E → Poly E → Outcome α) {r s : PolynomialRing P} (h : r ≠ s)
    (a b : Poly E) :
    (PolynomialRing.ring R).paired op (r, a) (s, b) = .fault .variableMismatch := by
  have e : (PolynomialRing.ring R).sameParent r s = false := by
    rw [← Bool.not_eq_true, sameParentLaw hR]
    exact h
  simp only [CoefficientRing.paired, CoefficientRing.requireSameParent, e]
  rfl

/-- The pair check of one polynomial ring is the outcome of the operation,
stored with that ring. -/
public theorem paired_self (hR : SameParentLaw R) {α : Type}
    (op : PolynomialRing P → Poly E → Poly E → Outcome α) (r : PolynomialRing P) (a b : Poly E) :
    (PolynomialRing.ring R).paired op (r, a) (r, b) = (op r a b).map fun c => (r, c) := by
  have e : (PolynomialRing.ring R).sameParent r r = true := (sameParentLaw hR r r).2 rfl
  simp only [CoefficientRing.paired, CoefficientRing.requireSameParent, e]
  rfl

end Kalyx.Proofs.Polynomials.RingMethods
