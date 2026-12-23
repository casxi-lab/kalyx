//! Complex embeddings and paired elements of simple algebraic number fields
//! $\mathbb{Q}(a) \cong \mathbb{Q}[a]/(m(a))$.
//!
//! This module bridges [`NumberField`] (in `crate::coefficient`) with
//! [`ComplexAlgebraic`] (in `crate::real_roots`) while keeping
//! `crate::coefficient` free of any dependency on `crate::real_roots`:
//!
//! - [`resolve_number_field_embedding`] verifies that a [`ComplexAlgebraic`]
//!   candidate is a root of a polynomial $p \in \mathbb{Q}[x]$ and returns its
//!   0-based canonical complex root index in `(Re, Im)` ascending order;
//! - [`number_field_from_polynomial`] and [`number_field_from_embedding`]
//!   certify irreducibility via [`factor_univariate`] and construct an embedded
//!   [`NumberField`] through [`NumberField::with_embedding`];
//! - [`number_field_embedding`] and [`evaluate_field_element`] map a field
//!   generator or reduced element into [`ComplexAlgebraic`];
//! - [`FieldElement`] pairs a [`NumberField`] parent with a
//!   [`NumberFieldElement`] value, enforcing [`require_same_parent`]
//!   (`FaultKind::VariableMismatch`) on all cross-field operations, evaluating
//!   ground expressions in generator `"a"` iteratively, and formatting
//!   self-contained `field_element(field(m, k), e)` display text.

use std::fmt::Write as _;

use crate::algebra::factor_univariate;
use crate::coefficient::{
    CoefficientField, CoefficientMap, CoefficientRing, MapResult, NumberField, NumberFieldElement,
    RationalEmbedding, Rationals, require_same_parent,
};
use crate::context::{Storage, StorageCost};
use crate::number::Rational;
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::term::{Term, TermKind};
use crate::{Context, Error, Evidence, FaultKind, LimitField, LimitScope, Result, Settled};

use super::comparison::same_polynomial_terms;
use super::complex::eval::evaluate_complex_polynomial;
use super::complex::{ComplexAlgebraic, ComplexAlgebraicRepr, isolate_complex_roots};
use super::sturm::internal;
use super::{DEGREE_WIDTH, check_poly_coeff_bits, check_polynomial_without_ring, decimal_digits};

/// Evaluates `polynomial` at `embedding` and resolves the 0-based canonical
/// complex root index of `embedding` among all distinct complex roots of
/// `polynomial` ordered strictly ascending by `(Re, Im)`.
///
/// Rejects zero or constant polynomials and non-root candidates with
/// `Fault(OutsideDomain)`.
///
/// # Errors
///
/// Returns `Fault(OutsideDomain)` when `polynomial` has degree `< 1` or when
/// `polynomial(embedding) != 0`, `ResourceLimit` when limits are exceeded,
/// `Cancelled` or `DeadlineExceeded` on request interruption, and
/// `Fault(Internal)` if an internal invariant fails.
pub fn resolve_number_field_embedding(
    polynomial: &Polynomial<Rationals>,
    embedding: &ComplexAlgebraic,
    context: &mut Context,
) -> Result<u64> {
    let mark = context.mark();
    let result = resolve_number_field_embedding_inner(polynomial, embedding, context);
    context.restore(mark);
    result
}

fn resolve_number_field_embedding_inner(
    polynomial: &Polynomial<Rationals>,
    embedding: &ComplexAlgebraic,
    context: &mut Context,
) -> Result<u64> {
    check_polynomial_without_ring(polynomial, context)?;
    embedding.check(context)?;

    let deg = match polynomial.degree() {
        Some(d) if d >= 1 => d,
        _ => {
            return Err(Error::new(
                FaultKind::OutsideDomain,
                None,
                "number field requires an irreducible polynomial of positive degree",
            ));
        }
    };

    let val = evaluate_complex_polynomial(polynomial, embedding, context)?;
    if val.is_zero() != Evidence::Proved {
        return Err(Error::new(
            FaultKind::OutsideDomain,
            None,
            "number field embedding is not a root of its polynomial",
        ));
    }

    if deg == 1 {
        return Ok(0);
    }

    // Fast path: when `polynomial` is already monic and identical to the
    // non-real algebraic number's canonical minimal polynomial, `index` is
    // already its 0-based all-root `(Re, Im)` index.
    let is_monic = polynomial
        .coefficients()
        .last()
        .is_some_and(|lc| *lc == Rational::from(1_i64));
    if is_monic
        && let ComplexAlgebraicRepr::NonReal { minpoly, index, .. } = &embedding.repr
        && same_polynomial_terms(polynomial, minpoly, context)?
    {
        return Ok(*index as u64);
    }

    let ring = PolynomialRing::new(Rationals, "x", context)?;
    let isolated = isolate_complex_roots(&ring, polynomial, context)?;
    let roots = isolated.roots();
    let mut k = 0_usize;
    while k < roots.len() {
        if roots[k].value().equals(embedding, context)? == Evidence::Proved {
            return Ok(k as u64);
        }
        k += 1;
    }

    Err(internal(
        "verified root was not found among isolated complex roots",
    ))
}

/// Certifies that `polynomial` is irreducible over $\mathbb{Q}$ of degree at
/// least `1` via [`factor_univariate`] and builds an embedded [`NumberField`]
/// with 0-based canonical complex root index `embedding`.
///
/// # Errors
///
/// Returns `Fault(OutsideDomain)` when `polynomial` is zero, constant, or
/// reducible, or when `embedding >= deg(polynomial)`; `ResourceLimit` when
/// limits are exceeded; `Cancelled` or `DeadlineExceeded` on request
/// interruption; and `Fault(Internal)` if an internal invariant fails.
pub fn number_field_from_polynomial(
    polynomial: &Polynomial<Rationals>,
    embedding: u64,
    context: &mut Context,
) -> Result<NumberField> {
    let mark = context.mark();
    let result = number_field_from_polynomial_inner(polynomial, embedding, context);
    context.restore(mark);
    result
}

fn number_field_from_polynomial_inner(
    polynomial: &Polynomial<Rationals>,
    embedding: u64,
    context: &mut Context,
) -> Result<NumberField> {
    check_polynomial_without_ring(polynomial, context)?;
    match polynomial.degree() {
        Some(d) if d >= 1 => {}
        _ => {
            return Err(Error::new(
                FaultKind::OutsideDomain,
                None,
                "number field requires an irreducible polynomial of positive degree",
            ));
        }
    }
    context.check_width_at(LimitField::Exponent, DEGREE_WIDTH, Some(embedding), None)?;

    let ring = PolynomialRing::new(Rationals, "x", context)?;
    let fac = match factor_univariate(&ring, polynomial, context)? {
        Settled::Value(fac) => fac,
        Settled::State(_) => {
            return Err(internal(
                "univariate factorization did not settle during number field construction",
            ));
        }
    };
    if fac.factors().len() != 1 || fac.factors()[0].multiplicity() != 1 {
        return Err(Error::new(
            FaultKind::OutsideDomain,
            None,
            "number field requires an irreducible polynomial of positive degree",
        ));
    }
    NumberField::with_embedding(fac.factors()[0].certificate(), embedding, context)
}

/// Certifies that `polynomial` is irreducible over $\mathbb{Q}$ of degree at
/// least `1` via [`factor_univariate`], verifies that `embedding` is a root of
/// `polynomial`, resolves its 0-based canonical `(Re, Im)` index via
/// [`resolve_number_field_embedding`], and builds an embedded [`NumberField`]
/// through [`NumberField::with_embedding`].
///
/// # Errors
///
/// Returns `Fault(OutsideDomain)` when `polynomial` is zero, constant, or
/// reducible, or when `embedding` is not a root of `polynomial`;
/// `ResourceLimit` when limits are exceeded; `Cancelled` or `DeadlineExceeded`
/// on request interruption; and `Fault(Internal)` if an internal invariant
/// fails.
pub fn number_field_from_embedding(
    polynomial: &Polynomial<Rationals>,
    embedding: &ComplexAlgebraic,
    context: &mut Context,
) -> Result<NumberField> {
    let mark = context.mark();
    let result = number_field_from_embedding_inner(polynomial, embedding, context);
    context.restore(mark);
    result
}

fn number_field_from_embedding_inner(
    polynomial: &Polynomial<Rationals>,
    embedding: &ComplexAlgebraic,
    context: &mut Context,
) -> Result<NumberField> {
    check_polynomial_without_ring(polynomial, context)?;
    embedding.check(context)?;
    match polynomial.degree() {
        Some(d) if d >= 1 => {}
        _ => {
            return Err(Error::new(
                FaultKind::OutsideDomain,
                None,
                "number field requires an irreducible polynomial of positive degree",
            ));
        }
    }

    let ring = PolynomialRing::new(Rationals, "x", context)?;
    let fac = match factor_univariate(&ring, polynomial, context)? {
        Settled::Value(fac) => fac,
        Settled::State(_) => {
            return Err(internal(
                "univariate factorization did not settle during number field construction",
            ));
        }
    };
    if fac.factors().len() != 1 || fac.factors()[0].multiplicity() != 1 {
        return Err(Error::new(
            FaultKind::OutsideDomain,
            None,
            "number field requires an irreducible polynomial of positive degree",
        ));
    }
    let cert = fac.factors()[0].certificate();
    let index = resolve_number_field_embedding_inner(cert.polynomial(), embedding, context)?;
    NumberField::with_embedding(cert, index, context)
}

/// Returns the selected complex root $\alpha \in \mathbb{C}$ of `field`'s
/// minimal polynomial corresponding to its embedding index.
///
/// # Errors
///
/// Returns `Fault(OutsideDomain)` when `field` was constructed without an
/// embedding (`field.embedding().is_none()`), `ResourceLimit` when limits are
/// exceeded, `Cancelled` or `DeadlineExceeded` on request interruption, and
/// `Fault(Internal)` if an internal invariant fails.
pub fn number_field_embedding(
    field: &NumberField,
    context: &mut Context,
) -> Result<ComplexAlgebraic> {
    let mark = context.mark();
    let result = number_field_embedding_inner(field, context);
    context.restore(mark);
    result
}

fn number_field_embedding_inner(
    field: &NumberField,
    context: &mut Context,
) -> Result<ComplexAlgebraic> {
    let Some(index) = field.embedding() else {
        return Err(Error::new(
            FaultKind::OutsideDomain,
            None,
            "number field has no selected complex embedding",
        ));
    };
    context.check_storage(field.storage(), LimitScope::Value)?;
    ComplexAlgebraic::from_root(field.minimal_polynomial(), index, context)
}

/// Evaluates `element` ($e(a) \in \mathbb{Q}[a]/(m(a))$) under `field`'s
/// selected complex embedding $a \mapsto \alpha \in \mathbb{C}$, returning its
/// canonical [`ComplexAlgebraic`] value.
///
/// # Errors
///
/// Returns `Fault(OutsideDomain)` when `field` has no selected complex
/// embedding, `ResourceLimit` when limits are exceeded, `Cancelled` or
/// `DeadlineExceeded` on request interruption, and `Fault(Internal)` if an
/// internal invariant fails (such as an unreduced element polynomial).
pub fn evaluate_field_element(
    field: &NumberField,
    element: &NumberFieldElement,
    context: &mut Context,
) -> Result<ComplexAlgebraic> {
    let mark = context.mark();
    let result = evaluate_field_element_inner(field, element, context);
    context.restore(mark);
    result
}

fn evaluate_field_element_inner(
    field: &NumberField,
    element: &NumberFieldElement,
    context: &mut Context,
) -> Result<ComplexAlgebraic> {
    let Some(index) = field.embedding() else {
        return Err(Error::new(
            FaultKind::OutsideDomain,
            None,
            "number field has no selected complex embedding",
        ));
    };
    if element.degree().is_some_and(|d| d >= field.degree()) {
        return Err(internal(
            "number field element degree is not strictly less than field degree",
        ));
    }
    check_poly_coeff_bits(element.as_polynomial(), context)?;
    context.check_storage(field.storage(), LimitScope::Value)?;
    context.check_storage(field.measure(element), LimitScope::Value)?;

    let alpha = ComplexAlgebraic::from_root(field.minimal_polynomial(), index, context)?;
    evaluate_complex_polynomial(element.as_polynomial(), &alpha, context)
}

/// Formats an embedded [`NumberField`] as a single-line printable ASCII string
/// `field(<poly>, <index>)`, where `<poly>` is the canonical term display of
/// the monic minimal polynomial in `"x"` and `<index>` is the 0-based decimal
/// canonical complex root index.
///
/// Every output byte is charged via [`Context::charge_output`] before being
/// appended, so exceeding `max_output_bytes` or `max_work`, or hitting
/// cancellation or a deadline, returns an error with no partial output.
///
/// # Errors
///
/// Returns `Fault(OutsideDomain)` when `field` has no selected complex
/// embedding, `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
/// `Fault(Internal)`.
pub fn format_number_field(field: &NumberField, context: &mut Context) -> Result<String> {
    let mark = context.mark();
    let result = format_number_field_inner(field, context);
    context.restore(mark);
    result
}

fn format_number_field_inner(field: &NumberField, context: &mut Context) -> Result<String> {
    if field.embedding().is_none() {
        return Err(Error::new(
            FaultKind::OutsideDomain,
            None,
            "number field display requires a selected complex embedding",
        ));
    }
    stored_field_text(field, context)
}

/// The display text of any stored field: that of [`format_number_field`], and
/// `field(<poly>)` for a field without an embedding, which no command makes and
/// no input syntax reads.
fn stored_field_text(field: &NumberField, context: &mut Context) -> Result<String> {
    const PREFIX: &str = "field(";
    const SEP: &str = ", ";
    const SUFFIX: &str = ")";

    context.check_storage(field.storage(), LimitScope::Value)?;

    let ring = PolynomialRing::new(Rationals, "x", context)?;
    let poly_term = ring.to_term(field.minimal_polynomial(), context)?;

    let mut out = String::new();
    context.charge_output(PREFIX.len() as u64)?;
    out.push_str(PREFIX);
    let poly_text = poly_term.display(context)?;
    out.push_str(&poly_text);
    if let Some(index) = field.embedding() {
        context.charge_output(SEP.len() as u64)?;
        out.push_str(SEP);
        let idx_len = decimal_digits(index);
        context.charge_output(idx_len)?;
        let _ = write!(out, "{index}");
    }
    context.charge_output(SUFFIX.len() as u64)?;
    out.push_str(SUFFIX);
    Ok(out)
}

/// The text of a stored field after which the context retains what it did
/// before.
///
/// # Errors
///
/// As [`format_number_field`], without `Fault(OutsideDomain)`.
pub(crate) fn number_field_text(field: &NumberField, context: &mut Context) -> Result<String> {
    let mark = context.mark();
    let result = stored_field_text(field, context);
    context.restore(mark);
    result
}

/// A paired algebraic number-field element carrying both its parent
/// [`NumberField`] and its canonical reduced [`NumberFieldElement`].
///
/// All binary operations check parent compatibility via
/// [`require_same_parent`] before performing field arithmetic, failing with
/// `Fault(VariableMismatch)` when two elements belong to fields with different
/// minimal polynomials or different selected complex embeddings.
///
/// `FieldElement` keeps all fields private and omits `PartialEq`, `Eq`, `Ord`,
/// and `Hash` so elements of distinct fields or arbitrarily large degree are
/// never compared without charging a [`Context`]:
///
/// ```compile_fail,E0451
/// use kalyx::real_roots::FieldElement;
///
/// let _elem = FieldElement { field: loop {}, element: loop {} };
/// ```
///
/// ```compile_fail,E0369
/// use kalyx::real_roots::FieldElement;
///
/// fn eq(left: &FieldElement, right: &FieldElement) -> bool {
///     left == right
/// }
/// ```
#[derive(Clone, Debug)]
pub struct FieldElement {
    field: NumberField,
    element: NumberFieldElement,
}

/// Explicit stack frame for iterative evaluation of a ground generator-`"a"`
/// [`Term`] inside a [`NumberField`].
enum FieldEvalFrame<'a> {
    Enter(&'a Term),
    Power(i64),
    Product {
        coeff: &'a Rational,
        count: usize,
    },
    Sum {
        constant: &'a Rational,
        coeffs: &'a [Rational],
    },
}

impl FieldElement {
    /// Pairs a [`NumberField`] parent with a reduced [`NumberFieldElement`],
    /// verifying that the element degree is strictly less than the field degree
    /// and admitting combined storage against `context`.
    ///
    /// # Errors
    ///
    /// Returns `Fault(Internal)` if `element.degree() >= Some(field.degree())`,
    /// `ResourceLimit` when limits are exceeded, and `Cancelled` or
    /// `DeadlineExceeded` on request interruption.
    pub fn new(
        field: NumberField,
        element: NumberFieldElement,
        context: &mut Context,
    ) -> Result<Self> {
        let mark = context.mark();
        let result = Self::new_inner(field, element, context);
        context.restore(mark);
        result
    }

    fn new_inner(
        field: NumberField,
        element: NumberFieldElement,
        context: &mut Context,
    ) -> Result<Self> {
        if element.degree().is_some_and(|d| d >= field.degree()) {
            return Err(internal(
                "number field element degree is not strictly less than field degree",
            ));
        }
        check_poly_coeff_bits(element.as_polynomial(), context)?;
        check_field_element_storage(&field, &element, context)?;
        context.charge(1)?;
        Ok(Self { field, element })
    }

    /// Evaluates a rational expression `term` in the generator symbol `"a"`
    /// inside `field` using an explicit heap stack (no native recursion).
    ///
    /// Recognizes rational numbers, the generator symbol `"a"`, sums, products,
    /// and integer powers (including negative powers, which invert in `field`).
    /// Any symbol other than `"a"` fails with `Fault(UnknownSymbol)`; any
    /// constant, condition, or function call fails with `Fault(OutsideDomain)`;
    /// and inverting zero in `field` fails with `Fault(DivisionByZero)`.
    ///
    /// # Errors
    ///
    /// Returns `Fault(UnknownSymbol)`, `Fault(OutsideDomain)`,
    /// `Fault(DivisionByZero)`, `ResourceLimit`, `Cancelled`,
    /// `DeadlineExceeded`, or `Fault(Internal)`.
    pub fn from_term(field: NumberField, term: &Term, context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let result = Self::from_term_inner(field, term, context);
        context.restore(mark);
        result
    }

    fn from_term_inner(field: NumberField, term: &Term, context: &mut Context) -> Result<Self> {
        context.check(LimitField::Depth, term.depth())?;
        context.check_storage(field.storage(), LimitScope::Value)?;

        let rat_map = RationalEmbedding::new(field.clone());
        let mut work: Vec<FieldEvalFrame<'_>> = vec![FieldEvalFrame::Enter(term)];
        let mut values: Vec<NumberFieldElement> = Vec::new();

        while let Some(frame) = work.pop() {
            context.charge(1)?;
            match frame {
                FieldEvalFrame::Enter(node) => match node.kind() {
                    TermKind::Number => {
                        let q = node
                            .as_number()
                            .ok_or_else(|| internal("number term missing rational value"))?;
                        values.push(embed_rational(&rat_map, q, context)?);
                    }
                    TermKind::Symbol => {
                        let name = node
                            .as_symbol()
                            .ok_or_else(|| internal("symbol term missing name"))?;
                        if name == "a" {
                            values.push(field.generator(context)?);
                        } else {
                            return Err(Error::new(
                                FaultKind::UnknownSymbol,
                                None,
                                "number field element may only use the generator symbol a",
                            ));
                        }
                    }
                    TermKind::Constant => {
                        return Err(Error::new(
                            FaultKind::OutsideDomain,
                            None,
                            "constant is not permitted in a number field element expression",
                        ));
                    }
                    TermKind::Condition => {
                        return Err(Error::new(
                            FaultKind::OutsideDomain,
                            None,
                            "condition is not permitted in a number field element expression",
                        ));
                    }
                    TermKind::Call => {
                        return Err(Error::new(
                            FaultKind::OutsideDomain,
                            None,
                            "function call is not permitted in a number field element expression",
                        ));
                    }
                    TermKind::Power => {
                        let (base, exponent) = node
                            .as_power()
                            .ok_or_else(|| internal("power term missing base or exponent"))?;
                        work.push(FieldEvalFrame::Power(exponent));
                        work.push(FieldEvalFrame::Enter(base));
                    }
                    TermKind::Product => {
                        let (coeff, factors) = node
                            .as_product()
                            .ok_or_else(|| internal("product term missing factors"))?;
                        work.push(FieldEvalFrame::Product {
                            coeff,
                            count: factors.len(),
                        });
                        for factor in factors.iter().rev() {
                            work.push(FieldEvalFrame::Enter(factor));
                        }
                    }
                    TermKind::Sum => {
                        let (constant, coeffs, cores) = node
                            .as_sum()
                            .ok_or_else(|| internal("sum term missing summands"))?;
                        if coeffs.len() != cores.len() {
                            return Err(internal(
                                "sum term coefficients and cores length mismatch",
                            ));
                        }
                        work.push(FieldEvalFrame::Sum { constant, coeffs });
                        for core in cores.iter().rev() {
                            work.push(FieldEvalFrame::Enter(core));
                        }
                    }
                },
                FieldEvalFrame::Power(exponent) => {
                    let base = values
                        .pop()
                        .ok_or_else(|| internal("field evaluation stack underflow on power"))?;
                    values.push(power_in_field(&field, &base, exponent, context)?);
                }
                FieldEvalFrame::Product { coeff, count } => {
                    if values.len() < count {
                        return Err(internal("field evaluation stack underflow on product"));
                    }
                    let start = values.len() - count;
                    let mut acc = embed_rational(&rat_map, coeff, context)?;
                    let mut idx = start;
                    while idx < values.len() {
                        acc = field.multiply(&acc, &values[idx], context)?;
                        idx += 1;
                    }
                    values.truncate(start);
                    values.push(acc);
                }
                FieldEvalFrame::Sum { constant, coeffs } => {
                    let count = coeffs.len();
                    if values.len() < count {
                        return Err(internal("field evaluation stack underflow on sum"));
                    }
                    let start = values.len() - count;
                    let mut acc = embed_rational(&rat_map, constant, context)?;
                    let mut idx = 0_usize;
                    while idx < count {
                        let scale = embed_rational(&rat_map, &coeffs[idx], context)?;
                        let term_val = field.multiply(&scale, &values[start + idx], context)?;
                        acc = field.add(&acc, &term_val, context)?;
                        idx += 1;
                    }
                    values.truncate(start);
                    values.push(acc);
                }
            }
            let mut temp = Storage::ZERO;
            for v in &values {
                temp = temp.saturating_add(field.measure(v));
            }
            context.check_storage(temp, LimitScope::Temporary)?;
        }

        if values.len() != 1 {
            return Err(internal(
                "number field element evaluation left unexpected stack depth",
            ));
        }
        let element = values
            .pop()
            .ok_or_else(|| internal("number field element evaluation produced no value"))?;
        check_field_element_storage(&field, &element, context)?;
        Ok(Self { field, element })
    }

    /// The parent [`NumberField`] of this element.
    #[must_use]
    pub const fn field(&self) -> &NumberField {
        &self.field
    }

    /// The underlying canonical reduced [`NumberFieldElement`].
    #[must_use]
    pub const fn element(&self) -> &NumberFieldElement {
        &self.element
    }

    /// Exact zero test returning type-level [`Evidence`] (`Proved` or
    /// `Refuted`) without charging `Context`.
    #[must_use]
    pub fn is_zero(&self) -> Evidence {
        if self.element.is_zero() {
            Evidence::Proved
        } else {
            Evidence::Refuted
        }
    }

    /// Logical storage cost of this paired field element.
    #[must_use]
    pub fn storage(&self) -> Storage {
        <Self as StorageCost>::storage(self)
    }

    /// Charged parent-checked equality returning exact [`Evidence`].
    ///
    /// Fails with `Fault(VariableMismatch)` when `self` and `other` belong to
    /// different parent number fields (different minimal polynomials or
    /// different selected embeddings).
    ///
    /// # Errors
    ///
    /// Returns `Fault(VariableMismatch)`, `ResourceLimit`, `Cancelled`,
    /// `DeadlineExceeded`, or `Fault(Internal)`.
    pub fn equals(&self, other: &Self, context: &mut Context) -> Result<Evidence> {
        let mark = context.mark();
        let result = self.equals_inner(other, context);
        context.restore(mark);
        result
    }

    fn equals_inner(&self, other: &Self, context: &mut Context) -> Result<Evidence> {
        require_same_parent(&self.field, &other.field, context)?;
        if same_polynomial_terms(
            self.element.as_polynomial(),
            other.element.as_polynomial(),
            context,
        )? {
            Ok(Evidence::Proved)
        } else {
            Ok(Evidence::Refuted)
        }
    }

    /// Whether `self` and `other` have the same parent and the same remainder,
    /// charged as [`equals`](Self::equals), but `false` for two parents.
    ///
    /// # Errors
    ///
    /// The request failures of the charges.
    pub(crate) fn same_stored(&self, other: &Self, context: &mut Context) -> Result<bool> {
        Ok(self.field.same_parent(&other.field, context)?
            && same_polynomial_terms(
                self.element.as_polynomial(),
                other.element.as_polynomial(),
                context,
            )?)
    }

    /// Negation $-u$ in the parent number field.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)`.
    pub fn negate(&self, context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let result = self.field.negate(&self.element, context).and_then(|elem| {
            check_field_element_storage(&self.field, &elem, context)?;
            Ok(Self {
                field: self.field.clone(),
                element: elem,
            })
        });
        context.restore(mark);
        result
    }

    /// Multiplicative inverse $u^{-1}$ in the parent number field.
    ///
    /// Rejects zero with `Fault(DivisionByZero)` before any limit check or
    /// work charge.
    ///
    /// # Errors
    ///
    /// Returns `Fault(DivisionByZero)`, `ResourceLimit`, `Cancelled`,
    /// `DeadlineExceeded`, or `Fault(Internal)`.
    pub fn inverse(&self, context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let result = self.field.inverse(&self.element, context).and_then(|elem| {
            check_field_element_storage(&self.field, &elem, context)?;
            Ok(Self {
                field: self.field.clone(),
                element: elem,
            })
        });
        context.restore(mark);
        result
    }

    /// Sum $u + v$ after verifying [`require_same_parent`].
    ///
    /// # Errors
    ///
    /// Returns `Fault(VariableMismatch)`, `ResourceLimit`, `Cancelled`,
    /// `DeadlineExceeded`, or `Fault(Internal)`.
    pub fn add(&self, other: &Self, context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let result = self.add_inner(other, context);
        context.restore(mark);
        result
    }

    fn add_inner(&self, other: &Self, context: &mut Context) -> Result<Self> {
        require_same_parent(&self.field, &other.field, context)?;
        let elem = self.field.add(&self.element, &other.element, context)?;
        check_field_element_storage(&self.field, &elem, context)?;
        Ok(Self {
            field: self.field.clone(),
            element: elem,
        })
    }

    /// Difference $u - v$ after verifying [`require_same_parent`].
    ///
    /// # Errors
    ///
    /// Returns `Fault(VariableMismatch)`, `ResourceLimit`, `Cancelled`,
    /// `DeadlineExceeded`, or `Fault(Internal)`.
    pub fn subtract(&self, other: &Self, context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let result = self.subtract_inner(other, context);
        context.restore(mark);
        result
    }

    fn subtract_inner(&self, other: &Self, context: &mut Context) -> Result<Self> {
        require_same_parent(&self.field, &other.field, context)?;
        let elem = self
            .field
            .subtract(&self.element, &other.element, context)?;
        check_field_element_storage(&self.field, &elem, context)?;
        Ok(Self {
            field: self.field.clone(),
            element: elem,
        })
    }

    /// Product $u \cdot v$ after verifying [`require_same_parent`].
    ///
    /// # Errors
    ///
    /// Returns `Fault(VariableMismatch)`, `ResourceLimit`, `Cancelled`,
    /// `DeadlineExceeded`, or `Fault(Internal)`.
    pub fn multiply(&self, other: &Self, context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let result = self.multiply_inner(other, context);
        context.restore(mark);
        result
    }

    fn multiply_inner(&self, other: &Self, context: &mut Context) -> Result<Self> {
        require_same_parent(&self.field, &other.field, context)?;
        let elem = self
            .field
            .multiply(&self.element, &other.element, context)?;
        check_field_element_storage(&self.field, &elem, context)?;
        Ok(Self {
            field: self.field.clone(),
            element: elem,
        })
    }

    /// Quotient $u / v$ after verifying [`require_same_parent`].
    ///
    /// Parent mismatch fails with `Fault(VariableMismatch)` before checking
    /// whether `other` is zero.
    ///
    /// # Errors
    ///
    /// Returns `Fault(VariableMismatch)`, `Fault(DivisionByZero)`,
    /// `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or `Fault(Internal)`.
    pub fn divide(&self, other: &Self, context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let result = self.divide_inner(other, context);
        context.restore(mark);
        result
    }

    fn divide_inner(&self, other: &Self, context: &mut Context) -> Result<Self> {
        require_same_parent(&self.field, &other.field, context)?;
        let elem = self.field.divide(&self.element, &other.element, context)?;
        check_field_element_storage(&self.field, &elem, context)?;
        Ok(Self {
            field: self.field.clone(),
            element: elem,
        })
    }

    /// Integer power $u^e$ in the parent number field ($0^0 = 1$, negative
    /// powers of zero fail with `Fault(DivisionByZero)`).
    ///
    /// # Errors
    ///
    /// Returns `Fault(DivisionByZero)`, `ResourceLimit`, `Cancelled`,
    /// `DeadlineExceeded`, or `Fault(Internal)`.
    pub fn power(&self, exponent: i64, context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let result =
            power_in_field(&self.field, &self.element, exponent, context).and_then(|elem| {
                check_field_element_storage(&self.field, &elem, context)?;
                Ok(Self {
                    field: self.field.clone(),
                    element: elem,
                })
            });
        context.restore(mark);
        result
    }

    /// Evaluates this element under its parent field's selected complex
    /// embedding via [`evaluate_field_element`].
    ///
    /// # Errors
    ///
    /// Returns `Fault(OutsideDomain)` when the parent field has no selected
    /// complex embedding, `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)`.
    pub fn to_complex(&self, context: &mut Context) -> Result<ComplexAlgebraic> {
        evaluate_field_element(&self.field, &self.element, context)
    }

    /// Formats this paired element as a single-line printable ASCII string
    /// `field_element(field(<m>, <k>), <e>)`, where `<m>` is displayed in `"x"`,
    /// `<k>` is the 0-based decimal embedding index, and `<e>` is the canonical
    /// reduced polynomial displayed in `"a"`.
    ///
    /// Every byte is charged via [`Context::charge_output`] before being
    /// appended, so exceeding `max_output_bytes` or `max_work`, or hitting
    /// cancellation or a deadline, fails with no partial output.
    ///
    /// # Errors
    ///
    /// Returns `Fault(OutsideDomain)` when the parent field has no selected
    /// complex embedding, `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)`.
    pub fn format_display(&self, context: &mut Context) -> Result<String> {
        let mark = context.mark();
        let result = self.format_display_inner(context);
        context.restore(mark);
        result
    }

    /// The display text of any stored element: that of
    /// [`format_display`](Self::format_display), with the text of
    /// [`number_field_text`] for the field.
    ///
    /// # Errors
    ///
    /// As [`format_display`](Self::format_display), without
    /// `Fault(OutsideDomain)`.
    pub(crate) fn stored_text(&self, context: &mut Context) -> Result<String> {
        let mark = context.mark();
        let result = self.stored_text_inner(context);
        context.restore(mark);
        result
    }

    fn format_display_inner(&self, context: &mut Context) -> Result<String> {
        if self.field.embedding().is_none() {
            return Err(Error::new(
                FaultKind::OutsideDomain,
                None,
                "field element display requires a selected complex embedding",
            ));
        }
        self.stored_text_inner(context)
    }

    fn stored_text_inner(&self, context: &mut Context) -> Result<String> {
        const PREFIX: &str = "field_element(";
        const SEP: &str = ", ";
        const SUFFIX: &str = ")";

        check_field_element_storage(&self.field, &self.element, context)?;

        let ring_a = PolynomialRing::new(Rationals, "a", context)?;
        let elem_term = ring_a.to_term(self.element.as_polynomial(), context)?;

        let mut out = String::new();
        context.charge_output(PREFIX.len() as u64)?;
        out.push_str(PREFIX);
        let field_text = stored_field_text(&self.field, context)?;
        out.push_str(&field_text);
        context.charge_output(SEP.len() as u64)?;
        out.push_str(SEP);
        let elem_text = elem_term.display(context)?;
        out.push_str(&elem_text);
        context.charge_output(SUFFIX.len() as u64)?;
        out.push_str(SUFFIX);
        Ok(out)
    }
}

impl StorageCost for FieldElement {
    fn storage(&self) -> Storage {
        Storage::new(1, 4)
            .saturating_add(self.field.storage())
            .saturating_add(self.field.measure(&self.element))
    }
}

fn embed_rational(
    map: &RationalEmbedding,
    value: &Rational,
    context: &mut Context,
) -> Result<NumberFieldElement> {
    match map.map(value, context)? {
        MapResult::Mapped(elem) => Ok(elem),
        MapResult::NotInDomain => Err(internal("total rational embedding reported NotInDomain")),
    }
}

fn power_in_field(
    field: &NumberField,
    base: &NumberFieldElement,
    exponent: i64,
    context: &mut Context,
) -> Result<NumberFieldElement> {
    let mag = exponent.unsigned_abs();
    context.check(LimitField::Exponent, mag)?;

    if exponent == 0 {
        return field.one(context);
    }

    let mut cur = if exponent < 0 {
        field.inverse(base, context)?
    } else {
        base.clone()
    };
    let mut acc = field.one(context)?;
    let mut exp = mag;
    while exp > 0 {
        context.charge(1)?;
        if exp & 1 == 1 {
            acc = field.multiply(&acc, &cur, context)?;
        }
        exp >>= 1;
        if exp > 0 {
            cur = field.multiply(&cur, &cur, context)?;
        }
    }
    Ok(acc)
}

fn check_field_element_storage(
    field: &NumberField,
    element: &NumberFieldElement,
    context: &Context,
) -> Result<()> {
    let fs = field.storage();
    let es = field.measure(element);
    let nodes = 1_u64
        .checked_add(fs.nodes)
        .and_then(|n| n.checked_add(es.nodes));
    let bytes = 4_u64
        .checked_add(fs.bytes)
        .and_then(|b| b.checked_add(es.bytes));
    match (nodes, bytes) {
        (Some(n), Some(b)) => context.check_storage(Storage::new(n, b), LimitScope::Value),
        (None, _) => context.check_bound_at(LimitField::Nodes, None, None),
        (Some(n), None) => {
            context.check_storage(Storage::new(n, 0), LimitScope::Value)?;
            context.check_bound_at(LimitField::StorageBytes, None, None)
        }
    }
}
