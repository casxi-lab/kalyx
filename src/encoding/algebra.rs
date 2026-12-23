//! The results of the algebra in one variable.
//!
//! The polynomials of a payload are read by [`read_poly`], which knows what each
//! place asks of its polynomial. The constructors of the library validate the
//! fields again.

use crate::algebra::{
    FACTOR_MAX_PRIMES, Factorization, IrreducibleFactor, SquarefreeDecomposition, SquarefreeFactor,
};
use crate::coefficient::Rationals;
use crate::context::{Storage, StorageCost};
use crate::number::Rational;
use crate::polynomial::{Polynomial, PolynomialRing, ZERO_COST, added_cost};
use crate::{Context, Error, Result};

use super::fields::{AnswerFields, FieldReader, SparseTerms, follows_terms, write_terms};
use super::invalid;
use super::polynomials::check_ascending_degree;
use super::terms::read_name;
use super::writer::Writer;

/// What a place of a payload asks of its polynomial.
#[derive(Clone, Copy)]
pub(super) enum PolynomialForm {
    /// A monic polynomial of at least this degree.
    Monic(u64),
}

impl PolynomialForm {
    /// Whether the polynomial 0 has this form.
    const fn admits_zero(self) -> bool {
        false
    }

    /// Whether a polynomial with this leading term has this form.
    fn admits(self, degree: u64, coefficient: &Rational) -> bool {
        match self {
            Self::Monic(least) => degree >= least && *coefficient == Rational::from(1_i64),
        }
    }
}

/// The factors of a polynomial.
pub(super) struct FactorFields {
    variable: String,
    /// The constant of the product.
    leading: Rational,
    multiplicities: Vec<u64>,
    /// The factor of each multiplicity.
    factors: Vec<SparseTerms>,
}

// ---------------------------------------------------------------------------
// Polynomials

/// Writes the count and the terms of `polynomial`.
pub(super) fn write_poly(
    polynomial: &Polynomial,
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    write_terms(
        polynomial.degrees(),
        polynomial.coefficients(),
        writer,
        context,
    )
}

/// Reads a polynomial of the form `form` in a variable whose name counts
/// `name_length` bytes, and adds its cost: that of each term after its
/// coefficient, or that of 0 after the count. A constant other than 0 adds the
/// bytes of the name, which it writes once although no term has it.
///
/// # Errors
///
/// `Fault(InvalidEncoding)` for terms that no polynomial of this form has;
/// `ResourceLimit` for a field or the cost above its limit; and the request
/// failures of the charges.
pub(super) fn read_poly(
    form: PolynomialForm,
    name_length: u64,
    state: &mut FieldReader<'_>,
    context: &mut Context,
) -> Result<SparseTerms> {
    let count = state.count(context)?;
    if count == 0 {
        if !form.admits_zero() {
            return Err(another_form());
        }
        state.add(ZERO_COST, context)?;
    }
    read_poly_terms(count, form, name_length, state, context)
}

/// Reads the `count` terms of [`read_poly`].
fn read_poly_terms(
    count: usize,
    form: PolynomialForm,
    name_length: u64,
    state: &mut FieldReader<'_>,
    context: &mut Context,
) -> Result<SparseTerms> {
    let mut terms = SparseTerms {
        degrees: Vec::new(),
        coefficients: Vec::new(),
    };
    while terms.degrees.len() < count {
        let degree = state.reader.degree(context)?;
        check_ascending_degree(terms.degrees.last().copied(), degree)?;
        let coefficient = state.reader.coefficient(context)?;
        if terms.degrees.len() + 1 == count && !form.admits(degree, &coefficient) {
            return Err(another_form());
        }
        let joined = follows_terms(false, &terms.degrees);
        let name = if count == 1 && degree == 0 {
            name_length
        } else {
            0
        };
        let cost = added_cost(degree, coefficient.storage(), joined, name_length);
        state.add(cost.saturating_add(Storage::new(0, name)), context)?;
        terms.degrees.push(degree);
        terms.coefficients.push(coefficient);
    }
    Ok(terms)
}

/// The fault of a polynomial that its place does not admit.
fn another_form() -> Error {
    invalid("a polynomial does not have the form of its place")
}

/// The polynomials with these terms in `ring`.
fn polynomials_of(
    ring: &PolynomialRing<Rationals>,
    fields: &[SparseTerms],
    context: &mut Context,
) -> Result<Vec<Polynomial>> {
    let mut polynomials = Vec::with_capacity(fields.len());
    let mut index = 0;
    while index < fields.len() {
        polynomials.push(polynomial_of(ring, &fields[index], context)?);
        index += 1;
    }
    Ok(polynomials)
}

/// The polynomial with these terms in `ring`.
fn polynomial_of(
    ring: &PolynomialRing<Rationals>,
    terms: &SparseTerms,
    context: &mut Context,
) -> Result<Polynomial> {
    ring.sparse_polynomial(&terms.degrees, &terms.coefficients, context)
}

// ---------------------------------------------------------------------------
// Factors

/// The fields of a square-free decomposition.
pub(super) struct SquarefreeFields(FactorFields);

impl AnswerFields for SquarefreeFields {
    type Answer = SquarefreeDecomposition;

    fn write(
        answer: &SquarefreeDecomposition,
        writer: &mut Writer,
        context: &mut Context,
    ) -> Result<()> {
        writer.identifier(answer.variable(), context)?;
        writer.rational(answer.leading(), context)?;
        write_squarefree_factors(answer.factors(), writer, context)
    }

    fn read(state: &mut FieldReader<'_>, context: &mut Context) -> Result<Self> {
        Ok(Self(read_factors(true, state, context)?))
    }

    fn join(&self, context: &mut Context) -> Result<Option<SquarefreeDecomposition>> {
        let ring = PolynomialRing::new(Rationals, &self.0.variable, context)?;
        let factors = polynomials_of(&ring, &self.0.factors, context)?;
        let leading = self.0.leading.clone();
        SquarefreeDecomposition::from_factors(
            &ring,
            leading,
            &self.0.multiplicities,
            factors,
            context,
        )
    }
}

/// Writes the number of `factors` and the multiplicity and the polynomial of
/// each.
fn write_squarefree_factors(
    factors: &[SquarefreeFactor],
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    writer.size(factors.len() as u64, context)?;
    let mut index = 0;
    while index < factors.len() {
        writer.size(factors[index].multiplicity(), context)?;
        write_poly(factors[index].factor(), writer, context)?;
        index += 1;
    }
    Ok(())
}

/// The fields of a factorization.
pub(super) struct FactorizationFields(FactorFields);

impl AnswerFields for FactorizationFields {
    type Answer = Factorization;

    fn write(answer: &Factorization, writer: &mut Writer, context: &mut Context) -> Result<()> {
        writer.identifier(answer.variable(), context)?;
        writer.rational(answer.leading(), context)?;
        write_irreducible_factors(answer.factors(), writer, context)
    }

    fn read(state: &mut FieldReader<'_>, context: &mut Context) -> Result<Self> {
        Ok(Self(read_factors(false, state, context)?))
    }

    fn join(&self, context: &mut Context) -> Result<Option<Factorization>> {
        let ring = PolynomialRing::new(Rationals, &self.0.variable, context)?;
        let factors = polynomials_of(&ring, &self.0.factors, context)?;
        let leading = self.0.leading.clone();
        Factorization::from_factors(
            &ring,
            leading,
            &self.0.multiplicities,
            &factors,
            FACTOR_MAX_PRIMES,
            context,
        )
    }
}

/// Writes the number of `factors` and the multiplicity and the polynomial of
/// each.
fn write_irreducible_factors(
    factors: &[IrreducibleFactor],
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    writer.size(factors.len() as u64, context)?;
    let mut index = 0;
    while index < factors.len() {
        writer.size(factors[index].multiplicity(), context)?;
        write_poly(factors[index].factor(), writer, context)?;
        index += 1;
    }
    Ok(())
}

/// Reads the fields of a factorization, or, when the multiplicities are
/// `ascending`, those of a square-free decomposition. The polynomials count the
/// name of the variable; without a factor it is counted by itself.
fn read_factors(
    ascending: bool,
    state: &mut FieldReader<'_>,
    context: &mut Context,
) -> Result<FactorFields> {
    let variable = read_name(&mut state.reader, context)?;
    let leading = read_leading(state, context)?;
    let count = state.count(context)?;
    check_factor_count(count, &leading)?;
    let length = variable.len() as u64;
    if count == 0 {
        state.add(Storage::new(0, length), context)?;
    }
    let fields = FactorFields {
        variable,
        leading,
        multiplicities: Vec::new(),
        factors: Vec::new(),
    };
    read_factor_entries(count, ascending, length, fields, state, context)
}

/// Reads the constant of a factorization and adds its cost.
pub(super) fn read_leading(state: &mut FieldReader<'_>, context: &mut Context) -> Result<Rational> {
    let leading = state.reader.rational(context)?;
    state.add(leading.storage(), context)?;
    Ok(leading)
}

/// Rejects factors of the polynomial 0, whose constant is 0.
pub(super) fn check_factor_count(count: usize, leading: &Rational) -> Result<()> {
    if count > 0 && leading.is_zero() {
        Err(invalid("a factorization of 0 has a factor"))
    } else {
        Ok(())
    }
}

/// Reads the multiplicity and the polynomial of `count` factors into `fields`.
fn read_factor_entries(
    count: usize,
    ascending: bool,
    name_length: u64,
    mut fields: FactorFields,
    state: &mut FieldReader<'_>,
    context: &mut Context,
) -> Result<FactorFields> {
    let form = PolynomialForm::Monic(1);
    while fields.factors.len() < count {
        let previous = match fields.multiplicities.last() {
            Some(multiplicity) if ascending => *multiplicity,
            Some(_) | None => 0,
        };
        let multiplicity = state.power_above(previous, context)?;
        let factor = read_poly(form, name_length, state, context)?;
        fields.multiplicities.push(multiplicity);
        fields.factors.push(factor);
    }
    Ok(fields)
}
