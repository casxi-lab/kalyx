//! The multivariate results: polynomials, divisions and factorizations in
//! several variables, and the rings themselves.
//!
//! Every payload begins with the fields of the ring: the names of the variables
//! and the monomial order, both a part of the value. A term is read as the pairs
//! of its variables and exponents. The library holds one exponent for each
//! variable of the ring, so the reader charges one unit for each of them before
//! it allocates this form.

use std::cmp::Ordering;

use crate::algebra::{
    FACTOR_MAX_PRIMES, MultivariateDivision, MultivariateFactor, MultivariateFactorization,
};
use crate::coefficient::Rationals;
use crate::command::MultivariatePolynomialAnswer;
use crate::context::{Storage, StorageCost};
use crate::multivariate::{
    ADDITION_COST, EXPONENT_WIDTH, MonomialOrder, MultivariatePolynomial, MultivariateRing,
    ZERO_COST, power_cost,
};
use crate::number::Rational;
use crate::{Context, Error, LimitField, Result};

use super::algebra::{check_factor_count, read_leading};
use super::fields::{AnswerFields, FieldReader};
use super::invalid;
use super::terms::{read_name, write_names};
use super::writer::Writer;

const LEX: u8 = 0x00;
const GRADED_LEX: u8 = 0x01;
const GRADED_REVERSE_LEX: u8 = 0x02;
/// The code before the number of variables in the first block.
const BLOCK: u8 = 0x03;

/// The fields of a ring.
pub(super) struct RingFields {
    names: Vec<String>,
    /// The bytes of all names.
    name_bytes: u64,
    order: MonomialOrder,
}

/// The terms of a polynomial in several variables, the monomials in strictly
/// ascending order of the ring.
struct FlatTerms {
    /// One exponent for each variable of the ring.
    monomials: Vec<Vec<u32>>,
    /// The coefficient of each monomial, none of them 0.
    coefficients: Vec<Rational>,
}

// ---------------------------------------------------------------------------
// Rings

impl AnswerFields for RingFields {
    type Answer = MultivariateRing<Rationals>;

    fn write(
        answer: &MultivariateRing<Rationals>,
        writer: &mut Writer,
        context: &mut Context,
    ) -> Result<()> {
        let names = answer.variables();
        writer.size(names.len() as u64, context)?;
        write_names(names, writer, context)?;
        match answer.order() {
            MonomialOrder::Lex => writer.byte(LEX, context),
            MonomialOrder::GradedLex => writer.byte(GRADED_LEX, context),
            MonomialOrder::GradedReverseLex => writer.byte(GRADED_REVERSE_LEX, context),
            MonomialOrder::Block { first } => {
                writer.byte(BLOCK, context)?;
                writer.size(first as u64, context)
            }
        }
    }

    /// A ring that is the whole value costs a node besides its names.
    fn read(state: &mut FieldReader<'_>, context: &mut Context) -> Result<Self> {
        let ring = read_ring(state, context)?;
        state.add(Storage::new(1, 1), context)?;
        Ok(ring)
    }

    fn join(&self, context: &mut Context) -> Result<Option<MultivariateRing<Rationals>>> {
        Ok(Some(join_ring(self, context)?))
    }
}

/// Reads the fields of the ring at the start of a payload and adds the cost of
/// each name.
fn read_ring(state: &mut FieldReader<'_>, context: &mut Context) -> Result<RingFields> {
    let count = state.count(context)?;
    let names = read_ring_names(count, state, context)?;
    Ok(RingFields {
        names,
        // Nothing but the names was read so far.
        name_bytes: state.meter.cost().bytes,
        order: read_order(count, state, context)?,
    })
}

/// Reads `count` names in the order of the variables.
fn read_ring_names(
    count: usize,
    state: &mut FieldReader<'_>,
    context: &mut Context,
) -> Result<Vec<String>> {
    let mut names = Vec::new();
    while names.len() < count {
        let name = read_name(&mut state.reader, context)?;
        state.add(Storage::new(1, name.len() as u64), context)?;
        names.push(name);
    }
    Ok(names)
}

/// Reads the order of a ring in `variables` variables.
fn read_order(
    variables: usize,
    state: &mut FieldReader<'_>,
    context: &Context,
) -> Result<MonomialOrder> {
    match state.reader.byte()? {
        LEX => Ok(MonomialOrder::Lex),
        GRADED_LEX => Ok(MonomialOrder::GradedLex),
        GRADED_REVERSE_LEX => Ok(MonomialOrder::GradedReverseLex),
        BLOCK => {
            let first = state.reader.size(LimitField::Nodes, context)?;
            if first <= variables as u64 {
                Ok(MonomialOrder::block(first as usize))
            } else {
                Err(invalid("the first block has more variables than the ring"))
            }
        }
        _ => Err(invalid("unassigned code of a monomial order")),
    }
}

/// The ring with these fields. A reserved name and one that occurs twice are
/// faults of its constructor.
fn join_ring(fields: &RingFields, context: &mut Context) -> Result<MultivariateRing<Rationals>> {
    let names = borrowed_names(&fields.names);
    MultivariateRing::new(Rationals, &names, fields.order, context)
}

/// `names` as slices.
fn borrowed_names(names: &[String]) -> Vec<&str> {
    let mut borrowed = Vec::with_capacity(names.len());
    let mut index = 0;
    while index < names.len() {
        borrowed.push(names[index].as_str());
        index += 1;
    }
    borrowed
}

// ---------------------------------------------------------------------------
// Polynomials

/// Writes the number of the terms of `polynomial` and each term in ascending
/// order: its pairs and its coefficient.
fn write_flat_poly(
    polynomial: &MultivariatePolynomial<Rationals>,
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    let (monomials, coefficients) = (polynomial.monomials(), polynomial.coefficients());
    writer.size(monomials.len() as u64, context)?;
    let mut index = 0;
    while index < monomials.len() {
        write_monomial(&monomials[index], writer, context)?;
        writer.rational(&coefficients[index], context)?;
        index += 1;
    }
    Ok(())
}

/// Writes the number of the variables of a monomial and each of them with its
/// exponent, for one unit for each variable of the ring.
fn write_monomial(powers: &[u32], writer: &mut Writer, context: &mut Context) -> Result<()> {
    context.charge(powers.len() as u64)?;
    writer.size(occurring_variables(powers), context)?;
    let mut index = 0;
    while index < powers.len() {
        if powers[index] > 0 {
            writer.size(index as u64, context)?;
            writer.size(u64::from(powers[index]), context)?;
        }
        index += 1;
    }
    Ok(())
}

/// The number of exponents other than 0.
fn occurring_variables(powers: &[u32]) -> u64 {
    let mut count = 0;
    let mut index = 0;
    while index < powers.len() {
        if powers[index] > 0 {
            count += 1;
        }
        index += 1;
    }
    count
}

/// Reads a polynomial in the variables of `ring` and adds its cost: that of
/// each term after its coefficient, or that of 0 after the count. A polynomial
/// that `is_factor` is monic and of total degree at least 1.
fn read_flat_poly(
    is_factor: bool,
    ring: &RingFields,
    state: &mut FieldReader<'_>,
    context: &mut Context,
) -> Result<FlatTerms> {
    let count = state.count(context)?;
    if count == 0 {
        if is_factor {
            return Err(no_factor());
        }
        state.add(ZERO_COST, context)?;
    }
    read_flat_terms(count, is_factor, ring, state, context)
}

/// Reads the `count` terms of [`read_flat_poly`].
fn read_flat_terms(
    count: usize,
    is_factor: bool,
    ring: &RingFields,
    state: &mut FieldReader<'_>,
    context: &mut Context,
) -> Result<FlatTerms> {
    let mut terms = FlatTerms {
        monomials: Vec::new(),
        coefficients: Vec::new(),
    };
    let mut total_degree = 0;
    while terms.monomials.len() < count {
        let (powers, degree) = read_monomial(terms.monomials.last(), ring, state, context)?;
        if degree > total_degree {
            total_degree = degree;
        }
        let coefficient = state.reader.coefficient(context)?;
        let is_last = terms.monomials.len() + 1 == count;
        if is_factor && is_last && !is_monic(total_degree, &coefficient) {
            return Err(no_factor());
        }
        let mut cost = coefficient.storage();
        if !terms.monomials.is_empty() {
            cost = cost.saturating_add(ADDITION_COST);
        }
        if count == 1 && degree == 0 {
            // A constant writes every name once although no term has it.
            cost = cost.saturating_add(Storage::new(0, ring.name_bytes));
        }
        state.add(cost, context)?;
        terms.monomials.push(powers);
        terms.coefficients.push(coefficient);
    }
    Ok(terms)
}

/// Whether a polynomial of this total degree and with this leading coefficient
/// is monic and not a constant.
fn is_monic(total_degree: u64, leading: &Rational) -> bool {
    total_degree > 0 && *leading == Rational::from(1_i64)
}

/// The fault of a polynomial that is no factor.
fn no_factor() -> Error {
    invalid("a factor is not monic or has the total degree 0")
}

/// Reads the monomial of a term, above `previous`, and adds what each of its
/// pairs costs; gives its exponents and its total degree.
fn read_monomial(
    previous: Option<&Vec<u32>>,
    ring: &RingFields,
    state: &mut FieldReader<'_>,
    context: &mut Context,
) -> Result<(Vec<u32>, u64)> {
    let count = state.count(context)?;
    context.charge(ring.names.len() as u64)?;
    let mut powers = vec![0; ring.names.len()];
    if count == 0 {
        check_ascending_monomial(previous, &powers, ring.order)?;
    }
    let degree = read_pairs(count, previous, &mut powers, ring, state, context)?;
    Ok((powers, degree))
}

/// Reads `count` pairs into `powers`, each the index of a variable and its
/// exponent; gives the total degree.
fn read_pairs(
    count: usize,
    previous: Option<&Vec<u32>>,
    powers: &mut [u32],
    ring: &RingFields,
    state: &mut FieldReader<'_>,
    context: &mut Context,
) -> Result<u64> {
    let mut total_degree = 0;
    let mut least = 0;
    let mut pairs = 0;
    while pairs < count {
        let index = state.reader.size(LimitField::Nodes, context)?;
        if index < least || index >= powers.len() as u64 {
            return Err(invalid(
                "an index of a variable is not ascending or names none",
            ));
        }
        let position = index as usize;
        let field = LimitField::Exponent;
        let exponent = state.reader.bounded_size(field, EXPONENT_WIDTH, context)?;
        // Both numbers are below $2^{32}$.
        total_degree += exponent;
        context.check_width_at(field, EXPONENT_WIDTH, Some(total_degree), None)?;
        if exponent == 0 {
            return Err(invalid("an exponent of a monomial is 0"));
        }
        powers[position] = exponent as u32;
        pairs += 1;
        if pairs == count {
            check_ascending_monomial(previous, powers, ring.order)?;
        }
        let length = ring.names[position].len() as u64;
        state.add(power_cost(length, exponent), context)?;
        least = index + 1;
    }
    Ok(total_degree)
}

/// Rejects a monomial that is not above the one before it.
fn check_ascending_monomial(
    previous: Option<&Vec<u32>>,
    powers: &[u32],
    order: MonomialOrder,
) -> Result<()> {
    match previous {
        Some(previous) if order.compare_exponents(previous, powers) != Ordering::Less => {
            Err(invalid("the monomials of a polynomial are not ascending"))
        }
        Some(_) | None => Ok(()),
    }
}

/// The polynomials with these terms in `ring`.
fn flat_polynomials_of(
    ring: &MultivariateRing<Rationals>,
    fields: &[FlatTerms],
    context: &mut Context,
) -> Result<Vec<MultivariatePolynomial<Rationals>>> {
    let mut polynomials = Vec::with_capacity(fields.len());
    let mut index = 0;
    while index < fields.len() {
        polynomials.push(flat_polynomial_of(ring, &fields[index], context)?);
        index += 1;
    }
    Ok(polynomials)
}

/// The polynomial with these terms in `ring`.
fn flat_polynomial_of(
    ring: &MultivariateRing<Rationals>,
    fields: &FlatTerms,
    context: &mut Context,
) -> Result<MultivariatePolynomial<Rationals>> {
    let terms = borrowed_terms(fields);
    ring.from_terms(&terms, context)
}

/// Each monomial of `fields` with its coefficient.
fn borrowed_terms(fields: &FlatTerms) -> Vec<(&[u32], Rational)> {
    let mut terms = Vec::with_capacity(fields.monomials.len());
    let mut index = 0;
    while index < fields.monomials.len() {
        let powers = fields.monomials[index].as_slice();
        terms.push((powers, fields.coefficients[index].clone()));
        index += 1;
    }
    terms
}

/// The fields of a polynomial with its ring.
pub(super) struct FlatPolynomialFields {
    ring: RingFields,
    polynomial: FlatTerms,
}

impl AnswerFields for FlatPolynomialFields {
    type Answer = MultivariatePolynomialAnswer;

    fn write(
        answer: &MultivariatePolynomialAnswer,
        writer: &mut Writer,
        context: &mut Context,
    ) -> Result<()> {
        RingFields::write(answer.ring(), writer, context)?;
        write_flat_poly(answer.polynomial(), writer, context)
    }

    fn read(state: &mut FieldReader<'_>, context: &mut Context) -> Result<Self> {
        let ring = read_ring(state, context)?;
        Ok(Self {
            polynomial: read_flat_poly(false, &ring, state, context)?,
            ring,
        })
    }

    fn join(&self, context: &mut Context) -> Result<Option<MultivariatePolynomialAnswer>> {
        let ring = join_ring(&self.ring, context)?;
        let polynomial = flat_polynomial_of(&ring, &self.polynomial, context)?;
        Ok(Some(MultivariatePolynomialAnswer::new(ring, polynomial)))
    }
}

// ---------------------------------------------------------------------------
// Divisions

/// The fields of a division in several variables. Whether a term of the
/// remainder is divisible by the leading monomial of a divisor does not follow
/// from them.
pub(super) struct DivisionFields {
    ring: RingFields,
    /// The quotients in the order of the divisors.
    quotients: Vec<FlatTerms>,
    remainder: FlatTerms,
}

impl AnswerFields for DivisionFields {
    type Answer = MultivariateDivision;

    fn write(
        answer: &MultivariateDivision,
        writer: &mut Writer,
        context: &mut Context,
    ) -> Result<()> {
        RingFields::write(answer.ring(), writer, context)?;
        write_quotients(answer.quotients(), writer, context)?;
        write_flat_poly(answer.remainder(), writer, context)
    }

    fn read(state: &mut FieldReader<'_>, context: &mut Context) -> Result<Self> {
        let ring = read_ring(state, context)?;
        let count = state.count(context)?;
        Ok(Self {
            quotients: read_quotients(count, &ring, state, context)?,
            remainder: read_flat_poly(false, &ring, state, context)?,
            ring,
        })
    }

    fn join(&self, context: &mut Context) -> Result<Option<MultivariateDivision>> {
        let ring = join_ring(&self.ring, context)?;
        let quotients = flat_polynomials_of(&ring, &self.quotients, context)?;
        let remainder = flat_polynomial_of(&ring, &self.remainder, context)?;
        let division = MultivariateDivision::from_parts(ring, quotients, remainder);
        Ok(Some(division))
    }
}

/// Writes the number of `quotients` and each of them.
fn write_quotients(
    quotients: &[MultivariatePolynomial<Rationals>],
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    writer.size(quotients.len() as u64, context)?;
    let mut index = 0;
    while index < quotients.len() {
        write_flat_poly(&quotients[index], writer, context)?;
        index += 1;
    }
    Ok(())
}

/// Reads `count` quotients.
fn read_quotients(
    count: usize,
    ring: &RingFields,
    state: &mut FieldReader<'_>,
    context: &mut Context,
) -> Result<Vec<FlatTerms>> {
    let mut quotients = Vec::new();
    while quotients.len() < count {
        quotients.push(read_flat_poly(false, ring, state, context)?);
    }
    Ok(quotients)
}

// ---------------------------------------------------------------------------
// Factorizations

/// The fields of a factorization in several variables.
pub(super) struct FlatFactorFields {
    ring: RingFields,
    leading: Rational,
    multiplicities: Vec<u64>,
    /// The factor of each multiplicity.
    factors: Vec<FlatTerms>,
}

impl AnswerFields for FlatFactorFields {
    type Answer = MultivariateFactorization;

    fn write(
        answer: &MultivariateFactorization,
        writer: &mut Writer,
        context: &mut Context,
    ) -> Result<()> {
        RingFields::write(answer.ring(), writer, context)?;
        writer.rational(answer.leading(), context)?;
        write_flat_factors(answer.factors(), writer, context)
    }

    fn read(state: &mut FieldReader<'_>, context: &mut Context) -> Result<Self> {
        let ring = read_ring(state, context)?;
        let leading = read_leading(state, context)?;
        let count = state.count(context)?;
        check_factor_count(count, &leading)?;
        let fields = Self {
            ring,
            leading,
            multiplicities: Vec::new(),
            factors: Vec::new(),
        };
        read_flat_factors(count, fields, state, context)
    }

    fn join(&self, context: &mut Context) -> Result<Option<MultivariateFactorization>> {
        let ring = join_ring(&self.ring, context)?;
        let factors = flat_polynomials_of(&ring, &self.factors, context)?;
        let leading = self.leading.clone();
        MultivariateFactorization::from_factors(
            ring,
            leading,
            &self.multiplicities,
            factors,
            FACTOR_MAX_PRIMES,
            context,
        )
    }
}

/// Writes the number of `factors` and the multiplicity and the polynomial of
/// each.
fn write_flat_factors(
    factors: &[MultivariateFactor],
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    writer.size(factors.len() as u64, context)?;
    let mut index = 0;
    while index < factors.len() {
        writer.size(factors[index].multiplicity(), context)?;
        write_flat_poly(factors[index].factor(), writer, context)?;
        index += 1;
    }
    Ok(())
}

/// Reads the multiplicity and the polynomial of `count` factors into `fields`.
fn read_flat_factors(
    count: usize,
    mut fields: FlatFactorFields,
    state: &mut FieldReader<'_>,
    context: &mut Context,
) -> Result<FlatFactorFields> {
    while fields.factors.len() < count {
        let multiplicity = state.power_above(0, context)?;
        let factor = read_flat_poly(true, &fields.ring, state, context)?;
        fields.multiplicities.push(multiplicity);
        fields.factors.push(factor);
    }
    Ok(fields)
}
