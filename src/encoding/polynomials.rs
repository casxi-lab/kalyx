//! The erased univariate polynomials.
//!
//! The number of terms is not fixed and the payload has no length, so the
//! reader compares the storage cost with the limits after the ring header and
//! after every term, before it reads the next one. It keeps plain fields: a
//! ring that does not exist, or a reserved name of the variable, ends the
//! decoding only after the last limit, when [`WirePolynomial::join`] gives the
//! fields to the constructors of the library.
//!
//! The encoder compares every field with its limit in the order of the wire in
//! [`check_polynomial`], leaves the storage cost to its caller, and then writes
//! the fields with [`write_polynomial`].

use crate::coefficient::{
    CoefficientRing, Integers, NumberField, NumberFieldElement, PrimeField, PrimeResidue,
    Rationals, ResidueRing,
};
use crate::context::{Storage, StorageCost};
use crate::number::{Integer, Rational};
use crate::polynomial::{Polynomial, PolynomialRing, ZERO_COST, added_cost};
use crate::real_roots::decoded_number_field;
use crate::value::ErasedPolynomial;
use crate::{Context, LimitField, Result};

use super::fields::{
    CostMeter, SparseTerms, add_constant_name, follows_terms, read_field, read_terms,
    write_embedding, write_monic, write_terms,
};
use super::invalid;
use super::payload::{broken, settled};
use super::reader::Reader;
use super::terms::read_name;
use super::writer::Writer;

// The codes of the coefficient rings.
const RATIONALS: u8 = 0x00;
const PRIME_FIELD: u8 = 0x01;
const NUMBER_FIELD: u8 = 0x02;
const INTEGERS: u8 = 0x03;
const RESIDUE_RING: u8 = 0x04;

/// The machine width of the modulus of a prime field in bits.
const PRIME_WIDTH: u64 = u32::BITS as u64;

/// The coefficient ring of a polynomial as its header says it. A ring that was
/// read and that does not exist is `None`.
enum RingHeader {
    Rationals,
    PrimeField(Integer, Option<PrimeField>),
    /// The degree of the field and the field.
    NumberField(u64, Option<NumberField>),
    Integers,
    ResidueRing(Integer),
}

/// The fields of a polynomial as they were read. Only the list of coefficients
/// that fits the ring has items.
pub(super) struct WirePolynomial {
    ring: RingHeader,
    /// The storage cost of all fields.
    pub(super) cost: Storage,
    variable: String,
    /// The degrees, in strictly ascending order.
    degrees: Vec<u64>,
    rationals: Vec<Rational>,
    /// The integers, or the residues between 0 and the modulus.
    integers: Vec<Integer>,
    elements: Vec<SparseTerms>,
}

/// One coefficient of a polynomial that is encoded.
enum CoefficientView<'a> {
    Rational(&'a Rational),
    Residue(u32),
    Integer(&'a Integer),
    /// A residue as an integer, which is written without a sign.
    WideResidue(&'a Integer),
    Element(&'a Polynomial),
}

// ---------------------------------------------------------------------------
// Writing

/// Compares the fields of `polynomial` with their limits in the order in which
/// a receiver reads them, for one work unit per written term, also in a minimal
/// polynomial, whose leading term is not written, and in a coefficient.
///
/// # Errors
///
/// `ResourceLimit` for the first field above its limit, and the request
/// failures of the charges.
pub(super) fn check_polynomial(polynomial: &ErasedPolynomial, context: &mut Context) -> Result<()> {
    match polynomial {
        ErasedPolynomial::Rationals(_, _) | ErasedPolynomial::Integers(_, _) => {}
        ErasedPolynomial::PrimeField(ring, _) => {
            let modulus = Integer::from(u64::from(ring.coefficient_ring().modulus()));
            context.check(LimitField::IntegerBits, modulus.bits())?;
        }
        ErasedPolynomial::ResidueRing(ring, _) => {
            let modulus = ring.coefficient_ring().modulus();
            context.check(LimitField::IntegerBits, modulus.bits())?;
        }
        ErasedPolynomial::NumberField(ring, _) => {
            let field = ring.coefficient_ring();
            let minimal = field.minimal_polynomial();
            context.check(LimitField::Exponent, field.degree())?;
            // The leading coefficient 1 is not written.
            let lower = minimal.degrees().len().saturating_sub(1);
            check_rational_terms(&minimal.degrees()[..lower], minimal.coefficients(), context)?;
            if let Some(index) = field.embedding() {
                context.check(LimitField::Exponent, index)?;
            }
        }
    }
    let length = polynomial.variable().len() as u64;
    context.check(LimitField::InputBytes, length)?;
    check_terms(polynomial, context)
}

/// Compares the degree and the coefficient of each term with their limits.
fn check_terms(polynomial: &ErasedPolynomial, context: &mut Context) -> Result<()> {
    let degrees = polynomial.degrees();
    let mut index = 0;
    while index < degrees.len() {
        context.charge(1)?;
        context.check(LimitField::Exponent, degrees[index])?;
        match coefficient(polynomial, index) {
            CoefficientView::Rational(value) => check_rational(value, context)?,
            CoefficientView::Residue(value) => {
                let bits = u64::from(u32::BITS - value.leading_zeros());
                context.check(LimitField::IntegerBits, bits)?;
            }
            CoefficientView::Integer(value) | CoefficientView::WideResidue(value) => {
                context.check(LimitField::IntegerBits, value.bits())?;
            }
            CoefficientView::Element(element) => {
                check_rational_terms(element.degrees(), element.coefficients(), context)?;
            }
        }
        index += 1;
    }
    Ok(())
}

/// Compares each of `degrees` and the coefficient at the same position with
/// their limits, for one work unit per term: the terms of a polynomial in the
/// generator of a number field, or those of the minimal polynomial of a number.
///
/// # Errors
///
/// `ResourceLimit` for the first one above its limit, and the request failures
/// of the charges.
pub(super) fn check_rational_terms(
    degrees: &[u64],
    coefficients: &[Rational],
    context: &mut Context,
) -> Result<()> {
    let mut index = 0;
    while index < degrees.len() {
        context.charge(1)?;
        context.check(LimitField::Exponent, degrees[index])?;
        check_rational(&coefficients[index], context)?;
        index += 1;
    }
    Ok(())
}

/// Compares the bits of the numerator and of the denominator with their limit.
fn check_rational(value: &Rational, context: &Context) -> Result<()> {
    context.check(LimitField::IntegerBits, value.numerator().bits())?;
    context.check(LimitField::IntegerBits, value.denominator().bits())
}

/// The coefficient of the term at `index`.
fn coefficient(polynomial: &ErasedPolynomial, index: usize) -> CoefficientView<'_> {
    match polynomial {
        ErasedPolynomial::Rationals(_, polynomial) => {
            CoefficientView::Rational(&polynomial.coefficients()[index])
        }
        ErasedPolynomial::PrimeField(_, polynomial) => {
            CoefficientView::Residue(polynomial.coefficients()[index].value())
        }
        ErasedPolynomial::NumberField(_, polynomial) => {
            CoefficientView::Element(polynomial.coefficients()[index].as_polynomial())
        }
        ErasedPolynomial::Integers(_, polynomial) => {
            CoefficientView::Integer(&polynomial.coefficients()[index])
        }
        ErasedPolynomial::ResidueRing(_, polynomial) => {
            CoefficientView::WideResidue(&polynomial.coefficients()[index])
        }
    }
}

/// Writes the ring header, the name of the variable and the terms of
/// `polynomial`, whose fields [`check_polynomial`] compared with their limits.
///
/// # Errors
///
/// As [`Writer::natural`].
pub(super) fn write_polynomial(
    polynomial: &ErasedPolynomial,
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    match polynomial {
        ErasedPolynomial::Rationals(_, _) => writer.byte(RATIONALS, context)?,
        ErasedPolynomial::PrimeField(ring, _) => {
            writer.byte(PRIME_FIELD, context)?;
            writer.size(u64::from(ring.coefficient_ring().modulus()), context)?;
        }
        ErasedPolynomial::NumberField(ring, _) => {
            let field = ring.coefficient_ring();
            let minimal = field.minimal_polynomial();
            writer.byte(NUMBER_FIELD, context)?;
            write_monic(minimal.degrees(), minimal.coefficients(), writer, context)?;
            write_embedding(field.embedding(), writer, context)?;
        }
        ErasedPolynomial::Integers(_, _) => writer.byte(INTEGERS, context)?,
        ErasedPolynomial::ResidueRing(ring, _) => {
            writer.byte(RESIDUE_RING, context)?;
            writer.natural(ring.coefficient_ring().modulus(), context)?;
        }
    }
    writer.identifier(polynomial.variable(), context)?;
    writer.size(polynomial.term_count() as u64, context)?;
    write_pairs(polynomial, writer, context)
}

/// Writes the degree and the coefficient of each term.
fn write_pairs(
    polynomial: &ErasedPolynomial,
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    let degrees = polynomial.degrees();
    let mut index = 0;
    while index < degrees.len() {
        writer.size(degrees[index], context)?;
        match coefficient(polynomial, index) {
            CoefficientView::Rational(value) => writer.rational(value, context)?,
            CoefficientView::Residue(value) => writer.size(u64::from(value), context)?,
            CoefficientView::Integer(value) => writer.integer(value, context)?,
            CoefficientView::WideResidue(value) => writer.natural(value, context)?,
            CoefficientView::Element(element) => {
                write_terms(element.degrees(), element.coefficients(), writer, context)?;
            }
        }
        index += 1;
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Reading

/// Reads the fields of a polynomial, which the caller charged, one unit per
/// byte, and compares its storage cost, with the `held` of what stands around
/// it, with the limits as it grows.
///
/// # Errors
///
/// `Fault(InvalidEncoding)` for fields that no polynomial has whatever the
/// limits are; `ResourceLimit` for a field, the validation of the ring or the
/// storage cost above its limit, at the first one in the order of the wire; and
/// the request failures of the charges.
pub(super) fn read_polynomial(
    held: Storage,
    reader: &mut Reader<'_>,
    context: &mut Context,
) -> Result<WirePolynomial> {
    let mut meter = CostMeter::comparing(held);
    let ring = read_ring(&mut meter, reader, context)?;
    let mut polynomial = WirePolynomial {
        ring,
        cost: Storage::ZERO,
        variable: read_name(reader, context)?,
        degrees: Vec::new(),
        rationals: Vec::new(),
        integers: Vec::new(),
        elements: Vec::new(),
    };
    let count = reader.count(meter.used_nodes(), context)?;
    if count == 0 {
        meter.add(ZERO_COST, context)?;
    }
    polynomial.read_pairs(count, &mut meter, reader, context)?;
    match polynomial.degrees.last() {
        Some(degree) if *degree > 0 => {}
        Some(_) | None => {
            // No term names the variable, whose name is on the wire.
            let length = polynomial.variable.len() as u64;
            meter.add(Storage::new(0, length), context)?;
        }
    }
    polynomial.cost = meter.cost();
    Ok(polynomial)
}

/// Reads the ring header, validates the ring again and adds its cost.
fn read_ring(
    meter: &mut CostMeter,
    reader: &mut Reader<'_>,
    context: &mut Context,
) -> Result<RingHeader> {
    match reader.byte()? {
        RATIONALS => Ok(RingHeader::Rationals),
        PRIME_FIELD => {
            let modulus = reader.bounded_natural(PRIME_WIDTH, context)?;
            if modulus.bits() < 2 {
                return Err(invalid("the modulus of a prime field is below 2"));
            }
            let field = settled(PrimeField::new(small_modulus(&modulus)?, context))?;
            meter.add(modulus_cost(&modulus), context)?;
            Ok(RingHeader::PrimeField(modulus, field))
        }
        NUMBER_FIELD => {
            let mut own = CostMeter::summing(meter.used_nodes());
            let parts = read_field(&mut own, reader, context)?;
            let (minimal, degree) = (&parts.minimal, parts.degree());
            let field = decoded_number_field(
                &minimal.degrees,
                &minimal.coefficients,
                parts.embedding,
                context,
            )?;
            meter.add(own.cost(), context)?;
            Ok(RingHeader::NumberField(degree, field))
        }
        INTEGERS => Ok(RingHeader::Integers),
        RESIDUE_RING => {
            let modulus = reader.natural(context)?;
            if modulus.is_zero() {
                return Err(invalid("the modulus of a residue ring is 0"));
            }
            meter.add(modulus_cost(&modulus), context)?;
            Ok(RingHeader::ResidueRing(modulus))
        }
        _ => Err(invalid("unassigned code of a coefficient ring")),
    }
}

/// The modulus of a prime field, which has at most 32 bits, in a machine word.
fn small_modulus(modulus: &Integer) -> Result<u32> {
    match modulus.magnitude_u64() {
        Some(value) if value <= u64::from(u32::MAX) => Ok(value as u32),
        Some(_) | None => Err(broken("a modulus that is wider than its limit")),
    }
}

/// The storage cost of a modulus, which is also that of a residue.
fn modulus_cost(value: &Integer) -> Storage {
    Storage::new(1, value.bits().saturating_add(4))
}

impl WirePolynomial {
    /// Reads `count` terms and adds the cost of each after its coefficient.
    fn read_pairs(
        &mut self,
        count: usize,
        meter: &mut CostMeter,
        reader: &mut Reader<'_>,
        context: &mut Context,
    ) -> Result<()> {
        let length = self.variable.len() as u64;
        while self.degrees.len() < count {
            let degree = reader.degree(context)?;
            check_ascending_degree(self.degrees.last().copied(), degree)?;
            let joined = follows_terms(false, &self.degrees);
            let coefficient = self.read_coefficient(meter.used_nodes(), reader, context)?;
            meter.add(added_cost(degree, coefficient, joined, length), context)?;
            self.degrees.push(degree);
        }
        Ok(())
    }

    /// Reads a coefficient other than 0 and gives its cost; `used` nodes belong
    /// to the value so far.
    fn read_coefficient(
        &mut self,
        used: u64,
        reader: &mut Reader<'_>,
        context: &mut Context,
    ) -> Result<Storage> {
        match &self.ring {
            RingHeader::Rationals => {
                let value = reader.coefficient(context)?;
                let cost = value.storage();
                self.rationals.push(value);
                Ok(cost)
            }
            RingHeader::PrimeField(modulus, _) | RingHeader::ResidueRing(modulus) => {
                let value = reader.natural(context)?;
                if value.is_zero() || value >= *modulus {
                    return Err(invalid("a residue is not between 0 and the modulus"));
                }
                let cost = modulus_cost(&value);
                self.integers.push(value);
                Ok(cost)
            }
            RingHeader::Integers => {
                let value = reader.integer(context)?;
                if value.is_zero() {
                    return Err(invalid("a coefficient of a polynomial is 0"));
                }
                let cost = Integers.measure(&value);
                self.integers.push(value);
                Ok(cost)
            }
            RingHeader::NumberField(degree, _) => {
                let count = reader.count(used, context)? as u64;
                if count == 0 {
                    return Err(invalid("a coefficient of a polynomial is 0"));
                }
                let mut own = CostMeter::summing(used);
                let element = read_terms(count, *degree, false, &mut own, reader, context)?;
                add_constant_name(&element, &mut own, context)?;
                self.elements.push(element);
                Ok(own.cost())
            }
        }
    }

    /// The polynomial with these fields, or `None` when its ring does not exist
    /// or the name of its variable is reserved.
    ///
    /// # Errors
    ///
    /// The errors of the constructors other than the faults of parts that no
    /// polynomial has.
    pub(super) fn join(&self, context: &mut Context) -> Result<Option<ErasedPolynomial>> {
        settled(self.build(context))
    }

    /// As [`join`](Self::join), with a fault for parts that no polynomial has.
    fn build(&self, context: &mut Context) -> Result<ErasedPolynomial> {
        let (name, degrees) = (&self.variable, &self.degrees);
        match &self.ring {
            RingHeader::Rationals => {
                let ring = PolynomialRing::new(Rationals, name, context)?;
                let polynomial = ring.sparse_polynomial(degrees, &self.rationals, context)?;
                ErasedPolynomial::from_rationals(ring, polynomial, context)
            }
            RingHeader::PrimeField(_, Some(field)) => {
                let ring = PolynomialRing::new(*field, name, context)?;
                let residues = residues(*field, &self.integers, context)?;
                let polynomial = ring.sparse_polynomial(degrees, &residues, context)?;
                ErasedPolynomial::from_prime_field(ring, polynomial, context)
            }
            RingHeader::NumberField(_, Some(field)) => {
                let ring = PolynomialRing::new(field.clone(), name, context)?;
                let elements = elements(field, &self.elements, context)?;
                let polynomial = ring.sparse_polynomial(degrees, &elements, context)?;
                ErasedPolynomial::from_number_field(ring, polynomial, context)
            }
            RingHeader::PrimeField(_, None) | RingHeader::NumberField(_, None) => {
                Err(invalid("the coefficient ring does not exist"))
            }
            RingHeader::Integers => {
                let ring = PolynomialRing::new(Integers, name, context)?;
                let polynomial = ring.sparse_polynomial(degrees, &self.integers, context)?;
                ErasedPolynomial::from_integers(ring, polynomial, context)
            }
            RingHeader::ResidueRing(modulus) => {
                let residues = ResidueRing::new(modulus, context)?;
                let ring = PolynomialRing::new(residues, name, context)?;
                let polynomial = ring.sparse_polynomial(degrees, &self.integers, context)?;
                ErasedPolynomial::from_residue_ring(ring, polynomial, context)
            }
        }
    }
}

/// Rejects a degree that is not above the one before it.
///
/// # Errors
///
/// `Fault(InvalidEncoding)`.
pub(super) fn check_ascending_degree(previous: Option<u64>, degree: u64) -> Result<()> {
    match previous {
        Some(previous) if degree <= previous => {
            Err(invalid("the degrees of a polynomial are not ascending"))
        }
        Some(_) | None => Ok(()),
    }
}

/// The residues of `values`, which are below the modulus of `field`.
fn residues(
    field: PrimeField,
    values: &[Integer],
    context: &mut Context,
) -> Result<Vec<PrimeResidue>> {
    let mut residues = Vec::with_capacity(values.len());
    let mut index = 0;
    while index < values.len() {
        residues.push(field.from_integer(&values[index], context)?);
        index += 1;
    }
    Ok(residues)
}

/// The elements of `field` with these remainders.
fn elements(
    field: &NumberField,
    remainders: &[SparseTerms],
    context: &mut Context,
) -> Result<Vec<NumberFieldElement>> {
    let mut elements = Vec::with_capacity(remainders.len());
    let mut index = 0;
    while index < remainders.len() {
        let SparseTerms {
            degrees,
            coefficients,
        } = &remainders[index];
        elements.push(field.sparse_element(degrees, coefficients, context)?);
        index += 1;
    }
    Ok(elements)
}
