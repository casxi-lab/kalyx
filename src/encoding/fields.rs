//! The fields of a number field and of its elements, and the storage cost of a
//! payload that is compared with the limits while the payload is read.
//!
//! A number field is its monic minimal polynomial, whose leading coefficient is
//! not written, and its optional embedding. An element is its remainder, a
//! polynomial in the generator. The name of the generator is always `a` and is
//! not written; it counts one byte wherever a term names it.

use crate::context::{Storage, StorageCost};
use crate::number::Rational;
use crate::polynomial::{Polynomial, added_cost};
use crate::value::AtomPayload;
use crate::{Context, LimitScope, Result};

use super::invalid;
use super::reader::Reader;
use super::writer::Writer;

/// The bytes of the name of the generator.
const GENERATOR_LENGTH: u64 = 1;

/// The code of a number field without an embedding.
const NO_EMBEDDING: u8 = 0x00;
/// The code before the index of an embedding.
const EMBEDDED: u8 = 0x01;

/// The storage cost of what was read of a payload, which stops at `u64::MAX`.
#[derive(Clone, Copy)]
pub(super) struct CostMeter {
    cost: Storage,
    /// Whether the cost is compared with the limits as it grows; otherwise the
    /// caller adds the sum to another meter.
    compares: bool,
}

impl CostMeter {
    /// A cost that is compared with the limits as it grows.
    pub(super) const fn comparing() -> Self {
        Self {
            cost: Storage::ZERO,
            compares: true,
        }
    }

    /// A cost that is only summed.
    pub(super) const fn summing() -> Self {
        Self {
            cost: Storage::ZERO,
            compares: false,
        }
    }

    /// The cost so far.
    pub(super) const fn cost(&self) -> Storage {
        self.cost
    }

    /// The nodes that a count leaves out of `max_nodes`: those of a cost that is
    /// compared with it.
    pub(super) const fn used_nodes(&self) -> u64 {
        if self.compares { self.cost.nodes } else { 0 }
    }

    /// Adds `cost` and compares the sum, the nodes before the bytes.
    ///
    /// # Errors
    ///
    /// `ResourceLimit` for `max_nodes` or `max_storage_bytes`.
    pub(super) fn add(&mut self, cost: Storage, context: &Context) -> Result<()> {
        self.cost = self.cost.saturating_add(cost);
        if self.compares {
            context.check_storage(self.cost, LimitScope::Value)
        } else {
            Ok(())
        }
    }
}

/// The bytes of a payload from left to right and the storage cost of what was
/// read, for the kinds that hold no term.
pub(super) struct FieldReader<'a> {
    pub(super) reader: Reader<'a>,
    pub(super) meter: CostMeter,
}

impl FieldReader<'_> {
    /// Adds `cost` and checks the sum, the nodes before the bytes.
    ///
    /// # Errors
    ///
    /// As [`CostMeter::add`].
    pub(super) fn add(&mut self, cost: Storage, context: &Context) -> Result<()> {
        self.meter.add(cost, context)
    }

    /// Reads a count of items that each cost at least one node.
    ///
    /// # Errors
    ///
    /// As [`Reader::count`].
    pub(super) fn count(&mut self, context: &Context) -> Result<usize> {
        self.reader.count(self.meter.used_nodes(), context)
    }

    /// Reads a multiplicity or a power, which is above `previous`, and adds its
    /// cost.
    ///
    /// # Errors
    ///
    /// As [`Reader::degree`] and [`CostMeter::add`], and
    /// `Fault(InvalidEncoding)` for a number that is not above `previous`.
    pub(super) fn power_above(&mut self, previous: u64, context: &Context) -> Result<u64> {
        let power = self.reader.degree(context)?;
        if power <= previous {
            return Err(invalid(
                "a multiplicity or a power is 0 or not above the one before it",
            ));
        }
        self.add(Storage::new(1, bit_length(power) + 4), context)?;
        Ok(power)
    }
}

/// The bits of `value`, 0 for 0.
pub(super) fn bit_length(value: u64) -> u64 {
    u64::from(u64::BITS - value.leading_zeros())
}

/// The fields of a payload that holds no term, for one kind of answers: how they
/// are written, how they are read and how they give the answer again.
pub(super) trait AnswerFields: Sized {
    /// The result of the library that has these fields.
    type Answer: AtomPayload;

    /// Writes the fields of `answer` in the order of the wire.
    ///
    /// # Errors
    ///
    /// As [`Writer::natural`], and those of taking `answer` apart.
    fn write(answer: &Self::Answer, writer: &mut Writer, context: &mut Context) -> Result<()>;

    /// Reads the fields. Each one is checked against its limits and conditions,
    /// and then adds its cost.
    ///
    /// # Errors
    ///
    /// `Fault(InvalidEncoding)` for fields that no answer has whatever the limits
    /// are; `ResourceLimit` for a field or the cost above its limit; and the
    /// request failures of the charges.
    fn read(state: &mut FieldReader<'_>, context: &mut Context) -> Result<Self>;

    /// The answer with these fields after they have been validated again, or
    /// `None` when there is none.
    ///
    /// # Errors
    ///
    /// Those of the constructors of the library. A fault other than `Internal`,
    /// such as that of a reserved name, also says that there is none.
    fn join(&self, context: &mut Context) -> Result<Option<Self::Answer>>;
}

/// The terms of a polynomial with rational coefficients as they are on the
/// wire.
#[derive(Clone)]
pub(super) struct SparseTerms {
    /// The degrees, in strictly ascending order.
    pub(super) degrees: Vec<u64>,
    /// The coefficient of each degree, none of them 0.
    pub(super) coefficients: Vec<Rational>,
}

impl SparseTerms {
    /// The terms of `polynomial`.
    pub(super) fn of_polynomial(polynomial: &Polynomial) -> Self {
        Self {
            degrees: polynomial.degrees().to_vec(),
            coefficients: polynomial.coefficients().to_vec(),
        }
    }
}

/// The fields of a number field.
#[derive(Clone)]
pub(super) struct FieldParts {
    /// The minimal polynomial with its leading term, whose coefficient is 1.
    pub(super) minimal: SparseTerms,
    /// The index of the embedding among all roots of the minimal polynomial.
    pub(super) embedding: Option<u64>,
}

impl FieldParts {
    /// The degree of the field.
    pub(super) fn degree(&self) -> u64 {
        match self.minimal.degrees.last() {
            Some(degree) => *degree,
            None => 0,
        }
    }
}

// ---------------------------------------------------------------------------
// Writing

/// Writes the degree and the lower terms of the monic polynomial with these
/// terms, whose last coefficient is the leading 1 and is not written.
///
/// # Errors
///
/// As [`Writer::natural`].
pub(super) fn write_monic(
    degrees: &[u64],
    coefficients: &[Rational],
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    let lower = degrees.len().saturating_sub(1);
    let degree = match degrees.last() {
        Some(degree) => *degree,
        None => 0,
    };
    writer.size(degree, context)?;
    write_terms(&degrees[..lower], coefficients, writer, context)
}

/// Writes the count and the pairs of `degrees` with the coefficients at the
/// same positions.
///
/// # Errors
///
/// As [`Writer::natural`].
pub(super) fn write_terms(
    degrees: &[u64],
    coefficients: &[Rational],
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    writer.size(degrees.len() as u64, context)?;
    let mut index = 0;
    while index < degrees.len() {
        writer.size(degrees[index], context)?;
        writer.rational(&coefficients[index], context)?;
        index += 1;
    }
    Ok(())
}

/// Writes the code of an embedding and its index.
///
/// # Errors
///
/// As [`Writer::natural`].
pub(super) fn write_embedding(
    embedding: Option<u64>,
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    match embedding {
        None => writer.byte(NO_EMBEDDING, context),
        Some(index) => {
            writer.byte(EMBEDDED, context)?;
            writer.size(index, context)
        }
    }
}

// ---------------------------------------------------------------------------
// Reading

/// Reads the fields of a number field and adds the cost of the leading term
/// after the degree, that of each lower term after its pair, and that of the
/// embedding after its index.
///
/// # Errors
///
/// `Fault(InvalidEncoding)` for fields that no number field has whatever the
/// limits are; `ResourceLimit` for a field or the cost above its limit; and the
/// request failures of the charges.
pub(super) fn read_field(
    meter: &mut CostMeter,
    reader: &mut Reader<'_>,
    context: &mut Context,
) -> Result<FieldParts> {
    let degree = read_positive_degree(reader, context)?;
    let leading = Rational::from(1_i64);
    let cost = added_cost(degree, leading.storage(), false, GENERATOR_LENGTH);
    meter.add(cost, context)?;
    let count = reader.count(meter.used_nodes(), context)? as u64;
    let mut minimal = read_terms(count, degree, true, meter, reader, context)?;
    minimal.degrees.push(degree);
    minimal.coefficients.push(leading);
    let embedding = match reader.byte()? {
        NO_EMBEDDING => None,
        EMBEDDED => {
            let index = reader.degree(context)?;
            let bits = u64::from(u64::BITS - index.leading_zeros());
            meter.add(Storage::new(1, bits + 4), context)?;
            Some(index)
        }
        _ => return Err(invalid("unassigned code of an embedding")),
    };
    Ok(FieldParts { minimal, embedding })
}

/// Reads the degree of a minimal polynomial, at least 1.
///
/// # Errors
///
/// As [`Reader::degree`], and `Fault(InvalidEncoding)` for the degree 0.
pub(super) fn read_positive_degree(reader: &mut Reader<'_>, context: &Context) -> Result<u64> {
    let degree = reader.degree(context)?;
    if degree == 0 {
        return Err(invalid("a minimal polynomial has the degree 0"));
    }
    Ok(degree)
}

/// Reads `count` terms of degrees below `degree`, and adds the cost of each
/// after its pair, with that of the addition which joins it to earlier terms;
/// `joined` says that there are some before the first one.
///
/// # Errors
///
/// As [`read_field`].
pub(super) fn read_terms(
    count: u64,
    degree: u64,
    joined: bool,
    meter: &mut CostMeter,
    reader: &mut Reader<'_>,
    context: &mut Context,
) -> Result<SparseTerms> {
    let mut degrees: Vec<u64> = Vec::new();
    let mut coefficients = Vec::new();
    while (degrees.len() as u64) < count {
        let lower = reader.degree(context)?;
        check_lower_degree(degrees.last().copied(), lower, degree)?;
        let coefficient = reader.coefficient(context)?;
        let joined = follows_terms(joined, &degrees);
        let cost = added_cost(lower, coefficient.storage(), joined, GENERATOR_LENGTH);
        meter.add(cost, context)?;
        degrees.push(lower);
        coefficients.push(coefficient);
    }
    Ok(SparseTerms {
        degrees,
        coefficients,
    })
}

/// Whether the next term is joined to earlier ones: to those of `degrees`, or
/// to others that `joined` says there are.
pub(super) fn follows_terms(joined: bool, degrees: &[u64]) -> bool {
    joined || !degrees.is_empty()
}

/// Adds the name of the generator when `element` is a nonzero constant, which
/// names it once although no term does.
///
/// # Errors
///
/// As [`CostMeter::add`].
pub(super) fn add_constant_name(
    element: &SparseTerms,
    meter: &mut CostMeter,
    context: &Context,
) -> Result<()> {
    match element.degrees.last() {
        Some(0) => meter.add(Storage::new(0, GENERATOR_LENGTH), context),
        Some(_) | None => Ok(()),
    }
}

/// Rejects a degree that is not above the one before it and below the degree of
/// the polynomial.
fn check_lower_degree(previous: Option<u64>, lower: u64, degree: u64) -> Result<()> {
    match previous {
        Some(previous) if lower <= previous => Err(invalid("degrees are not strictly ascending")),
        _ if lower >= degree => Err(invalid("a lower degree is not below the degree")),
        _ => Ok(()),
    }
}
