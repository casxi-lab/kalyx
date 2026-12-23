//! The nodes of terms on the wire.
//!
//! A node is its shape byte, which is the wire tag of the kind that has this
//! shape, its own data, and its child nodes. [`write_term`] walks a term with a
//! stack of its own, and [`read_part`] reads the own data of one node; the
//! reader of a payload keeps the open nodes. The layouts and the codes are in
//! the component contract, `docs/components/encoding/contract.md`.

use std::str::FromStr;

use crate::assumptions::Property;
use crate::context::Storage;
use crate::number::Rational;
use crate::real_roots::RootIdentity;
use crate::term::{CondShape, EXPONENT_WIDTH, NamedConstant, Relation, Term, TermPart};
use crate::{Context, LimitField, Result};

use super::invalid;
use super::reader::Reader;
use super::writer::Writer;

// The shape bytes, each the wire tag of the kind that has this shape.
pub(super) const NUMBER_SHAPE: u8 = 0x17;
pub(super) const NAMED_SHAPE: u8 = 0x18;
pub(super) const REAL_ROOT_SHAPE: u8 = 0x19;
pub(super) const COMPLEX_ROOT_SHAPE: u8 = 0x1A;
pub(super) const SYMBOL_SHAPE: u8 = 0x1B;
pub(super) const CALL_SHAPE: u8 = 0x1C;
pub(super) const PIECEWISE_SHAPE: u8 = 0x1D;
pub(super) const FORMAL_SHAPE: u8 = 0x1E;
pub(super) const POWER_SHAPE: u8 = 0x1F;
pub(super) const PRODUCT_SHAPE: u8 = 0x20;
pub(super) const SUM_SHAPE: u8 = 0x21;
pub(super) const CONDITION_SHAPE: u8 = 0x22;

/// The shape byte of a node with this own data.
pub(super) const fn shape_byte(part: &TermPart) -> u8 {
    match part {
        TermPart::Number(_) => NUMBER_SHAPE,
        TermPart::Named(_) => NAMED_SHAPE,
        TermPart::RealRoot(_) => REAL_ROOT_SHAPE,
        TermPart::ComplexRoot(_) => COMPLEX_ROOT_SHAPE,
        TermPart::Symbol(_) => SYMBOL_SHAPE,
        TermPart::Call(_, _) => CALL_SHAPE,
        TermPart::Piecewise => PIECEWISE_SHAPE,
        TermPart::Derivative(_, _) | TermPart::Substitute(_) => FORMAL_SHAPE,
        TermPart::Power(_) => POWER_SHAPE,
        TermPart::Product(_, _) => PRODUCT_SHAPE,
        TermPart::Sum(_, _) => SUM_SHAPE,
        TermPart::Condition(_, _) => CONDITION_SHAPE,
    }
}

// ---------------------------------------------------------------------------
// Writing

/// Writes `term`, node by node in the order of the wire, for one work unit per
/// node besides the charges of its numbers.
///
/// # Errors
///
/// As [`Writer::natural`].
pub(super) fn write_term(term: Term, writer: &mut Writer, context: &mut Context) -> Result<()> {
    write_nodes(vec![term], writer, context)
}

/// Writes `term` as [`write_term`] does but without its shape byte; `false`,
/// with nothing written, when its shape is not `shape`.
pub(super) fn write_shape(
    shape: u8,
    term: &Term,
    writer: &mut Writer,
    context: &mut Context,
) -> Result<bool> {
    let (part, children) = TermPart::split(term)?;
    if shape_byte(&part) != shape {
        return Ok(false);
    }
    context.charge(1)?;
    write_part(&part, writer, context)?;
    write_nodes(reversed(children), writer, context)?;
    Ok(true)
}

/// Writes the terms of `pending`, the last one first.
fn write_nodes(mut pending: Vec<Term>, writer: &mut Writer, context: &mut Context) -> Result<()> {
    while let Some(term) = pending.pop() {
        context.charge(1)?;
        let (part, children) = TermPart::split(&term)?;
        writer.byte(shape_byte(&part), context)?;
        write_part(&part, writer, context)?;
        pending.append(&mut reversed(children));
    }
    Ok(())
}

/// `terms` in reverse order.
fn reversed(mut terms: Vec<Term>) -> Vec<Term> {
    terms.reverse();
    terms
}

/// Writes the own data of a node.
fn write_part(part: &TermPart, writer: &mut Writer, context: &mut Context) -> Result<()> {
    match part {
        TermPart::Number(value) => writer.rational(value, context),
        TermPart::Named(constant) => writer.byte(constant_code(*constant), context),
        TermPart::RealRoot(root) | TermPart::ComplexRoot(root) => {
            write_identity(root, writer, context)
        }
        TermPart::Symbol(name) => writer.identifier(name, context),
        TermPart::Call(name, arguments) => {
            writer.identifier(name, context)?;
            writer.size(*arguments as u64, context)
        }
        TermPart::Piecewise => Ok(()),
        TermPart::Derivative(variable, order) => {
            writer.byte(DERIVATIVE_HEAD, context)?;
            writer.identifier(variable, context)?;
            writer.size(*order, context)
        }
        TermPart::Substitute(names) => {
            writer.byte(SUBSTITUTE_HEAD, context)?;
            writer.size(names.len() as u64, context)?;
            write_names(names, writer, context)
        }
        TermPart::Power(exponent) => writer.exponent(*exponent, context),
        TermPart::Product(coefficient, factors) => {
            writer.rational(coefficient, context)?;
            writer.size(*factors as u64, context)
        }
        TermPart::Sum(constant, coefficients) => {
            writer.rational(constant, context)?;
            writer.size(coefficients.len() as u64, context)?;
            write_rationals(coefficients, writer, context)
        }
        TermPart::Condition(shape, operands) => write_condition(shape, *operands, writer, context),
    }
}

/// Writes `names`, each as an identifier.
fn write_names(names: &[String], writer: &mut Writer, context: &mut Context) -> Result<()> {
    let mut index = 0;
    while index < names.len() {
        writer.identifier(&names[index], context)?;
        index += 1;
    }
    Ok(())
}

/// Writes `values`, each as a fraction.
fn write_rationals(values: &[Rational], writer: &mut Writer, context: &mut Context) -> Result<()> {
    let mut index = 0;
    while index < values.len() {
        writer.rational(&values[index], context)?;
        index += 1;
    }
    Ok(())
}

/// Writes the form of a condition and what the form declares.
fn write_condition(
    shape: &CondShape,
    operands: usize,
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    match shape {
        CondShape::Truth(false) => writer.byte(FALSE_FORM, context),
        CondShape::Truth(true) => writer.byte(TRUE_FORM, context),
        CondShape::Comparison(relation) => {
            writer.byte(COMPARISON_FORM, context)?;
            writer.byte(relation_code(*relation), context)
        }
        CondShape::Predicate(name) => {
            writer.byte(PROPERTY_FORM, context)?;
            writer.byte(property_code(Property::from_str(name)?), context)
        }
        CondShape::Defined => writer.byte(DEFINED_FORM, context),
        CondShape::Not => writer.byte(NOT_FORM, context),
        CondShape::And => {
            writer.byte(AND_FORM, context)?;
            writer.size(operands as u64, context)
        }
        CondShape::Or => {
            writer.byte(OR_FORM, context)?;
            writer.size(operands as u64, context)
        }
    }
}

/// Writes the degree, the nonzero lower coefficients and the index.
pub(super) fn write_identity(
    root: &RootIdentity,
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    // The last coefficient is the leading 1, which is not written.
    let lower = root.degrees.len().saturating_sub(1);
    writer.size(root.degree(), context)?;
    writer.size(lower as u64, context)?;
    let mut position = 0;
    while position < lower {
        writer.size(root.degrees[position], context)?;
        writer.rational(&root.coefficients[position], context)?;
        position += 1;
    }
    writer.size(root.index, context)
}

// ---------------------------------------------------------------------------
// Reading

/// Reads the own data of a node of the shape `shape`, whose shape byte has been
/// read; `cost` is the cost of the payload so far, which bounds the count of
/// its child nodes.
///
/// # Errors
///
/// `Fault(InvalidEncoding)` for a byte that is no shape and for data that no
/// node has whatever the limits are; `ResourceLimit` for a field above its
/// limit.
pub(super) fn read_part(
    shape: u8,
    cost: Storage,
    reader: &mut Reader<'_>,
    context: &mut Context,
) -> Result<TermPart> {
    match shape {
        NUMBER_SHAPE => Ok(TermPart::Number(reader.rational(context)?)),
        NAMED_SHAPE => Ok(TermPart::Named(constant_from_code(reader.byte()?)?)),
        REAL_ROOT_SHAPE => Ok(TermPart::RealRoot(read_identity(true, reader, context)?)),
        COMPLEX_ROOT_SHAPE => Ok(TermPart::ComplexRoot(read_identity(true, reader, context)?)),
        SYMBOL_SHAPE => Ok(TermPart::Symbol(read_name(reader, context)?)),
        CALL_SHAPE => {
            let name = read_name(reader, context)?;
            let arguments = read_count(1, cost, reader, context)?;
            Ok(TermPart::Call(name, arguments))
        }
        PIECEWISE_SHAPE => Ok(TermPart::Piecewise),
        FORMAL_SHAPE => match reader.byte()? {
            DERIVATIVE_HEAD => read_derivative(reader, context),
            SUBSTITUTE_HEAD => {
                let count = read_count(1, cost, reader, context)?;
                Ok(TermPart::Substitute(read_names(count, reader, context)?))
            }
            _ => Err(invalid("unassigned code of a formal call")),
        },
        POWER_SHAPE => Ok(TermPart::Power(reader.exponent(EXPONENT_WIDTH, context)?)),
        PRODUCT_SHAPE => {
            let coefficient = reader.rational(context)?;
            let factors = read_count(1, cost, reader, context)?;
            Ok(TermPart::Product(coefficient, factors))
        }
        SUM_SHAPE => {
            let constant = reader.rational(context)?;
            let count = read_count(1, cost, reader, context)?;
            Ok(TermPart::Sum(
                constant,
                read_rationals(count, reader, context)?,
            ))
        }
        CONDITION_SHAPE => read_condition(cost, reader, context),
        _ => Err(invalid("a byte that is no shape of a term")),
    }
}

/// An identifier as an owned name.
pub(super) fn read_name(reader: &mut Reader<'_>, context: &Context) -> Result<String> {
    Ok(String::from(reader.identifier(context)?))
}

/// The number of child nodes, or of names or coefficients that each go with
/// one: at least `least` and at most the nodes that `max_nodes` leaves.
fn read_count(
    least: usize,
    cost: Storage,
    reader: &mut Reader<'_>,
    context: &Context,
) -> Result<usize> {
    let count = reader.count(cost.nodes, context)?;
    if count < least {
        return Err(invalid("a term has too few children for its shape"));
    }
    Ok(count)
}

/// The variable and the order of a `derivative`. The order is a number node of
/// the term, so `max_integer_bits` limits its bits too.
fn read_derivative(reader: &mut Reader<'_>, context: &Context) -> Result<TermPart> {
    let variable = read_name(reader, context)?;
    let order = reader.bounded_size(LimitField::Exponent, EXPONENT_WIDTH, context)?;
    context.check(
        LimitField::IntegerBits,
        u64::from(u64::BITS - order.leading_zeros()),
    )?;
    if order == 0 {
        return Err(invalid("the order of a derivative is 0"));
    }
    Ok(TermPart::Derivative(variable, order))
}

/// `count` names in strictly ascending order.
fn read_names(count: usize, reader: &mut Reader<'_>, context: &Context) -> Result<Vec<String>> {
    let mut names: Vec<String> = Vec::new();
    while names.len() < count {
        let name = read_name(reader, context)?;
        if let Some(previous) = names.last() {
            check_ascending_name(previous, &name)?;
        }
        names.push(name);
    }
    Ok(names)
}

/// Rejects a name that is not above the one before it.
pub(super) fn check_ascending_name(previous: &str, name: &str) -> Result<()> {
    if previous < name {
        Ok(())
    } else {
        Err(invalid("names are not in strictly ascending order"))
    }
}

/// `count` fractions.
fn read_rationals(
    count: usize,
    reader: &mut Reader<'_>,
    context: &mut Context,
) -> Result<Vec<Rational>> {
    let mut values = Vec::new();
    while values.len() < count {
        values.push(reader.rational(context)?);
    }
    Ok(values)
}

/// The form of a condition and what the form declares.
fn read_condition(
    cost: Storage,
    reader: &mut Reader<'_>,
    context: &mut Context,
) -> Result<TermPart> {
    let form = reader.byte()?;
    let shape = match form {
        FALSE_FORM => CondShape::Truth(false),
        TRUE_FORM => CondShape::Truth(true),
        COMPARISON_FORM => CondShape::Comparison(relation_from_code(reader.byte()?)?),
        PROPERTY_FORM => {
            let property = property_from_code(reader.byte()?)?;
            CondShape::Predicate(String::from(property.as_str()))
        }
        DEFINED_FORM => CondShape::Defined,
        NOT_FORM => CondShape::Not,
        AND_FORM => CondShape::And,
        OR_FORM => CondShape::Or,
        _ => return Err(invalid("unassigned code of a condition")),
    };
    let operands = match form {
        AND_FORM | OR_FORM => read_count(2, cost, reader, context)?,
        _ => 0,
    };
    Ok(TermPart::Condition(shape, operands))
}

/// The fields of an algebraic number or constant. A constant holds every
/// coefficient of its polynomial in one node, so `max_input_bytes` limits the
/// count of those that are written, while each term of the polynomial of a
/// number costs at least one node.
///
/// # Errors
///
/// As [`read_part`].
pub(super) fn read_identity(
    is_constant: bool,
    reader: &mut Reader<'_>,
    context: &mut Context,
) -> Result<RootIdentity> {
    let degree = reader.bounded_size(LimitField::Exponent, EXPONENT_WIDTH, context)?;
    if degree == 0 {
        return Err(invalid("a minimal polynomial has the degree 0"));
    }
    let count = if is_constant {
        reader.size(LimitField::InputBytes, context)?
    } else {
        reader.count(0, context)? as u64
    };
    let mut root = read_monic(degree, count, reader, context)?;
    root.index = reader.bounded_size(LimitField::Exponent, EXPONENT_WIDTH, context)?;
    Ok(root)
}

/// The monic polynomial of degree `degree` whose `count` lower coefficients
/// are read, with the index 0.
fn read_monic(
    degree: u64,
    count: u64,
    reader: &mut Reader<'_>,
    context: &mut Context,
) -> Result<RootIdentity> {
    let mut degrees = Vec::new();
    let mut coefficients = Vec::new();
    while (degrees.len() as u64) < count {
        let lower = reader.bounded_size(LimitField::Exponent, EXPONENT_WIDTH, context)?;
        check_lower_degree(degrees.last().copied(), lower, degree)?;
        degrees.push(lower);
        coefficients.push(reader.coefficient(context)?);
    }
    degrees.push(degree);
    coefficients.push(Rational::from(1_i64));
    Ok(RootIdentity {
        degrees,
        coefficients,
        index: 0,
    })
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

// ---------------------------------------------------------------------------
// Codes of the fields

const DERIVATIVE_HEAD: u8 = 0x00;
const SUBSTITUTE_HEAD: u8 = 0x01;

const FALSE_FORM: u8 = 0x00;
const TRUE_FORM: u8 = 0x01;
const COMPARISON_FORM: u8 = 0x02;
const PROPERTY_FORM: u8 = 0x03;
const DEFINED_FORM: u8 = 0x04;
const NOT_FORM: u8 = 0x05;
const AND_FORM: u8 = 0x06;
const OR_FORM: u8 = 0x07;

/// The code of a named constant.
const fn constant_code(constant: NamedConstant) -> u8 {
    match constant {
        NamedConstant::Pi => 0x00,
        NamedConstant::ImaginaryUnit => 0x01,
    }
}

/// The named constant of `code`.
fn constant_from_code(code: u8) -> Result<NamedConstant> {
    match code {
        0x00 => Ok(NamedConstant::Pi),
        0x01 => Ok(NamedConstant::ImaginaryUnit),
        _ => Err(invalid("unassigned code of a named constant")),
    }
}

/// The code of a relation.
const fn relation_code(relation: Relation) -> u8 {
    match relation {
        Relation::Eq => 0x00,
        Relation::Ne => 0x01,
        Relation::Lt => 0x02,
        Relation::Le => 0x03,
        Relation::Gt => 0x04,
        Relation::Ge => 0x05,
    }
}

/// The relation of `code`.
fn relation_from_code(code: u8) -> Result<Relation> {
    match code {
        0x00 => Ok(Relation::Eq),
        0x01 => Ok(Relation::Ne),
        0x02 => Ok(Relation::Lt),
        0x03 => Ok(Relation::Le),
        0x04 => Ok(Relation::Gt),
        0x05 => Ok(Relation::Ge),
        _ => Err(invalid("unassigned code of a relation")),
    }
}

/// The code of a property.
const fn property_code(property: Property) -> u8 {
    match property {
        Property::Complex => 0x00,
        Property::Real => 0x01,
        Property::Integer => 0x02,
        Property::Positive => 0x03,
        Property::Negative => 0x04,
        Property::Nonnegative => 0x05,
        Property::Nonpositive => 0x06,
        Property::Zero => 0x07,
        Property::Nonzero => 0x08,
    }
}

/// The property of `code`.
fn property_from_code(code: u8) -> Result<Property> {
    match code {
        0x00 => Ok(Property::Complex),
        0x01 => Ok(Property::Real),
        0x02 => Ok(Property::Integer),
        0x03 => Ok(Property::Positive),
        0x04 => Ok(Property::Negative),
        0x05 => Ok(Property::Nonnegative),
        0x06 => Ok(Property::Nonpositive),
        0x07 => Ok(Property::Zero),
        0x08 => Ok(Property::Nonzero),
        _ => Err(invalid("unassigned code of a property")),
    }
}
