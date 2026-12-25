//! The values of the kinds whose payload has the parts of terms: taking a value
//! apart for the encoder, and building one from what the decoder read.
//!
//! [`split_structured`] and [`join_structured`] serve the kinds that write the
//! length of their payload, [`write_leaf`] and [`read_leaf_value`] the others.
//! Both directions decide with [`is_acceptable`] whether the parts are those of
//! a value of the kind, so the encoder writes nothing that the decoder rejects.

use crate::assumptions::Assumptions;
use crate::coefficient::NumberField;
use crate::command::{DivremAnswer, GcdexAnswer, QueryAnswer};
use crate::functions::{FunctionValue, SeriesExpansion};
use crate::number::Rational;
use crate::real_roots::{ComplexAlgebraic, FieldElement, RealAlgebraic, RootIdentity};
use crate::term::{CondShape, Term, TermPart};
use crate::value::{AtomPayload, KindDescriptor, Value};
use crate::{Context, Evidence, LimitField, Result, Truth};

use super::codes::{evidence_code, evidence_from_code, truth_code, truth_from_code};
use super::fields::{AtomRead, CostMeter, FieldParts, SparseTerms, Standing, check_beside};
use super::invalid;
use super::payload::{
    PlainFields, StructuredKind, WireNode, broken, read_leaf, read_scope, rebuild, settled,
    write_scope,
};
use super::polynomials::check_rational_terms;
use super::reader::Reader;
use super::terms::{read_identity, read_part, write_identity, write_shape};
use super::writer::Writer;

/// A kind whose payload has no length.
#[derive(Clone, Copy)]
pub(super) enum LeafKind {
    /// A truth value.
    TruthCode,
    /// An evidence.
    EvidenceCode,
    /// A real algebraic number.
    RealNumber,
    /// A complex algebraic number.
    ComplexNumber,
    /// A term without children of the shape with this byte, which is the tag of
    /// the kind.
    LeafShape(u8),
    /// An assumption scope.
    Scope,
}

impl LeafKind {
    /// The depth of a value of the kind, 0 for one that is no term.
    pub(super) const fn depth(self) -> u64 {
        match self {
            Self::LeafShape(_) => 1,
            Self::TruthCode
            | Self::EvidenceCode
            | Self::RealNumber
            | Self::ComplexNumber
            | Self::Scope => 0,
        }
    }
}

// ---------------------------------------------------------------------------
// Kinds with a length

/// The fields and the terms of `value` in the order of the payload of `kind`,
/// or `None` when its payload is not that of a value of this kind. The shape of
/// a term is left to the writer.
pub(super) fn split_structured(
    kind: StructuredKind,
    value: &Value,
) -> Option<(PlainFields, Vec<Term>)> {
    let mut fields = PlainFields::new();
    let terms = match kind {
        StructuredKind::AnyShape | StructuredKind::OneShape(_) => {
            vec![value.downcast_atom::<Term>()?.clone()]
        }
        StructuredKind::Divrem => {
            let answer = value.downcast_atom::<DivremAnswer>()?;
            vec![answer.quotient().clone(), answer.remainder().clone()]
        }
        StructuredKind::Gcdex => {
            let answer = value.downcast_atom::<GcdexAnswer>()?;
            let (left, right) = (answer.left().clone(), answer.right().clone());
            vec![left, right, answer.gcd().clone()]
        }
        StructuredKind::FunctionValue => {
            let function = value.downcast_atom::<FunctionValue>()?;
            fields.scope = function.assumptions().entry_list();
            vec![function.term().clone(), function.condition().clone()]
        }
        StructuredKind::Query => {
            let answer = value.downcast_atom::<QueryAnswer>()?;
            fields.truth = answer.truth();
            fields.evidence = answer.evidence();
            fields.scope = answer.scope().entry_list();
            match answer.condition() {
                Some(condition) => vec![condition.clone()],
                None => Vec::new(),
            }
        }
        StructuredKind::Series => split_series(value.downcast_atom()?, &mut fields),
        StructuredKind::NumberField => {
            fields.field = Some(split_field(value.downcast_atom::<NumberField>()?));
            Vec::new()
        }
        StructuredKind::FieldElement => {
            let element = value.downcast_atom::<FieldElement>()?;
            let remainder = element.element().as_polynomial();
            fields.field = Some(split_field(element.field()));
            fields.element = Some(SparseTerms::of_polynomial(remainder));
            Vec::new()
        }
    };
    if is_acceptable(kind, &fields, &terms) {
        Some((fields, terms))
    } else {
        None
    }
}

/// The minimal polynomial and the embedding of `field`.
fn split_field(field: &NumberField) -> FieldParts {
    FieldParts {
        minimal: SparseTerms::of_polynomial(field.minimal_polynomial()),
        embedding: field.embedding(),
    }
}

/// The terms of a series in the order of the payload, and its other fields.
fn split_series(series: &SeriesExpansion, fields: &mut PlainFields) -> Vec<Term> {
    let source = series.source();
    fields.variable = String::from(series.variable());
    fields.order = series.order();
    fields.scope = source.assumptions().entry_list();
    let mut terms = vec![
        source.term().clone(),
        source.condition().clone(),
        series.center().clone(),
    ];
    if let Some(coefficients) = series.coefficients() {
        fields.exponents = Some(split_coefficients(coefficients, &mut terms));
    }
    terms.push(series.condition().clone());
    terms
}

/// The exponents of `coefficients`, after pushing the terms onto `terms`.
fn split_coefficients(coefficients: &[(i64, Term)], terms: &mut Vec<Term>) -> Vec<i64> {
    let mut exponents = Vec::with_capacity(coefficients.len());
    let mut index = 0;
    while index < coefficients.len() {
        exponents.push(coefficients[index].0);
        terms.push(coefficients[index].1.clone());
        index += 1;
    }
    exponents
}

/// The value of `kind` with these fields and terms, or `None` when the library
/// has no such value.
///
/// # Errors
///
/// The errors of the constructors other than the faults of parts that no value
/// has.
pub(super) fn join_structured(
    kind: StructuredKind,
    descriptor: KindDescriptor,
    fields: PlainFields,
    terms: &[Term],
    context: &mut Context,
) -> Result<Option<Value>> {
    if is_acceptable(kind, &fields, terms) {
        settled(join_parts(kind, descriptor, fields, terms, context))
    } else {
        Ok(None)
    }
}

/// The value of `kind` with these acceptable parts.
fn join_parts(
    kind: StructuredKind,
    descriptor: KindDescriptor,
    fields: PlainFields,
    terms: &[Term],
    context: &mut Context,
) -> Result<Value> {
    match (kind, terms) {
        (StructuredKind::AnyShape | StructuredKind::OneShape(_), [term]) => {
            Value::from_atom(descriptor, term.clone(), context)
        }
        (StructuredKind::Divrem, [quotient, remainder]) => {
            let answer = DivremAnswer::from_parts(quotient.clone(), remainder.clone());
            Value::from_atom(descriptor, answer, context)
        }
        (StructuredKind::Gcdex, [left, right, gcd]) => {
            let answer = GcdexAnswer::from_parts(left.clone(), right.clone(), gcd.clone());
            Value::from_atom(descriptor, answer, context)
        }
        (StructuredKind::FunctionValue, [term, condition]) => {
            let function = join_function(term, condition, &fields, context)?;
            Value::from_atom(descriptor, function, context)
        }
        (StructuredKind::Query, [] | [_]) => {
            let scope = Assumptions::from_entries(&fields.scope, context)?;
            let condition = terms.first().cloned();
            let answer = QueryAnswer::new(fields.truth, fields.evidence, condition, scope)?;
            Value::from_atom(descriptor, answer, context)
        }
        (StructuredKind::Series, [term, condition, center, coefficients @ .., last]) => {
            let source = join_function(term, condition, &fields, context)?;
            let coefficients = join_coefficients(&fields, coefficients);
            let series = SeriesExpansion::from_parts(
                source,
                fields.variable,
                center.clone(),
                fields.order,
                coefficients,
                last.clone(),
                context,
            )?;
            Value::from_atom(descriptor, series, context)
        }
        (StructuredKind::NumberField, []) => {
            Value::from_atom(descriptor, valid_field(fields.valid_field)?, context)
        }
        (StructuredKind::FieldElement, []) => {
            let field = valid_field(fields.valid_field)?;
            let element = match &fields.element {
                Some(terms) => {
                    field.sparse_element(&terms.degrees, &terms.coefficients, context)?
                }
                None => return Err(broken("an element without its remainder")),
            };
            let paired = FieldElement::new(field, element, context)?;
            Value::from_atom(descriptor, paired, context)
        }
        _ => Err(broken("a payload with the wrong number of terms")),
    }
}

/// The number field of a payload, or the fault of one that does not exist.
fn valid_field(field: Option<NumberField>) -> Result<NumberField> {
    match field {
        Some(field) => Ok(field),
        None => Err(invalid("the number field does not exist")),
    }
}

/// The function value of `term` and `condition` in the scope of `fields`.
fn join_function(
    term: &Term,
    condition: &Term,
    fields: &PlainFields,
    context: &mut Context,
) -> Result<FunctionValue> {
    let scope = Assumptions::from_entries(&fields.scope, context)?;
    FunctionValue::new(term.clone(), condition.clone(), scope, context)
}

/// The pairs of the exponents and the terms at the same positions, or `None`
/// for a series that is not evaluated.
fn join_coefficients(fields: &PlainFields, terms: &[Term]) -> Option<Vec<(i64, Term)>> {
    let exponents = fields.exponents.as_ref()?;
    let mut coefficients = Vec::with_capacity(exponents.len());
    let mut index = 0;
    while index < exponents.len() && index < terms.len() {
        coefficients.push((exponents[index], terms[index].clone()));
        index += 1;
    }
    Some(coefficients)
}

/// Whether parts of the right classes are those of a value of `kind`, as far as
/// their shapes say it: the parts of a division are numbers or expanded
/// polynomials in one variable, a gcd is monic or 0, no condition of a result
/// is `false`, and the evidence of a query establishes its truth value. The
/// constructors check the names, the center and the coefficients.
fn is_acceptable(kind: StructuredKind, fields: &PlainFields, terms: &[Term]) -> bool {
    match kind {
        StructuredKind::AnyShape
        | StructuredKind::OneShape(_)
        | StructuredKind::FunctionValue
        | StructuredKind::Series
        | StructuredKind::NumberField
        | StructuredKind::FieldElement => true,
        StructuredKind::Divrem => share_variable(terms),
        StructuredKind::Gcdex => {
            let gcd = match terms.last() {
                Some(gcd) => leading_term(gcd),
                None => None,
            };
            share_variable(terms) && matches!(gcd, Some(leading) if leading.monic_or_zero)
        }
        StructuredKind::Query => {
            fields.evidence.truth() == fields.truth
                && match terms.first() {
                    Some(condition) => {
                        !matches!(condition.as_condition(), Some((CondShape::Truth(false), _)))
                    }
                    None => true,
                }
        }
    }
}

/// Whether every term is a number or an expanded polynomial, all of them in one
/// variable.
fn share_variable(terms: &[Term]) -> bool {
    let mut variable: Option<&str> = None;
    let mut index = 0;
    while index < terms.len() {
        let own = match leading_term(&terms[index]) {
            Some(leading) => leading.variable,
            None => return false,
        };
        if !is_compatible(variable, own) {
            return false;
        }
        if own.is_some() {
            variable = own;
        }
        index += 1;
    }
    true
}

/// Whether two variables are the same one or one of them is missing.
fn is_compatible(known: Option<&str>, own: Option<&str>) -> bool {
    match (known, own) {
        (Some(known), Some(own)) => known == own,
        _ => true,
    }
}

/// The term of the highest degree of a number or an expanded polynomial.
struct LeadingTerm<'a> {
    /// The variable; a number has none.
    variable: Option<&'a str>,
    degree: i64,
    /// Whether the coefficient is 1, or 0 for the number 0.
    monic_or_zero: bool,
}

/// The leading term of `term` when it is a number, or when it is an expanded
/// polynomial, as `PolynomialRing::to_term` writes it: the variable, a power of
/// it with a positive exponent, a product of a coefficient and one of these, or
/// a sum whose cores are of the first two forms. Reads shapes only, so it
/// charges nothing and is linear in the number of cores.
fn leading_term(term: &Term) -> Option<LeadingTerm<'_>> {
    if let Some(value) = term.as_number() {
        return Some(LeadingTerm {
            variable: None,
            degree: 0,
            monic_or_zero: is_zero_or_one(value),
        });
    }
    if let Some((coefficient, factors)) = term.as_product() {
        return match factors {
            [_] => leading_core(std::slice::from_ref(coefficient), factors),
            _ => None,
        };
    }
    match term.as_sum() {
        Some((_, coefficients, cores)) => leading_core(coefficients, cores),
        None => leading_core(&[Rational::from(1_i64)], std::slice::from_ref(term)),
    }
}

/// Whether `value` is 0 or 1.
fn is_zero_or_one(value: &Rational) -> bool {
    value.is_zero() || *value == Rational::from(1_i64)
}

/// The variable and the degree of a symbol or a positive power of one.
fn variable_power(term: &Term) -> Option<(&str, i64)> {
    if let Some(name) = term.as_symbol() {
        return Some((name, 1));
    }
    match term.as_power() {
        Some((base, exponent)) if exponent > 0 => match base.as_symbol() {
            Some(name) => Some((name, exponent)),
            None => None,
        },
        Some(_) | None => None,
    }
}

/// The term of the highest degree among the monomials with these coefficients
/// and cores when every core is a power of the same variable.
fn leading_core<'a>(coefficients: &[Rational], cores: &'a [Term]) -> Option<LeadingTerm<'a>> {
    let mut leading: Option<LeadingTerm<'a>> = None;
    let mut index = 0;
    while index < cores.len() && index < coefficients.len() {
        let (variable, degree) = variable_power(&cores[index])?;
        if !is_in_variable(leading.as_ref(), variable) {
            return None;
        }
        if is_above(leading.as_ref(), degree) {
            leading = Some(LeadingTerm {
                variable: Some(variable),
                degree,
                monic_or_zero: coefficients[index] == Rational::from(1_i64),
            });
        }
        index += 1;
    }
    leading
}

/// Whether the leading term so far, if there is one, has the variable
/// `variable`.
fn is_in_variable(leading: Option<&LeadingTerm<'_>>, variable: &str) -> bool {
    match leading {
        Some(known) => known.variable == Some(variable),
        None => true,
    }
}

/// Whether `degree` is above that of the leading term so far, if there is one.
fn is_above(leading: Option<&LeadingTerm<'_>>, degree: i64) -> bool {
    match leading {
        Some(known) => degree > known.degree,
        None => true,
    }
}

// ---------------------------------------------------------------------------
// Kinds without a length

/// The payload of `value`, or `None` when it is not of the kind `kind`. Makes
/// the checks that a receiver makes while it reads the fields; the depth and
/// the storage cost are left to the caller. For a value inside another one, the
/// terms of a minimal polynomial are not compared with `max_nodes` either,
/// which the cost of the whole value will be. The count of a scope is compared
/// with it in neither place.
///
/// # Errors
///
/// `ResourceLimit` for a field, and for the isolation of all roots of the
/// polynomial of a real irrational number of the kind `complex-algebraic`,
/// whose index on the wire counts them all; and the request failures of the
/// charges.
pub(super) fn write_leaf(
    kind: LeafKind,
    value: &Value,
    is_whole: bool,
    context: &mut Context,
) -> Result<Option<Vec<u8>>> {
    match kind {
        LeafKind::TruthCode => match value.downcast_atom::<Truth>() {
            Some(truth) => Ok(Some(vec![truth_code(*truth)])),
            None => Ok(None),
        },
        LeafKind::EvidenceCode => match value.downcast_atom::<Evidence>() {
            Some(evidence) => Ok(Some(vec![evidence_code(*evidence)])),
            None => Ok(None),
        },
        LeafKind::RealNumber => match value.downcast_atom::<RealAlgebraic>() {
            Some(number) => {
                let identity = number.identity(context)?;
                Ok(Some(write_number(&identity, is_whole, context)?))
            }
            None => Ok(None),
        },
        LeafKind::ComplexNumber => match value.downcast_atom::<ComplexAlgebraic>() {
            Some(number) => {
                let mut identity = number.identity(context)?;
                // The fields are checked before the isolation. The index that
                // it finds is below the degree, which has the same limit.
                write_number(&identity, is_whole, context)?;
                identity.index = number.index_among_all_roots(context)?;
                Ok(Some(write_number(&identity, is_whole, context)?))
            }
            None => Ok(None),
        },
        LeafKind::LeafShape(shape) => match value.downcast_atom::<Term>() {
            Some(term) => {
                let mut writer = Writer::scratch();
                if !write_shape(shape, term, &mut writer, context)? {
                    return Ok(None);
                }
                let payload = writer.into_bytes();
                context.charge(payload.len() as u64)?;
                read_part(shape, 0, &mut Reader::new(&payload), context)?;
                Ok(Some(payload))
            }
            None => Ok(None),
        },
        LeafKind::Scope => match value.downcast_atom::<Assumptions>() {
            Some(scope) => Ok(Some(write_scope(&scope.entry_list(), context)?)),
            None => Ok(None),
        },
    }
}

/// The fields of an algebraic number, after the checks of reading them for a
/// whole value, and of comparing each with its limit for one inside another.
fn write_number(identity: &RootIdentity, is_whole: bool, context: &mut Context) -> Result<Vec<u8>> {
    let mut writer = Writer::scratch();
    write_identity(identity, &mut writer, context)?;
    let payload = writer.into_bytes();
    if is_whole {
        context.charge(payload.len() as u64)?;
        read_identity(Some(0), &mut Reader::new(&payload), context)?;
    } else {
        check_identity(identity, context)?;
    }
    Ok(payload)
}

/// Compares the degrees, the coefficients and the index of a number with their
/// limits.
fn check_identity(identity: &RootIdentity, context: &mut Context) -> Result<()> {
    let lower = identity.degrees.len().saturating_sub(1);
    if let Some(degree) = identity.degrees.last() {
        context.check(LimitField::Exponent, *degree)?;
    }
    check_rational_terms(&identity.degrees[..lower], &identity.coefficients, context)?;
    context.check(LimitField::Exponent, identity.index)
}

/// Reads the payload of `kind` and builds its value, or rejects it when the
/// fields can be read and the library has no such value. The storage cost is
/// checked in both cases, for the second from the fields.
///
/// # Errors
///
/// `Fault(InvalidEncoding)` for fields that no value has whatever the limits
/// are; `ResourceLimit` for a field, the depth, the validation of the value or
/// its storage cost; and the request failures of the charges.
pub(super) fn read_leaf_value(
    kind: LeafKind,
    descriptor: KindDescriptor,
    standing: Standing,
    reader: &mut Reader<'_>,
    context: &mut Context,
) -> Result<AtomRead> {
    match kind {
        LeafKind::TruthCode => {
            let truth = truth_from_code(reader.byte()?)?;
            Ok(AtomRead::of(Value::from_truth(truth, context)?, 0))
        }
        LeafKind::EvidenceCode => {
            let evidence = evidence_from_code(reader.byte()?)?;
            let value = Value::from_atom(descriptor, evidence, context)?;
            Ok(AtomRead::of(value, 0))
        }
        LeafKind::RealNumber => {
            let identity = read_identity(Some(standing.held().nodes), reader, context)?;
            match RealAlgebraic::from_identity(&identity, context)? {
                Some(number) => {
                    standing.admit(number.atom_storage(), context)?;
                    let value = Value::from_atom(descriptor, number, context)?;
                    Ok(AtomRead::of(value, 0))
                }
                None => rejected_number(&identity, standing, context),
            }
        }
        LeafKind::ComplexNumber => {
            let identity = read_identity(Some(standing.held().nodes), reader, context)?;
            match ComplexAlgebraic::from_identity(&identity, context)? {
                Some(number) => {
                    standing.admit(number.atom_storage(), context)?;
                    let value = Value::from_atom(descriptor, number, context)?;
                    Ok(AtomRead::of(value, 0))
                }
                None => rejected_number(&identity, standing, context),
            }
        }
        LeafKind::LeafShape(shape) => {
            let node = read_leaf(shape, reader, context)?;
            join_leaf(node, descriptor, standing, reader.input(), context)
        }
        LeafKind::Scope => {
            let mut meter = CostMeter::summing(standing.held().nodes);
            let entries = read_scope(&mut meter, reader, context)?;
            // What is left to reject is a reserved name, which the cost precedes.
            check_beside(standing.held(), meter.cost(), context)?;
            match settled(Assumptions::from_entries(&entries, context))? {
                Some(scope) => {
                    let value = Value::from_atom(descriptor, scope, context)?;
                    Ok(AtomRead::of(value, 0))
                }
                None => Ok(AtomRead::rejected(meter.cost(), 0)),
            }
        }
    }
}

/// Checks the storage cost of the fields of a number that does not exist.
fn rejected_number(
    identity: &RootIdentity,
    standing: Standing,
    context: &Context,
) -> Result<AtomRead> {
    check_beside(standing.held(), identity.storage(), context)?;
    Ok(AtomRead::rejected(identity.storage(), 0))
}

/// The value of a node without children, which was read from `input`.
fn join_leaf(
    node: WireNode,
    descriptor: KindDescriptor,
    standing: Standing,
    input: &[u8],
    context: &mut Context,
) -> Result<AtomRead> {
    let (cost, depth) = (node.part.cost(), node.part.levels());
    if let TermPart::Symbol(_) | TermPart::Named(_) = node.part {
        // No limit of validating the node again comes before that of its cost.
        standing.admit(cost, context)?;
    }
    match rebuild(&[node], input, context)? {
        Some(terms) => match terms.into_iter().next() {
            Some(term) => {
                standing.admit(cost, context)?;
                let value = Value::from_atom(descriptor, term, context)?;
                Ok(AtomRead::of(value, depth))
            }
            None => Err(broken("a node without its term")),
        },
        None => {
            check_beside(standing.held(), cost, context)?;
            Ok(AtomRead::rejected(cost, depth))
        }
    }
}
