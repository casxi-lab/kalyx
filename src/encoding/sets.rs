//! The real sets, the finite unions of intervals, and the relations that hold
//! two of them.
//!
//! An endpoint is a code and, when it is finite, its number. A number that ends
//! one interval and begins the next is written twice and validated twice.
//! The residual of a relation ends its payload and is read with the stack of
//! nodes of [`payload`](super::payload).

use std::cmp::Ordering;

use crate::context::Storage;
use crate::real_roots::{RealAlgebraic, RootIdentity};
use crate::real_sets::{Endpoint, RealInterval, RealRelation, RealSet};
use crate::term::check_name;
use crate::{Completeness, Context, Result};

use super::fields::{AnswerFields, FieldReader};
use super::invalid;
use super::payload::{WireNode, read_optional_condition, rebuild, write_optional_condition};
use super::terms::{read_identity, read_name, write_identity};
use super::writer::Writer;

const NEGATIVE_INFINITY: u8 = 0x00;
/// The code before the number of an endpoint that is not in the interval.
const OPEN: u8 = 0x01;
/// The code before the number of an endpoint that is in the interval.
const CLOSED: u8 = 0x02;
const POSITIVE_INFINITY: u8 = 0x03;

/// The cost of a set besides its intervals, of an interval besides its
/// endpoints, and of an endpoint besides its number.
const PART_COST: Storage = Storage::new(1, 4);

/// The fields of a set.
pub(super) struct SetFields(Vec<IntervalFields>);

/// The fields of an interval.
struct IntervalFields {
    lower: EndpointFields,
    upper: EndpointFields,
}

/// The fields of an endpoint.
enum EndpointFields {
    BelowAll,
    Open(RootIdentity),
    Closed(RootIdentity),
    AboveAll,
}

/// The fields of a relation after its completeness.
pub(super) struct RelationFields {
    variable: String,
    solutions: SetFields,
    domain: SetFields,
    /// The nodes of the residual, none without one.
    residual: Vec<WireNode>,
}

// ---------------------------------------------------------------------------
// Sets

impl AnswerFields for SetFields {
    type Answer = RealSet;

    fn write(answer: &RealSet, writer: &mut Writer, context: &mut Context) -> Result<()> {
        let intervals = answer.intervals();
        writer.size(intervals.len() as u64, context)?;
        let mut index = 0;
        while index < intervals.len() {
            let interval = &intervals[index];
            write_endpoint(interval.lower(), interval.lower_closed(), writer, context)?;
            write_endpoint(interval.upper(), interval.upper_closed(), writer, context)?;
            index += 1;
        }
        Ok(())
    }

    /// The cost of a number is added without its isolating data.
    fn read(state: &mut FieldReader<'_>, context: &mut Context) -> Result<Self> {
        state.add(PART_COST, context)?;
        let count = state.count(context)?;
        let mut intervals = Vec::new();
        while intervals.len() < count {
            state.add(PART_COST, context)?;
            let lower = read_endpoint(intervals.is_empty(), false, state, context)?;
            let is_last = intervals.len() + 1 == count;
            let upper = read_endpoint(false, is_last, state, context)?;
            intervals.push(IntervalFields { lower, upper });
        }
        Ok(Self(intervals))
    }

    /// There is no such set when an endpoint names no root of an irreducible
    /// polynomial, when an interval is empty, or when it is not separate from the
    /// one before it.
    fn join(&self, context: &mut Context) -> Result<Option<RealSet>> {
        let fields = &self.0;
        let mut intervals: Vec<RealInterval> = Vec::with_capacity(fields.len());
        let mut index = 0;
        while index < fields.len() {
            match join_interval(intervals.last(), &fields[index], context)? {
                Some(interval) => intervals.push(interval),
                None => return Ok(None),
            }
            index += 1;
        }
        Ok(Some(RealSet::from_canonical(intervals)))
    }
}

/// Writes the code of an endpoint and its number.
fn write_endpoint(
    endpoint: &Endpoint,
    is_closed: bool,
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    match endpoint {
        Endpoint::NegativeInfinity => writer.byte(NEGATIVE_INFINITY, context),
        Endpoint::Finite(number) => {
            let code = if is_closed { CLOSED } else { OPEN };
            writer.byte(code, context)?;
            write_identity(&number.identity(context)?, writer, context)
        }
        Endpoint::PositiveInfinity => writer.byte(POSITIVE_INFINITY, context),
    }
}

/// Reads an endpoint, which may be $-\infty$ or $+\infty$ only where this is
/// said.
fn read_endpoint(
    may_be_below_all: bool,
    may_be_above_all: bool,
    state: &mut FieldReader<'_>,
    context: &mut Context,
) -> Result<EndpointFields> {
    let code = state.reader.byte()?;
    let is_admitted = match code {
        NEGATIVE_INFINITY => may_be_below_all,
        OPEN | CLOSED => true,
        POSITIVE_INFINITY => may_be_above_all,
        _ => return Err(invalid("unassigned code of an endpoint")),
    };
    if !is_admitted {
        return Err(invalid("an infinite endpoint where none can stand"));
    }
    state.add(PART_COST, context)?;
    match code {
        NEGATIVE_INFINITY => Ok(EndpointFields::BelowAll),
        OPEN => Ok(EndpointFields::Open(read_number(state, context)?)),
        CLOSED => Ok(EndpointFields::Closed(read_number(state, context)?)),
        _ => Ok(EndpointFields::AboveAll),
    }
}

/// Reads the number of an endpoint and adds its cost.
fn read_number(state: &mut FieldReader<'_>, context: &mut Context) -> Result<RootIdentity> {
    let used = Some(state.meter.used_nodes());
    let number = read_identity(used, &mut state.reader, context)?;
    state.add(number.storage(), context)?;
    Ok(number)
}

/// The interval with these fields after `previous`, when there is one.
fn join_interval(
    previous: Option<&RealInterval>,
    fields: &IntervalFields,
    context: &mut Context,
) -> Result<Option<RealInterval>> {
    let Some(lower) = join_endpoint(&fields.lower, context)? else {
        return Ok(None);
    };
    let Some(upper) = join_endpoint(&fields.upper, context)? else {
        return Ok(None);
    };
    let (lower_closed, upper_closed) = (is_closed(&fields.lower), is_closed(&fields.upper));
    if let Some(previous) = previous {
        let is_open_gap = !previous.upper_closed() && !lower_closed;
        let order = previous.upper().compare(&lower, context)?;
        if !is_ascending(order, is_open_gap) {
            return Ok(None);
        }
    }
    let order = lower.compare(&upper, context)?;
    if !is_ascending(order, lower_closed && upper_closed) {
        return Ok(None);
    }
    Ok(Some(RealInterval::from_validated(
        lower,
        lower_closed,
        upper,
        upper_closed,
    )))
}

/// The endpoint with these fields, or `None` when they name no number.
fn join_endpoint(fields: &EndpointFields, context: &mut Context) -> Result<Option<Endpoint>> {
    match fields {
        EndpointFields::BelowAll => Ok(Some(Endpoint::NegativeInfinity)),
        EndpointFields::Open(number) | EndpointFields::Closed(number) => {
            match RealAlgebraic::from_identity(number, context)? {
                Some(number) => Ok(Some(Endpoint::Finite(number))),
                None => Ok(None),
            }
        }
        EndpointFields::AboveAll => Ok(Some(Endpoint::PositiveInfinity)),
    }
}

/// Whether the endpoint is in its interval.
const fn is_closed(fields: &EndpointFields) -> bool {
    match fields {
        EndpointFields::Closed(_) => true,
        EndpointFields::BelowAll | EndpointFields::Open(_) | EndpointFields::AboveAll => false,
    }
}

/// Whether two endpoints with this `order` ascend, or are equal where
/// `admits_equal`.
const fn is_ascending(order: Ordering, admits_equal: bool) -> bool {
    match order {
        Ordering::Less => true,
        Ordering::Equal => admits_equal,
        Ordering::Greater => false,
    }
}

// ---------------------------------------------------------------------------
// Relations

/// Writes the fields of a relation after its completeness.
///
/// # Errors
///
/// As [`AnswerFields::write`].
pub(super) fn write_relation(
    relation: &RealRelation,
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    writer.identifier(relation.variable(), context)?;
    SetFields::write(relation.solutions(), writer, context)?;
    SetFields::write(relation.domain(), writer, context)?;
    write_optional_condition(relation.residual().cloned(), writer, context)
}

/// Reads the fields of a relation after its completeness, which end the payload
/// of `state`.
///
/// # Errors
///
/// As [`AnswerFields::read`].
pub(super) fn read_relation(
    state: &mut FieldReader<'_>,
    context: &mut Context,
) -> Result<RelationFields> {
    let variable = read_name(&mut state.reader, context)?;
    state.add(Storage::new(1, variable.len() as u64 + 8), context)?;
    Ok(RelationFields {
        solutions: SetFields::read(state, context)?,
        domain: SetFields::read(state, context)?,
        residual: read_optional_condition(state, context)?,
        variable,
    })
}

/// The relation with these fields and this `completeness`, or `None` when there
/// is none. The name is checked first, then the two sets, then the residual,
/// which was read from `payload`, and last that the solutions lie in the domain.
/// Whether `completeness` agrees with the fields is left to the caller.
///
/// # Errors
///
/// As [`AnswerFields::join`].
pub(super) fn join_relation(
    fields: &RelationFields,
    completeness: Completeness,
    payload: &[u8],
    context: &mut Context,
) -> Result<Option<RealRelation>> {
    let variable = &fields.variable;
    check_name(variable)?;
    let Some(solutions) = fields.solutions.join(context)? else {
        return Ok(None);
    };
    let Some(domain) = fields.domain.join(context)? else {
        return Ok(None);
    };
    let Some(mut terms) = rebuild(&fields.residual, payload, context)? else {
        return Ok(None);
    };
    if !solutions.difference(&domain, context)?.is_empty() {
        return Ok(None);
    }
    let residual = terms.pop();
    let relation =
        RealRelation::from_parts(variable, solutions, domain, completeness, residual, context)?;
    Ok(Some(relation))
}
