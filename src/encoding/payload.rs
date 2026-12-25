//! The payloads that write their length: the fields of each kind in the order
//! of the wire, their reading under the limits of the receiver, and the way
//! back from the nodes that were read to canonical terms.
//!
//! [`read_payload`] goes through the bytes once from left to right with a stack
//! of the nodes that are still to come. After the own data of each node it
//! checks the depth and adds the storage cost, so a payload that exceeds a
//! limit ends at the node that exceeds it, before anything of the size that the
//! rest declares is allocated. [`rebuild`] then gives the nodes to the
//! constructors of the terms, a node after its children, and compares each term
//! with the bytes before it begins the next one. The encoder writes the fields
//! with [`write_payload`] and reads them once with [`read_payload`], so both
//! sides make the same checks in the same order.
//!
//! A number field and its elements have no nodes: their fields are read by
//! [`fields`](super::fields), and [`PlainFields::validate`] factors the minimal
//! polynomial again.

use crate::assumptions::Assumptions;
use crate::coefficient::NumberField;
use crate::context::Storage;
use crate::functions::MAX_SERIES_POWER;
use crate::polynomial::ZERO_COST;
use crate::real_roots::decoded_number_field;
use crate::term::{CondShape, Term, TermPart};
use crate::{Context, Error, ErrorKind, Evidence, FaultKind, LimitField, Result, Truth};

use super::fields::{
    CostMeter, FieldParts, FieldReader, PayloadRead, SparseTerms, add_constant_name, check_beside,
    larger, read_field, read_terms, write_embedding, write_monic, write_terms,
};
use super::invalid;
use super::reader::Reader;
use super::terms::{
    CONDITION_SHAPE, check_ascending_name, read_name, read_part, shape_byte, write_shape,
    write_term,
};
use super::writer::Writer;

/// The option byte of a field that is absent.
const ABSENT: u8 = 0x00;
/// The option byte of a field that follows.
const PRESENT: u8 = 0x01;

/// The least storage cost of a value, and that of the truth value and the
/// evidence of a query.
pub(super) const LEAST_COST: Storage = Storage::new(1, 1);

/// The storage cost of a scope besides its entries.
const SCOPE_COST: Storage = Storage::new(1, 8);

/// The storage cost of a coefficient of a series besides its term.
const COEFFICIENT_COST: Storage = Storage::new(1, 16);

/// The storage cost of an element of a number field besides its field and its
/// remainder.
const PAIR_COST: Storage = Storage::new(1, 4);

/// A kind whose payload begins with its length.
#[derive(Clone, Copy)]
pub(super) enum StructuredKind {
    /// A term of any shape.
    AnyShape,
    /// A term of the shape with this byte, which is the tag of the kind.
    OneShape(u8),
    Divrem,
    Gcdex,
    FunctionValue,
    Query,
    Series,
    NumberField,
    FieldElement,
}

/// One field of a payload.
#[derive(Clone, Copy)]
enum PayloadField {
    /// A node of the class of values or of conditions.
    Node(NodeClass),
    /// An option byte and, when it says so, a condition.
    OptionalCondition,
    /// The count and the entries of a scope.
    Scope,
    /// The name of the variable of a series.
    Variable,
    /// The order of a series.
    Order,
    /// An option byte and, when it says so, the coefficients of a series.
    Coefficients,
    /// No bytes: the cost of a truth value with its evidence.
    DecisionCost,
    /// No bytes: the cost of the scope, which the value holds twice.
    SecondScopeCost,
    /// The minimal polynomial and the embedding of a number field.
    FieldFields,
    /// The remainder of an element of the number field before it.
    Remainder,
    /// No bytes: the cost of the pair of a number field and its element.
    PairCost,
}

/// The class of a node.
#[derive(Clone, Copy, PartialEq, Eq)]
enum NodeClass {
    /// Any shape but that of a condition.
    Value,
    /// The shape of a condition.
    Condition,
    Either,
}

/// The fields of the payload of `kind` in the order of the wire.
const fn payload_fields(kind: StructuredKind) -> &'static [PayloadField] {
    use NodeClass::{Condition, Either, Value};
    match kind {
        StructuredKind::AnyShape => &[PayloadField::Node(Either)],
        // The tag is the shape byte of the only node, which is read apart.
        StructuredKind::OneShape(_) => &[],
        StructuredKind::Divrem => &[PayloadField::Node(Value), PayloadField::Node(Value)],
        StructuredKind::Gcdex => &[
            PayloadField::Node(Value),
            PayloadField::Node(Value),
            PayloadField::Node(Value),
        ],
        StructuredKind::FunctionValue => &[
            PayloadField::Node(Value),
            PayloadField::Node(Condition),
            PayloadField::Scope,
        ],
        StructuredKind::Query => &[
            PayloadField::DecisionCost,
            PayloadField::OptionalCondition,
            PayloadField::Scope,
        ],
        StructuredKind::Series => &[
            PayloadField::Variable,
            PayloadField::Order,
            PayloadField::Node(Value),
            PayloadField::Node(Condition),
            PayloadField::Scope,
            PayloadField::Node(Value),
            PayloadField::Coefficients,
            PayloadField::Node(Condition),
            PayloadField::SecondScopeCost,
        ],
        StructuredKind::NumberField => &[PayloadField::FieldFields],
        StructuredKind::FieldElement => &[
            PayloadField::PairCost,
            PayloadField::FieldFields,
            PayloadField::Remainder,
        ],
    }
}

/// The fields of a payload other than its terms. A field that a kind does not
/// have keeps its initial value.
pub(super) struct PlainFields {
    /// The truth value of a query, which stands before the length.
    pub(super) truth: Truth,
    /// The evidence of a query, which stands before the length.
    pub(super) evidence: Evidence,
    /// The entries of the scope, in strictly ascending order of the names.
    pub(super) scope: Vec<(String, u8)>,
    /// The variable of a series.
    pub(super) variable: String,
    /// The order of a series.
    pub(super) order: u64,
    /// The exponents of the coefficients of an evaluated series, in strictly
    /// ascending order.
    pub(super) exponents: Option<Vec<i64>>,
    /// The minimal polynomial and the embedding of a number field.
    pub(super) field: Option<FieldParts>,
    /// The number field of `field`, once it was validated and when it exists.
    pub(super) valid_field: Option<NumberField>,
    /// The remainder of an element of the number field.
    pub(super) element: Option<SparseTerms>,
}

impl PlainFields {
    /// The fields of a kind that has none of them.
    pub(super) const fn new() -> Self {
        Self {
            truth: Truth::Unknown,
            evidence: Evidence::Unknown,
            scope: Vec::new(),
            variable: String::new(),
            order: 0,
            exponents: None,
            field: None,
            valid_field: None,
            element: None,
        }
    }

    /// Validates again the parts that are no terms: the minimal polynomial of a
    /// number field is factored. A field that does not exist stays without its
    /// `valid_field`.
    ///
    /// # Errors
    ///
    /// `ResourceLimit` when the factorization exceeds a limit; `Fault(Internal)`
    /// for a broken invariant; and the request failures of the charges.
    pub(super) fn validate(&mut self, context: &mut Context) -> Result<()> {
        if let Some(parts) = &self.field {
            let minimal = &parts.minimal;
            self.valid_field = decoded_number_field(
                &minimal.degrees,
                &minimal.coefficients,
                parts.embedding,
                context,
            )?;
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Writing

/// The payload of `kind` with these fields and terms and its depth, after the
/// checks that a receiver makes while it reads the payload; `None` for a term
/// of another shape than that of `kind`.
///
/// # Errors
///
/// `ResourceLimit` for a payload longer than `max_input_bytes` and for the
/// first check of [`read_payload`] that fails, and the request failures of the
/// charges: those of the writer, and one work unit per byte.
pub(super) fn write_payload(
    kind: StructuredKind,
    fields: &PlainFields,
    mut terms: Vec<Term>,
    context: &mut Context,
) -> Result<Option<(Vec<u8>, u64)>> {
    let mut writer = Writer::payload();
    terms.reverse();
    let fits = match kind {
        StructuredKind::OneShape(shape) => {
            write_shape(shape, &next_term(&mut terms)?, &mut writer, context)?
        }
        _ => true,
    };
    if !fits {
        return Ok(None);
    }
    write_fields(kind, fields, &mut terms, &mut writer, context)?;
    let payload = writer.into_bytes();
    context.charge(payload.len() as u64)?;
    let read = read_payload(kind, &payload, Storage::ZERO, context)?;
    read.fields?;
    Ok(Some((payload, read.depth)))
}

/// Takes the next one of `terms`, which are in the reverse order of the wire.
fn next_term(terms: &mut Vec<Term>) -> Result<Term> {
    match terms.pop() {
        Some(term) => Ok(term),
        None => Err(broken("a payload with too few terms")),
    }
}

/// Writes the fields of the payload of `kind` in the order of the wire.
fn write_fields(
    kind: StructuredKind,
    fields: &PlainFields,
    terms: &mut Vec<Term>,
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    let schema = payload_fields(kind);
    let mut index = 0;
    while index < schema.len() {
        write_field(schema[index], fields, terms, writer, context)?;
        index += 1;
    }
    Ok(())
}

/// Writes `field`, whose terms are the next ones of `terms`.
fn write_field(
    field: PayloadField,
    fields: &PlainFields,
    terms: &mut Vec<Term>,
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    match field {
        PayloadField::Node(_) => write_term(next_term(terms)?, writer, context),
        // The condition of a query is its only term.
        PayloadField::OptionalCondition => write_optional_condition(terms.pop(), writer, context),
        PayloadField::Scope => {
            writer.size(fields.scope.len() as u64, context)?;
            write_scope_entries(&fields.scope, writer, context)
        }
        PayloadField::Variable => writer.identifier(&fields.variable, context),
        PayloadField::Order => writer.size(fields.order, context),
        PayloadField::Coefficients => match &fields.exponents {
            None => writer.byte(ABSENT, context),
            Some(exponents) => {
                writer.byte(PRESENT, context)?;
                writer.size(exponents.len() as u64, context)?;
                write_coefficients(exponents, terms, writer, context)
            }
        },
        PayloadField::DecisionCost | PayloadField::SecondScopeCost | PayloadField::PairCost => {
            Ok(())
        }
        PayloadField::FieldFields => match &fields.field {
            Some(FieldParts { minimal, embedding }) => {
                write_monic(&minimal.degrees, &minimal.coefficients, writer, context)?;
                write_embedding(*embedding, writer, context)
            }
            None => Err(broken("a payload without its number field")),
        },
        PayloadField::Remainder => match &fields.element {
            Some(element) => write_terms(&element.degrees, &element.coefficients, writer, context),
            None => Err(broken("a payload without its element")),
        },
    }
}

/// Writes an option byte and `condition` when there is one.
///
/// # Errors
///
/// As [`Writer::natural`].
pub(super) fn write_optional_condition(
    condition: Option<Term>,
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    match condition {
        Some(condition) => {
            writer.byte(PRESENT, context)?;
            write_term(condition, writer, context)
        }
        None => writer.byte(ABSENT, context),
    }
}

/// The payload of a scope that is a value of its own: the count and the entries.
/// Compares the length of each name with its limit first, in the order of the
/// wire, and leaves the count to the nodes of the value.
///
/// # Errors
///
/// `ResourceLimit` for a name, and the request failures of the charges.
pub(super) fn write_scope(entries: &[(String, u8)], context: &mut Context) -> Result<Vec<u8>> {
    let mut index = 0;
    while index < entries.len() {
        context.check(LimitField::InputBytes, entries[index].0.len() as u64)?;
        index += 1;
    }
    let mut writer = Writer::scratch();
    writer.size(entries.len() as u64, context)?;
    write_scope_entries(entries, &mut writer, context)?;
    Ok(writer.into_bytes())
}

/// Writes each entry of a scope, its name and its mask, for one unit each.
fn write_scope_entries(
    entries: &[(String, u8)],
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    let mut index = 0;
    while index < entries.len() {
        context.charge(1)?;
        writer.identifier(&entries[index].0, context)?;
        writer.byte(entries[index].1, context)?;
        index += 1;
    }
    Ok(())
}

/// Writes each exponent with the next one of `terms`, its coefficient.
fn write_coefficients(
    exponents: &[i64],
    terms: &mut Vec<Term>,
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    let mut index = 0;
    while index < exponents.len() {
        writer.exponent(exponents[index], context)?;
        write_term(next_term(terms)?, writer, context)?;
        index += 1;
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Reading

/// A node as it was read.
pub(super) struct WireNode {
    /// Its own data.
    pub(super) part: TermPart,
    /// The position in the payload of the first byte after its shape byte.
    start: usize,
}

/// What was read of a payload: its nodes in the order of the wire and its
/// other fields.
pub(super) struct ReadPayload {
    pub(super) nodes: Vec<WireNode>,
    pub(super) fields: PlainFields,
}

/// Nodes of one class and level that are still to be read one after another.
#[derive(Clone, Copy)]
struct NodeRun {
    class: NodeClass,
    level: u64,
    /// How many are left, at least 1.
    left: usize,
}

/// The state of the reading of one payload.
struct PayloadReader<'a> {
    reader: Reader<'a>,
    /// The storage cost of what was read.
    meter: CostMeter,
    /// The deepest level of the nodes that were read.
    depth: u64,
    /// The part of the cost that the scope added.
    scope_cost: Storage,
    /// The nodes still to come, the next ones last.
    pending: Vec<NodeRun>,
    nodes: Vec<WireNode>,
    fields: PlainFields,
}

/// What the payload of `kind` whose bytes are `payload` holds. The caller
/// charged the bytes, one unit for each, and `held` is the cost of what stands
/// around the payload. The fields are `Fault(InvalidEncoding)` for bytes that
/// are not such fields whatever the limits are.
///
/// # Errors
///
/// `ResourceLimit` for a field, a depth or a storage cost above its limit, at
/// the first one in the order of the wire; and the request failures of the
/// charges.
pub(super) fn read_payload(
    kind: StructuredKind,
    payload: &[u8],
    held: Storage,
    context: &mut Context,
) -> Result<PayloadRead<ReadPayload>> {
    let mut state = PayloadReader::new(started(payload, held, context)?);
    let read = state.read_to_end(kind, context);
    let read = state.position().finished(read)?;
    Ok(PayloadRead {
        fields: match read.fields {
            Ok(()) => Ok(ReadPayload {
                nodes: state.nodes,
                fields: state.fields,
            }),
            Err(fault) => Err(fault),
        },
        cost: read.cost,
        depth: read.depth,
    })
}

/// The start of reading `payload` inside a value that costs `held` so far, after
/// the check of the least cost.
///
/// # Errors
///
/// `ResourceLimit` for `max_nodes` or `max_storage_bytes`.
pub(super) fn started<'a>(
    payload: &'a [u8],
    held: Storage,
    context: &Context,
) -> Result<FieldReader<'a>> {
    check_beside(held, LEAST_COST, context)?;
    Ok(FieldReader {
        reader: Reader::new(payload),
        meter: CostMeter::comparing(held),
        depth: 0,
    })
}

/// Reads an option byte and, when it says so, a condition, which end the payload
/// of `state`; gives the nodes of the condition, none without one.
///
/// # Errors
///
/// As the fields and the errors of [`read_payload`].
pub(super) fn read_optional_condition(
    state: &mut FieldReader<'_>,
    context: &mut Context,
) -> Result<Vec<WireNode>> {
    let mut condition = PayloadReader::new(*state);
    let read = condition.read_field(PayloadField::OptionalCondition, context);
    *state = condition.position();
    read?;
    state.reader.finish()?;
    Ok(condition.nodes)
}

impl<'a> PayloadReader<'a> {
    /// The reading that goes on after what `state` has read.
    const fn new(state: FieldReader<'a>) -> Self {
        Self {
            reader: state.reader,
            meter: state.meter,
            depth: state.depth,
            scope_cost: Storage::ZERO,
            pending: Vec::new(),
            nodes: Vec::new(),
            fields: PlainFields::new(),
        }
    }

    /// How far the reading has come.
    const fn position(&self) -> FieldReader<'a> {
        FieldReader {
            reader: self.reader,
            meter: self.meter,
            depth: self.depth,
        }
    }
}

impl PayloadReader<'_> {
    /// Reads the whole payload of `kind`.
    fn read_to_end(&mut self, kind: StructuredKind, context: &mut Context) -> Result<()> {
        if let StructuredKind::OneShape(shape) = kind {
            self.read_node(shape, 1, context)?;
            self.read_pending(context)?;
        }
        self.read_fields(payload_fields(kind), context)?;
        self.reader.finish()
    }

    /// Adds `cost` and checks the sum, the nodes before the bytes.
    fn add(&mut self, cost: Storage, context: &Context) -> Result<()> {
        self.meter.add(cost, context)
    }

    /// Reads the fields of `schema` in their order.
    fn read_fields(&mut self, schema: &[PayloadField], context: &mut Context) -> Result<()> {
        let mut index = 0;
        while index < schema.len() {
            self.read_field(schema[index], context)?;
            index += 1;
        }
        Ok(())
    }

    /// Reads one field.
    fn read_field(&mut self, field: PayloadField, context: &mut Context) -> Result<()> {
        match field {
            PayloadField::Node(class) => self.read_term(class, context),
            PayloadField::OptionalCondition => {
                if self.read_option()? {
                    self.read_term(NodeClass::Condition, context)
                } else {
                    Ok(())
                }
            }
            PayloadField::Scope => {
                let before = self.meter.cost();
                self.fields.scope = read_scope(&mut self.meter, &mut self.reader, context)?;
                self.scope_cost = self.meter.cost().saturating_sub(before);
                Ok(())
            }
            PayloadField::Variable => {
                let name = read_name(&mut self.reader, context)?;
                self.add(Storage::new(0, name.len() as u64), context)?;
                self.fields.variable = name;
                Ok(())
            }
            PayloadField::Order => {
                self.fields.order =
                    self.reader
                        .bounded_size(LimitField::Exponent, MAX_SERIES_POWER, context)?;
                Ok(())
            }
            PayloadField::Coefficients => {
                if self.read_option()? {
                    let count = self.reader.count(self.meter.used_nodes(), context)?;
                    let exponents = self.read_coefficients(count, context)?;
                    self.fields.exponents = Some(exponents);
                }
                Ok(())
            }
            PayloadField::DecisionCost => self.add(LEAST_COST, context),
            PayloadField::SecondScopeCost => self.add(self.scope_cost, context),
            PayloadField::FieldFields => {
                let field = read_field(&mut self.meter, &mut self.reader, context)?;
                self.fields.field = Some(field);
                Ok(())
            }
            PayloadField::Remainder => self.read_remainder(context),
            PayloadField::PairCost => self.add(PAIR_COST, context),
        }
    }

    /// Reads the element of the number field that was read before it: the count
    /// and the terms, each below the degree of the field.
    fn read_remainder(&mut self, context: &mut Context) -> Result<()> {
        let degree = match &self.fields.field {
            Some(field) => field.degree(),
            None => return Err(broken("an element without its number field")),
        };
        let count = self.reader.count(self.meter.used_nodes(), context)? as u64;
        if count == 0 {
            self.add(ZERO_COST, context)?;
        }
        let (meter, reader) = (&mut self.meter, &mut self.reader);
        let element = read_terms(count, degree, false, meter, reader, context)?;
        add_constant_name(&element, meter, context)?;
        self.fields.element = Some(element);
        Ok(())
    }

    /// Reads an option byte: whether the field follows.
    fn read_option(&mut self) -> Result<bool> {
        match self.reader.byte()? {
            ABSENT => Ok(false),
            PRESENT => Ok(true),
            _ => Err(invalid("unassigned code of an optional field")),
        }
    }

    /// Reads `count` coefficients of a series, each after its exponent;
    /// returns the exponents.
    fn read_coefficients(&mut self, count: usize, context: &mut Context) -> Result<Vec<i64>> {
        let mut exponents = Vec::new();
        while exponents.len() < count {
            let exponent = self.read_series_exponent(exponents.last().copied(), context)?;
            exponents.push(exponent);
            self.add(COEFFICIENT_COST, context)?;
            self.read_term(NodeClass::Value, context)?;
        }
        Ok(exponents)
    }

    /// Reads an exponent of a series, less than its order and above the one
    /// before it.
    fn read_series_exponent(&mut self, previous: Option<i64>, context: &Context) -> Result<i64> {
        let exponent = self.reader.exponent(MAX_SERIES_POWER, context)?;
        // The order was read with the same bound, far below the largest i64.
        if exponent >= self.fields.order as i64 {
            return Err(invalid("an exponent of a series is not below its order"));
        }
        match previous {
            Some(previous) if previous >= exponent => Err(invalid(
                "the exponents of a series are not in strictly ascending order",
            )),
            Some(_) | None => Ok(exponent),
        }
    }

    /// Reads one term of `class` with all its nodes.
    fn read_term(&mut self, class: NodeClass, context: &mut Context) -> Result<()> {
        self.push_run(class, 1, 1);
        self.read_pending(context)
    }

    /// Reads the pending nodes and all that come below them.
    fn read_pending(&mut self, context: &mut Context) -> Result<()> {
        while let Some((class, level)) = self.next_node() {
            let shape = self.reader.byte()?;
            check_class(shape, class)?;
            self.read_node(shape, level, context)?;
        }
        Ok(())
    }

    /// The class and the level of the next node, if any is pending.
    fn next_node(&mut self) -> Option<(NodeClass, u64)> {
        match self.pending.pop() {
            Some(run) => {
                self.push_run(run.class, run.level, run.left - 1);
                Some((run.class, run.level))
            }
            None => None,
        }
    }

    /// Puts `count` nodes before the pending ones; a count of 0 adds nothing.
    fn push_run(&mut self, class: NodeClass, level: u64, count: usize) {
        if count > 0 {
            self.pending.push(NodeRun {
                class,
                level,
                left: count,
            });
        }
    }

    /// Reads the own data of the node of the shape `shape` at `level`, checks
    /// its depth, adds its cost, and puts its children before the pending
    /// nodes. A number, a symbol or a constant is a node of its own level; the
    /// symbols and the order of a formal call lie one level below it.
    fn read_node(&mut self, shape: u8, level: u64, context: &mut Context) -> Result<()> {
        let start = self.reader.position();
        let used = self.meter.used_nodes();
        let part = read_part(shape, used, &mut self.reader, context)?;
        let deepest = level.saturating_add(part.levels()).saturating_sub(1);
        context.check(LimitField::Depth, deepest)?;
        self.depth = larger(self.depth, deepest);
        self.add(part.cost(), context)?;
        let below = level.saturating_add(1);
        match &part {
            TermPart::Piecewise => {
                self.push_run(NodeClass::Value, below, 2);
                self.push_run(NodeClass::Condition, below, 1);
            }
            TermPart::Condition(CondShape::Not | CondShape::And | CondShape::Or, _) => {
                self.push_run(NodeClass::Condition, below, part.children());
            }
            _ => self.push_run(NodeClass::Value, below, part.children()),
        }
        self.nodes.push(WireNode { part, start });
        Ok(())
    }
}

/// Rejects a condition where a value stands and the reverse.
fn check_class(shape: u8, class: NodeClass) -> Result<()> {
    if is_of_class(shape, class) {
        Ok(())
    } else {
        Err(invalid("a term of the wrong class"))
    }
}

/// Whether a node of the shape `shape` is of `class`.
const fn is_of_class(shape: u8, class: NodeClass) -> bool {
    match class {
        NodeClass::Value => shape != CONDITION_SHAPE,
        NodeClass::Condition => shape == CONDITION_SHAPE,
        NodeClass::Either => true,
    }
}

/// The own data of a node without children that has the shape `shape` and is
/// the whole payload; the depth of the node is checked, its cost is not.
///
/// # Errors
///
/// As [`read_payload`], without those of the storage cost.
pub(super) fn read_leaf(
    shape: u8,
    reader: &mut Reader<'_>,
    context: &mut Context,
) -> Result<WireNode> {
    let start = reader.position();
    let part = read_part(shape, 0, reader, context)?;
    context.check(LimitField::Depth, part.levels())?;
    Ok(WireNode { part, start })
}

/// Reads a scope: the count, and then each entry, a name above the one before it
/// and a mask, one of those that a scope can hold. Whether the cost is compared
/// with the limits as it grows is up to `meter`.
///
/// # Errors
///
/// `Fault(InvalidEncoding)` for an entry that no scope has; and `ResourceLimit`
/// for the count, a name or, when `meter` compares it, the cost.
pub(super) fn read_scope(
    meter: &mut CostMeter,
    reader: &mut Reader<'_>,
    context: &Context,
) -> Result<Vec<(String, u8)>> {
    let count = reader.count(meter.used_nodes(), context)?;
    meter.add(SCOPE_COST, context)?;
    let mut entries: Vec<(String, u8)> = Vec::new();
    while entries.len() < count {
        let name = read_name(reader, context)?;
        if let Some((previous, _)) = entries.last() {
            check_ascending_name(previous, &name)?;
        }
        let mask = reader.byte()?;
        if Assumptions::mask_basis(mask).is_none() {
            return Err(invalid("a class mask that no assumption scope holds"));
        }
        meter.add(Storage::new(1, name.len() as u64 + 1), context)?;
        entries.push((name, mask));
    }
    Ok(entries)
}

// ---------------------------------------------------------------------------
// Validating the nodes again

/// The terms that have been built and the nodes whose children are not
/// complete.
struct TermStack {
    /// The finished terms, each the root of a subtree of the payload.
    terms: Vec<Term>,
    /// The nodes that wait for their children, the innermost last.
    open: Vec<OpenNode>,
}

/// A node that waits for its children.
#[derive(Clone, Copy)]
struct OpenNode {
    /// Its position among the nodes.
    node: usize,
    /// The number of terms that were finished before its first child.
    first: usize,
}

/// The terms of `nodes`, which were read from `payload`, or `None` when one of
/// them is not canonical.
///
/// The constructors of the library build each node after its children. As soon
/// as the outermost node of a term is built, the term is compared with the
/// bytes by writing it again, and the first term that differs ends the
/// validation. A canonical term consists of canonical terms, so the outermost
/// node is as it was read exactly when every node below it was, and one pass
/// over the term compares them all, whatever the depth.
///
/// Every step follows from the bytes and from the steps before it, never from
/// a limit, and the first one that fails decides the outcome. So a larger limit
/// never turns `None` or terms into an exceeded limit.
///
/// # Errors
///
/// `ResourceLimit` when a constructor or the comparison exceeds a limit;
/// `Fault(Internal)` for a broken invariant; and the request failures of the
/// charges, which are those of the constructors, one unit per node, and those
/// of the writer.
pub(super) fn rebuild(
    nodes: &[WireNode],
    payload: &[u8],
    context: &mut Context,
) -> Result<Option<Vec<Term>>> {
    settled(build_terms(nodes, payload, context))
}

/// The terms of `nodes`, each node built as soon as its children are complete.
fn build_terms(nodes: &[WireNode], payload: &[u8], context: &mut Context) -> Result<Vec<Term>> {
    let mut stack = TermStack {
        terms: Vec::new(),
        open: Vec::new(),
    };
    let mut index = 0;
    while index < nodes.len() {
        context.charge(1)?;
        stack.open.push(OpenNode {
            node: index,
            first: stack.terms.len(),
        });
        close_finished(nodes, payload, &mut stack, context)?;
        index += 1;
    }
    Ok(stack.terms)
}

/// Builds the innermost open nodes whose children are complete, and compares a
/// term with the bytes when its outermost node is built.
fn close_finished(
    nodes: &[WireNode],
    payload: &[u8],
    stack: &mut TermStack,
    context: &mut Context,
) -> Result<()> {
    while let Some(open) = finished_node(nodes, stack) {
        let node = &nodes[open.node];
        let term = match node.part.join(&stack.terms[open.first..], context)? {
            Some(term) => term,
            None => return Err(invalid("no root of an irreducible polynomial")),
        };
        stack.open.pop();
        if stack.open.is_empty() {
            check_as_read(&term, node, payload, context)?;
        }
        stack.terms.truncate(open.first);
        stack.terms.push(term);
    }
    Ok(())
}

/// The innermost open node when its children are complete.
fn finished_node(nodes: &[WireNode], stack: &TermStack) -> Option<OpenNode> {
    match stack.open.last() {
        Some(open) if stack.terms.len() - open.first == nodes[open.node].part.children() => {
            Some(*open)
        }
        Some(_) | None => None,
    }
}

/// Rejects a `term` that does not have the shape of `node` and the bytes that
/// start there: a term says where it ends, so no other term begins with its
/// bytes.
fn check_as_read(
    term: &Term,
    node: &WireNode,
    payload: &[u8],
    context: &mut Context,
) -> Result<()> {
    let mut writer = Writer::scratch();
    let same = write_shape(shape_byte(&node.part), term, &mut writer, context)?;
    if same && payload[node.start..].starts_with(&writer.into_bytes()) {
        Ok(())
    } else {
        Err(invalid("a term that is not canonical"))
    }
}

/// `result`, with `None` for a fault that says that the library has no such
/// value. Request failures, exceeded limits and `Fault(Internal)` stay errors.
pub(super) fn settled<T>(result: Result<T>) -> Result<Option<T>> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(error) => match error.kind() {
            ErrorKind::Fault(FaultKind::Internal)
            | ErrorKind::ResourceLimit
            | ErrorKind::Cancelled
            | ErrorKind::DeadlineExceeded => Err(error),
            ErrorKind::Fault(_) => Ok(None),
        },
    }
}

/// The fault of a broken invariant of the encoding.
pub(super) fn broken(message: &str) -> Error {
    Error::new(FaultKind::Internal, None, message)
}
