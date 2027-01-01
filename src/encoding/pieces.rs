//! The walk of the encoder over a string, a program or a value that holds other
//! values.
//!
//! [`list_pieces`] goes through the value once, in the order of the wire and with
//! an explicit stack. It compares every field with its limit and lists what is to
//! be written; the depth and the storage cost of the whole value are compared
//! after the walk, and [`write_pieces`] writes only what has passed all checks.
//!
//! The stages of an iterator may be shared, while its table writes each one
//! wherever it stands. The table can therefore be far longer than the value is
//! large in memory, and the charge of every step bounds the walk. The pieces of a
//! value above its storage limits are not kept.

use super::codes::{
    COUNT_STAGE, CURSOR_STAGE, ENUMERATION_STAGE, FILTER_STAGE, MAP_STAGE, RANGE_STAGE,
    REPEAT_STAGE, ZIP_STAGE, enumeration_code,
};
use super::fields::larger;
use super::keys::{check_key, write_key};
use super::payload::broken;
use super::programs::{list_head, list_syntax};
use super::writer::Writer;
use super::{CoveredKind, Payload, checked_payload, covered_kind, write_content};
use crate::context::StorageCost;
use crate::number::Integer;
use crate::program::UserFunction;
use crate::value::{
    KIND_LIST, KIND_MAP, KIND_RECORD, KIND_TEXT, KIND_TUPLE, MapKey, Node, Stage, Tree, Value,
    check_depth,
};
use crate::{Context, LimitField, LimitScope, Result};

/// The work of one step of the walk.
const STEP_CHARGE: u64 = 1;

/// A part of an encoding, whose fields meet their limits.
pub(super) enum Piece<'a> {
    Byte(u8),
    Size(u64),
    Integer(&'a Integer),
    /// A number without a sign.
    Natural(&'a Integer),
    Text(&'a str),
    Key(&'a MapKey),
    Positions(&'a [usize]),
    /// The tag and the payload of a value without values inside.
    Atom(u8, Payload<'a>),
}

/// The keys of the values of a container.
#[derive(Clone, Copy)]
enum Keys<'a> {
    /// A list or a tuple has none.
    None,
    Names(&'a [String]),
    Typed(&'a [MapKey]),
}

/// What is still to be visited, with the levels around it where it has some.
enum Visit<'a> {
    Value(&'a Value, u64),
    /// The values of a container from a position on.
    Trees(&'a [Tree<Value>], Keys<'a>, usize, u64),
    /// Values side by side from a position on.
    Values(&'a [Value], usize, u64),
    /// The captured values of a function with their names, from a position on.
    Captures(&'a [String], &'a [Value], usize, u64),
    /// The stages of a tree.
    Stages(&'a Node, u64),
    /// The row of a stage whose sides or whose source were visited.
    Row(&'a Node, u64),
    /// The end of the table of an iterator.
    TableEnd,
    /// A piece that stands behind a value.
    Behind(Piece<'a>),
}

/// The stage table that is being written.
struct RowTable {
    /// The position of the piece with the number of the rows.
    count: usize,
    /// The number of the rows so far.
    rows: u64,
    /// The last rows of the trees that no row has named yet.
    roots: Vec<u64>,
}

/// The walk over a value.
pub(super) struct Walk<'a> {
    /// What is to be written, for a value that [`fits`](Self::fits).
    pub(super) pieces: Vec<Piece<'a>>,
    /// Whether the storage cost of the whole value meets its limits, which bounds
    /// the number of the pieces. One that does not is only checked.
    fits: bool,
    /// What is still to be visited, the next one last.
    work: Vec<Visit<'a>>,
    /// The tables of the open iterators, the innermost last.
    tables: Vec<RowTable>,
    /// The deepest level of a term in the value.
    deepest: u64,
}

/// The pieces of the encoding of `value` from its tag on, after the checks of its
/// fields in the order of the wire, of its depth and of its storage cost.
///
/// Charges one unit for each step of the walk, for each node of the syntax of a
/// function or a program and for each step of the check of the depth, and for each
/// atom as [`checked_payload`].
///
/// # Errors
///
/// `Fault(Unsupported)` for a value inside of a kind that the encoding does not
/// cover and `Fault(InvalidEncoding)` for one whose payload is not of its kind,
/// where the walk meets it; `ResourceLimit` for the first field, or else for the
/// depth, the nodes or the bytes; and the request failures of the charges.
pub(super) fn list_pieces<'a>(value: &'a Value, context: &mut Context) -> Result<Vec<Piece<'a>>> {
    let mut walk = Walk::new(value, context);
    walk.run(context)?;
    check_depth(value, context)?;
    context.check(LimitField::Depth, walk.deepest)?;
    context.check_storage(value.storage(), LimitScope::Value)?;
    Ok(walk.pieces)
}

impl<'a> Walk<'a> {
    /// The walk over `value`, before its first step.
    pub(super) fn new(value: &'a Value, context: &Context) -> Self {
        let admitted = context.check_storage(value.storage(), LimitScope::Value);
        Self {
            pieces: Vec::new(),
            fits: admitted.is_ok(),
            work: vec![Visit::Value(value, 0)],
            tables: Vec::new(),
            deepest: 0,
        }
    }

    /// Goes through the whole value.
    ///
    /// # Errors
    ///
    /// As [`list_pieces`], apart from the depth and the storage cost.
    pub(super) fn run(&mut self, context: &mut Context) -> Result<()> {
        while let Some(visit) = self.work.pop() {
            context.charge(STEP_CHARGE)?;
            self.visit(visit, context)?;
        }
        Ok(())
    }

    /// Lists `piece`.
    fn add(&mut self, piece: Piece<'a>) {
        if self.fits {
            self.pieces.push(piece);
        }
    }

    fn visit(&mut self, visit: Visit<'a>, context: &mut Context) -> Result<()> {
        match visit {
            Visit::Value(value, around) => self.visit_value(value, around, context),
            Visit::Trees(values, keys, next, around) if next < values.len() => {
                self.work.push(Visit::Trees(values, keys, next + 1, around));
                match keys {
                    Keys::None => {}
                    Keys::Names(names) => self.add_text(&names[next], context)?,
                    Keys::Typed(keys) => {
                        check_key(&keys[next], context)?;
                        self.add(Piece::Key(&keys[next]));
                    }
                }
                self.visit_tree(&values[next], around, context)
            }
            Visit::Values(values, next, around) if next < values.len() => {
                self.work.push(Visit::Values(values, next + 1, around));
                self.visit_value(&values[next], around, context)
            }
            Visit::Captures(names, values, next, around) if next < values.len() => {
                self.work
                    .push(Visit::Captures(names, values, next + 1, around));
                self.add_text(&names[next], context)?;
                self.visit_value(&values[next], around, context)
            }
            Visit::Trees(..) | Visit::Values(..) | Visit::Captures(..) => Ok(()),
            Visit::Stages(node, around) => {
                self.work.push(Visit::Row(node, around));
                let inside = around.saturating_add(1);
                match &node.stage {
                    Stage::Zip { left, right, .. } => {
                        self.work.push(Visit::Stages(right, inside));
                        self.work.push(Visit::Stages(left, inside));
                    }
                    Stage::Map { source, .. } | Stage::Filter { source, .. } => {
                        self.work.push(Visit::Stages(source, inside));
                    }
                    _ => {}
                }
                Ok(())
            }
            Visit::Row(node, around) => {
                self.visit_row(&node.stage, around.saturating_add(1), context)
            }
            Visit::TableEnd => self.end_table(),
            Visit::Behind(piece) => {
                self.add(piece);
                Ok(())
            }
        }
    }

    /// Lists a value of a container.
    fn visit_tree(
        &mut self,
        tree: &'a Tree<Value>,
        around: u64,
        context: &mut Context,
    ) -> Result<()> {
        match tree {
            Tree::Atom(value) => return self.visit_value(value, around, context),
            Tree::Text(text) => {
                self.add(Piece::Byte(KIND_TEXT.tag()));
                self.add_text(text, context)?;
            }
            Tree::List(values) => self.open(KIND_LIST.tag(), values, Keys::None, around),
            Tree::Tuple(values) => self.open(KIND_TUPLE.tag(), values, Keys::None, around),
            Tree::Record(names, values) => {
                self.open(KIND_RECORD.tag(), values, Keys::Names(names), around);
            }
            Tree::Map(keys, values) => {
                self.open(KIND_MAP.tag(), values, Keys::Typed(keys), around);
            }
        }
        Ok(())
    }

    /// Lists a value with `around` levels around it.
    fn visit_value(&mut self, value: &'a Value, around: u64, context: &mut Context) -> Result<()> {
        let tag = value.descriptor().tag();
        if let CoveredKind::Atom(atom) = covered_kind(value.descriptor())? {
            let (payload, depth) = checked_payload(atom, value, false, context)?;
            self.add(Piece::Atom(tag, payload));
            self.deepest = larger(self.deepest, around.saturating_add(depth));
        } else if let Some(iterator) = value.as_iterator() {
            self.add(Piece::Byte(tag));
            self.tables.push(RowTable {
                count: self.pieces.len(),
                rows: 0,
                roots: Vec::new(),
            });
            self.add(Piece::Size(0));
            self.work.push(Visit::TableEnd);
            self.work.push(Visit::Stages(&iterator.root, around));
        } else if let Some(text) = value.as_text() {
            self.add(Piece::Byte(tag));
            self.add_text(text.as_str(), context)?;
        } else if let Some(list) = value.as_list() {
            self.open(tag, &list.0, Keys::None, around);
        } else if let Some(tuple) = value.as_tuple() {
            self.open(tag, &tuple.0, Keys::None, around);
        } else if let Some(record) = value.as_record() {
            self.open(tag, &record.values, Keys::Names(&record.keys), around);
        } else if let Some(map) = value.as_map() {
            self.open(tag, &map.values, Keys::Typed(&map.keys), around);
        } else if let Some(function) = value.as_user_function() {
            self.add(Piece::Byte(tag));
            self.visit_function(function, around, context)?;
        } else if let Some(program) = value.as_program() {
            self.add(Piece::Byte(tag));
            let nodes = program.nodes();
            let mut add = |piece| self.add(piece);
            list_syntax(nodes, nodes.len().saturating_sub(1), &mut add, context)?;
        } else {
            return Err(broken("a value with parts of an unknown form"));
        }
        Ok(())
    }

    /// Lists a function without its tag, and leaves its captured values to be visited.
    fn visit_function(
        &mut self,
        function: &'a UserFunction,
        around: u64,
        context: &mut Context,
    ) -> Result<()> {
        let (definition, nodes) = function.definition().parts();
        let mut add = |piece| self.add(piece);
        list_head(definition, &mut add, context)?;
        list_syntax(nodes, definition.body.root(), &mut add, context)?;
        let (names, values) = (&function.closure.names, &function.closure.values);
        self.add(Piece::Size(values.len() as u64));
        let inside = around.saturating_add(1);
        self.work.push(Visit::Captures(names, values, 0, inside));
        Ok(())
    }

    /// Lists the start of a container, and leaves its values to be visited.
    fn open(&mut self, tag: u8, values: &'a [Tree<Value>], keys: Keys<'a>, around: u64) {
        self.add(Piece::Byte(tag));
        self.add(Piece::Size(values.len() as u64));
        let inside = around.saturating_add(1);
        self.work.push(Visit::Trees(values, keys, 0, inside));
    }

    /// Lists a string or the name of a record entry.
    fn add_text(&mut self, text: &'a str, context: &Context) -> Result<()> {
        context.check(LimitField::InputBytes, text.len() as u64)?;
        self.add(Piece::Text(text));
        Ok(())
    }

    /// Lists an integer of a stage.
    fn add_integer(&mut self, value: &'a Integer, context: &Context) -> Result<()> {
        context.check(LimitField::IntegerBits, value.bits())?;
        self.add(Piece::Integer(value));
        Ok(())
    }

    /// Lists the row of `stage`, whose values have `inside` levels around them.
    fn visit_row(&mut self, stage: &'a Stage, inside: u64, context: &mut Context) -> Result<()> {
        match stage {
            Stage::List { source, position } => {
                self.add(Piece::Byte(CURSOR_STAGE));
                let position = Piece::Size(*position as u64);
                self.work.push(Visit::Behind(position));
                self.work.push(Visit::Value(source, inside));
            }
            Stage::Range { next, end, step } => {
                self.add(Piece::Byte(RANGE_STAGE));
                self.add_integer(next, context)?;
                self.add_integer(end, context)?;
                self.add_integer(step, context)?;
            }
            Stage::Count { next, step } => {
                self.add(Piece::Byte(COUNT_STAGE));
                self.add_integer(next, context)?;
                self.add_integer(step, context)?;
            }
            Stage::Zip { pending, .. } => {
                let (left, right) = self.table()?.sides()?;
                self.add(Piece::Byte(ZIP_STAGE));
                self.add(Piece::Size(left));
                self.add(Piece::Size(right));
                self.add(Piece::Byte(u8::from(pending.is_some())));
                if let Some(value) = pending {
                    self.work.push(Visit::Value(value, inside));
                }
            }
            Stage::Map { function, .. } => {
                self.visit_applied(MAP_STAGE, function, inside, context)?;
            }
            Stage::Filter { function, .. } => {
                self.visit_applied(FILTER_STAGE, function, inside, context)?;
            }
            Stage::Enumeration {
                kind,
                sources,
                k,
                positions,
                done,
                ..
            } => {
                self.add(Piece::Byte(ENUMERATION_STAGE));
                self.add(Piece::Byte(enumeration_code(*kind)));
                self.add(Piece::Size(sources.len() as u64));
                let done = Piece::Byte(u8::from(*done));
                self.work.push(Visit::Behind(done));
                self.work.push(Visit::Behind(Piece::Positions(positions)));
                self.work.push(Visit::Behind(Piece::Size(*k as u64)));
                self.work.push(Visit::Values(sources, 0, inside));
            }
            Stage::Repeat(value) => {
                self.add(Piece::Byte(REPEAT_STAGE));
                self.work.push(Visit::Value(value, inside));
            }
        }
        self.table()?.add_row();
        Ok(())
    }

    /// Lists the row with the tag `stage`, which applies `function` to its source.
    fn visit_applied(
        &mut self,
        stage: u8,
        function: &'a Value,
        inside: u64,
        context: &mut Context,
    ) -> Result<()> {
        let source = self.table()?.source()?;
        self.add(Piece::Byte(stage));
        self.add(Piece::Size(source));
        match function.as_user_function() {
            Some(function) => self.visit_function(function, inside, context),
            None => Err(broken("a stage that applies a value of another kind")),
        }
    }

    /// The innermost open table.
    fn table(&mut self) -> Result<&mut RowTable> {
        match self.tables.last_mut() {
            Some(table) => Ok(table),
            None => Err(broken("a stage outside of an iterator")),
        }
    }

    /// Closes the innermost table and writes the number of its rows.
    fn end_table(&mut self) -> Result<()> {
        match self.tables.pop() {
            Some(table) => {
                if self.fits {
                    self.pieces[table.count] = Piece::Size(table.rows);
                }
                Ok(())
            }
            None => Err(broken("the end of a table that is not open")),
        }
    }
}

impl RowTable {
    /// Counts a row, the last one of its tree.
    fn add_row(&mut self) {
        self.roots.push(self.rows);
        self.rows += 1;
    }

    /// The last row of the latest tree, on which the next row stands.
    fn source(&mut self) -> Result<u64> {
        self.roots
            .pop()
            .ok_or_else(|| broken("a stage without its source"))
    }

    /// The last rows of the two latest trees, which the next row joins.
    fn sides(&mut self) -> Result<(u64, u64)> {
        let right = self.roots.pop();
        match (self.roots.pop(), right) {
            (Some(left), Some(right)) => Ok((left, right)),
            _ => Err(broken("a stage without its sides")),
        }
    }
}

/// Writes `pieces` one after another.
///
/// # Errors
///
/// As [`Writer::natural`].
pub(super) fn write_pieces(
    pieces: &[Piece<'_>],
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    let mut index = 0;
    while index < pieces.len() {
        write_piece(&pieces[index], writer, context)?;
        index += 1;
    }
    Ok(())
}

fn write_piece(piece: &Piece<'_>, writer: &mut Writer, context: &mut Context) -> Result<()> {
    match piece {
        Piece::Byte(byte) => writer.byte(*byte, context),
        Piece::Size(size) => writer.size(*size, context),
        Piece::Integer(value) => writer.integer(value, context),
        Piece::Natural(value) => writer.natural(value, context),
        Piece::Text(text) => writer.text(text, context),
        Piece::Key(key) => write_key(key, writer, context),
        Piece::Positions(positions) => write_positions(positions, writer, context),
        Piece::Atom(tag, payload) => {
            writer.byte(*tag, context)?;
            write_content(payload, writer, context)
        }
    }
}

fn write_positions(positions: &[usize], writer: &mut Writer, context: &mut Context) -> Result<()> {
    let mut index = 0;
    while index < positions.len() {
        writer.size(positions[index] as u64, context)?;
        index += 1;
    }
    Ok(())
}
