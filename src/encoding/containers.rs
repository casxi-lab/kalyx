//! The strict decoder of the values that hold other values, of programs and of
//! strings.
//!
//! [`read_nested`] is one loop over a stack of the open values, so no nesting
//! of the input uses the native stack. Each value goes through the same steps:
//! its tag, its depth, its own cost, the count of its parts, and then the parts
//! one after another. An atom is read as if it stood alone, except that its cost
//! is compared together with that of everything before it; the levels around it
//! are added to its depth afterwards. Nothing is allocated by a declared count.
//!
//! An atom that the library cannot hold does not end the reading. A `truth`
//! takes its place, so that every limit that the input reaches is reported
//! before the fault, and the value is rejected after the last byte.
//!
//! The parts are moved into their container, and a [`Value`] is made only of the
//! whole value and of a value that a stage holds or a function has captured, so
//! the work is linear in the nesting.

use super::codes::LIST_TAG;
use super::fields::{Standing, larger};
use super::keys::{read_key_after, read_name_after};
use super::payload::broken;
use super::programs::{is_accepted_head, read_body, read_head, read_program};
use super::reader::Reader;
use super::stages::StageTable;
use super::{AtomKind, CoveredKind, NestingKind, covered_kind, invalid, read_atom};
use crate::context::Storage;
use crate::program::{CompiledFunction, CompiledProgram, UserFunction};
use crate::value::{
    Key, KindDescriptor, MapKey, Tree, Value, container, finished, grow, resolve_constructible_tag,
};
use crate::{Context, LimitField, Result, Truth};

/// The work of opening and of closing a value with parts, and of a string.
const VALUE_CHARGE: u64 = 1;

/// What can stand where a value is read.
#[derive(Clone, Copy)]
pub(super) enum Wanted {
    /// A value of any kind.
    Any,
    /// The list that a stage goes through.
    Source,
    /// The function that a stage applies, without its tag.
    Function,
}

/// The input that is left and the storage cost of what was read of the value.
pub(super) struct Input<'a> {
    pub(super) reader: Reader<'a>,
    pub(super) cost: Storage,
}

impl Input<'_> {
    /// Adds `part` to the cost.
    ///
    /// # Errors
    ///
    /// `ResourceLimit` for `max_nodes`, or else for `max_storage_bytes`.
    pub(super) fn take(&mut self, part: Storage, context: &Context) -> Result<()> {
        self.cost = grow(self.cost, part, context)?;
        Ok(())
    }
}

/// A value that was read, with its depth.
pub(super) struct Part {
    pub(super) tree: Tree<Value>,
    pub(super) depth: u64,
}

/// What was read of an open value.
enum OpenContent {
    List(Vec<Tree<Value>>),
    Tuple(Vec<Tree<Value>>),
    Record(Vec<String>, Vec<Tree<Value>>),
    Map(Vec<MapKey>, Vec<Tree<Value>>),
    Iterator(StageTable),
    /// The captured values of a function.
    Function(CompiledFunction, Vec<String>, Vec<Value>),
}

/// A value whose parts are being read.
struct OpenValue {
    content: OpenContent,
    /// How many parts have not begun yet.
    left: usize,
    /// The levels around the value.
    around: u64,
    /// The largest depth of the values inside; a stage table has its own.
    deepest: u64,
}

/// The next step of the reading.
enum ReadStep {
    /// Read a value with this many levels around it.
    Read(Wanted, u64),
    /// Put this value where it belongs.
    Place(Part),
    /// Go on with the innermost open value.
    Continue,
}

/// A value that is being read.
struct NestedReader<'a> {
    input: Input<'a>,
    /// The open values, the innermost last.
    open: Vec<OpenValue>,
    /// Whether some atom, function or program is one that the library cannot
    /// hold.
    is_rejected: bool,
    /// The whole value, once it was read.
    root: Option<Tree<Value>>,
}

/// Reads the payload of a string or of a value with parts of the kind `covered`,
/// which ends the input of `reader`; `None` when the library cannot hold it or an
/// atom in it.
///
/// Charges one unit for a string and for opening and closing each value with
/// parts, for reading a program, for each node of its syntax and that of a
/// function, the comparisons of the names and keys, the charges of each atom and
/// of each stage, and those of the constructors of the value.
///
/// # Errors
///
/// `Fault(InvalidEncoding)` for bytes that are not such a payload whatever the
/// limits are; `Fault(Unsupported)` for a reserved tag; `ResourceLimit` for the
/// first field, depth or storage cost above its limit in the order of the wire;
/// and the request failures of the charges.
pub(super) fn read_nested(
    covered: CoveredKind,
    reader: Reader<'_>,
    context: &mut Context,
) -> Result<Option<Value>> {
    let mut state = NestedReader {
        input: Input {
            reader,
            cost: Storage::ZERO,
        },
        open: Vec::new(),
        is_rejected: false,
        root: None,
    };
    let mut step = state.begin(covered, 0, context)?;
    while let Some(next) = state.advance(step, context)? {
        step = next;
    }
    state.input.reader.finish()?;
    match state.root {
        Some(_) if state.is_rejected => Ok(None),
        Some(root) => Ok(Some(finished(root, context)?)),
        None => Err(broken("a value without its root")),
    }
}

impl NestedReader<'_> {
    /// Does `step` and returns the one after it, or `None` when the whole value
    /// was read.
    fn advance(&mut self, step: ReadStep, context: &mut Context) -> Result<Option<ReadStep>> {
        match step {
            ReadStep::Read(wanted, around) => Ok(Some(self.read(wanted, around, context)?)),
            ReadStep::Place(part) => match self.open.pop() {
                Some(open) => Ok(Some(self.place(open, part, context)?)),
                None => {
                    self.root = Some(part.tree);
                    Ok(None)
                }
            },
            ReadStep::Continue => match self.open.pop() {
                Some(open) => Ok(Some(self.go_on(open, context)?)),
                None => Err(broken("a part without its value")),
            },
        }
    }

    /// Reads the tag of a value inside another one, which the function of a stage does
    /// not have, and the value as far as [`begin`](Self::begin) does.
    fn read(&mut self, wanted: Wanted, around: u64, context: &mut Context) -> Result<ReadStep> {
        if matches!(wanted, Wanted::Function) {
            return self.begin(CoveredKind::Nesting(NestingKind::Function), around, context);
        }
        let kind = resolve_constructible_tag(self.input.reader.byte()?)?;
        if matches!(wanted, Wanted::Source) && kind.tag() != LIST_TAG {
            return Err(invalid("the source of a stage is not a list"));
        }
        match covered_kind(kind)? {
            CoveredKind::Atom(atom) => self.read_atom_inside(atom, kind, around, context),
            covered => self.begin(covered, around, context),
        }
    }

    /// Reads an atom inside another value, with `around` levels around it.
    fn read_atom_inside(
        &mut self,
        atom: AtomKind,
        kind: KindDescriptor,
        around: u64,
        context: &mut Context,
    ) -> Result<ReadStep> {
        let standing = Standing::Inside(self.input.cost);
        let read = read_atom(atom, kind, standing, &mut self.input.reader, context)?;
        self.input.take(read.cost, context)?;
        context.check(LimitField::Depth, around.saturating_add(read.depth))?;
        let value = match read.value {
            Some(value) => value,
            None => {
                self.is_rejected = true;
                Value::from_truth(Truth::Unknown, context)?
            }
        };
        Ok(ReadStep::Place(Part {
            tree: Tree::Atom(value),
            depth: read.depth,
        }))
    }

    /// Reads a string or a program, or opens a value with parts, after its tag,
    /// with `around` levels around it.
    fn begin(
        &mut self,
        covered: CoveredKind,
        around: u64,
        context: &mut Context,
    ) -> Result<ReadStep> {
        context.charge(VALUE_CHARGE)?;
        let content = match covered {
            CoveredKind::Text => {
                let text = self.input.reader.text(context)?;
                let bytes = Storage::new(0, text.len() as u64);
                self.input
                    .take(container().saturating_add(bytes), context)?;
                return Ok(ReadStep::Place(Part {
                    tree: Tree::Text(String::from(text)),
                    depth: 0,
                }));
            }
            CoveredKind::Nesting(NestingKind::List) => OpenContent::List(Vec::new()),
            CoveredKind::Nesting(NestingKind::Tuple) => OpenContent::Tuple(Vec::new()),
            CoveredKind::Nesting(NestingKind::Record) => {
                OpenContent::Record(Vec::new(), Vec::new())
            }
            CoveredKind::Nesting(NestingKind::Map) => OpenContent::Map(Vec::new(), Vec::new()),
            CoveredKind::Nesting(NestingKind::Iterator) => OpenContent::Iterator(StageTable::new()),
            CoveredKind::Nesting(NestingKind::Function) => {
                return self.begin_function(around, context);
            }
            CoveredKind::Nesting(NestingKind::Program) => {
                let read = read_program(around, &mut self.input, context)?;
                self.is_rejected |= !read.is_accepted;
                let program = CompiledProgram::from_nodes(read.nodes);
                let value = Value::from_program(program, context)?;
                let Some(depth) = value.program_depth() else {
                    return Err(broken("a program of another kind"));
                };
                let tree = Tree::Atom(value);
                return Ok(ReadStep::Place(Part { tree, depth }));
            }
            CoveredKind::Atom(_) => return Err(broken("an atom that is read as a container")),
        };
        context.check(LimitField::Depth, around.saturating_add(1))?;
        self.input.take(container(), context)?;
        self.open_value(content, around, context)
    }

    /// Reads a function up to the captured values, with `around` levels around
    /// it.
    fn begin_function(&mut self, around: u64, context: &mut Context) -> Result<ReadStep> {
        let inside = around.saturating_add(1);
        context.check(LimitField::Depth, inside)?;
        let mut head = read_head(&mut self.input, context)?;
        let body = read_body(head.body, inside, &mut self.input, context)?;
        self.is_rejected |= !(is_accepted_head(&head) && body.is_accepted);
        head.body = head.body.at(body.nodes.len().saturating_sub(1));
        let definition = CompiledFunction::from_nodes(head, body.nodes);
        let content = OpenContent::Function(definition, Vec::new(), Vec::new());
        self.open_value(content, around, context)
    }

    /// Reads how many parts the value has that `content` begins, and opens it.
    fn open_value(
        &mut self,
        content: OpenContent,
        around: u64,
        context: &Context,
    ) -> Result<ReadStep> {
        let left = self.input.reader.count(self.input.cost.nodes, context)?;
        self.open.push(OpenValue {
            content,
            left,
            around,
            deepest: 0,
        });
        Ok(ReadStep::Continue)
    }

    /// Goes on with `open`, the innermost open value: reads what stands before
    /// its next part, or closes it.
    fn go_on(&mut self, mut open: OpenValue, context: &mut Context) -> Result<ReadStep> {
        if open.left == 0 {
            context.charge(VALUE_CHARGE)?;
            return Ok(ReadStep::Place(open.close(context)?));
        }
        open.left -= 1;
        let input = &mut self.input;
        let wanted = match &mut open.content {
            OpenContent::List(_) | OpenContent::Tuple(_) => Some(Wanted::Any),
            OpenContent::Record(names, _) | OpenContent::Function(_, names, _) => {
                let name = read_name_after(names.last(), &mut input.reader, context)?;
                input.take(Storage::new(0, name.logical_bytes()), context)?;
                names.push(name);
                Some(Wanted::Any)
            }
            OpenContent::Map(keys, _) => {
                let key = read_key_after(keys.last(), &mut input.reader, context)?;
                input.take(Storage::new(0, key.logical_bytes()), context)?;
                keys.push(key);
                Some(Wanted::Any)
            }
            OpenContent::Iterator(table) => table.begin_row(open.around, input, context)?,
        };
        Ok(self.waiting(open, wanted))
    }

    /// Puts `part` into `open`, the value around it.
    fn place(
        &mut self,
        mut open: OpenValue,
        part: Part,
        context: &mut Context,
    ) -> Result<ReadStep> {
        open.deepest = larger(open.deepest, part.depth);
        let wanted = match &mut open.content {
            OpenContent::List(values)
            | OpenContent::Tuple(values)
            | OpenContent::Record(_, values)
            | OpenContent::Map(_, values) => {
                values.push(part.tree);
                None
            }
            OpenContent::Iterator(table) => {
                table.place(part, open.around, &mut self.input, context)?
            }
            OpenContent::Function(_, _, values) => {
                values.push(finished(part.tree, context)?);
                None
            }
        };
        Ok(self.waiting(open, wanted))
    }

    /// Opens `open` again and returns the step that reads the value that it
    /// waits for, if there is one, and goes on with it otherwise.
    fn waiting(&mut self, open: OpenValue, wanted: Option<Wanted>) -> ReadStep {
        let around = open.around.saturating_add(1);
        self.open.push(open);
        match wanted {
            Some(wanted) => ReadStep::Read(wanted, around),
            None => ReadStep::Continue,
        }
    }
}

impl OpenValue {
    /// The value, whose parts were all read.
    fn close(self, context: &mut Context) -> Result<Part> {
        let depth = self.deepest.saturating_add(1);
        let tree = match self.content {
            OpenContent::List(values) => Tree::List(values),
            OpenContent::Tuple(values) => Tree::Tuple(values),
            OpenContent::Record(names, values) => Tree::Record(names, values),
            OpenContent::Map(keys, values) => Tree::Map(keys, values),
            OpenContent::Iterator(table) => return table.close(context),
            OpenContent::Function(definition, names, values) => {
                let captures = names.into_iter().zip(values).collect();
                let function = UserFunction::new(definition, captures, context)?;
                // The body can be deeper than every captured value. The function knows
                // the depth of its body, but not that of a term that it has captured.
                let depth = larger(depth, function.closure.depth);
                let tree = Tree::Atom(Value::from_user_function(function, context)?);
                return Ok(Part { tree, depth });
            }
        };
        Ok(Part { tree, depth })
    }
}
