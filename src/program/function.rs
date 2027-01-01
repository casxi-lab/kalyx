//! The values of the kinds `user-function` and `program`.
//!
//! A [`UserFunction`] is a definition with the values that it has captured. The
//! values are those that its free names had when it was made, so a later change
//! of a binding does not reach them. A captured value can be a function again or
//! hold functions, to any depth: a function keeps its cost and its depth, which
//! are computed once when it is made, and the walks that go through captured
//! values are loops, in `src/value/collection/iteration/graph.rs`.

use std::collections::BTreeMap;
use std::fmt;
use std::rc::Rc;

use crate::context::{Storage, StorageCost};
use crate::value::{
    Value, add_cost, admitted, check_depth, compare_keys, is_identifier, release_captures,
};
use crate::{Context, Error, FaultKind, LimitField, LimitScope, Result};

use super::calls::Calls;
use super::measure::{measure, program_cost};
use super::{CompiledFunction, CompiledNode, CompiledProgram, FnBody, FunctionDefinition, display};

/// A user function with the values that it has captured.
///
/// It is immutable, and a copy takes constant time and shares everything. Two
/// functions have equal stored forms when their definitions are equal and they
/// have captured equal stored forms under the same names.
#[derive(Clone)]
pub struct UserFunction {
    pub(crate) closure: Rc<Closure>,
}

/// What a user function holds.
pub(crate) struct Closure {
    definition: CompiledFunction,
    /// The names of the captured values, in strictly ascending order.
    pub(crate) names: Vec<String>,
    /// The captured values, in the order of their names.
    pub(crate) values: Vec<Value>,
    /// The calls of user functions in the body, for the machine.
    pub(super) calls: Calls,
    /// The cost of the definition and of the captures.
    cost: Storage,
    /// The nodes and bytes of the definition alone.
    size: u64,
    /// One more than the deepest of the body and the captured values.
    pub(crate) depth: u64,
}

impl UserFunction {
    /// The function of `definition` that has captured `captures`.
    ///
    /// Nothing compares the names with those that are free in the definition: a
    /// captured value that the body does not read changes nothing in a call.
    /// Charges one unit for each node of the body, and for each captured value
    /// one unit for each byte of its name and the walk over its nesting.
    ///
    /// ```
    /// use std::collections::BTreeMap;
    ///
    /// use kalyx::context::CancelFlag;
    /// use kalyx::program::UserFunction;
    /// use kalyx::syntax::{UserCallTable, parse_user_function};
    /// use kalyx::value::Value;
    /// use kalyx::{Context, Limits, Truth};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// let calls = UserCallTable::new();
    /// let definition = parse_user_function("fn f(x)=a*(x+1.50)", &calls, &mut context)?;
    /// let captures = BTreeMap::from([(
    ///     "a".to_owned(),
    ///     Value::from_truth(Truth::True, &mut context)?,
    /// )]);
    /// let function = UserFunction::new(definition, captures, &mut context)?;
    /// let value = Value::from_user_function(function, &mut context)?;
    /// assert_eq!(
    ///     value.display(&mut context)?,
    ///     "fn f(x) = a*(x + 1.5); captures: [a]"
    /// );
    /// # Ok::<(), kalyx::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// `Fault(InvalidBinding)` for a name that is not an identifier;
    /// `ResourceLimit` naming `max_depth`, and then `max_nodes` or
    /// `max_storage_bytes`, when the function with its captures exceeds them;
    /// and the request failures of the charges.
    pub fn new(
        definition: CompiledFunction,
        captures: BTreeMap<String, Value>,
        context: &mut Context,
    ) -> Result<Self> {
        let (nodes, mut deepest) = measure(&definition.nodes, context)?;
        // Exact: the nodes of the definition are in memory.
        let own = definition.definition.own_cost().saturating_add(nodes);
        let size = own.nodes.saturating_add(own.bytes);
        // A captured value can be shared, so the sum can be beyond every limit.
        let mut cost = Ok(own);
        for (name, value) in &captures {
            let bytes = name.len() as u64;
            context.charge(bytes.saturating_add(1))?;
            if !is_identifier(name) {
                return Err(Error::new(
                    FaultKind::InvalidBinding,
                    None,
                    "the name of a captured value is not an identifier",
                ));
            }
            cost = cost
                .and_then(|cost| add_cost(cost, Storage::new(0, bytes)))
                .and_then(|cost| add_cost(cost, value.storage()));
            deepest = deepest.max(check_depth(value, context)?);
        }
        let depth = deepest.saturating_add(1);
        context.check(LimitField::Depth, depth)?;
        let cost = admitted(cost, context)?;
        let (names, values) = captures.into_iter().unzip();
        let calls = Calls::of(&definition.nodes);
        Ok(Self {
            closure: Rc::new(Closure {
                definition,
                names,
                values,
                calls,
                cost,
                size,
                depth,
            }),
        })
    }

    /// The definition, without the captured values.
    #[must_use]
    pub fn definition(&self) -> &CompiledFunction {
        &self.closure.definition
    }

    /// The captured values with their names, in ascending order of the names.
    pub fn captures(&self) -> impl Iterator<Item = (&str, &Value)> {
        let names = self.closure.names.iter().map(String::as_str);
        names.zip(&self.closure.values)
    }

    /// The body, by its root in the nodes of the definition.
    pub(super) fn body(&self) -> FnBody {
        self.closure.definition.definition.body
    }

    /// The value that the function has captured under `name`.
    pub(super) fn captured(&self, name: &str) -> Option<&Value> {
        let names = &self.closure.names;
        let place = names.binary_search_by(|held| held.as_str().cmp(name));
        self.closure.values.get(place.ok()?)
    }

    /// The display text: the definition in its canonical form and the names of
    /// the captured values, whose own text it leaves out.
    pub(crate) fn format_display(&self, context: &mut Context) -> Result<String> {
        display::function_text(&self.closure.definition, &self.closure.names, context)
    }
}

impl StorageCost for UserFunction {
    /// The cost of the function with all that it has captured, in constant
    /// time.
    fn storage(&self) -> Storage {
        self.closure.cost
    }
}

impl fmt::Debug for UserFunction {
    /// The name and the names of the captures. The form is shallow: a debug
    /// form of the captured values would have to walk their nesting.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UserFunction")
            .field("name", &self.closure.definition.name())
            .field("captures", &self.closure.names)
            .finish_non_exhaustive()
    }
}

impl Drop for Closure {
    /// Releases the captured values without native recursion.
    fn drop(&mut self) {
        release_captures(self.take_values());
    }
}

impl Closure {
    /// Moves the captured values out of a function that is being dropped.
    pub(crate) fn take_values(&mut self) -> Vec<Value> {
        std::mem::take(&mut self.values)
    }

    /// Whether the definitions of two functions are equal, and the names of
    /// their captures; charges one unit for each node and byte of the smaller
    /// one before the comparison.
    pub(crate) fn same_definition(&self, other: &Self, context: &mut Context) -> Result<bool> {
        context.charge(self.size.min(other.size))?;
        if self.definition != other.definition || self.names.len() != other.names.len() {
            return Ok(false);
        }
        for (name, other) in self.names.iter().zip(&other.names) {
            if compare_keys(name, other, context)?.is_ne() {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// A program as a value: its block with the cost and the depth, which are
/// computed once.
#[derive(Clone, Debug)]
pub(crate) struct StoredProgram {
    pub(crate) program: CompiledProgram,
    cost: Storage,
    pub(crate) depth: u64,
}

impl StoredProgram {
    /// The value of `program`; charges one unit for each node.
    ///
    /// # Errors
    ///
    /// As [`UserFunction::new`].
    pub(crate) fn new(program: CompiledProgram, context: &mut Context) -> Result<Self> {
        let (nodes, depth) = measure(&program.nodes, context)?;
        let cost = program_cost().saturating_add(nodes);
        context.check(LimitField::Depth, depth)?;
        context.check_storage(cost, LimitScope::Value)?;
        Ok(Self {
            program,
            cost,
            depth,
        })
    }

    /// Whether two programs are equal; charges one unit for each node and byte
    /// of the smaller one before the comparison.
    pub(crate) fn same_program(&self, other: &Self, context: &mut Context) -> Result<bool> {
        let size = |cost: Storage| cost.nodes.saturating_add(cost.bytes);
        context.charge(size(self.cost).min(size(other.cost)))?;
        Ok(self.program == other.program)
    }

    /// The display text, the program in its canonical form.
    pub(crate) fn format_display(&self, context: &mut Context) -> Result<String> {
        display::program_text(&self.program, context)
    }
}

impl StorageCost for StoredProgram {
    fn storage(&self) -> Storage {
        self.cost
    }
}

impl CompiledFunction {
    /// The function of a definition whose body is the last of `nodes`. The
    /// caller has checked that they are what the compiler can make.
    pub(crate) const fn from_nodes(
        definition: FunctionDefinition,
        nodes: Vec<CompiledNode>,
    ) -> Self {
        Self { definition, nodes }
    }

    /// The local function `definition` of a unit with `nodes` as a function of its
    /// own, equal to the one that the same definition gives as the whole input.
    /// So its free names are its own and not those of the unit.
    ///
    /// The nodes of its body stand together in `nodes`, from the one that comes
    /// first in the order of the source up to the body. Charges one unit for each
    /// of them and for each level down to the first one.
    ///
    /// # Errors
    ///
    /// The request failures of the charges, and `Fault(Internal)` for nodes that
    /// the compiler does not make.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "awaits running a local `fn` statement")
    )]
    pub(crate) fn from_local(
        definition: &FunctionDefinition,
        nodes: &[CompiledNode],
        context: &mut Context,
    ) -> Result<Self> {
        let root = definition.body.root();
        let mut first = root;
        loop {
            context.charge(1)?;
            let held = nodes.get(first).ok_or_else(not_compiled)?.held();
            match held.first() {
                Some(below) if **below < first => first = **below,
                Some(_) => return Err(not_compiled()),
                None => break,
            }
        }
        let body = nodes.get(first..=root).ok_or_else(not_compiled)?;
        context.charge(body.len() as u64)?;
        let mut body = body.to_vec();
        for (index, node) in body.iter_mut().enumerate() {
            for place in node.held_mut() {
                *place = match place.checked_sub(first) {
                    Some(below) if below < index => below,
                    _ => return Err(not_compiled()),
                };
            }
        }
        let definition = FunctionDefinition {
            name: definition.name.clone(),
            params: definition.params.clone(),
            body: definition.body.at(root - first),
        };
        Ok(Self {
            definition,
            nodes: body,
        })
    }

    /// The definition and the nodes of its body.
    pub(crate) fn parts(&self) -> (&FunctionDefinition, &[CompiledNode]) {
        (&self.definition, &self.nodes)
    }
}

impl CompiledProgram {
    /// The program whose block is the last of `nodes`, as
    /// [`CompiledFunction::from_nodes`].
    pub(crate) const fn from_nodes(nodes: Vec<CompiledNode>) -> Self {
        Self { nodes }
    }

    /// The nodes, the block last.
    pub(crate) fn nodes(&self) -> &[CompiledNode] {
        &self.nodes
    }
}

/// The fault of a unit that the compiler does not make.
fn not_compiled() -> Error {
    Error::new(
        FaultKind::Internal,
        None,
        "a local function has nodes that the compiler does not make",
    )
}

impl FnBody {
    /// The root of the body.
    pub(crate) const fn root(self) -> usize {
        match self {
            Self::Immediate(root) | Self::Delayed(root) => root,
        }
    }

    /// The body of the same mode with the root `root`.
    pub(crate) const fn at(self, root: usize) -> Self {
        match self {
            Self::Immediate(_) => Self::Immediate(root),
            Self::Delayed(_) => Self::Delayed(root),
        }
    }
}
