//! The machine that runs a program.
//!
//! It is a loop over one stack of the steps that are still to be taken, beside
//! one stack of the values that wait for the step that uses them. So neither
//! the nesting of blocks nor that of values takes native recursion. The machine
//! knows the control flow, the local names and the frames, and it asks its
//! [`Host`] for everything else: the value of an expression, the result of a
//! command, and the value of a name from outside the program.
//!
//! # Names
//!
//! A frame has a stack of scopes: that of its body, and one for each branch and
//! each round of a loop that is open. A name is looked up from the innermost one
//! to the outermost one, and then outside the program. A `let` outside a loop
//! binds its name in the innermost scope. In a loop it changes a name that this
//! frame has already, so a loop can accumulate, and a name that the frame does
//! not have lasts for the round alone. The variable of a loop is a name of each
//! round, whatever names there are around it. No branch changes a name from
//! outside it: the change is a name of the branch.
//!
//! # Values of statements
//!
//! Every statement leaves one value, and that of the last one is the value of
//! its block: the value of an expression, a `return` or a `let`, that of the
//! chosen branch of an `if`, and the empty tuple for a `for`.
//!
//! # Work and storage
//!
//! Each step charges one unit, and a name its bytes, one unit and one for each
//! scope, beside what the host charges. A program opens one frame, whose cost
//! is that of its local names with their values; a loop, a branch and a command
//! open none. The values that wait and the iterator of a loop are reserved.
//! The machine gives all of it back, however the run ends.

use std::collections::BTreeMap;

use crate::context::{Frame, Reserved, Storage, StorageCost};
use crate::term::Term;
use crate::value::{IteratorStep, IteratorValue, Tuple, Value};
use crate::{Context, Error, FaultKind, MathState, Result, Settled, Truth};

use super::display::expression_text;
use super::{
    CommandOperand, CompiledNode, CompiledProgram, LiteralExpr, ProgCond, ProgExpr, Stmt,
    SyntaxExpr,
};

/// The work of one step of the machine.
const STEP_CHARGE: u64 = 1;

/// What the machine needs from outside a program.
pub(crate) trait Host {
    /// The value of `name` outside the program.
    fn outer(&self, name: &str) -> Option<Value>;

    /// The value of the expression `text`, in which `names` stand for their
    /// values.
    fn expression(
        &mut self,
        text: &str,
        names: &BTreeMap<String, Value>,
        context: &mut Context,
    ) -> Result<Value>;

    /// Whether the condition holds for which the expression `text` is 1 and
    /// otherwise 0, in which `names` stand for their values.
    fn condition(
        &mut self,
        text: &str,
        names: &BTreeMap<String, Value>,
        context: &mut Context,
    ) -> Result<Truth>;

    /// The result of `command` with the values `given`, in their order, and with
    /// the `word` that it takes as well, if it takes one.
    fn command(
        &mut self,
        command: &str,
        given: &[Value],
        word: Option<&str>,
        context: &mut Context,
    ) -> Result<Settled<Value>>;
}

/// The value of `program`, or the state in which one of its steps ended.
///
/// # Errors
///
/// The errors of the steps; `ResourceLimit` naming `max_frames` when no more
/// frame can be opened, and `max_nodes` or `max_storage_bytes` when the local
/// names and the values that wait do not fit; the request failures of the
/// charges; and `Fault(Internal)` for a unit that the compiler does not make.
pub(crate) fn run_program(
    program: &CompiledProgram,
    host: &mut impl Host,
    context: &mut Context,
) -> Result<Settled<Value>> {
    let mark = context.mark();
    let result = run(program, host, context);
    context.restore(mark);
    result
}

fn run(
    program: &CompiledProgram,
    host: &mut impl Host,
    context: &mut Context,
) -> Result<Settled<Value>> {
    let mut machine = Machine {
        nodes: &program.nodes,
        host,
        frame: LocalFrame::open(context)?,
        steps: Vec::new(),
        values: Vec::new(),
    };
    machine.block(program.nodes.len().saturating_sub(1))?;
    while let Some(step) = machine.steps.pop() {
        context.charge(STEP_CHARGE)?;
        if let Some(state) = machine.step(step, context)? {
            return Ok(Settled::State(state));
        }
    }
    machine.pop(context).map(Settled::Value)
}

// ---------------------------------------------------------------------------
// Local names

/// What opened a scope.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ScopeKind {
    /// The block of the program.
    Body,
    /// A branch of an `if`.
    Branch,
    /// A round of a loop.
    Round,
}

/// The local names of a part of a program, with their values.
struct Scope {
    kind: ScopeKind,
    names: BTreeMap<String, Value>,
    /// The cost of the names with their values.
    cost: Storage,
}

/// An open frame with its scopes, the innermost last. There is always one.
struct LocalFrame {
    frame: Frame,
    scopes: Vec<Scope>,
    cost: Storage,
}

/// The cost of a local name with its value.
fn local_cost(name: &str, value: &Value) -> Storage {
    Storage::new(0, name.len() as u64).saturating_add(value.storage())
}

impl LocalFrame {
    fn open(context: &mut Context) -> Result<Self> {
        let mut frame = Self {
            frame: context.enter_frame()?,
            scopes: Vec::new(),
            cost: Storage::ZERO,
        };
        frame.enter(ScopeKind::Body);
        Ok(frame)
    }

    fn enter(&mut self, kind: ScopeKind) {
        self.scopes.push(Scope {
            kind,
            names: BTreeMap::new(),
            cost: Storage::ZERO,
        });
    }

    /// Ends the innermost scope and its names.
    fn leave(&mut self, context: &mut Context) -> Result<()> {
        if let Some(scope) = self.scopes.pop() {
            self.cost = self.cost.saturating_sub(scope.cost);
        }
        context.set_frame_cost(&self.frame, self.cost)
    }

    /// The value of the local name `name`, for the charge of a name.
    fn get(&self, name: &str, context: &mut Context) -> Result<Option<Value>> {
        context.charge(self.name_charge(name))?;
        let mut scopes = self.scopes.iter().rev();
        Ok(scopes.find_map(|scope| scope.names.get(name)).cloned())
    }

    /// Binds `name` to `value` in the scope that [`LocalFrame::place`] gives.
    fn bind(&mut self, name: &str, value: Value, context: &mut Context) -> Result<()> {
        self.bind_at(self.place(name), name, value, context)
    }

    /// Binds `name` to `value` in the innermost scope, as its own name.
    fn declare(&mut self, name: &str, value: Value, context: &mut Context) -> Result<()> {
        self.bind_at(self.scopes.len().saturating_sub(1), name, value, context)
    }

    fn bind_at(
        &mut self,
        place: usize,
        name: &str,
        value: Value,
        context: &mut Context,
    ) -> Result<()> {
        context.charge(self.name_charge(name))?;
        let Some(scope) = self.scopes.get_mut(place) else {
            return Err(internal());
        };
        let new = local_cost(name, &value);
        let old = scope.names.get(name);
        let old = old.map_or(Storage::ZERO, |old| local_cost(name, old));
        let replaced = |cost: Storage| cost.saturating_sub(old).saturating_add(new);
        let cost = replaced(self.cost);
        context.set_frame_cost(&self.frame, cost)?;
        self.cost = cost;
        scope.cost = replaced(scope.cost);
        scope.names.insert(String::from(name), value);
        Ok(())
    }

    /// The position of the scope in which `name` is bound: the innermost one
    /// outside a loop. Of the scopes of the rounds and the one around the loops,
    /// it is the innermost that has the name already; otherwise the one around the
    /// loops if a scope around that one has it, and the innermost of all if none
    /// has.
    fn place(&self, name: &str) -> usize {
        let innermost = self.scopes.len().saturating_sub(1);
        let mut around = innermost;
        while let Some(scope) = self.scopes.get(around) {
            if scope.kind != ScopeKind::Round {
                break;
            }
            if scope.names.contains_key(name) {
                return around;
            }
            around = around.saturating_sub(1);
        }
        let known = self.scopes.iter().take(around + 1);
        if known.rev().any(|scope| scope.names.contains_key(name)) {
            around
        } else {
            innermost
        }
    }

    fn name_charge(&self, name: &str) -> u64 {
        (name.len() as u64)
            .saturating_add(self.scopes.len() as u64)
            .saturating_add(1)
    }
}

// ---------------------------------------------------------------------------
// Steps

/// One step of the machine. Each number is the index of a node.
enum Step<'a> {
    /// Run a statement, which leaves its value.
    Statement(usize),
    /// Find the value of a node.
    Value(usize),
    /// Decide a condition, which leaves a truth value.
    Condition(usize),
    /// Run a command on the values of its operands.
    Command(usize),
    /// Bind the name to the last value, which stays.
    Bind(&'a str),
    /// Drop the last value.
    Discard,
    /// Run the block that the last value chooses, a truth value.
    Branch { then_body: usize, else_body: usize },
    /// End the innermost scope.
    Leave,
    /// Start a loop over the last value.
    Loop { var: &'a str, body: usize },
    /// Make the next round of a loop.
    Round(Rounds<'a>),
}

/// A loop between two rounds.
struct Rounds<'a> {
    var: &'a str,
    body: usize,
    iterator: IteratorValue,
    /// The reservation of the iterator.
    reserved: Reserved,
}

struct Machine<'a, H> {
    nodes: &'a [CompiledNode],
    host: &'a mut H,
    frame: LocalFrame,
    steps: Vec<Step<'a>>,
    /// The values that wait, each with its reservation.
    values: Vec<(Value, Reserved)>,
}

impl<'a, H: Host> Machine<'a, H> {
    /// Takes `step`. The state is that in which the program ends.
    fn step(&mut self, step: Step<'a>, context: &mut Context) -> Result<Option<MathState>> {
        match step {
            Step::Statement(node) => self.statement(node)?,
            Step::Value(node) => self.value(node, context)?,
            Step::Condition(node) => {
                let (text, names) = self.text(node, context)?;
                let truth = self.host.condition(&text, &names, context)?;
                let truth = Value::from_truth(truth, context)?;
                self.push(truth, context)?;
            }
            Step::Command(node) => return self.command(node, context),
            Step::Bind(name) => {
                let Some((value, _)) = self.values.last() else {
                    return Err(internal());
                };
                self.frame.bind(name, value.clone(), context)?;
            }
            Step::Discard => _ = self.pop(context)?,
            Step::Branch {
                then_body,
                else_body,
            } => {
                let body = match self.pop(context)?.as_truth() {
                    Some(Truth::True) => then_body,
                    Some(Truth::False) => else_body,
                    Some(Truth::Unknown) => return Ok(Some(MathState::Undecided)),
                    None => return Err(unsupported("an `if` decides on a truth value")),
                };
                self.frame.enter(ScopeKind::Branch);
                self.steps.push(Step::Leave);
                self.block(body)?;
            }
            Step::Leave => self.frame.leave(context)?,
            Step::Loop { var, body } => {
                let source = self.pop(context)?;
                let iterator = iterator_over(source, context)?;
                self.wait(var, body, iterator, context)?;
            }
            Step::Round(rounds) => return self.round(rounds, context),
        }
        Ok(None)
    }

    /// Schedules the statements of the block `node`. Of their values the last one
    /// stays.
    fn block(&mut self, node: usize) -> Result<()> {
        let Some(CompiledNode::Block(body)) = self.nodes.get(node) else {
            return Err(internal());
        };
        for (index, statement) in body.statements.iter().enumerate().rev() {
            if index + 1 < body.statements.len() {
                self.steps.push(Step::Discard);
            }
            self.steps.push(Step::Statement(*statement));
        }
        Ok(())
    }

    fn statement(&mut self, node: usize) -> Result<()> {
        let nodes = self.nodes;
        let Some(CompiledNode::Statement(statement)) = nodes.get(node) else {
            return Err(internal());
        };
        match statement {
            Stmt::Expr(value) | Stmt::Return(value) => self.steps.push(Step::Value(*value)),
            Stmt::Let { name, value } => {
                self.steps.extend([Step::Bind(name), Step::Value(*value)]);
            }
            Stmt::LocalFn(_) => {
                return Err(unsupported("a program defines no functions yet"));
            }
            Stmt::For { var, source, body } => {
                let body = *body;
                self.steps
                    .extend([Step::Loop { var, body }, Step::Value(*source)]);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
            } => {
                self.steps.push(Step::Branch {
                    then_body: *then_body,
                    else_body: *else_body,
                });
                self.steps.push(match cond {
                    ProgCond::Cond(cond) => Step::Condition(*cond),
                    ProgCond::Expr(cond) => Step::Value(*cond),
                });
            }
        }
        Ok(())
    }

    /// Finds the value of `node`, or schedules the steps that do. One name as a
    /// whole is its value as it is, of whatever kind.
    fn value(&mut self, node: usize, context: &mut Context) -> Result<()> {
        let nodes = self.nodes;
        let Some(CompiledNode::Value(value)) = nodes.get(node) else {
            return Err(internal());
        };
        match value {
            ProgExpr::Lit(LiteralExpr::Expr(SyntaxExpr::Symbol(name))) => {
                let value = match self.lookup(name, context)? {
                    Some(value) => value,
                    None => Value::from_term(Term::symbol(name, context)?, context)?,
                };
                self.push(value, context)
            }
            ProgExpr::Lit(_) => {
                let (text, names) = self.text(node, context)?;
                let value = self.host.expression(&text, &names, context)?;
                self.push(value, context)
            }
            ProgExpr::Call { .. } => Err(unsupported("a program calls no functions yet")),
            ProgExpr::CommandCall { operands, .. } => {
                self.steps.push(Step::Command(node));
                for operand in operands.iter().rev() {
                    if let CommandOperand::Value(value) = operand {
                        self.steps.push(Step::Value(*value));
                    }
                }
                Ok(())
            }
        }
    }

    /// Runs the command `node` on the last values, which stay until it is done.
    fn command(&mut self, node: usize, context: &mut Context) -> Result<Option<MathState>> {
        let nodes = self.nodes;
        let Some(CompiledNode::Value(ProgExpr::CommandCall { command, operands })) =
            nodes.get(node)
        else {
            return Err(internal());
        };
        let is_value = |operand: &&CommandOperand| matches!(operand, CommandOperand::Value(_));
        let count = operands.iter().filter(is_value).count();
        let word = operands.iter().find_map(|operand| match operand {
            CommandOperand::Value(_) => None,
            CommandOperand::Word(word) => Some(word.as_str()),
        });
        let Some(first) = self.values.len().checked_sub(count) else {
            return Err(internal());
        };
        let given: Vec<Value> = self.values[first..]
            .iter()
            .map(|(value, _)| value.clone())
            .collect();
        let result = self.host.command(command, &given, word, context)?;
        for (_, reserved) in self.values.drain(first..) {
            context.release(reserved);
        }
        match result {
            Settled::Value(value) => {
                self.push(value, context)?;
                Ok(None)
            }
            Settled::State(state) => Ok(Some(state)),
        }
    }

    /// Makes the next step of the iterator of a loop, and schedules the body if
    /// that gives an element.
    fn round(&mut self, rounds: Rounds<'a>, context: &mut Context) -> Result<Option<MathState>> {
        let Rounds {
            var,
            body,
            iterator,
            reserved,
        } = rounds;
        // The step reserves the iterator itself.
        context.release(reserved);
        let advance = match iterator.step(context)? {
            Settled::Value(advance) => advance,
            Settled::State(state) => return Ok(Some(state)),
        };
        drop(iterator);
        match advance.outcome {
            IteratorStep::Done => {
                let nothing = Tuple::from_values(&[], context)?;
                let nothing = Value::from_tuple(nothing, context)?;
                self.push(nothing, context)?;
            }
            IteratorStep::Skip => self.wait(var, body, advance.next, context)?,
            IteratorStep::Yield(element) => {
                self.wait(var, body, advance.next, context)?;
                self.steps.extend([Step::Leave, Step::Discard]);
                self.block(body)?;
                self.frame.enter(ScopeKind::Round);
                self.frame.declare(var, element, context)?;
            }
        }
        Ok(None)
    }

    /// Reserves `iterator` and schedules the next round of its loop.
    fn wait(
        &mut self,
        var: &'a str,
        body: usize,
        iterator: IteratorValue,
        context: &mut Context,
    ) -> Result<()> {
        let reserved = context.reserve(iterator.storage())?;
        self.steps.push(Step::Round(Rounds {
            var,
            body,
            iterator,
            reserved,
        }));
        Ok(())
    }

    /// The value of `name` where the machine is: that of the innermost scope
    /// which has it, or the one from outside the program.
    fn lookup(&self, name: &str, context: &mut Context) -> Result<Option<Value>> {
        let local = self.frame.get(name, context)?;
        Ok(local.or_else(|| self.host.outer(name)))
    }

    /// The text of the expression or the condition `node`, and the values of the
    /// names in it.
    fn text(
        &self,
        node: usize,
        context: &mut Context,
    ) -> Result<(String, BTreeMap<String, Value>)> {
        let (text, symbols) = expression_text(self.nodes, node, context)?;
        let mut names = BTreeMap::new();
        for name in symbols {
            if let Some(value) = self.lookup(name, context)? {
                names.insert(String::from(name), value);
            }
        }
        Ok((text, names))
    }

    fn push(&mut self, value: Value, context: &mut Context) -> Result<()> {
        let reserved = context.reserve(value.storage())?;
        self.values.push((value, reserved));
        Ok(())
    }

    fn pop(&mut self, context: &mut Context) -> Result<Value> {
        let Some((value, reserved)) = self.values.pop() else {
            return Err(internal());
        };
        context.release(reserved);
        Ok(value)
    }
}

/// The iterator over the elements of `source`, which is an iterator, a list or a
/// tuple.
fn iterator_over(source: Value, context: &mut Context) -> Result<IteratorValue> {
    if let Some(iterator) = source.as_iterator() {
        return Ok(iterator.clone());
    }
    if source.as_list().is_some() {
        return IteratorValue::list(&source, context);
    }
    if let Some(tuple) = source.as_tuple() {
        let elements = tuple.to_list(source.storage(), context)?;
        let elements = Value::from_list(elements, context)?;
        return IteratorValue::list(&elements, context);
    }
    Err(unsupported(
        "a loop goes through an iterator, a list or a tuple",
    ))
}

fn unsupported(message: &'static str) -> Error {
    Error::new(FaultKind::Unsupported, None, message)
}

/// The fault of a unit that the compiler does not make.
fn internal() -> Error {
    Error::new(
        FaultKind::Internal,
        None,
        "the machine was given a unit that the compiler does not make",
    )
}
