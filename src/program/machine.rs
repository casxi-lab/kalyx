//! The machine that runs programs and user functions.
//!
//! It is a loop over one stack of the steps that are still to be taken, beside
//! one stack of the values that wait for the step that uses them. So neither
//! the nesting of blocks nor that of values nor that of calls takes native
//! recursion. The machine knows the control flow, the local names and the frames,
//! and it asks its [`Host`] for everything else: the value of an expression, the
//! result of a command, and the value of a name from outside the program.
//!
//! # Names
//!
//! A frame has a stack of scopes: that of its body, and one for each branch and
//! each round of a loop that is open. A name is looked up from the innermost one
//! to the outermost one. In a function it can also be the name of the function
//! itself, if its body is a block, or a name that the function has captured; only
//! a program looks outside. A `let` outside a loop
//! binds its name in the innermost scope. In a loop it changes a name that this
//! frame has already, so a loop can accumulate, and a name that the frame does
//! not have lasts for the round alone. The variable of a loop is a name of each
//! round, whatever names there are around it. No branch changes a name from
//! outside it: the change is a name of the branch.
//!
//! # Calls
//!
//! The function and the number of the arguments are checked before an argument is
//! evaluated, and the arguments from the left to the right before the frame is
//! opened. In an expression the calls run first, the inner ones before the outer
//! ones, and their values stand in it like those of names. But a call in a branch
//! of a `piecewise` runs only when the branch is chosen or the condition is open.
//!
//! In the first operand of a `derivative` or a `substitute`, a name that this
//! binds is a symbol, also in the arguments of a call there. The result of the
//! call is then part of the operand, so `derivative(f(t), t, 1)` is the derivative
//! of what `f` makes of `t`. A value with a symbol of that name of its own would
//! be bound with it, so this is an error. What is assumed about a symbol of that name
//! outside is no fact about the variable, so a frame knows the names that are bound
//! around its call, and the host decides a condition without the facts about them.
//!
//! An operand of a session can have calls as well. There the machine runs them alone and
//! builds nothing else, as the module `operand` says.
//!
//! # Iterators
//!
//! A loop, `iter-collect` and `iter-step` go through an iterator here and not in the
//! host, since a step of a `map` or a `filter` calls a function. The iteration stops
//! there, the call runs like any other, and then the iteration goes on with its result.
//! [`iterate`] does the same for an iteration outside a program.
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
//! scope, beside what the host charges. Steps that are scheduled together, those of
//! the arguments of a call, the operands of a command and the parts of an
//! expression, charge one unit each before that as well. Of a block only the next
//! statement is scheduled, so what a frame leaves behind does not grow with the
//! statements after the call. A program opens one frame, and so does
//! each call, whose cost is that of its local names with their values, among them
//! the parameters; a loop, a branch and a command open none. The values that wait
//! and the iterator of a loop are reserved.
//! The machine gives all of it back, however the run ends.

mod operand;

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::context::{Frame, Reserved, Storage, StorageCost};
use crate::functions::Within;
use crate::number::Rational;
use crate::term::Term;
use crate::value::{
    Call, Iterated, Iteration, IteratorStep, IteratorValue, Progress, Tuple, Value,
};
use crate::{Context, Error, FaultKind, MathState, Result, Settled, Truth};

use super::calls::{Calls, expression, symbols_of};
use super::display::expression_text;
use super::{
    CommandOperand, CompiledCall, CompiledFunction, CompiledNode, CompiledProgram, FnBody,
    LiteralExpr, ProgCond, ProgExpr, Stmt, SyntaxExpr, UserFunction,
};

pub(crate) use operand::{Decided, WithoutCalls, run_calls};
use operand::{Found, Part};

/// The message for a value that a `derivative` or a `substitute` around it would change.
pub(crate) const CAPTURED: &str = "a value has the symbol that a `derivative` or a \
     `substitute` around a call binds: give the variable another name";

/// The work of one step of the machine.
const STEP_CHARGE: u64 = 1;

/// The grammar by which the text of an expression is read again: the one by which
/// its source was read.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Grammar {
    /// `expression`, in the body of an immediate function, where `true` and `false`
    /// are symbols.
    Expression,
    /// `literal_input`, everywhere else.
    Literal,
}

/// What the machine needs from outside a program.
pub(crate) trait Host {
    /// The value of `name` outside the program.
    fn outer(&self, name: &str) -> Option<Value>;

    /// The value of the expression `text` of `grammar`, in which `names` stand for
    /// their values.
    fn expression(
        &mut self,
        text: &str,
        grammar: Grammar,
        names: &BTreeMap<String, Value>,
        context: &mut Context,
    ) -> Result<Value>;

    /// Whether the condition holds for which the expression `text` is 1 and
    /// otherwise 0, in which `names` stand for their values. The names of `bound` are
    /// variables, about which nothing is assumed.
    fn condition(
        &mut self,
        text: &str,
        names: &BTreeMap<String, Value>,
        bound: &BTreeSet<String>,
        context: &mut Context,
    ) -> Result<Truth>;

    /// The term for which the name of `value` stands in an expression.
    fn term(&self, value: &Value, context: &mut Context) -> Result<Term>;

    /// What `part` is in the operand that the host reads, which it is `within`. A
    /// `derivative` or a `substitute` around it binds the names of `bound`.
    fn decide(
        &mut self,
        part: &WithoutCalls,
        bound: &BTreeSet<String>,
        within: Within,
        context: &mut Context,
    ) -> Result<Decided>;

    /// The result of `command` with the values `given`, in their order, and with
    /// the `word` that it takes as well, if it takes one.
    fn command(
        &mut self,
        command: &str,
        given: &[Value],
        word: Option<&str>,
        context: &mut Context,
    ) -> Result<Settled<Value>>;

    /// The result of `iter-collect` or `iter-step`, which the machine runs itself.
    fn iterated(&mut self, done: Iterated, context: &mut Context) -> Result<Value>;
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
    let root = program.nodes.len().saturating_sub(1);
    let nodes = &program.nodes;
    run(
        nodes,
        Grammar::Literal,
        host,
        context,
        |machine, context| {
            machine.frame.token = Some(context.enter_frame()?);
            machine.block(root);
            Ok(())
        },
    )
}

/// The value of the call `call` with the names of `host`, or the state in which
/// one of its steps ended. The arguments are no part of a frame.
///
/// # Errors
///
/// As [`run_program`], and those of the function that is called: `UnknownSymbol`
/// when its name has no value, `Unsupported` when this is no function, and
/// `InvalidBinding` for another number of arguments than it has parameters.
pub(crate) fn run_call(
    call: &CompiledCall,
    host: &mut impl Host,
    context: &mut Context,
) -> Result<Settled<Value>> {
    let nodes = &call.nodes;
    run(
        nodes,
        Grammar::Literal,
        host,
        context,
        |machine, context| machine.call(&call.name, &call.args, context),
    )
}

/// What `iteration` makes, whose functions run with `host`, or the state in which a
/// function or a `filter` ended it. Without a function no step of the machine is taken.
///
/// # Errors
///
/// Those of the iteration and of the calls of its functions, as [`run_call`].
pub(crate) fn iterate(
    iteration: Iteration,
    host: &mut impl Host,
    context: &mut Context,
) -> Result<Settled<Iterated>> {
    let mark = context.mark();
    let result = match iteration.go_on(context) {
        Ok(Progress::Done(done)) => Ok(Settled::Value(done)),
        Ok(Progress::State(state)) => Ok(Settled::State(state)),
        Ok(Progress::Call(iteration, call)) => run_steps(
            &[],
            Grammar::Literal,
            host,
            context,
            |machine, context| machine.suspend(iteration, call, Then::End, context),
            |machine, _| machine.iterated.ok_or_else(internal),
        ),
        Err(error) => Err(error),
    };
    context.restore(mark);
    result
}

/// The function `definition` with the values that `value_of` gives for its free
/// names.
///
/// # Errors
///
/// Those of `value_of`, of the walk for the free names and of
/// [`UserFunction::new`].
pub(crate) fn define(
    definition: CompiledFunction,
    mut value_of: impl FnMut(&str, &mut Context) -> Result<Option<Value>>,
    context: &mut Context,
) -> Result<Value> {
    let mut captures = BTreeMap::new();
    for name in definition.free_names(context)? {
        if let Some(value) = value_of(&name, context)? {
            captures.insert(name, value);
        }
    }
    let function = UserFunction::new(definition, captures, context)?;
    Value::from_user_function(function, context)
}

/// Runs the steps that `start` schedules for the unit with `nodes`, which was read by
/// `grammar`, and gives back what they have reserved.
fn run<'a, H: Host>(
    nodes: &'a [CompiledNode],
    grammar: Grammar,
    host: &'a mut H,
    context: &mut Context,
    start: impl FnOnce(&mut Machine<'a, H>, &mut Context) -> Result<()>,
) -> Result<Settled<Value>> {
    let mark = context.mark();
    let end = |mut machine: Machine<'a, H>, context: &mut Context| machine.pop(context);
    let result = run_steps(nodes, grammar, host, context, start, end);
    context.restore(mark);
    result
}

#[cfg(test)]
thread_local! {
    static STEP_PEAK: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The result of `run`, and how many steps have waited at most.
#[cfg(test)]
pub(crate) fn with_step_peak<T>(run: impl FnOnce() -> T) -> (T, usize) {
    STEP_PEAK.set(0);
    (run(), STEP_PEAK.get())
}

/// Runs the steps that `start` schedules, and takes the result from the machine with
/// `end`.
fn run_steps<'a, H: Host, T>(
    nodes: &'a [CompiledNode],
    grammar: Grammar,
    host: &'a mut H,
    context: &mut Context,
    start: impl FnOnce(&mut Machine<'a, H>, &mut Context) -> Result<()>,
    end: impl FnOnce(Machine<'a, H>, &mut Context) -> Result<T>,
) -> Result<Settled<T>> {
    context.charge(nodes.len() as u64)?;
    let code = Code::Unit(nodes, Rc::new(Calls::of(nodes)), grammar);
    let mut machine = Machine {
        host,
        frame: LocalFrame::new(code, None, Rc::default()),
        callers: Vec::new(),
        steps: Vec::new(),
        values: Vec::new(),
        iterated: None,
        found: Found::default(),
    };
    start(&mut machine, context)?;
    while let Some(step) = machine.steps.pop() {
        context.charge(STEP_CHARGE)?;
        #[cfg(test)]
        STEP_PEAK.set(STEP_PEAK.get().max(machine.steps.len()));
        if let Some(state) = machine.step(step, context)? {
            return Ok(Settled::State(state));
        }
    }
    end(machine, context).map(Settled::Value)
}

// ---------------------------------------------------------------------------
// Local names

/// The nodes that a frame runs.
#[derive(Clone)]
enum Code<'a> {
    /// Those of a program, a call or an expression, with the calls in them and the
    /// grammar by which its source was read.
    Unit(&'a [CompiledNode], Rc<Calls>, Grammar),
    /// Those of the body of a function, which is this value.
    Function(Value, UserFunction),
}

impl<'a> Code<'a> {
    fn nodes(&self) -> &[CompiledNode] {
        match self {
            Self::Unit(nodes, ..) => nodes,
            Self::Function(_, function) => &function.definition().nodes,
        }
    }

    fn calls(&self) -> &Calls {
        match self {
            Self::Unit(_, calls, _) => calls,
            Self::Function(_, function) => &function.closure.calls,
        }
    }

    fn grammar(&self) -> Grammar {
        match self {
            Self::Function(_, function) if matches!(function.body(), FnBody::Immediate(_)) => {
                Grammar::Expression
            }
            Self::Function(..) => Grammar::Literal,
            Self::Unit(.., grammar) => *grammar,
        }
    }

    /// The statement `node`.
    fn statement(&self, node: usize) -> Result<&Stmt> {
        match self.nodes().get(node) {
            Some(CompiledNode::Statement(statement)) => Ok(statement),
            _ => Err(internal()),
        }
    }

    /// The expression `node`.
    fn expression(&self, node: usize) -> Result<&SyntaxExpr> {
        let node = self.nodes().get(node);
        node.and_then(expression).ok_or_else(internal)
    }
}

/// What opened a scope.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ScopeKind {
    /// The body of the program or the function.
    Body,
    /// A branch of an `if`.
    Branch,
    /// A round of a loop.
    Round,
    /// The first operand of a `derivative` or a `substitute`, whose names are
    /// symbols. They hide no function.
    Binder,
}

/// The local names of a part of a unit, with their values.
struct Scope {
    kind: ScopeKind,
    /// A name without a value is a symbol.
    names: BTreeMap<String, Option<Value>>,
    /// The cost of the names with their values.
    cost: Storage,
}

/// The code that runs with its scopes, the innermost last. There is always one.
struct LocalFrame<'a> {
    /// The open frame, which the arguments of a call outside a program do not have.
    token: Option<Frame>,
    code: Code<'a>,
    scopes: Vec<Scope>,
    cost: Storage,
    /// The names that a `derivative` or a `substitute` binds around the call of this
    /// frame, in the frames below it. Frames share them where none is added.
    bound: Rc<BTreeSet<String>>,
}

/// The cost of a local name with its value.
fn local_cost(name: &str, value: Option<&Value>) -> Storage {
    let value = value.map_or(Storage::ZERO, StorageCost::storage);
    Storage::new(0, name.len() as u64).saturating_add(value)
}

/// `value` as a name of a program holds it. An element of a decoded collection and a
/// captured value of a decoded function can have a kind of a single term shape, and is
/// then its term, as `col-elem` gives it.
fn taken_out(value: Value, context: &mut Context) -> Result<Value> {
    match value.downcast_atom::<Term>() {
        Some(term) if value.as_term().is_none() => Value::from_term(term.clone(), context),
        _ => Ok(value),
    }
}

impl<'a> LocalFrame<'a> {
    fn new(code: Code<'a>, token: Option<Frame>, bound: Rc<BTreeSet<String>>) -> Self {
        let mut frame = Self {
            token,
            code,
            scopes: Vec::new(),
            cost: Storage::ZERO,
            bound,
        };
        frame.enter(ScopeKind::Body);
        frame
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
        self.record(self.cost, context)
    }

    fn record(&self, cost: Storage, context: &mut Context) -> Result<()> {
        match &self.token {
            Some(token) => context.set_frame_cost(token, cost),
            None => Ok(()),
        }
    }

    /// What the local name `name` is, for the charge of a name: a value, or a symbol if
    /// there is none. A function that is called is looked up past the symbols.
    fn find(
        &self,
        name: &str,
        is_called: bool,
        context: &mut Context,
    ) -> Result<Option<Option<Value>>> {
        context.charge(self.name_charge(name))?;
        let mut scopes = self.scopes.iter().rev();
        let found = scopes.find_map(|scope| {
            let is_passed = is_called && scope.kind == ScopeKind::Binder;
            scope.names.get(name).filter(|_| !is_passed)
        });
        Ok(found.cloned())
    }

    /// Binds `name` to `value` in the scope that [`LocalFrame::place`] gives.
    fn bind(&mut self, name: &str, value: Value, context: &mut Context) -> Result<()> {
        self.bind_at(self.place(name), name, Some(value), context)
    }

    /// Makes `name` a name of the innermost scope: for `value`, or a symbol without
    /// one.
    fn declare(&mut self, name: &str, value: Option<Value>, context: &mut Context) -> Result<()> {
        self.bind_at(self.scopes.len().saturating_sub(1), name, value, context)
    }

    fn bind_at(
        &mut self,
        place: usize,
        name: &str,
        value: Option<Value>,
        context: &mut Context,
    ) -> Result<()> {
        context.charge(self.name_charge(name))?;
        let value = match value {
            Some(value) => Some(taken_out(value, context)?),
            None => None,
        };
        let Some(scope) = self.scopes.get(place) else {
            return Err(internal());
        };
        let new = local_cost(name, value.as_ref());
        let old = scope.names.get(name);
        let old = old.map_or(Storage::ZERO, |old| local_cost(name, old.as_ref()));
        let replaced = |cost: Storage| cost.saturating_sub(old).saturating_add(new);
        let (whole, part) = (replaced(self.cost), replaced(scope.cost));
        self.record(whole, context)?;
        self.cost = whole;
        if let Some(scope) = self.scopes.get_mut(place) {
            scope.cost = part;
            scope.names.insert(String::from(name), value);
        }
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

    /// The scopes whose names are symbols here.
    fn binders(&self) -> impl Iterator<Item = &Scope> {
        let scopes = self.scopes.iter();
        scopes.filter(|scope| scope.kind == ScopeKind::Binder)
    }

    /// The names that a `derivative` or a `substitute` binds here or around the call of
    /// this frame.
    fn bound(&self, context: &mut Context) -> Result<Rc<BTreeSet<String>>> {
        let mut bound = Rc::clone(&self.bound);
        let mut is_copied = false;
        for scope in self.binders() {
            context.charge(scope.names.len() as u64)?;
            if scope.names.keys().all(|name| bound.contains(name)) {
                continue;
            }
            // The first name that is added copies the set.
            if !is_copied {
                context.charge(bound.len() as u64)?;
                is_copied = true;
            }
            Rc::make_mut(&mut bound).extend(scope.names.keys().cloned());
        }
        Ok(bound)
    }
}

// ---------------------------------------------------------------------------
// Steps

/// One step of the machine. Each number is the index of a node of the frame that is
/// open when the step is taken.
enum Step {
    /// Run the statement `next` of a block, which leaves its value, after dropping that
    /// of the one before, and then the rest of the block.
    Block { node: usize, next: usize },
    /// Find the value of a node.
    Value(usize),
    /// Read an expression, or a condition to decide it, with the last values for
    /// `parts` of it.
    Read {
        node: usize,
        parts: Vec<usize>,
        is_decided: bool,
    },
    /// Find the calls in a part of an operand.
    Scan(Part),
    /// Go on in a part of an operand whose order or condition is found.
    Decide(Part),
    /// Let a name stand in the operand for a call, whose value is the last one.
    Keep(usize),
    /// Make the last value the term for which it stands in an expression.
    Term,
    /// Make the names that a `derivative` binds symbols, unless the last value, its
    /// order, is 0, and find its first operand.
    Differentiate(usize),
    /// Find the branches of a `piecewise` that the last value leaves, which is its
    /// condition as an expression.
    Choose(usize),
    /// Build a `derivative`, a `substitute` or a `piecewise` from the last values.
    Build(usize),
    /// Run a command on the values of its operands.
    Command(usize),
    /// Open a frame for the function, whose arguments are the last values.
    Enter(Value),
    /// Close the frame of a function.
    Return,
    /// Bind the name of a statement to the last value, which stays.
    Bind(usize),
    /// Drop the last value.
    Discard,
    /// Run the block of an `if` that the last value chooses, a truth value.
    Branch(usize),
    /// End the innermost scope.
    Leave,
    /// Start a loop over the last value.
    Loop(usize),
    /// Make the next round of the loop `node`.
    Round {
        node: usize,
        iterator: IteratorValue,
        /// The reservation of the iterator.
        reserved: Reserved,
    },
    /// Go on with an iteration, for which the last value is the result of its function.
    Resume {
        iteration: Box<Iteration>,
        then: Then,
        /// The reservation of the iteration.
        reserved: Reserved,
    },
}

/// What uses the result of an iteration.
#[derive(Clone, Copy)]
enum Then {
    /// The loop `node`, whose next round it begins.
    Round(usize),
    /// The command of a program, whose operand is the last value.
    Command,
    /// [`iterate`].
    End,
}

struct Machine<'a, H> {
    host: &'a mut H,
    frame: LocalFrame<'a>,
    /// The frames around the one that runs.
    callers: Vec<LocalFrame<'a>>,
    steps: Vec<Step>,
    /// The values that wait, each with its reservation.
    values: Vec<(Value, Reserved)>,
    /// What the iteration of [`iterate`] has made.
    iterated: Option<Iterated>,
    /// The calls in the operand of [`run_calls`].
    found: Found,
}

impl<H: Host> Machine<'_, H> {
    /// Takes `step`. The state is that in which the program ends.
    fn step(&mut self, step: Step, context: &mut Context) -> Result<Option<MathState>> {
        match step {
            Step::Block { node, next } => self.next_statement(node, next, context)?,
            Step::Value(node) => self.value(node, context)?,
            Step::Read {
                node,
                parts,
                is_decided,
            } => self.read(node, &parts, is_decided, context)?,
            Step::Scan(part) => self.scan(part, context)?,
            Step::Decide(part) => self.decide(part, context)?,
            Step::Keep(node) => self.keep(node)?,
            Step::Term => {
                let value = self.pop(context)?;
                let term = self.host.term(&value, context)?;
                self.push(Value::from_term(term, context)?, context)?;
            }
            Step::Differentiate(node) => self.differentiate(node, context)?,
            Step::Choose(node) => self.choose(node, context)?,
            Step::Build(node) => self.build(node, context)?,
            Step::Command(node) => return self.command(node, context),
            Step::Enter(function) => self.open(function, context)?,
            Step::Return => {
                let Some(caller) = self.callers.pop() else {
                    return Err(internal());
                };
                let done = std::mem::replace(&mut self.frame, caller);
                if let Some(token) = done.token {
                    context.leave_frame(token);
                }
            }
            Step::Bind(node) => {
                let code = self.frame.code.clone();
                let name = match code.statement(node)? {
                    Stmt::Let { name, .. } => name,
                    Stmt::LocalFn(definition) => &definition.name,
                    _ => return Err(internal()),
                };
                let Some((value, _)) = self.values.last() else {
                    return Err(internal());
                };
                self.frame.bind(name, value.clone(), context)?;
            }
            Step::Discard => _ = self.pop(context)?,
            Step::Branch(node) => return self.branch(node, context),
            Step::Leave => self.frame.leave(context)?,
            Step::Loop(node) => {
                let source = self.pop(context)?;
                let iterator = iterator_over(source, context)?;
                self.wait(node, iterator, context)?;
            }
            Step::Round {
                node,
                iterator,
                reserved,
            } => {
                // The step reserves the iterator itself.
                context.release(reserved);
                let iteration = Iteration::step(&iterator, context)?;
                drop(iterator);
                return self.iterate(iteration, Then::Round(node), context);
            }
            Step::Resume {
                iteration,
                then,
                reserved,
            } => {
                let value = self.pop(context)?;
                context.release(reserved);
                return self.iterate(iteration.answer(value)?, then, context);
            }
        }
        Ok(None)
    }

    /// Schedules the block `node`. Of the values of its statements the last one stays.
    fn block(&mut self, node: usize) {
        self.steps.push(Step::Block { node, next: 0 });
    }

    /// Runs the statement `next` of the block `node` and schedules the one after it.
    fn next_statement(&mut self, node: usize, next: usize, context: &mut Context) -> Result<()> {
        let code = self.frame.code.clone();
        let Some(CompiledNode::Block(body)) = code.nodes().get(node) else {
            return Err(internal());
        };
        let statement = body.statements.get(next).ok_or_else(internal)?;
        if next > 0 {
            _ = self.pop(context)?;
        }
        let next = next + 1;
        if next < body.statements.len() {
            self.steps.push(Step::Block { node, next });
        }
        self.statement(*statement, context)
    }

    /// Schedules the steps that find the values of `nodes`, the first one first.
    fn values<'n>(
        &mut self,
        nodes: impl DoubleEndedIterator<Item = &'n usize> + Clone,
        context: &mut Context,
    ) -> Result<()> {
        for _ in nodes.clone() {
            context.charge(STEP_CHARGE)?;
        }
        self.steps
            .extend(nodes.rev().map(|node| Step::Value(*node)));
        Ok(())
    }

    fn statement(&mut self, node: usize, context: &mut Context) -> Result<()> {
        let code = self.frame.code.clone();
        match code.statement(node)? {
            Stmt::Expr(value) | Stmt::Return(value) => self.steps.push(Step::Value(*value)),
            Stmt::Let { value, .. } => {
                self.steps.extend([Step::Bind(node), Step::Value(*value)]);
            }
            Stmt::LocalFn(definition) => {
                let definition = CompiledFunction::from_local(definition, code.nodes(), context)?;
                let value_of =
                    |name: &str, context: &mut Context| self.lookup(name, false, context);
                let function = define(definition, value_of, context)?;
                self.push(function, context)?;
                self.steps.push(Step::Bind(node));
            }
            Stmt::For { source, .. } => {
                self.steps.extend([Step::Loop(node), Step::Value(*source)]);
            }
            Stmt::If { cond, .. } => {
                self.steps.push(Step::Branch(node));
                match cond {
                    ProgCond::Cond(cond) => self.find(*cond, true, context)?,
                    ProgCond::Expr(cond) => self.steps.push(Step::Value(*cond)),
                }
            }
        }
        Ok(())
    }

    fn branch(&mut self, node: usize, context: &mut Context) -> Result<Option<MathState>> {
        let code = self.frame.code.clone();
        let Stmt::If {
            then_body,
            else_body,
            ..
        } = code.statement(node)?
        else {
            return Err(internal());
        };
        let body = match self.pop(context)?.as_truth() {
            Some(Truth::True) => then_body,
            Some(Truth::False) => else_body,
            Some(Truth::Unknown) => return Ok(Some(MathState::Undecided)),
            None => return Err(unsupported("an `if` decides on a truth value")),
        };
        self.frame.enter(ScopeKind::Branch);
        self.steps.push(Step::Leave);
        self.block(*body);
        Ok(None)
    }

    // -----------------------------------------------------------------------
    // Values

    /// Finds the value of `node`, or schedules the steps that do. One name as a
    /// whole is its value as it is, of whatever kind.
    fn value(&mut self, node: usize, context: &mut Context) -> Result<()> {
        let code = self.frame.code.clone();
        let Some(CompiledNode::Value(value)) = code.nodes().get(node) else {
            return Err(internal());
        };
        match value {
            ProgExpr::Lit(LiteralExpr::Expr(SyntaxExpr::Symbol(name)))
                if code.grammar() == Grammar::Expression || !is_truth_word(name) =>
            {
                let value = match self.lookup(name, false, context)? {
                    Some(value) => value,
                    None => Value::from_term(Term::symbol(name, context)?, context)?,
                };
                self.push(value, context)
            }
            ProgExpr::Lit(LiteralExpr::Expr(expr)) if code.calls().is_apart(expr) => {
                self.apart(node, expr, context)
            }
            ProgExpr::Lit(_) => self.find(node, false, context),
            ProgExpr::Call { name, args } => self.call(name, args, context),
            ProgExpr::CommandCall { operands, .. } => {
                self.steps.push(Step::Command(node));
                let operands = operands.iter().filter_map(|operand| match operand {
                    CommandOperand::Value(value) => Some(value),
                    CommandOperand::Word(_) => None,
                });
                self.values(operands, context)
            }
        }
    }

    /// Reads the expression or the condition `node`, once the values of its parts
    /// that are found on their own are there.
    fn find(&mut self, node: usize, is_decided: bool, context: &mut Context) -> Result<()> {
        let code = self.frame.code.clone();
        let parts = code.calls().parts(code.nodes(), node, context)?;
        if parts.is_empty() {
            return self.read(node, &parts, is_decided, context);
        }
        self.steps.push(Step::Read {
            node,
            parts: parts.clone(),
            is_decided,
        });
        self.values(parts.iter(), context)
    }

    /// Leaves the value of the expression or the condition `node`, in which the last
    /// values are those of `parts`. A condition is decided, or read as an expression.
    fn read(
        &mut self,
        node: usize,
        parts: &[usize],
        is_decided: bool,
        context: &mut Context,
    ) -> Result<()> {
        let (text, names) = self.text(node, parts, context)?;
        let value = if is_decided {
            let bound = self.frame.bound(context)?;
            let truth = self.host.condition(&text, &names, &bound, context)?;
            Value::from_truth(truth, context)?
        } else {
            let grammar = self.frame.code.grammar();
            self.host.expression(&text, grammar, &names, context)?
        };
        self.release(parts.len(), context);
        self.push(value, context)
    }

    /// The text of the expression or the condition `node`, in which the last values, which
    /// stay, are those of `parts`, and the values of its names.
    fn text(
        &self,
        node: usize,
        parts: &[usize],
        context: &mut Context,
    ) -> Result<(String, BTreeMap<String, Value>)> {
        let code = &self.frame.code;
        let given = self.last(parts.len())?;
        let parts = parts.iter().map(|part| (*part, code.calls().name(*part)));
        let parts: BTreeMap<usize, String> = parts.collect();
        let written = expression_text(code.nodes(), node, &parts, context)?;
        let mut names = BTreeMap::new();
        for name in written.symbols {
            if let Some(value) = self.lookup(name, false, context)? {
                names.insert(String::from(name), value);
            }
        }
        let text = written.text;
        names.extend(parts.into_values().zip(given));
        Ok((text, names))
    }

    /// Schedules the steps for the expression `expr`, the node `node`, whose value is
    /// found on its own.
    fn apart(&mut self, node: usize, expr: &SyntaxExpr, context: &mut Context) -> Result<()> {
        match expr {
            SyntaxExpr::Call { name, args } => self.call(name, args, context),
            SyntaxExpr::Derivative { order, .. } => {
                let steps = [Step::Differentiate(node), Step::Value(*order)];
                self.steps.extend(steps);
                Ok(())
            }
            SyntaxExpr::Substitute { target, bindings } => {
                self.steps.push(Step::Build(node));
                self.values(bindings.iter().map(|(_, value)| value), context)?;
                let names = bindings.iter().map(|(name, _)| name);
                self.bound(*target, names, context)
            }
            SyntaxExpr::Piecewise { condition, .. } => {
                self.steps.push(Step::Choose(node));
                self.find(*condition, false, context)
            }
            _ => Err(unsupported(
                "the polynomial of a root takes no call of a user function",
            )),
        }
    }

    /// Schedules the steps for the first operand `node` of a call that binds `names`.
    fn bound<'n>(
        &mut self,
        node: usize,
        names: impl Iterator<Item = &'n String>,
        context: &mut Context,
    ) -> Result<()> {
        self.frame.enter(ScopeKind::Binder);
        for name in names {
            self.frame.declare(name, None, context)?;
        }
        self.steps.extend([Step::Leave, Step::Value(node)]);
        Ok(())
    }

    fn differentiate(&mut self, node: usize, context: &mut Context) -> Result<()> {
        let code = self.frame.code.clone();
        let SyntaxExpr::Derivative { expr, variable, .. } = code.expression(node)? else {
            return Err(internal());
        };
        let order = self.terms(1, context)?;
        self.steps.push(Step::Build(node));
        if order.iter().any(is_zero) {
            // The call is its first operand and binds nothing.
            self.steps.push(Step::Value(*expr));
            return Ok(());
        }
        self.bound(*expr, std::iter::once(variable), context)
    }

    fn choose(&mut self, node: usize, context: &mut Context) -> Result<()> {
        let code = self.frame.code.clone();
        let SyntaxExpr::Piecewise {
            then_branch,
            else_branch,
            ..
        } = code.expression(node)?
        else {
            return Err(internal());
        };
        let condition = self.terms(1, context)?;
        let decided = condition.first().and_then(Term::as_number).is_some();
        if !decided {
            let branches = [Step::Value(*else_branch), Step::Value(*then_branch)];
            self.steps.push(Step::Build(node));
            self.steps.extend(branches);
            return Ok(());
        }
        self.release(1, context);
        let is_false = condition.iter().any(is_zero);
        let branch = if is_false { else_branch } else { then_branch };
        self.steps.extend([Step::Term, Step::Value(*branch)]);
        Ok(())
    }

    /// Builds the `derivative`, the `substitute` or the `piecewise` `node` from the last
    /// values, which are in the order in which the steps find them.
    fn build(&mut self, node: usize, context: &mut Context) -> Result<()> {
        let code = self.frame.code.clone();
        let expr = code.expression(node)?;
        let count = match expr {
            SyntaxExpr::Derivative { .. } => 2,
            SyntaxExpr::Substitute { bindings, .. } => bindings.len().saturating_add(1),
            _ => 3,
        };
        let terms = self.terms(count, context)?;
        let term = match (expr, terms.as_slice()) {
            (SyntaxExpr::Derivative { variable, .. }, [order, operand]) => {
                let derivative = Term::derivative(operand, variable, order, context)?;
                // The variable is also a name around the call, where it can have a value.
                let value = match is_zero(order) {
                    true => None,
                    false => self.lookup(variable, false, context)?,
                };
                match value {
                    Some(value) if operand.free_symbols(context)?.contains(variable) => {
                        let value = self.host.term(&value, context)?;
                        Term::substitute(&derivative, &[(variable, value)], context)?
                    }
                    _ => derivative,
                }
            }
            (SyntaxExpr::Substitute { bindings, .. }, [target, values @ ..]) => {
                let names = bindings.iter().map(|(name, _)| name.as_str());
                let bindings: Vec<_> = names.zip(values.iter().cloned()).collect();
                Term::substitute(target, &bindings, context)?
            }
            (SyntaxExpr::Piecewise { .. }, [condition, then_branch, else_branch]) => {
                // The condition is the first operand of the expression that it is.
                let condition = condition.children().first().ok_or_else(internal)?;
                Term::piecewise(condition, then_branch, else_branch, context)?
            }
            _ => return Err(internal()),
        };
        let value = Value::from_term(term, context)?;
        self.release(count, context);
        self.push(value, context)
    }

    // -----------------------------------------------------------------------
    // Functions, commands and loops

    /// Schedules the call of the function `name` with the arguments `args`.
    fn call(&mut self, name: &str, args: &[usize], context: &mut Context) -> Result<()> {
        let Some(value) = self.lookup(name, true, context)? else {
            let message = "no function has the name that is called";
            return Err(Error::new(FaultKind::UnknownSymbol, None, message));
        };
        check_call(&value, args.len())?;
        self.steps.push(Step::Enter(value));
        self.values(args.iter(), context)
    }

    /// Opens a frame for `value`, a function, with the last values as its arguments.
    fn open(&mut self, value: Value, context: &mut Context) -> Result<()> {
        let Some(function) = value.as_user_function().cloned() else {
            return Err(internal());
        };
        let (params, body) = (function.definition().params(), function.body());
        let args = self.last(params.len())?;
        self.release(args.len(), context);
        let bound = self.frame.bound(context)?;
        let token = Some(context.enter_frame()?);
        let mut frame = LocalFrame::new(Code::Function(value, function.clone()), token, bound);
        for (param, arg) in params.iter().zip(args) {
            frame.declare(param, Some(arg), context)?;
        }
        let caller = std::mem::replace(&mut self.frame, frame);
        self.callers.push(caller);
        self.steps.push(Step::Return);
        match body {
            FnBody::Immediate(root) => self.steps.push(Step::Value(root)),
            FnBody::Delayed(root) => self.block(root),
        }
        Ok(())
    }

    /// Runs the command `node` on the last values, which stay until it is done.
    fn command(&mut self, node: usize, context: &mut Context) -> Result<Option<MathState>> {
        let code = self.frame.code.clone();
        let Some(CompiledNode::Value(ProgExpr::CommandCall { command, operands })) =
            code.nodes().get(node)
        else {
            return Err(internal());
        };
        let is_value = |operand: &&CommandOperand| matches!(operand, CommandOperand::Value(_));
        let given = self.last(operands.iter().filter(is_value).count())?;
        let word = operands.iter().find_map(|operand| match operand {
            CommandOperand::Value(_) => None,
            CommandOperand::Word(word) => Some(word.as_str()),
        });
        let iteration = match command.as_str() {
            "iter-collect" => Some(Iteration::list(iterator_in(&given)?, context)?),
            "iter-step" => Some(Iteration::step(iterator_in(&given)?, context)?),
            _ => None,
        };
        if let Some(iteration) = iteration {
            return self.iterate(iteration, Then::Command, context);
        }
        let result = self.host.command(command, &given, word, context)?;
        self.release(given.len(), context);
        match result {
            Settled::Value(value) => {
                self.push(value, context)?;
                Ok(None)
            }
            Settled::State(state) => Ok(Some(state)),
        }
    }

    /// Goes on with `iteration` up to its next call, which is scheduled, or to its end,
    /// which is for `then`.
    fn iterate(
        &mut self,
        iteration: Iteration,
        then: Then,
        context: &mut Context,
    ) -> Result<Option<MathState>> {
        let done = match iteration.go_on(context)? {
            Progress::Done(done) => done,
            Progress::State(state) => return Ok(Some(state)),
            Progress::Call(iteration, call) => {
                self.suspend(iteration, call, then, context)?;
                return Ok(None);
            }
        };
        match then {
            Then::Round(node) => self.round(node, done, context)?,
            Then::Command => {
                let value = self.host.iterated(done, context)?;
                self.release(1, context);
                self.push(value, context)?;
            }
            Then::End => self.iterated = Some(done),
        }
        Ok(None)
    }

    /// Schedules `call` and then the rest of `iteration`, which has stopped there.
    fn suspend(
        &mut self,
        iteration: Box<Iteration>,
        call: Call,
        then: Then,
        context: &mut Context,
    ) -> Result<()> {
        check_call(&call.function, 1)?;
        let reserved = context.reserve(iteration.retained())?;
        self.push(call.argument, context)?;
        self.steps.extend([
            Step::Resume {
                iteration,
                then,
                reserved,
            },
            Step::Enter(call.function),
        ]);
        Ok(())
    }

    /// Schedules the body of the loop `node` if the step that is `done` has given an
    /// element, and otherwise the next step or the end of the loop.
    fn round(&mut self, node: usize, done: Iterated, context: &mut Context) -> Result<()> {
        let Iterated::Step(advance) = done else {
            return Err(internal());
        };
        match advance.outcome {
            IteratorStep::Done => {
                let nothing = Tuple::from_values(&[], context)?;
                let nothing = Value::from_tuple(nothing, context)?;
                self.push(nothing, context)?;
            }
            IteratorStep::Skip => self.wait(node, advance.next, context)?,
            IteratorStep::Yield(element) => {
                let code = self.frame.code.clone();
                let Stmt::For { var, body, .. } = code.statement(node)? else {
                    return Err(internal());
                };
                self.wait(node, advance.next, context)?;
                self.steps.extend([Step::Leave, Step::Discard]);
                self.block(*body);
                self.frame.enter(ScopeKind::Round);
                self.frame.declare(var, Some(element), context)?;
            }
        }
        Ok(())
    }

    /// Reserves `iterator` and schedules the next round of its loop `node`.
    fn wait(&mut self, node: usize, iterator: IteratorValue, context: &mut Context) -> Result<()> {
        let reserved = context.reserve(iterator.storage())?;
        self.steps.push(Step::Round {
            node,
            iterator,
            reserved,
        });
        Ok(())
    }

    // -----------------------------------------------------------------------
    // Names and the values that wait

    /// The value of `name` where the machine is: that of the innermost scope which has
    /// it, or the one from outside the code. A name that is a symbol has none.
    ///
    /// # Errors
    ///
    /// `Fault(Unsupported)` for a value with a symbol that a `derivative` or a
    /// `substitute` around this place binds.
    fn lookup(&self, name: &str, is_called: bool, context: &mut Context) -> Result<Option<Value>> {
        let value = match (self.frame.find(name, is_called, context)?, &self.frame.code) {
            (Some(local), _) => local,
            (None, Code::Unit(..)) => self.host.outer(name),
            (None, Code::Function(value, function)) => {
                let is_itself = matches!(function.body(), FnBody::Delayed(_))
                    && function.definition().name() == name;
                let itself = is_itself.then_some(value);
                let found = itself.or_else(|| function.captured(name)).cloned();
                match found {
                    Some(value) => Some(taken_out(value, context)?),
                    None => None,
                }
            }
        };
        let binders = self.frame.binders().count() as u64;
        if let Some(value) = &value
            && binders > 0
        {
            let term = |value: &Value, context: &mut Context| self.host.term(value, context);
            let symbols = symbols_of(value, term, context)?;
            context.charge((symbols.len() as u64).saturating_mul(binders))?;
            let is_bound = |name| {
                let mut binders = self.frame.binders();
                binders.any(|scope| scope.names.contains_key(name))
            };
            if symbols.iter().any(is_bound) {
                return Err(unsupported(CAPTURED));
            }
        }
        Ok(value)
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

    /// The last `count` values, the first one first, which stay.
    fn last(&self, count: usize) -> Result<Vec<Value>> {
        let first = self.values.len().checked_sub(count);
        let last = first.and_then(|first| self.values.get(first..));
        let last = last.ok_or_else(internal)?.iter();
        Ok(last.map(|(value, _)| value.clone()).collect())
    }

    /// The terms for the last `count` values, which stay.
    fn terms(&self, count: usize, context: &mut Context) -> Result<Vec<Term>> {
        let values = self.last(count)?;
        let terms = values.iter().map(|value| self.host.term(value, context));
        terms.collect()
    }

    /// Drops the last `count` values.
    fn release(&mut self, count: usize, context: &mut Context) {
        let first = self.values.len().saturating_sub(count);
        for (_, reserved) in self.values.drain(first..) {
            context.release(reserved);
        }
    }
}

/// Whether `name` is the word of a truth value where literals are read.
fn is_truth_word(name: &str) -> bool {
    matches!(name, "true" | "false")
}

fn is_zero(term: &Term) -> bool {
    term.as_number().is_some_and(Rational::is_zero)
}

/// Checks that `value` is a function that takes `count` arguments.
fn check_call(value: &Value, count: usize) -> Result<()> {
    let Some(function) = value.as_user_function() else {
        return Err(unsupported("the value that is called is not a function"));
    };
    if function.definition().params().len() != count {
        let message = "a function is called with another number of arguments than it has \
                       parameters";
        return Err(Error::new(FaultKind::InvalidBinding, None, message));
    }
    Ok(())
}

/// The iterator that is the only one of the operands `given`.
fn iterator_in(given: &[Value]) -> Result<&IteratorValue> {
    let [source] = given else {
        return Err(internal());
    };
    let iterator = source.as_iterator();
    iterator.ok_or_else(|| unsupported("expected an iterator"))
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
