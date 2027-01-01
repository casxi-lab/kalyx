//! The free names of a compiled unit: the symbols and the functions that it
//! reads from outside itself, by the rules of the dependencies contract.
//!
//! What a name is in the unit decides, not how it is spelled. A symbol counts
//! even when it is called `sin` or `list`, and so does the name of a user
//! function that is called. The constants, the truth values, the head of a
//! built-in call, the name of a command and its words, the keys of records and
//! maps, and the variable of a `derivative` are no such names.
//!
//! Two kinds of names hide those of the same spelling. A local name, that of a
//! `let`, a `for`, a parameter or a local function, hides symbols and functions,
//! and so does the name of a delayed function in its own body. A variable that
//! a `substitute` binds hides symbols alone, in its target; and the symbols of
//! the polynomial of a `root` or a `croot` are variables of that polynomial,
//! none of them free.
//!
//! The walk visits every node of the vector once, from one explicit stack, on
//! which the ends of the scopes wait between the nodes. It charges one unit for
//! each of them, for each parameter, and for the function or the call form that
//! the unit holds itself. The names are borrowed from the unit until all are
//! found, and their cost, one node and its bytes for each name, is checked
//! before any of them is copied.

use std::collections::BTreeSet;

use crate::context::Storage;
use crate::{Context, Error, FaultKind, LimitScope, Result, registry};

use super::{
    CommandOperand, CompiledCall, CompiledExpr, CompiledFunction, CompiledNode, CompiledProgram,
    FnBody, FunctionDefinition, LitCondition, LiteralExpr, ProgCond, ProgExpr, Stmt, SyntaxExpr,
};

/// The work units charged for each node, before it is visited.
const VISIT_CHARGE: u64 = 1;

impl CompiledExpr {
    /// The free names of the expression, distinct and in ascending order of
    /// their UTF-8 bytes.
    ///
    /// # Errors
    ///
    /// The failures of the charges; `ResourceLimit` with `LimitField::Nodes` or
    /// `LimitField::StorageBytes` when the names do not fit; and
    /// `Fault(Internal)` for a unit that the compiler does not make.
    pub(crate) fn free_names(&self, context: &mut Context) -> Result<Vec<String>> {
        let mut walk = NameWalk::new(&self.nodes);
        walk.visit_root();
        walk.names(context)
    }

    /// The free names of the expression for which `keep` returns `true`,
    /// charging one work unit per candidate name before checking storage and
    /// copying the retained names.
    pub(crate) fn free_names_filtered(
        &self,
        keep: impl FnMut(&str) -> bool,
        context: &mut Context,
    ) -> Result<Vec<String>> {
        let mut walk = NameWalk::new(&self.nodes);
        walk.visit_root();
        walk.names_where(keep, true, context)
    }
}

impl CompiledFunction {
    /// The free names of the function, as [`CompiledExpr::free_names`].
    pub(crate) fn free_names(&self, context: &mut Context) -> Result<Vec<String>> {
        let mut walk = NameWalk::new(&self.nodes);
        context.charge(VISIT_CHARGE)?;
        walk.definition(&self.definition, context)?;
        walk.names(context)
    }

    /// The filtered free names of the function, as
    /// [`CompiledExpr::free_names_filtered`].
    pub(crate) fn free_names_filtered(
        &self,
        keep: impl FnMut(&str) -> bool,
        context: &mut Context,
    ) -> Result<Vec<String>> {
        let mut walk = NameWalk::new(&self.nodes);
        context.charge(VISIT_CHARGE)?;
        walk.definition(&self.definition, context)?;
        walk.names_where(keep, true, context)
    }
}

impl CompiledProgram {
    /// The free names of the program, as [`CompiledExpr::free_names`].
    pub(crate) fn free_names(&self, context: &mut Context) -> Result<Vec<String>> {
        let mut walk = NameWalk::new(&self.nodes);
        walk.visit_root();
        walk.names(context)
    }

    /// The filtered free names of the program, as
    /// [`CompiledExpr::free_names_filtered`].
    pub(crate) fn free_names_filtered(
        &self,
        keep: impl FnMut(&str) -> bool,
        context: &mut Context,
    ) -> Result<Vec<String>> {
        let mut walk = NameWalk::new(&self.nodes);
        walk.visit_root();
        walk.names_where(keep, true, context)
    }
}

impl CompiledCall {
    /// The free names of the call form, as [`CompiledExpr::free_names`]: that of
    /// the function and those of the arguments.
    pub(crate) fn free_names(&self, context: &mut Context) -> Result<Vec<String>> {
        let mut walk = NameWalk::new(&self.nodes);
        context.charge(VISIT_CHARGE)?;
        walk.function(&self.name);
        walk.visit_all(self.args.iter().copied(), false);
        walk.names(context)
    }

    /// The filtered free names of the call form, as
    /// [`CompiledExpr::free_names_filtered`].
    pub(crate) fn free_names_filtered(
        &self,
        keep: impl FnMut(&str) -> bool,
        context: &mut Context,
    ) -> Result<Vec<String>> {
        let mut walk = NameWalk::new(&self.nodes);
        context.charge(VISIT_CHARGE)?;
        walk.function(&self.name);
        walk.visit_all(self.args.iter().copied(), false);
        walk.names_where(keep, true, context)
    }
}

/// One step on the explicit stack of the walk.
enum NameStep<'a> {
    /// Visit the node `node`, whose symbols are variables of the polynomial
    /// of a `root` or a `croot` if `in_polynomial`.
    Visit { node: usize, in_polynomial: bool },
    /// Declare the local name.
    Declare(&'a str),
    /// End the scopes of the local names declared since the mark.
    EndLocals(usize),
    /// End the scopes of the variables declared since the mark.
    EndVariables(usize),
}

/// The names of one kind that hide others where the walk is.
#[derive(Default)]
struct NameScope<'a> {
    hidden: BTreeSet<&'a str>,
    /// The names of `hidden` in the order in which they were declared.
    order: Vec<&'a str>,
}

impl<'a> NameScope<'a> {
    fn hides(&self, name: &str) -> bool {
        self.hidden.contains(name)
    }

    /// The mark of the names declared so far, for [`NameScope::end`].
    fn mark(&self) -> usize {
        self.order.len()
    }

    /// Declares `name`. One that is hidden already stays so: the scope that
    /// hid it ends no earlier than this one.
    fn declare(&mut self, name: &'a str) {
        if self.hidden.insert(name) {
            self.order.push(name);
        }
    }

    /// Takes back the names declared since `mark`.
    fn end(&mut self, mark: usize) {
        for name in self.order.drain(mark..) {
            self.hidden.remove(name);
        }
    }
}

/// The walk over the nodes of a unit.
struct NameWalk<'a> {
    nodes: &'a [CompiledNode],
    steps: Vec<NameStep<'a>>,
    /// The local names, which hide symbols and functions.
    locals: NameScope<'a>,
    /// The variables of the `substitute`s around, which hide symbols alone.
    variables: NameScope<'a>,
    found: BTreeSet<&'a str>,
}

impl<'a> NameWalk<'a> {
    fn new(nodes: &'a [CompiledNode]) -> Self {
        Self {
            nodes,
            steps: Vec::new(),
            locals: NameScope::default(),
            variables: NameScope::default(),
            found: BTreeSet::new(),
        }
    }

    /// Schedules the last node, the root of an expression and of a program.
    fn visit_root(&mut self) {
        self.visit(self.nodes.len().saturating_sub(1), false);
    }

    /// Schedules the node `node`, before every step that waits already.
    fn visit(&mut self, node: usize, in_polynomial: bool) {
        self.steps.push(NameStep::Visit {
            node,
            in_polynomial,
        });
    }

    /// Schedules `nodes`, the last of them first. In an expression the order
    /// changes nothing.
    fn visit_all(&mut self, nodes: impl IntoIterator<Item = usize>, in_polynomial: bool) {
        for node in nodes {
            self.visit(node, in_polynomial);
        }
    }

    /// Takes the scheduled steps until none is left, and copies the names that
    /// they found once their cost is checked.
    fn names(self, context: &mut Context) -> Result<Vec<String>> {
        self.names_where(|_| true, false, context)
    }

    /// Takes the scheduled steps until none is left, keeps the names for which
    /// `keep` returns `true` (charging one work unit per candidate when
    /// `charge_filter` is `true`), checks the storage cost of the retained
    /// names, and copies them.
    fn names_where(
        mut self,
        mut keep: impl FnMut(&str) -> bool,
        charge_filter: bool,
        context: &mut Context,
    ) -> Result<Vec<String>> {
        let nodes = self.nodes;
        while let Some(step) = self.steps.pop() {
            match step {
                NameStep::Visit {
                    node,
                    in_polynomial,
                } => {
                    context.charge(VISIT_CHARGE)?;
                    let Some(node) = nodes.get(node) else {
                        return Err(internal());
                    };
                    self.node(node, in_polynomial, context)?;
                }
                NameStep::Declare(name) => self.locals.declare(name),
                NameStep::EndLocals(mark) => self.locals.end(mark),
                NameStep::EndVariables(mark) => self.variables.end(mark),
            }
        }
        let mut kept = Vec::new();
        let mut cost = Storage::ZERO;
        for name in self.found {
            if charge_filter {
                context.charge(VISIT_CHARGE)?;
            }
            if keep(name) {
                cost = cost.saturating_add(Storage::new(1, name.len() as u64));
                kept.push(name);
            }
        }
        context.check_storage(cost, LimitScope::Value)?;
        Ok(kept.into_iter().map(String::from).collect())
    }

    fn node(
        &mut self,
        node: &'a CompiledNode,
        in_polynomial: bool,
        context: &mut Context,
    ) -> Result<()> {
        match node {
            CompiledNode::Value(value) => self.value(value, in_polynomial),
            CompiledNode::Condition(condition) => self.condition(condition, in_polynomial),
            CompiledNode::Statement(statement) => self.statement(statement, context)?,
            CompiledNode::Block(body) => {
                self.steps.push(NameStep::EndLocals(self.locals.mark()));
                self.visit_all(body.statements.iter().rev().copied(), false);
            }
        }
        Ok(())
    }

    /// A statement. A name that it declares hides others after it, until the
    /// end of its block.
    fn statement(&mut self, statement: &'a Stmt, context: &mut Context) -> Result<()> {
        match statement {
            Stmt::Expr(value) | Stmt::Return(value) => self.visit(*value, false),
            Stmt::Let { name, value } => {
                self.steps.push(NameStep::Declare(name));
                self.visit(*value, false);
            }
            Stmt::LocalFn(definition) => {
                self.steps.push(NameStep::Declare(&definition.name));
                self.definition(definition, context)?;
            }
            Stmt::For { var, source, body } => {
                self.steps.push(NameStep::EndLocals(self.locals.mark()));
                self.visit(*body, false);
                self.steps.push(NameStep::Declare(var));
                self.visit(*source, false);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
            } => {
                let (ProgCond::Cond(cond) | ProgCond::Expr(cond)) = cond;
                self.visit_all([*cond, *then_body, *else_body], false);
            }
        }
        Ok(())
    }

    /// The definition of a function: its parameters hide names in its body, and
    /// so does its own name if the body is a block.
    fn definition(
        &mut self,
        definition: &'a FunctionDefinition,
        context: &mut Context,
    ) -> Result<()> {
        self.steps.push(NameStep::EndLocals(self.locals.mark()));
        for param in &definition.params {
            context.charge(VISIT_CHARGE)?;
            self.locals.declare(param);
        }
        let body = match definition.body {
            FnBody::Immediate(body) => body,
            FnBody::Delayed(body) => {
                self.locals.declare(&definition.name);
                body
            }
        };
        self.visit(body, false);
        Ok(())
    }

    fn value(&mut self, value: &'a ProgExpr, in_polynomial: bool) {
        match value {
            ProgExpr::Lit(literal) => self.literal(literal, in_polynomial),
            ProgExpr::Call { name, args } => {
                self.function(name);
                self.visit_all(args.iter().copied(), in_polynomial);
            }
            ProgExpr::CommandCall { operands, .. } => {
                for operand in operands {
                    match operand {
                        CommandOperand::Value(value) => self.visit(*value, in_polynomial),
                        CommandOperand::Word(_) => {}
                    }
                }
            }
        }
    }

    fn literal(&mut self, literal: &'a LiteralExpr, in_polynomial: bool) {
        match literal {
            LiteralExpr::Expr(expr) => self.expression(expr, in_polynomial),
            LiteralExpr::Truth(_) | LiteralExpr::Text(_) => {}
            LiteralExpr::List(elements) | LiteralExpr::Tuple(elements) => {
                self.visit_all(elements.iter().copied(), in_polynomial);
            }
            LiteralExpr::Record(fields) => {
                self.visit_all(fields.iter().map(|(_, value)| *value), in_polynomial);
            }
            LiteralExpr::Map(entries) => {
                self.visit_all(entries.iter().map(|(_, value)| *value), in_polynomial);
            }
        }
    }

    fn expression(&mut self, expr: &'a SyntaxExpr, in_polynomial: bool) {
        match expr {
            SyntaxExpr::Number(_) | SyntaxExpr::Constant(_) | SyntaxExpr::Undefined => {}
            SyntaxExpr::Symbol(name) => {
                if !in_polynomial && !self.locals.hides(name) && !self.variables.hides(name) {
                    self.found.insert(name);
                }
            }
            SyntaxExpr::Negate(operand) => self.visit(*operand, in_polynomial),
            SyntaxExpr::Power { base, exponent } => {
                self.visit_all([*base, *exponent], in_polynomial);
            }
            SyntaxExpr::Sum(operands) | SyntaxExpr::Product(operands) => {
                self.visit_all(operands.iter().map(|operand| operand.node), in_polynomial);
            }
            SyntaxExpr::Call { name, args } => {
                if registry::lookup(name.as_bytes()).is_none() {
                    self.function(name);
                }
                self.visit_all(args.iter().copied(), in_polynomial);
            }
            SyntaxExpr::Piecewise {
                condition,
                then_branch,
                else_branch,
            } => {
                let parts = [*condition, *then_branch, *else_branch];
                self.visit_all(parts, in_polynomial);
            }
            SyntaxExpr::Derivative { expr, order, .. } => {
                self.visit_all([*expr, *order], in_polynomial);
            }
            SyntaxExpr::Substitute { target, bindings } => {
                // The values are visited after the target, outside the scope
                // of the variables.
                self.visit_all(bindings.iter().map(|(_, value)| *value), in_polynomial);
                self.steps
                    .push(NameStep::EndVariables(self.variables.mark()));
                for (name, _) in bindings {
                    self.variables.declare(name);
                }
                self.visit(*target, in_polynomial);
            }
            SyntaxExpr::RealRoot { polynomial, index }
            | SyntaxExpr::ComplexRoot { polynomial, index } => {
                self.visit(*polynomial, true);
                self.visit(*index, in_polynomial);
            }
        }
    }

    fn condition(&mut self, condition: &'a LitCondition, in_polynomial: bool) {
        match condition {
            LitCondition::Truth(_) => {}
            LitCondition::Not(operand)
            | LitCondition::Defined(operand)
            | LitCondition::Predicate { operand, .. } => self.visit(*operand, in_polynomial),
            LitCondition::And(operands) | LitCondition::Or(operands) => {
                self.visit_all(operands.iter().copied(), in_polynomial);
            }
            LitCondition::Comparison { left, right, .. } => {
                self.visit_all([*left, *right], in_polynomial);
            }
        }
    }

    /// The name of a user function that is called.
    fn function(&mut self, name: &'a str) {
        if !self.locals.hides(name) {
            self.found.insert(name);
        }
    }
}

/// The fault of a unit that the compiler does not make.
fn internal() -> Error {
    Error::new(
        FaultKind::Internal,
        None,
        "the walk for free names was given a unit that the compiler does not make",
    )
}
