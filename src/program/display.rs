//! The canonical display of user functions and programs: their definition as a
//! source that compiles to the same unit, if there is one. A unit that only a
//! decoding gives is written by the same rules.
//!
//! The text holds the parentheses that the reading needs and no others. They
//! stand around an operand that binds less tightly than its place asks for,
//! around a name that would be read as the word of a statement at the start of
//! one, and around a truth value at the start of a condition or of the value
//! that an `if` decides on, where it would be read as a condition. Collections
//! are written with their constructors, as in the display of a value.
//!
//! The writer is a loop over one stack of what is still to be written, so the
//! nesting of a unit takes no native recursion. Every step charges one unit,
//! and every piece of text is charged as output before it is written.
//!
//! The machine that runs a program reads an expression by its text, as the
//! command entry does. That text is no output, so it is charged as work alone.

use std::collections::{BTreeMap, BTreeSet};

use crate::number::Integer;
use crate::syntax::tree::SyntaxOperator;
use crate::value::{MapKey, push_charged, quoted, write_integer, write_quoted};
use crate::{Context, Error, FaultKind, LimitField, Result};

use super::decimal::decimal_text;
use super::{
    ChainOperand, CommandOperand, CompiledFunction, CompiledNode, CompiledProgram, FnBody,
    FunctionDefinition, LitCondition, LiteralExpr, ProgCond, ProgExpr, Stmt, SyntaxExpr,
};

/// The work of one step of the writer.
const STEP_CHARGE: u64 = 1;

/// The words that start a statement of their own, whatever follows.
const STATEMENT_WORDS: [&str; 5] = ["fn", "let", "for", "return", "if"];

/// How tightly an expression binds, from the loosest to the tightest. A place
/// takes the expressions that bind at least as tightly as it asks for.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Binding {
    Sum,
    Product,
    Negation,
    Power,
    Operand,
}

/// What stands right before an expression, as far as it changes how its first
/// word is read.
#[derive(Clone, Copy)]
enum Start {
    /// Something after which every name is a name.
    Inside,
    /// The start of a statement.
    Statement,
    /// The start of a condition or of a value that an `if` decides on.
    Condition,
}

/// What is still to be written.
#[derive(Clone, Copy)]
enum TextStep<'a> {
    Node {
        node: usize,
        least: Binding,
        start: Start,
    },
    Text(&'a str),
    Key(&'a MapKey),
}

use TextStep::{Key, Text};

/// The node `node` in a place that takes every expression.
const fn whole(node: usize) -> TextStep<'static> {
    bound(node, Binding::Sum, Start::Inside)
}

const fn bound(node: usize, least: Binding, start: Start) -> TextStep<'static> {
    TextStep::Node { node, least, start }
}

/// The text of `function`, which has captured values under `captures`.
///
/// # Errors
///
/// `ResourceLimit` naming `max_output_bytes`, or `max_integer_bits` for a
/// number of more bits; and the request failures of the charges.
pub(super) fn function_text(
    function: &CompiledFunction,
    captures: &[String],
    context: &mut Context,
) -> Result<String> {
    let mut steps = definition_steps(&function.definition);
    steps.push(Text("; captures: ["));
    push_names(captures, &mut steps);
    steps.push(Text("]"));
    let mut out = Writer::default();
    out.write(&function.nodes, steps, context)?;
    Ok(out.text)
}

/// The text of `program`.
///
/// # Errors
///
/// As [`function_text`].
pub(super) fn program_text(program: &CompiledProgram, context: &mut Context) -> Result<String> {
    let block = program.nodes.len().saturating_sub(1);
    let mut out = Writer::default();
    let steps = vec![Text("program "), whole(block)];
    out.write(&program.nodes, steps, context)?;
    Ok(out.text)
}

/// The text of an expression that is no output, and what is in it.
#[derive(Default)]
pub(super) struct ExpressionText<'a> {
    pub(super) text: String,
    pub(super) symbols: BTreeSet<&'a str>,
    /// The variables of each `derivative`, which are symbols around it too.
    pub(super) variables: BTreeSet<&'a str>,
    /// The nodes for which a name stands.
    pub(super) parts: Vec<usize>,
}

/// The text of the expression `root` of `nodes`. That of a
/// condition is an expression which is 1 where the condition holds and 0 where it
/// does not. In the place of each node of `parts` stands its name, which is no
/// symbol here.
///
/// # Errors
///
/// As [`function_text`], without `max_output_bytes`.
pub(super) fn expression_text<'a>(
    nodes: &'a [CompiledNode],
    root: usize,
    parts: &'a BTreeMap<usize, String>,
    context: &mut Context,
) -> Result<ExpressionText<'a>> {
    let mut out = Writer {
        text: String::new(),
        found: Some(ExpressionText::default()),
        parts: Some(parts),
    };
    let steps = match nodes.get(root) {
        Some(CompiledNode::Condition(_)) => {
            vec![Text("piecewise("), whole(root), Text(", 1, 0)")]
        }
        _ => vec![whole(root)],
    };
    out.write(nodes, steps, context)?;
    Ok(ExpressionText {
        text: out.text,
        ..out.found.unwrap_or_default()
    })
}

/// A text that is being written.
#[derive(Default)]
struct Writer<'a> {
    text: String,
    /// What is in a text that is no output, and `None` for one that is.
    found: Option<ExpressionText<'a>>,
    /// The names that stand for nodes.
    parts: Option<&'a BTreeMap<usize, String>>,
}

impl<'a> Writer<'a> {
    /// Writes `steps`, the first one first, with the nodes that they name.
    fn write(
        &mut self,
        nodes: &'a [CompiledNode],
        mut steps: Vec<TextStep<'a>>,
        context: &mut Context,
    ) -> Result<()> {
        steps.reverse();
        while let Some(step) = steps.pop() {
            context.charge(STEP_CHARGE)?;
            if let TextStep::Node { node, .. } = step
                && let Some(name) = self.parts.and_then(|parts| parts.get(&node))
            {
                self.push(name, context)?;
                if let Some(found) = &mut self.found {
                    found.parts.push(node);
                }
                continue;
            }
            let parts = match step {
                Text(text) => {
                    self.push(text, context)?;
                    continue;
                }
                Key(key) => {
                    match key {
                        MapKey::Bool(value) => self.push(truth_text(*value), context)?,
                        MapKey::Integer(value) => self.push_integer(value, context)?,
                        MapKey::Text(text) => self.push_quoted(text, context)?,
                    }
                    continue;
                }
                TextStep::Node { node, least, start } => match nodes.get(node) {
                    Some(CompiledNode::Value(ProgExpr::Lit(LiteralExpr::Text(text)))) => {
                        self.push_quoted(text, context)?;
                        continue;
                    }
                    Some(CompiledNode::Value(ProgExpr::Lit(LiteralExpr::Expr(
                        SyntaxExpr::Number(value),
                    )))) => {
                        let text = decimal_text(value, context)?;
                        self.push(&text, context)?;
                        continue;
                    }
                    Some(node) => {
                        self.note_names(node);
                        node_steps(node, least, start)
                    }
                    None => return Err(internal()),
                },
            };
            steps.extend(parts.into_iter().rev());
        }
        Ok(())
    }

    /// Notes the name of `node`, a symbol or a `derivative`, in a text that is no output.
    fn note_names(&mut self, node: &'a CompiledNode) {
        if let Some(found) = &mut self.found
            && let CompiledNode::Value(ProgExpr::Lit(LiteralExpr::Expr(expr))) = node
        {
            _ = match expr {
                SyntaxExpr::Symbol(name) => found.symbols.insert(name),
                SyntaxExpr::Derivative { variable, .. } => found.variables.insert(variable),
                _ => false,
            };
        }
    }

    fn push(&mut self, text: &str, context: &mut Context) -> Result<()> {
        if self.found.is_none() {
            return push_charged(&mut self.text, text, context);
        }
        context.charge(text.len() as u64)?;
        self.text.push_str(text);
        Ok(())
    }

    fn push_integer(&mut self, value: &Integer, context: &mut Context) -> Result<()> {
        if self.found.is_none() {
            return write_integer(value, &mut self.text, context);
        }
        context.check(LimitField::IntegerBits, value.bits())?;
        self.push(&value.to_string(), context)
    }

    fn push_quoted(&mut self, text: &str, context: &mut Context) -> Result<()> {
        if self.found.is_none() {
            return write_quoted(text, &mut self.text, context);
        }
        context.charge(text.len() as u64)?;
        self.push(&quoted(text), context)
    }
}

/// What the text of `node` consists of.
fn node_steps(node: &CompiledNode, least: Binding, start: Start) -> Vec<TextStep<'_>> {
    match node {
        CompiledNode::Value(ProgExpr::Lit(literal)) => {
            if binding(literal) < least || is_misread(literal, start) {
                let mut steps = vec![Text("(")];
                steps.extend(literal_steps(literal, Start::Inside));
                steps.push(Text(")"));
                steps
            } else {
                literal_steps(literal, start)
            }
        }
        CompiledNode::Value(ProgExpr::Call { name, args }) => {
            let mut steps = vec![Text("call "), Text(name), Text("(")];
            push_list(args.iter().map(|arg| [whole(*arg)]), &mut steps);
            steps.push(Text(")"));
            steps
        }
        CompiledNode::Value(ProgExpr::CommandCall { command, operands }) => {
            let mut steps = vec![Text("run "), Text(command), Text("(")];
            let operands = operands.iter().map(|operand| match operand {
                CommandOperand::Value(value) => [whole(*value)],
                CommandOperand::Word(word) => [Text(word)],
            });
            push_list(operands, &mut steps);
            steps.push(Text(")"));
            steps
        }
        CompiledNode::Condition(condition) => condition_steps(condition),
        CompiledNode::Statement(statement) => statement_steps(statement),
        CompiledNode::Block(body) => {
            let mut steps = vec![Text("{ ")];
            for (index, statement) in body.statements.iter().enumerate() {
                if index > 0 {
                    steps.push(Text("; "));
                }
                steps.push(whole(*statement));
            }
            steps.push(Text(" }"));
            steps
        }
    }
}

fn statement_steps(statement: &Stmt) -> Vec<TextStep<'_>> {
    match statement {
        Stmt::Expr(value) => vec![bound(*value, Binding::Sum, Start::Statement)],
        Stmt::Let { name, value } => vec![Text("let "), Text(name), Text(" = "), whole(*value)],
        Stmt::LocalFn(definition) => definition_steps(definition),
        Stmt::For { var, source, body } => vec![
            Text("for "),
            Text(var),
            Text(" in "),
            whole(*source),
            Text(" do "),
            whole(*body),
        ],
        Stmt::Return(value) => vec![Text("return "), whole(*value)],
        Stmt::If {
            cond,
            then_body,
            else_body,
        } => {
            let (ProgCond::Cond(cond) | ProgCond::Expr(cond)) = cond;
            vec![
                Text("if "),
                bound(*cond, Binding::Sum, Start::Condition),
                Text(" then "),
                whole(*then_body),
                Text(" else "),
                whole(*else_body),
            ]
        }
    }
}

/// The definition of a function, whole or local.
fn definition_steps(definition: &FunctionDefinition) -> Vec<TextStep<'_>> {
    let mut steps = vec![Text("fn "), Text(&definition.name), Text("(")];
    push_names(&definition.params, &mut steps);
    let sign = match definition.body {
        FnBody::Immediate(_) => ") = ",
        FnBody::Delayed(_) => ") := ",
    };
    steps.extend([Text(sign), whole(definition.body.root())]);
    steps
}

/// How tightly a value binds.
const fn binding(literal: &LiteralExpr) -> Binding {
    match literal {
        LiteralExpr::Expr(SyntaxExpr::Sum(_)) => Binding::Sum,
        LiteralExpr::Expr(SyntaxExpr::Product(_)) => Binding::Product,
        LiteralExpr::Expr(SyntaxExpr::Negate(_)) => Binding::Negation,
        LiteralExpr::Expr(SyntaxExpr::Power { .. }) => Binding::Power,
        _ => Binding::Operand,
    }
}

/// Whether the word that `literal` begins with means something else at `start`.
fn is_misread(literal: &LiteralExpr, start: Start) -> bool {
    match (start, literal) {
        (
            Start::Statement,
            LiteralExpr::Expr(SyntaxExpr::Symbol(name) | SyntaxExpr::Call { name, .. }),
        ) => STATEMENT_WORDS.contains(&name.as_str()),
        (Start::Condition, LiteralExpr::Truth(_)) => true,
        (Start::Condition, LiteralExpr::Expr(SyntaxExpr::Symbol(name))) => {
            name == "true" || name == "false"
        }
        _ => false,
    }
}

fn literal_steps(literal: &LiteralExpr, start: Start) -> Vec<TextStep<'_>> {
    let (head, entries) = match literal {
        LiteralExpr::Expr(expr) => return expression_steps(expr, start),
        LiteralExpr::Truth(value) => return vec![Text(truth_text(*value))],
        // The writer writes a string itself.
        LiteralExpr::Text(text) => return vec![Text(text)],
        LiteralExpr::List(elements) => return call_steps("list(", elements),
        LiteralExpr::Tuple(elements) => return call_steps("tuple(", elements),
        LiteralExpr::Record(fields) => {
            let fields = fields.iter().map(|(name, value)| (Text(name), value));
            ("record(", fields.collect::<Vec<_>>())
        }
        LiteralExpr::Map(entries) => {
            let entries = entries.iter().map(|(key, value)| (Key(key), value));
            ("map(", entries.collect())
        }
    };
    let mut steps = vec![Text(head)];
    let entries = entries.into_iter();
    push_list(
        entries.map(|(key, value)| [key, Text(": "), whole(*value)]),
        &mut steps,
    );
    steps.push(Text(")"));
    steps
}

fn expression_steps(expr: &SyntaxExpr, start: Start) -> Vec<TextStep<'_>> {
    match expr {
        // The writer writes a number itself.
        SyntaxExpr::Number(_) => Vec::new(),
        SyntaxExpr::Constant(name) | SyntaxExpr::Symbol(name) => vec![Text(name)],
        SyntaxExpr::Undefined => vec![Text("undefined")],
        SyntaxExpr::Negate(operand) => {
            vec![Text("-"), bound(*operand, Binding::Negation, Start::Inside)]
        }
        SyntaxExpr::Power { base, exponent } => vec![
            bound(*base, Binding::Operand, start),
            Text("^"),
            bound(*exponent, Binding::Negation, Start::Inside),
        ],
        SyntaxExpr::Sum(operands) => chain_steps(operands, Binding::Product, start),
        SyntaxExpr::Product(operands) => chain_steps(operands, Binding::Negation, start),
        SyntaxExpr::Call { name, args } => {
            let mut steps = vec![Text(name)];
            steps.extend(call_steps("(", args));
            steps
        }
        SyntaxExpr::Piecewise {
            condition,
            then_branch,
            else_branch,
        } => call_steps("piecewise(", [condition, then_branch, else_branch]),
        SyntaxExpr::Derivative {
            expr,
            variable,
            order,
        } => vec![
            Text("derivative("),
            whole(*expr),
            Text(", "),
            Text(variable),
            Text(", "),
            whole(*order),
            Text(")"),
        ],
        SyntaxExpr::Substitute { target, bindings } => {
            let mut steps = vec![Text("substitute("), whole(*target)];
            for (name, value) in bindings {
                steps.extend([Text(", "), Text(name), Text(" = "), whole(*value)]);
            }
            steps.push(Text(")"));
            steps
        }
        SyntaxExpr::RealRoot { polynomial, index } => call_steps("root(", [polynomial, index]),
        SyntaxExpr::ComplexRoot { polynomial, index } => call_steps("croot(", [polynomial, index]),
    }
}

/// A chain of `operands`, each of which binds at least as tightly as `least`.
fn chain_steps(operands: &[ChainOperand], least: Binding, start: Start) -> Vec<TextStep<'static>> {
    let mut steps = Vec::with_capacity(operands.len().saturating_mul(2));
    for operand in operands {
        let (operator, start) = match operand.operator {
            SyntaxOperator::Leading => ("", start),
            SyntaxOperator::Add => (" + ", Start::Inside),
            SyntaxOperator::Subtract => (" - ", Start::Inside),
            SyntaxOperator::Multiply => ("*", Start::Inside),
            SyntaxOperator::Divide => ("/", Start::Inside),
        };
        if !operator.is_empty() {
            steps.push(Text(operator));
        }
        steps.push(bound(operand.node, least, start));
    }
    steps
}

fn condition_steps(condition: &LitCondition) -> Vec<TextStep<'_>> {
    match condition {
        LitCondition::Truth(value) => vec![Text(truth_text(*value))],
        LitCondition::Not(operand) => call_steps("not(", [operand]),
        LitCondition::And(operands) => call_steps("and(", operands),
        LitCondition::Or(operands) => call_steps("or(", operands),
        LitCondition::Defined(operand) => call_steps("defined(", [operand]),
        LitCondition::Predicate { property, operand } => {
            let mut steps = vec![Text("is_"), Text(property.as_str())];
            steps.extend(call_steps("(", [operand]));
            steps
        }
        LitCondition::Comparison {
            relation,
            left,
            right,
        } => vec![
            bound(*left, Binding::Sum, Start::Condition),
            Text(" "),
            Text(relation.symbol()),
            Text(" "),
            whole(*right),
        ],
    }
}

/// `open`, which ends in a `(`, the nodes `args` with commas between them, and
/// a `)`.
fn call_steps<'a>(
    open: &'static str,
    args: impl IntoIterator<Item = &'a usize>,
) -> Vec<TextStep<'static>> {
    let mut steps = vec![Text(open)];
    push_list(args.into_iter().map(|arg| [whole(*arg)]), &mut steps);
    steps.push(Text(")"));
    steps
}

/// Appends `names` with commas between them.
fn push_names<'a>(names: &'a [String], steps: &mut Vec<TextStep<'a>>) {
    push_list(names.iter().map(|name| [Text(name)]), steps);
}

/// Appends `items` with commas between them.
fn push_list<'a, const N: usize>(
    items: impl Iterator<Item = [TextStep<'a>; N]>,
    steps: &mut Vec<TextStep<'a>>,
) {
    for (index, item) in items.enumerate() {
        if index > 0 {
            steps.push(Text(", "));
        }
        steps.extend(item);
    }
}

const fn truth_text(value: bool) -> &'static str {
    if value { "true" } else { "false" }
}

/// The fault of a unit that the compiler does not make.
fn internal() -> Error {
    Error::new(
        FaultKind::Internal,
        None,
        "the display was given a unit that the compiler does not make",
    )
}
