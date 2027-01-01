//! The syntax of user functions and programs on the wire.
//!
//! A tree of nodes is written from its root on, each node before those that it
//! holds: the code of its shape, its own data, and then its child nodes. The
//! place of a node says which codes it may have, and a block has none, since
//! its place says what it is. In memory the nodes of a unit are one vector in
//! postorder, so the writer starts at the last node and the reader puts a node
//! into the vector once all its child nodes are there. Both are loops over one
//! stack, so no nesting takes native recursion.
//!
//! The conditions on names and commands that the contract checks last do not end
//! the reading: the reader says at its end whether all of them hold.

use std::collections::BTreeSet;

use super::codes::flag_from_code;
use super::containers::Input;
use super::invalid;
use super::keys::{check_key, read_key};
use super::payload::broken;
use super::pieces::Piece;
use super::reader::{is_identifier, reduced};
use super::terms::{property_code, property_from_code, relation_code, relation_from_code};
use crate::number::Integer;
use crate::program::{
    ChainOperand, CommandOperand, CompiledNode, FnBody, FunctionDefinition, LitCondition,
    LiteralExpr, ProgCond, ProgExpr, ProgramBody, Stmt, SyntaxExpr, is_decimal, program_cost,
};
use crate::syntax::commands::{ProgramOperandKind, program_command};
use crate::syntax::is_built_in;
use crate::syntax::tree::SyntaxOperator;
use crate::term::{continues_name, is_reserved};
use crate::value::{Key, MapKey};
use crate::{Context, LimitField, Result, registry};

/// The work of writing or reading one node.
const NODE_CHARGE: u64 = 1;

const NUMBER: u8 = 0x00;
const CONSTANT: u8 = 0x01;
const UNDEFINED: u8 = 0x02;
const SYMBOL: u8 = 0x03;
const NEGATE: u8 = 0x04;
const POWER: u8 = 0x05;
const SUM: u8 = 0x06;
const PRODUCT: u8 = 0x07;
const CALL: u8 = 0x08;
const PIECEWISE: u8 = 0x09;
const DERIVATIVE: u8 = 0x0A;
const SUBSTITUTE: u8 = 0x0B;
const REAL_ROOT: u8 = 0x0C;
const COMPLEX_ROOT: u8 = 0x0D;
const TRUTH: u8 = 0x0E;
const TEXT: u8 = 0x0F;
const LIST: u8 = 0x10;
const TUPLE: u8 = 0x11;
const RECORD: u8 = 0x12;
const MAP: u8 = 0x13;
const TRUTH_CONDITION: u8 = 0x14;
const COMPARISON: u8 = 0x15;
const PROPERTY: u8 = 0x16;
const DEFINED: u8 = 0x17;
const NOT: u8 = 0x18;
const AND: u8 = 0x19;
const OR: u8 = 0x1A;
const STATEMENT: u8 = 0x1B;
const LET: u8 = 0x1C;
const LOCAL_FUNCTION: u8 = 0x1D;
const FOR: u8 = 0x1E;
const RETURN: u8 = 0x1F;
const IF: u8 = 0x20;
const CALL_FORM: u8 = 0x21;
const COMMAND: u8 = 0x22;

/// The code of the mode of a function: 0 for `=` and 1 for `:=`.
const fn mode_code(body: FnBody) -> u8 {
    match body {
        FnBody::Immediate(_) => 0x00,
        FnBody::Delayed(_) => 0x01,
    }
}

/// The codes of the operators of a sum and of a product, by their position.
const SUM_OPERATORS: [SyntaxOperator; 2] = [SyntaxOperator::Add, SyntaxOperator::Subtract];
const PRODUCT_OPERATORS: [SyntaxOperator; 2] = [SyntaxOperator::Multiply, SyntaxOperator::Divide];

// ---------------------------------------------------------------------------
// Encoding

/// Lists the name, the mode and the parameters of `definition`.
///
/// # Errors
///
/// `ResourceLimit` naming `max_input_bytes` for a longer name.
pub(super) fn list_head<'a>(
    definition: &'a FunctionDefinition,
    add: &mut impl FnMut(Piece<'a>),
    context: &Context,
) -> Result<()> {
    list_name(&definition.name, add, context)?;
    add(Piece::Byte(mode_code(definition.body)));
    list_names(
        definition.params.iter(),
        definition.params.len(),
        add,
        context,
    )
}

/// Lists the tree with the root `root` of `nodes`, after the checks of its
/// fields in the order of the wire. Charges one unit for each node.
///
/// # Errors
///
/// `ResourceLimit` for the first field above its limit, the request failures of
/// the charge, and `Fault(Internal)` for nodes that are no unit.
pub(super) fn list_syntax<'a>(
    nodes: &'a [CompiledNode],
    root: usize,
    add: &mut impl FnMut(Piece<'a>),
    context: &mut Context,
) -> Result<()> {
    let mut work = vec![root];
    while let Some(index) = work.pop() {
        context.charge(NODE_CHARGE)?;
        let Some(node) = nodes.get(index) else {
            return Err(broken("a node of a unit that does not exist"));
        };
        list_node(node, add, context)?;
        work.extend(node.held().into_iter().rev());
    }
    Ok(())
}

/// Lists the code and the own data of `node`.
fn list_node<'a>(
    node: &'a CompiledNode,
    add: &mut impl FnMut(Piece<'a>),
    context: &Context,
) -> Result<()> {
    match node {
        CompiledNode::Value(ProgExpr::Lit(literal)) => list_literal(literal, add, context),
        CompiledNode::Value(ProgExpr::Call { name, args }) => {
            add(Piece::Byte(CALL_FORM));
            list_name(name, add, context)?;
            add(Piece::Size(args.len() as u64));
            Ok(())
        }
        CompiledNode::Value(ProgExpr::CommandCall { command, operands }) => {
            add(Piece::Byte(COMMAND));
            list_name(command, add, context)?;
            add(Piece::Size(operands.len() as u64));
            for operand in operands {
                match operand {
                    CommandOperand::Value(_) => add(Piece::Byte(0x00)),
                    CommandOperand::Word(word) => {
                        add(Piece::Byte(0x01));
                        list_name(word, add, context)?;
                    }
                }
            }
            Ok(())
        }
        CompiledNode::Condition(condition) => {
            list_condition(condition, add);
            Ok(())
        }
        CompiledNode::Statement(statement) => list_statement(statement, add, context),
        CompiledNode::Block(body) => {
            add(Piece::Size(body.statements.len() as u64));
            Ok(())
        }
    }
}

fn list_literal<'a>(
    literal: &'a LiteralExpr,
    add: &mut impl FnMut(Piece<'a>),
    context: &Context,
) -> Result<()> {
    match literal {
        LiteralExpr::Expr(expr) => return list_expression(expr, add, context),
        LiteralExpr::Truth(value) => {
            add(Piece::Byte(TRUTH));
            add(Piece::Byte(u8::from(*value)));
        }
        LiteralExpr::Text(text) => {
            add(Piece::Byte(TEXT));
            list_name(text, add, context)?;
        }
        LiteralExpr::List(elements) => {
            add(Piece::Byte(LIST));
            add(Piece::Size(elements.len() as u64));
        }
        LiteralExpr::Tuple(elements) => {
            add(Piece::Byte(TUPLE));
            add(Piece::Size(elements.len() as u64));
        }
        LiteralExpr::Record(fields) => {
            add(Piece::Byte(RECORD));
            list_names(
                fields.iter().map(|(name, _)| name),
                fields.len(),
                add,
                context,
            )?;
        }
        LiteralExpr::Map(entries) => {
            add(Piece::Byte(MAP));
            add(Piece::Size(entries.len() as u64));
            for (key, _) in entries {
                check_key(key, context)?;
                add(Piece::Key(key));
            }
        }
    }
    Ok(())
}

fn list_expression<'a>(
    expr: &'a SyntaxExpr,
    add: &mut impl FnMut(Piece<'a>),
    context: &Context,
) -> Result<()> {
    match expr {
        SyntaxExpr::Number(value) => {
            add(Piece::Byte(NUMBER));
            for part in [value.numerator(), value.denominator()] {
                context.check(LimitField::IntegerBits, part.bits())?;
                add(Piece::Natural(part));
            }
        }
        SyntaxExpr::Constant(name) => {
            add(Piece::Byte(CONSTANT));
            match name.as_str() {
                "pi" => add(Piece::Byte(0x00)),
                "i" => add(Piece::Byte(0x01)),
                _ => return Err(broken("a constant of a unit that does not exist")),
            }
        }
        SyntaxExpr::Undefined => add(Piece::Byte(UNDEFINED)),
        SyntaxExpr::Symbol(name) => {
            add(Piece::Byte(SYMBOL));
            list_name(name, add, context)?;
        }
        SyntaxExpr::Negate(_) => add(Piece::Byte(NEGATE)),
        SyntaxExpr::Power { .. } => add(Piece::Byte(POWER)),
        SyntaxExpr::Sum(operands) => list_chain(SUM, operands, add),
        SyntaxExpr::Product(operands) => list_chain(PRODUCT, operands, add),
        SyntaxExpr::Call { name, args } => {
            add(Piece::Byte(CALL));
            list_name(name, add, context)?;
            add(Piece::Size(args.len() as u64));
        }
        SyntaxExpr::Piecewise { .. } => add(Piece::Byte(PIECEWISE)),
        SyntaxExpr::Derivative { variable, .. } => {
            add(Piece::Byte(DERIVATIVE));
            list_name(variable, add, context)?;
        }
        SyntaxExpr::Substitute { bindings, .. } => {
            add(Piece::Byte(SUBSTITUTE));
            let names = bindings.iter().map(|(name, _)| name);
            list_names(names, bindings.len(), add, context)?;
        }
        SyntaxExpr::RealRoot { .. } => add(Piece::Byte(REAL_ROOT)),
        SyntaxExpr::ComplexRoot { .. } => add(Piece::Byte(COMPLEX_ROOT)),
    }
    Ok(())
}

/// Lists a chain: its code, the number of its operands and the operators
/// between them.
fn list_chain<'a>(code: u8, operands: &[ChainOperand], add: &mut impl FnMut(Piece<'a>)) {
    add(Piece::Byte(code));
    add(Piece::Size(operands.len() as u64));
    for operand in operands.iter().skip(1) {
        let inverse = matches!(
            operand.operator,
            SyntaxOperator::Subtract | SyntaxOperator::Divide
        );
        add(Piece::Byte(u8::from(inverse)));
    }
}

fn list_condition<'a>(condition: &LitCondition, add: &mut impl FnMut(Piece<'a>)) {
    match condition {
        LitCondition::Truth(value) => {
            add(Piece::Byte(TRUTH_CONDITION));
            add(Piece::Byte(u8::from(*value)));
        }
        LitCondition::Comparison { relation, .. } => {
            add(Piece::Byte(COMPARISON));
            add(Piece::Byte(relation_code(*relation)));
        }
        LitCondition::Predicate { property, .. } => {
            add(Piece::Byte(PROPERTY));
            add(Piece::Byte(property_code(*property)));
        }
        LitCondition::Defined(_) => add(Piece::Byte(DEFINED)),
        LitCondition::Not(_) => add(Piece::Byte(NOT)),
        LitCondition::And(operands) => {
            add(Piece::Byte(AND));
            add(Piece::Size(operands.len() as u64));
        }
        LitCondition::Or(operands) => {
            add(Piece::Byte(OR));
            add(Piece::Size(operands.len() as u64));
        }
    }
}

fn list_statement<'a>(
    statement: &'a Stmt,
    add: &mut impl FnMut(Piece<'a>),
    context: &Context,
) -> Result<()> {
    match statement {
        Stmt::Expr(_) => add(Piece::Byte(STATEMENT)),
        Stmt::Let { name, .. } => {
            add(Piece::Byte(LET));
            list_name(name, add, context)?;
        }
        Stmt::LocalFn(definition) => {
            add(Piece::Byte(LOCAL_FUNCTION));
            list_head(definition, add, context)?;
        }
        Stmt::For { var, .. } => {
            add(Piece::Byte(FOR));
            list_name(var, add, context)?;
        }
        Stmt::Return(_) => add(Piece::Byte(RETURN)),
        Stmt::If { .. } => add(Piece::Byte(IF)),
    }
    Ok(())
}

/// Lists a name or a string.
fn list_name<'a>(name: &'a str, add: &mut impl FnMut(Piece<'a>), context: &Context) -> Result<()> {
    context.check(LimitField::InputBytes, name.len() as u64)?;
    add(Piece::Text(name));
    Ok(())
}

/// Lists the number `count` of `names` and then each of them.
fn list_names<'a>(
    names: impl Iterator<Item = &'a String>,
    count: usize,
    add: &mut impl FnMut(Piece<'a>),
    context: &Context,
) -> Result<()> {
    add(Piece::Size(count as u64));
    for name in names {
        list_name(name, add, context)?;
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Decoding

/// Where a node stands, which says which codes it may have.
#[derive(Clone, Copy)]
enum Place {
    /// An expression; only one that is not `core` can be a literal.
    Value { core: bool },
    /// A condition, whose operands are `core` or not.
    Condition { core: bool },
    /// The value of a statement or an argument of a call form or a command.
    Program,
    /// What an `if` decides on.
    Branch,
    /// A statement, which may be the last one of its block.
    Statement { last: bool },
    /// A block, which has no code.
    Block,
    /// The body of a function, one level below it: an expression without
    /// literals for an immediate one, and otherwise a block.
    Body { immediate: bool },
}

impl Place {
    /// Whether a node with `code` can stand here.
    const fn admits(self, code: u8) -> bool {
        match self {
            Self::Value { core: true } => code <= COMPLEX_ROOT,
            Self::Value { core: false } => code <= MAP,
            Self::Condition { .. } => code >= TRUTH_CONDITION && code <= OR,
            Self::Program => code <= MAP || code == CALL_FORM || code == COMMAND,
            Self::Branch => code <= OR || code == CALL_FORM || code == COMMAND,
            Self::Statement { last } => {
                (code >= STATEMENT && code <= FOR) || (last && (code == RETURN || code == IF))
            }
            Self::Block | Self::Body { .. } => false,
        }
    }

    /// Whether the expressions below a node here hold no literals.
    const fn is_core(self) -> bool {
        matches!(
            self,
            Self::Value { core: true } | Self::Condition { core: true }
        )
    }
}

/// The nodes of a tree that was read, its root last.
pub(super) struct SyntaxRead {
    pub(super) nodes: Vec<CompiledNode>,
    /// Whether every name and command meets the conditions that are checked
    /// last.
    pub(super) is_accepted: bool,
}

/// A node whose child nodes are being read.
struct OpenNode {
    /// The node with its own data. The indices in it are not those of its child
    /// nodes yet, and a list of any number of them is empty.
    node: CompiledNode,
    /// Whether the expressions below hold no literals.
    core: bool,
    /// The number of its child nodes.
    count: u64,
    /// The child nodes that were read.
    held: Vec<usize>,
    /// The levels around its child nodes.
    around: u64,
}

/// Reads the name, the mode and the parameters of a function and counts their
/// cost. The index of the body is not set.
///
/// # Errors
///
/// As [`read_body`].
pub(super) fn read_head(
    input: &mut Input<'_>,
    context: &mut Context,
) -> Result<FunctionDefinition> {
    let definition = read_definition(input, context)?;
    input.take(definition.own_cost(), context)?;
    Ok(definition)
}

/// Whether the name and the parameters of a function meet the conditions that
/// are checked last.
pub(super) fn is_accepted_head(definition: &FunctionDefinition) -> bool {
    !is_built_in(&definition.name)
        && !definition
            .params
            .iter()
            .any(|param| is_variable_reserved(param))
}

/// Reads the body of a function with `around` levels around its body, the
/// function included, whose mode is that of `body`.
///
/// The code of a node is checked first, then its depth, then its own data, and
/// then its cost is counted with that of everything before it. Charges one unit
/// for each node and the comparisons of names and keys.
///
/// # Errors
///
/// `Fault(InvalidEncoding)` for bytes that are no such tree whatever the limits
/// are; `ResourceLimit` for the first field, depth or storage cost above its
/// limit in the order of the wire; and the request failures of the charges.
pub(super) fn read_body(
    body: FnBody,
    around: u64,
    input: &mut Input<'_>,
    context: &mut Context,
) -> Result<SyntaxRead> {
    let place = body_place(matches!(body, FnBody::Immediate(_)));
    read_tree(place, around, input, context)
}

/// Reads the block of a program with `around` levels around it, after the check
/// of its depth and its cost.
///
/// # Errors
///
/// As [`read_body`].
pub(super) fn read_program(
    around: u64,
    input: &mut Input<'_>,
    context: &mut Context,
) -> Result<SyntaxRead> {
    context.check(LimitField::Depth, around.saturating_add(1))?;
    input.take(program_cost(), context)?;
    read_tree(Place::Block, around, input, context)
}

/// Where the body of a function stands, without the level of the function.
const fn body_place(immediate: bool) -> Place {
    if immediate {
        Place::Value { core: true }
    } else {
        Place::Block
    }
}

/// Reads the tree of the node at `place`, with `around` levels around it.
fn read_tree(
    place: Place,
    around: u64,
    input: &mut Input<'_>,
    context: &mut Context,
) -> Result<SyntaxRead> {
    let mut read = SyntaxRead {
        nodes: Vec::new(),
        is_accepted: true,
    };
    let mut open = vec![open_node(place, around, &mut read, input, context)?];
    while let Some(mut node) = open.pop() {
        if (node.held.len() as u64) < node.count {
            let (place, around) = (node.child_place(), node.around);
            open.push(node);
            open.push(open_node(place, around, &mut read, input, context)?);
            continue;
        }
        node.close(&read.nodes);
        if let Some(outer) = open.last_mut() {
            outer.held.push(read.nodes.len());
        }
        read.nodes.push(node.node);
    }
    Ok(read)
}

/// Reads the node at `place`, without its child nodes, and counts its cost.
fn open_node(
    place: Place,
    mut around: u64,
    read: &mut SyntaxRead,
    input: &mut Input<'_>,
    context: &mut Context,
) -> Result<OpenNode> {
    context.charge(NODE_CHARGE)?;
    let place = match place {
        Place::Body { immediate } => {
            around = around.saturating_add(1);
            context.check(LimitField::Depth, around)?;
            body_place(immediate)
        }
        _ => place,
    };
    let code = match place {
        Place::Block => None,
        _ => match input.reader.byte()? {
            code if place.admits(code) => Some(code),
            _ => return Err(invalid("a node cannot stand in its place")),
        },
    };
    if !matches!(place, Place::Statement { .. }) {
        around = around.saturating_add(1);
        context.check(LimitField::Depth, around)?;
    }
    let (node, count) = read_own_data(code, input, context)?;
    input.take(node.own_cost(), context)?;
    read.is_accepted &= is_accepted(&node, count);
    Ok(OpenNode {
        node,
        core: place.is_core(),
        count,
        held: Vec::new(),
        around,
    })
}

impl OpenNode {
    /// Where the next child node stands.
    fn child_place(&self) -> Place {
        let value = Place::Value { core: self.core };
        let condition = Place::Condition { core: self.core };
        let index = self.held.len() as u64;
        match &self.node {
            CompiledNode::Value(ProgExpr::Lit(LiteralExpr::Expr(SyntaxExpr::Piecewise {
                ..
            }))) if index == 0 => condition,
            CompiledNode::Value(ProgExpr::Lit(_)) => value,
            CompiledNode::Value(ProgExpr::Call { .. } | ProgExpr::CommandCall { .. }) => {
                Place::Program
            }
            CompiledNode::Condition(
                LitCondition::Not(_) | LitCondition::And(_) | LitCondition::Or(_),
            ) => condition,
            CompiledNode::Condition(_) => value,
            CompiledNode::Statement(statement) => match statement {
                Stmt::Expr(_) | Stmt::Let { .. } | Stmt::Return(_) => Place::Program,
                Stmt::LocalFn(definition) => Place::Body {
                    immediate: matches!(definition.body, FnBody::Immediate(_)),
                },
                Stmt::For { .. } if index == 0 => Place::Program,
                Stmt::If { .. } if index == 0 => Place::Branch,
                Stmt::For { .. } | Stmt::If { .. } => Place::Block,
            },
            CompiledNode::Block(_) => Place::Statement {
                last: index + 1 == self.count,
            },
        }
    }

    /// Puts the indices of the child nodes, which are among `nodes`, into the
    /// node.
    fn close(&mut self, nodes: &[CompiledNode]) {
        let held = std::mem::take(&mut self.held);
        match &mut self.node {
            CompiledNode::Value(
                ProgExpr::Lit(
                    LiteralExpr::Expr(SyntaxExpr::Call { args: list, .. })
                    | LiteralExpr::List(list)
                    | LiteralExpr::Tuple(list),
                )
                | ProgExpr::Call { args: list, .. },
            )
            | CompiledNode::Condition(LitCondition::And(list) | LitCondition::Or(list))
            | CompiledNode::Block(ProgramBody { statements: list }) => *list = held,
            node => {
                for (place, index) in node.held_mut().into_iter().zip(held) {
                    *place = index;
                }
            }
        }
        if let CompiledNode::Statement(Stmt::If { cond, .. }) = &mut self.node
            && let ProgCond::Expr(index) = *cond
            && matches!(nodes.get(index), Some(CompiledNode::Condition(_)))
        {
            *cond = ProgCond::Cond(index);
        }
    }
}

/// Reads the own data of the node with `code`, or of a block, and checks what
/// is checked while reading. Returns the node and the number of its child
/// nodes.
fn read_own_data(
    code: Option<u8>,
    input: &mut Input<'_>,
    context: &mut Context,
) -> Result<(CompiledNode, u64)> {
    let Some(code) = code else {
        let count = read_count(input, context)?;
        if count == 0 {
            return Err(invalid("a block without a statement"));
        }
        let statements = Vec::new();
        return Ok((CompiledNode::Block(ProgramBody { statements }), count));
    };
    if code < TRUTH {
        let (expr, count) = read_expression(code, input, context)?;
        let value = ProgExpr::Lit(LiteralExpr::Expr(expr));
        return Ok((CompiledNode::Value(value), count));
    }
    if code <= MAP {
        let (literal, count) = read_literal(code, input, context)?;
        return Ok((CompiledNode::Value(ProgExpr::Lit(literal)), count));
    }
    if code <= OR {
        let (condition, count) = read_condition(code, input, context)?;
        return Ok((CompiledNode::Condition(condition), count));
    }
    let (statement, count) = match code {
        STATEMENT => (Stmt::Expr(0), 1),
        LET => {
            let name = read_name(input, context)?;
            (Stmt::Let { name, value: 0 }, 1)
        }
        LOCAL_FUNCTION => (Stmt::LocalFn(read_definition(input, context)?), 1),
        FOR => {
            let var = read_name(input, context)?;
            let (source, body) = (0, 0);
            (Stmt::For { var, source, body }, 2)
        }
        RETURN => (Stmt::Return(0), 1),
        IF => {
            let statement = Stmt::If {
                cond: ProgCond::Expr(0),
                then_body: 0,
                else_body: 0,
            };
            (statement, 3)
        }
        CALL_FORM => {
            let name = read_name(input, context)?;
            let count = read_count(input, context)?;
            let args = Vec::new();
            return Ok((CompiledNode::Value(ProgExpr::Call { name, args }), count));
        }
        COMMAND => {
            let (value, count) = read_command(input, context)?;
            return Ok((CompiledNode::Value(value), count));
        }
        _ => return Err(invalid("unassigned code of a node")),
    };
    Ok((CompiledNode::Statement(statement), count))
}

fn read_expression(
    code: u8,
    input: &mut Input<'_>,
    context: &mut Context,
) -> Result<(SyntaxExpr, u64)> {
    let expr = match code {
        NUMBER => {
            let numerator = input.reader.natural(context)?;
            let denominator = input.reader.natural(context)?;
            return Ok((read_number(numerator, denominator, context)?, 0));
        }
        CONSTANT => match input.reader.byte()? {
            0x00 => (SyntaxExpr::Constant(String::from("pi")), 0),
            0x01 => (SyntaxExpr::Constant(String::from("i")), 0),
            _ => return Err(invalid("unassigned code of a named constant")),
        },
        UNDEFINED => (SyntaxExpr::Undefined, 0),
        SYMBOL => (SyntaxExpr::Symbol(read_name(input, context)?), 0),
        NEGATE => (SyntaxExpr::Negate(0), 1),
        POWER => {
            let (base, exponent) = (0, 0);
            (SyntaxExpr::Power { base, exponent }, 2)
        }
        SUM => {
            let operands = read_chain(SUM_OPERATORS, input, context)?;
            let count = operands.len() as u64;
            (SyntaxExpr::Sum(operands), count)
        }
        PRODUCT => {
            let operands = read_chain(PRODUCT_OPERATORS, input, context)?;
            let count = operands.len() as u64;
            (SyntaxExpr::Product(operands), count)
        }
        CALL => {
            let name = read_name(input, context)?;
            let count = read_count(input, context)?;
            let args = Vec::new();
            (SyntaxExpr::Call { name, args }, count)
        }
        PIECEWISE => {
            let expr = SyntaxExpr::Piecewise {
                condition: 0,
                then_branch: 0,
                else_branch: 0,
            };
            (expr, 3)
        }
        DERIVATIVE => {
            let expr = SyntaxExpr::Derivative {
                expr: 0,
                variable: read_name(input, context)?,
                order: 0,
            };
            (expr, 2)
        }
        SUBSTITUTE => {
            let names = read_distinct_names(None, input, context)?;
            if names.is_empty() {
                return Err(invalid("a substitution without a binding"));
            }
            let count = names.len() as u64 + 1;
            let bindings = names.into_iter().map(|name| (name, 0)).collect();
            (
                SyntaxExpr::Substitute {
                    target: 0,
                    bindings,
                },
                count,
            )
        }
        REAL_ROOT => {
            let (polynomial, index) = (0, 0);
            (SyntaxExpr::RealRoot { polynomial, index }, 2)
        }
        COMPLEX_ROOT => {
            let (polynomial, index) = (0, 0);
            (SyntaxExpr::ComplexRoot { polynomial, index }, 2)
        }
        _ => return Err(invalid("unassigned code of a node")),
    };
    Ok(expr)
}

/// The number `numerator` over `denominator`, which has to be a decimal in
/// lowest terms.
fn read_number(
    numerator: Integer,
    denominator: Integer,
    context: &mut Context,
) -> Result<SyntaxExpr> {
    let value = reduced(numerator, denominator, context)?;
    if is_decimal(&value, context)? {
        Ok(SyntaxExpr::Number(value))
    } else {
        Err(invalid("a number of a program is not a decimal"))
    }
}

/// Reads the number of the operands of a chain and the operators between them.
fn read_chain(
    operators: [SyntaxOperator; 2],
    input: &mut Input<'_>,
    context: &Context,
) -> Result<Vec<ChainOperand>> {
    let count = read_count(input, context)?;
    let mut operands = Vec::new();
    let mut operator = SyntaxOperator::Leading;
    for place in 0..count {
        if place > 0 {
            let inverse = match input.reader.byte()? {
                0x00 => 0,
                0x01 => 1,
                _ => return Err(invalid("unassigned code of an operator")),
            };
            operator = operators[inverse];
        }
        operands.push(ChainOperand { operator, node: 0 });
    }
    if operands.len() < 2 {
        return Err(invalid("a chain of fewer than two operands"));
    }
    Ok(operands)
}

fn read_literal(
    code: u8,
    input: &mut Input<'_>,
    context: &mut Context,
) -> Result<(LiteralExpr, u64)> {
    match code {
        TRUTH => {
            let value = flag_from_code(input.reader.byte()?)?;
            Ok((LiteralExpr::Truth(value), 0))
        }
        TEXT => {
            let text = String::from(input.reader.text(context)?);
            Ok((LiteralExpr::Text(text), 0))
        }
        LIST => Ok((LiteralExpr::List(Vec::new()), read_count(input, context)?)),
        TUPLE => Ok((LiteralExpr::Tuple(Vec::new()), read_count(input, context)?)),
        RECORD => {
            let names = read_distinct_names(None, input, context)?;
            let count = names.len() as u64;
            let fields = names.into_iter().map(|name| (name, 0)).collect();
            Ok((LiteralExpr::Record(fields), count))
        }
        MAP => {
            let count = read_count(input, context)?;
            let mut keys = BTreeSet::new();
            let mut entries = Vec::new();
            for _ in 0..count {
                let key: MapKey = read_key(&mut input.reader, context)?;
                context.charge(key.logical_bytes().saturating_add(1))?;
                if !keys.insert(key.clone()) {
                    return Err(repeated());
                }
                entries.push((key, 0));
            }
            Ok((LiteralExpr::Map(entries), count))
        }
        _ => Err(invalid("unassigned code of a node")),
    }
}

fn read_condition(
    code: u8,
    input: &mut Input<'_>,
    context: &Context,
) -> Result<(LitCondition, u64)> {
    match code {
        TRUTH_CONDITION => {
            let value = flag_from_code(input.reader.byte()?)?;
            Ok((LitCondition::Truth(value), 0))
        }
        COMPARISON => {
            let condition = LitCondition::Comparison {
                relation: relation_from_code(input.reader.byte()?)?,
                left: 0,
                right: 0,
            };
            Ok((condition, 2))
        }
        PROPERTY => {
            let property = property_from_code(input.reader.byte()?)?;
            let operand = 0;
            Ok((LitCondition::Predicate { property, operand }, 1))
        }
        DEFINED => Ok((LitCondition::Defined(0), 1)),
        NOT => Ok((LitCondition::Not(0), 1)),
        AND | OR => {
            let count = read_count(input, context)?;
            if count < 2 {
                return Err(invalid("a connective of fewer than two conditions"));
            }
            let condition = if code == AND {
                LitCondition::And(Vec::new())
            } else {
                LitCondition::Or(Vec::new())
            };
            Ok((condition, count))
        }
        _ => Err(invalid("unassigned code of a node")),
    }
}

/// Reads the name of a command and its operands but for the values.
fn read_command(input: &mut Input<'_>, context: &Context) -> Result<(ProgExpr, u64)> {
    let command = input.reader.text(context)?;
    if !is_command_name(command) {
        return Err(invalid("a name is not that of a command"));
    }
    let count = read_count(input, context)?;
    let mut operands = Vec::new();
    let mut values = 0;
    for _ in 0..count {
        if flag_from_code(input.reader.byte()?)? {
            operands.push(CommandOperand::Word(read_name(input, context)?));
        } else {
            operands.push(CommandOperand::Value(0));
            values += 1;
        }
    }
    let command = String::from(command);
    Ok((ProgExpr::CommandCall { command, operands }, values))
}

/// Whether `name` is an identifier and then any number of parts of a hyphen and
/// at least one letter, digit or underscore.
fn is_command_name(name: &str) -> bool {
    let mut parts = name.split('-');
    let first = parts.next().unwrap_or_default();
    is_identifier(first.as_bytes())
        && parts.all(|part| !part.is_empty() && part.bytes().all(continues_name))
}

/// Reads the name, the mode and the parameters of a function.
fn read_definition(input: &mut Input<'_>, context: &mut Context) -> Result<FunctionDefinition> {
    let name = read_name(input, context)?;
    let body = if flag_from_code(input.reader.byte()?)? {
        FnBody::Delayed(0)
    } else {
        FnBody::Immediate(0)
    };
    let params = read_distinct_names(Some(&name), input, context)?;
    Ok(FunctionDefinition { name, params, body })
}

fn read_name(input: &mut Input<'_>, context: &Context) -> Result<String> {
    Ok(String::from(input.reader.identifier(context)?))
}

/// Reads a number of parts, each of which costs at least one node.
fn read_count(input: &mut Input<'_>, context: &Context) -> Result<u64> {
    let used = input.cost.nodes;
    Ok(input.reader.count(used, context)? as u64)
}

/// Reads a number of names and the names, which differ from each other and from
/// `other`.
fn read_distinct_names(
    other: Option<&String>,
    input: &mut Input<'_>,
    context: &mut Context,
) -> Result<Vec<String>> {
    let count = read_count(input, context)?;
    let mut known: BTreeSet<&str> = other.into_iter().map(String::as_str).collect();
    let mut names = Vec::new();
    for _ in 0..count {
        let name = input.reader.identifier(context)?;
        context.charge((name.len() as u64).saturating_add(1))?;
        if !known.insert(name) {
            return Err(repeated());
        }
        names.push(String::from(name));
    }
    Ok(names)
}

/// The fault of a name or a key that stands twice.
fn repeated() -> crate::Error {
    invalid("a name or a key of a program repeats")
}

/// Whether the names and the command of `node`, which has `count` child nodes,
/// meet the conditions that are checked last.
fn is_accepted(node: &CompiledNode, count: u64) -> bool {
    match node {
        CompiledNode::Value(ProgExpr::Lit(LiteralExpr::Expr(expr))) => match expr {
            SyntaxExpr::Symbol(name) | SyntaxExpr::Derivative { variable: name, .. } => {
                !is_variable_reserved(name)
            }
            SyntaxExpr::Substitute { bindings, .. } => {
                !bindings.iter().any(|(name, _)| is_variable_reserved(name))
            }
            SyntaxExpr::Call { name, .. } => match registry::lookup(name.as_bytes()) {
                Some(id) => registry::record(id).arity as u64 == count,
                None => !is_built_in(name),
            },
            _ => true,
        },
        CompiledNode::Value(ProgExpr::Call { name, .. }) => !is_built_in(name),
        CompiledNode::Value(ProgExpr::CommandCall { command, operands }) => {
            is_accepted_command(command, operands)
        }
        CompiledNode::Statement(Stmt::Let { name, .. } | Stmt::For { var: name, .. }) => {
            !is_variable_reserved(name)
        }
        CompiledNode::Statement(Stmt::LocalFn(definition)) => is_accepted_head(definition),
        _ => true,
    }
}

/// Whether a program may run `command` with `operands`.
fn is_accepted_command(command: &str, operands: &[CommandOperand]) -> bool {
    let Some(known) = program_command(command) else {
        return false;
    };
    known.takes(operands.len())
        && operands.iter().enumerate().all(|(index, operand)| {
            match (known.operand(index), operand) {
                (ProgramOperandKind::Value, CommandOperand::Value(_))
                | (ProgramOperandKind::AnyWord, CommandOperand::Word(_)) => true,
                (ProgramOperandKind::Word(words), CommandOperand::Word(word)) => {
                    words.contains(&word.as_str())
                }
                _ => false,
            }
        })
}

/// Whether no variable and no parameter can have the name `name`.
fn is_variable_reserved(name: &str) -> bool {
    is_reserved(name.as_bytes())
}
