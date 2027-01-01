//! What a node of a compiled unit holds, costs and adds to the depth, as the
//! table of the syntax in `docs/components/encoding/contract.md` states it.

use crate::context::Storage;
use crate::value::Key;
use crate::{Context, Result};

use super::{
    CommandOperand, CompiledNode, FnBody, FunctionDefinition, LitCondition, LiteralExpr, ProgCond,
    ProgExpr, ProgramBody, Stmt, SyntaxExpr,
};

/// The work of measuring one node.
const MEASURE_CHARGE: u64 = 1;

/// The bytes of a function and of a program beside their names and nodes.
const UNIT_BYTES: u64 = 8;

/// The places of the indices in `$node`, in the order of the source, which is
/// also that of the encoding: `iter` gives references to them, and
/// `iter_mut, mut` references that can change them.
macro_rules! held_places {
    ($node:expr, $iter:ident $(, $change:tt)?) => {
        match $node {
            CompiledNode::Value(ProgExpr::Lit(literal)) => match literal {
                LiteralExpr::Expr(expr) => match expr {
                    SyntaxExpr::Number(_)
                    | SyntaxExpr::Constant(_)
                    | SyntaxExpr::Undefined
                    | SyntaxExpr::Symbol(_) => Vec::new(),
                    SyntaxExpr::Negate(operand) => vec![operand],
                    SyntaxExpr::Power { base, exponent } => vec![base, exponent],
                    SyntaxExpr::Sum(operands) | SyntaxExpr::Product(operands) => {
                        let places = operands.$iter();
                        places.map(|operand| & $($change)? operand.node).collect()
                    }
                    SyntaxExpr::Call { args, .. } => args.$iter().collect(),
                    SyntaxExpr::Piecewise {
                        condition,
                        then_branch,
                        else_branch,
                    } => vec![condition, then_branch, else_branch],
                    SyntaxExpr::Derivative { expr, order, .. } => vec![expr, order],
                    SyntaxExpr::Substitute { target, bindings } => {
                        let values = bindings.$iter().map(|(_, value)| value);
                        std::iter::once(target).chain(values).collect()
                    }
                    SyntaxExpr::RealRoot { polynomial, index }
                    | SyntaxExpr::ComplexRoot { polynomial, index } => vec![polynomial, index],
                },
                LiteralExpr::Truth(_) | LiteralExpr::Text(_) => Vec::new(),
                LiteralExpr::List(elements) | LiteralExpr::Tuple(elements) => {
                    elements.$iter().collect()
                }
                LiteralExpr::Record(fields) => {
                    fields.$iter().map(|(_, value)| value).collect()
                }
                LiteralExpr::Map(entries) => entries.$iter().map(|(_, value)| value).collect(),
            },
            CompiledNode::Value(ProgExpr::Call { args, .. }) => args.$iter().collect(),
            CompiledNode::Value(ProgExpr::CommandCall { operands, .. }) => {
                let values = operands.$iter().filter_map(|operand| match operand {
                    CommandOperand::Value(value) => Some(value),
                    CommandOperand::Word(_) => None,
                });
                values.collect()
            }
            CompiledNode::Condition(condition) => match condition {
                LitCondition::Truth(_) => Vec::new(),
                LitCondition::Not(operand)
                | LitCondition::Defined(operand)
                | LitCondition::Predicate { operand, .. } => vec![operand],
                LitCondition::And(operands) | LitCondition::Or(operands) => {
                    operands.$iter().collect()
                }
                LitCondition::Comparison { left, right, .. } => vec![left, right],
            },
            CompiledNode::Statement(statement) => match statement {
                Stmt::Expr(value) | Stmt::Return(value) | Stmt::Let { value, .. } => vec![value],
                Stmt::LocalFn(FunctionDefinition { body, .. }) => match body {
                    FnBody::Immediate(root) | FnBody::Delayed(root) => vec![root],
                },
                Stmt::For { source, body, .. } => vec![source, body],
                Stmt::If {
                    cond: ProgCond::Cond(cond) | ProgCond::Expr(cond),
                    then_body,
                    else_body,
                } => vec![cond, then_body, else_body],
            },
            CompiledNode::Block(ProgramBody { statements }) => statements.$iter().collect(),
        }
    };
}

impl CompiledNode {
    /// The nodes that this one holds, in the order of the source.
    pub(crate) fn held(&self) -> Vec<&usize> {
        held_places!(self, iter)
    }

    /// The places of the nodes that this one holds, in the order of the source.
    pub(crate) fn held_mut(&mut self) -> Vec<&mut usize> {
        held_places!(self, iter_mut, mut)
    }

    /// The cost of the node without the nodes that it holds.
    pub(crate) fn own_cost(&self) -> Storage {
        match self {
            Self::Value(value) => value_cost(value),
            Self::Condition(LitCondition::Predicate { .. } | LitCondition::Comparison { .. }) => {
                Storage::new(1, 1)
            }
            Self::Statement(Stmt::Let { name, .. } | Stmt::For { var: name, .. }) => {
                Storage::new(1, name.len() as u64)
            }
            Self::Statement(Stmt::LocalFn(definition)) => definition.own_cost(),
            Self::Condition(_) | Self::Statement(_) | Self::Block(_) => Storage::new(1, 0),
        }
    }

    /// The levels that the node adds to the deepest node that it holds: one,
    /// but none for a statement other than a local function.
    pub(crate) const fn own_levels(&self) -> u64 {
        match self {
            Self::Value(_)
            | Self::Condition(_)
            | Self::Block(_)
            | Self::Statement(Stmt::LocalFn(_)) => 1,
            Self::Statement(_) => 0,
        }
    }
}

impl FunctionDefinition {
    /// The cost of the definition without its body.
    pub(crate) fn own_cost(&self) -> Storage {
        let names = self.params.iter().map(|param| param.len() as u64);
        let names = names.fold(self.name.len() as u64, u64::saturating_add);
        Storage::new(
            (self.params.len() as u64).saturating_add(1),
            names.saturating_add(UNIT_BYTES),
        )
    }
}

/// The cost of a program without its block.
pub(crate) const fn program_cost() -> Storage {
    Storage::new(1, UNIT_BYTES)
}

/// The cost of a value without the nodes that it holds.
fn value_cost(value: &ProgExpr) -> Storage {
    let (nodes, bytes) = match value {
        ProgExpr::Lit(literal) => (1, literal_bytes(literal)),
        ProgExpr::Call { name, .. } => (1, name.len() as u64),
        ProgExpr::CommandCall { command, operands } => {
            let words = operands.iter().filter_map(|operand| match operand {
                CommandOperand::Value(_) => None,
                CommandOperand::Word(word) => Some(word.len() as u64),
            });
            words.fold((1, command.len() as u64), |(nodes, bytes), word| {
                (nodes + 1, bytes.saturating_add(word))
            })
        }
    };
    Storage::new(nodes, bytes)
}

/// The bytes of a literal without the nodes that it holds.
fn literal_bytes(literal: &LiteralExpr) -> u64 {
    match literal {
        LiteralExpr::Expr(expr) => match expr {
            SyntaxExpr::Number(value) => {
                let bits = value.numerator().bits();
                bits.saturating_add(value.denominator().bits())
                    .saturating_add(3)
            }
            SyntaxExpr::Undefined => 9,
            SyntaxExpr::Constant(name)
            | SyntaxExpr::Symbol(name)
            | SyntaxExpr::Call { name, .. }
            | SyntaxExpr::Derivative { variable: name, .. } => name.len() as u64,
            SyntaxExpr::Sum(operands) | SyntaxExpr::Product(operands) => operands.len() as u64,
            SyntaxExpr::Substitute { bindings, .. } => {
                let names = bindings.iter().map(|(name, _)| name.len() as u64);
                names.fold(0, u64::saturating_add)
            }
            SyntaxExpr::Negate(_)
            | SyntaxExpr::Power { .. }
            | SyntaxExpr::Piecewise { .. }
            | SyntaxExpr::RealRoot { .. }
            | SyntaxExpr::ComplexRoot { .. } => 0,
        },
        LiteralExpr::Truth(_) => 1,
        LiteralExpr::Text(text) => UNIT_BYTES.saturating_add(text.len() as u64),
        LiteralExpr::List(_) | LiteralExpr::Tuple(_) => UNIT_BYTES,
        LiteralExpr::Record(fields) => {
            let names = fields.iter().map(|(name, _)| name.len() as u64);
            names.fold(UNIT_BYTES, u64::saturating_add)
        }
        LiteralExpr::Map(entries) => {
            let keys = entries.iter().map(|(key, _)| key.logical_bytes());
            keys.fold(UNIT_BYTES, u64::saturating_add)
        }
    }
}

/// The cost of all `nodes`, which are in postorder, and the depth of the last
/// one; charges one unit for each.
///
/// # Errors
///
/// The request failures of the charge.
pub(super) fn measure(nodes: &[CompiledNode], context: &mut Context) -> Result<(Storage, u64)> {
    let mut cost = Storage::ZERO;
    let mut depths: Vec<u64> = Vec::with_capacity(nodes.len());
    for node in nodes {
        context.charge(MEASURE_CHARGE)?;
        cost = cost.saturating_add(node.own_cost());
        let inside = node.held().into_iter().filter_map(|held| depths.get(*held));
        let deepest = inside.copied().max().unwrap_or(0);
        depths.push(deepest.saturating_add(node.own_levels()));
    }
    Ok((cost, depths.last().copied().unwrap_or(0)))
}
