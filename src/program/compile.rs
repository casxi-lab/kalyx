//! The compiler: turns the syntax tree of an expression, a user function, a
//! program or a call form into its compiled unit.
//!
//! A syntax tree of a program is two vectors of nodes. The compiler walks both
//! from the root with one explicit stack and writes one vector in postorder,
//! in which a node comes after the nodes that it holds, in the order of the
//! source. It leaves out the two nodes that the parser adds to the operand of a
//! chain, its negation after a `-` and its reciprocal after a `/`, since the
//! operator in the chain says the same.
//!
//! When a node is complete, its depth is checked against `max_depth` and the
//! count of nodes so far against `max_nodes`, and then one unit is charged, all
//! with the range of its syntax node. A parameter and the word of a command are
//! counted as nodes of their own right before the function or the command that
//! has them, each with its own range, and a program is one more node than its
//! block, with the range of that block.
//!
//! The depth of a node is the number of expressions, conditions, call forms,
//! commands, blocks and functions around it, itself included. A program, a
//! statement, a parameter and a word add nothing to it.

use crate::assumptions::Property;
use crate::context::Storage;
use crate::syntax::SyntaxTree;
use crate::syntax::tree::program::{
    SyntaxCommandOperand, SyntaxFunctionBody, SyntaxProgramCondition, SyntaxProgramNode,
    SyntaxProgramShape, SyntaxProgramTree, SyntaxProgramValue,
};
use crate::syntax::tree::{
    SyntaxLiteral, SyntaxNode, SyntaxOperand, SyntaxOperator, SyntaxRange, SyntaxShape, text_at,
};
use crate::value::MapKey;
use crate::{Context, Error, FaultKind, LimitField, LimitScope, Result};

use super::{
    ChainOperand, CommandOperand, CompiledCall, CompiledExpr, CompiledFunction, CompiledNode,
    CompiledProgram, FnBody, FunctionDefinition, LitCondition, LiteralExpr, ProgCond, ProgExpr,
    ProgramBody, Stmt, SyntaxExpr,
};

/// The work units charged for each compiled node, after its checks.
const NODE_CHARGE: u64 = 1;

impl CompiledExpr {
    /// The compiled form of `tree`, the syntax tree of the expression `source`.
    ///
    /// # Errors
    ///
    /// `ResourceLimit` with `LimitField::Depth` or `LimitField::Nodes`, the
    /// failures of the charges, and `Fault(Internal)` for a tree that the
    /// parser does not make.
    pub(crate) fn from_tree(source: &str, tree: SyntaxTree, context: &mut Context) -> Result<Self> {
        let mut compiler = Compiler::new(source, Vec::new(), tree);
        let root = compiler.expressions.len().saturating_sub(1);
        compiler.compile(CompilePart::Expression(root), context)?;
        Ok(Self {
            nodes: compiler.nodes,
        })
    }
}

impl CompiledFunction {
    /// The compiled form of `tree`, the syntax tree of the definition `source`.
    ///
    /// # Errors
    ///
    /// As [`CompiledExpr::from_tree`].
    pub(crate) fn from_tree(
        source: &str,
        tree: SyntaxProgramTree,
        context: &mut Context,
    ) -> Result<Self> {
        let mut nodes = compile_program(source, tree, context)?.nodes;
        match nodes.pop() {
            Some(CompiledNode::Statement(Stmt::LocalFn(definition))) => {
                Ok(Self { definition, nodes })
            }
            _ => Err(internal(SyntaxRange::new(0, source.len()))),
        }
    }
}

impl CompiledProgram {
    /// The compiled form of `tree`, the syntax tree of the program `source`.
    ///
    /// # Errors
    ///
    /// As [`CompiledExpr::from_tree`].
    pub(crate) fn from_tree(
        source: &str,
        tree: SyntaxProgramTree,
        context: &mut Context,
    ) -> Result<Self> {
        let range = tree.nodes.last().map(|block| block.range);
        let mut compiler = compile_program(source, tree, context)?;
        match (compiler.nodes.last(), range) {
            (Some(CompiledNode::Block(_)), Some(range)) => compiler.complete(0, range, context)?,
            _ => return Err(internal(compiler.whole())),
        }
        Ok(Self {
            nodes: compiler.nodes,
        })
    }
}

impl CompiledCall {
    /// The compiled form of `tree`, the syntax tree of the call form `source`.
    ///
    /// # Errors
    ///
    /// As [`CompiledExpr::from_tree`].
    pub(crate) fn from_tree(
        source: &str,
        tree: SyntaxProgramTree,
        context: &mut Context,
    ) -> Result<Self> {
        let mut nodes = compile_program(source, tree, context)?.nodes;
        match nodes.pop() {
            Some(CompiledNode::Value(ProgExpr::Call { name, args })) => {
                Ok(Self { name, args, nodes })
            }
            _ => Err(internal(SyntaxRange::new(0, source.len()))),
        }
    }
}

/// The compiler of `source` after it has compiled the whole of `tree`, whose
/// root is its last node.
fn compile_program<'s>(
    source: &'s str,
    tree: SyntaxProgramTree,
    context: &mut Context,
) -> Result<Compiler<'s>> {
    let mut compiler = Compiler::new(source, tree.nodes, tree.expressions);
    let root = compiler.program.len().saturating_sub(1);
    compiler.compile(CompilePart::Program(root), context)?;
    Ok(compiler)
}

/// A node of a syntax tree, by its index among the expressions, literals and
/// conditions or among the other nodes of a program.
#[derive(Clone, Copy, Debug)]
enum CompilePart {
    Expression(usize),
    Program(usize),
}

/// One step on the explicit stack of the compiler.
#[derive(Clone, Copy, Debug)]
enum CompileStep {
    /// Take up the node `part`, which `outer` levels are around.
    Enter { part: CompilePart, outer: u64 },
    /// Complete the node `part` at `depth`, after the `held` nodes in it.
    Finish {
        part: CompilePart,
        depth: u64,
        held: usize,
    },
}

/// The state of the compiler: the nodes of the syntax tree that are not
/// compiled yet, the compiled nodes, the indices of those that no compiled node
/// holds yet, and the count of nodes, parameters and words included.
struct Compiler<'s> {
    source: &'s str,
    program: Vec<Option<SyntaxProgramNode>>,
    expressions: Vec<Option<SyntaxNode>>,
    nodes: Vec<CompiledNode>,
    pending: Vec<usize>,
    count: u64,
}

impl<'s> Compiler<'s> {
    fn new(source: &'s str, program: Vec<SyntaxProgramNode>, expressions: SyntaxTree) -> Self {
        Self {
            source,
            program: program.into_iter().map(Some).collect(),
            expressions: expressions.nodes.into_iter().map(Some).collect(),
            nodes: Vec::new(),
            pending: Vec::new(),
            count: 0,
        }
    }

    /// The range of the whole source, for an error that has no node.
    const fn whole(&self) -> SyntaxRange {
        SyntaxRange::new(0, self.source.len())
    }

    /// Compiles the node `root` with every node in it, `root` last.
    fn compile(&mut self, root: CompilePart, context: &mut Context) -> Result<()> {
        let mut steps = vec![CompileStep::Enter {
            part: root,
            outer: 0,
        }];
        while let Some(step) = steps.pop() {
            match step {
                CompileStep::Enter { part, outer } => self.enter(part, outer, &mut steps)?,
                CompileStep::Finish { part, depth, held } => {
                    self.finish(part, depth, held, context)?;
                }
            }
        }
        Ok(())
    }

    /// Schedules the nodes in `part`, the first one on top of the stack, and
    /// then its completion.
    fn enter(&self, part: CompilePart, outer: u64, steps: &mut Vec<CompileStep>) -> Result<()> {
        let (levels, held) = match part {
            CompilePart::Expression(index) => (1, self.expression_parts(index)?),
            CompilePart::Program(index) => self.program_parts(index)?,
        };
        let depth = outer.saturating_add(levels);
        steps.push(CompileStep::Finish {
            part,
            depth,
            held: held.len(),
        });
        for part in held.into_iter().rev() {
            steps.push(CompileStep::Enter { part, outer: depth });
        }
        Ok(())
    }

    /// The nodes that the expression, literal or condition `index` holds, in
    /// the order of the source.
    fn expression_parts(&self, index: usize) -> Result<Vec<CompilePart>> {
        let node = self.expression(index)?;
        let held = match &node.shape {
            SyntaxShape::Number(_)
            | SyntaxShape::Constant
            | SyntaxShape::Undefined
            | SyntaxShape::Symbol
            | SyntaxShape::Truth(_)
            | SyntaxShape::Literal(SyntaxLiteral::Truth(_) | SyntaxLiteral::Text(_)) => Vec::new(),
            SyntaxShape::Negate(operand)
            | SyntaxShape::Predicate { operand, .. }
            | SyntaxShape::Defined(operand)
            | SyntaxShape::Not(operand) => vec![*operand],
            // The parser makes one only for an operand after a `/`, and the
            // chain passes over it.
            SyntaxShape::Reciprocal(_) => return Err(internal(node.range)),
            SyntaxShape::Power { base, exponent, .. } => vec![*base, *exponent],
            SyntaxShape::Sum(operands) | SyntaxShape::Product(operands) => {
                let operands = operands.iter().map(|operand| self.chain_part(operand));
                operands.collect::<Result<_>>()?
            }
            SyntaxShape::Call { arguments, .. }
            | SyntaxShape::UserCall { arguments, .. }
            | SyntaxShape::And(arguments)
            | SyntaxShape::Or(arguments)
            | SyntaxShape::Literal(
                SyntaxLiteral::List(arguments) | SyntaxLiteral::Tuple(arguments),
            ) => arguments.clone(),
            SyntaxShape::Literal(SyntaxLiteral::Record(entries) | SyntaxLiteral::Map(entries)) => {
                entries.iter().map(|entry| entry.value).collect()
            }
            SyntaxShape::Piecewise {
                condition,
                then_branch,
                else_branch,
            } => vec![*condition, *then_branch, *else_branch],
            SyntaxShape::Derivative { expr, order, .. } => vec![*expr, *order],
            SyntaxShape::Substitute { target, bindings } => {
                let values = bindings.iter().map(|binding| binding.value);
                std::iter::once(*target).chain(values).collect()
            }
            SyntaxShape::RealRoot { polynomial, index }
            | SyntaxShape::ComplexRoot { polynomial, index } => vec![*polynomial, *index],
            SyntaxShape::Comparison { left, right, .. } => vec![*left, *right],
        };
        Ok(held.into_iter().map(CompilePart::Expression).collect())
    }

    /// The node of `operand` itself: under its negation after a `-`, and under
    /// its reciprocal after a `/`.
    fn chain_part(&self, operand: &SyntaxOperand) -> Result<usize> {
        match (operand.operator, &self.expression(operand.node)?.shape) {
            (SyntaxOperator::Subtract, SyntaxShape::Negate(node))
            | (SyntaxOperator::Divide, SyntaxShape::Reciprocal(node)) => Ok(*node),
            (SyntaxOperator::Leading | SyntaxOperator::Add | SyntaxOperator::Multiply, _) => {
                Ok(operand.node)
            }
            _ => Err(internal(operand.range)),
        }
    }

    /// The expression, literal or condition `index`, not compiled yet.
    fn expression(&self, index: usize) -> Result<&SyntaxNode> {
        match self.expressions.get(index) {
            Some(Some(node)) => Ok(node),
            _ => Err(internal(self.whole())),
        }
    }

    /// The levels that the node `index` of the program adds, and the nodes that
    /// it holds, in the order of the source.
    fn program_parts(&self, index: usize) -> Result<(u64, Vec<CompilePart>)> {
        let Some(Some(node)) = self.program.get(index) else {
            return Err(internal(self.whole()));
        };
        let parts = match &node.shape {
            SyntaxProgramShape::Expression(value)
            | SyntaxProgramShape::Let { value, .. }
            | SyntaxProgramShape::Return(value) => (0, vec![value_part(value)]),
            SyntaxProgramShape::Function { body, .. } => match body {
                SyntaxFunctionBody::Immediate(root) => (1, vec![CompilePart::Expression(*root)]),
                SyntaxFunctionBody::Delayed(block) => (1, vec![CompilePart::Program(*block)]),
            },
            SyntaxProgramShape::For { source, body, .. } => {
                (0, vec![value_part(source), CompilePart::Program(*body)])
            }
            SyntaxProgramShape::If {
                condition,
                then_block,
                else_block,
            } => {
                let condition = match condition {
                    SyntaxProgramCondition::Condition(root) => CompilePart::Expression(*root),
                    SyntaxProgramCondition::Value(value) => value_part(value),
                };
                let blocks = [*then_block, *else_block].map(CompilePart::Program);
                (0, vec![condition, blocks[0], blocks[1]])
            }
            SyntaxProgramShape::Block(statements) => {
                let statements = statements.iter().copied().map(CompilePart::Program);
                (1, statements.collect())
            }
            SyntaxProgramShape::CallForm { arguments, .. } => {
                (1, arguments.iter().map(value_part).collect())
            }
            SyntaxProgramShape::Command { operands, .. } => {
                let values = operands.iter().filter_map(|operand| match operand {
                    SyntaxCommandOperand::Value(value) => Some(value_part(value)),
                    SyntaxCommandOperand::Word(_) => None,
                });
                (1, values.collect())
            }
        };
        Ok(parts)
    }

    /// Completes `part` at `depth` after the last `held` nodes that no node
    /// holds yet, which are those in it.
    fn finish(
        &mut self,
        part: CompilePart,
        depth: u64,
        held: usize,
        context: &mut Context,
    ) -> Result<()> {
        let held = self
            .pending
            .split_off(self.pending.len().saturating_sub(held));
        let node = match part {
            CompilePart::Expression(index) => {
                let Some(node) = self.expressions.get_mut(index).and_then(Option::take) else {
                    return Err(internal(self.whole()));
                };
                self.complete(depth, node.range, context)?;
                expression_node(self.source, node, held)?
            }
            CompilePart::Program(index) => {
                let Some(node) = self.program.get_mut(index).and_then(Option::take) else {
                    return Err(internal(self.whole()));
                };
                for range in names_within(&node.shape) {
                    self.complete(depth, range, context)?;
                }
                self.complete(depth, node.range, context)?;
                program_node(self.source, node, held)?
            }
        };
        self.pending.push(self.nodes.len());
        self.nodes.push(node);
        Ok(())
    }

    /// Checks and charges one more node, at `depth` and with the range
    /// `range`: its depth, then the count of nodes with this one as the cost of
    /// that many nodes and no bytes, then one unit.
    fn complete(&mut self, depth: u64, range: SyntaxRange, context: &mut Context) -> Result<()> {
        context.check_at(LimitField::Depth, depth, range.span())?;
        let count = self.count.saturating_add(1);
        context.check_storage_at(Storage::new(count, 0), LimitScope::Value, range.span())?;
        context.charge_at(NODE_CHARGE, range.span())?;
        self.count = count;
        Ok(())
    }
}

/// The node of `value`.
const fn value_part(value: &SyntaxProgramValue) -> CompilePart {
    match value {
        SyntaxProgramValue::Expression(root) => CompilePart::Expression(*root),
        SyntaxProgramValue::Form(node) => CompilePart::Program(*node),
    }
}

/// The parameters or the words of `shape`, which are nodes of the count but not
/// of the vector.
fn names_within(shape: &SyntaxProgramShape) -> Vec<SyntaxRange> {
    match shape {
        SyntaxProgramShape::Function { parameters, .. } => parameters.clone(),
        SyntaxProgramShape::Command { operands, .. } => operands
            .iter()
            .filter_map(|operand| match operand {
                SyntaxCommandOperand::Word(range) => Some(*range),
                SyntaxCommandOperand::Value(_) => None,
            })
            .collect(),
        _ => Vec::new(),
    }
}

/// The text of `range`, a name of `source`.
fn name_at(source: &str, range: SyntaxRange) -> Result<String> {
    text_at(source, range).map(String::from)
}

/// The compiled expression, literal or condition `node` of `source`, whose held
/// nodes are compiled as `held`.
fn expression_node(source: &str, node: SyntaxNode, held: Vec<usize>) -> Result<CompiledNode> {
    let range = node.range;
    let core = match (node.shape, held.as_slice()) {
        (SyntaxShape::Number(value), _) => SyntaxExpr::Number(value),
        (SyntaxShape::Constant, _) => SyntaxExpr::Constant(name_at(source, range)?),
        (SyntaxShape::Undefined, _) => SyntaxExpr::Undefined,
        (SyntaxShape::Symbol, _) => SyntaxExpr::Symbol(name_at(source, range)?),
        (SyntaxShape::Negate(_), &[operand]) => SyntaxExpr::Negate(operand),
        (SyntaxShape::Power { .. }, &[base, exponent]) => SyntaxExpr::Power { base, exponent },
        (SyntaxShape::Sum(operands), _) => SyntaxExpr::Sum(chain(&operands, &held)),
        (SyntaxShape::Product(operands), _) => SyntaxExpr::Product(chain(&operands, &held)),
        (SyntaxShape::Call { head, .. } | SyntaxShape::UserCall { head, .. }, _) => {
            SyntaxExpr::Call {
                name: name_at(source, head)?,
                args: held,
            }
        }
        (SyntaxShape::Piecewise { .. }, &[condition, then_branch, else_branch]) => {
            SyntaxExpr::Piecewise {
                condition,
                then_branch,
                else_branch,
            }
        }
        (SyntaxShape::Derivative { variable, .. }, &[expr, order]) => SyntaxExpr::Derivative {
            expr,
            variable: name_at(source, variable)?,
            order,
        },
        (SyntaxShape::Substitute { bindings, .. }, [target, values @ ..]) => {
            let bindings = bindings.iter().zip(values);
            let bindings =
                bindings.map(|(binding, value)| Ok((name_at(source, binding.name)?, *value)));
            SyntaxExpr::Substitute {
                target: *target,
                bindings: bindings.collect::<Result<_>>()?,
            }
        }
        (SyntaxShape::RealRoot { .. }, &[polynomial, index]) => {
            SyntaxExpr::RealRoot { polynomial, index }
        }
        (SyntaxShape::ComplexRoot { .. }, &[polynomial, index]) => {
            SyntaxExpr::ComplexRoot { polynomial, index }
        }
        (SyntaxShape::Literal(literal), _) => {
            let literal = literal_expr(literal, held, range)?;
            return Ok(CompiledNode::Value(ProgExpr::Lit(literal)));
        }
        (shape, _) => {
            let condition = condition(source, shape, held, range)?;
            return Ok(CompiledNode::Condition(condition));
        }
    };
    Ok(CompiledNode::Value(ProgExpr::Lit(LiteralExpr::Expr(core))))
}

/// The operands `held` of a chain, each with the operator of `operands` in front
/// of it.
fn chain(operands: &[SyntaxOperand], held: &[usize]) -> Vec<ChainOperand> {
    let operators = operands.iter().map(|operand| operand.operator);
    operators
        .zip(held)
        .map(|(operator, node)| ChainOperand {
            operator,
            node: *node,
        })
        .collect()
}

/// The compiled truth value, string or collection `literal` at `range`, whose
/// elements or values are compiled as `held`.
fn literal_expr(
    literal: SyntaxLiteral,
    held: Vec<usize>,
    range: SyntaxRange,
) -> Result<LiteralExpr> {
    let literal = match literal {
        SyntaxLiteral::Truth(value) => LiteralExpr::Truth(value),
        SyntaxLiteral::Text(text) => LiteralExpr::Text(text),
        SyntaxLiteral::List(_) => LiteralExpr::List(held),
        SyntaxLiteral::Tuple(_) => LiteralExpr::Tuple(held),
        SyntaxLiteral::Record(entries) => {
            let mut fields = Vec::with_capacity(entries.len());
            for (entry, value) in entries.into_iter().zip(held) {
                let MapKey::Text(name) = entry.key else {
                    return Err(internal(range));
                };
                fields.push((name, value));
            }
            LiteralExpr::Record(fields)
        }
        SyntaxLiteral::Map(entries) => {
            let keys = entries.into_iter().map(|entry| entry.key);
            LiteralExpr::Map(keys.zip(held).collect())
        }
    };
    Ok(literal)
}

/// The compiled condition `shape` at `range` of `source`, whose held nodes are
/// compiled as `held`.
fn condition(
    source: &str,
    shape: SyntaxShape,
    held: Vec<usize>,
    range: SyntaxRange,
) -> Result<LitCondition> {
    let condition = match (shape, held.as_slice()) {
        (SyntaxShape::Truth(value), _) => LitCondition::Truth(value),
        (SyntaxShape::Not(_), &[operand]) => LitCondition::Not(operand),
        (SyntaxShape::And(_), _) => LitCondition::And(held),
        (SyntaxShape::Or(_), _) => LitCondition::Or(held),
        (SyntaxShape::Defined(_), &[operand]) => LitCondition::Defined(operand),
        (SyntaxShape::Predicate { property, .. }, &[operand]) => {
            let Ok(property) = text_at(source, property)?.parse::<Property>() else {
                return Err(internal(range));
            };
            LitCondition::Predicate { property, operand }
        }
        (SyntaxShape::Comparison { relation, .. }, &[left, right]) => LitCondition::Comparison {
            relation,
            left,
            right,
        },
        _ => return Err(internal(range)),
    };
    Ok(condition)
}

/// The compiled statement, block, call form or command `node` of `source`,
/// whose held nodes are compiled as `held`.
fn program_node(source: &str, node: SyntaxProgramNode, held: Vec<usize>) -> Result<CompiledNode> {
    let statement = match (node.shape, held.as_slice()) {
        (SyntaxProgramShape::Block(_), _) => {
            return Ok(CompiledNode::Block(ProgramBody { statements: held }));
        }
        (SyntaxProgramShape::CallForm { name, .. }, _) => {
            let name = name_at(source, name)?;
            return Ok(CompiledNode::Value(ProgExpr::Call { name, args: held }));
        }
        (SyntaxProgramShape::Command { name, operands }, _) => {
            let command = name_at(source, name)?;
            let mut values = held.into_iter();
            let mut compiled = Vec::with_capacity(operands.len());
            for operand in operands {
                compiled.push(match operand {
                    SyntaxCommandOperand::Word(word) => {
                        CommandOperand::Word(name_at(source, word)?)
                    }
                    SyntaxCommandOperand::Value(_) => match values.next() {
                        Some(value) => CommandOperand::Value(value),
                        None => return Err(internal(node.range)),
                    },
                });
            }
            return Ok(CompiledNode::Value(ProgExpr::CommandCall {
                command,
                operands: compiled,
            }));
        }
        (SyntaxProgramShape::Expression(_), &[value]) => Stmt::Expr(value),
        (SyntaxProgramShape::Let { name, .. }, &[value]) => Stmt::Let {
            name: name_at(source, name)?,
            value,
        },
        (
            SyntaxProgramShape::Function {
                name,
                parameters,
                body,
            },
            &[root],
        ) => {
            let params = parameters.into_iter().map(|range| name_at(source, range));
            Stmt::LocalFn(FunctionDefinition {
                name: name_at(source, name)?,
                params: params.collect::<Result<_>>()?,
                body: match body {
                    SyntaxFunctionBody::Immediate(_) => FnBody::Immediate(root),
                    SyntaxFunctionBody::Delayed(_) => FnBody::Delayed(root),
                },
            })
        }
        (SyntaxProgramShape::For { variable, .. }, &[source_value, body]) => Stmt::For {
            var: name_at(source, variable)?,
            source: source_value,
            body,
        },
        (SyntaxProgramShape::Return(_), &[value]) => Stmt::Return(value),
        (SyntaxProgramShape::If { condition, .. }, &[cond, then_body, else_body]) => Stmt::If {
            cond: match condition {
                SyntaxProgramCondition::Condition(_) => ProgCond::Cond(cond),
                SyntaxProgramCondition::Value(_) => ProgCond::Expr(cond),
            },
            then_body,
            else_body,
        },
        _ => return Err(internal(node.range)),
    };
    Ok(CompiledNode::Statement(statement))
}

/// The fault of a tree that the parser does not make, at `range`.
fn internal(range: SyntaxRange) -> Error {
    Error::new(
        FaultKind::Internal,
        range.span(),
        "the compiler was given a syntax tree that the parser does not make",
    )
}
