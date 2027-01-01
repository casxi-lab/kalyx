//! Compiled units: the forms in which the library keeps an expression that
//! calls user functions, a user function, a program and a call of a user
//! function.
//!
//! [`crate::syntax`] reads each from text. A unit is the content of the text
//! without its spelling: it holds no source, no byte range and no trace of
//! white space or of which of two spellings a literal has. Parentheses leave no
//! node, only what they change in the reading. So `{ [1] }` and
//! `program { (list(1)) }` compile to equal programs. What the grammar keeps
//! apart stays apart: the chain `a + b + c` and the sum `(a + b) + c`, the call
//! `f(2)` and the form `call f(2)`, or, after `if`, the condition `true` and the
//! value `(true)`.
//!
//! A [`UserFunction`] is a definition with the values that it has captured, and
//! [`Value`](crate::value::Value) holds functions and programs. Compiling evaluates
//! nothing. The operations `program`, `fn` and `call` of [`crate::command`] run units.
//!
//! The nodes of a unit are one vector in postorder: a node comes after the
//! nodes that it holds, which it names by their indices. When the whole text is
//! a definition or a call form, the unit holds that one itself, outside the
//! vector. A local function is a node like the others, so comparing, cloning
//! and dropping a unit do not recurse, however deeply its blocks are nested.
//!
//! ```
//! use kalyx::context::CancelFlag;
//! use kalyx::syntax::{UserCallTable, parse_program, parse_user_function};
//! use kalyx::{Context, Limits};
//!
//! let mut context = Context::new(Limits::new(), CancelFlag::new());
//! let mut calls = UserCallTable::new();
//!
//! let square = parse_user_function("fn sq(x) = x^2", &calls, &mut context)?;
//! assert_eq!((square.name(), square.params()), ("sq", &["x".to_owned()][..]));
//!
//! calls.insert(square.name(), square.params().len());
//! let program = parse_program("program { let a = sq(3); a + 1.50 }", &calls, &mut context)?;
//! let respelled = parse_program("{let a=(sq(3)); (a+1.5)}", &calls, &mut context)?;
//! assert_eq!(program, respelled);
//! # Ok::<(), kalyx::Error>(())
//! ```

mod calls;
mod compile;
mod decimal;
mod display;
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "awaits the extraction of dependencies")
)]
mod free;
#[cfg(test)]
mod free_tests;
mod function;
#[cfg(test)]
pub(crate) mod function_tests;
mod machine;
mod measure;
#[cfg(test)]
mod tests;

use crate::assumptions::Property;
use crate::number::Rational;
use crate::syntax::tree::SyntaxOperator;
use crate::term::Relation;
use crate::value::MapKey;

pub(crate) use decimal::is_decimal;
pub use function::UserFunction;
pub(crate) use function::{Closure, StoredProgram};
#[cfg(test)]
pub(crate) use machine::with_step_peak;
pub(crate) use machine::{
    CAPTURED, Decided, Grammar, Host, WithoutCalls, define, iterate, run_call, run_calls,
    run_program,
};
pub(crate) use measure::program_cost;

/// An expression that may call user functions, as
/// [`parse_with_calls`](crate::syntax::parse_with_calls) reads it.
///
/// Two of them are equal when they differ in spelling alone. That is an
/// equality of the expressions, not of what they stand for: `x + 1` and
/// `1 + x` are not equal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledExpr {
    /// The nodes in postorder, the root last. Each is a [`SyntaxExpr`], or a
    /// condition of a `piecewise`.
    nodes: Vec<CompiledNode>,
}

/// A user function, as [`parse_user_function`](crate::syntax::parse_user_function)
/// reads its definition: its name, its parameters and its body.
///
/// Two of them are equal when their definitions differ in spelling alone, so
/// functions with other names, or other names of their parameters, are not
/// equal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledFunction {
    definition: FunctionDefinition,
    /// The nodes of the body in postorder, its root last.
    nodes: Vec<CompiledNode>,
}

impl CompiledFunction {
    /// The name of the function.
    pub fn name(&self) -> &str {
        &self.definition.name
    }

    /// The names of the parameters in order, all distinct and none that of the
    /// function.
    pub fn params(&self) -> &[String] {
        &self.definition.params
    }
}

/// A program, as [`parse_program`](crate::syntax::parse_program) reads it: a
/// block of at least one statement.
///
/// Two of them are equal when they differ in spelling alone.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledProgram {
    /// The nodes in postorder, the block of the program last.
    nodes: Vec<CompiledNode>,
}

/// A call of a user function, as [`parse_call`](crate::syntax::parse_call)
/// reads it: the name of the function and the arguments.
///
/// Two of them are equal when they differ in spelling alone.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledCall {
    name: String,
    /// The nodes of the arguments, each a [`CompiledNode::Value`].
    args: Vec<usize>,
    /// The nodes of the arguments in postorder, one argument after another.
    nodes: Vec<CompiledNode>,
}

impl CompiledCall {
    /// The name of the function that is called, which need not exist.
    pub fn name(&self) -> &str {
        &self.name
    }
}

/// A node of a compiled unit. Every index in it is that of a node before it in
/// the same unit, and every node is held once, by another one or by the unit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum CompiledNode {
    /// A value, or an operand inside one.
    Value(ProgExpr),
    /// A condition.
    Condition(LitCondition),
    /// A statement.
    Statement(Stmt),
    /// A block of statements.
    Block(ProgramBody),
}

/// The definition of a user function, the whole input or a statement.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct FunctionDefinition {
    pub(crate) name: String,
    pub(crate) params: Vec<String>,
    pub(crate) body: FnBody,
}

/// The body of a user function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FnBody {
    /// `= expression`, with its root, a [`SyntaxExpr`], as is every node under
    /// it but the conditions.
    Immediate(usize),
    /// `:= block`, with the block.
    Delayed(usize),
}

/// A block, with its statements in order, at least one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ProgramBody {
    pub(crate) statements: Vec<usize>,
}

/// A statement. A `return` and an `if` are the last of their block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Stmt {
    /// A value alone.
    Expr(usize),
    /// `let name = value`.
    Let { name: String, value: usize },
    /// The definition of a local function.
    LocalFn(FunctionDefinition),
    /// `for var in source do body`.
    For {
        var: String,
        source: usize,
        body: usize,
    },
    /// `return value`.
    Return(usize),
    /// `if cond then then_body else else_body`.
    If {
        cond: ProgCond,
        then_body: usize,
        else_body: usize,
    },
}

/// What an `if` decides on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ProgCond {
    /// A condition.
    Cond(usize),
    /// A value, which must be a truth value when the program runs.
    Expr(usize),
}

/// A value of a program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ProgExpr {
    /// An expression or a literal.
    Lit(LiteralExpr),
    /// `call name(args)`. The function need not exist, and its name is no
    /// built-in one.
    Call { name: String, args: Vec<usize> },
    /// `run command(operands)`, a command that a program may run.
    CommandCall {
        command: String,
        operands: Vec<CommandOperand>,
    },
}

/// An operand of a command.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum CommandOperand {
    /// A value.
    Value(usize),
    /// An identifier that stands for itself, whatever is bound to it.
    Word(String),
}

/// An expression or a literal. The entries of a record and of a map are in the
/// order of the source, and their keys are distinct.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum LiteralExpr {
    /// An expression, whose operands may be literals.
    Expr(SyntaxExpr),
    /// A truth value in the place of a value.
    Truth(bool),
    /// A string.
    Text(String),
    /// A list.
    List(Vec<usize>),
    /// A tuple.
    Tuple(Vec<usize>),
    /// A record, with the name and the value of each field.
    Record(Vec<(String, usize)>),
    /// A map, with the key and the value of each entry.
    Map(Vec<(MapKey, usize)>),
}

/// An expression. In a [`CompiledExpr`] and in the body of an immediate
/// function every operand is one as well.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum SyntaxExpr {
    /// A number, which carries no sign: a `-` before it is a `Negate`.
    Number(Rational),
    /// The constant `pi` or `i`, by its name.
    Constant(String),
    /// `undefined`.
    Undefined,
    /// Any other name that is no head of a call.
    Symbol(String),
    /// A unary minus.
    Negate(usize),
    /// `base ^ exponent`.
    Power { base: usize, exponent: usize },
    /// A chain of `+` and `-` of at least two operands, whatever its length.
    Sum(Vec<ChainOperand>),
    /// A chain of `*` and `/` of at least two operands, whatever its length.
    Product(Vec<ChainOperand>),
    /// A call of a registered function or of a user function, which its name
    /// tells apart.
    Call { name: String, args: Vec<usize> },
    /// `piecewise(condition, then_branch, else_branch)`.
    Piecewise {
        condition: usize,
        then_branch: usize,
        else_branch: usize,
    },
    /// `derivative(expr, variable, order)`.
    Derivative {
        expr: usize,
        variable: String,
        order: usize,
    },
    /// `substitute(target, name = value, ...)`, with the distinct names and
    /// their values in the order of the source.
    Substitute {
        target: usize,
        bindings: Vec<(String, usize)>,
    },
    /// `root(polynomial, index)`.
    RealRoot { polynomial: usize, index: usize },
    /// `croot(polynomial, index)`.
    ComplexRoot { polynomial: usize, index: usize },
}

/// An operand of a chain. It is the operand itself: the operator in front of it
/// says that it is subtracted or divided by.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ChainOperand {
    pub(crate) operator: SyntaxOperator,
    pub(crate) node: usize,
}

/// A condition: that of an `if` or of a `piecewise`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum LitCondition {
    /// `true` or `false` in the place of a condition.
    Truth(bool),
    /// `not(condition)`.
    Not(usize),
    /// `and(condition, ...)` of at least two conditions.
    And(Vec<usize>),
    /// `or(condition, ...)` of at least two conditions.
    Or(Vec<usize>),
    /// `defined(value)`.
    Defined(usize),
    /// `is_<property>(value)`.
    Predicate { property: Property, operand: usize },
    /// `left relation right`.
    Comparison {
        relation: Relation,
        left: usize,
        right: usize,
    },
}
