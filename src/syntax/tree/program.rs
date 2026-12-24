//! The syntax tree of user functions, programs and calls.
//!
//! The tree is two vectors of nodes. One holds the statements, blocks,
//! function definitions, call forms and commands, the other every expression,
//! literal and condition among them, as the nodes of one [`SyntaxTree`]. Both
//! are in postorder: a node comes after the nodes that it holds, which it
//! names by their indices, so no node holds another one and no function of the
//! tree recurses. A [`SyntaxProgramValue`] says in which of the two vectors
//! the value of a statement, an argument or an operand is.

#![cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "crate-internal until programs are compiled from this tree; remove this attribute with that"
    )
)]

use super::{SyntaxRange, SyntaxTree};

/// A value of a program: what a statement, a call form or a command takes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SyntaxProgramValue {
    /// An expression or a literal, with the index of its root among the nodes
    /// of the expressions.
    Expression(usize),
    /// A call form or a command, with its index among the nodes of the
    /// program.
    Form(usize),
}

/// What an `if` statement decides on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SyntaxProgramCondition {
    /// A condition, with the index of its root among the nodes of the
    /// expressions.
    Condition(usize),
    /// A value, which must be a truth value when the program runs.
    Value(SyntaxProgramValue),
}

/// The body of a user function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SyntaxFunctionBody {
    /// `= expression`, with the index of its root among the nodes of the
    /// expressions.
    Immediate(usize),
    /// `:= block`, with the index of the block among the nodes of the program.
    Delayed(usize),
}

/// An operand of a command.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SyntaxCommandOperand {
    /// A value.
    Value(SyntaxProgramValue),
    /// An identifier that stands for itself.
    Word(SyntaxRange),
}

/// The shape of a node of a program. A name is the text of its range, and an
/// index of a statement or a block is one among the nodes of the program.
#[derive(Debug)]
pub(crate) enum SyntaxProgramShape {
    /// A statement that is a value alone.
    Expression(SyntaxProgramValue),
    /// `let name = value`.
    Let {
        name: SyntaxRange,
        value: SyntaxProgramValue,
    },
    /// `fn name(parameters) = expression` or `fn name(parameters) := block`:
    /// a user function, or the statement that defines a local one.
    Function {
        name: SyntaxRange,
        parameters: Vec<SyntaxRange>,
        body: SyntaxFunctionBody,
    },
    /// `for variable in source do block`.
    For {
        variable: SyntaxRange,
        source: SyntaxProgramValue,
        body: usize,
    },
    /// `return value`.
    Return(SyntaxProgramValue),
    /// `if condition then block else block`.
    If {
        condition: SyntaxProgramCondition,
        then_block: usize,
        else_block: usize,
    },
    /// `{ statement; statement }`, with the indices of its statements in
    /// order, at least one. A block is no syntax node of the count.
    Block(Vec<usize>),
    /// `call name(arguments)`, with the arguments in order.
    CallForm {
        name: SyntaxRange,
        arguments: Vec<SyntaxProgramValue>,
    },
    /// `run name(operands)`, with the operands in order.
    Command {
        name: SyntaxRange,
        operands: Vec<SyntaxCommandOperand>,
    },
}

/// A node of a program.
#[derive(Debug)]
pub(crate) struct SyntaxProgramNode {
    /// The shape of the node.
    pub(crate) shape: SyntaxProgramShape,
    /// The range of the node: from the first token of a statement, a function
    /// definition, a call form or a command to the end of its last one, with
    /// the parentheses around a value; and from the `{` of a block to the end
    /// of its `}`.
    pub(crate) range: SyntaxRange,
}

/// The syntax tree of a user function, a program or a call form: its nodes in
/// postorder, the function, the block of the program or the call form last,
/// and the expressions in them.
#[derive(Debug)]
pub(crate) struct SyntaxProgramTree {
    /// The statements, blocks, function definitions, call forms and commands.
    pub(crate) nodes: Vec<SyntaxProgramNode>,
    /// The expressions, literals and conditions, one after another in the
    /// order of the source, each in postorder.
    pub(crate) expressions: SyntaxTree,
}
