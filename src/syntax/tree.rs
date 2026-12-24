//! The syntax tree: the parsed form of an input, before any term or scope is
//! built.
//!
//! The tree is a vector of nodes in postorder: every node comes after the
//! nodes of its operands, which it names by their indices, so the root is the
//! last node. A chain of `+` and `-`, or of `*` and `/`, is one node with its
//! operands in order; the operand after a `-` is its negation and the operand
//! after a `/` its reciprocal, each a node of its own right after the nodes of
//! the operand, so the builder applies them, as a left-associative reading
//! does, before it builds the next operand. Parentheses add no node; they
//! widen the range of the operand that they enclose. The [`program`] module has
//! the tree of user functions, programs and calls, whose expressions are nodes
//! of one such vector.

use crate::assumptions::Property;
use crate::number::Rational;
use crate::term::Relation;
use crate::value::MapKey;
use crate::{Error, FaultKind, Result, Span};

pub(crate) mod program;

/// A byte range of the source, from `start` up to, but not including, `end`.
/// Every range of the parser has `start <= end`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct SyntaxRange {
    pub(crate) start: usize,
    pub(crate) end: usize,
}

impl SyntaxRange {
    /// The range from `start` up to `end`.
    pub(crate) const fn new(start: usize, end: usize) -> Self {
        Self { start, end }
    }

    /// The span of the range, for an error.
    pub(crate) const fn span(self) -> Option<Span> {
        Span::new(self.start, self.end)
    }

    /// The range from the start of `self` to the end of `last`.
    pub(super) const fn through(self, last: Self) -> Self {
        Self::new(self.start, last.end)
    }
}

/// The operator in front of an operand of a chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SyntaxOperator {
    /// The first operand of a chain, with no operator in front of it.
    Leading,
    /// `+`.
    Add,
    /// `-` between two operands.
    Subtract,
    /// `*`.
    Multiply,
    /// `/`.
    Divide,
}

/// An operand of a chain.
#[derive(Clone, Copy, Debug)]
pub(crate) struct SyntaxOperand {
    /// The operator in front of the operand.
    pub(crate) operator: SyntaxOperator,
    /// The index of the node of the operand: after a `-` the node of its
    /// negation, and after a `/` the node of its reciprocal.
    pub(crate) node: usize,
    /// The range of the operation that the operand completes: from the start
    /// of the chain to the end of the operand, with its parentheses; for the
    /// leading operand, the range of the operand with its parentheses.
    pub(crate) range: SyntaxRange,
}

/// A single binding `name = value` inside a `substitute` call.
#[derive(Clone, Copy, Debug)]
pub(crate) struct SyntaxBindingNode {
    /// The range of the bound symbol name.
    pub(crate) name: SyntaxRange,
    /// The index of the node of the bound value expression.
    pub(crate) value: usize,
    /// The range of the whole binding `name = value`.
    pub(crate) range: SyntaxRange,
}

/// A literal that is no term: a truth value, a string or a collection, which
/// `literal_input` and the values of programs have.
#[derive(Debug)]
pub(crate) enum SyntaxLiteral {
    /// `true` or `false` in value position.
    Truth(bool),
    /// A string literal, with its text.
    Text(String),
    /// A list, with the indices of its elements in order.
    List(Vec<usize>),
    /// A tuple, with the indices of its elements in order.
    Tuple(Vec<usize>),
    /// A record, with its entries in the order of the source.
    Record(Vec<SyntaxEntry>),
    /// A map, with its entries in the order of the source.
    Map(Vec<SyntaxEntry>),
}

/// One entry `key: value` of a record or map literal. The keys of a literal
/// are distinct.
#[derive(Debug)]
pub(crate) struct SyntaxEntry {
    /// The key; that of a record is its name as a text key.
    pub(crate) key: MapKey,
    /// The range of the key, with the sign of a negative integer.
    pub(crate) key_range: SyntaxRange,
    /// The index of the node of the value expression.
    pub(crate) value: usize,
    /// The range of the whole entry `key: value`.
    pub(crate) range: SyntaxRange,
}

/// The shape of a syntax node.
#[derive(Debug)]
pub(crate) enum SyntaxShape {
    /// A number literal, with its exact value.
    Number(Rational),
    /// A named constant (`pi` or `i`), whose name is the text of the range.
    Constant,
    /// The `undefined` primary; valid in Stage 1 and fails with
    /// `OutsideDomain` if evaluated in Stage 2.
    Undefined,
    /// An identifier symbol, whose name is the text of the range of the node.
    Symbol,
    /// A unary minus, or the operand after a `-` of a chain, negated: the
    /// index of the operand.
    Negate(usize),
    /// The operand after a `/` of a chain, raised to the power $-1$: the index
    /// of the operand.
    Reciprocal(usize),
    /// A power, with the indices of its base and its exponent and the range
    /// of the exponent with its parentheses.
    Power {
        base: usize,
        exponent: usize,
        exponent_range: SyntaxRange,
    },
    /// A chain of `+` and `-`, with its operands in order.
    Sum(Vec<SyntaxOperand>),
    /// A chain of `*` and `/`, with its operands in order.
    Product(Vec<SyntaxOperand>),
    /// A call of a registered function, with the range of its head name and
    /// the indices of its argument nodes in order.
    Call {
        head: SyntaxRange,
        arguments: Vec<usize>,
    },
    /// A call of a user function, which the table of the input names, with the
    /// range of its head name and the indices of its argument nodes in order.
    #[cfg_attr(
        not(test),
        expect(
            dead_code,
            reason = "crate-internal until expressions with user functions are compiled from this tree"
        )
    )]
    UserCall {
        head: SyntaxRange,
        arguments: Vec<usize>,
    },
    /// A `piecewise(condition, then_branch, else_branch)` special form.
    Piecewise {
        condition: usize,
        then_branch: usize,
        else_branch: usize,
    },
    /// A `derivative(expr, variable, order)` special form.
    Derivative {
        expr: usize,
        variable: SyntaxRange,
        order: usize,
    },
    /// A `substitute(target, bindings...)` special form.
    Substitute {
        target: usize,
        bindings: Vec<SyntaxBindingNode>,
    },
    /// A real algebraic number literal `root(polynomial, index)`.
    RealRoot { polynomial: usize, index: usize },
    /// A complex algebraic number literal `croot(polynomial, index)`.
    ComplexRoot { polynomial: usize, index: usize },
    /// A condition truth literal (`true` or `false`).
    Truth(bool),
    /// A comparison `left relation right` between two value expressions.
    Comparison {
        relation: Relation,
        left: usize,
        right: usize,
    },
    /// A property predicate `is_<property>(operand)`, where `property` covers
    /// the suffix after `"is_"`.
    Predicate {
        property: SyntaxRange,
        operand: usize,
    },
    /// A definedness predicate `defined(operand)`.
    Defined(usize),
    /// A condition negation `not(operand)`.
    Not(usize),
    /// A condition conjunction `and(operands...)`.
    And(Vec<usize>),
    /// A condition disjunction `or(operands...)`.
    Or(Vec<usize>),
    /// A truth value, a string or a collection in value position.
    Literal(SyntaxLiteral),
}

/// A node of the syntax tree.
#[derive(Debug)]
pub(crate) struct SyntaxNode {
    /// The shape of the node.
    pub(crate) shape: SyntaxShape,
    /// The range of the node, without the parentheses around it: the token of
    /// a number, constant, `undefined`, truth literal, string or identifier;
    /// from a unary minus to the end of its operand; from the start of the base
    /// of a power to the end of its exponent; from the start of the first
    /// operand of a chain to the end of its last; for the negation or the
    /// reciprocal of an operand of a chain, the operation that it completes;
    /// from the start of a call head to the end of its closing `)`; from the
    /// opening bracket or the head of a collection to the end of its closing
    /// bracket; and from the start of the left operand of a comparison to the
    /// end of its right operand.
    pub(crate) range: SyntaxRange,
}

/// The syntax tree of an expression or condition: its nodes in postorder, the
/// root last.
#[derive(Debug)]
pub(crate) struct SyntaxTree {
    pub(crate) nodes: Vec<SyntaxNode>,
}

/// The parsed form of a top-level binding `name = expression`.
#[derive(Debug)]
pub(super) struct SyntaxBindingTree {
    /// The range of the bound symbol name.
    pub(super) name: SyntaxRange,
    /// The range of the whole binding `name = expression`.
    pub(super) range: SyntaxRange,
    /// The syntax tree of the bound value expression.
    pub(super) tree: SyntaxTree,
}

/// One property of a symbol in an assumption scope. A fact that joins several
/// with `&`, as `name: property & !property`, gives one of these for each.
#[derive(Clone, Copy, Debug)]
pub(super) struct SyntaxFact {
    /// The range of the symbol name.
    pub(super) name: SyntaxRange,
    /// The validated mathematical property.
    pub(super) property: Property,
    /// Whether the property holds, which it does not after a `!`.
    pub(super) holds: bool,
    /// The range from the start of the symbol name to the end of the property,
    /// with the earlier properties of the same fact between them.
    pub(super) range: SyntaxRange,
}

/// The constructor head of a single interval in `set_input`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SyntaxIntervalKind {
    /// `Icc(a, b)`: closed interval $[a, b]$.
    Icc,
    /// `Ico(a, b)`: half-open interval $[a, b)$.
    Ico,
    /// `Ioc(a, b)`: half-open interval $(a, b]$.
    Ioc,
    /// `Ioo(a, b)`: open interval $(a, b)$.
    Ioo,
    /// `Ici(a)`: closed-below ray $[a, +\infty)$.
    Ici,
    /// `Iic(b)`: closed-above ray $(-\infty, b]$.
    Iic,
    /// `Ioi(a)`: open-below ray $(a, +\infty)$.
    Ioi,
    /// `Iio(b)`: open-above ray $(-\infty, b)$.
    Iio,
}

impl SyntaxIntervalKind {
    /// The required endpoint argument count for this interval head.
    pub(crate) const fn arity(self) -> usize {
        match self {
            Self::Icc | Self::Ico | Self::Ioc | Self::Ioo => 2,
            Self::Ici | Self::Iic | Self::Ioi | Self::Iio => 1,
        }
    }
}

/// One parsed interval constructor call in `set_input`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct SyntaxIntervalNode {
    /// The interval constructor kind.
    pub(crate) kind: SyntaxIntervalKind,
    /// Index of the first endpoint expression root in [`SyntaxSetTree::tree`].
    pub(crate) first: usize,
    /// Byte range of the first endpoint expression, including outer parentheses.
    pub(crate) first_range: SyntaxRange,
    /// Optional index of the second endpoint expression root (for binary heads).
    pub(crate) second: Option<usize>,
    /// Optional byte range of the second endpoint expression, including outer parentheses.
    pub(crate) second_range: Option<SyntaxRange>,
    /// Whole byte range of the interval call from its head through its closing `)`.
    pub(crate) range: SyntaxRange,
}

/// The top-level parsed shape of a `set_input`.
#[derive(Debug)]
pub(crate) enum SyntaxSetShape {
    /// `reals()`.
    Reals { range: SyntaxRange },
    /// A single top-level interval constructor call.
    Interval(SyntaxIntervalNode),
    /// `union(I1, I2, ...)` (possibly empty `union()`).
    Union {
        intervals: Vec<SyntaxIntervalNode>,
        range: SyntaxRange,
    },
}

/// The parsed form of a `set_input`: its top-level set shape and one shared
/// postorder syntax tree holding all endpoint value expressions.
#[derive(Debug)]
pub(crate) struct SyntaxSetTree {
    /// Top-level set shape.
    pub(crate) shape: SyntaxSetShape,
    /// Shared postorder tree of all endpoint value expressions.
    pub(crate) tree: SyntaxTree,
}

/// One parsed `field(polynomial, index)` construct in `field_input` or
/// `element_input`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct SyntaxFieldNode {
    /// Index of the defining polynomial expression root in the shared syntax tree.
    pub(crate) polynomial: usize,
    /// Byte range of the polynomial expression, including outer parentheses.
    pub(crate) polynomial_range: SyntaxRange,
    /// Index of the canonical embedding index expression root in the shared syntax tree.
    pub(crate) index: usize,
    /// Byte range of the embedding index expression, including outer parentheses.
    pub(crate) index_range: SyntaxRange,
    /// Whole byte range of the `field(...)` call from its head through its closing `)`.
    pub(crate) range: SyntaxRange,
}

/// The parsed form of a `field_input`: its `field(p, k)` node and one shared
/// postorder syntax tree holding the polynomial and index expressions.
#[derive(Debug)]
pub(crate) struct SyntaxFieldTree {
    /// Top-level `field(p, k)` node.
    pub(crate) field: SyntaxFieldNode,
    /// Shared postorder tree of the polynomial and index expressions.
    pub(crate) tree: SyntaxTree,
}

/// One parsed `field_element(field(p, k), e)` construct in `element_input`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct SyntaxFieldElementNode {
    /// Parsed parent number field `field(p, k)`.
    pub(crate) field: SyntaxFieldNode,
    /// Index of the element expression root in the shared syntax tree.
    pub(crate) expr: usize,
    /// Byte range of the element expression, including outer parentheses.
    pub(crate) expr_range: SyntaxRange,
    /// Whole byte range of the `field_element(...)` call from its head through its closing `)`.
    pub(crate) range: SyntaxRange,
}

/// The parsed form of an `element_input`: its `field_element(field(p, k), e)`
/// node and one shared postorder syntax tree holding `p`, `k`, and `e`.
#[derive(Debug)]
pub(crate) struct SyntaxFieldElementTree {
    /// Top-level `field_element(field(p, k), e)` node.
    pub(crate) element: SyntaxFieldElementNode,
    /// Shared postorder tree of `p`, `k`, and `e`.
    pub(crate) tree: SyntaxTree,
}

/// The text of `range` in `source`.
///
/// # Errors
///
/// `Fault(Internal)` when the range is not a range of whole characters of
/// the source, which no token of the lexer is.
pub(crate) fn text_at(source: &str, range: SyntaxRange) -> Result<&str> {
    match source.get(range.start..range.end) {
        Some(text) => Ok(text),
        None => Err(Error::new(
            FaultKind::Internal,
            range.span(),
            "a syntax range outside the source",
        )),
    }
}
