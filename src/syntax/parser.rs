//! The parser: reads the tokens of an input into its syntax tree or scope, in
//! one loop over an explicit stack of open constructs.
//!
//! The parser reads an operand, condition, binding or scope fact, then the
//! token after it. A unary minus, an opening parenthesis, a call, a binding
//! sign `=`, a comparison operator and the `^` of a power open a construct
//! whose operand is read next; a binary arithmetic operator either continues
//! the chain on top of the stack, when it has the precedence of that chain, or
//! first closes, one per step, the constructs that bind more tightly than it.
//! A `)` closes the constructs down to its `(` or call, `,` advances to the
//! next argument of an open call, and the end of the input closes all open
//! constructs. The arithmetic precedence, from the tightest: `^`, which is
//! right-associative, then a unary minus, then `*` and `/`, then `+` and `-`,
//! both left-associative; comparisons sit below `+` and `-` and do not chain.
//! The [`collection`] module reads the collections of `literal_input`, and the
//! [`program`] module the user functions, programs and calls; their frames are
//! on the same stack.
//!
//! Every operand is read at a level: the whole input at level 1, and one
//! level deeper the contents of parentheses, the operand of a unary minus,
//! the exponent of a power, every operand of a chain after its first, every
//! argument of a call, every element and value of a collection, every statement
//! of a block, the right-hand side of a binding `=`, and the right-hand side of
//! a comparison. The level of an operand is compared with `max_depth` before
//! the parser reads it. Each syntax node is checked with `check_storage` at
//! scope `Value` as the count of syntax nodes so far, with no bytes, and
//! charged one unit when it is complete.

use std::collections::BTreeSet;

use crate::assumptions::Property;
use crate::context::Storage;
use crate::number::Rational;
use crate::registry;
use crate::term::{Relation, is_reserved};
use crate::{Context, Error, FaultKind, LimitField, LimitScope, Result};

use super::calls::{SyntaxCalls, UserCallTable};
use super::lexer::{LexMode, SyntaxToken, SyntaxTokenKind, next_token};
use super::string::string_text;
use super::tree::program::{SyntaxProgramNode, SyntaxProgramTree};
use super::tree::{
    SyntaxBindingNode, SyntaxBindingTree, SyntaxFact, SyntaxFieldElementNode,
    SyntaxFieldElementTree, SyntaxFieldNode, SyntaxFieldTree, SyntaxIntervalKind,
    SyntaxIntervalNode, SyntaxLiteral, SyntaxNode, SyntaxOperand, SyntaxOperator, SyntaxRange,
    SyntaxSetShape, SyntaxSetTree, SyntaxShape, SyntaxTree, text_at,
};

mod collection;
mod program;

use collection::{
    SyntaxCollection, SyntaxCollectionKind, collection_element, collection_step, constructor_kind,
    open_collection, open_constructor,
};
pub(super) use program::SyntaxProgramStep;
use program::{
    SyntaxProgramFrame, awaited, program_condition_step, program_step, program_value_step,
};

/// The work units charged for each syntax node, after its check.
const NODE_CHARGE: u64 = 1;

/// A complete operand or condition: its node, its range with the parentheses
/// around it, and the level at which it was read.
#[derive(Clone, Copy, Debug)]
struct SyntaxPart {
    node: usize,
    outer: SyntaxRange,
    level: u64,
}

/// The two kinds of arithmetic chains.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SyntaxChainKind {
    /// A chain of `+` and `-`.
    Sum,
    /// A chain of `*` and `/`.
    Product,
}

/// An open arithmetic chain whose next operand is being read: its operands so
/// far, the operator in front of the next one, the start of its first operand
/// and its level, the level of its first operand.
#[derive(Debug)]
struct SyntaxChain {
    kind: SyntaxChainKind,
    operands: Vec<SyntaxOperand>,
    pending: SyntaxOperator,
    start: usize,
    level: u64,
}

/// The kind of an open call construct.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SyntaxCallKind {
    /// A function of the function registry, with its fixed arity.
    Registered(usize),
    /// `piecewise(condition, then_branch, else_branch)`.
    Piecewise,
    /// `derivative(expr, variable, order)`.
    Derivative,
    /// `substitute(target, binding, ...)`.
    Substitute,
    /// `root(polynomial, index)`.
    RealRoot,
    /// `croot(polynomial, index)`.
    ComplexRoot,
    /// A user function of the table of the input, with its arity, which may be
    /// zero.
    User(usize),
    /// `not(condition)`.
    Not,
    /// `and(condition, condition, ...)`.
    And,
    /// `or(condition, condition, ...)`.
    Or,
    /// `defined(value)`.
    Defined,
    /// `is_<property>(value)`, with the range of `<property>`.
    Predicate(SyntaxRange),
    /// An interval constructor in `set_input` (`Icc`, `Ico`, `Ioc`, `Ioo`,
    /// `Ici`, `Iic`, `Ioi`, `Iio`).
    Interval(SyntaxIntervalKind),
    /// A number-field constructor `field(polynomial, index)` in `field_input`
    /// or inside `field_element(...)`.
    Field,
    /// A self-contained field-element constructor
    /// `field_element(field(polynomial, index), expression)` in `element_input`.
    FieldElement,
}

/// What the head of a call in value position opens.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SyntaxHead {
    /// A call with its arguments.
    Call(SyntaxCallKind),
    /// The constructor of a collection literal, with its elements or entries.
    Collection(SyntaxCollectionKind),
}

/// The syntactic role expected at an argument position of a call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SyntaxArgRole {
    /// A value expression.
    Value,
    /// A condition.
    Condition,
    /// A bare non-reserved symbol identifier (`derivative` argument 1).
    Variable,
    /// A binding `identifier = expression` (`substitute` arguments 1..).
    Binding,
    /// A `field(polynomial, index)` argument (`field_element` argument 0).
    Field,
}

/// An open call whose arguments are being read.
#[derive(Debug)]
struct SyntaxCall {
    kind: SyntaxCallKind,
    head: SyntaxRange,
    level: u64,
    arg_level: u64,
    args: Vec<usize>,
    /// Outer byte ranges of value arguments; populated for
    /// `SyntaxCallKind::Interval`, `SyntaxCallKind::Field`, and
    /// `SyntaxCallKind::FieldElement`.
    arg_ranges: Vec<SyntaxRange>,
    variable: Option<SyntaxRange>,
    bindings: Vec<SyntaxBindingNode>,
    /// Parsed `field(p, k)` argument; populated for `SyntaxCallKind::FieldElement`.
    field: Option<SyntaxFieldNode>,
    count: usize,
}

/// An open construct on the stack of the parser.
#[derive(Debug)]
enum SyntaxFrame {
    /// An opening parenthesis at byte `open`; the parenthesized operand is
    /// at `level`, and its contents one level deeper.
    Group { open: usize, level: u64 },
    /// A unary minus at byte `start`, at `level`; its operand is one level
    /// deeper.
    Negate { start: usize, level: u64 },
    /// A power with its base; the exponent is one level deeper than the base.
    Power { base: SyntaxPart },
    /// A chain of `+` and `-`, or of `*` and `/`.
    Chain(SyntaxChain),
    /// A function, special-form, predicate or connective call, or a call of a
    /// user function.
    Call(SyntaxCall),
    /// A binding `name = value` (either `binding_input` or inside `substitute`).
    Binding { name: SyntaxRange, level: u64 },
    /// The left-hand value expression of a comparison at `level`.
    ComparisonLeft { level: u64 },
    /// The right-hand value expression of a comparison at `level`.
    ComparisonRight {
        left: SyntaxPart,
        relation: Relation,
        level: u64,
    },
    /// An open `union(...)` call in `set_input`.
    SetUnion {
        head: SyntaxRange,
        item_level: u64,
        intervals: Vec<SyntaxIntervalNode>,
    },
    /// A collection literal, or an opening parenthesis of `literal_input`,
    /// which may turn out to be a tuple.
    Collection(SyntaxCollection),
    /// A block, a statement, a function definition, a call form or a command.
    Program(SyntaxProgramFrame),
}

/// The next step of the parser.
#[derive(Debug)]
enum SyntaxStep {
    /// Read a value operand at this level.
    Operand(u64),
    /// Read the token after this value operand.
    Operator(SyntaxPart),
    /// Apply this token, already read, after this value operand.
    Follow(SyntaxPart, SyntaxToken),
    /// Read a condition at this level.
    Condition(u64),
    /// Read the token after this complete condition.
    CondOperator(SyntaxPart),
    /// Apply this token, already read, after this complete condition.
    CondFollow(SyntaxPart, SyntaxToken),
    /// Read an argument of the call on top of `frames`; `true` right after `(`.
    CallArg(bool),
    /// Read the next element or entry of the collection on top of `frames`, or
    /// its closing bracket.
    CollectionElement,
    /// Read the top-level binding of `binding_input` at this level.
    BindingStart(u64),
    /// Read the top-level set of `set_input` at this level.
    SetStart(u64),
    /// Read the next interval item (or closing `)` when `first` is `true`)
    /// inside an open `union(...)` frame.
    SetUnionItem(bool),
    /// Attach a completed interval node to the enclosing `union(...)` or
    /// finish a top-level single-interval `set_input`.
    SetIntervalDone(SyntaxIntervalNode),
    /// Read the top-level `field(p, k)` of `field_input` at this level.
    FieldStart(u64),
    /// Attach a completed `field(p, k)` node to an enclosing `field_element(...)`
    /// or finish a top-level `field_input`.
    FieldDone(SyntaxFieldNode),
    /// Read the top-level `field_element(field(p, k), e)` of `element_input` at
    /// this level.
    ElementStart(u64),
    /// Finish a top-level `element_input`.
    ElementDone(SyntaxFieldElementNode),
    /// Take a step in a user function, a program or a call.
    Program(SyntaxProgramStep),
}

/// The state of the parser: the mode and the position of the lexer, whether
/// operands may be literals that are no terms, the user functions that calls
/// name, the nodes so far, the stack of open constructs, the count of syntax
/// nodes and, for `binding_input`, `set_input`, `field_input`, or
/// `element_input`, its top-level payload.
struct SyntaxParser<'t> {
    mode: LexMode,
    position: usize,
    /// Whether an operand may be a truth value, a string or a collection, and
    /// a parenthesis may open a tuple. It is so in the start symbols of
    /// [`LexMode::Extended`] but for the immediate body of a function, which
    /// is an expression as in `input` read with the tokens of that mode.
    literals: bool,
    calls: SyntaxCalls<'t>,
    nodes: Vec<SyntaxNode>,
    /// The nodes of a user function, a program or a call form that are none of
    /// an expression.
    program: Vec<SyntaxProgramNode>,
    frames: Vec<SyntaxFrame>,
    count: u64,
    binding_name: Option<SyntaxRange>,
    binding_range: Option<SyntaxRange>,
    set_shape: Option<SyntaxSetShape>,
    field_node: Option<SyntaxFieldNode>,
    element_node: Option<SyntaxFieldElementNode>,
}

/// Reads `source` as a value expression (`input`) into its syntax tree.
pub(super) fn read(source: &str, context: &mut Context) -> Result<SyntaxTree> {
    check_entry(source, context)?;
    let parser = read_tokens_from(source, LexMode::Core, SyntaxStep::Operand(1), context)?;
    Ok(SyntaxTree {
        nodes: parser.nodes,
    })
}

/// Reads `source` as a condition (`condition_input`) into its syntax tree.
pub(super) fn read_condition(source: &str, context: &mut Context) -> Result<SyntaxTree> {
    check_entry(source, context)?;
    let parser = read_tokens_from(source, LexMode::Core, SyntaxStep::Condition(1), context)?;
    Ok(SyntaxTree {
        nodes: parser.nodes,
    })
}

/// Reads `source` as a binding (`binding_input`) into its name and syntax tree.
pub(super) fn read_binding(source: &str, context: &mut Context) -> Result<SyntaxBindingTree> {
    check_entry(source, context)?;
    let parser = read_tokens_from(source, LexMode::Core, SyntaxStep::BindingStart(1), context)?;
    let whole = SyntaxRange::new(0, source.len());
    match (parser.binding_name, parser.binding_range) {
        (Some(name), Some(range)) => Ok(SyntaxBindingTree {
            name,
            range,
            tree: SyntaxTree {
                nodes: parser.nodes,
            },
        }),
        _ => Err(internal(whole)),
    }
}

/// Reads `source` as an assumption scope (`scope_input`) into its list of facts.
pub(super) fn read_scope(source: &str, context: &mut Context) -> Result<Vec<SyntaxFact>> {
    check_entry(source, context)?;
    read_scope_facts(source, context)
}

/// Reads `source` as a real set (`set_input`) into its top-level set shape
/// and shared postorder syntax tree of endpoint expressions.
pub(super) fn read_real_set(source: &str, context: &mut Context) -> Result<SyntaxSetTree> {
    check_entry(source, context)?;
    let parser = read_tokens_from(source, LexMode::Core, SyntaxStep::SetStart(1), context)?;
    let whole = SyntaxRange::new(0, source.len());
    match parser.set_shape {
        Some(shape) => Ok(SyntaxSetTree {
            shape,
            tree: SyntaxTree {
                nodes: parser.nodes,
            },
        }),
        None => Err(internal(whole)),
    }
}

/// Reads `source` as an embedded number field (`field_input`) into its parsed
/// `field(p, k)` node and shared postorder syntax tree.
pub(super) fn read_number_field(source: &str, context: &mut Context) -> Result<SyntaxFieldTree> {
    check_entry(source, context)?;
    let parser = read_tokens_from(source, LexMode::Core, SyntaxStep::FieldStart(1), context)?;
    let whole = SyntaxRange::new(0, source.len());
    match parser.field_node {
        Some(field) => Ok(SyntaxFieldTree {
            field,
            tree: SyntaxTree {
                nodes: parser.nodes,
            },
        }),
        None => Err(internal(whole)),
    }
}

/// Reads `source` as a self-contained number-field element (`element_input`)
/// into its parsed `field_element(field(p, k), e)` node and shared postorder
/// syntax tree.
pub(super) fn read_field_element(
    source: &str,
    context: &mut Context,
) -> Result<SyntaxFieldElementTree> {
    check_entry(source, context)?;
    let parser = read_tokens_from(source, LexMode::Core, SyntaxStep::ElementStart(1), context)?;
    let whole = SyntaxRange::new(0, source.len());
    match parser.element_node {
        Some(element) => Ok(SyntaxFieldElementTree {
            element,
            tree: SyntaxTree {
                nodes: parser.nodes,
            },
        }),
        None => Err(internal(whole)),
    }
}

/// Reads `source` as a literal (`literal_input`) into its syntax tree, whose
/// nodes are those of an expression and, for the truth values, strings and
/// collections in it, literals.
pub(super) fn read_literal(source: &str, context: &mut Context) -> Result<SyntaxTree> {
    read_literal_with_calls(source, None, context)
}

/// Reads `source` as a literal (`literal_input`), optionally recognizing calls
/// of the user functions of `calls`, into its syntax tree. With no table or an
/// empty one, it is read as [`read_literal`] does.
pub(super) fn read_literal_with_calls(
    source: &str,
    calls: Option<&UserCallTable>,
    context: &mut Context,
) -> Result<SyntaxTree> {
    check_entry(source, context)?;
    let parser = read_tokens_with(
        source,
        LexMode::Extended,
        SyntaxStep::Operand(1),
        calls,
        context,
    )?;
    Ok(SyntaxTree {
        nodes: parser.nodes,
    })
}

/// Reads `source` as a value expression (`input`) that may call the user
/// functions of `calls` into its syntax tree. With an empty table, it is read
/// as [`read`] does.
pub(super) fn read_with_calls(
    source: &str,
    calls: &UserCallTable,
    context: &mut Context,
) -> Result<SyntaxTree> {
    check_entry(source, context)?;
    let initial = SyntaxStep::Operand(1);
    let parser = read_tokens_with(source, LexMode::Core, initial, Some(calls), context)?;
    Ok(SyntaxTree {
        nodes: parser.nodes,
    })
}

/// Reads `source` as a user function (`fn_input`), a program
/// (`program_input`) or a call form (`call_input`), as the step `initial`
/// begins it, which may call the functions of `calls`, into its syntax tree.
pub(super) fn read_program(
    source: &str,
    initial: SyntaxProgramStep,
    calls: &UserCallTable,
    context: &mut Context,
) -> Result<SyntaxProgramTree> {
    check_entry(source, context)?;
    let initial = SyntaxStep::Program(initial);
    let parser = read_tokens_with(source, LexMode::Extended, initial, Some(calls), context)?;
    Ok(SyntaxProgramTree {
        nodes: parser.program,
        expressions: SyntaxTree {
            nodes: parser.nodes,
        },
    })
}

/// Checks `max_input_bytes` and level 1 against `max_depth` before reading
/// any byte of `source`.
fn check_entry(source: &str, context: &Context) -> Result<()> {
    let whole = SyntaxRange::new(0, source.len());
    context.check_at(LimitField::InputBytes, source.len() as u64, whole.span())?;
    context.check_at(LimitField::Depth, 1, whole.span())?;
    Ok(())
}

/// Reads the tokens of `mode` from `source` starting at `initial`, until the
/// input is complete, for a start symbol that calls no user function.
fn read_tokens_from(
    source: &str,
    mode: LexMode,
    initial: SyntaxStep,
    context: &mut Context,
) -> Result<SyntaxParser<'static>> {
    read_tokens_with(source, mode, initial, None, context)
}

/// Reads the tokens of `mode` from `source` starting at `initial`, until the
/// input is complete, with the user functions of `table`.
fn read_tokens_with<'t>(
    source: &str,
    mode: LexMode,
    initial: SyntaxStep,
    table: Option<&'t UserCallTable>,
    context: &mut Context,
) -> Result<SyntaxParser<'t>> {
    let mut parser = SyntaxParser {
        mode,
        position: 0,
        literals: matches!(mode, LexMode::Extended),
        calls: SyntaxCalls::new(table),
        nodes: Vec::new(),
        program: Vec::new(),
        frames: Vec::new(),
        count: 0,
        binding_name: None,
        binding_range: None,
        set_shape: None,
        field_node: None,
        element_node: None,
    };
    let mut step = initial;
    while let Some(next) = advance(source, &mut parser, step, context)? {
        step = next;
    }
    Ok(parser)
}

/// Reads the comma-separated facts of `scope_input` into one [`SyntaxFact`] for
/// each of their properties.
fn read_scope_facts(source: &str, context: &mut Context) -> Result<Vec<SyntaxFact>> {
    let mut position = 0;
    let mut facts = Vec::new();
    let mut more = true;
    while more {
        more = read_one_fact(source, &mut position, &mut facts, context)?;
    }
    Ok(facts)
}

/// Reads one fact, `identifier :` and its properties with `&` between them, and
/// the `,` or end of input after it, and adds each property to `facts`; returns
/// whether another fact follows.
fn read_one_fact(
    source: &str,
    position: &mut usize,
    facts: &mut Vec<SyntaxFact>,
    context: &mut Context,
) -> Result<bool> {
    let sym_tok = next_token(source, position, LexMode::Scope, context)?;
    if !matches!(sym_tok.kind, SyntaxTokenKind::Identifier) {
        return Err(syntax(sym_tok.range, "expected a symbol name"));
    }
    let sym_name = text_at(source, sym_tok.range)?;
    if is_reserved(sym_name.as_bytes()) {
        return Err(reserved_symbol(sym_tok.range));
    }
    let colon_tok = next_token(source, position, LexMode::Scope, context)?;
    if !matches!(colon_tok.kind, SyntaxTokenKind::Colon) {
        return Err(syntax(colon_tok.range, "expected `:`"));
    }
    let mut has_next = false;
    let mut more = true;
    while more {
        let fact = read_property(source, position, sym_tok.range, facts.len(), context)?;
        facts.push(fact);
        let sep_tok = next_token(source, position, LexMode::Scope, context)?;
        match sep_tok.kind {
            SyntaxTokenKind::Ampersand => {}
            SyntaxTokenKind::Comma => {
                has_next = true;
                more = false;
            }
            SyntaxTokenKind::End => more = false,
            _ => {
                return Err(syntax(
                    sep_tok.range,
                    "expected `,` or the end of the input",
                ));
            }
        }
    }
    Ok(has_next)
}

/// Reads one property of the symbol at `name`, with the `!` in front of it if
/// it has one, and completes its syntax node, which `count` nodes precede.
fn read_property(
    source: &str,
    position: &mut usize,
    name: SyntaxRange,
    count: usize,
    context: &mut Context,
) -> Result<SyntaxFact> {
    let mut prop_tok = next_token(source, position, LexMode::Scope, context)?;
    let holds = !matches!(prop_tok.kind, SyntaxTokenKind::Bang);
    if !holds {
        prop_tok = next_token(source, position, LexMode::Scope, context)?;
    }
    if !matches!(prop_tok.kind, SyntaxTokenKind::Identifier) {
        return Err(syntax(prop_tok.range, "expected a property name"));
    }
    let prop_text = text_at(source, prop_tok.range)?;
    let property = match prop_text.parse::<Property>() {
        Ok(property) => property,
        Err(_) => return Err(syntax(prop_tok.range, "unknown assumption property")),
    };
    let range = name.through(prop_tok.range);
    let nodes = (count as u64).saturating_add(1);
    context.check_storage_at(Storage::new(nodes, 0), LimitScope::Value, range.span())?;
    context.charge_at(NODE_CHARGE, range.span())?;
    Ok(SyntaxFact {
        name,
        property,
        holds,
        range,
    })
}

/// Takes one step, and returns the next one, or `None` when the input is
/// complete and its root is the last node.
fn advance(
    source: &str,
    parser: &mut SyntaxParser,
    step: SyntaxStep,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    match step {
        SyntaxStep::Operand(level) => {
            let token = parser.token(source, context)?;
            let next = operand(source, parser, token, level, context)?;
            Ok(Some(next))
        }
        SyntaxStep::Operator(part) => {
            let token = parser.token(source, context)?;
            follow(source, parser, part, token, context)
        }
        SyntaxStep::Follow(part, token) => follow(source, parser, part, token, context),
        SyntaxStep::Condition(level) => {
            let token = parser.token(source, context)?;
            let next = condition_start(source, parser, token, level, context)?;
            Ok(Some(next))
        }
        SyntaxStep::CondOperator(part) => {
            let token = parser.token(source, context)?;
            cond_follow(source, parser, part, token, context)
        }
        SyntaxStep::CondFollow(part, token) => cond_follow(source, parser, part, token, context),
        SyntaxStep::CallArg(first) => {
            let next = call_arg(source, parser, first, context)?;
            Ok(Some(next))
        }
        SyntaxStep::CollectionElement => {
            let next = collection_element(source, parser, context)?;
            Ok(Some(next))
        }
        SyntaxStep::BindingStart(level) => {
            let token = parser.token(source, context)?;
            let next = start_binding(source, parser, token, level, true, context)?;
            Ok(Some(next))
        }
        SyntaxStep::SetStart(level) => {
            let token = parser.token(source, context)?;
            set_start(source, parser, token, level, context)
        }
        SyntaxStep::SetUnionItem(first) => set_union_item(source, parser, first, context),
        SyntaxStep::SetIntervalDone(interval) => {
            set_interval_done(source, parser, interval, context)
        }
        SyntaxStep::FieldStart(level) => {
            let token = parser.token(source, context)?;
            let next = field_start(source, parser, token, level, context)?;
            Ok(Some(next))
        }
        SyntaxStep::FieldDone(field_node) => field_done(source, parser, field_node, context),
        SyntaxStep::ElementStart(level) => {
            let token = parser.token(source, context)?;
            let next = element_start(source, parser, token, level, context)?;
            Ok(Some(next))
        }
        SyntaxStep::ElementDone(element_node) => {
            element_done(source, parser, element_node, context)
        }
        SyntaxStep::Program(step) => program_step(source, parser, step, context),
    }
}

/// Starts reading `field(polynomial, index)` at `level` from its first token `token`.
fn field_start(
    source: &str,
    parser: &mut SyntaxParser,
    token: SyntaxToken,
    level: u64,
    context: &mut Context,
) -> Result<SyntaxStep> {
    if !matches!(token.kind, SyntaxTokenKind::Identifier) {
        return Err(syntax(token.range, "expected `field`"));
    }
    let name = text_at(source, token.range)?;
    if name != "field" {
        return Err(syntax(token.range, "expected `field`"));
    }
    let open = parser.token(source, context)?;
    if !matches!(open.kind, SyntaxTokenKind::Open) {
        return Err(syntax(open.range, "expected `(` after `field`"));
    }
    open_call(
        parser,
        SyntaxCallKind::Field,
        token.range,
        open.range,
        level,
        context,
    )
}

/// Finishes a `field(p, k)` call, either recording it as the top-level
/// `field_input` or attaching it as argument 0 of an enclosing `field_element(...)`.
fn field_done(
    source: &str,
    parser: &mut SyntaxParser,
    field_node: SyntaxFieldNode,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    match parser.frames.pop() {
        None => {
            parser.field_node = Some(field_node);
            let end = parser.token(source, context)?;
            if !matches!(end.kind, SyntaxTokenKind::End) {
                return Err(syntax(end.range, "expected the end of the input"));
            }
            Ok(None)
        }
        Some(SyntaxFrame::Call(mut call)) if matches!(call.kind, SyntaxCallKind::FieldElement) => {
            call.field = Some(field_node);
            call.count = call.count.saturating_add(1);
            let next = parser.token(source, context)?;
            match next.kind {
                SyntaxTokenKind::Comma => {
                    parser.frames.push(SyntaxFrame::Call(call));
                    Ok(Some(SyntaxStep::CallArg(false)))
                }
                SyntaxTokenKind::Close => {
                    let step = finish_call(source, parser, call, next, context)?;
                    Ok(Some(step))
                }
                _ => Err(syntax(next.range, "expected `,` or `)`")),
            }
        }
        Some(_) => Err(internal(field_node.range)),
    }
}

/// Starts reading `field_element(field(p, k), e)` at `level` from its first token `token`.
fn element_start(
    source: &str,
    parser: &mut SyntaxParser,
    token: SyntaxToken,
    level: u64,
    context: &mut Context,
) -> Result<SyntaxStep> {
    if !matches!(token.kind, SyntaxTokenKind::Identifier) {
        return Err(syntax(token.range, "expected `field_element`"));
    }
    let name = text_at(source, token.range)?;
    if name != "field_element" {
        return Err(syntax(token.range, "expected `field_element`"));
    }
    let open = parser.token(source, context)?;
    if !matches!(open.kind, SyntaxTokenKind::Open) {
        return Err(syntax(open.range, "expected `(` after `field_element`"));
    }
    open_call(
        parser,
        SyntaxCallKind::FieldElement,
        token.range,
        open.range,
        level,
        context,
    )
}

/// Finishes a top-level `field_element(field(p, k), e)` input.
fn element_done(
    source: &str,
    parser: &mut SyntaxParser,
    element_node: SyntaxFieldElementNode,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    if !parser.frames.is_empty() {
        return Err(internal(element_node.range));
    }
    parser.element_node = Some(element_node);
    let end = parser.token(source, context)?;
    if !matches!(end.kind, SyntaxTokenKind::End) {
        return Err(syntax(end.range, "expected the end of the input"));
    }
    Ok(None)
}

/// The interval constructor kind of `name` in `set_input`, if any.
fn interval_kind(name: &str) -> Option<SyntaxIntervalKind> {
    match name {
        "Icc" => Some(SyntaxIntervalKind::Icc),
        "Ico" => Some(SyntaxIntervalKind::Ico),
        "Ioc" => Some(SyntaxIntervalKind::Ioc),
        "Ioo" => Some(SyntaxIntervalKind::Ioo),
        "Ici" => Some(SyntaxIntervalKind::Ici),
        "Iic" => Some(SyntaxIntervalKind::Iic),
        "Ioi" => Some(SyntaxIntervalKind::Ioi),
        "Iio" => Some(SyntaxIntervalKind::Iio),
        _ => None,
    }
}

/// Starts reading `set_input` at `level` from its first token `token`.
fn set_start(
    source: &str,
    parser: &mut SyntaxParser,
    token: SyntaxToken,
    level: u64,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    if !matches!(token.kind, SyntaxTokenKind::Identifier) {
        return Err(syntax(
            token.range,
            "expected a set or interval constructor",
        ));
    }
    let name = text_at(source, token.range)?;
    match name {
        "reals" => {
            let open = parser.token(source, context)?;
            if !matches!(open.kind, SyntaxTokenKind::Open) {
                return Err(syntax(open.range, "expected `(` after `reals`"));
            }
            let _ = deeper(level, open.range, context)?;
            let close = parser.token(source, context)?;
            if !matches!(close.kind, SyntaxTokenKind::Close) {
                if matches!(close.kind, SyntaxTokenKind::End) {
                    return Err(syntax(close.range, "expected `)`"));
                }
                return Err(syntax(close.range, "`reals` takes no arguments"));
            }
            let whole = token.range.through(close.range);
            parser.complete(whole, context)?;
            parser.set_shape = Some(SyntaxSetShape::Reals { range: whole });
            let end = parser.token(source, context)?;
            if !matches!(end.kind, SyntaxTokenKind::End) {
                return Err(syntax(end.range, "expected the end of the input"));
            }
            Ok(None)
        }
        "union" => {
            let open = parser.token(source, context)?;
            if !matches!(open.kind, SyntaxTokenKind::Open) {
                return Err(syntax(open.range, "expected `(` after `union`"));
            }
            let item_level = deeper(level, open.range, context)?;
            parser.frames.push(SyntaxFrame::SetUnion {
                head: token.range,
                item_level,
                intervals: Vec::new(),
            });
            Ok(Some(SyntaxStep::SetUnionItem(true)))
        }
        _ => match interval_kind(name) {
            Some(kind) => {
                let open = parser.token(source, context)?;
                if !matches!(open.kind, SyntaxTokenKind::Open) {
                    return Err(syntax(
                        open.range,
                        "expected `(` after interval constructor",
                    ));
                }
                let next = open_call(
                    parser,
                    SyntaxCallKind::Interval(kind),
                    token.range,
                    open.range,
                    level,
                    context,
                )?;
                Ok(Some(next))
            }
            None => Err(syntax(token.range, "unknown set or interval constructor")),
        },
    }
}

/// Reads the next interval item (or empty closing `)`) inside `union(...)`.
fn set_union_item(
    source: &str,
    parser: &mut SyntaxParser,
    first: bool,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    let token = parser.token(source, context)?;
    if matches!(token.kind, SyntaxTokenKind::Close) {
        if !first {
            return Err(syntax(token.range, "unexpected trailing comma before `)`"));
        }
        let (head, intervals) = match parser.frames.pop() {
            Some(SyntaxFrame::SetUnion {
                head, intervals, ..
            }) => (head, intervals),
            _ => return Err(internal(token.range)),
        };
        let whole = head.through(token.range);
        parser.complete(whole, context)?;
        parser.set_shape = Some(SyntaxSetShape::Union {
            intervals,
            range: whole,
        });
        let end = parser.token(source, context)?;
        if !matches!(end.kind, SyntaxTokenKind::End) {
            return Err(syntax(end.range, "expected the end of the input"));
        }
        return Ok(None);
    }
    if !matches!(token.kind, SyntaxTokenKind::Identifier) {
        return Err(syntax(token.range, "expected an interval constructor"));
    }
    let name = text_at(source, token.range)?;
    let kind = match interval_kind(name) {
        Some(kind) => kind,
        None => {
            return Err(syntax(
                token.range,
                "expected an interval constructor inside `union`",
            ));
        }
    };
    let open = parser.token(source, context)?;
    if !matches!(open.kind, SyntaxTokenKind::Open) {
        return Err(syntax(
            open.range,
            "expected `(` after interval constructor",
        ));
    }
    let item_level = match parser.frames.last() {
        Some(SyntaxFrame::SetUnion { item_level, .. }) => *item_level,
        _ => return Err(internal(token.range)),
    };
    let next = open_call(
        parser,
        SyntaxCallKind::Interval(kind),
        token.range,
        open.range,
        item_level,
        context,
    )?;
    Ok(Some(next))
}

/// Finishes an interval constructor call, either recording it as the whole
/// `set_input` or appending it to an enclosing `union(...)`.
fn set_interval_done(
    source: &str,
    parser: &mut SyntaxParser,
    interval: SyntaxIntervalNode,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    match parser.frames.pop() {
        None => {
            parser.set_shape = Some(SyntaxSetShape::Interval(interval));
            let end = parser.token(source, context)?;
            if !matches!(end.kind, SyntaxTokenKind::End) {
                return Err(syntax(end.range, "expected the end of the input"));
            }
            Ok(None)
        }
        Some(SyntaxFrame::SetUnion {
            head,
            item_level,
            mut intervals,
        }) => {
            intervals.push(interval);
            let next = parser.token(source, context)?;
            match next.kind {
                SyntaxTokenKind::Comma => {
                    parser.frames.push(SyntaxFrame::SetUnion {
                        head,
                        item_level,
                        intervals,
                    });
                    Ok(Some(SyntaxStep::SetUnionItem(false)))
                }
                SyntaxTokenKind::Close => {
                    let whole = head.through(next.range);
                    parser.complete(whole, context)?;
                    parser.set_shape = Some(SyntaxSetShape::Union {
                        intervals,
                        range: whole,
                    });
                    let end = parser.token(source, context)?;
                    if !matches!(end.kind, SyntaxTokenKind::End) {
                        return Err(syntax(end.range, "expected the end of the input"));
                    }
                    Ok(None)
                }
                _ => Err(syntax(next.range, "expected `,` or `)`")),
            }
        }
        Some(_) => Err(internal(interval.range)),
    }
}

/// Starts the value operand that `token` begins, at `level`.
fn operand(
    source: &str,
    parser: &mut SyntaxParser,
    token: SyntaxToken,
    level: u64,
    context: &mut Context,
) -> Result<SyntaxStep> {
    match token.kind {
        SyntaxTokenKind::Minus => {
            let inner = deeper(level, token.range, context)?;
            parser.frames.push(SyntaxFrame::Negate {
                start: token.range.start,
                level,
            });
            Ok(SyntaxStep::Operand(inner))
        }
        SyntaxTokenKind::Open if !parser.literals => {
            let inner = deeper(level, token.range, context)?;
            parser.frames.push(SyntaxFrame::Group {
                open: token.range.start,
                level,
            });
            Ok(SyntaxStep::Operand(inner))
        }
        SyntaxTokenKind::Open | SyntaxTokenKind::OpenBracket | SyntaxTokenKind::OpenBrace
            if parser.literals =>
        {
            open_collection(parser, token, level, context)
        }
        SyntaxTokenKind::Text if parser.literals => {
            let text = string_text(source, token.range)?;
            let shape = SyntaxShape::Literal(SyntaxLiteral::Text(text));
            let part = parser.node(shape, token.range, level, context)?;
            Ok(SyntaxStep::Operator(part))
        }
        SyntaxTokenKind::Number => {
            let text = text_at(source, token.range)?;
            let value = Rational::literal_at(text, token.range.start, context)?;
            let part = parser.node(SyntaxShape::Number(value), token.range, level, context)?;
            Ok(SyntaxStep::Operator(part))
        }
        SyntaxTokenKind::Identifier => identifier(source, parser, token, level, context),
        _ => Err(syntax(token.range, operand_starts(parser.literals))),
    }
}

/// The message of the error of a token that starts no operand, where
/// `literals` says whether an operand may be a string or a collection.
const fn operand_starts(literals: bool) -> &'static str {
    if literals {
        "expected a number, an identifier, a string, `-`, `(`, `[` or `{`"
    } else {
        "expected a number, an identifier, `-` or `(`"
    }
}

/// Reads an identifier `token` in value position at `level`.
fn identifier(
    source: &str,
    parser: &mut SyntaxParser,
    token: SyntaxToken,
    level: u64,
    context: &mut Context,
) -> Result<SyntaxStep> {
    let name = text_at(source, token.range)?;
    let next = parser.token(source, context)?;
    if matches!(next.kind, SyntaxTokenKind::Open) {
        let head = match value_head(parser, name) {
            Some(head) => head,
            None => return Err(syntax(token.range, "unknown function")),
        };
        return open_head(parser, head, token.range, next.range, level, context);
    }
    let shape = identifier_shape(name, parser.literals);
    let part = parser.node(shape, token.range, level, context)?;
    Ok(SyntaxStep::Follow(part, next))
}

/// Starts a condition at `level` from its first token `token`.
fn condition_start(
    source: &str,
    parser: &mut SyntaxParser,
    token: SyntaxToken,
    level: u64,
    context: &mut Context,
) -> Result<SyntaxStep> {
    match token.kind {
        SyntaxTokenKind::Identifier => condition_identifier(source, parser, token, level, context),
        SyntaxTokenKind::Number
        | SyntaxTokenKind::Minus
        | SyntaxTokenKind::Open
        | SyntaxTokenKind::OpenBracket
        | SyntaxTokenKind::OpenBrace
        | SyntaxTokenKind::Text => {
            parser.frames.push(SyntaxFrame::ComparisonLeft { level });
            operand(source, parser, token, level, context)
        }
        _ => Err(syntax(
            token.range,
            "expected a condition or the left side of a comparison",
        )),
    }
}

/// Reads an identifier `token` at the start of a condition at `level`, with
/// two-token lookahead to distinguish truth literals, condition heads, value
/// calls on the left of a comparison, and bare identifiers on the left of a
/// comparison.
fn condition_identifier(
    source: &str,
    parser: &mut SyntaxParser,
    token: SyntaxToken,
    level: u64,
    context: &mut Context,
) -> Result<SyntaxStep> {
    let name = text_at(source, token.range)?;
    let next = parser.token(source, context)?;
    if name == "true" || name == "false" {
        if matches!(next.kind, SyntaxTokenKind::Open) {
            return Err(syntax(token.range, "unknown condition head"));
        }
        let part = parser.node(
            SyntaxShape::Truth(name == "true"),
            token.range,
            level,
            context,
        )?;
        return Ok(SyntaxStep::CondFollow(part, next));
    }
    if matches!(next.kind, SyntaxTokenKind::Open) {
        return condition_call(parser, name, token.range, next.range, level, context);
    }
    parser.frames.push(SyntaxFrame::ComparisonLeft { level });
    let shape = identifier_shape(name, parser.literals);
    let part = parser.node(shape, token.range, level, context)?;
    Ok(SyntaxStep::Follow(part, next))
}

/// Resolves an identifier followed by `(` at the start of a condition: first
/// the heads of conditions, then those of value calls.
fn condition_call(
    parser: &mut SyntaxParser,
    name: &str,
    head: SyntaxRange,
    open: SyntaxRange,
    level: u64,
    context: &mut Context,
) -> Result<SyntaxStep> {
    if let Some(kind) = condition_call_kind(name, head) {
        return open_call(parser, kind, head, open, level, context);
    }
    if let Some(found) = value_head(parser, name) {
        parser.frames.push(SyntaxFrame::ComparisonLeft { level });
        return open_head(parser, found, head, open, level, context);
    }
    if name.starts_with("is_") {
        return Err(syntax(head, "unknown property predicate"));
    }
    Err(syntax(head, "unknown function or condition head"))
}

/// The call kind of `name`, over the range `head`, as the head of a condition:
/// a connective, `defined` or one of the property predicates.
fn condition_call_kind(name: &str, head: SyntaxRange) -> Option<SyntaxCallKind> {
    match name {
        "not" => Some(SyntaxCallKind::Not),
        "and" => Some(SyntaxCallKind::And),
        "or" => Some(SyntaxCallKind::Or),
        "defined" => Some(SyntaxCallKind::Defined),
        _ => match name.strip_prefix("is_") {
            Some(suffix) if suffix.parse::<Property>().is_ok() => {
                let property = SyntaxRange::new(head.start.saturating_add(3), head.end);
                Some(SyntaxCallKind::Predicate(property))
            }
            _ => None,
        },
    }
}

/// What the head `name` of a call in value position opens, or `None` for an
/// unknown head. Every head in value position is looked up here: first the
/// built-in calls, then, where an operand may be a collection, the
/// constructors of the collection literals, and last the user functions of the
/// table of the input that no local name hides. A built-in name is never
/// looked up in the table, whether it is a head here or not.
fn value_head(parser: &SyntaxParser, name: &str) -> Option<SyntaxHead> {
    if let Some(kind) = value_call_kind(name) {
        return Some(SyntaxHead::Call(kind));
    }
    match (constructor_kind(name), parser.calls.arity(name)) {
        (Some(kind), _) if parser.literals => Some(SyntaxHead::Collection(kind)),
        (_, Some(arity)) if !is_built_in(name) => {
            Some(SyntaxHead::Call(SyntaxCallKind::User(arity)))
        }
        _ => None,
    }
}

/// Whether `name` has a meaning of its own in the grammar, so that it names no
/// user function: a reserved name, a function of the registry, a special form,
/// an algebraic number, the constructor of a collection, the head of a
/// condition or a truth value.
pub(crate) fn is_built_in(name: &str) -> bool {
    is_reserved(name.as_bytes())
        || value_call_kind(name).is_some()
        || constructor_kind(name).is_some()
        || condition_call_kind(name, SyntaxRange::new(0, name.len())).is_some()
        || name == "true"
        || name == "false"
}

/// Opens the call or the collection literal of `found` after its `head` and
/// `open`, its `(`.
fn open_head(
    parser: &mut SyntaxParser,
    found: SyntaxHead,
    head: SyntaxRange,
    open: SyntaxRange,
    level: u64,
    context: &mut Context,
) -> Result<SyntaxStep> {
    match found {
        SyntaxHead::Call(kind) => open_call(parser, kind, head, open, level, context),
        SyntaxHead::Collection(kind) => open_constructor(parser, kind, head, open, level, context),
    }
}

/// The call kind of `name` in value position, querying the function registry
/// for registered functions and recognizing the three special forms and the
/// algebraic literals `root(p, k)` and `croot(p, k)`.
fn value_call_kind(name: &str) -> Option<SyntaxCallKind> {
    if let Some(id) = registry::lookup(name.as_bytes()) {
        let arity = registry::record(id).arity;
        return Some(SyntaxCallKind::Registered(arity));
    }
    match name {
        "piecewise" => Some(SyntaxCallKind::Piecewise),
        "derivative" => Some(SyntaxCallKind::Derivative),
        "substitute" => Some(SyntaxCallKind::Substitute),
        "root" => Some(SyntaxCallKind::RealRoot),
        "croot" => Some(SyntaxCallKind::ComplexRoot),
        _ => None,
    }
}

/// The leaf shape of a bare identifier (not followed by `(`) in value position;
/// `true` and `false` are truth values only where `literals` says that an
/// operand may be a literal.
fn identifier_shape(name: &str, literals: bool) -> SyntaxShape {
    match (name, literals) {
        ("pi" | "i", _) => SyntaxShape::Constant,
        ("undefined", _) => SyntaxShape::Undefined,
        ("true", true) => SyntaxShape::Literal(SyntaxLiteral::Truth(true)),
        ("false", true) => SyntaxShape::Literal(SyntaxLiteral::Truth(false)),
        _ => SyntaxShape::Symbol,
    }
}

/// Opens a call frame after its head and `(`, checking `max_depth` for its
/// arguments.
fn open_call(
    parser: &mut SyntaxParser,
    kind: SyntaxCallKind,
    head: SyntaxRange,
    open: SyntaxRange,
    level: u64,
    context: &mut Context,
) -> Result<SyntaxStep> {
    let arg_level = deeper(level, open, context)?;
    parser.frames.push(SyntaxFrame::Call(SyntaxCall {
        kind,
        head,
        level,
        arg_level,
        args: Vec::new(),
        arg_ranges: Vec::new(),
        variable: None,
        bindings: Vec::new(),
        field: None,
        count: 0,
    }));
    Ok(SyntaxStep::CallArg(true))
}

/// Reads the next argument of the call frame on top of `parser.frames`.
fn call_arg(
    source: &str,
    parser: &mut SyntaxParser,
    first: bool,
    context: &mut Context,
) -> Result<SyntaxStep> {
    let (kind, head, arg_level, count) = match parser.frames.last() {
        Some(SyntaxFrame::Call(call)) => (call.kind, call.head, call.arg_level, call.count),
        _ => return Err(internal(SyntaxRange::new(parser.position, parser.position))),
    };
    let token = parser.token(source, context)?;
    if first && matches!(token.kind, SyntaxTokenKind::Close) {
        // Only a user function may have no parameters.
        return match (kind, parser.frames.pop()) {
            (SyntaxCallKind::User(_), Some(SyntaxFrame::Call(call))) => {
                finish_call(source, parser, call, token, context)
            }
            _ => Err(syntax(
                head.through(token.range),
                "a call requires at least one argument",
            )),
        };
    }
    match arg_role(kind, count) {
        SyntaxArgRole::Value => operand(source, parser, token, arg_level, context),
        SyntaxArgRole::Condition => condition_start(source, parser, token, arg_level, context),
        SyntaxArgRole::Variable => call_variable_arg(source, parser, token, context),
        SyntaxArgRole::Binding => start_binding(source, parser, token, arg_level, false, context),
        SyntaxArgRole::Field => field_start(source, parser, token, arg_level, context),
    }
}

/// The expected role of argument `index` of a call of `kind`.
const fn arg_role(kind: SyntaxCallKind, index: usize) -> SyntaxArgRole {
    match kind {
        SyntaxCallKind::Registered(_)
        | SyntaxCallKind::User(_)
        | SyntaxCallKind::RealRoot
        | SyntaxCallKind::ComplexRoot
        | SyntaxCallKind::Defined
        | SyntaxCallKind::Predicate(_)
        | SyntaxCallKind::Interval(_)
        | SyntaxCallKind::Field => SyntaxArgRole::Value,
        SyntaxCallKind::FieldElement => {
            if index == 0 {
                SyntaxArgRole::Field
            } else {
                SyntaxArgRole::Value
            }
        }
        SyntaxCallKind::Piecewise => {
            if index == 0 {
                SyntaxArgRole::Condition
            } else {
                SyntaxArgRole::Value
            }
        }
        SyntaxCallKind::Derivative => {
            if index == 1 {
                SyntaxArgRole::Variable
            } else {
                SyntaxArgRole::Value
            }
        }
        SyntaxCallKind::Substitute => {
            if index == 0 {
                SyntaxArgRole::Value
            } else {
                SyntaxArgRole::Binding
            }
        }
        SyntaxCallKind::Not | SyntaxCallKind::And | SyntaxCallKind::Or => SyntaxArgRole::Condition,
    }
}

/// Reads a bare variable argument (`derivative` argument 1) from `token` and
/// advances past its separator `,` or `)`.
fn call_variable_arg(
    source: &str,
    parser: &mut SyntaxParser,
    token: SyntaxToken,
    context: &mut Context,
) -> Result<SyntaxStep> {
    if !matches!(token.kind, SyntaxTokenKind::Identifier) {
        return Err(syntax(token.range, "expected a symbol name"));
    }
    let name = text_at(source, token.range)?;
    if is_reserved(name.as_bytes()) {
        return Err(reserved_symbol(token.range));
    }
    parser.complete(token.range, context)?;
    let mut call = match parser.frames.pop() {
        Some(SyntaxFrame::Call(call)) => call,
        _ => return Err(internal(token.range)),
    };
    call.variable = Some(token.range);
    call.count = call.count.saturating_add(1);
    let next = parser.token(source, context)?;
    match next.kind {
        SyntaxTokenKind::Comma => {
            parser.frames.push(SyntaxFrame::Call(call));
            Ok(SyntaxStep::CallArg(false))
        }
        SyntaxTokenKind::Close => finish_call(source, parser, call, next, context),
        _ => Err(syntax(next.range, "expected `,` or `)`")),
    }
}

/// Starts a binding `identifier = expression` at `level` from its first token.
fn start_binding(
    source: &str,
    parser: &mut SyntaxParser,
    token: SyntaxToken,
    level: u64,
    top_level: bool,
    context: &mut Context,
) -> Result<SyntaxStep> {
    if !matches!(token.kind, SyntaxTokenKind::Identifier) {
        return Err(syntax(token.range, "expected a symbol name"));
    }
    let name = text_at(source, token.range)?;
    if is_reserved(name.as_bytes()) {
        return Err(reserved_symbol(token.range));
    }
    parser.complete(token.range, context)?;
    let eq = parser.token(source, context)?;
    if !matches!(eq.kind, SyntaxTokenKind::Assign) {
        return Err(syntax(eq.range, "expected `=`"));
    }
    let inner = deeper(level, eq.range, context)?;
    if top_level {
        parser.binding_name = Some(token.range);
    }
    parser.frames.push(SyntaxFrame::Binding {
        name: token.range,
        level,
    });
    Ok(SyntaxStep::Operand(inner))
}

/// Completes a call at its closing `)`, checking its arity (and binding
/// uniqueness for `substitute`) before emitting its node.
fn finish_call(
    source: &str,
    parser: &mut SyntaxParser,
    call: SyntaxCall,
    close_token: SyntaxToken,
    context: &mut Context,
) -> Result<SyntaxStep> {
    let whole = call.head.through(close_token.range);
    match call.kind {
        SyntaxCallKind::Registered(arity) => {
            if call.count != arity || call.args.len() != arity {
                return Err(syntax(whole, "wrong number of arguments"));
            }
            let shape = SyntaxShape::Call {
                head: call.head,
                arguments: call.args,
            };
            let part = parser.node(shape, whole, call.level, context)?;
            Ok(SyntaxStep::Operator(part))
        }
        SyntaxCallKind::User(arity) => {
            if call.count != arity || call.args.len() != arity {
                return Err(syntax(whole, "wrong number of arguments"));
            }
            let shape = SyntaxShape::UserCall {
                head: call.head,
                arguments: call.args,
            };
            let part = parser.node(shape, whole, call.level, context)?;
            Ok(SyntaxStep::Operator(part))
        }
        SyntaxCallKind::Piecewise => {
            if call.count != 3 || call.args.len() != 3 {
                return Err(syntax(whole, "`piecewise` requires three arguments"));
            }
            let shape = SyntaxShape::Piecewise {
                condition: call.args[0],
                then_branch: call.args[1],
                else_branch: call.args[2],
            };
            let part = parser.node(shape, whole, call.level, context)?;
            Ok(SyntaxStep::Operator(part))
        }
        SyntaxCallKind::Derivative => {
            if call.count != 3 || call.args.len() != 2 {
                return Err(syntax(whole, "`derivative` requires three arguments"));
            }
            let variable = match call.variable {
                Some(variable) => variable,
                None => return Err(internal(whole)),
            };
            let shape = SyntaxShape::Derivative {
                expr: call.args[0],
                variable,
                order: call.args[1],
            };
            let part = parser.node(shape, whole, call.level, context)?;
            Ok(SyntaxStep::Operator(part))
        }
        SyntaxCallKind::Substitute => {
            if call.count < 2 || call.args.len() != 1 || call.bindings.is_empty() {
                return Err(syntax(
                    whole,
                    "`substitute` requires a target and at least one binding",
                ));
            }
            check_unique_bindings(source, &call.bindings, context)?;
            let shape = SyntaxShape::Substitute {
                target: call.args[0],
                bindings: call.bindings,
            };
            let part = parser.node(shape, whole, call.level, context)?;
            Ok(SyntaxStep::Operator(part))
        }
        SyntaxCallKind::RealRoot => {
            if call.count != 2 || call.args.len() != 2 {
                return Err(syntax(whole, "`root` requires two arguments"));
            }
            let shape = SyntaxShape::RealRoot {
                polynomial: call.args[0],
                index: call.args[1],
            };
            let part = parser.node(shape, whole, call.level, context)?;
            Ok(SyntaxStep::Operator(part))
        }
        SyntaxCallKind::ComplexRoot => {
            if call.count != 2 || call.args.len() != 2 {
                return Err(syntax(whole, "`croot` requires two arguments"));
            }
            let shape = SyntaxShape::ComplexRoot {
                polynomial: call.args[0],
                index: call.args[1],
            };
            let part = parser.node(shape, whole, call.level, context)?;
            Ok(SyntaxStep::Operator(part))
        }
        SyntaxCallKind::Not => {
            if call.count != 1 || call.args.len() != 1 {
                return Err(syntax(whole, "`not` requires one condition argument"));
            }
            let part = parser.node(SyntaxShape::Not(call.args[0]), whole, call.level, context)?;
            Ok(SyntaxStep::CondOperator(part))
        }
        SyntaxCallKind::And => {
            if call.count < 2 || call.args.len() < 2 {
                return Err(syntax(
                    whole,
                    "`and` requires at least two condition arguments",
                ));
            }
            let part = parser.node(SyntaxShape::And(call.args), whole, call.level, context)?;
            Ok(SyntaxStep::CondOperator(part))
        }
        SyntaxCallKind::Or => {
            if call.count < 2 || call.args.len() < 2 {
                return Err(syntax(
                    whole,
                    "`or` requires at least two condition arguments",
                ));
            }
            let part = parser.node(SyntaxShape::Or(call.args), whole, call.level, context)?;
            Ok(SyntaxStep::CondOperator(part))
        }
        SyntaxCallKind::Defined => {
            if call.count != 1 || call.args.len() != 1 {
                return Err(syntax(whole, "`defined` requires one value argument"));
            }
            let part = parser.node(
                SyntaxShape::Defined(call.args[0]),
                whole,
                call.level,
                context,
            )?;
            Ok(SyntaxStep::CondOperator(part))
        }
        SyntaxCallKind::Predicate(property) => {
            if call.count != 1 || call.args.len() != 1 {
                return Err(syntax(
                    whole,
                    "a property predicate requires one value argument",
                ));
            }
            let shape = SyntaxShape::Predicate {
                property,
                operand: call.args[0],
            };
            let part = parser.node(shape, whole, call.level, context)?;
            Ok(SyntaxStep::CondOperator(part))
        }
        SyntaxCallKind::Interval(kind) => {
            let arity = kind.arity();
            if call.count != arity || call.args.len() != arity || call.arg_ranges.len() != arity {
                return Err(syntax(whole, "wrong number of interval endpoints"));
            }
            parser.complete(whole, context)?;
            let (second, second_range) = if arity == 2 {
                (Some(call.args[1]), Some(call.arg_ranges[1]))
            } else {
                (None, None)
            };
            let interval = SyntaxIntervalNode {
                kind,
                first: call.args[0],
                first_range: call.arg_ranges[0],
                second,
                second_range,
                range: whole,
            };
            Ok(SyntaxStep::SetIntervalDone(interval))
        }
        SyntaxCallKind::Field => {
            if call.count != 2 || call.args.len() != 2 || call.arg_ranges.len() != 2 {
                return Err(syntax(whole, "`field` requires two arguments"));
            }
            parser.complete(whole, context)?;
            let field_node = SyntaxFieldNode {
                polynomial: call.args[0],
                polynomial_range: call.arg_ranges[0],
                index: call.args[1],
                index_range: call.arg_ranges[1],
                range: whole,
            };
            Ok(SyntaxStep::FieldDone(field_node))
        }
        SyntaxCallKind::FieldElement => {
            if call.count != 2 || call.args.len() != 1 || call.arg_ranges.len() != 1 {
                return Err(syntax(whole, "`field_element` requires two arguments"));
            }
            let field = match call.field {
                Some(field) => field,
                None => return Err(internal(whole)),
            };
            parser.complete(whole, context)?;
            let element_node = SyntaxFieldElementNode {
                field,
                expr: call.args[0],
                expr_range: call.arg_ranges[0],
                range: whole,
            };
            Ok(SyntaxStep::ElementDone(element_node))
        }
    }
}

/// Verifies that every binding in `bindings` binds a distinct symbol name,
/// charging one work unit per binding at its name span.
///
/// # Errors
///
/// `Fault(Syntax)` at the span of the first duplicate name in reading order,
/// or the request failures of the charges.
fn check_unique_bindings(
    source: &str,
    bindings: &[SyntaxBindingNode],
    context: &mut Context,
) -> Result<()> {
    let mut seen = BTreeSet::new();
    let mut index = 0;
    while index < bindings.len() {
        insert_unique_binding(source, bindings[index].name, &mut seen, context)?;
        index += 1;
    }
    Ok(())
}

/// Charges one work unit for `name_range` and inserts its text into `seen`.
fn insert_unique_binding<'a>(
    source: &'a str,
    name_range: SyntaxRange,
    seen: &mut BTreeSet<&'a str>,
    context: &mut Context,
) -> Result<()> {
    context.charge_at(NODE_CHARGE, name_range.span())?;
    let name = text_at(source, name_range)?;
    if !seen.insert(name) {
        return Err(syntax(
            name_range,
            "duplicate binding variable in `substitute`",
        ));
    }
    Ok(())
}

/// Applies `token`, the token after the complete value operand `part`.
fn follow(
    source: &str,
    parser: &mut SyntaxParser,
    part: SyntaxPart,
    token: SyntaxToken,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    match token.kind {
        SyntaxTokenKind::Caret => {
            let inner = deeper(part.level, token.range, context)?;
            parser.frames.push(SyntaxFrame::Power { base: part });
            Ok(Some(SyntaxStep::Operand(inner)))
        }
        SyntaxTokenKind::Identifier | SyntaxTokenKind::Semicolon => {
            match awaited(source, &parser.frames, token)? {
                Some(stop) => close(source, parser, part, stop, context),
                None => Err(no_operator(token.range)),
            }
        }
        SyntaxTokenKind::Number
        | SyntaxTokenKind::Open
        | SyntaxTokenKind::OpenBracket
        | SyntaxTokenKind::OpenBrace
        | SyntaxTokenKind::Text
        | SyntaxTokenKind::Assign
        | SyntaxTokenKind::Colon
        | SyntaxTokenKind::Ampersand
        | SyntaxTokenKind::Bang
        | SyntaxTokenKind::Define => Err(no_operator(token.range)),
        SyntaxTokenKind::Plus
        | SyntaxTokenKind::Minus
        | SyntaxTokenKind::Star
        | SyntaxTokenKind::Slash
        | SyntaxTokenKind::Close
        | SyntaxTokenKind::CloseBracket
        | SyntaxTokenKind::CloseBrace
        | SyntaxTokenKind::Comma
        | SyntaxTokenKind::Equal
        | SyntaxTokenKind::NotEqual
        | SyntaxTokenKind::Less
        | SyntaxTokenKind::LessEqual
        | SyntaxTokenKind::Greater
        | SyntaxTokenKind::GreaterEqual
        | SyntaxTokenKind::End
        | SyntaxTokenKind::Stop => close(source, parser, part, token, context),
    }
}

/// The syntax error of a token at `range` that neither continues nor ends the
/// operand before it.
fn no_operator(range: SyntaxRange) -> Error {
    syntax(range, "expected an operator or the end of the input")
}

/// Applies `token` after the complete value operand `part` to the construct on
/// top of the stack.
fn close(
    source: &str,
    parser: &mut SyntaxParser,
    part: SyntaxPart,
    token: SyntaxToken,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    match parser.frames.pop() {
        None => outermost(parser, part, token, context),
        Some(SyntaxFrame::Group { open, level }) => {
            group(parser, part, token, open, level, context)
        }
        Some(SyntaxFrame::Negate { start, level }) => {
            let range = SyntaxRange::new(start, part.outer.end);
            let negation = parser.node(SyntaxShape::Negate(part.node), range, level, context)?;
            Ok(Some(SyntaxStep::Follow(negation, token)))
        }
        Some(SyntaxFrame::Power { base }) => {
            let shape = SyntaxShape::Power {
                base: base.node,
                exponent: part.node,
                exponent_range: part.outer,
            };
            let range = base.outer.through(part.outer);
            let power = parser.node(shape, range, base.level, context)?;
            Ok(Some(SyntaxStep::Follow(power, token)))
        }
        Some(SyntaxFrame::Chain(chain)) => chain_step(parser, chain, part, token, context),
        Some(SyntaxFrame::Call(call)) => {
            call_value_step(source, parser, call, part, token, context)
        }
        Some(SyntaxFrame::Binding { name, level }) => {
            binding_step(source, parser, name, level, part, token, context)
        }
        Some(SyntaxFrame::ComparisonLeft { level }) => {
            comparison_left_step(parser, level, part, token, context)
        }
        Some(SyntaxFrame::ComparisonRight {
            left,
            relation,
            level,
        }) => comparison_right_step(parser, left, relation, level, part, token, context),
        Some(SyntaxFrame::Collection(collection)) => {
            collection_step(parser, collection, part, token, context)
        }
        Some(SyntaxFrame::Program(frame)) => {
            program_value_step(source, parser, frame, part, token, context)
        }
        Some(SyntaxFrame::SetUnion { .. }) => Err(internal(token.range)),
    }
}

/// Applies `token` after a complete condition `part`.
fn cond_follow(
    source: &str,
    parser: &mut SyntaxParser,
    part: SyntaxPart,
    token: SyntaxToken,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    match parser.frames.pop() {
        None => match token.kind {
            SyntaxTokenKind::End => Ok(None),
            _ => Err(syntax(token.range, "expected the end of the input")),
        },
        Some(SyntaxFrame::Call(mut call)) => match token.kind {
            SyntaxTokenKind::Comma => {
                call.args.push(part.node);
                call.count = call.count.saturating_add(1);
                parser.frames.push(SyntaxFrame::Call(call));
                Ok(Some(SyntaxStep::CallArg(false)))
            }
            SyntaxTokenKind::Close => {
                call.args.push(part.node);
                call.count = call.count.saturating_add(1);
                let next = finish_call(source, parser, call, token, context)?;
                Ok(Some(next))
            }
            _ => Err(syntax(token.range, "expected `,` or `)`")),
        },
        Some(SyntaxFrame::Program(frame)) => {
            program_condition_step(source, parser, frame, part, token)
        }
        Some(_) => Err(internal(token.range)),
    }
}

/// Applies `token` after the value operand `part` when no construct is open.
fn outermost(
    parser: &mut SyntaxParser,
    part: SyntaxPart,
    token: SyntaxToken,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    match token.kind {
        SyntaxTokenKind::End => Ok(None),
        SyntaxTokenKind::Close => Err(syntax(token.range, "a `)` without a matching `(`")),
        SyntaxTokenKind::Plus
        | SyntaxTokenKind::Minus
        | SyntaxTokenKind::Star
        | SyntaxTokenKind::Slash => start_chain(parser, part, token, context),
        SyntaxTokenKind::Comma
        | SyntaxTokenKind::CloseBracket
        | SyntaxTokenKind::CloseBrace
        | SyntaxTokenKind::Equal
        | SyntaxTokenKind::NotEqual
        | SyntaxTokenKind::Less
        | SyntaxTokenKind::LessEqual
        | SyntaxTokenKind::Greater
        | SyntaxTokenKind::GreaterEqual => Err(no_operator(token.range)),
        _ => Err(internal(token.range)),
    }
}

/// Applies `token` after the operand `part` inside the parentheses opened at
/// byte `open`, whose parenthesized operand is at `level`.
fn group(
    parser: &mut SyntaxParser,
    part: SyntaxPart,
    token: SyntaxToken,
    open: usize,
    level: u64,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    match token.kind {
        SyntaxTokenKind::Close => {
            let enclosed = SyntaxPart {
                node: part.node,
                outer: SyntaxRange::new(open, token.range.end),
                level,
            };
            Ok(Some(SyntaxStep::Operator(enclosed)))
        }
        SyntaxTokenKind::Plus
        | SyntaxTokenKind::Minus
        | SyntaxTokenKind::Star
        | SyntaxTokenKind::Slash => {
            parser.frames.push(SyntaxFrame::Group { open, level });
            start_chain(parser, part, token, context)
        }
        SyntaxTokenKind::End
        | SyntaxTokenKind::Comma
        | SyntaxTokenKind::CloseBracket
        | SyntaxTokenKind::CloseBrace
        | SyntaxTokenKind::Equal
        | SyntaxTokenKind::NotEqual
        | SyntaxTokenKind::Less
        | SyntaxTokenKind::LessEqual
        | SyntaxTokenKind::Greater
        | SyntaxTokenKind::GreaterEqual => Err(syntax(token.range, "expected `)`")),
        _ => Err(internal(token.range)),
    }
}

/// Applies `token` after a value argument `part` of an open call `call`.
fn call_value_step(
    source: &str,
    parser: &mut SyntaxParser,
    mut call: SyntaxCall,
    part: SyntaxPart,
    token: SyntaxToken,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    match token.kind {
        SyntaxTokenKind::Plus
        | SyntaxTokenKind::Minus
        | SyntaxTokenKind::Star
        | SyntaxTokenKind::Slash => {
            parser.frames.push(SyntaxFrame::Call(call));
            start_chain(parser, part, token, context)
        }
        SyntaxTokenKind::Comma => {
            call.args.push(part.node);
            if matches!(
                call.kind,
                SyntaxCallKind::Interval(_) | SyntaxCallKind::Field | SyntaxCallKind::FieldElement
            ) {
                call.arg_ranges.push(part.outer);
            }
            call.count = call.count.saturating_add(1);
            parser.frames.push(SyntaxFrame::Call(call));
            Ok(Some(SyntaxStep::CallArg(false)))
        }
        SyntaxTokenKind::Close => {
            call.args.push(part.node);
            if matches!(
                call.kind,
                SyntaxCallKind::Interval(_) | SyntaxCallKind::Field | SyntaxCallKind::FieldElement
            ) {
                call.arg_ranges.push(part.outer);
            }
            call.count = call.count.saturating_add(1);
            let next = finish_call(source, parser, call, token, context)?;
            Ok(Some(next))
        }
        SyntaxTokenKind::End
        | SyntaxTokenKind::CloseBracket
        | SyntaxTokenKind::CloseBrace
        | SyntaxTokenKind::Equal
        | SyntaxTokenKind::NotEqual
        | SyntaxTokenKind::Less
        | SyntaxTokenKind::LessEqual
        | SyntaxTokenKind::Greater
        | SyntaxTokenKind::GreaterEqual => Err(syntax(token.range, "expected `,` or `)`")),
        _ => Err(internal(token.range)),
    }
}

/// Applies `token` after the value expression `part` of an open binding.
fn binding_step(
    source: &str,
    parser: &mut SyntaxParser,
    name: SyntaxRange,
    level: u64,
    part: SyntaxPart,
    token: SyntaxToken,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    match token.kind {
        SyntaxTokenKind::Plus
        | SyntaxTokenKind::Minus
        | SyntaxTokenKind::Star
        | SyntaxTokenKind::Slash => {
            parser.frames.push(SyntaxFrame::Binding { name, level });
            start_chain(parser, part, token, context)
        }
        _ => finish_binding(source, parser, name, part, token, context),
    }
}

/// Closes an open binding at `token`, either at the root of `binding_input`
/// or inside a `substitute` call.
fn finish_binding(
    source: &str,
    parser: &mut SyntaxParser,
    name: SyntaxRange,
    part: SyntaxPart,
    token: SyntaxToken,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    let range = name.through(part.outer);
    match parser.frames.pop() {
        None => match token.kind {
            SyntaxTokenKind::End => {
                parser.complete(range, context)?;
                parser.binding_range = Some(range);
                Ok(None)
            }
            SyntaxTokenKind::Close
            | SyntaxTokenKind::Comma
            | SyntaxTokenKind::Equal
            | SyntaxTokenKind::NotEqual
            | SyntaxTokenKind::Less
            | SyntaxTokenKind::LessEqual
            | SyntaxTokenKind::Greater
            | SyntaxTokenKind::GreaterEqual => {
                Err(syntax(token.range, "expected the end of the input"))
            }
            _ => Err(internal(token.range)),
        },
        Some(SyntaxFrame::Call(mut call)) => match token.kind {
            SyntaxTokenKind::Comma => {
                parser.complete(range, context)?;
                call.bindings.push(SyntaxBindingNode {
                    name,
                    value: part.node,
                    range,
                });
                call.count = call.count.saturating_add(1);
                parser.frames.push(SyntaxFrame::Call(call));
                Ok(Some(SyntaxStep::CallArg(false)))
            }
            SyntaxTokenKind::Close => {
                parser.complete(range, context)?;
                call.bindings.push(SyntaxBindingNode {
                    name,
                    value: part.node,
                    range,
                });
                call.count = call.count.saturating_add(1);
                let next = finish_call(source, parser, call, token, context)?;
                Ok(Some(next))
            }
            SyntaxTokenKind::End
            | SyntaxTokenKind::CloseBracket
            | SyntaxTokenKind::CloseBrace
            | SyntaxTokenKind::Equal
            | SyntaxTokenKind::NotEqual
            | SyntaxTokenKind::Less
            | SyntaxTokenKind::LessEqual
            | SyntaxTokenKind::Greater
            | SyntaxTokenKind::GreaterEqual => Err(syntax(token.range, "expected `,` or `)`")),
            _ => Err(internal(token.range)),
        },
        Some(_) => Err(internal(token.range)),
    }
}

/// Applies `token` after the left-hand value expression `part` of a comparison.
/// When the `then` of an `if` follows it, there is no comparison, and `part` is
/// the value that the `if` decides on.
fn comparison_left_step(
    parser: &mut SyntaxParser,
    level: u64,
    part: SyntaxPart,
    token: SyntaxToken,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    match token.kind {
        SyntaxTokenKind::Plus
        | SyntaxTokenKind::Minus
        | SyntaxTokenKind::Star
        | SyntaxTokenKind::Slash => {
            parser.frames.push(SyntaxFrame::ComparisonLeft { level });
            start_chain(parser, part, token, context)
        }
        SyntaxTokenKind::Stop => Ok(Some(SyntaxStep::Follow(part, token))),
        _ => match relation_of(token.kind) {
            Some(relation) => {
                let inner = deeper(level, token.range, context)?;
                parser.frames.push(SyntaxFrame::ComparisonRight {
                    left: part,
                    relation,
                    level,
                });
                Ok(Some(SyntaxStep::Operand(inner)))
            }
            None => Err(syntax(token.range, "expected a comparison operator")),
        },
    }
}

/// Applies `token` after the right-hand value expression `part` of a comparison.
fn comparison_right_step(
    parser: &mut SyntaxParser,
    left: SyntaxPart,
    relation: Relation,
    level: u64,
    part: SyntaxPart,
    token: SyntaxToken,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    match token.kind {
        SyntaxTokenKind::Plus
        | SyntaxTokenKind::Minus
        | SyntaxTokenKind::Star
        | SyntaxTokenKind::Slash => {
            parser.frames.push(SyntaxFrame::ComparisonRight {
                left,
                relation,
                level,
            });
            start_chain(parser, part, token, context)
        }
        SyntaxTokenKind::End
        | SyntaxTokenKind::Stop
        | SyntaxTokenKind::Comma
        | SyntaxTokenKind::Close
        | SyntaxTokenKind::CloseBracket
        | SyntaxTokenKind::CloseBrace
        | SyntaxTokenKind::Equal
        | SyntaxTokenKind::NotEqual
        | SyntaxTokenKind::Less
        | SyntaxTokenKind::LessEqual
        | SyntaxTokenKind::Greater
        | SyntaxTokenKind::GreaterEqual => {
            let range = left.outer.through(part.outer);
            let shape = SyntaxShape::Comparison {
                relation,
                left: left.node,
                right: part.node,
            };
            let condition = parser.node(shape, range, level, context)?;
            Ok(Some(SyntaxStep::CondFollow(condition, token)))
        }
        _ => Err(internal(token.range)),
    }
}

/// The comparison relation corresponding to `kind`, if any.
const fn relation_of(kind: SyntaxTokenKind) -> Option<Relation> {
    match kind {
        SyntaxTokenKind::Equal => Some(Relation::Eq),
        SyntaxTokenKind::NotEqual => Some(Relation::Ne),
        SyntaxTokenKind::Less => Some(Relation::Lt),
        SyntaxTokenKind::LessEqual => Some(Relation::Le),
        SyntaxTokenKind::Greater => Some(Relation::Gt),
        SyntaxTokenKind::GreaterEqual => Some(Relation::Ge),
        _ => None,
    }
}

/// Applies `token` after the operand `part`, the operand that `chain` is
/// reading: continues the chain with an operator of its precedence, opens a
/// chain of products on it for `*` and `/` after a sum, and otherwise
/// completes the chain.
fn chain_step(
    parser: &mut SyntaxParser,
    chain: SyntaxChain,
    part: SyntaxPart,
    token: SyntaxToken,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    let continues = match (chain.kind, token.kind) {
        (SyntaxChainKind::Sum, SyntaxTokenKind::Plus | SyntaxTokenKind::Minus)
        | (SyntaxChainKind::Product, SyntaxTokenKind::Star | SyntaxTokenKind::Slash) => true,
        (SyntaxChainKind::Sum, SyntaxTokenKind::Star | SyntaxTokenKind::Slash) => {
            parser.frames.push(SyntaxFrame::Chain(chain));
            return start_chain(parser, part, token, context);
        }
        (
            SyntaxChainKind::Sum | SyntaxChainKind::Product,
            SyntaxTokenKind::Plus
            | SyntaxTokenKind::Minus
            | SyntaxTokenKind::Close
            | SyntaxTokenKind::CloseBracket
            | SyntaxTokenKind::CloseBrace
            | SyntaxTokenKind::Comma
            | SyntaxTokenKind::Equal
            | SyntaxTokenKind::NotEqual
            | SyntaxTokenKind::Less
            | SyntaxTokenKind::LessEqual
            | SyntaxTokenKind::Greater
            | SyntaxTokenKind::GreaterEqual
            | SyntaxTokenKind::End
            | SyntaxTokenKind::Stop,
        ) => false,
        _ => return Err(internal(token.range)),
    };
    if continues {
        continue_chain(parser, chain, part, token, context)
    } else {
        let whole = parser.finish(chain, part, context)?;
        Ok(Some(SyntaxStep::Follow(whole, token)))
    }
}

/// Opens a chain with the first operand `part` and the operator `token`.
fn start_chain(
    parser: &mut SyntaxParser,
    part: SyntaxPart,
    token: SyntaxToken,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    let (kind, pending) = match chain_operator(token) {
        Some(operator) => operator,
        None => return Err(internal(token.range)),
    };
    let inner = deeper(part.level, token.range, context)?;
    let leading = SyntaxOperand {
        operator: SyntaxOperator::Leading,
        node: part.node,
        range: part.outer,
    };
    parser.frames.push(SyntaxFrame::Chain(SyntaxChain {
        kind,
        operands: vec![leading],
        pending,
        start: part.outer.start,
        level: part.level,
    }));
    Ok(Some(SyntaxStep::Operand(inner)))
}

/// Adds the operand `part` to `chain` and continues it with the operator
/// `token`, of the precedence of the chain.
fn continue_chain(
    parser: &mut SyntaxParser,
    mut chain: SyntaxChain,
    part: SyntaxPart,
    token: SyntaxToken,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    let pending = match chain_operator(token) {
        Some((_, operator)) => operator,
        None => return Err(internal(token.range)),
    };
    let inner = deeper(chain.level, token.range, context)?;
    parser.append(&mut chain, part, context)?;
    chain.pending = pending;
    parser.frames.push(SyntaxFrame::Chain(chain));
    Ok(Some(SyntaxStep::Operand(inner)))
}

/// The chain and the operator of a binary operator token other than `^`.
const fn chain_operator(token: SyntaxToken) -> Option<(SyntaxChainKind, SyntaxOperator)> {
    match token.kind {
        SyntaxTokenKind::Plus => Some((SyntaxChainKind::Sum, SyntaxOperator::Add)),
        SyntaxTokenKind::Minus => Some((SyntaxChainKind::Sum, SyntaxOperator::Subtract)),
        SyntaxTokenKind::Star => Some((SyntaxChainKind::Product, SyntaxOperator::Multiply)),
        SyntaxTokenKind::Slash => Some((SyntaxChainKind::Product, SyntaxOperator::Divide)),
        _ => None,
    }
}

impl SyntaxParser<'_> {
    /// Reads the next token of `source` in the mode of the input.
    fn token(&mut self, source: &str, context: &mut Context) -> Result<SyntaxToken> {
        next_token(source, &mut self.position, self.mode, context)
    }

    /// Checks and charges one more syntax node, whose range is `range`.
    ///
    /// The count of syntax nodes, this one included, is checked with
    /// `check_storage` at scope `Value` as a cost of that many nodes and no
    /// bytes; then one unit is charged; only then is the count raised.
    fn complete(&mut self, range: SyntaxRange, context: &mut Context) -> Result<()> {
        let count = self.count.saturating_add(1);
        context.check_storage_at(Storage::new(count, 0), LimitScope::Value, range.span())?;
        context.charge_at(NODE_CHARGE, range.span())?;
        self.count = count;
        Ok(())
    }

    /// Completes the syntax node of `shape` over `range`, read at `level`,
    /// and adds it to the tree.
    fn node(
        &mut self,
        shape: SyntaxShape,
        range: SyntaxRange,
        level: u64,
        context: &mut Context,
    ) -> Result<SyntaxPart> {
        self.complete(range, context)?;
        let node = self.nodes.len();
        self.nodes.push(SyntaxNode { shape, range });
        Ok(SyntaxPart {
            node,
            outer: range,
            level,
        })
    }

    /// Completes the operation of the pending operator of `chain` with the
    /// operand `part`, a syntax node from the start of the chain to the end
    /// of `part`. After a `-` the operand is its negation, and after a `/` its
    /// reciprocal, each a node over that range right after the nodes of
    /// `part`.
    fn append(
        &mut self,
        chain: &mut SyntaxChain,
        part: SyntaxPart,
        context: &mut Context,
    ) -> Result<()> {
        let range = SyntaxRange::new(chain.start, part.outer.end);
        self.complete(range, context)?;
        let node = match chain.pending {
            SyntaxOperator::Subtract => self.operation(SyntaxShape::Negate(part.node), range),
            SyntaxOperator::Divide => self.operation(SyntaxShape::Reciprocal(part.node), range),
            SyntaxOperator::Leading | SyntaxOperator::Add | SyntaxOperator::Multiply => part.node,
        };
        chain.operands.push(SyntaxOperand {
            operator: chain.pending,
            node,
            range,
        });
        Ok(())
    }

    /// Adds the node of `shape` over `range`, the operation of an operand of
    /// a chain that `append` checked and charged, and returns its index.
    fn operation(&mut self, shape: SyntaxShape, range: SyntaxRange) -> usize {
        let node = self.nodes.len();
        self.nodes.push(SyntaxNode { shape, range });
        node
    }

    /// Completes `chain` with its last operand `part` and adds it to the tree
    /// as one node.
    fn finish(
        &mut self,
        mut chain: SyntaxChain,
        part: SyntaxPart,
        context: &mut Context,
    ) -> Result<SyntaxPart> {
        self.append(&mut chain, part, context)?;
        let range = SyntaxRange::new(chain.start, part.outer.end);
        let shape = match chain.kind {
            SyntaxChainKind::Sum => SyntaxShape::Sum(chain.operands),
            SyntaxChainKind::Product => SyntaxShape::Product(chain.operands),
        };
        let node = self.nodes.len();
        self.nodes.push(SyntaxNode { shape, range });
        Ok(SyntaxPart {
            node,
            outer: range,
            level: chain.level,
        })
    }
}

/// The level one deeper than `level`, after checking it against
/// `max_depth`, with the span of `range`, the token that opens it; charges
/// nothing.
fn deeper(level: u64, range: SyntaxRange, context: &Context) -> Result<u64> {
    let inner = level.saturating_add(1);
    context.check_at(LimitField::Depth, inner, range.span())?;
    Ok(inner)
}

/// A syntax error at `range`.
fn syntax(range: SyntaxRange, message: &str) -> Error {
    Error::new(FaultKind::Syntax, range.span(), message)
}

/// The fault of a reserved name (`pi`, `i`, `undefined`) used where a symbol
/// name is required, at `range`.
fn reserved_symbol(range: SyntaxRange) -> Error {
    Error::new(
        FaultKind::Unsupported,
        range.span(),
        "the name is reserved and cannot be used as a symbol",
    )
}

/// The fault of a state that the rules of the parser exclude, at `range`.
fn internal(range: SyntaxRange) -> Error {
    Error::new(
        FaultKind::Internal,
        range.span(),
        "the parser reached a state that its rules exclude",
    )
}
