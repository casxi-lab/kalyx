//! The start symbols of user functions, programs and calls: `fn_input`,
//! `program_input` and `call_input`.
//!
//! Every open block, statement, function definition, call form and command is
//! one frame of the parser, on the stack of the expressions in it. A block and
//! a form open a level, at their `{` and `(`; so does the binding sign `=` of a
//! `let` statement and of an immediate function, as every binding sign does. A
//! statement is read at the level of its block, whatever number of statements
//! comes before it.
//!
//! A `for`, an `if` and a delayed function are complete at the `}` of their
//! last block, before the next token is read. Any other statement ends with a
//! value, and is complete at the token after it.
//!
//! The words of programs are names wherever they mean nothing. `let`, `for`,
//! `return`, `if` and `fn` are words at the start of a statement. `call`
//! starts a call form, and `run` a command, only where a value of a program
//! may start and only when a name and a `(` follow, which the bytes after the
//! word decide; at the start of `call_input`, `call` is the word whatever
//! follows. `in`, `do`, `then` and `else` are words at the one place where
//! the open construct awaits them. For `do` and `then`, as for a `;`, that
//! place is after a complete operand: [`awaited`] recognizes them there, and
//! the operand ends as it does at a closing bracket.
//!
//! An `if` reads its condition once. What starts as a condition head or a
//! truth value is a condition; anything else is the left side of a
//! comparison, and when `then` follows it at once, it is a value, on which the
//! program decides when it runs.

use std::collections::BTreeSet;

use crate::term::is_reserved;
use crate::{Context, Error, FaultKind, Result};

use super::super::commands::{ProgramCommand, ProgramOperandKind, program_command};
use super::super::lexer::{SyntaxToken, SyntaxTokenKind, call_follows, command_name};
use super::super::tree::program::{
    SyntaxCommandOperand, SyntaxFunctionBody, SyntaxProgramCondition, SyntaxProgramNode,
    SyntaxProgramShape, SyntaxProgramValue,
};
use super::super::tree::{SyntaxRange, text_at};
use super::{
    SyntaxFrame, SyntaxParser, SyntaxPart, SyntaxStep, condition_start, deeper, internal,
    is_built_in, operand, reserved_symbol, start_chain, syntax,
};

/// The next step of the parser in a user function, a program or a call. Every
/// step begins with the next token.
#[derive(Clone, Copy, Debug)]
pub(in crate::syntax) enum SyntaxProgramStep {
    /// Read the whole of `program_input`.
    Program,
    /// Read the whole of `fn_input`.
    Definition,
    /// Read the whole of `call_input`.
    Call,
    /// Read a block at this level.
    Block(u64),
    /// Read a statement of the block on top of the stack.
    Statement,
    /// Read a value of a program at this level.
    Value(u64),
    /// Read an argument of the call form, or an operand of the command, on top
    /// of the stack; `true` right after its `(`.
    Argument(bool),
    /// Give this complete call form or command, and the token after it, to the
    /// construct on top of the stack.
    FormDone(usize),
    /// Read the `else` of an `if` at this level.
    Else(u64),
    /// Read the token after this complete statement, which ends with a block;
    /// `true` when no statement may follow it.
    StatementDone(usize, bool),
    /// Read the end of the input.
    End,
}

/// An open construct of a user function, a program or a call.
#[derive(Debug)]
pub(super) enum SyntaxProgramFrame {
    /// A block whose statements are being read.
    Block(SyntaxBlock),
    /// A statement that is a value alone.
    Expression,
    /// `let name = value`, from byte `start`.
    Let { start: usize, name: SyntaxRange },
    /// `return value`, from byte `start`.
    Return { start: usize },
    /// A `for` whose source or block is being read.
    For(SyntaxLoop),
    /// An `if` whose condition or one of whose blocks is being read.
    If(SyntaxBranch),
    /// A function definition whose body is being read.
    Function(SyntaxDefinition),
    /// A call form whose arguments are being read.
    CallForm(SyntaxCallForm),
    /// A command whose operands are being read.
    Command(SyntaxCommand),
}

/// An open block whose `{` is at byte `start`, with its complete statements,
/// which are read at `level`, and the mark of the names outside it.
#[derive(Debug)]
pub(super) struct SyntaxBlock {
    start: usize,
    level: u64,
    statements: Vec<usize>,
    mark: usize,
}

/// An open `for` at byte `start` and `level`, with its source once that is
/// complete, and the mark of the names outside it.
#[derive(Debug)]
pub(super) struct SyntaxLoop {
    start: usize,
    level: u64,
    variable: SyntaxRange,
    source: Option<SyntaxProgramValue>,
    mark: usize,
}

/// An open `if` at byte `start` and `level`, with its condition and its first
/// block, each once it is complete.
#[derive(Debug)]
pub(super) struct SyntaxBranch {
    start: usize,
    level: u64,
    condition: Option<SyntaxProgramCondition>,
    then_block: Option<usize>,
}

/// An open function definition at byte `start`, with the mark of the names
/// outside it.
#[derive(Debug)]
pub(super) struct SyntaxDefinition {
    start: usize,
    name: SyntaxRange,
    parameters: Vec<SyntaxRange>,
    mark: usize,
}

/// An open call form at byte `start`, with the arity of the function if the
/// table gives it, and its complete arguments, which are read at `level`.
#[derive(Debug)]
pub(super) struct SyntaxCallForm {
    start: usize,
    name: SyntaxRange,
    arity: Option<usize>,
    level: u64,
    arguments: Vec<SyntaxProgramValue>,
}

/// An open command at byte `start`, with its complete operands, which are read
/// at `level`.
#[derive(Debug)]
pub(super) struct SyntaxCommand {
    start: usize,
    name: SyntaxRange,
    command: ProgramCommand,
    level: u64,
    operands: Vec<SyntaxCommandOperand>,
}

/// The step `step`, as the next one of the parser.
fn next(step: SyntaxProgramStep) -> Result<Option<SyntaxStep>> {
    Ok(Some(SyntaxStep::Program(step)))
}

/// Takes one step in a user function, a program or a call, and returns the
/// next one, or `None` when the input is complete.
pub(super) fn program_step(
    source: &str,
    parser: &mut SyntaxParser,
    step: SyntaxProgramStep,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    let token = parser.token(source, context)?;
    match step {
        SyntaxProgramStep::Program => {
            if is_word(source, token, "program")? {
                return next(SyntaxProgramStep::Block(1));
            }
            open_block(parser, token, 1, context)
        }
        SyntaxProgramStep::Definition => {
            expect_word(source, token, "fn", "expected `fn`")?;
            definition(source, parser, token, 1, context)
        }
        SyntaxProgramStep::Call => {
            expect_word(source, token, "call", "expected `call`")?;
            open_call_form(source, parser, token, 1, context)
        }
        SyntaxProgramStep::Block(level) => open_block(parser, token, level, context),
        SyntaxProgramStep::Statement => statement(source, parser, token, context),
        SyntaxProgramStep::Value(level) => value_start(source, parser, token, level, context),
        SyntaxProgramStep::Argument(first) => argument(source, parser, first, token, context),
        SyntaxProgramStep::FormDone(form) => {
            let range = parser.program_range(form)?;
            let value = SyntaxProgramValue::Form(form);
            match parser.frames.pop() {
                None => end_of_input(token),
                Some(SyntaxFrame::Program(frame)) => {
                    accept_value(source, parser, frame, value, range, token, context)
                }
                Some(_) => Err(internal(range)),
            }
        }
        SyntaxProgramStep::Else(level) => {
            expect_word(source, token, "else", "expected `else`")?;
            next(SyntaxProgramStep::Block(level))
        }
        SyntaxProgramStep::StatementDone(node, last) => {
            ends_statement(token)?;
            end_statement(source, parser, node, last, token, context)
        }
        SyntaxProgramStep::End => end_of_input(token),
    }
}

/// Opens the block that `token`, a `{`, begins at `level`.
fn open_block(
    parser: &mut SyntaxParser,
    token: SyntaxToken,
    level: u64,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    if !matches!(token.kind, SyntaxTokenKind::OpenBrace) {
        return Err(syntax(token.range, "expected the `{` of a block"));
    }
    let block = SyntaxBlock {
        start: token.range.start,
        level: deeper(level, token.range, context)?,
        statements: Vec::new(),
        mark: parser.calls.mark(),
    };
    parser.open(SyntaxProgramFrame::Block(block));
    next(SyntaxProgramStep::Statement)
}

/// Starts the statement that `token` begins in the block on top of the stack.
fn statement(
    source: &str,
    parser: &mut SyntaxParser,
    token: SyntaxToken,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    let level = match parser.frames.last() {
        Some(SyntaxFrame::Program(SyntaxProgramFrame::Block(block))) => block.level,
        _ => return Err(internal(token.range)),
    };
    let start = token.range.start;
    let word = match token.kind {
        SyntaxTokenKind::Identifier => text_at(source, token.range)?,
        SyntaxTokenKind::CloseBrace => return Err(syntax(token.range, "expected a statement")),
        _ => "",
    };
    match word {
        "let" => {
            let name = local_name(source, parser, context)?;
            let sign = parser.token(source, context)?;
            if !matches!(sign.kind, SyntaxTokenKind::Assign) {
                return Err(syntax(sign.range, "expected `=`"));
            }
            let inner = deeper(level, sign.range, context)?;
            parser.open(SyntaxProgramFrame::Let { start, name });
            next(SyntaxProgramStep::Value(inner))
        }
        "for" => {
            let variable = local_name(source, parser, context)?;
            let after = parser.token(source, context)?;
            expect_word(source, after, "in", "expected `in`")?;
            parser.open(SyntaxProgramFrame::For(SyntaxLoop {
                start,
                level,
                variable,
                source: None,
                mark: parser.calls.mark(),
            }));
            next(SyntaxProgramStep::Value(level))
        }
        "return" => {
            parser.open(SyntaxProgramFrame::Return { start });
            next(SyntaxProgramStep::Value(level))
        }
        "if" => {
            parser.open(SyntaxProgramFrame::If(SyntaxBranch {
                start,
                level,
                condition: None,
                then_block: None,
            }));
            let first = parser.token(source, context)?;
            if let Some(form) = form_start(source, parser, first, level, context)? {
                return Ok(Some(form));
            }
            let condition = condition_start(source, parser, first, level, context)?;
            Ok(Some(condition))
        }
        "fn" => definition(source, parser, token, level, context),
        _ => {
            parser.open(SyntaxProgramFrame::Expression);
            value_start(source, parser, token, level, context)
        }
    }
}

/// Reads the name that a `let` or a `for` binds.
fn local_name(
    source: &str,
    parser: &mut SyntaxParser,
    context: &mut Context,
) -> Result<SyntaxRange> {
    let token = parser.token(source, context)?;
    free_name(source, token, "expected a name")?;
    Ok(token.range)
}

/// The text of `token`, which must be a name that is not reserved; fails with
/// `message` when it is no name.
fn free_name<'a>(source: &'a str, token: SyntaxToken, message: &str) -> Result<&'a str> {
    if !matches!(token.kind, SyntaxTokenKind::Identifier) {
        return Err(syntax(token.range, message));
    }
    let name = text_at(source, token.range)?;
    if is_reserved(name.as_bytes()) {
        return Err(reserved_symbol(token.range));
    }
    Ok(name)
}

/// Reads a function definition at `level` up to its body, after the word
/// `fn`, the token `word`.
fn definition(
    source: &str,
    parser: &mut SyntaxParser,
    word: SyntaxToken,
    level: u64,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    let token = parser.token(source, context)?;
    let name = free_name(source, token, "expected the name of a function")?;
    if is_built_in(name) {
        return Err(Error::new(
            FaultKind::InvalidBinding,
            token.range.span(),
            "a user function cannot have a built-in name",
        ));
    }
    let mark = parser.calls.mark();
    let parameters = read_parameters(source, parser, name, context)?;
    let sign = parser.token(source, context)?;
    let step = match sign.kind {
        SyntaxTokenKind::Assign => {
            let inner = deeper(level, sign.range, context)?;
            parser.literals = false;
            SyntaxStep::Operand(inner)
        }
        SyntaxTokenKind::Define => {
            // In a delayed body the name is that of the function itself, which
            // only a call form calls.
            parser.calls.declare(name);
            SyntaxStep::Program(SyntaxProgramStep::Block(level))
        }
        _ => return Err(syntax(sign.range, "expected `=` or `:=`")),
    };
    parser.open(SyntaxProgramFrame::Function(SyntaxDefinition {
        start: word.range.start,
        name: token.range,
        parameters,
        mark,
    }));
    Ok(Some(step))
}

/// Reads the parameters of the function `name`, with the parentheses around
/// them, and declares them.
fn read_parameters<'a>(
    source: &'a str,
    parser: &mut SyntaxParser,
    name: &'a str,
    context: &mut Context,
) -> Result<Vec<SyntaxRange>> {
    let open = parser.token(source, context)?;
    if !matches!(open.kind, SyntaxTokenKind::Open) {
        return Err(syntax(open.range, "expected `(` after the name"));
    }
    let mut token = parser.token(source, context)?;
    let mut names = BTreeSet::from([name]);
    let mut parameters = Vec::new();
    let mut more = !matches!(token.kind, SyntaxTokenKind::Close);
    while more {
        let parameter = free_name(source, token, "expected the name of a parameter")?;
        if !names.insert(parameter) {
            return Err(Error::new(
                FaultKind::InvalidBinding,
                token.range.span(),
                "the function or an earlier parameter has this name",
            ));
        }
        parser.complete(token.range, context)?;
        parser.calls.declare(parameter);
        parameters.push(token.range);
        more = comma_follows(source, parser, context)?;
        if more {
            token = parser.token(source, context)?;
        }
    }
    Ok(parameters)
}

/// Reads the token after a parameter or a word, and returns whether it is a
/// `,`, not the `)`.
fn comma_follows(source: &str, parser: &mut SyntaxParser, context: &mut Context) -> Result<bool> {
    let token = parser.token(source, context)?;
    match token.kind {
        SyntaxTokenKind::Comma => Ok(true),
        SyntaxTokenKind::Close => Ok(false),
        _ => Err(syntax(token.range, "expected `,` or `)`")),
    }
}

/// Starts the value of a program that `token` begins, at `level`: a call form,
/// a command, or an expression or a literal.
fn value_start(
    source: &str,
    parser: &mut SyntaxParser,
    token: SyntaxToken,
    level: u64,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    if let Some(form) = form_start(source, parser, token, level, context)? {
        return Ok(Some(form));
    }
    let step = operand(source, parser, token, level, context)?;
    Ok(Some(step))
}

/// Opens the call form or the command that `token` begins at `level`, or
/// returns `None` when it begins neither: when it is no `call` that a name and
/// a `(` follow, and no `run` that the name of a command and a `(` follow.
fn form_start(
    source: &str,
    parser: &mut SyntaxParser,
    token: SyntaxToken,
    level: u64,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    if is_word(source, token, "call")? && call_follows(source, parser.position, false) {
        return open_call_form(source, parser, token, level, context);
    }
    if is_word(source, token, "run")? && call_follows(source, parser.position, true) {
        return open_command(source, parser, token, level, context);
    }
    Ok(None)
}

/// Opens a call form at `level` after its `word`, the token `call`.
fn open_call_form(
    source: &str,
    parser: &mut SyntaxParser,
    word: SyntaxToken,
    level: u64,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    let token = parser.token(source, context)?;
    let name = free_name(source, token, "expected the name of a function")?;
    if is_built_in(name) {
        return Err(syntax(
            token.range,
            "`call` takes the name of a user function, not a built-in one",
        ));
    }
    let form = SyntaxCallForm {
        start: word.range.start,
        name: token.range,
        arity: parser.calls.arity(name),
        level: open_arguments(source, parser, level, context)?,
        arguments: Vec::new(),
    };
    parser.open(SyntaxProgramFrame::CallForm(form));
    next(SyntaxProgramStep::Argument(true))
}

/// Opens a command at `level` after its `word`, the token `run`.
fn open_command(
    source: &str,
    parser: &mut SyntaxParser,
    word: SyntaxToken,
    level: u64,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    let name = command_name(source, &mut parser.position, context)?.range;
    let Some(command) = program_command(text_at(source, name)?) else {
        return Err(Error::new(
            FaultKind::Unsupported,
            name.span(),
            "a program cannot run a command of this name",
        ));
    };
    let form = SyntaxCommand {
        start: word.range.start,
        name,
        command,
        level: open_arguments(source, parser, level, context)?,
        operands: Vec::new(),
    };
    parser.open(SyntaxProgramFrame::Command(form));
    next(SyntaxProgramStep::Argument(true))
}

/// Reads the `(` of a form at `level`, and returns the level of its arguments.
fn open_arguments(
    source: &str,
    parser: &mut SyntaxParser,
    level: u64,
    context: &mut Context,
) -> Result<u64> {
    let open = parser.token(source, context)?;
    if !matches!(open.kind, SyntaxTokenKind::Open) {
        return Err(syntax(open.range, "expected `(` after the name"));
    }
    deeper(level, open.range, context)
}

/// Reads the argument or the operand that `token` begins in the form on top of
/// the stack, up to the first token of its value, or closes a form without any
/// at its `)`.
fn argument(
    source: &str,
    parser: &mut SyntaxParser,
    first: bool,
    token: SyntaxToken,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    let (level, kind) = match parser.frames.last() {
        Some(SyntaxFrame::Program(SyntaxProgramFrame::CallForm(form))) => {
            (form.level, ProgramOperandKind::Value)
        }
        Some(SyntaxFrame::Program(SyntaxProgramFrame::Command(form))) => {
            (form.level, form.command.operand(form.operands.len()))
        }
        _ => return Err(internal(token.range)),
    };
    if matches!(token.kind, SyntaxTokenKind::Close) {
        if first {
            return after_argument(parser, token, context);
        }
        return Err(syntax(token.range, "unexpected trailing comma before `)`"));
    }
    let accepted = match kind {
        ProgramOperandKind::Value => return value_start(source, parser, token, level, context),
        ProgramOperandKind::AnyWord => matches!(token.kind, SyntaxTokenKind::Identifier),
        ProgramOperandKind::Word(words) => words.contains(&text_at(source, token.range)?),
    };
    if !accepted {
        return Err(syntax(token.range, "expected a word of this command"));
    }
    parser.complete(token.range, context)?;
    if let Some(SyntaxFrame::Program(SyntaxProgramFrame::Command(form))) = parser.frames.last_mut()
    {
        form.operands.push(SyntaxCommandOperand::Word(token.range));
    }
    let after = parser.token(source, context)?;
    after_argument(parser, after, context)
}

/// Applies `token`, the one after a complete argument or operand of the form
/// on top of the stack, or the `)` of a form without any: a `,` before the
/// next one, or the `)`, at which the form is complete when it has as many as
/// it takes.
fn after_argument(
    parser: &mut SyntaxParser,
    token: SyntaxToken,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    match token.kind {
        SyntaxTokenKind::Comma => return next(SyntaxProgramStep::Argument(false)),
        SyntaxTokenKind::Close => {}
        _ => return Err(syntax(token.range, "expected `,` or `)`")),
    }
    let (start, name, fits, shape) = match parser.frames.pop() {
        Some(SyntaxFrame::Program(SyntaxProgramFrame::CallForm(form))) => {
            let (name, arguments) = (form.name, form.arguments);
            let fits = match form.arity {
                Some(arity) => arity == arguments.len(),
                None => true,
            };
            let shape = SyntaxProgramShape::CallForm { name, arguments };
            (form.start, name, fits, shape)
        }
        Some(SyntaxFrame::Program(SyntaxProgramFrame::Command(form))) => {
            let (name, operands) = (form.name, form.operands);
            let fits = form.command.takes(operands.len());
            let shape = SyntaxProgramShape::Command { name, operands };
            (form.start, name, fits, shape)
        }
        _ => return Err(internal(token.range)),
    };
    if !fits {
        return Err(syntax(
            name.through(token.range),
            "wrong number of arguments",
        ));
    }
    let range = SyntaxRange::new(start, token.range.end);
    let form = parser.program_node(shape, range, context)?;
    next(SyntaxProgramStep::FormDone(form))
}

/// Applies `token` after the value operand `part` directly inside `frame`.
pub(super) fn program_value_step(
    source: &str,
    parser: &mut SyntaxParser,
    frame: SyntaxProgramFrame,
    part: SyntaxPart,
    token: SyntaxToken,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    match token.kind {
        SyntaxTokenKind::Plus
        | SyntaxTokenKind::Minus
        | SyntaxTokenKind::Star
        | SyntaxTokenKind::Slash => {
            parser.open(frame);
            start_chain(parser, part, token, context)
        }
        _ => {
            let value = SyntaxProgramValue::Expression(part.node);
            accept_value(source, parser, frame, value, part.outer, token, context)
        }
    }
}

/// Gives the complete `value` over `range` and the `token` after it to
/// `frame`, the construct that awaits it.
fn accept_value(
    source: &str,
    parser: &mut SyntaxParser,
    frame: SyntaxProgramFrame,
    value: SyntaxProgramValue,
    range: SyntaxRange,
    token: SyntaxToken,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    match frame {
        SyntaxProgramFrame::Expression => {
            let shape = SyntaxProgramShape::Expression(value);
            finish_statement(source, parser, shape, range, false, token, context)
        }
        SyntaxProgramFrame::Let { start, name } => {
            parser.calls.declare(text_at(source, name)?);
            let shape = SyntaxProgramShape::Let { name, value };
            let range = SyntaxRange::new(start, range.end);
            finish_statement(source, parser, shape, range, false, token, context)
        }
        SyntaxProgramFrame::Return { start } => {
            let shape = SyntaxProgramShape::Return(value);
            let range = SyntaxRange::new(start, range.end);
            finish_statement(source, parser, shape, range, true, token, context)
        }
        SyntaxProgramFrame::For(mut open) => {
            expect_word(source, token, "do", "expected `do`")?;
            parser.calls.declare(text_at(source, open.variable)?);
            open.source = Some(value);
            let level = open.level;
            parser.open(SyntaxProgramFrame::For(open));
            next(SyntaxProgramStep::Block(level))
        }
        SyntaxProgramFrame::If(open) => {
            let condition = SyntaxProgramCondition::Value(value);
            after_condition(source, parser, open, condition, token)
        }
        SyntaxProgramFrame::Function(open) => {
            parser.literals = true;
            let SyntaxProgramValue::Expression(root) = value else {
                return Err(internal(range));
            };
            let range = SyntaxRange::new(open.start, range.end);
            let shape = function_shape(source, parser, open, SyntaxFunctionBody::Immediate(root))?;
            if parser.frames.is_empty() {
                let done = end_of_input(token)?;
                parser.program_node(shape, range, context)?;
                return Ok(done);
            }
            finish_statement(source, parser, shape, range, false, token, context)
        }
        SyntaxProgramFrame::CallForm(mut open) => {
            open.arguments.push(value);
            parser.open(SyntaxProgramFrame::CallForm(open));
            after_argument(parser, token, context)
        }
        SyntaxProgramFrame::Command(mut open) => {
            open.operands.push(SyntaxCommandOperand::Value(value));
            parser.open(SyntaxProgramFrame::Command(open));
            after_argument(parser, token, context)
        }
        SyntaxProgramFrame::Block(_) => Err(internal(token.range)),
    }
}

/// Applies `token` after the complete condition `part` directly inside
/// `frame`, an `if` whose condition is being read.
pub(super) fn program_condition_step(
    source: &str,
    parser: &mut SyntaxParser,
    frame: SyntaxProgramFrame,
    part: SyntaxPart,
    token: SyntaxToken,
) -> Result<Option<SyntaxStep>> {
    let SyntaxProgramFrame::If(open) = frame else {
        return Err(internal(token.range));
    };
    let condition = SyntaxProgramCondition::Condition(part.node);
    after_condition(source, parser, open, condition, token)
}

/// Reads on after the `condition` of the `if` `open`, which `token`, the word
/// `then`, must follow.
fn after_condition(
    source: &str,
    parser: &mut SyntaxParser,
    mut open: SyntaxBranch,
    condition: SyntaxProgramCondition,
    token: SyntaxToken,
) -> Result<Option<SyntaxStep>> {
    expect_word(source, token, "then", "expected `then`")?;
    open.condition = Some(condition);
    let level = open.level;
    parser.open(SyntaxProgramFrame::If(open));
    next(SyntaxProgramStep::Block(level))
}

/// Completes `block` at its `}`, which ends at byte `end`, and gives it to the
/// construct on top of the stack: a program, a function, a `for` or an `if`.
/// The last block of a function, a `for` or an `if` completes its node as well.
fn close_block(
    source: &str,
    parser: &mut SyntaxParser,
    block: SyntaxBlock,
    end: usize,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    parser.calls.restore(block.mark);
    let whole = SyntaxRange::new(block.start, end);
    let block = parser.push_node(SyntaxProgramShape::Block(block.statements), whole);
    let frame = match parser.frames.pop() {
        None => return next(SyntaxProgramStep::End),
        Some(SyntaxFrame::Program(frame)) => frame,
        Some(_) => return Err(internal(whole)),
    };
    let (start, last, shape) = match frame {
        SyntaxProgramFrame::Function(open) => {
            let start = open.start;
            let body = SyntaxFunctionBody::Delayed(block);
            (start, false, function_shape(source, parser, open, body)?)
        }
        SyntaxProgramFrame::For(SyntaxLoop {
            start,
            variable,
            source: Some(source),
            mark,
            ..
        }) => {
            parser.calls.restore(mark);
            let shape = SyntaxProgramShape::For {
                variable,
                source,
                body: block,
            };
            (start, false, shape)
        }
        SyntaxProgramFrame::If(SyntaxBranch {
            start,
            condition: Some(condition),
            then_block: Some(then_block),
            ..
        }) => {
            let shape = SyntaxProgramShape::If {
                condition,
                then_block,
                else_block: block,
            };
            (start, true, shape)
        }
        SyntaxProgramFrame::If(mut open) => {
            open.then_block = Some(block);
            let level = open.level;
            parser.open(SyntaxProgramFrame::If(open));
            return next(SyntaxProgramStep::Else(level));
        }
        _ => return Err(internal(whole)),
    };
    let node = parser.program_node(shape, SyntaxRange::new(start, end), context)?;
    if parser.frames.is_empty() {
        return next(SyntaxProgramStep::End);
    }
    next(SyntaxProgramStep::StatementDone(node, last))
}

/// The shape of the definition `open` with its `body`. The scope of its
/// parameters ends, and its name is one of the block around it from there on.
fn function_shape(
    source: &str,
    parser: &mut SyntaxParser,
    open: SyntaxDefinition,
    body: SyntaxFunctionBody,
) -> Result<SyntaxProgramShape> {
    parser.calls.restore(open.mark);
    parser.calls.declare(text_at(source, open.name)?);
    Ok(SyntaxProgramShape::Function {
        name: open.name,
        parameters: open.parameters,
        body,
    })
}

/// Completes the statement of `shape` over `range`, which ends with a value,
/// at `token`, the `;` or `}` after it. No statement may follow it in its block
/// when it is the `last`.
fn finish_statement(
    source: &str,
    parser: &mut SyntaxParser,
    shape: SyntaxProgramShape,
    range: SyntaxRange,
    last: bool,
    token: SyntaxToken,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    ends_statement(token)?;
    let node = parser.program_node(shape, range, context)?;
    end_statement(source, parser, node, last, token, context)
}

/// Adds the complete statement `node` to the block on top of the stack, and
/// applies `token`, the `;` or `}` after it. No statement may follow it in the
/// block when it is the `last`.
fn end_statement(
    source: &str,
    parser: &mut SyntaxParser,
    node: usize,
    last: bool,
    token: SyntaxToken,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    let mut block = match parser.frames.pop() {
        Some(SyntaxFrame::Program(SyntaxProgramFrame::Block(block))) => block,
        _ => return Err(internal(token.range)),
    };
    block.statements.push(node);
    if matches!(token.kind, SyntaxTokenKind::CloseBrace) {
        return close_block(source, parser, block, token.range.end, context);
    }
    if last {
        return Err(syntax(
            token.range,
            "no statement follows a `return` or an `if` in its block",
        ));
    }
    parser.open(SyntaxProgramFrame::Block(block));
    next(SyntaxProgramStep::Statement)
}

/// Checks that `token`, the one after a statement, is a `;` or the `}` of its
/// block.
fn ends_statement(token: SyntaxToken) -> Result<()> {
    match token.kind {
        SyntaxTokenKind::Semicolon | SyntaxTokenKind::Stop | SyntaxTokenKind::CloseBrace => Ok(()),
        _ => Err(syntax(token.range, "expected `;` or `}` after a statement")),
    }
}

/// Ends the reading at `token`, which must be the end of the input.
fn end_of_input(token: SyntaxToken) -> Result<Option<SyntaxStep>> {
    match token.kind {
        SyntaxTokenKind::End => Ok(None),
        _ => Err(syntax(token.range, "expected the end of the input")),
    }
}

/// Whether `token` is the word `word`.
fn is_word(source: &str, token: SyntaxToken, word: &str) -> Result<bool> {
    match token.kind {
        SyntaxTokenKind::Identifier | SyntaxTokenKind::Stop => {
            Ok(text_at(source, token.range)? == word)
        }
        _ => Ok(false),
    }
}

/// Checks that `token` is the word `word`, and fails with `message` if not.
fn expect_word(source: &str, token: SyntaxToken, word: &str, message: &str) -> Result<()> {
    if is_word(source, token, word)? {
        return Ok(());
    }
    Err(syntax(token.range, message))
}

/// The token `token`, an identifier or a `;` after a complete operand, as the
/// end of that operand, or `None` when the construct that holds the operand
/// does not await it there.
///
/// That construct is the innermost one that is no operation of the operand
/// itself. A `;` ends the value of a statement, `do` the source of a `for`, and
/// `then` the condition of an `if`. Every frame above the construct is passed
/// once: it is completed at the token that this returns, or the reading ends.
pub(super) fn awaited(
    source: &str,
    frames: &[SyntaxFrame],
    token: SyntaxToken,
) -> Result<Option<SyntaxToken>> {
    let mut index = frames.len();
    while index > 0 && is_operation(&frames[index - 1]) {
        index -= 1;
    }
    if index == 0 {
        return Ok(None);
    }
    let semicolon = matches!(token.kind, SyntaxTokenKind::Semicolon);
    let ends = match &frames[index - 1] {
        SyntaxFrame::Program(
            SyntaxProgramFrame::Expression
            | SyntaxProgramFrame::Let { .. }
            | SyntaxProgramFrame::Return { .. },
        ) => semicolon,
        // A function that is the whole input is no statement.
        SyntaxFrame::Program(SyntaxProgramFrame::Function(_)) => semicolon && index > 1,
        SyntaxFrame::Program(SyntaxProgramFrame::For(_)) => is_word(source, token, "do")?,
        SyntaxFrame::Program(SyntaxProgramFrame::If(_)) => is_word(source, token, "then")?,
        _ => false,
    };
    if !ends {
        return Ok(None);
    }
    Ok(Some(SyntaxToken {
        kind: SyntaxTokenKind::Stop,
        range: token.range,
    }))
}

/// Whether `frame` is an operation that its last operand completes: a unary
/// minus, a power, a chain or a comparison.
const fn is_operation(frame: &SyntaxFrame) -> bool {
    matches!(
        frame,
        SyntaxFrame::Negate { .. }
            | SyntaxFrame::Power { .. }
            | SyntaxFrame::Chain(_)
            | SyntaxFrame::ComparisonLeft { .. }
            | SyntaxFrame::ComparisonRight { .. }
    )
}

impl SyntaxParser<'_> {
    /// Opens the construct `frame` of a program.
    fn open(&mut self, frame: SyntaxProgramFrame) {
        self.frames.push(SyntaxFrame::Program(frame));
    }

    /// Completes the syntax node of `shape` over `range` and adds it to the
    /// nodes of the program.
    fn program_node(
        &mut self,
        shape: SyntaxProgramShape,
        range: SyntaxRange,
        context: &mut Context,
    ) -> Result<usize> {
        self.complete(range, context)?;
        Ok(self.push_node(shape, range))
    }

    /// Adds the node of `shape` over `range` to the nodes of the program, a
    /// syntax node that has been completed or a block, which is none, and
    /// returns its index.
    fn push_node(&mut self, shape: SyntaxProgramShape, range: SyntaxRange) -> usize {
        let node = self.program.len();
        self.program.push(SyntaxProgramNode { shape, range });
        node
    }

    /// The range of the node `node` of the program.
    fn program_range(&self, node: usize) -> Result<SyntaxRange> {
        match self.program.get(node) {
            Some(node) => Ok(node.range),
            None => Err(internal(SyntaxRange::new(self.position, self.position))),
        }
    }
}
