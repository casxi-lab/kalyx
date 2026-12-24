//! The tokens of the input syntax.
//!
//! The lexer reads one token at a time, when the parser asks for it, so its
//! errors come in reading order. Whitespace (space, tab, line feed, form feed
//! and carriage return) separates tokens and is otherwise skipped. A token is
//! one of the operators `+ - * / ^`, a comparison operator `== != < <= > >=`,
//! a binding sign `=`, a comma `,`, a parenthesis `( )`, an identifier, a
//! number literal or the end of the input:
//!
//! - an identifier follows the rule of symbol names of the term core: an
//!   ASCII letter or `_`, then ASCII letters, digits and `_`;
//! - a number literal starts with a digit or a point and runs over every
//!   ASCII letter, digit, `_` and point that follows, so the whole run is one
//!   token, which the parser converts with the decimal literal function of the
//!   exact numbers. Only the forms `1` and `1.5` are valid in this release,
//!   and every other run, such as `.5`, `1.`, `1e3` or `2x`, is a syntax error
//!   inside one literal, never two operands;
//! - two-byte operators (`==`, `!=`, `<=`, `>=`) are scanned greedily, so a
//!   `!` is a token of its own only where no `=` follows it.
//!
//! Which characters start a token depends on the [`LexMode`] of the start
//! symbol: the colon is a token of assumption scopes and of literals, `&` and
//! a `!` that no `=` follows are tokens of assumption scopes alone, and the
//! brackets `[ ] { }`, `:=`, `;` and the string literals of the [`string`]
//! module are tokens of literals, user functions and programs alone.
//!
//! [`string`]: super::string
//!
//! After the word `run` that starts a command, [`command_name`] reads the name
//! of the command, such as `iter-range`, as one token. Nowhere else is a `-`
//! part of a name. Whether a call form or a command starts at a word is
//! decided by [`call_follows`], which looks at the bytes after the word, reads
//! no token and charges nothing.
//!
//! Every other character starts no token and is a syntax error with the span
//! of the whole character. Each token charges one work unit per byte that it
//! reads, its leading whitespace included, and the end of the input one unit
//! more, after the token is scanned and before it is returned.

use crate::term::{character_length, continues_name, is_digit, starts_name};
use crate::{Context, Error, FaultKind, Result};

use super::string::string_end;
use super::tree::SyntaxRange;

/// The set of tokens that a start symbol reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum LexMode {
    /// The tokens of expressions, conditions, bindings, real sets, number
    /// fields and field elements.
    Core,
    /// The tokens of `Core`, `:`, `&` and a `!` that no `=` follows, for
    /// assumption scopes.
    Scope,
    /// The tokens of `Core`, `[`, `]`, `{`, `}`, `:`, `:=`, `;` and string
    /// literals, for collection and string literals, user functions, programs
    /// and calls.
    Extended,
}

/// The kind of a token.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum SyntaxTokenKind {
    /// A number literal: a run that starts with a digit or a point.
    Number,
    /// An identifier.
    Identifier,
    /// `+`.
    Plus,
    /// `-`.
    Minus,
    /// `*`.
    Star,
    /// `/`.
    Slash,
    /// `^`.
    Caret,
    /// `(`.
    Open,
    /// `)`.
    Close,
    /// `,`.
    Comma,
    /// `=`.
    Assign,
    /// `==`.
    Equal,
    /// `!=`.
    NotEqual,
    /// `<`.
    Less,
    /// `<=`.
    LessEqual,
    /// `>`.
    Greater,
    /// `>=`.
    GreaterEqual,
    /// `:` (not in [`LexMode::Core`]).
    Colon,
    /// `&` (only in [`LexMode::Scope`], like the token below).
    Ampersand,
    /// `!` that no `=` follows.
    Bang,
    /// `:=` (only in [`LexMode::Extended`], like the tokens below).
    Define,
    /// `;`.
    Semicolon,
    /// `[`.
    OpenBracket,
    /// `]`.
    CloseBracket,
    /// `{`.
    OpenBrace,
    /// `}`.
    CloseBrace,
    /// A string literal, with its quotes.
    Text,
    /// The end of the input, with an empty range at its end.
    End,
    /// A `;`, `do` or `then` that ends the operand before it. The lexer reads
    /// a [`SyntaxTokenKind::Semicolon`] or an identifier; the parser gives the
    /// token this kind where the construct that holds the operand awaits it.
    Stop,
}

/// A token: its kind and its range in the source.
#[derive(Clone, Copy, Debug)]
pub(super) struct SyntaxToken {
    pub(super) kind: SyntaxTokenKind,
    pub(super) range: SyntaxRange,
}

/// Reads the token that follows byte `*position` of `source`, after the
/// whitespace before it, and moves `*position` to the end of the token.
///
/// Recognizes the tokens of `mode`; a character that starts none of them, such
/// as `:` in [`LexMode::Core`], fails without charging. Scans the token, then
/// charges one unit per byte from `*position` to the end of the token, and one
/// more at the end of the input.
///
/// # Errors
///
/// `Fault(Syntax)` for a character that starts no token, with the span of
/// the character, and for a malformed string literal; the request failures of
/// the charge, with the span of the token.
pub(super) fn next_token(
    source: &str,
    position: &mut usize,
    mode: LexMode,
    context: &mut Context,
) -> Result<SyntaxToken> {
    let bytes = source.as_bytes();
    let start = skip_whitespace(bytes, *position);
    let token = token_at(source, start, mode)?;
    let read = token.range.end.saturating_sub(*position) as u64;
    let charge = if is_end(token.kind) {
        read.saturating_add(1)
    } else {
        read
    };
    context.charge_at(charge, token.range.span())?;
    *position = token.range.end;
    Ok(token)
}

/// Reads the name of a command that follows byte `*position` of `source`, and
/// moves `*position` to its end: a name, and after it every `-` that a letter,
/// a digit or `_` follows, with those characters. The caller has asked
/// [`call_follows`], so a name follows.
///
/// Charges one unit per byte from `*position` to the end of the name, as
/// [`next_token`] does.
///
/// # Errors
///
/// The request failures of the charge, with the span of the name.
pub(super) fn command_name(
    source: &str,
    position: &mut usize,
    context: &mut Context,
) -> Result<SyntaxToken> {
    let bytes = source.as_bytes();
    let start = skip_whitespace(bytes, *position);
    let name = token(
        SyntaxTokenKind::Identifier,
        start,
        command_name_end(bytes, start),
    );
    let read = name.range.end.saturating_sub(*position) as u64;
    context.charge_at(read, name.range.span())?;
    *position = name.range.end;
    Ok(name)
}

/// Whether a name and a `(` after it follow byte `position` of `source`, with
/// any whitespace before each, where the name is that of a function or, when
/// `command` is set, that of a command. No function or command of that name
/// need exist.
pub(super) fn call_follows(source: &str, position: usize, command: bool) -> bool {
    let bytes = source.as_bytes();
    let start = skip_whitespace(bytes, position);
    let end = if command {
        command_name_end(bytes, start)
    } else {
        name_end(bytes, start)
    };
    end > start
        && starts_name(bytes[start])
        && matches!(bytes.get(skip_whitespace(bytes, end)), Some(b'('))
}

/// Whether `kind` is the end of the input.
const fn is_end(kind: SyntaxTokenKind) -> bool {
    matches!(kind, SyntaxTokenKind::End)
}

/// The position of the first byte at or after `start` that is not
/// whitespace, or the end of `bytes`.
fn skip_whitespace(bytes: &[u8], start: usize) -> usize {
    let mut index = start;
    while index < bytes.len() && is_whitespace(bytes[index]) {
        index += 1;
    }
    index
}

/// The token that starts at byte `start`, which is not whitespace and starts
/// a character.
fn token_at(source: &str, start: usize, mode: LexMode) -> Result<SyntaxToken> {
    let bytes = source.as_bytes();
    let byte = match bytes.get(start) {
        Some(byte) => *byte,
        None => return Ok(token(SyntaxTokenKind::End, start, start)),
    };
    match byte {
        b'+' => Ok(single(SyntaxTokenKind::Plus, start)),
        b'-' => Ok(single(SyntaxTokenKind::Minus, start)),
        b'*' => Ok(single(SyntaxTokenKind::Star, start)),
        b'/' => Ok(single(SyntaxTokenKind::Slash, start)),
        b'^' => Ok(single(SyntaxTokenKind::Caret, start)),
        b'(' => Ok(single(SyntaxTokenKind::Open, start)),
        b')' => Ok(single(SyntaxTokenKind::Close, start)),
        b',' => Ok(single(SyntaxTokenKind::Comma, start)),
        b':' => match mode {
            LexMode::Core => Err(unknown_character(start, byte)),
            LexMode::Scope => Ok(single(SyntaxTokenKind::Colon, start)),
            LexMode::Extended => {
                if next_is_equal(bytes, start) {
                    Ok(double(SyntaxTokenKind::Define, start))
                } else {
                    Ok(single(SyntaxTokenKind::Colon, start))
                }
            }
        },
        b'=' => {
            if next_is_equal(bytes, start) {
                Ok(double(SyntaxTokenKind::Equal, start))
            } else {
                Ok(single(SyntaxTokenKind::Assign, start))
            }
        }
        b'!' => {
            if next_is_equal(bytes, start) {
                Ok(double(SyntaxTokenKind::NotEqual, start))
            } else {
                match mode {
                    LexMode::Scope => Ok(single(SyntaxTokenKind::Bang, start)),
                    LexMode::Core | LexMode::Extended => Err(unknown_character(start, byte)),
                }
            }
        }
        b'&' => match mode {
            LexMode::Scope => Ok(single(SyntaxTokenKind::Ampersand, start)),
            LexMode::Core | LexMode::Extended => Err(unknown_character(start, byte)),
        },
        b'<' => {
            if next_is_equal(bytes, start) {
                Ok(double(SyntaxTokenKind::LessEqual, start))
            } else {
                Ok(single(SyntaxTokenKind::Less, start))
            }
        }
        b'>' => {
            if next_is_equal(bytes, start) {
                Ok(double(SyntaxTokenKind::GreaterEqual, start))
            } else {
                Ok(single(SyntaxTokenKind::Greater, start))
            }
        }
        _ => match mode {
            LexMode::Core | LexMode::Scope => run_at(bytes, start, byte),
            LexMode::Extended => extended_at(source, start, byte),
        },
    }
}

/// The token that starts with `byte` at `start` in [`LexMode::Extended`]: one
/// of its own, or a literal or identifier as in the other modes.
fn extended_at(source: &str, start: usize, byte: u8) -> Result<SyntaxToken> {
    match byte {
        b';' => Ok(single(SyntaxTokenKind::Semicolon, start)),
        b'[' => Ok(single(SyntaxTokenKind::OpenBracket, start)),
        b']' => Ok(single(SyntaxTokenKind::CloseBracket, start)),
        b'{' => Ok(single(SyntaxTokenKind::OpenBrace, start)),
        b'}' => Ok(single(SyntaxTokenKind::CloseBrace, start)),
        b'"' => {
            let end = string_end(source, start)?;
            Ok(token(SyntaxTokenKind::Text, start, end))
        }
        _ => run_at(source.as_bytes(), start, byte),
    }
}

/// Whether the byte right after `start` is `=`.
fn next_is_equal(bytes: &[u8], start: usize) -> bool {
    match bytes.get(start.saturating_add(1)) {
        Some(next) => *next == b'=',
        None => false,
    }
}

/// The literal or identifier that starts with `byte` at `start`.
fn run_at(bytes: &[u8], start: usize, byte: u8) -> Result<SyntaxToken> {
    if is_digit(byte) || byte == b'.' {
        Ok(token(
            SyntaxTokenKind::Number,
            start,
            literal_end(bytes, start),
        ))
    } else if starts_name(byte) {
        Ok(token(
            SyntaxTokenKind::Identifier,
            start,
            name_end(bytes, start),
        ))
    } else {
        Err(unknown_character(start, byte))
    }
}

/// The syntax error of a character starting with `byte` at `start` that
/// starts no token.
fn unknown_character(start: usize, byte: u8) -> Error {
    // The lexer passed whole tokens and whitespace before `start`, so `start`
    // starts a character, and `byte` gives its length.
    let range = SyntaxRange::new(start, start.saturating_add(character_length(byte)));
    Error::new(
        FaultKind::Syntax,
        range.span(),
        "a character that is not part of the input syntax",
    )
}

/// The end of the run of a number literal that starts at `start`: every
/// ASCII letter, digit, `_` and point that follows.
fn literal_end(bytes: &[u8], start: usize) -> usize {
    let mut index = start;
    while index < bytes.len() && continues_literal(bytes[index]) {
        index += 1;
    }
    index
}

/// The end of the identifier that starts at `start`.
fn name_end(bytes: &[u8], start: usize) -> usize {
    let mut index = start;
    while index < bytes.len() && continues_name(bytes[index]) {
        index += 1;
    }
    index
}

/// The end of the name of a command that starts at `start`.
fn command_name_end(bytes: &[u8], start: usize) -> usize {
    let mut index = start;
    while index < bytes.len() && (continues_name(bytes[index]) || joins_names(bytes, index)) {
        index += 1;
    }
    index
}

/// Whether the byte at `index` is a `-` that a letter, a digit or `_` follows.
fn joins_names(bytes: &[u8], index: usize) -> bool {
    match bytes.get(index.saturating_add(1)) {
        Some(next) => bytes[index] == b'-' && continues_name(*next),
        None => false,
    }
}

/// Whether `byte` continues the run of a number literal: an ASCII letter,
/// digit, `_` or point.
const fn continues_literal(byte: u8) -> bool {
    continues_name(byte) || byte == b'.'
}

/// Whether `byte` is whitespace: space, tab, line feed, form feed or
/// carriage return.
const fn is_whitespace(byte: u8) -> bool {
    matches!(byte, b' ' | b'\t' | b'\n' | b'\x0C' | b'\r')
}

/// The token of `kind` over the bytes from `start` up to `end`.
const fn token(kind: SyntaxTokenKind, start: usize, end: usize) -> SyntaxToken {
    SyntaxToken {
        kind,
        range: SyntaxRange::new(start, end),
    }
}

/// The token of `kind` over the one byte at `start`.
const fn single(kind: SyntaxTokenKind, start: usize) -> SyntaxToken {
    token(kind, start, start + 1)
}

/// The token of `kind` over the two bytes starting at `start`.
const fn double(kind: SyntaxTokenKind, start: usize) -> SyntaxToken {
    token(kind, start, start + 2)
}
