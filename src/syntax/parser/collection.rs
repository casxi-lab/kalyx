//! The collection literals of `literal_input`: lists, tuples, records and
//! maps, between brackets and as calls of their constructors.
//!
//! An open literal is one frame of the parser. Its elements, or the values of
//! its entries, are operands one level below the literal, whatever their
//! number. In `literal_input` every `(` that is not the `(` of a call opens
//! such a frame: when a `)` follows its first operand, the parentheses group
//! that operand as they do in the other start symbols, and when a `,` follows,
//! they are a tuple.
//!
//! A key is read, and compared with the keys before it, before its `:` and its
//! value. It is no expression, so it opens no level and is one syntax node.

use std::collections::BTreeSet;

use crate::number::{Integer, Rational};
use crate::term::is_digit;
use crate::value::MapKey;
use crate::{Context, Error, FaultKind, Result};

use super::super::lexer::{SyntaxToken, SyntaxTokenKind};
use super::super::string::string_text;
use super::super::tree::{SyntaxEntry, SyntaxLiteral, SyntaxRange, SyntaxShape, text_at};
use super::{
    NODE_CHARGE, SyntaxFrame, SyntaxParser, SyntaxPart, SyntaxStep, deeper, internal, operand,
    start_chain, syntax,
};

/// The kind of a collection literal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum SyntaxCollectionKind {
    /// Elements in order.
    List,
    /// Elements in order, of a tuple.
    Tuple,
    /// Entries whose keys are names.
    Record,
    /// Entries whose keys are truth values, integers and strings.
    Map,
}

/// How a collection literal is written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SyntaxCollectionForm {
    /// `[...]`, a list.
    Brackets,
    /// `(...)`, a tuple, or the parentheses around one operand.
    Parentheses,
    /// `{...}`, a record when its first key is a name other than `true` and
    /// `false`, and a map otherwise.
    Braces,
    /// `list(...)`, `tuple(...)`, `record(...)` or `map(...)`.
    Constructor,
}

/// An open collection literal whose elements or entries are being read.
#[derive(Debug)]
pub(super) struct SyntaxCollection {
    /// The kind; that of `{` is a map until its first key is read.
    kind: SyntaxCollectionKind,
    form: SyntaxCollectionForm,
    /// The first byte of the literal: its opening bracket or its head.
    start: usize,
    level: u64,
    item_level: u64,
    /// The nodes of the elements so far, for a list or a tuple.
    elements: Vec<usize>,
    /// The entries so far, for a record or a map.
    entries: Vec<SyntaxEntry>,
    /// The keys so far, with the one of the entry being read.
    keys: BTreeSet<MapKey>,
    /// The key of the entry whose value is being read.
    pending: Option<(MapKey, SyntaxRange)>,
}

impl SyntaxCollection {
    /// The bracket that closes the literal.
    const fn closing(&self) -> SyntaxTokenKind {
        match self.form {
            SyntaxCollectionForm::Brackets => SyntaxTokenKind::CloseBracket,
            SyntaxCollectionForm::Braces => SyntaxTokenKind::CloseBrace,
            SyntaxCollectionForm::Parentheses | SyntaxCollectionForm::Constructor => {
                SyntaxTokenKind::Close
            }
        }
    }

    /// Whether the closing bracket may stand where an element or an entry may
    /// start: before the first one, and after the `,` of the tuple `(e,)`.
    fn may_close(&self) -> bool {
        match self.form {
            SyntaxCollectionForm::Parentheses => self.elements.len() < 2,
            SyntaxCollectionForm::Brackets
            | SyntaxCollectionForm::Braces
            | SyntaxCollectionForm::Constructor => {
                self.elements.is_empty() && self.entries.is_empty()
            }
        }
    }
}

/// The kind of the collection whose constructor is called `name`, if any.
pub(super) fn constructor_kind(name: &str) -> Option<SyntaxCollectionKind> {
    match name {
        "list" => Some(SyntaxCollectionKind::List),
        "tuple" => Some(SyntaxCollectionKind::Tuple),
        "record" => Some(SyntaxCollectionKind::Record),
        "map" => Some(SyntaxCollectionKind::Map),
        _ => None,
    }
}

/// Opens the collection literal that `token`, a `[`, `(` or `{`, begins at
/// `level`.
pub(super) fn open_collection(
    parser: &mut SyntaxParser,
    token: SyntaxToken,
    level: u64,
    context: &mut Context,
) -> Result<SyntaxStep> {
    let (kind, form) = match token.kind {
        SyntaxTokenKind::OpenBracket => {
            (SyntaxCollectionKind::List, SyntaxCollectionForm::Brackets)
        }
        SyntaxTokenKind::OpenBrace => (SyntaxCollectionKind::Map, SyntaxCollectionForm::Braces),
        SyntaxTokenKind::Open => (
            SyntaxCollectionKind::Tuple,
            SyntaxCollectionForm::Parentheses,
        ),
        _ => return Err(internal(token.range)),
    };
    open_frame(parser, kind, form, token.range, token.range, level, context)
}

/// Opens the collection literal of `kind` after the `head` and the `open`
/// parenthesis of its constructor.
pub(super) fn open_constructor(
    parser: &mut SyntaxParser,
    kind: SyntaxCollectionKind,
    head: SyntaxRange,
    open: SyntaxRange,
    level: u64,
    context: &mut Context,
) -> Result<SyntaxStep> {
    let form = SyntaxCollectionForm::Constructor;
    open_frame(parser, kind, form, head, open, level, context)
}

/// Opens the frame of a collection literal that begins with `first` and whose
/// bracket is `open`, after the check of the level of its elements.
fn open_frame(
    parser: &mut SyntaxParser,
    kind: SyntaxCollectionKind,
    form: SyntaxCollectionForm,
    first: SyntaxRange,
    open: SyntaxRange,
    level: u64,
    context: &mut Context,
) -> Result<SyntaxStep> {
    let item_level = deeper(level, open, context)?;
    parser
        .frames
        .push(SyntaxFrame::Collection(SyntaxCollection {
            kind,
            form,
            start: first.start,
            level,
            item_level,
            elements: Vec::new(),
            entries: Vec::new(),
            keys: BTreeSet::new(),
            pending: None,
        }));
    Ok(SyntaxStep::CollectionElement)
}

/// Reads the next element or entry of the collection on top of
/// `parser.frames`, up to the first token of its operand, or the closing
/// bracket of the collection.
pub(super) fn collection_element(
    source: &str,
    parser: &mut SyntaxParser,
    context: &mut Context,
) -> Result<SyntaxStep> {
    let token = parser.token(source, context)?;
    let collection = match parser.frames.pop() {
        Some(SyntaxFrame::Collection(collection)) => collection,
        _ => return Err(internal(token.range)),
    };
    if token.kind == collection.closing() {
        if collection.may_close() {
            return finish_collection(parser, collection, token, context);
        }
        return Err(syntax(
            token.range,
            "unexpected trailing comma before the closing bracket",
        ));
    }
    let item_level = collection.item_level;
    match collection.kind {
        SyntaxCollectionKind::List | SyntaxCollectionKind::Tuple => {
            parser.frames.push(SyntaxFrame::Collection(collection));
            operand(source, parser, token, item_level, context)
        }
        SyntaxCollectionKind::Record | SyntaxCollectionKind::Map => {
            let collection = entry_key(source, parser, collection, token, context)?;
            parser.frames.push(SyntaxFrame::Collection(collection));
            Ok(SyntaxStep::Operand(item_level))
        }
    }
}

/// Applies `token` after the operand `part`, an element or the value of an
/// entry of `collection`.
pub(super) fn collection_step(
    parser: &mut SyntaxParser,
    mut collection: SyntaxCollection,
    part: SyntaxPart,
    token: SyntaxToken,
    context: &mut Context,
) -> Result<Option<SyntaxStep>> {
    match token.kind {
        SyntaxTokenKind::Plus
        | SyntaxTokenKind::Minus
        | SyntaxTokenKind::Star
        | SyntaxTokenKind::Slash => {
            parser.frames.push(SyntaxFrame::Collection(collection));
            start_chain(parser, part, token, context)
        }
        SyntaxTokenKind::Comma => {
            add_operand(parser, &mut collection, part, context)?;
            parser.frames.push(SyntaxFrame::Collection(collection));
            Ok(Some(SyntaxStep::CollectionElement))
        }
        kind if kind == collection.closing() => {
            if matches!(collection.form, SyntaxCollectionForm::Parentheses)
                && collection.elements.is_empty()
            {
                let enclosed = SyntaxPart {
                    node: part.node,
                    outer: SyntaxRange::new(collection.start, token.range.end),
                    level: collection.level,
                };
                return Ok(Some(SyntaxStep::Operator(enclosed)));
            }
            add_operand(parser, &mut collection, part, context)?;
            let next = finish_collection(parser, collection, token, context)?;
            Ok(Some(next))
        }
        _ => Err(syntax(
            token.range,
            "expected `,` or the closing bracket of the collection",
        )),
    }
}

/// Adds the complete operand `part` to `collection`: an element, or the value
/// of the entry whose key was read before it, which completes the entry.
fn add_operand(
    parser: &mut SyntaxParser,
    collection: &mut SyntaxCollection,
    part: SyntaxPart,
    context: &mut Context,
) -> Result<()> {
    match collection.pending.take() {
        Some((key, key_range)) => {
            let range = key_range.through(part.outer);
            parser.complete(range, context)?;
            collection.entries.push(SyntaxEntry {
                key,
                key_range,
                value: part.node,
                range,
            });
        }
        None => collection.elements.push(part.node),
    }
    Ok(())
}

/// Completes `collection` at its closing bracket `close`.
fn finish_collection(
    parser: &mut SyntaxParser,
    collection: SyntaxCollection,
    close: SyntaxToken,
    context: &mut Context,
) -> Result<SyntaxStep> {
    let literal = match collection.kind {
        SyntaxCollectionKind::List => SyntaxLiteral::List(collection.elements),
        SyntaxCollectionKind::Tuple => SyntaxLiteral::Tuple(collection.elements),
        SyntaxCollectionKind::Record => SyntaxLiteral::Record(collection.entries),
        SyntaxCollectionKind::Map => SyntaxLiteral::Map(collection.entries),
    };
    let range = SyntaxRange::new(collection.start, close.range.end);
    let shape = SyntaxShape::Literal(literal);
    let part = parser.node(shape, range, collection.level, context)?;
    Ok(SyntaxStep::Operator(part))
}

/// Reads the key that `token` begins and the `:` after it, and returns
/// `collection` with the key as that of its next entry.
///
/// The key is one syntax node; then its comparison with the keys before it
/// charges one unit and one per byte of its text.
///
/// # Errors
///
/// `Fault(Syntax)` for a token that starts no key of the collection or for a
/// missing `:`, and `Fault(InvalidBinding)` at a key that the collection
/// already has.
fn entry_key(
    source: &str,
    parser: &mut SyntaxParser,
    mut collection: SyntaxCollection,
    token: SyntaxToken,
    context: &mut Context,
) -> Result<SyntaxCollection> {
    if opens_record(source, &collection, token)? {
        collection.kind = SyntaxCollectionKind::Record;
    }
    let (key, range) = match collection.kind {
        SyntaxCollectionKind::Record => {
            let key = record_key(source, collection.form, token)?;
            (key, token.range)
        }
        _ => map_key(source, parser, token, context)?,
    };
    parser.complete(range, context)?;
    let charge = NODE_CHARGE.saturating_add(text_bytes(&key));
    context.charge_at(charge, range.span())?;
    if !collection.keys.insert(key.clone()) {
        return Err(Error::new(
            FaultKind::InvalidBinding,
            range.span(),
            "a collection literal has this key already",
        ));
    }
    collection.pending = Some((key, range));
    let colon = parser.token(source, context)?;
    if !matches!(colon.kind, SyntaxTokenKind::Colon) {
        return Err(syntax(colon.range, "expected `:` after a key"));
    }
    Ok(collection)
}

/// Whether `token` is the first key of `{` and makes it a record: a name other
/// than `true` and `false`.
fn opens_record(source: &str, collection: &SyntaxCollection, token: SyntaxToken) -> Result<bool> {
    if !matches!(collection.form, SyntaxCollectionForm::Braces)
        || !collection.entries.is_empty()
        || !matches!(token.kind, SyntaxTokenKind::Identifier)
    {
        return Ok(false);
    }
    Ok(truth_key(text_at(source, token.range)?).is_none())
}

/// The key `true` or `false` that `name` writes, if any.
fn truth_key(name: &str) -> Option<MapKey> {
    match name {
        "true" => Some(MapKey::Bool(true)),
        "false" => Some(MapKey::Bool(false)),
        _ => None,
    }
}

/// The record key `token`: a name, which between braces is not `true` or
/// `false`, the keys of a map there.
fn record_key(source: &str, form: SyntaxCollectionForm, token: SyntaxToken) -> Result<MapKey> {
    if !matches!(token.kind, SyntaxTokenKind::Identifier) {
        return Err(syntax(
            token.range,
            "expected a name as the key of a record",
        ));
    }
    let name = text_at(source, token.range)?;
    if matches!(form, SyntaxCollectionForm::Braces) && truth_key(name).is_some() {
        return Err(syntax(
            token.range,
            "a record between braces has no key `true` or `false`",
        ));
    }
    Ok(MapKey::Text(String::from(name)))
}

/// The map key that `token` begins, with its range: a truth value, an integer
/// with an optional `-` in front, or a string.
fn map_key(
    source: &str,
    parser: &mut SyntaxParser,
    token: SyntaxToken,
    context: &mut Context,
) -> Result<(MapKey, SyntaxRange)> {
    match token.kind {
        SyntaxTokenKind::Identifier => match truth_key(text_at(source, token.range)?) {
            Some(key) => Ok((key, token.range)),
            None => Err(not_a_map_key(token.range)),
        },
        SyntaxTokenKind::Text => {
            let text = string_text(source, token.range)?;
            Ok((MapKey::Text(text), token.range))
        }
        SyntaxTokenKind::Number => {
            let value = integer_key(source, token, context)?;
            Ok((MapKey::Integer(value), token.range))
        }
        SyntaxTokenKind::Minus => {
            let digits = parser.token(source, context)?;
            let value = integer_key(source, digits, context)?;
            Ok((
                MapKey::Integer(value.negated()),
                token.range.through(digits.range),
            ))
        }
        _ => Err(not_a_map_key(token.range)),
    }
}

/// The integer that the digits `token` write.
///
/// The form of the key comes before its value: a number with a point, such as
/// `1.0`, is no integer key whatever it is worth, so its digits are neither
/// checked against `max_integer_bits` nor charged. Text that is no number
/// literal at all fails as it does in an operand, where it charges no digits
/// either.
fn integer_key(source: &str, token: SyntaxToken, context: &mut Context) -> Result<Integer> {
    if !matches!(token.kind, SyntaxTokenKind::Number) {
        return Err(not_a_map_key(token.range));
    }
    let text = text_at(source, token.range)?;
    if has_fraction(text) {
        return Err(not_a_map_key(token.range));
    }
    let value = Rational::literal_at(text, token.range.start, context)?;
    Ok(value.numerator().clone())
}

/// Whether `text` is a number literal with a point: digits on both sides of
/// one point.
fn has_fraction(text: &str) -> bool {
    match text.split_once('.') {
        Some((integer, fraction)) => is_digits(integer) && is_digits(fraction),
        None => false,
    }
}

/// Whether `text` is one or more digits.
fn is_digits(text: &str) -> bool {
    let bytes = text.as_bytes();
    let mut index = 0;
    while index < bytes.len() && is_digit(bytes[index]) {
        index += 1;
    }
    index > 0 && index == bytes.len()
}

/// The bytes of the text of `key`, none for a truth value or an integer.
fn text_bytes(key: &MapKey) -> u64 {
    match key {
        MapKey::Text(text) => text.len() as u64,
        MapKey::Bool(_) | MapKey::Integer(_) => 0,
    }
}

/// The syntax error of a token at `range` that is no key of a map.
fn not_a_map_key(range: SyntaxRange) -> Error {
    syntax(
        range,
        "expected `true`, `false`, an integer or a string as the key of a map",
    )
}
