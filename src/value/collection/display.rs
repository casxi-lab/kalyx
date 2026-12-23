//! The canonical display of collection values, in the constructor forms of the
//! input grammar (`docs/semantics.md`): `list(1, 2)`, `tuple(1)`,
//! `record(a: 1)`, `map(true: 1, 2: 3, "c": 4)` and quoted strings.
//!
//! A container is written by one loop over one stack of the containers that
//! are open, so nesting takes no native recursion: an atom of a tree is never
//! a collection value and writes itself. Every step charges one unit, and
//! every piece of text is charged as output before it is written.

use crate::number::Integer;
use crate::value::Value;
use crate::value::polynomial::push_charged;
use crate::{Context, LimitField, Result};

use super::MapKey;
use super::tree::Tree;

/// The names written before the elements of a container.
#[derive(Clone, Copy)]
pub(super) enum Names<'a> {
    /// The elements of a list or tuple have none.
    Absent,
    /// The keys of a record, written as they are.
    Fields(&'a [String]),
    /// The keys of a map, written as literals.
    Keys(&'a [MapKey]),
}

/// A container being written: its names, its elements and the position of the
/// next one to write.
type Writing<'a> = (Names<'a>, &'a [Tree<Value>], usize);

/// Appends the container that starts with `opening`, such as `list(`, and
/// holds `items` under `names`.
pub(super) fn write_container(
    opening: &str,
    names: Names<'_>,
    items: &[Tree<Value>],
    out: &mut String,
    context: &mut Context,
) -> Result<()> {
    push_charged(out, opening, context)?;
    let mut frames: Vec<Writing<'_>> = Vec::new();
    frames.push((names, items, 0));
    while let Some((names, items, next)) = frames.pop() {
        context.charge(1)?;
        if next < items.len() {
            frames.push((names, items, next + 1));
            write_name(names, next, out, context)?;
            match &items[next] {
                Tree::Atom(value) => value.0.payload.write_display(out, context)?,
                Tree::Text(text) => write_quoted(text, out, context)?,
                Tree::List(children) => {
                    push_charged(out, "list(", context)?;
                    frames.push((Names::Absent, children, 0));
                }
                Tree::Tuple(children) => {
                    push_charged(out, "tuple(", context)?;
                    frames.push((Names::Absent, children, 0));
                }
                Tree::Record(keys, children) => {
                    push_charged(out, "record(", context)?;
                    frames.push((Names::Fields(keys), children, 0));
                }
                Tree::Map(keys, children) => {
                    push_charged(out, "map(", context)?;
                    frames.push((Names::Keys(keys), children, 0));
                }
            }
        } else {
            push_charged(out, ")", context)?;
        }
    }
    Ok(())
}

/// Appends what comes before the element at `position` of a container: the
/// separator after an earlier element, and the name with its colon.
fn write_name(
    names: Names<'_>,
    position: usize,
    out: &mut String,
    context: &mut Context,
) -> Result<()> {
    if position > 0 {
        push_charged(out, ", ", context)?;
    }
    match names {
        Names::Absent => return Ok(()),
        Names::Fields(keys) => push_charged(out, &keys[position], context)?,
        Names::Keys(keys) => match &keys[position] {
            MapKey::Bool(false) => push_charged(out, "false", context)?,
            MapKey::Bool(true) => push_charged(out, "true", context)?,
            MapKey::Integer(integer) => write_integer(integer, out, context)?,
            MapKey::Text(text) => write_quoted(text, out, context)?,
        },
    }
    push_charged(out, ": ", context)
}

/// Appends the decimal text of an integer, after checking its bits against
/// `max_integer_bits`, which bounds the work of the conversion.
pub(super) fn write_integer(
    integer: &Integer,
    out: &mut String,
    context: &mut Context,
) -> Result<()> {
    context.check(LimitField::IntegerBits, integer.bits())?;
    push_charged(out, &integer.to_string(), context)
}

/// Appends `text` between double quotes, with its escapes.
pub(super) fn write_quoted(text: &str, out: &mut String, context: &mut Context) -> Result<()> {
    push_charged(out, "\"", context)?;
    let mut index = 0;
    while let Some(character) = text[index..].chars().next() {
        write_character(character, out, context)?;
        index += character.len_utf8();
    }
    push_charged(out, "\"", context)
}

/// Appends one character of a string: `"`, `\`, the line feed, the carriage
/// return and the tab by their short escapes, any other control character as
/// `\u{...}` in lowercase hexadecimal, and every other character as it is.
fn write_character(character: char, out: &mut String, context: &mut Context) -> Result<()> {
    match character {
        '"' => push_charged(out, "\\\"", context),
        '\\' => push_charged(out, "\\\\", context),
        '\n' => push_charged(out, "\\n", context),
        '\r' => push_charged(out, "\\r", context),
        '\t' => push_charged(out, "\\t", context),
        control if control.is_control() => {
            let escape = format!("\\u{{{:x}}}", u32::from(control));
            push_charged(out, &escape, context)
        }
        other => {
            context.charge_output(other.len_utf8() as u64)?;
            out.push(other);
            Ok(())
        }
    }
}
