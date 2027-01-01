//! The keys of records and maps on the wire. A key is written before its value,
//! and the keys of one value stand in strictly ascending order, so each is
//! compared with the one before it as soon as it was read.

use std::cmp::Ordering;

use super::codes::{BOOL_KEY, INTEGER_KEY, TEXT_KEY, flag_from_code};
use super::invalid;
use super::reader::Reader;
use super::writer::Writer;
use crate::value::{Key, MapKey, compare_keys};
use crate::{Context, LimitField, Result};

/// Reads the key of a record, which follows the key `previous`.
///
/// # Errors
///
/// As [`Reader::identifier`], `Fault(InvalidEncoding)` for a key that is not
/// above `previous`, and the request failures of the comparison.
pub(super) fn read_name_after(
    previous: Option<&String>,
    reader: &mut Reader<'_>,
    context: &mut Context,
) -> Result<String> {
    let name = String::from(reader.identifier(context)?);
    check_ascending(previous, &name, context)?;
    Ok(name)
}

/// Reads the key of a map, which follows the key `previous`.
///
/// # Errors
///
/// As [`read_key`], `Fault(InvalidEncoding)` for a key that is not above
/// `previous`, and the request failures of the comparison.
pub(super) fn read_key_after(
    previous: Option<&MapKey>,
    reader: &mut Reader<'_>,
    context: &mut Context,
) -> Result<MapKey> {
    let key = read_key(reader, context)?;
    check_ascending(previous, &key, context)?;
    Ok(key)
}

/// Reads the key of a map, whatever stands before it.
///
/// # Errors
///
/// As [`Reader::integer`] and [`Reader::text`], and `Fault(InvalidEncoding)` for
/// an unassigned key tag and another byte of a truth value.
pub(super) fn read_key(reader: &mut Reader<'_>, context: &Context) -> Result<MapKey> {
    match reader.byte()? {
        BOOL_KEY => Ok(MapKey::Bool(flag_from_code(reader.byte()?)?)),
        INTEGER_KEY => Ok(MapKey::Integer(reader.integer(context)?)),
        TEXT_KEY => Ok(MapKey::Text(String::from(reader.text(context)?))),
        _ => Err(invalid("unassigned tag of a map key")),
    }
}

/// Rejects a key that is not above the one before it.
fn check_ascending<K: Key>(previous: Option<&K>, key: &K, context: &mut Context) -> Result<()> {
    match previous {
        Some(previous) if compare_keys(previous, key, context)? != Ordering::Less => {
            Err(invalid("the keys of a record or a map are not ascending"))
        }
        Some(_) | None => Ok(()),
    }
}

/// Compares the parts of `key` with their limits: the bits of an integer and
/// the bytes of a string.
///
/// # Errors
///
/// `ResourceLimit` for `max_integer_bits` or `max_input_bytes`.
pub(super) fn check_key(key: &MapKey, context: &Context) -> Result<()> {
    match key {
        MapKey::Bool(_) => Ok(()),
        MapKey::Integer(value) => context.check(LimitField::IntegerBits, value.bits()),
        MapKey::Text(text) => context.check(LimitField::InputBytes, text.len() as u64),
    }
}

/// Writes the tag and the payload of the map key `key`.
///
/// # Errors
///
/// As [`Writer::natural`].
pub(super) fn write_key(key: &MapKey, writer: &mut Writer, context: &mut Context) -> Result<()> {
    match key {
        MapKey::Bool(value) => writer.append(&[BOOL_KEY, u8::from(*value)], context),
        MapKey::Integer(value) => {
            writer.byte(INTEGER_KEY, context)?;
            writer.integer(value, context)
        }
        MapKey::Text(text) => {
            writer.byte(TEXT_KEY, context)?;
            writer.text(text, context)
        }
    }
}
