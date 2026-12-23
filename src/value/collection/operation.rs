//! The operations on collection values: length, element, slice,
//! concatenation, field, lookup and the test for a key.
//!
//! An operation is a method of [`Value`] and first checks the kinds of its
//! operands, before any charge, position or key. The cost of a result that is
//! a value comes from the stored forms or the cached costs of the operands; it
//! is checked against the limits and charged before anything is copied, as in
//! the constructors. The operands are not checked again: each was admitted
//! when it was made. Equality is the operation
//! [`Value::equal`](crate::value::Value::equal), which takes values of every
//! kind.

use crate::context::Storage;
use crate::value::Value;
use crate::{Context, Error, FaultKind, Result};

use super::text::{char_count, char_offset, concat_text, text_slice};
use super::tree::{self, SliceBounds, Tree};
use super::{List, MapKey, OUT_OF_RANGE, Text, Tuple, admitted, charge_copy, element, unsupported};

/// The contents of a value whose elements have positions.
enum Elements<'a> {
    Text(&'a str),
    List(&'a [Tree<Value>]),
    Tuple(&'a [Tree<Value>]),
}

/// The operations on collection values. Positions count from zero, and the
/// positions of a string count its characters, the Unicode scalar values.
impl Value {
    /// The number of the characters of a string, of the elements of a list or
    /// tuple, or of the entries of a record or map. Charges one unit for every
    /// byte of a string, and one unit otherwise.
    ///
    /// ```
    /// use kalyx::context::CancelFlag;
    /// use kalyx::value::{Text, Value};
    /// use kalyx::{Context, ErrorKind, FaultKind, Limits, Truth};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// let left = Value::from_text(Text::new("aé", &mut context)?, &mut context)?;
    /// let right = Value::from_text(Text::new("中", &mut context)?, &mut context)?;
    /// let joined = left.concatenate(&right, &mut context)?;
    /// assert_eq!(joined.length(&mut context)?, 3);
    /// let middle = joined.slice(1, 3, &mut context)?;
    /// assert_eq!(middle.display(&mut context)?, "\"é中\"");
    /// let first = middle.element(0, &mut context)?;
    /// assert_eq!(first.display(&mut context)?, "\"é\"");
    ///
    /// let truth = Value::from_truth(Truth::True, &mut context)?;
    /// let error = truth.length(&mut context).unwrap_err();
    /// assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Unsupported));
    /// # Ok::<(), kalyx::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// `Fault(Unsupported)` for a value of any other kind; `ResourceLimit`
    /// when the charge exceeds `max_work`; and `Cancelled` or
    /// `DeadlineExceeded` on interruption.
    pub fn length(&self, context: &mut Context) -> Result<usize> {
        let length = if let Some(text) = self.as_text() {
            return char_count(text.as_str(), context);
        } else if let Some(list) = self.as_list() {
            list.len()
        } else if let Some(tuple) = self.as_tuple() {
            tuple.len()
        } else if let Some(record) = self.as_record() {
            record.len()
        } else if let Some(map) = self.as_map() {
            map.len()
        } else {
            return Err(unsupported("length: the value is not a collection value"));
        };
        context.charge(1)?;
        Ok(length)
    }

    /// The character of a string at `position`, as a string, or a copy of the
    /// element of a list or tuple at `position`.
    ///
    /// # Errors
    ///
    /// `Fault(Unsupported)` for a value of any other kind, and then when
    /// `position` is not below the length; otherwise as
    /// [`from_truth`](Self::from_truth), for the cost of the result.
    pub fn element(&self, position: usize, context: &mut Context) -> Result<Self> {
        match elements(self) {
            Some(Elements::Text(text)) => character(text, position, context),
            Some(Elements::List(items) | Elements::Tuple(items)) => {
                element(items, position, context)
            }
            None => Err(unsupported(
                "element access: the value is not a string, a list or a tuple",
            )),
        }
    }

    /// The part of a string, list or tuple from the position `start` up to
    /// but excluding `end`, as a value of the same kind.
    ///
    /// # Errors
    ///
    /// `Fault(Unsupported)` for a value of any other kind, and then when
    /// `end` is above the length; then `Fault(InvalidInterval)` when `start`
    /// is above `end`; otherwise as [`from_truth`](Self::from_truth), for the
    /// cost of the result.
    pub fn slice(&self, start: usize, end: usize, context: &mut Context) -> Result<Self> {
        match elements(self) {
            Some(Elements::Text(text)) => {
                context.charge(1)?;
                check_range(char_count(text, context)?, start, end)?;
                characters(text, start, end, context)
            }
            Some(Elements::List(items)) => {
                let items = items_between(items, start, end, context)?;
                Self::from_list(List(items), context)
            }
            Some(Elements::Tuple(items)) => {
                let items = items_between(items, start, end, context)?;
                Self::from_tuple(Tuple(items), context)
            }
            None => Err(unsupported(
                "slice: the value is not a string, a list or a tuple",
            )),
        }
    }

    /// The contents of this value followed by those of `other`, for two
    /// strings, two lists or two tuples.
    ///
    /// # Errors
    ///
    /// `Fault(Unsupported)` for two values of any other kinds; otherwise as
    /// [`from_truth`](Self::from_truth), for the cost of the result.
    pub fn concatenate(&self, other: &Self, context: &mut Context) -> Result<Self> {
        match (elements(self), elements(other)) {
            (Some(Elements::Text(left)), Some(Elements::Text(right))) => {
                admit_joined(self, other, context)?;
                Self::from_text(Text(concat_text(left, right, context)?), context)
            }
            (Some(Elements::List(left)), Some(Elements::List(right))) => {
                admit_joined(self, other, context)?;
                let items = tree::concat_items(left, right, context)?;
                Self::from_list(List(items), context)
            }
            (Some(Elements::Tuple(left)), Some(Elements::Tuple(right))) => {
                admit_joined(self, other, context)?;
                let items = tree::concat_items(left, right, context)?;
                Self::from_tuple(Tuple(items), context)
            }
            _ => Err(unsupported(
                "concatenation: the values are not two strings, two lists or two tuples",
            )),
        }
    }

    /// A copy of the value of the field `name` of a record.
    ///
    /// # Errors
    ///
    /// `Fault(Unsupported)` for a value of any other kind, and then when the
    /// record has no such field; otherwise as
    /// [`from_truth`](Self::from_truth), for the cost of the result.
    pub fn field(&self, name: &str, context: &mut Context) -> Result<Self> {
        match self.as_record() {
            Some(record) => record.get(name, context),
            None => Err(unsupported("field access: the value is not a record")),
        }
    }

    /// A copy of the value of the entry of a map whose key is `key`.
    ///
    /// # Errors
    ///
    /// `Fault(Unsupported)` for a value of any other kind, and then when no
    /// entry has this key; otherwise as [`from_truth`](Self::from_truth), for
    /// the cost of the result.
    pub fn lookup(&self, key: &MapKey, context: &mut Context) -> Result<Self> {
        match self.as_map() {
            Some(map) => map.get(key, context),
            None => Err(unsupported("lookup: the value is not a map")),
        }
    }

    /// Whether a map has an entry whose key is `key`. A missing key is the
    /// answer `false` and no error.
    ///
    /// # Errors
    ///
    /// As [`length`](Self::length), with `Fault(Unsupported)` for a value
    /// that is not a map.
    pub fn contains_key(&self, key: &MapKey, context: &mut Context) -> Result<bool> {
        match self.as_map() {
            Some(map) => {
                context.charge(1)?;
                Ok(tree::find_key(&map.keys, key, context)?.is_some())
            }
            None => Err(unsupported("membership: the value is not a map")),
        }
    }
}

/// The contents of a string, list or tuple, or `None` for another kind.
fn elements(value: &Value) -> Option<Elements<'_>> {
    if let Some(text) = value.as_text() {
        Some(Elements::Text(text.as_str()))
    } else if let Some(list) = value.as_list() {
        Some(Elements::List(&list.0))
    } else if let Some(tuple) = value.as_tuple() {
        Some(Elements::Tuple(&tuple.0))
    } else {
        None
    }
}

/// The character of `text` at `position`, as a string.
fn character(text: &str, position: usize, context: &mut Context) -> Result<Value> {
    context.charge(1)?;
    if position >= char_count(text, context)? {
        return Err(unsupported(OUT_OF_RANGE));
    }
    characters(text, position, position + 1, context)
}

/// The characters of `text` from position `lo` up to but excluding `hi`, as a
/// string whose cost is checked and charged before the copy; the caller has
/// checked the range.
fn characters(text: &str, lo: usize, hi: usize, context: &mut Context) -> Result<Value> {
    let start = char_offset(text, lo, context)?;
    let end = char_offset(text, hi, context)?;
    let cost = admitted(tree::text_cost(&text[start..end]), context)?;
    charge_copy(cost, context)?;
    Value::from_text(Text(text_slice(text, lo, hi, context)?), context)
}

/// Copies of the elements of `items` from position `lo` up to but excluding
/// `hi`, after the cost of a list or tuple of them is checked and charged.
fn items_between(
    items: &[Tree<Value>],
    lo: usize,
    hi: usize,
    context: &mut Context,
) -> Result<Vec<Tree<Value>>> {
    context.charge(1)?;
    check_range(items.len(), lo, hi)?;
    let cost = match tree::cost_range(items, lo, hi, context)? {
        Ok(cost) => tree::add_cost(tree::container(), cost),
        Err(field) => Err(field),
    };
    let cost = admitted(cost, context)?;
    charge_copy(cost, context)?;
    tree::copy_range(items, lo, hi, context)
}

/// Refuses a range that does not lie within a value of length `length`: an
/// end beyond the length before a start after the end.
fn check_range(length: usize, lo: usize, hi: usize) -> Result<()> {
    match tree::slice_bounds(length, lo, hi) {
        SliceBounds::Within => Ok(()),
        SliceBounds::EndBeyond => Err(unsupported("slice: the end is out of range")),
        SliceBounds::StartAfterEnd => Err(Error::new(
            FaultKind::InvalidInterval,
            None,
            "slice: the start is after the end",
        )),
    }
}

/// Checks and charges the cost of the concatenation of two values of one
/// kind: the sum of their cached costs less one container or string, since
/// the result has one and the parts of both.
fn admit_joined(left: &Value, right: &Value, context: &mut Context) -> Result<()> {
    context.charge(1)?;
    // Exact: the cost of `left` includes this overhead.
    let part: Storage = left.0.storage.saturating_sub(tree::container());
    let cost = admitted(tree::add_cost(part, right.0.storage), context)?;
    charge_copy(cost, context)
}
