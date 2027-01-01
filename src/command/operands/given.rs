//! The operands of the operations on values of any kind, apart from how they
//! were given.
//!
//! An operation of the `col-`, `iter-` and `rand-` families has two halves. The
//! first reads the texts of a request into values, [`read`]. The second computes
//! the answer from values alone. It knows no operation and no text, so an error of
//! it says only which operand it is about, and [`on_given`] adds the entry
//! frame.

use crate::value::Value;
use crate::{Context, Error, FaultKind, Result, Settled};

use super::{Entry, Reading, Table, at_operand, read_literal_entry, read_literal_input, start};
use crate::command::{Answer, Request};

/// An operand as a value, with its index in the request.
#[derive(Clone, Debug)]
pub(in crate::command) struct Given {
    pub(in crate::command) index: u64,
    pub(in crate::command) value: Value,
}

/// An error of an operation on values, with the index of the operand that it is
/// about. The error is boxed to keep the results of these operations small.
#[derive(Debug)]
pub(in crate::command) struct GivenError {
    index: u64,
    error: Box<Error>,
}

/// The result of an operation on values.
pub(in crate::command) type GivenResult<T> = std::result::Result<T, GivenError>;

/// The second half of an operation: its answer for the operands that it was
/// given.
pub(in crate::command) type Compute = fn(&[Given], &mut Context) -> GivenResult<Settled<Answer>>;

/// What an operation reads as values, besides the entries of its table.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::command) enum Reads {
    /// The input, in which, as in the entries, one unbound name is an error.
    Input,
    /// The input, in which, as in the entries, one unbound name is a symbol.
    InputOrSymbol,
    /// The entries alone, as [`Reads::Input`].
    Entries,
}

impl Given {
    /// The `values` as operands, in their order.
    pub(in crate::command) fn all(values: &[Value]) -> Vec<Self> {
        let given = (0..).zip(values).map(|(index, value)| Self {
            index,
            value: value.clone(),
        });
        given.collect()
    }

    /// `result` as one about this operand.
    pub(in crate::command) fn check<T>(&self, result: Result<T>) -> GivenResult<T> {
        about(self.index, result)
    }

    /// `error` as one about this operand.
    pub(in crate::command) fn error(&self, error: Error) -> GivenError {
        GivenError {
            index: self.index,
            error: Box::new(error),
        }
    }

    /// The error `Fault(Unsupported)` with `message` about this operand.
    pub(in crate::command) fn unsupported(&self, message: &'static str) -> GivenError {
        GivenError {
            index: self.index,
            error: Box::new(Error::new(FaultKind::Unsupported, None, message)),
        }
    }
}

impl GivenError {
    /// The error alone, for a program, which has no operands that a frame could
    /// name.
    pub(in crate::command) fn in_program(self) -> Error {
        *self.error
    }

    /// The error with the entry frame of the operation `name`.
    pub(in crate::command) fn in_operation(self, name: &'static str) -> Error {
        at_operand(*self.error, name, self.index)
    }
}

/// `result` as one about the operand `index`.
pub(in crate::command) fn about<T>(index: u64, result: Result<T>) -> GivenResult<T> {
    result.map_err(|error| GivenError {
        index,
        error: Box::new(error),
    })
}

/// The error of operands whose number the check of the table does not let
/// through.
pub(in crate::command) fn miscounted() -> GivenError {
    let message = "required operand role missing after table validation";
    GivenError {
        index: 0,
        error: Box::new(Error::new(FaultKind::Internal, None, message)),
    }
}

/// Reads the input of `request`, as far as `reads` has it, and then every entry
/// of `table` in the order of the signature, each as a literal.
///
/// # Errors
///
/// Those of [`read_literal_input`] and [`read_literal_entry`].
fn read(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    reads: Reads,
    context: &mut Context,
) -> Reading<Vec<Given>> {
    let requires_value = reads != Reads::InputOrSymbol;
    let mut given = Vec::new();
    if reads != Reads::Entries {
        let value = read_literal_input(name, table, &request.input, requires_value, context)?;
        given.push(Given { index: 0, value });
    }
    for &entry in table.roles.iter().flatten() {
        let Entry { index, .. } = entry;
        let value = read_literal_entry(name, table, entry, requires_value, context)?;
        given.push(Given { index, value });
    }
    Ok(given)
}

/// Steps 6 to 8 of the operation `name`: [`start`], the reading of every operand
/// as a value, and only then `compute`.
pub(in crate::command) fn on_given(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    reads: Reads,
    compute: impl FnOnce(&[Given], &mut Context) -> GivenResult<Settled<Answer>>,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    start(name, table, request, context)?;
    let given = read(name, table, request, reads, context)?;
    compute(&given, context).map_err(|error| error.in_operation(name).into())
}
